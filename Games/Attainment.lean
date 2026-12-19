import Games.Frontier

noncomputable section
open Finset
namespace Mediation.Chicken
variable {K : Type} [DecidableEq K] {t H : ℝ}

def device (t : ℝ) (x i j : Act K) : ℝ :=
  (if i = C ∧ j = D then 1 / (t+2) else 0) +
  (if i = D ∧ j = C then 1 / (t+2) else 0) +
  (if i = x ∧ j = x then t / (t+2) else 0)

theorem symmetric (x : Act K) : flip (device t x) = device t x := by
  funext i j
  simp only [flip, device, and_comm (a := j = C), and_comm (a := j = D),
    and_comm (a := j = x), add_comm (if i = D ∧ j = C then 1 / (t+2) else 0)
      (if i = C ∧ j = D then 1 / (t+2) else 0)]

variable [Fintype K]

theorem evaluate (x : Act K) (f : Act K → Act K → ℝ) :
    ∑ i, ∑ j, device t x i j * f i j =
      1/(t+2) * f C D + 1/(t+2) * f D C + t/(t+2) * f x x := by
  simp [device,add_mul, sum_add_distrib, ite_mul, ite_and]

theorem feasible (ht : 0 < t) (x : Act K) : Joint (device t x) := by
  constructor
  · intro i j
    unfold device
    split_ifs <;> positivity
  · have e := evaluate (t := t) x (fun _ _ => 1)
    simp only [mul_one] at e
    rw [e]
    field_simp
    ring

theorem core_ce (ht : 0 < t) (hH : 1 ≤ H) :
    CE (pay t H) (pay t H) (device t (C : Act K)) := by
  rw [CE, symmetric, and_self]
  refine ⟨feasible ht _, ?_⟩
  intro i k
  rcases i with _|(_|i) <;> rcases k with _|(_|k) <;>
    simp [slack,Fintype.sum_option,device,C,D,pay]
  all_goals have hh : 0 < H := by linarith
  all_goals field_simp
  all_goals nlinarith

theorem high_cce (ht : 0 < t) (ht' : t ≤ 3) (hH : 1 ≤ H) (e : K) :
    CCE (pay t H) (pay t H) (device t (E e)) := by
  rw [CCE, symmetric, and_self]
  refine ⟨feasible ht _, ?_⟩
  intro k
  unfold slack
  rw [evaluate (E e) (fun i j => pay t H i j - pay t H k j)]
  rcases k with _|(_|k) <;> simp [pay]
  all_goals try split_ifs
  all_goals field_simp
  all_goals nlinarith

theorem device_payoff (ht : 0 < t) (x : Act K) :
    welfare (pay t H) (device t x) = gain t (2 * pay t H x x - 3) := by
  unfold welfare gain
  rw [evaluate x (fun i j => pay t H i j + pay t H j i)]
  simp only [pay]
  field_simp
  ring

theorem nash_opt (ht : 0 < t) (ht' : t ≤ 3) (hH : 1 ≤ H) :
    Opt (pay (K := K) t H) (MixedLaw (pay t H) (pay t H)) 3 := by
  have hn : PureNE (pay t H) (pay t H) (C : Act K) D := by
    constructor <;> intro i <;> rcases i with _|(_|i) <;> simp [pay] <;> linarith
  refine ⟨⟨_,pure_mixed ⟨_,_,hn,rfl⟩,?_⟩, ?_⟩
  · simp [welfare,prod,pure,C,D,pay]
  · rintro _ ⟨m,h,rfl⟩
    exact nash_upper ht ht' hH h

theorem ce_opt (ht : 0 < t) (hH : 1 ≤ H) :
    Opt (pay (K := K) t H) (CE (pay t H) (pay t H)) (gain t 1) := by
  refine ⟨⟨_,core_ce ht hH,?_⟩, ?_⟩
  · rw [device_payoff ht]; norm_num [pay]
  · rintro _ ⟨m,h,rfl⟩
    exact ce_upper ht hH h

theorem cce_opt [Nonempty K] (ht : 0 < t) (ht' : t ≤ 3) (hH : 1 ≤ H) :
    Opt (pay (K := K) t H) (CCE (pay t H) (pay t H)) (gain t (max 1 (2*H-3))) := by
  constructor
  · rcases le_total (2*H-3) 1 with h|h
    · rw [max_eq_left h]
      obtain ⟨m,hm,e⟩ := (ce_opt (K := K) ht hH).1
      exact ⟨m,ce_cce hm,e⟩
    · rw [max_eq_right h]
      obtain ⟨k⟩ := ‹Nonempty K›
      refine ⟨_,high_cce ht ht' hH k,?_⟩
      rw [device_payoff ht]
      simp [pay]
  · rintro _ ⟨m,h,rfl⟩
    exact coarse_upper ht hH h

theorem binary_opt (ht : 0 < t) (hH : 1 ≤ H) :
    Opt (pay (K := Empty) t H) (CCE (pay t H) (pay t H)) (gain t 1) := by
  have two : ∀ i k j : Act Empty, i ≠ k → j = i ∨ j = k := by decide
  have e : CE (pay (K := Empty) t H) (pay t H) = CCE (pay t H) (pay t H) :=
    funext fun _ => propext (binary_equivalence two two)
  rw [← e]
  exact ce_opt ht hH

end Mediation.Chicken
