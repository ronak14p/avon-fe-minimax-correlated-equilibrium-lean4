import Games.Polytope
import Games.Minimax

noncomputable section
open Finset
namespace Mediation

variable {A : Type} [Fintype A]
def welfare (U m : A → A → ℝ) := ∑ i, ∑ j, m i j * (U i j + U j i)
def Opt (U : A → A → ℝ) (P : (A → A → ℝ) → Prop) (z : ℝ) :=
  IsGreatest (welfare U '' {m | P m}) z

def Approx (U m : A → A → ℝ) (ε : ℝ) :=
  ∀ k, -ε ≤ ∑ i, slack U m i k

def Relax (U : A → A → ℝ) (ε : ℝ) (m : A → A → ℝ) :=
  Joint m ∧ Approx U m ε ∧ Approx U (flip m) ε

theorem relax_zero {U m : A → A → ℝ} : Relax U 0 m ↔ CCE U U m := by
  simp only [Relax, Approx, neg_zero, CCE, Coarse]

theorem certificate {U m : A → A → ℝ} {ε : ℝ} (h : Relax U ε m) (k : A)
    {d g z : ℝ} (hg : 0 ≤ g)
    (cap : ∀ i j, 0 < m i j →
      d * (U i j + U j i) + g * (U i j - U k j) + g * (U j i - U k i) ≤ z) :
    d * welfare U m ≤ z + 2*g*ε := by
  let L := fun i j => m i j * (d * (U i j + U j i) +
    g * (U i j - U k j) + g * (U j i - U k i))
  have hl : ∑ i, ∑ j, L i j ≤ z := by
    calc
      _ ≤ ∑ i, ∑ j, m i j * z := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        unfold L
        rcases (h.1.1 i j).eq_or_lt with e|e
        · rw [← e, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left (cap i j e) e.le
      _ = z := by simp only [← sum_mul, h.1.2, one_mul]
  have eq : ∑ i, ∑ j, L i j = d * welfare U m +
      g * (∑ i, slack U m i k) + g * (∑ j, slack U (flip m) j k) := by
    unfold slack
    rw [sum_comm (f := fun j i => flip m j i * (U j i - U k i))]
    simp only [welfare, mul_sum, ← sum_add_distrib, flip]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold L
    ring
  rw [eq] at hl
  linarith only [hl, mul_le_mul_of_nonneg_left (h.2.1 k) hg, mul_le_mul_of_nonneg_left (h.2.2 k) hg]

namespace Chicken

abbrev Act (K : Type) := Option (Option K)
variable {K : Type} [DecidableEq K]
abbrev C : Act K := none
abbrev D : Act K := some none
abbrev E (k : K) : Act K := some (some k)

def pay (t H : ℝ) : Act K → Act K → ℝ
  | none, none => 2
  | none, some none => 0
  | some none, none => 3
  | some none, some none => -t
  | some (some _), none => -2 * H
  | some (some _), some none => -2 * H
  | some (some i), some (some j) => if i = j then H else H - 1
  | none, some (some _) => H + 1/3
  | _, some (some _) => H + 1

def gain (t g : ℝ) := 3 + g * t / (t + 2)

variable {t H : ℝ}

theorem dominated (hH : 1 ≤ H) (k : K) (j : Act K) :
    pay t H (E k) j < pay t H C j := by
  rcases j with _|(_|j) <;> simp [pay]
  all_goals try split_ifs
  all_goals linarith

variable [Fintype K] {m : Act K → Act K → ℝ}

theorem ce_rows (hH : 1 ≤ H) (h : CE (pay t H) (pay t H) m) (k : K) (j : Act K) :
    m (E k) j = 0 := dominated_zero h.1.1 h.2.1 (dominated hH k) j

theorem ce_cols (hH : 1 ≤ H) (h : CE (pay t H) (pay t H) m) (k : K) (i : Act K) :
    m i (E k) = 0 :=
  dominated_zero (m := flip m) (fun a b => h.1.1 b a) h.2.2 (dominated hH k) i

theorem bound {ε : ℝ} (ht : 0 < t) (hH : 1 ≤ H) (h : Relax (pay t H) ε m)
    {g : ℝ} (hg : 1 ≤ g) (he : ∀ i j, 0 < m (E i) (E j) → 2 * H - 3 ≤ g) :
    welfare (pay t H) m ≤ 3 + g*(t+2*ε)/(t+2) := by
  have hp : 0 < t + 2 := by linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  suffices (t+2) * welfare (pay t H) m ≤ 3*(t+2)+g*t + 2*g*ε by linarith
  apply certificate h D (by linarith : 0 ≤ g)
  intro i j hij
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;> simp only [pay]
  all_goals try specialize he i j hij
  all_goals try split_ifs
  all_goals nlinarith

theorem ce_upper (ht : 0 < t) (hH : 1 ≤ H) (h : CE (pay t H) (pay t H) m) :
    welfare (pay t H) m ≤ gain t 1 := by
  suffices ∀ i j, 0 < m (E i) (E j) → 2*H-3 ≤ 1 by
    simpa [gain] using bound ht hH (relax_zero.mpr (ce_cce h)) le_rfl this
  intro i j hij
  rw [ce_rows hH h] at hij
  exact False.elim (lt_irrefl _ hij)

theorem coarse_upper (ht : 0 < t) (hH : 1 ≤ H) (h : CCE (pay t H) (pay t H) m) :
    welfare (pay t H) m ≤ gain t (max 1 (2*H-3)) :=
  by simpa [gain] using bound ht hH (relax_zero.mpr h) (le_max_left 1 (2*H-3))
       (fun _ _ _ => le_max_right _ _)

theorem nash_welfare {p q : Act K → ℝ} (_h : Nash (pay t H) (pay t H) p q) :
    welfare (pay t H) (prod p q) = value (pay t H) p q + value (pay t H) q p := by
  rw [transpose_value _ q p]
  simp only [welfare, prod, value, scores, avg, mul_add, mul_assoc, mul_sum, sum_add_distrib, flip]

theorem score_c {p q : Act K → ℝ} (hH : 1 ≤ H)
    (h : Nash (pay t H) (pay t H) p q) (hp : 0 < p C) :
    value (pay t H) p q = 2 * q C ∧ q C ≤ t * q D := by
  have hn : Nash (pay t H) (pay t H) q p := ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
  have hz (i : K) : q (some (some i)) = 0 := nash_eliminate hn (dominated hH i)
  have hc := indifference h.1 h.2.2.1 hp
  have hd := h.2.2.1 D
  rw [← hc] at hd
  change scores (pay t H) q C = value (pay t H) p q at hc
  simp [scores, avg, Fintype.sum_option,C,D,pay,hz] at hd hc
  exact ⟨by linarith, by linarith⟩

theorem nash_upper (ht : 0 < t) (ht' : t ≤ 3) (hH : 1 ≤ H)
    (h : MixedLaw (pay t H) (pay t H) m) : welfare (pay t H) m ≤ 3 := by
  obtain ⟨p,q,hn,rfl⟩ := h
  have hn' : Nash (pay t H) (pay t H) q p := ⟨hn.2.1,hn.1,hn.2.2.2,hn.2.2.1⟩
  have hp (i : K) : p (some (some i)) = 0 := nash_eliminate hn (dominated hH i)
  have hq (i : K) : q (some (some i)) = 0 := nash_eliminate hn' (dominated hH i)
  have ep := hn.1.2
  have eq := hn.2.1.2
  simp [Fintype.sum_option,hp,hq] at ep eq
  by_cases hboth : 0 < p C ∧ 0 < q C
  · rw [nash_welfare hn]
    obtain ⟨a,b⟩ := score_c hH hn hboth.1
    obtain ⟨c,d⟩ := score_c hH hn' hboth.2
    rw [a,c]
    change p C + p D = 1 at ep
    change q C + q D = 1 at eq
    nlinarith [hn.1.1 D,hn.2.1.1 D]
  · have hz : p C * q C = 0 := by
      rcases (hn.1.1 C).eq_or_lt with e|e
      · rw [← e, zero_mul]
      have z := le_antisymm (le_of_not_gt (fun f => hboth ⟨e,f⟩)) (hn.2.1.1 C)
      rw [z, mul_zero]
    simp only [C] at hz
    simp [welfare,prod,Fintype.sum_option,hp,hq,pay,hz]
    have hnn := mul_nonneg (hn.1.1 D) (hn.2.1.1 D)
    simp only [D] at hnn
    nlinarith [congrArg₂ (· * ·) ep eq, mul_nonneg ht.le hnn]

end Chicken
end Mediation
