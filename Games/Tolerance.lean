import Games.Attainment

noncomputable section
open Finset
namespace Mediation
variable {A : Type} [Fintype A] [DecidableEq A] {U m : A → A → ℝ} {ε : ℝ}

def tilt (m : A → A → ℝ) (ε : ℝ) (x : A) :=
  (1-ε) • m + ε • prod (pure x) (pure x)

theorem tilt_feasible (h : CCE U U m) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (x : A) (hx : ∀ k, U k x ≤ U x x + 1) : Relax U ε (tilt m ε x) := by
  have aux (n : A → A → ℝ) (hn : Coarse U n) : Approx U (tilt n ε x) ε := by
    intro k
    simp only [tilt, slack_mix, sum_add_distrib, ← mul_sum]
    have e : ∑ i, slack U (prod (pure x) (pure x)) i k = U x x - U k x := by
      simp [slack,prod,pure]
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr he') (hn k), hx k]
  have e : flip (tilt m ε x) = tilt (flip m) ε x := by
    change (1-ε) • flip m + ε • flip (prod (pure x) (pure x)) = _
    rw [flip_prod]; rfl
  rw [Relax,e]
  exact ⟨joint_mix h.1 (joint_prod (prob_pure x) (prob_pure x)) (sub_nonneg.mpr he') he
    (by ring),aux m h.2.1,aux _ h.2.2⟩

theorem tilt_welfare (x : A) : welfare U (tilt m ε x) =
    (1-ε) * welfare U m + ε * (U x x + U x x) := by
  simp [tilt,welfare,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,mul_sum,prod,pure]

namespace Chicken
variable {K : Type} [Fintype K] [DecidableEq K] {t H : ℝ}

theorem tilt_exact (ht : 0 < t) (x : Act K) :
    welfare (pay t H) (tilt (device t x) ε x) =
      3 + (2 * pay t H x x - 3) * (t + 2*ε)/(t+2) := by
  rw [tilt_welfare,device_payoff ht,gain]
  field_simp
  ring

theorem tolerance_opt [Nonempty K] (ht : 0 < t) (ht' : t ≤ 3) (hH : 1 ≤ H)
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Opt (pay (K := K) t H) (Relax (pay t H) ε)
      (3 + max 1 (2*H-3) * (t + 2*ε)/(t+2)) := by
  constructor
  · rcases le_total (2*H-3) 1 with h|h
    · rw [max_eq_left h]
      refine ⟨_, tilt_feasible (ce_cce (core_ce ht hH)) he he' C ?_, ?_⟩
      · intro k; rcases k with _|(_|k) <;> simp [pay] <;> linarith
      · rw [tilt_exact ht]; norm_num [pay]
    · rw [max_eq_right h]
      obtain ⟨e⟩ := ‹Nonempty K›
      refine ⟨_, tilt_feasible (high_cce ht ht' hH e) he he' (E e) ?_, ?_⟩
      · intro k; rcases k with _|(_|k) <;> simp [pay]
        all_goals try split_ifs
        all_goals linarith
      · rw [tilt_exact ht]; simp [pay]
  · rintro _ ⟨m,h,rfl⟩
    exact bound ht hH h (le_max_left _ _) fun _ _ _ => le_max_right _ _

theorem binary_tolerance (ht : 0 < t) (hH : 1 ≤ H) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    Opt (pay (K := Empty) t H) (Relax (pay t H) ε) (3 + 1 * (t + 2*ε)/(t+2)) := by
  refine ⟨⟨_, tilt_feasible (ce_cce (core_ce ht hH)) he he' C ?_, ?_⟩, ?_⟩
  · intro k; rcases k with _|(_|k) <;> simp [pay] <;> linarith
  · rw [tilt_exact ht]; norm_num [pay]
  · rintro _ ⟨m,h,rfl⟩
    exact bound ht hH h le_rfl fun i => nomatch i

end Chicken
end Mediation
