import Games.Tolerance

noncomputable section
open Finset
namespace Mediation
variable {A B : Type} [Fintype A] [Fintype B]

theorem mixed_dominance {U : A → B → ℝ} {V : B → A → ℝ} {p r : A → ℝ} {q : B → ℝ}
    (hn : Nash U V p q) (hr : Prob r) {i : A}
    (hd : ∀ j, U i j < scores (flip U) r j) : p i = 0 := by
  by_contra h
  have hp := (hn.1.1 i).lt_of_ne (Ne.symm h)
  have hb := hn.2.2.1
  have he : value U r q ≤ scores U q i := by
    rw [indifference hn.1 hb hp]
    exact avg_le hr hb
  rw [transpose_value] at he
  have hq : ∃ j, 0 < q j := by
    by_contra! g
    have z : ∑ j, q j = 0 := sum_eq_zero fun j _ => le_antisymm (g j) (hn.2.1.1 j)
    rw [hn.2.1.2] at z
    exact one_ne_zero z
  obtain ⟨j,hj⟩ := hq
  exact he.not_gt (sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hd k).le (hn.2.1.1 k))
    ⟨j,mem_univ _, mul_lt_mul_of_pos_left (hd j) hj⟩)

theorem maximin_eq_minimax [Nonempty A] [Nonempty B] (U : A → B → ℝ) :
    (⨆ p : stdSimplex ℝ A, ⨅ q : stdSimplex ℝ B, value U p q) =
    (⨅ q : stdSimplex ℝ B, ⨆ p : stdSimplex ℝ A, value U p q) := by
  obtain ⟨p,q,v,hp,hq⟩ := minimax U
  let a : stdSimplex ℝ A := ⟨p,hp.1⟩
  let b : stdSimplex ℝ B := ⟨q,hq.1⟩
  let : Nonempty (stdSimplex ℝ A) := ⟨a⟩
  let : Nonempty (stdSimplex ℝ B) := ⟨b⟩
  have ub (x : stdSimplex ℝ A) : value U x b ≤ v := avg_le x.2 hq.2
  have lb (y : stdSimplex ℝ B) : v ≤ value U a y := by
    rw [transpose_value]
    exact le_avg y.2 hp.2
  have lo (x : stdSimplex ℝ A) : (⨅ y : stdSimplex ℝ B, value U x y) ≤ v := by
    obtain ⟨j,_,hj⟩ := exists_min_image univ (scores (flip U) x) univ_nonempty
    refine le_trans (ciInf_le ?_ b) (ub x)
    refine ⟨scores (flip U) x j, ?_⟩
    rintro _ ⟨y,rfl⟩
    dsimp only
    rw [transpose_value]
    exact le_avg y.2 fun k => hj k (mem_univ _)
  have hi (y : stdSimplex ℝ B) : v ≤ (⨆ x : stdSimplex ℝ A, value U x y) := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ (scores U y) univ_nonempty
    refine le_trans (lb y) (le_ciSup (f := fun x : stdSimplex ℝ A => value U x y) ?_ a)
    refine ⟨scores U y i, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact avg_le x.2 fun k => hi k (mem_univ _)
  apply le_antisymm
  · exact (ciSup_le lo).trans (le_ciInf hi)
  · refine le_trans (ciInf_le ⟨v,Set.forall_mem_range.mpr hi⟩ b) ?_
    exact (ciSup_le ub).trans ((le_ciInf lb).trans (le_ciSup ⟨v,Set.forall_mem_range.mpr lo⟩ a))

namespace Chicken
variable {K : Type} [Fintype K] [DecidableEq K] {t H : ℝ}

theorem gains [Nonempty K] (ht : 0 < t) (ht' : t ≤ 3) (hH : 1 ≤ H) {n c r : ℝ}
    (hn : Opt (pay (K := K) t H) (MixedLaw (pay t H) (pay t H)) n)
    (hc : Opt (pay (K := K) t H) (CE (pay t H) (pay t H)) c)
    (hr : Opt (pay (K := K) t H) (CCE (pay t H) (pay t H)) r) :
    c - n = t/(t+2) ∧ r - c = 2 * max 0 (H-2) * t/(t+2) := by
  rw [IsGreatest.unique hn (nash_opt ht ht' hH),IsGreatest.unique hc (ce_opt ht hH),
    IsGreatest.unique hr (cce_opt ht ht' hH)]
  unfold gain
  constructor
  · ring
  · rcases le_total H 2 with h|h
    · rw [max_eq_left (by linarith : 2*H-3 ≤ 1), max_eq_left (by linarith : H-2 ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : 1 ≤ 2*H-3),max_eq_right (by linarith : 0 ≤ H-2)]
      ring

theorem binary_gains (ht : 0 < t) (ht' : t ≤ 3) (hH : 1 ≤ H) {n c r : ℝ}
    (hn : Opt (pay (K := Empty) t H) (MixedLaw (pay t H) (pay t H)) n)
    (hc : Opt (pay (K := Empty) t H) (CE (pay t H) (pay t H)) c)
    (hr : Opt (pay (K := Empty) t H) (CCE (pay t H) (pay t H)) r) :
    c - n = t/(t+2) ∧ r - c = 0 := by
  rw [IsGreatest.unique hn (nash_opt ht ht' hH),IsGreatest.unique hc (ce_opt ht hH),
    IsGreatest.unique hr (binary_opt ht hH)]
  simp [gain]

end Chicken
end Mediation
