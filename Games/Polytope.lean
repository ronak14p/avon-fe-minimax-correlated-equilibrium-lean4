import Games.Core

noncomputable section
open Finset
namespace Mediation
variable {A B : Type} [Fintype A] [Fintype B]
variable {U m n : A → B → ℝ} {V : B → A → ℝ} {a b : ℝ}

theorem joint_mix (hm : Joint m) (hn : Joint n) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a + b = 1) :
    Joint (a • m + b • n) := by
  refine ⟨fun i j => add_nonneg (mul_nonneg ha (hm.1 i j)) (mul_nonneg hb (hn.1 i j)), ?_⟩
  simp [smul_eq_mul, sum_add_distrib, ← mul_sum, hm.2, hn.2, e]

omit [Fintype A] in
theorem slack_mix (i k : A) :
    slack U (a • m + b • n) i k = a * slack U m i k + b * slack U n i k := by
  simp [slack, smul_eq_mul, add_mul, mul_assoc, sum_add_distrib, mul_sum]

omit [Fintype A] in
theorem obey_mix (hm : Obey U m) (hn : Obey U n) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Obey U (a • m + b • n) := by
  intro i k
  rw [slack_mix]
  exact add_nonneg (mul_nonneg ha (hm i k)) (mul_nonneg hb (hn i k))

theorem coarse_mix (hm : Coarse U m) (hn : Coarse U n) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Coarse U (a • m + b • n) := by
  intro k
  simp only [slack_mix, sum_add_distrib, ← mul_sum]
  exact add_nonneg (mul_nonneg ha (hm k)) (mul_nonneg hb (hn k))

theorem convex_ce (R : A → B → ℝ) (S : B → A → ℝ) : Convex ℝ {x | CE R S x} :=
  fun _ hm _ hn _ _ ha hb e => ⟨joint_mix hm.1 hn.1 ha hb e,
    obey_mix hm.2.1 hn.2.1 ha hb, obey_mix hm.2.2 hn.2.2 ha hb⟩

theorem convex_cce (R : A → B → ℝ) (S : B → A → ℝ) : Convex ℝ {x | CCE R S x} :=
  fun _ hm _ hn _ _ ha hb e => ⟨joint_mix hm.1 hn.1 ha hb e,
    coarse_mix hm.2.1 hn.2.1 ha hb, coarse_mix hm.2.2 hn.2.2 ha hb⟩

theorem binary_obey (h : Coarse U m) (two : ∀ i k j : A, i ≠ k → j = i ∨ j = k) :
    Obey U m := by
  intro i k
  by_cases e : i = k
  · simp [e,slack]
  have g := h k
  rw [sum_eq_single_of_mem i (mem_univ _) (by
    intro j _ hj
    rw [(two i k j e).resolve_left hj]
    simp [slack])] at g
  exact g

theorem binary_equivalence (ta : ∀ i k j : A, i ≠ k → j = i ∨ j = k)
    (tb : ∀ i k j : B, i ≠ k → j = i ∨ j = k) : CE U V m ↔ CCE U V m :=
  ⟨ce_cce, fun h => ⟨h.1,binary_obey h.2.1 ta,binary_obey h.2.2 tb⟩⟩

end Mediation
