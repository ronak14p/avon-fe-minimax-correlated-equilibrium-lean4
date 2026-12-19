import Games.Core
import Mathlib.Topology.Sion

noncomputable section
open Finset
namespace Mediation
variable {A B : Type} [Fintype A] [Fintype B]

def value (U : A → B → ℝ) (p : A → ℝ) (q : B → ℝ) := avg p (scores U q)

theorem transpose_value (U : A → B → ℝ) (p : A → ℝ) (q : B → ℝ) :
    value U p q = value (flip U) q p := by
  simp only [value, scores, avg, mul_sum, flip]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mix_value (U : A → B → ℝ) (q : B → ℝ) (p r : A → ℝ) (a b : ℝ) :
    value U (a • p + b • r) q = a * value U p q + b * value U r q := by
  simp [value, avg, Pi.add_apply, smul_eq_mul, add_mul, mul_assoc, sum_add_distrib, mul_sum]

def Lower (U : A → B → ℝ) (p : A → ℝ) (v : ℝ) :=
  Prob p ∧ ∀ j, v ≤ scores (flip U) p j
def Upper (U : A → B → ℝ) (q : B → ℝ) (v : ℝ) :=
  Prob q ∧ ∀ i, scores U q i ≤ v
def Saddle (U : A → B → ℝ) (p : A → ℝ) (q : B → ℝ) (v : ℝ) :=
  Lower U p v ∧ Upper U q v

variable {U : A → B → ℝ} {p r : A → ℝ} {q s : B → ℝ} {v w : ℝ}

theorem sandwich (hp : Lower U p v) (hq : Upper U q w) :
    v ≤ value U p q ∧ value U p q ≤ w := by
  refine ⟨?_, avg_le hp.1 hq.2⟩
  rw [transpose_value]
  exact le_avg hq.1 hp.2

theorem weak_duality (hp : Lower U p v) (hq : Upper U q w) : v ≤ w :=
  (sandwich hp hq).1.trans (sandwich hp hq).2

theorem saddle_value (h : Saddle U p q v) : value U p q = v :=
  le_antisymm (sandwich h.1 h.2).2 (sandwich h.1 h.2).1

theorem interchange (h : Saddle U p q v) (g : Saddle U r s w) :
    v = w ∧ Saddle U p s v ∧ Saddle U r q v := by
  have e := le_antisymm (weak_duality h.1 g.2) (weak_duality g.1 h.2)
  subst w
  exact ⟨rfl, ⟨h.1,g.2⟩, ⟨g.1,h.2⟩⟩

theorem saddle_nash :
    Nash U (fun j i => -U i j) p q ↔ Saddle U p q (value U p q) := by
  have neg : scores (fun j i => -U i j) p = fun j => -scores (flip U) p j := by
    funext j
    simp [scores, avg, flip, sum_neg_distrib]
  have e : avg q (fun j => -scores (flip U) p j) = -value U p q := by
    rw [transpose_value]
    simp [avg, value, sum_neg_distrib]
  simp only [Nash, Best, neg, e, neg_le_neg_iff, Saddle, Lower, Upper, value]
  tauto

variable [Nonempty A] [Nonempty B]

theorem minimax (M : A → B → ℝ) : ∃ p q v, Saddle M p q v := by
  classical
  obtain ⟨q,hq,p,hp,hs⟩ := Sion.exists_isSaddlePointOn
    (f := fun q p => value M p q)
    (X := stdSimplex ℝ B) (Y := stdSimplex ℝ A)
    ⟨_,prob_pure (Classical.arbitrary B)⟩ (convex_stdSimplex _ _) (isCompact_stdSimplex _ _)
    (fun p _ => by
      apply ContinuousOn.lowerSemicontinuousOn
      unfold value scores avg
      fun_prop)
    (fun p _ => by
      apply ConvexOn.quasiconvexOn
      refine ⟨convex_stdSimplex _ _, ?_⟩
      intro q _ s _ a b _ _ _
      simp only [smul_eq_mul]
      rw [transpose_value M p, mix_value, transpose_value M p q, transpose_value M p s])
    (convex_stdSimplex _ _) ⟨_,prob_pure (Classical.arbitrary A)⟩ (isCompact_stdSimplex _ _)
    (fun q _ => by
      apply ContinuousOn.upperSemicontinuousOn
      unfold value scores avg
      fun_prop)
    (fun q _ => by
      apply ConcaveOn.quasiconcaveOn
      refine ⟨convex_stdSimplex _ _, ?_⟩
      intro p _ r _ a b _ _ _
      simp only [smul_eq_mul, mix_value, le_refl])
  refine ⟨p,q,value M p q,⟨hp,fun j => ?_⟩,hq,fun i => ?_⟩
  · have ht := hs _ (prob_pure j) p hp
    change value M p q ≤ value M p (pure j) at ht
    rw [transpose_value M p (pure j)] at ht
    simpa only [value, avg_pure] using ht
  · simpa only [value, avg_pure] using hs q hq _ (prob_pure i)

theorem lp_duality (M : A → B → ℝ) :
    ∃! z, IsGreatest {x | ∃ p, Lower M p x} z ∧ IsLeast {x | ∃ q, Upper M q x} z := by
  obtain ⟨p,q,z,hp,hq⟩ := minimax M
  refine ⟨z, ⟨⟨⟨p,hp⟩, ?_⟩, ⟨⟨q,hq⟩, ?_⟩⟩, ?_⟩
  · rintro _ ⟨_,h⟩; exact weak_duality h hq
  · rintro _ ⟨_,h⟩; exact weak_duality hp h
  · intro x hx
    exact le_antisymm (hx.2.2 (show z ∈ {y | ∃ q, Upper M q y} from ⟨q,hq⟩))
      (hx.1.2 (show z ∈ {y | ∃ p, Lower M p y} from ⟨p,hp⟩))

theorem game_farkas (M : A → B → ℝ) (b : B → ℝ) :
    (¬ ∃ p, Prob p ∧ ∀ j, b j ≤ scores (flip M) p j) ↔
    ∃ q, Prob q ∧ ∀ i, scores M q i < avg q b := by
  let N := fun i j => M i j - b j
  have row (q : B → ℝ) (i : A) : scores N q i = scores M q i - avg q b := by
    simp [scores, avg, N, mul_sub, sum_sub_distrib]
  have col (p : A → ℝ) (hp : Prob p) (j : B) :
      scores (flip N) p j = scores (flip M) p j - b j := by
    simp [scores, avg, flip, N, mul_sub, sum_sub_distrib, ← sum_mul, hp.2]
  constructor
  · intro h
    obtain ⟨p,q,z,hp,hq⟩ := minimax N
    have hz : z < 0 := by
      by_contra! hn
      refine h ⟨p,hp.1,fun j => ?_⟩
      exact sub_nonneg.mp ((hn.trans (hp.2 j)).trans_eq (col p hp.1 j))
    exact ⟨q,hq.1,fun i => sub_neg.mp (by rw [← row]; exact (hq.2 i).trans_lt hz)⟩
  · rintro ⟨q,hq,g⟩ ⟨p,hp,h⟩
    have hlow : Lower N p 0 := ⟨hp,fun j => by rw [col p hp]; exact sub_nonneg.mpr (h j)⟩
    obtain ⟨i,_,hi⟩ := exists_max_image univ (scores N q) univ_nonempty
    have hu : Upper N q (scores N q i) := ⟨hq,fun k => hi k (mem_univ _)⟩
    have hn := weak_duality hlow hu
    rw [row] at hn
    exact (g i).not_ge (sub_nonneg.mp hn)

end Mediation
