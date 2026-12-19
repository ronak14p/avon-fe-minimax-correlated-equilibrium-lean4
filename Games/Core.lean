import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic

noncomputable section
open Finset
namespace Mediation
variable {A B : Type} [Fintype A] [Fintype B]

abbrev Prob (p : A → ℝ) := p ∈ stdSimplex ℝ A
def pure [DecidableEq A] (a : A) (i : A) : ℝ := if i = a then 1 else 0

theorem prob_pure [DecidableEq A] (a : A) : Prob (pure a) := by
  constructor
  · intro i; unfold pure; split <;> norm_num
  · simp [pure]

def avg (p u : A → ℝ) := ∑ i, p i * u i

theorem avg_le {p u : A → ℝ} (hp : Prob p) {v : ℝ} (h : ∀ i, u i ≤ v) :
    avg p u ≤ v := by
  calc
    _ ≤ ∑ i, p i * v := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
    _ = v := by rw [← sum_mul, hp.2, one_mul]

theorem le_avg {p u : A → ℝ} (hp : Prob p) {v : ℝ} (h : ∀ i, v ≤ u i) :
    v ≤ avg p u := by
  calc
    v = ∑ i, p i * v := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

@[simp] theorem avg_pure [DecidableEq A] (a : A) (u : A → ℝ) :
    avg (pure a) u = u a := by simp [avg, pure]

def Best (p u : A → ℝ) := ∀ i, u i ≤ avg p u

theorem best_mixed [DecidableEq A] {p u : A → ℝ} :
    Best p u ↔ ∀ r, Prob r → avg r u ≤ avg p u := by
  exact ⟨fun h _ hr => avg_le hr h, fun h i => by simpa using h _ (prob_pure i)⟩

theorem indifference {p u : A → ℝ} (hp : Prob p) (hb : Best p u)
    {i : A} (hi : 0 < p i) : u i = avg p u := by
  by_contra h
  have hlt : avg p u < ∑ j, p j * avg p u :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j) (hp.1 j))
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hb i) h) hi⟩
  rw [← sum_mul, hp.2, one_mul] at hlt
  exact lt_irrefl _ hlt

def Support (p u : A → ℝ) :=
  ∃ v : ℝ, (∀ i, u i ≤ v) ∧ ∀ i, 0 < p i → u i = v

theorem best_support {p u : A → ℝ} (hp : Prob p) : Best p u ↔ Support p u := by
  refine ⟨fun h => ⟨_, h, fun _ hi => indifference hp h hi⟩, ?_⟩
  rintro ⟨v,hv,he⟩ i
  apply (hv i).trans
  have hs : avg p u = ∑ j, p j * v := by
    apply sum_congr rfl
    intro j _
    rcases (hp.1 j).eq_or_lt with h|h
    · rw [← h, zero_mul, zero_mul]
    · rw [he j h]
  exact le_of_eq (by rw [hs, ← sum_mul, hp.2, one_mul])

def scores (U : A → B → ℝ) (q : B → ℝ) (i : A) := avg q (U i)
def Nash (U : A → B → ℝ) (V : B → A → ℝ) (p : A → ℝ) (q : B → ℝ) :=
  Prob p ∧ Prob q ∧ Best p (scores U q) ∧ Best q (scores V p)

theorem nash_support {U : A → B → ℝ} {V : B → A → ℝ} {p : A → ℝ} {q : B → ℝ}
    (hp : Prob p) (hq : Prob q) :
    Nash U V p q ↔ Support p (scores U q) ∧ Support q (scores V p) := by
  simp only [Nash, hp, hq, best_support hp, best_support hq, true_and]

def PureNE (U : A → B → ℝ) (V : B → A → ℝ) (a : A) (b : B) :=
  (∀ i, U i b ≤ U a b) ∧ (∀ j, V j a ≤ V b a)

theorem pure_nash [DecidableEq A] [DecidableEq B]
    (U : A → B → ℝ) (V : B → A → ℝ) (a : A) (b : B) :
    Nash U V (pure a) (pure b) ↔ PureNE U V a b := by
  simp [Nash, Best, scores, PureNE, prob_pure]

def prod (p : A → ℝ) (q : B → ℝ) (i : A) (j : B) := p i * q j
def Joint (m : A → B → ℝ) := (∀ i j, 0 ≤ m i j) ∧ ∑ i, ∑ j, m i j = 1
def slack (U m : A → B → ℝ) (i k : A) := ∑ j, m i j * (U i j - U k j)
def Obey (U m : A → B → ℝ) := ∀ i k, 0 ≤ slack U m i k
def Coarse (U m : A → B → ℝ) := ∀ k, 0 ≤ ∑ i, slack U m i k
def CE (U : A → B → ℝ) (V : B → A → ℝ) (m : A → B → ℝ) :=
  Joint m ∧ Obey U m ∧ Obey V (flip m)
def CCE (U : A → B → ℝ) (V : B → A → ℝ) (m : A → B → ℝ) :=
  Joint m ∧ Coarse U m ∧ Coarse V (flip m)
def MixedLaw (U : A → B → ℝ) (V : B → A → ℝ) (m : A → B → ℝ) :=
  ∃ p q, Nash U V p q ∧ m = prod p q
def PureLaw [DecidableEq A] [DecidableEq B] (U : A → B → ℝ) (V : B → A → ℝ)
    (m : A → B → ℝ) := ∃ a b, PureNE U V a b ∧ m = prod (pure a) (pure b)

theorem pure_mixed [DecidableEq A] [DecidableEq B] {U : A → B → ℝ}
    {V : B → A → ℝ} {m : A → B → ℝ} (h : PureLaw U V m) : MixedLaw U V m := by
  obtain ⟨a,b,hn,rfl⟩ := h
  exact ⟨_,_,(pure_nash U V a b).mpr hn,rfl⟩

omit [Fintype A] [Fintype B] in
theorem flip_prod (p : A → ℝ) (q : B → ℝ) : flip (prod p q) = prod q p := by
  funext i j; exact mul_comm _ _

theorem joint_prod {p : A → ℝ} {q : B → ℝ} (hp : Prob p) (hq : Prob q) :
    Joint (prod p q) := by
  refine ⟨fun i j => mul_nonneg (hp.1 i) (hq.1 j), ?_⟩
  simp [prod, ← mul_sum, hq.2, hp.2]

theorem best_obey {U : A → B → ℝ} {p : A → ℝ} {q : B → ℝ}
    (hp : Prob p) (hb : Best p (scores U q)) : Obey U (prod p q) := by
  intro i k
  have e : slack U (prod p q) i k = p i * (scores U q i - scores U q k) := by
    simp [slack, prod, scores, avg, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  rw [e]
  rcases (hp.1 i).eq_or_lt with h|h
  · rw [← h, zero_mul]
  · exact mul_nonneg h.le (sub_nonneg.mpr ((hb k).trans_eq (indifference hp hb h).symm))

theorem nash_ce {U : A → B → ℝ} {V : B → A → ℝ} {p : A → ℝ} {q : B → ℝ}
    (h : Nash U V p q) : CE U V (prod p q) := by
  obtain ⟨hp,hq,ha,hb⟩ := h
  rw [CE, flip_prod]
  exact ⟨joint_prod hp hq, best_obey hp ha, best_obey hq hb⟩

theorem mixed_ce {U : A → B → ℝ} {V : B → A → ℝ} {m : A → B → ℝ}
    (h : MixedLaw U V m) : CE U V m := by
  obtain ⟨_,_,hn,rfl⟩ := h
  exact nash_ce hn

theorem obey_coarse {U m : A → B → ℝ} (h : Obey U m) : Coarse U m :=
  fun k => sum_nonneg fun i _ => h i k

theorem ce_cce {U : A → B → ℝ} {V : B → A → ℝ} {m : A → B → ℝ}
    (h : CE U V m) : CCE U V m := ⟨h.1, obey_coarse h.2.1, obey_coarse h.2.2⟩

omit [Fintype A] in
theorem dominated_zero {U m : A → B → ℝ} (hm : ∀ i j, 0 ≤ m i j)
    (ho : Obey U m) {i k : A} (hd : ∀ j, U i j < U k j) (j : B) : m i j = 0 := by
  by_contra he
  have ht : slack U m i k < ∑ _ : B, (0 : ℝ) :=
    sum_lt_sum (fun b _ => mul_nonpos_of_nonneg_of_nonpos (hm i b) (sub_nonpos.mpr (hd b).le))
      ⟨j, mem_univ _, mul_neg_of_pos_of_neg ((hm i j).lt_of_ne (Ne.symm he)) (sub_neg.mpr (hd j))⟩
  rw [sum_const_zero] at ht
  exact (ho i k).not_gt ht

theorem nash_eliminate {U : A → B → ℝ} {V : B → A → ℝ} {p : A → ℝ} {q : B → ℝ}
    (h : Nash U V p q) {i k : A} (hd : ∀ j, U i j < U k j) : p i = 0 := by
  have he := nash_ce h
  have hz : ∑ j, prod p q i j = 0 :=
    sum_eq_zero fun j _ => dominated_zero he.1.1 he.2.1 hd j
  simpa [prod, ← mul_sum, h.2.1.2] using hz

end Mediation
