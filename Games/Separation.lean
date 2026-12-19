import Games.Attainment

noncomputable section
namespace Mediation.Chicken

abbrev Move := Act Unit
def examplePay : Move → Move → ℝ := pay 2 3
def randomize : Move → ℝ
  | none => 2/3
  | some none => 1/3
  | some (some _) => 0

theorem random_nash : Nash examplePay examplePay randomize randomize := by
  have hp : Prob randomize := by
    constructor
    · intro i; rcases i with _|(_|i) <;> norm_num [randomize]
    · norm_num [randomize,Fintype.sum_option]
  have hb : Best randomize (scores examplePay randomize) := by
    intro i
    rcases i with _|(_|i) <;> norm_num [examplePay,pay,scores,avg,Fintype.sum_option,randomize]
  exact ⟨hp,hp,hb,hb⟩

theorem strict_chain :
    {m | PureLaw examplePay examplePay m} ⊂ {m | MixedLaw examplePay examplePay m} ∧
    {m | MixedLaw examplePay examplePay m} ⊂ {m | CE examplePay examplePay m} ∧
    {m | CE examplePay examplePay m} ⊂ {m | CCE examplePay examplePay m} := by
  refine ⟨⟨fun _ h => pure_mixed h, ?_⟩,⟨fun _ h => mixed_ce h, ?_⟩,
    ⟨fun _ h => ce_cce h, ?_⟩⟩
  · intro h
    obtain ⟨a,b,_,e⟩ := h (show MixedLaw examplePay examplePay (prod randomize randomize) from
      ⟨_,_,random_nash,rfl⟩)
    have eq := congrFun (congrFun e C) C
    simp only [prod,pure,C,randomize] at eq
    split_ifs at eq <;> norm_num at eq
  · intro h
    have hm := h (show CE examplePay examplePay (device 2 (C : Move)) from
      core_ce (by norm_num) (by norm_num))
    have hu := nash_upper (t := 2) (H := 3) (by norm_num) (by norm_num) (by norm_num) hm
    rw [device_payoff (by norm_num)] at hu
    norm_num [gain,pay] at hu
  · intro h
    have hm := h (show CCE examplePay examplePay (device 2 (E ())) from
      high_cce (by norm_num) (by norm_num) (by norm_num) ())
    have hu := ce_upper (t := 2) (H := 3) (by norm_num) (by norm_num) hm
    rw [device_payoff (by norm_num)] at hu
    norm_num [gain,pay] at hu

theorem off_diagonal : PureNE examplePay examplePay C D ∧ PureNE examplePay examplePay D C := by
  constructor <;> constructor <;> intro i <;> rcases i with _|(_|i) <;> norm_num [examplePay,pay]

theorem nonconvex_profiles :
    ¬ Convex ℝ {r : (Move → ℝ) × (Move → ℝ) | Nash examplePay examplePay r.1 r.2} := by
  intro h
  have hn := h (x := (pure C,pure D)) ((pure_nash _ _ _ _).mpr off_diagonal.1)
    (y := (pure D,pure C)) ((pure_nash _ _ _ _).mpr off_diagonal.2)
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have g := hn.2.2.1 C
  norm_num [examplePay,pay,avg,scores,Fintype.sum_option,pure,C,D,(show (none : Move) ≠ some none by decide),Option.some_ne_none] at g

theorem nonconvex_laws : ¬ Convex ℝ {m | MixedLaw examplePay examplePay m} := by
  intro h
  obtain ⟨p,q,_,e⟩ := h (x := prod (pure C) (pure D)) (pure_mixed ⟨_,_,off_diagonal.1,rfl⟩)
    (y := prod (pure D) (pure C)) (pure_mixed ⟨_,_,off_diagonal.2,rfl⟩)
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have cc := congrFun (congrFun e C) C
  have cd := congrFun (congrFun e C) D
  have dc := congrFun (congrFun e D) C
  norm_num [prod,pure,C,D,(show (none : Move) ≠ some none by decide),Option.some_ne_none] at cc cd dc
  rcases cc with z|z
  · rw [z] at cd; norm_num at cd
  · rw [z] at dc; norm_num at dc

end Mediation.Chicken
