module

public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmeticZmodPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
import Proofs.ConvexMeasure.MatrixLinearNs1650CombinatoricsGraphLtPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs3708

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

def det_eq_lem_342 {n r : ℕ} {ν Θ : Type} (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n)) (k : ℕ) (t : Θ)
    (e : Fin (r + 1) × ν → ZMod (p ^ n)) : Fin (r + 1) × ν → ZMod (p ^ n) :=
  fun x => if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * e x + φ x t e else e x

theorem inj_eq_lem_244 {n r : ℕ} {ν Θ : Type} (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (k : ℕ) (t : Θ) : Function.Injective (det_eq_lem_342 (p := p) u φ k t) := by
  intro e e' h
  suffices H : ∀ m : ℕ, ∀ x : Fin (r + 1) × ν, (x.1 : ℕ) < m → e x = e' x by
    funext x
    exact H _ x (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ m ih =>
    intro x hx
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x', x'.1 < x.1 → e x' = e' x' := fun x' hx' =>
      ih x' (lt_of_lt_of_le (Fin.lt_def.1 hx') (Nat.lt_succ_iff.1 hx))
    have hx' := congrFun h x
    simp only [det_eq_lem_342] at hx'
    split_ifs at hx' with hk
    · rw [hφ x t e e' polynomial_rings_le_of_mvpoly_poly_lem_152] at hx'
      exact (Units.mul_right_inj (u x)).1 (add_right_cancel hx')
    · exact hx'

theorem core_arithmetic_le_of_zmod_lem_12 (S : WittSubspaceNs1120 D) {n r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, AnalyticZeroFree.ConvexMeasureNs1910 n (A x))
    {G : towerBound → Fin (r + 1) × ν → ZMod (p ^ n)} (hG : MatrixLinearNs1134 G) (l : Fin (r + 1)) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A G =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x) (fun ω x => G ω x) ⊞₂
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) (fun ω x => G ω x) := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun x ω => G ω x) hG
  have hu : ∀ x, AnalyticZeroFree.primeZmodDef_20 S n (A x) (fun ω => G ω x) ∈ ℒ :=
    fun x => hmem x _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (hA x))
  have huniv : (Finset.univ : Finset (Fin (r + 1) × ν)) =
      Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => x.1 < l) ∪
        Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => l ≤ x.1) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff,
      Function.Embedding.coe_subtype]
    rcases lt_or_ge x.1 l with h | h
    · exact Or.inl ⟨⟨x, h⟩, rfl⟩
    · exact Or.inr ⟨⟨x, h⟩, rfl⟩
  have hd : Disjoint (Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => x.1 < l))
      (Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => l ≤ x.1)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype] at h1 h2
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact absurd a.2 (not_lt.2 (hb ▸ b.2))
  simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
  rw [huniv, h_step_hyp_57356.core_arithmetic_eq_of_disjoint_lem_6 hd (fun i _ => hu i), h_step_hyp_57356.core_arithmetic_eq_lem_5520 _ (fun i _ => hu _),
    h_step_hyp_57356.core_arithmetic_eq_lem_5520 _ (fun i _ => hu _)]
  rfl

theorem convex_measure_prop_of_exp_card_lem_4 (S : WittSubspaceNs1120 D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, AnalyticZeroFree.ConvexMeasureNs1910 n (A x)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ∀ x, ∀ μ ∈ matrix_linear_eq_lem_80 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → WittSubspaceNs122) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, towerBound → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, towerBound → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (IsMvpolyPolyIdealEqZeroPred12 W (G l)) (IsMvpolyPolyIdealEqZeroPred12 W (G' l)) ≤ η₁ l)
    {T : towerBound → Θ} {E : towerBound → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, IsConvexMeasureEqPred184 T (G' l))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ l, IsConvexMeasureEqPred184 (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (h_mem_hyp_1420 : ∀ l, ∃ y₀ : W.M.F, (B l).ArtinGaloisNs2186 y₀ ∧
      dist (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (h_eq_hyp_3718 : ∀ l, ∃ z₀ : W.M.F, (B l).MatrixLinearNs2764 W z₀ ∧
      dist (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l)
    (l : Fin (r + 1)) :
    dist (ideal_exists_lem W (B l) ϱ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A fun ω x =>
        if (x.1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x))
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A fun ω x =>
        if (x.1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) ≤
      2 * ϱ * η₁ l + 4 * η₂ l := by
  classical
  obtain ⟨h_step_hyp_4904, -, hI0⟩ := convex_measure_iff_lem_102.1 (hU 0)
  let e0 : ({x : Fin (r + 1) × ν // (0 : Fin (r + 1)) ≤ x.1} → ZMod (p ^ n)) ≃
      (Fin (r + 1) × ν → ZMod (p ^ n)) :=
    { toFun := fun g x => g ⟨x, Fin.zero_le _⟩, invFun := fun f x => f x,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hE : MatrixLinearNs1134 E := h_step_hyp_4904.comp (convex_measure_eq_lem_4216 e0)
  have hI : Indep E (G' 0) :=
    hI0.mono (fun ω ω' h => funext fun x => congrFun h ⟨x, Fin.zero_le _⟩) (fun _ _ h => h)
  have hV : ∀ k : ℕ, MatrixLinearNs1134 fun ω => det_eq_lem_342 u φ k (T ω) (E ω) := by
    intro k
    let coreArithmeticDef_570 : Γ' 0 → (Fin (r + 1) × ν → ZMod (p ^ n)) ≃ (Fin (r + 1) × ν → ZMod (p ^ n)) := fun γ =>
      if h : ∃ ω, G' 0 ω = γ then
        Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj_eq_lem_244 u φ hφ k (T h.choose)))
      else Equiv.refl _
    have key := (Indep.wittSubspaceDef_454 hE hI coreArithmeticDef_570).1
    convert key using 1
    funext ω
    have h : ∃ ω', G' 0 ω' = G' 0 ω := ⟨ω, rfl⟩
    dsimp only [coreArithmeticDef_570]
    rw [dif_pos h, Equiv.ofBijective_apply, hT 0 _ _ h.choose_spec]
  have h_step_hyp_53834 : MatrixLinearNs1134 fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    let res : (Fin (r + 1) × ν → ZMod (p ^ n)) →+ ({x : Fin (r + 1) × ν // x.1 < l} → ZMod (p ^ n)) :=
      { toFun := fun g x => g x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hs : Function.Surjective res := fun g =>
      ⟨fun x => if h : x.1 < l then g ⟨x, h⟩ else 0, funext fun x => by simp [res, x.2]⟩
    have := (hV l).comp (convex_measure_prop_of_surj_lem_8 res hs)
    convert this using 1
    funext ω x
    simp [res, det_eq_lem_342, Fin.lt_def.1 x.2]
  have hfix : ConvexMeasureConeNs2 (G' l) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
      fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) := by
    refine ConvexMeasureConeNs2.mono (AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S (fun x => hA x) h_step_hyp_53834) ?_
    intro ω ω' h
    have hT' := hT l ω ω' h
    have hL := polynomial_rings_le_of_mvpoly_poly_lem_152 l ω ω' h
    funext x
    have hx : E ω x = E ω' x := congrFun hL x
    show (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) = (u x : ZMod (p ^ n)) * E ω' x + φ x (T ω') (E ω')
    rw [hx, hT', hφ (x : Fin (r + 1) × ν) (T ω') (E ω) (E ω')
      (fun x' hx' => congrFun hL ⟨x', lt_trans hx' x.2⟩)]
  let f : Fin (r + 1) × ν → Γ' l → ZMod (p ^ n) := fun x γ =>
    if h : ∃ ω, G' l ω = γ then φ x (T h.choose) (E h.choose) else 0
  have hf : ∀ ω (x : Fin (r + 1) × ν), x.1 = l → f x (G' l ω) = φ x (T ω) (E ω) := by
    intro ω x hxl
    have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos h, hT l _ _ h.choose_spec]
    have hL := polynomial_rings_le_of_mvpoly_poly_lem_152 l _ _ h.choose_spec
    exact hφ x (T ω) _ _ (fun x' hx' => congrFun hL ⟨x', hxl ▸ hx'⟩)
  let u' : {x : Fin (r + 1) × ν // l ≤ x.1} → (ZMod (p ^ n))ˣ := fun x => if x.1.1 = l then u x else 1
  let φ' : {x : Fin (r + 1) × ν // l ≤ x.1} → Γ' l → ZMod (p ^ n) := fun x γ =>
    if x.1.1 = l then f x γ else 0
  have val_fld_2938 : MatrixLinearNs1134 (fun ω (x : Fin (r + 1) × ν) =>
      if (x.1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) := hV _
  have h_ne_zero_hyp_1506 : MatrixLinearNs1134 (fun ω (x : Fin (r + 1) × ν) =>
      if (x.1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) := hV _
  rw [core_arithmetic_le_of_zmod_lem_12 S hA val_fld_2938 l, core_arithmetic_le_of_zmod_lem_12 S hA h_ne_zero_hyp_1506 l]
  have h_le_hyp_3136 : (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    funext ω x
    have hx : ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by
      have := Fin.lt_def.1 x.2
      omega
    rw [if_pos hx]
  have h_le_hyp_15048 : (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    funext ω x
    rw [if_pos (Fin.lt_def.1 x.2)]
  have h_step_hyp_48564 : (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => (u' x : ZMod (p ^ n)) * E ω x + φ' x (G' l ω) := by
    funext ω x
    by_cases hxl : (x : Fin (r + 1) × ν).1 = l
    · have hx : ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by rw [hxl]; omega
      rw [if_pos hx]
      dsimp only [u', φ']
      rw [if_pos hxl, if_pos hxl, hf ω x hxl]
    · have h2 : ((x : Fin (r + 1) × ν).1 : ℕ) ≠ l := fun h => hxl (Fin.ext h)
      have h3 := Fin.le_def.1 x.2
      have hx : ¬ ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by omega
      rw [if_neg hx]
      dsimp only [u', φ']
      rw [if_neg hxl, if_neg hxl, Units.val_one, one_mul, add_zero]
  have h_norm_le_hyp_134 : (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x := by
    funext ω x
    rw [if_neg (not_lt.2 (Fin.le_def.1 x.2))]
  rw [h_le_hyp_3136, h_le_hyp_15048, h_step_hyp_48564, h_norm_le_hyp_134]
  have key := core_arithmetic_prop_of_zmod_lem_80 S (σ := {x : Fin (r + 1) × ν // l ≤ x.1}) (A := fun x => A x)
    (fun x => hA x) (fun x => h_lt_hyp_82 x) (hG l) (h₁ l) (F := fun ω x => E ω x) (hU l) (η₃ := 0)
    ⟨_, hfix, by rw [dist_self]⟩ (h_mem_hyp_1420 l) (h_eq_hyp_3718 l) u' φ'
  refine le_of_le_of_eq key ?_
  ring

end ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs3708

end
