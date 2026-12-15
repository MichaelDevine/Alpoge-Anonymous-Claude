import Proofs.PolynomialRings.TSubmodule184
import Proofs.ArtinGalois.CoreArithmeticNs170SubmoduleLe214
import Proofs.MatrixLinear.CoreArithmeticNs2556PDMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix PureShimura PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.F (Closed2 polynomial_rings_iff_lem_218 AlgebraicNumbers)
open OptimalSubvarieties (zmodDef_96 absDef_574 co subsetEqualIndicator)
open OptimalSubvarieties.C (matrix_linear_eq_lem_3008)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

section
variable {κ κ₂ : Type} {π₁ π₂ : κ₂ → κ} {a a' b b' : κ → ℂ} {u : κ} (mvpoly_poly_ideal_mem_lem_34 : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
include mvpoly_poly_ideal_mem_lem_34 hu
theorem matrix_linear_eq_lem_11616 (h : ConvexMeasureNs1122 (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : ConvexMeasureNs1122 a a' := by
  obtain ⟨s, -, e⟩ := matrix_linear_eq_lem_3008 h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact matrix_linear_eq_lem_3008 ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem matrix_linear_mem_lem_1758 {K : Subfield ℂ} (h : ∀ i j, a (π₁ j) * b (π₂ j) / (a (π₁ i) * b (π₂ i)) ∈ K) (i j : κ) : a j / a i ∈ K := by
  obtain ⟨i, rfl, v⟩ := mvpoly_poly_ideal_mem_lem_34 i
  obtain ⟨j, rfl, w⟩ := mvpoly_poly_ideal_mem_lem_34 j
  have := h i j
  rwa [v, w, mul_div_mul_right _ _ hu] at this
end

section
variable (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} (b : B.D.Base M θ 𝒯) {p z : B.P r} (m : p ∈ B.X r) (h : z ∈ abelian_heights_le_lem_94 M {p})
include a 𝒟 m h in
theorem IsAbsExistsPred10 {T} (t : T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p.1) : ∃ w ∈ abelian_heights_le_lem_94 M {((T, p.2) : B.P r)}, w.1 ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) z.1 ∧ B.IsMatrixLinearLePred w = B.IsMatrixLinearLePred z := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have i := OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u
  have w := ((OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l i ((a.l.val_fld_1450 g r _ ((a.l.val_fld_346 g r).2.2.1 γ i).1).2.1 𝔲)).2.2 _ m.1).2.2.1.le ⟨T, t, rfl⟩
  refine ⟨_, ⟨γ, u, δ, v, _, rfl, rfl⟩, w, ?_⟩
  obtain ⟨S, -, e⟩ := (OptimalSubvarieties.C.abs_exists_lem_138 a.l 𝒟.symm (OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l i m.1)).le w
  refine congrArg (fun τ => card_abs_prod_le_lem B.e (B.π τ) _) (show OptimalSubvarieties.tau_2 (MatrixLinearNs2372.arithmeticAction γ.1 T) = _ from ?_)
  rw [e]
  ext i j
  simp [OptimalSubvarieties.tau_2, OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred]
include a x b m h in
theorem matrix_linear_mem_lem_718 : z ∈ B.X r ∧ ConvexMeasureNs1122 (artin_galois_exists_lem_240 𝒟.θ θ p) (artin_galois_exists_lem_240 𝒟.θ θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have d := WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (((x.lv _ M).1 δ).1 v).1 m.2
  exact ⟨⟨OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) m.1, d⟩, polynomial_rings_mem_lem_270 (𝒟.combinatorics_graph_prop_lem_1018 a.G a.l u m.1) ((b.sep _ m.2 _ d).2 ⟨δ, v, rfl⟩)⟩
include a x b in
theorem cont_eq_lem_176 (i) : ContinuousOn (fun p => artin_galois_exists_lem_240 𝒟.θ θ p i) (B.X r) :=
  ContinuousOn.mul (ContinuousOn.comp (g := fun T => 𝒟.θ T i.1) (fun _ t => (OptimalSubvarieties.C.matrix_eq_lem_2576 a.b.hB1 t _).continuousAt.continuousWithinAt)
    continuousOn_fst fun _ t => t.1) (((x.matrix_linear_eq_lem_3836 _).2.1 _ (b.artin_galois_prop_lem_1672 i.2).1).1.comp continuousOn_snd fun _ t => t.2)
end

theorem matrix_linear_eq_lem_9158 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (l1 : IsFinrankIffPred4) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (al : IsMatrixLinearEqPred1630) (artin_galois_eq_lem_5126 : IsAbsMemPred50) (absDef_436 : MeasurableExpNormStruct) : IsWittSubspaceDvdPred6 := by
  refine fun g => OptimalSubvarieties.ConvexMeasureNs412.mono (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 (g + g)) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_5882 (g + g))
    (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (al (g + g)) (core_arithmetic_eq_lem_23704 (g + g)))))) ?_
  rintro M m0 ⟨⟨c, 𝒮, hg⟩, ⟨c₂, h_step_hyp_3864, hg₂⟩, mu, al, core_arithmetic_eq_lem_23704⟩ abelian_heights_eq_lem_2914 r 𝔲 h_step_hyp_2372 𝒟 h_step_hyp_48896 B B' E₂ e₂ 𝔥 G κ κ' _ _ θ θ' 𝒯 h_step_hyp_59978 K p₂ b b' le cm val_le_lem_230 h_iff_hyp_74
  generalize hW : {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ abelian_heights_le_lem_94 M {p.1}, ∃ z' ∈ abelian_heights_le_lem_94 M {p.2}, CoreArithmeticNs6 B B' e₂ 𝔥 G z z'} = W
  have coreArithmeticDef_1512 : ∀ p, p ∈ W ↔ (p.1 ∈ B.X r ∧ p.2 ∈ B'.X r) ∧ ∃ z ∈ abelian_heights_le_lem_94 M {p.1}, ∃ z' ∈ abelian_heights_le_lem_94 M {p.2}, CoreArithmeticNs6 B B' e₂ 𝔥 G z z' :=
    fun p => hW ▸ Iff.rfl
  have core_arithmetic_mem_lem_1062 : W ⊆ B.X r ×ˢ B'.X r := fun p h => ((coreArithmeticDef_1512 p).1 h).1
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c 𝒮 hg
  have h_eq_hyp_3520 := a.b.val_fld_5832 _ (r + r) M c₂ h_step_hyp_3864 hg₂
  obtain ⟨π₁, π₂, hπ, mvpoly_poly_ideal_mem_lem_34⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨B₂, e, combinatorics_graph_eq_lem_5482⟩ : ∃ (B₂ : CoreArithmeticNs3622 (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n), MatrixLinearStruct24 e :=
    let ⟨D, e, combinatorics_graph_eq_lem_5482⟩ := y.pd B.D B'.D
    let ⟨S, ρ, π, s⟩ := y.abs_prod_exists_lem_2 (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, combinatorics_graph_eq_lem_5482⟩
  obtain ⟨-, _, absDef_436⟩ := absDef_436 g r B B' B₂ e E₂ e₂ combinatorics_graph_eq_lem_5482 p₂
  obtain ⟨U, -, absDef_436⟩ := absDef_436 G
  replace absDef_436 := absDef_436 𝔥
  let J : B.P r × B'.P r → B₂.P (r + r) := fun p => (zmodDef_96 p.1.1 p.2.1, card_abs_prod_le_lem e p.1.2 p.2.2)
  have IsIdealCoeffSumIffPred : ∀ p, J p ∈ B₂.X (r + r) ↔ p ∈ B.X r ×ˢ B'.X r := fun p =>
    (and_congr ((a.l.val_fld_366 g r g r).1 _ _).1 (combinatorics_graph_eq_lem_5482.2.1 _ _)).trans and_and_and_comm
  have ad := fun Z => ((l1 _ (r + r) B₂).2 (𝔥, U) Z).1
  have sp : ∀ Z, ConvexMeasureNs1540 (B := B₂) (𝔥, U) Z → ∃ p ∈ W, Z = J p ∧ CoreArithmeticNs6 B B' e₂ 𝔥 G p.1 p.2 := fun ⟨Z, w⟩ h => by
    obtain ⟨T, T', rfl, -⟩ := h_iff_hyp_74 Z h.1
    obtain ⟨w, w', rfl⟩ := core_arithmetic_iff_lem_196 e w
    have t := (absDef_436 (T, w) (T', w')).1 h
    exact ⟨((T, w), (T', w')), (coreArithmeticDef_1512 _).2 ⟨(IsIdealCoeffSumIffPred ((T, w), (T', w'))).1 ⟨h.1.1, ((B₂.card_prod_le_lem_40.2.1 _ _).1 h.2.1).2⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (OptimalSubvarieties.core_arithmetic_eq_lem_248 _).symm (WittSubspaceNs26.core_arithmetic_eq_lem_248 _).symm⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (OptimalSubvarieties.core_arithmetic_eq_lem_248 _).symm (WittSubspaceNs26.core_arithmetic_eq_lem_248 _).symm⟩, t⟩, rfl, t⟩
  have linearRecurrenceDef_38 : ∀ p ∈ B.X r ×ˢ B'.X r, co M (J p).1 = fun k => co M p.1.1 (π₁ k) * co M p.2.1 (π₂ k) := fun p h =>
    funext (hπ _ h.1.1 _ h.2.1)
  have s1 := fun u k => mvpoly_poly_ideal_mem_lem_34 k (none, u) (.inr rfl)
  have s2 := fun u k => (mvpoly_poly_ideal_mem_lem_34 (none, u) k (.inl rfl)).imp fun _ => And.symm
  have n1 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => OptimalSubvarieties.C.supp_abs_ne_lem coreArithmeticDef_2492 h.1.1
  have polynomial_rings_not_lem_24 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => OptimalSubvarieties.C.supp_abs_ne_lem coreArithmeticDef_2492 h.2.1
  have convexMeasureDef_106 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => polynomial_rings_ne_zero_lem_20 (b.model.ne _ h.1.2) (b'.model.ne _ h.2.2)
  have cl : Closed2 (B.X r ×ˢ B'.X r) (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (artin_galois_exists_lem_240 𝒟.θ θ p.1) (artin_galois_exists_lem_240 h_step_hyp_48896.θ θ' p.2)) W := by
    obtain rfl | ⟨p₀, h₀⟩ := W.eq_empty_or_nonempty
    · exact linear_recurrence_iff_lem_94.2 ⟨core_arithmetic_mem_lem_1062, fun _ _ _ => ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, nofun, by simp⟩⟩
    obtain ⟨-, z₀, -, h_step_hyp_24070, -, t₀⟩ := (coreArithmeticDef_1512 _).1 h₀
    obtain ⟨o, w⟩ := ad _ ((absDef_436 _ _).2 t₀)
    obtain ⟨h_step_hyp_214⟩ := mu (r + r) ⊥ fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
    obtain ⟨n, Θ, h_step_hyp_7054, b₂⟩ := x.base B₂.D M m0 abelian_heights_eq_lem_2914
    have c0 := ((((core_arithmetic_eq_lem_23704 _ _ h_step_hyp_214 abelian_heights_eq_lem_2914 B₂ _ Θ h_step_hyp_7054 b₂).2.1 ⊤).1 _).1 (al _ _ h_step_hyp_214 abelian_heights_eq_lem_2914 B₂ _ Θ h_step_hyp_7054 b₂ _ _ o (LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, h, rfl⟩
      simp [(Submodule.mem_bot ℚ).1 h]))).1.1).1
    have c1 : Closed2 (B.X r ×ˢ B'.X r) (polynomial_rings_iff_lem_218 fun p => submoduleDef_184 (Θ (tendstoDef_18 e p.1.2 p.2.2)) (submoduleDef_184 (co M p.1.1) (co M p.2.1))) W :=
      core_arithmetic_eq_lem_22754 c0 J (fun i => (i.2, π₁ i.1, π₂ i.1)) core_arithmetic_mem_lem_1062 fun p h => ⟨(IsIdealCoeffSumIffPred p).2 h, fun i => by
        rw [CoreArithmeticNs3622.artin_galois_exists_lem_240, linearRecurrenceDef_38 p h, mul_comm]; rfl, (coreArithmeticDef_1512 p).trans ((and_iff_right h).trans ⟨?_, ?_⟩)⟩
    · have c2 := polynomial_rings_prop_lem_1522 x combinatorics_graph_eq_lem_5482 abelian_heights_eq_lem_2914 b b' b₂ _ _ (fun p h => ⟨h.1.2, h.2.2, polynomial_rings_ne_zero_lem_20 (n1 p h) (polynomial_rings_not_lem_24 p h)⟩) c1
      have matrix_linear_eq_lem_12938 := finrank_exists_of_card_abs_lem a.l a.b.hB1 𝒟 (·.1.1) (fun p h => ⟨h.1.1, polynomial_rings_ne_zero_lem_20 (polynomial_rings_not_lem_24 p h) (convexMeasureDef_106 p h)⟩) (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (coreArithmeticDef_1512 p).1 h
        obtain ⟨w, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := IsAbsExistsPred10 a 𝒟 m.1 u t
        obtain ⟨_, _, q, linear_recurrence_eq_lem_320⟩ := h_iff_hyp_74 _ v.1
        obtain ⟨rfl, rfl⟩ := OptimalSubvarieties.LT.CoreArithmeticNs2556.matrix_linear_eq_lem_12146 q
        exact ⟨((T, p.1.2), p.2), (coreArithmeticDef_1512 _).2 ⟨⟨⟨t.1, m.1.2⟩, m.2⟩, w, k, z', u',
          linear_recurrence_eq_lem_320 _ linear_recurrence_eq_lem_486 _ (OptimalSubvarieties.matrix_linear_mem_lem_1500 _ (matrix_linear_mem_lem_718 a x h_step_hyp_48896 b' m.2 u').1.1), linear_recurrence_eq_lem_500 ▸ v.2⟩, rfl, rfl⟩)
        (polynomial_rings_prop_lem_32 c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [submoduleDef_184]; ring)
      have combinatoricsGraphDef_634 := finrank_exists_of_card_abs_lem a.l a.b.hB1 h_step_hyp_48896 (·.2.1) (fun p h => ⟨h.2.1, polynomial_rings_ne_zero_lem_20 (b := submoduleDef_184 _ _) (a := 𝒟.θ p.1.1) (𝒟.model.ne _ h.1.1) (convexMeasureDef_106 p h)⟩)
        (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (coreArithmeticDef_1512 p).1 h
        obtain ⟨w, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := IsAbsExistsPred10 a h_step_hyp_48896 m.2 u' t
        obtain ⟨_, _, q, linear_recurrence_eq_lem_320⟩ := h_iff_hyp_74 _ v.1
        obtain ⟨rfl, rfl⟩ := OptimalSubvarieties.LT.CoreArithmeticNs2556.matrix_linear_eq_lem_12146 q
        exact ⟨(p.1, (T, p.2.2)), (coreArithmeticDef_1512 _).2 ⟨⟨m.1, t.1, m.2.2⟩, z, u, w, k,
          linear_recurrence_eq_lem_320 _ (OptimalSubvarieties.matrix_linear_mem_lem_1500 _ (matrix_linear_mem_lem_718 a x 𝒟 b m.1 u).1.1) _ linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500 ▸ v.2⟩, rfl, rfl⟩)
        (polynomial_rings_prop_lem_32 matrix_linear_eq_lem_12938 (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [submoduleDef_184]; ring)
      exact polynomial_rings_prop_lem_32 combinatoricsGraphDef_634 (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [submoduleDef_184, CoreArithmeticNs3622.artin_galois_exists_lem_240]; ring
    · rintro ⟨z, u, z', u', t⟩
      have m : (z, z') ∈ B.X r ×ˢ B'.X r := ⟨(matrix_linear_mem_lem_718 a x 𝒟 b h.1 u).1, (matrix_linear_mem_lem_718 a x h_step_hyp_48896 b' h.2 u').1⟩
      obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := u
      obtain ⟨γ', u', δ', v', _, rfl, rfl⟩ := u'
      obtain ⟨s, s0, q⟩ := matrix_linear_eq_lem_3008 (polynomial_rings_mem_lem_270 (((coreArithmeticDef_2492.mem γ).1 u).2 _ h.1.1) (((coreArithmeticDef_2492.mem γ').1 u').2 _ h.2.1))
      obtain ⟨β, k, k'⟩ := h_eq_hyp_3520.sep _ ((IsIdealCoeffSumIffPred _).2 m).1 _ ((IsIdealCoeffSumIffPred p).2 h).1 (by
        rw [linearRecurrenceDef_38 _ m, linearRecurrenceDef_38 p h]; exact ⟨s, s0, funext fun i => congrFun q (_, _)⟩)
      refine ⟨β, k, _, inv_mem ((core_arithmetic_iff_lem_34 combinatorics_graph_eq_lem_5482 x.lv abelian_heights_eq_lem_2914 _).2 ⟨δ, v, δ', v', rfl⟩), _, (w _).2 ((absDef_436 _ _).2 t), Prod.ext k' ?_⟩
      change tendstoDef_18 e _ _ = arithmeticAction _ (tendstoDef_18 e (arithmeticAction δ _) (arithmeticAction δ' _))
      rw [← core_arithmetic_iff_lem_100, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
    · rintro ⟨β, k, δ, v, Z, t, q⟩
      obtain ⟨z, m, rfl, t'⟩ := sp Z ((w Z).1 t)
      have m := core_arithmetic_mem_lem_1062 m
      have pa := matrix_linear_eq_lem_3008 (((h_eq_hyp_3520.mem β).1 k).2 _ ((IsIdealCoeffSumIffPred z).2 m).1)
      rw [← show (J p).1 = MatrixLinearNs2372.arithmeticAction β.1 (J z).1 from congrArg Prod.fst q, linearRecurrenceDef_38 p h, linearRecurrenceDef_38 z m] at pa
      obtain ⟨u, hu⟩ := (coreArithmeticDef_2492.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (coreArithmeticDef_2492.off _ h.2.1).2 none
      obtain ⟨γ, i, j⟩ := coreArithmeticDef_2492.sep _ h.1.1 _ m.1.1 (matrix_linear_eq_lem_11616 (s1 u') hu' pa (n1 p h))
      obtain ⟨γ', i', j'⟩ := coreArithmeticDef_2492.sep _ h.2.1 _ m.2.1 (matrix_linear_eq_lem_11616 (b' := co M z.1.1) (s2 u) hu (by simpa only [mul_comm] using pa) (polynomial_rings_not_lem_24 p h))
      obtain ⟨α, f, α', f', d⟩ := (core_arithmetic_iff_lem_34 combinatorics_graph_eq_lem_5482 x.lv abelian_heights_eq_lem_2914 _).1 (inv_mem v)
      have d2 : tendstoDef_18 e z.1.2 z.2.2 = tendstoDef_18 e (arithmeticAction α p.1.2) (arithmeticAction α' p.2.2) := by
        rw [← core_arithmetic_iff_lem_100, ← d, show tendstoDef_18 e p.1.2 p.2.2 = arithmeticAction δ (J z).2 from congrArg Prod.snd q, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel,
          WittSubspaceNs26.core_arithmetic_eq_lem_248]; rfl
      obtain ⟨d3, core_arithmetic_le_lem_3474⟩ := (core_arithmetic_iff_lem_662 _ _ _ _).1 d2
      exact ⟨_, ⟨γ, i, α, f, _, rfl, Prod.ext j d3⟩, _, ⟨γ', i', α', f', _, rfl, Prod.ext j' core_arithmetic_le_lem_3474⟩, t'⟩
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := a.G.f.val_fld_1230 _ _ (B.X r ×ˢ B'.X r) fun p => submoduleDef_184 (artin_galois_exists_lem_240 𝒟.θ θ p.1) (artin_galois_exists_lem_240 h_step_hyp_48896.θ θ' p.2)
  refine (linear_recurrence_eq_lem_486 W cl).2.1 K (linear_recurrence_eq_lem_500 K W {p ∈ W | ∀ i j, submoduleDef_184 (artin_galois_exists_lem_240 𝒟.θ θ p.1) (artin_galois_exists_lem_240 h_step_hyp_48896.θ θ' p.2) i / submoduleDef_184 (artin_galois_exists_lem_240 𝒟.θ θ p.1) (artin_galois_exists_lem_240 h_step_hyp_48896.θ θ' p.2) j ∈ K}
    (fun _ h => h.1) (fun p h => ⟨polynomial_rings_ne_zero_lem_20 (polynomial_rings_ne_zero_lem_20 (𝒟.model.ne _ (core_arithmetic_mem_lem_1062 h.1).1.1) (b.model.ne _ (core_arithmetic_mem_lem_1062 h.1).1.2))
      (polynomial_rings_ne_zero_lem_20 (h_step_hyp_48896.model.ne _ (core_arithmetic_mem_lem_1062 h.1).2.1) (b'.model.ne _ (core_arithmetic_mem_lem_1062 h.1).2.2)), fun _ _ => h.2 _ _⟩) fun f hf z0 p h => ?_)
  obtain ⟨m, z, u, z', u', t⟩ := (coreArithmeticDef_1512 p).1 h
  obtain ⟨m1, witt_subspace_eq_lem_336⟩ := matrix_linear_mem_lem_718 a x 𝒟 b m.1 u
  obtain ⟨log_sum_prod_exists_lem, core_arithmetic_exists_lem_182⟩ := matrix_linear_mem_lem_718 a x h_step_hyp_48896 b' m.2 u'
  refine (OptimalSubvarieties.convex_measure_eq_zero_lem_1000 hf (b := (z, z')) (polynomial_rings_mem_lem_270 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182)).1 ?_
  let π : B₂.P (r + r) → B.P r × B'.P r := fun Z =>
    ((Z.1.submatrix (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r ∘ .inl) (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r ∘ .inl), fun i => Z.2 (e (.inl i))),
      (Z.1.submatrix (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r ∘ .inr) (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r ∘ .inr), fun i => Z.2 (e (.inr i))))
  have πJ : ∀ p, π (J p) = p := fun p => Prod.ext (Prod.ext (Matrix.ext fun i j => by simp [π, J, zmodDef_96]) (core_arithmetic_eq_lem_6668 _ _))
    (Prod.ext (Matrix.ext fun i j => by simp [π, J, zmodDef_96]) (core_arithmetic_exists_lem_1236 _ _))
  obtain ⟨N, hN⟩ := OptimalSubvarieties.C.deg_abs_exists_lem 𝒟
  obtain ⟨N', hN'⟩ := OptimalSubvarieties.C.deg_abs_exists_lem h_step_hyp_48896
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine closure_minimal (t := {0}) (Set.image_subset_iff.2 z0) isClosed_singleton
    ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
      ((cont_eq_lem_176 a x 𝒟 b i.1).comp continuousOn_fst fun _ t => t.1).mul ((cont_eq_lem_176 a x h_step_hyp_48896 b' i.2).comp continuousOn_snd fun _ t => t.2))
      (z, z') (show (z, z') ∈ B.X r ×ˢ B'.X r from ⟨m1, log_sum_prod_exists_lem⟩)).mono fun _ h => core_arithmetic_mem_lem_1062 h.1).mem_closure_image ?_)
  rw [← πJ (z, z')]
  refine map_mem_closure (f := π) (((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop)).prodMk
    ((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop))) (artin_galois_eq_lem_5126 _ _ B₂ M c₂ h_step_hyp_3864 hg₂ _ _ ((absDef_436 _ _).2 t)) fun Z h => ?_
  obtain ⟨w, i, rfl, -⟩ := sp Z (((ad _ ((absDef_436 _ _).2 t)).2 Z).1 h.1)
  have j := core_arithmetic_mem_lem_1062 i
  obtain ⟨c1, c2⟩ := (CoreArithmeticNs170.artin_galois_iff_lem_672 combinatorics_graph_eq_lem_5482).1 h.2.2
  have q := fun i j => le (h.2.1 i j)
  rw [linearRecurrenceDef_38 w j] at q
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (coreArithmeticDef_2492.off _ j.1.1).2 none
  obtain ⟨v', hv'⟩ := (coreArithmeticDef_2492.off _ j.2.1).2 none
  rw [πJ]
  exact ⟨i, polynomial_rings_mem_lem_10 (polynomial_rings_mem_lem_10 (fun _ _ => OptimalSubvarieties.C.artin_galois_mem_of_deg_lem hN (n1 w j) (matrix_linear_mem_lem_1758 (s1 v') hv' q) _ _) (cm _ c1))
    (polynomial_rings_mem_lem_10 (fun _ _ => OptimalSubvarieties.C.artin_galois_mem_of_deg_lem hN' (polynomial_rings_not_lem_24 w j) (matrix_linear_mem_lem_1758 (s2 v) core_arithmetic_eq_lem_15176 (by simpa only [mul_comm] using q)) _ _) (val_le_lem_230 _ c2))⟩
end MixedShimura.T
