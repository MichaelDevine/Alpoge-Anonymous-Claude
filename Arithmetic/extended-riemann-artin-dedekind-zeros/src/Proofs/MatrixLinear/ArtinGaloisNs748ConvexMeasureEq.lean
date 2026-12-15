module
public import Proofs.MatrixLinear.ArtinGaloisNs748MatrixLinearEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1594Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville AnalyticZeroFree.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]

theorem MatrixLinearNs1534.convex_measure_eq_lem_5202 {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} (l : MatrixLinearNs1534 B) (a : B.T.ConvexMeasureNs1594 Γ)
    (complex_analytic_eq_lem_858 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.polynomial_rings_le_of_nat_deg_lem t S) = B.polynomial_rings_le_of_nat_deg_lem t (a.app g S)) :
    ∃ coreArithmeticDef_1432 : ConvexMeasureNs826.ConvexMeasureNs1594 Γ l.N, ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above ((coreArithmeticDef_1432.hom g).app κ X) = a.app g (l.above X) := by
  have hC : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above X ∈ B.T.C κ :=
    fun X => ((l.range _).1 ⟨X, rfl⟩).1
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ (g : Γ) {κ : Type} [Fintype κ],
      a.app g (WittSubspaceNs538.low B.T κ) = WittSubspaceNs538.low B.T κ := by
    intro g κ _
    exact a.convex_measure_mem_lem_80 g 1
  have hR : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), ∃ Y, l.above Y = a.app g (l.above X) := by
    intro g κ _ X
    obtain ⟨hX, hlo, hhi⟩ := (l.range (l.above X)).1 ⟨X, rfl⟩
    refine (l.range _).2 ⟨a.mem g _ hX, ?_, ?_⟩
    · have h := (a.val_iff_lem g WittSubspaceNs538.core_arithmetic_mem_of_matrix_lem_40 hX).2 hlo
      rwa [polynomial_rings_le_of_mvpoly_poly_lem_152] at h
    · have h := (a.val_iff_lem g hX Closed2.convex_measure_le_lem_3976).2 hhi
      rwa [a.o g κ] at h
  have hspec : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above (hR g X).choose = a.app g (l.above X) := by
    intro g κ _ X
    exact (hR g X).choose_spec
  have hinv : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g⁻¹ (hR g X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.convex_measure_mem_lem_4 g (hC X)]
  have hinv' : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g (hR g⁻¹ X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.convex_measure_iff_lem_10 g (hC X)]
  let φ : Γ → ∀ (κ : Type) [Fintype κ], l.N.Sub κ ≃o l.N.Sub κ := fun g κ _ =>
    { toFun := fun X => (hR g X).choose
      invFun := fun X => (hR g⁻¹ X).choose
      left_inv := fun X => hinv g X
      right_inv := fun X => hinv' g X
      map_rel_iff' := by
        intro X Y
        change (hR g X).choose ≤ (hR g Y).choose ↔ X ≤ Y
        rw [← l.above.le_iff_le, hspec, hspec, a.val_iff_lem g (hC X) (hC Y), l.above.le_iff_le] }
  have hφ : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above (φ g κ X) = a.app g (l.above X) := by
    intro g κ _ X
    exact hspec g X
  have h_step_hyp_49662 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (Y : B.T.Sub κ)
      (S' : B.T.Sub κ'), Y ≤ B.core_arithmetic_eq_of_prime_lem_4 t S' ↔ B.polynomial_rings_le_of_nat_deg_lem t Y ≤ S' := by
    intro κ κ' _ _ t Y S'
    have h1 : Y ≤ B.core_arithmetic_eq_of_prime_lem_4 t S' ↔ (B.iso κ).symm Y ≤ ((B.iso κ').symm S').tensorLiouvilleDef_10 t :=
      (B.iso κ).symm.le_symm_apply
    have h2 : B.polynomial_rings_le_of_nat_deg_lem t Y ≤ S' ↔ ((B.iso κ).symm Y).map t ≤ (B.iso κ').symm S' :=
      (B.iso κ').le_symm_apply.symm
    rw [h1, h2]
    exact Submodule.map_le_iff_le_comap.symm
  have h_det_ne_zero_hyp_60 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → B.core_arithmetic_eq_of_prime_lem_4 t S' ⊓ B.T.o.pow κ ∈ B.T.C κ := by
    intro κ κ' _ _ t S' hS'
    rw [inf_comm]
    exact B.prop_fld_2102 t _ Closed2.convex_measure_le_lem_3976 S' hS'
  have h_eq_hyp_322 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.core_arithmetic_eq_of_prime_lem_4 t S' ⊓ B.T.o.pow κ) ≤ B.core_arithmetic_eq_of_prime_lem_4 t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    have hU := h_det_ne_zero_hyp_60 t S' hS'
    refine le_inf ?_ ?_
    · rw [h_step_hyp_49662, ← complex_analytic_eq_lem_858 g t _ hU, a.val_iff_lem g (show B.polynomial_rings_le_of_nat_deg_lem t _ ∈ B.T.C κ' from B.prop_fld_2064 t _ hU) hS', ← h_step_hyp_49662]
      exact inf_le_left
    · have h := (a.val_iff_lem g hU Closed2.convex_measure_le_lem_3976).2 inf_le_right
      rwa [a.o g κ] at h
  have hcop : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.core_arithmetic_eq_of_prime_lem_4 t S' ⊓ B.T.o.pow κ) = B.core_arithmetic_eq_of_prime_lem_4 t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    refine le_antisymm (h_eq_hyp_322 g t S' hS') ?_
    have hS'' := a.mem g S' hS'
    have hV := h_det_ne_zero_hyp_60 t _ hS''
    have h1 := h_eq_hyp_322 g⁻¹ t _ hS''
    rw [a.convex_measure_mem_lem_4 g hS'] at h1
    rw [← a.convex_measure_iff_lem_10 g hV]
    exact (a.val_iff_lem g (a.mem g⁻¹ _ hV) (h_det_ne_zero_hyp_60 t S' hS')).2 h1
  let hom : Γ → l.N.toCoreArithmeticNs170.Hom l.N.toCoreArithmeticNs170 := fun g =>
    { app := fun κ _ =>
        { toFun := φ g κ
          map_sup' := fun X Y => SupHomClass.map_sup (φ g κ) X Y
          map_inf' := fun X Y => InfHomClass.map_inf (φ g κ) X Y
          map_top' := TopHomClass.map_top (φ g κ)
          map_bot' := BotHomClass.map_bot (φ g κ) }
      core_arithmetic_eq_lem_4674 := by
        intro κ κ' _ _ t X
        change φ g κ' (X.map t) = (φ g κ X).map t
        apply l.above.injective
        rw [hφ, l.map, l.map, hφ, a.sup g _ (show B.polynomial_rings_le_of_nat_deg_lem t (l.above X) ∈ B.T.C κ' from B.prop_fld_2064 t _ (hC X)) _ WittSubspaceNs538.core_arithmetic_mem_of_matrix_lem_40, complex_analytic_eq_lem_858 g t _ (hC X),
          polynomial_rings_le_of_mvpoly_poly_lem_152]
      matrix_fld_26 := by
        intro κ κ' _ _ t X
        change φ g κ (X.tensorLiouvilleDef_10 t) = (φ g κ' X).tensorLiouvilleDef_10 t
        apply l.above.injective
        rw [hφ, l.comap, l.comap, hφ, hcop g t _ (hC X)] }
  refine ⟨{ hom := hom, one := ?_, mul := ?_, matrixLinearDef_900 := ?_ }, ?_⟩
  · intro κ _ X
    change φ 1 κ X = X
    apply l.above.injective
    rw [hφ, a.one _ (hC X)]
  · intro g g' κ _ X
    change φ (g * g') κ X = φ g κ (φ g' κ X)
    apply l.above.injective
    rw [hφ, hφ, hφ, a.mul g g' _ (hC X)]
  · intro g κ _ X
    change ConvexMeasureNs826.matrixLinearDef_900 (φ g κ X) = ConvexMeasureNs826.matrixLinearDef_900 X
    rw [l.matrixLinearDef_900, l.matrixLinearDef_900, hφ]
    have h := a.rel g _ (hC X) _ (WittSubspaceNs538.core_arithmetic_mem_of_matrix_lem_40 (T := B.T) (ι := κ))
    rw [polynomial_rings_le_of_mvpoly_poly_lem_152] at h
    exact congrArg ENNReal.toReal h
  · intro g κ _ X
    exact hφ g X

theorem matrix_linear_eq_lem_13624 {N : ConvexMeasureNs826.{0} O} {N' : ConvexMeasureNs826.{0} (O ⧸ 𝔓)} (e : ConvexMeasureNs826.ArtinGaloisNs748 N N')
    (coreArithmeticDef_1432 : ConvexMeasureNs826.ConvexMeasureNs1594 Γ N) :
    ∃ h_step_hyp_2790 : ConvexMeasureNs826.ConvexMeasureNs1594 Γ N', ∀ (g : Γ) {κ : Type} [Fintype κ] (X : N.Sub κ),
      e.app κ ((coreArithmeticDef_1432.hom g).app κ X) = (h_step_hyp_2790.hom g).app κ (e.app κ X) := by
  have hlift : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (O ⧸ 𝔓)),
      ∃ t₀ : Matrix κ ι O, t₀.map (algebraMap O (O ⧸ 𝔓)) = t := by
    intro ι κ _ _ t
    refine ⟨fun i j => (Ideal.Quotient.mk_surjective (t i j)).choose, ?_⟩
    ext i j
    simp only [Matrix.map_apply, Ideal.Quotient.algebraMap_eq]
    exact (Ideal.Quotient.mk_surjective (t i j)).choose_spec
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (A : N'.Sub ι),
      (e.app κ).symm (A.map (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app ι).symm A).map t₀ := by
    intro ι κ _ _ t₀ A
    rw [OrderIso.symm_apply_eq, e.core_arithmetic_eq_lem_4674, OrderIso.apply_symm_apply]
  have mvpoly_poly_supp_mem_lem_114 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (B : N'.Sub κ),
      (e.app ι).symm (B.tensorLiouvilleDef_10 (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app κ).symm B).tensorLiouvilleDef_10 t₀ := by
    intro ι κ _ _ t₀ B
    rw [OrderIso.symm_apply_eq, e.matrix_fld_26, OrderIso.apply_symm_apply]
  let h : Γ → N'.toCoreArithmeticNs170.Hom N'.toCoreArithmeticNs170 := fun g =>
    { app := fun ι _ =>
        { toFun := fun A => e.app ι ((coreArithmeticDef_1432.hom g).app ι ((e.app ι).symm A))
          map_sup' := fun A B => by
            change e.app ι ((coreArithmeticDef_1432.hom g).app ι ((e.app ι).symm (A ⊔ B))) = _
            rw [SupHomClass.map_sup, SupHomClass.map_sup, SupHomClass.map_sup]
          map_inf' := fun A B => by
            change e.app ι ((coreArithmeticDef_1432.hom g).app ι ((e.app ι).symm (A ⊓ B))) = _
            rw [InfHomClass.map_inf, InfHomClass.map_inf, InfHomClass.map_inf]
          map_top' := by
            change e.app ι ((coreArithmeticDef_1432.hom g).app ι ((e.app ι).symm ⊤)) = ⊤
            rw [TopHomClass.map_top, TopHomClass.map_top, TopHomClass.map_top]
          map_bot' := by
            change e.app ι ((coreArithmeticDef_1432.hom g).app ι ((e.app ι).symm ⊥)) = ⊥
            rw [BotHomClass.map_bot, BotHomClass.map_bot, BotHomClass.map_bot] }
      core_arithmetic_eq_lem_4674 := by
        intro ι κ _ _ t A
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app κ ((coreArithmeticDef_1432.hom g).app κ ((e.app κ).symm (A.map _))) =
          (e.app ι ((coreArithmeticDef_1432.hom g).app ι ((e.app ι).symm A))).map _
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, (coreArithmeticDef_1432.hom g).core_arithmetic_eq_lem_4674, e.core_arithmetic_eq_lem_4674]
      matrix_fld_26 := by
        intro ι κ _ _ t B
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app ι ((coreArithmeticDef_1432.hom g).app ι ((e.app ι).symm (B.tensorLiouvilleDef_10 _))) =
          (e.app κ ((coreArithmeticDef_1432.hom g).app κ ((e.app κ).symm B))).tensorLiouvilleDef_10 _
        rw [mvpoly_poly_supp_mem_lem_114, (coreArithmeticDef_1432.hom g).matrix_fld_26, e.matrix_fld_26] }
  refine ⟨{ hom := h, one := ?_, mul := ?_, matrixLinearDef_900 := ?_ }, ?_⟩
  · intro ι _ A
    show e.app ι ((coreArithmeticDef_1432.hom 1).app ι ((e.app ι).symm A)) = A
    rw [coreArithmeticDef_1432.one, OrderIso.apply_symm_apply]
  · intro g g' ι _ A
    show e.app ι ((coreArithmeticDef_1432.hom (g * g')).app ι ((e.app ι).symm A)) =
      e.app ι ((coreArithmeticDef_1432.hom g).app ι ((e.app ι).symm (e.app ι ((coreArithmeticDef_1432.hom g').app ι ((e.app ι).symm A)))))
    rw [coreArithmeticDef_1432.mul, OrderIso.symm_apply_apply]
  · intro g ι _ A
    show ConvexMeasureNs826.matrixLinearDef_900 (e.app ι ((coreArithmeticDef_1432.hom g).app ι ((e.app ι).symm A))) = ConvexMeasureNs826.matrixLinearDef_900 A
    rw [e.prop_fld_1656, coreArithmeticDef_1432.matrixLinearDef_900, ← e.prop_fld_1656, OrderIso.apply_symm_apply]
  · intro g κ _ X
    show _ = e.app κ ((coreArithmeticDef_1432.hom g).app κ ((e.app κ).symm (e.app κ X)))
    rw [OrderIso.symm_apply_apply]

end ArtinDedekindLSeries.ArtinGaloisNs748
