module
public import Proofs.MatrixLinear.ArtinGaloisNs748ConvexMeasureEq

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville AnalyticZeroFree.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]


namespace CoreArithmeticNs1264

variable {B : TensorLiouvilleNs6 𝔽 O M P 𝔓}

def coreArithmeticDef_1458 (l : MatrixLinearNs1534 B) : WittSubspaceNs538.Lift B.T O where
  M := l.N
  above := l.above
  range := l.range
  matrixLinearDef_900 := l.matrixLinearDef_900
  map t X := by
    have h := l.map (toCoreArithmeticNs16 t) X
    have h2 : B.polynomial_rings_le_of_nat_deg_lem (toCoreArithmeticNs16 t) (l.above X) = (l.above X).map t := by
      unfold TensorLiouvilleNs6.polynomial_rings_le_of_nat_deg_lem; rw [B.iso_map, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h
  comap t X := by
    have h := l.comap (toCoreArithmeticNs16 t) X
    have h2 : B.core_arithmetic_eq_of_prime_lem_4 (toCoreArithmeticNs16 t) (l.above X) = (l.above X).tensorLiouvilleDef_10 t := by
      unfold TensorLiouvilleNs6.core_arithmetic_eq_of_prime_lem_4; rw [B.matrix_fld_22, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h

theorem core_arithmetic_eq_lem_21424 (l : MatrixLinearNs1534 B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    ∃ X : l.N.Sub κ, l.above X = B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S) := by
  have hp := (B.prop_fld_224 S).1
  exact (l.range _).2 ⟨WittSubspaceNs538.core_arithmetic_le_lem_2632 hp.1, le_sup_right, WittSubspaceNs538.convex_measure_prop_of_matrix_lem_32 hp.2.1⟩

def IsSchemesCurvesNeZeroPred (l : MatrixLinearNs1534 B) {κ : Type} [Fintype κ] (S : M.Sub κ) : l.N.Sub κ :=
  Classical.choose (core_arithmetic_eq_lem_21424 l S)

theorem core_arithmetic_eq_lem_21762 (l : MatrixLinearNs1534 B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    l.above (IsSchemesCurvesNeZeroPred l S) = B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S) :=
  Classical.choose_spec (core_arithmetic_eq_lem_21424 l S)

theorem finrank_le_lem_160 (l : MatrixLinearNs1534 B) {κ : Type} [Fintype κ] {S : M.Sub κ} {X : l.N.Sub κ}
    (h : l.above X = B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S)) : IsSchemesCurvesNeZeroPred l S = X :=
  l.above.injective ((core_arithmetic_eq_lem_21762 l S).trans h.symm)

theorem mono_eq_lem_90 (l : MatrixLinearNs1534 B) {κ : Type} [Fintype κ] : Monotone (IsSchemesCurvesNeZeroPred l (κ := κ)) := by
  intro S S' h
  rw [← l.above.le_iff_le, core_arithmetic_eq_lem_21762, core_arithmetic_eq_lem_21762]
  exact sup_le_sup_right (B.IsPolynomialRingsExistsPred102.monotone h) _

theorem core_arithmetic_eq_lem_3962 {κ : Type} [Fintype κ] (A : B.T.Sub κ) : B.T.artinGaloisDef_56 (B.T.coreArithmeticDef_804 1 A) = B.T.artinGaloisDef_56 A := by
  unfold Closed2.artinGaloisDef_56 Closed2.coreArithmeticDef_804
  rw [CoreArithmeticNs3730.matrix_linear_eq_lem_12718]

theorem core_arithmetic_eq_lem_25734 {R' : Type} [CommRing R'] {N : ConvexMeasureNs826.{0} R'} {κ : Type} [Fintype κ] (X Y : N.Sub κ) :
    N.rel X Y = ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 (X ⊔ Y) - ConvexMeasureNs826.matrixLinearDef_900 Y) := by
  rw [ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]

theorem core_arithmetic_eq_lem_12446 (l : MatrixLinearNs1534 B) {κ : Type} [Fintype κ] (X Y : l.N.Sub κ) :
    l.N.rel X Y = B.T.rel (l.above X) (l.above Y) := by
  have hs : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := (coreArithmeticDef_1458 l).matrix_eq_lem_2522 X Y
  have hY : WittSubspaceNs538.low B.T κ ≤ l.above Y := (coreArithmeticDef_1458 l).abs_le_lem_1646 Y
  have h_eq_hyp_3738 : l.above X ≤ B.T.o.pow κ := (coreArithmeticDef_1458 l).convex_measure_le_lem_2962 X
  have h_step_hyp_59658 : l.above Y ≤ B.T.o.pow κ := (coreArithmeticDef_1458 l).convex_measure_le_lem_2962 Y
  have hXY : l.above Y ≤ l.above X ⊔ l.above Y := le_sup_right
  have matrix_linear_le_lem_250 := B.T.rel_add hY hXY
  have hne1 : B.T.rel (l.above X ⊔ l.above Y) (l.above Y) ≠ ⊤ :=
    ne_top_of_le_ne_top (WittSubspaceNs538.matrix_ne_lem_6 (sup_le h_eq_hyp_3738 h_step_hyp_59658))
      (CoreArithmeticNs3730.convex_measure_le_lem_3936 _ _ hY)
  have hne2 : B.T.rel (l.above Y) (WittSubspaceNs538.low B.T κ) ≠ ⊤ :=
    WittSubspaceNs538.matrix_ne_lem_6 h_step_hyp_59658
  rw [core_arithmetic_eq_lem_25734, l.matrixLinearDef_900, l.matrixLinearDef_900, hs]
  unfold Closed2.artinGaloisDef_56
  change ENNReal.ofReal ((B.T.rel (l.above X ⊔ l.above Y) (WittSubspaceNs538.low B.T κ)).toReal -
    (B.T.rel (l.above Y) (WittSubspaceNs538.low B.T κ)).toReal) = _
  rw [matrix_linear_le_lem_250, ENNReal.toReal_add hne1 hne2, add_sub_cancel_right, ENNReal.ofReal_toReal hne1, CoreArithmeticNs3730.matrix_linear_eq_lem_12718]

theorem core_arithmetic_eq_lem_20618 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {N₁ : ConvexMeasureNs826.{0} R₁} {N₂ : ConvexMeasureNs826.{0} R₂}
    {κ : Type} [Fintype κ] (f : N₁.Sub κ → N₂.Sub κ) (hs : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y)
    (hl : ∀ X, ConvexMeasureNs826.matrixLinearDef_900 (f X) = ConvexMeasureNs826.matrixLinearDef_900 X) (X Y : N₁.Sub κ) : N₂.rel (f X) (f Y) = N₁.rel X Y := by
  rw [core_arithmetic_eq_lem_25734, core_arithmetic_eq_lem_25734, ← hs, hl, hl]

theorem core_arithmetic_prop_lem_496 (hP : ((P : ℕ) : O) ∈ 𝔓) [𝔓.IsMaximal] (ι' : O ⧸ 𝔓 →+* PrimeZmodPrimeStruct P) :
    @Algebra.IsAlgebraic (O ⧸ 𝔓) (PrimeZmodPrimeStruct P) _ _ ι'.toAlgebra := by
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  letI : Algebra (O ⧸ 𝔓) (PrimeZmodPrimeStruct P) := ι'.toAlgebra
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : CharP (O ⧸ 𝔓) P := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hP)
  letI := ZMod.algebra (O ⧸ 𝔓) P
  haveI : IsScalarTower (ZMod P) (O ⧸ 𝔓) (PrimeZmodPrimeStruct P) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ZMod P) (L := O ⧸ 𝔓) (A := PrimeZmodPrimeStruct P)

theorem core_arithmetic_eq_lem_15632 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂] {N₁ : ConvexMeasureNs826.{0} R₁}
    {N₂ : ConvexMeasureNs826.{0} R₂} (e : ConvexMeasureNs826.ArtinGaloisNs748 N₁ N₂) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : N₁.Sub κ)
    (Y : N₁.Sub κ') : e.app _ (X.convex_measure_eq_lem_4092 Y) = (e.app κ X).convex_measure_eq_lem_4092 (e.app κ' Y) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, OrderIso.map_inf, e.matrix_fld_26, e.matrix_fld_26]
  congr 2 <;> ext i j <;> simp [IsCoreArithmeticExistsPred526]

end CoreArithmeticNs1264

theorem abelian_heights_prop_of_mvpoly_poly_lem_34 (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) (ι : O →+* PrimeZmodPrimeStruct P) (det_exists_lem_30 : RingHom.ker ι = 𝔓) [𝔓.IsMaximal]
    (a : B.T.ConvexMeasureNs1594 Γ) (AlgClosureLoc2 : ConvexMeasureNs826.ConvexMeasureNs1594 Γ M)
    (h_step_hyp_40868 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), a.app g (B.IsPolynomialRingsExistsPred102 S) = B.IsPolynomialRingsExistsPred102 ((AlgClosureLoc2.hom g).app κ S))
    (complex_analytic_eq_lem_858 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.polynomial_rings_le_of_nat_deg_lem t S) = B.polynomial_rings_le_of_nat_deg_lem t (a.app g S)) :
    ∃ (R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)) (Z : CoreArithmeticNs2216 B ι R) (matrixLinearDef_978 : ConvexMeasureNs826.ConvexMeasureNs1594 Γ R),
      ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), Z.red ((AlgClosureLoc2.hom g).app κ S) = (matrixLinearDef_978.hom g).app κ (Z.red S) := by
  classical
  obtain ⟨l⟩ := core_arithmetic_eq_lem_13986 B
  obtain ⟨N', ⟨e⟩⟩ := matrix_linear_nonempty_of_matrix_surj_lem (𝔓 := 𝔓) l.N l.matrix_linear_eq_zero_of_det_lem
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have hmem : ∀ a ∈ 𝔓, ι a = 0 := fun a ha => by rw [← RingHom.mem_ker, det_exists_lem_30]; exact ha
  let ι' : O ⧸ 𝔓 →+* PrimeZmodPrimeStruct P := Ideal.Quotient.lift 𝔓 ι hmem
  letI : Algebra (O ⧸ 𝔓) (PrimeZmodPrimeStruct P) := ι'.toAlgebra
  have hP : ((P : ℕ) : O) ∈ 𝔓 := det_exists_lem_30 ▸ AnalyticZeroFree.Field.prime_mem_lem_20 ι
  haveI : Algebra.IsAlgebraic (O ⧸ 𝔓) (PrimeZmodPrimeStruct P) := CoreArithmeticNs1264.core_arithmetic_prop_lem_496 hP ι'
  obtain ⟨R, ⟨complexAnalyticDef_134⟩⟩ := ConvexMeasureNs826.artin_galois_nonempty_lem_12 (K := O ⧸ 𝔓) (K' := PrimeZmodPrimeStruct P) N'
  obtain ⟨coreArithmeticDef_1432, haN⟩ := l.convex_measure_eq_lem_5202 a complex_analytic_eq_lem_858
  obtain ⟨h_step_hyp_2790, h_step_hyp_54410⟩ := matrix_linear_eq_lem_13624 e coreArithmeticDef_1432
  obtain ⟨matrixLinearDef_978, h_mem_hyp_1580⟩ := complexAnalyticDef_134.convex_measure_eq_lem_5202 h_step_hyp_2790
  have hcomp : ∀ {κ κ' : Type} (t : Matrix κ' κ O),
      (t.map (algebraMap O (O ⧸ 𝔓))).map (algebraMap (O ⧸ 𝔓) (PrimeZmodPrimeStruct P)) = t.map ι := by
    intro κ κ' t
    rw [Matrix.map_map]
    congr 1
  have h_step_hyp_59824 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A C : B.T.Sub κ),
      B.polynomial_rings_le_of_nat_deg_lem t (A ⊔ C) = B.polynomial_rings_le_of_nat_deg_lem t A ⊔ B.polynomial_rings_le_of_nat_deg_lem t C := by
    intro κ κ' _ _ t A C
    unfold TensorLiouvilleNs6.polynomial_rings_le_of_nat_deg_lem
    rw [OrderIso.map_sup, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, OrderIso.map_sup]
  have h_step_hyp_40288 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      B.polynomial_rings_le_of_nat_deg_lem t (WittSubspaceNs538.low B.T κ) ≤ WittSubspaceNs538.low B.T κ' := by
    intro κ κ' _ _ t
    have h := l.map t ⊥
    have hb : ∀ {μ : Type} [Fintype μ], l.above (⊥ : l.N.Sub μ) = WittSubspaceNs538.low B.T μ :=
      fun {μ} _ => (CoreArithmeticNs1264.coreArithmeticDef_1458 l).matrix_eq_lem_1676
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_58, hb, hb] at h
    exact h ▸ le_sup_left
  have h_step_hyp_58580 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      l.above ((CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l S).map t) = B.polynomial_rings_le_of_nat_deg_lem t (B.IsPolynomialRingsExistsPred102 S) ⊔ WittSubspaceNs538.low B.T κ' := by
    intro κ κ' _ _ t S
    rw [l.map, CoreArithmeticNs1264.core_arithmetic_eq_lem_21762]
    change B.polynomial_rings_le_of_nat_deg_lem t (B.IsPolynomialRingsExistsPred102 S ⊔ WittSubspaceNs538.low B.T κ) ⊔ _ = _
    rw [h_step_hyp_59824, sup_assoc, sup_eq_right.2 (h_step_hyp_40288 t)]
  have h_eq_hyp_3330 : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), ConvexMeasureNs826.matrixLinearDef_900 (complexAnalyticDef_134.app κ (e.app κ X)) = ConvexMeasureNs826.matrixLinearDef_900 X :=
    fun X => by rw [complexAnalyticDef_134.prop_fld_1656, e.prop_fld_1656]
  have hR : R.mass_2 = 1 := by
    have h1 : complexAnalyticDef_134.app Unit (e.app Unit (⊤ : l.N.Sub Unit)) = ⊤ := by
      rw [OrderIso.map_top]; exact (complexAnalyticDef_134.app Unit).map_top'
    have h2 := h_eq_hyp_3330 (⊤ : l.N.Sub Unit)
    rw [h1] at h2
    unfold ConvexMeasureNs826.mass_2
    rw [h2]
    exact l.mass_2
  let red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toCoreArithmeticNs170.Sub κ := fun {κ} _ =>
    ⟨fun S => complexAnalyticDef_134.app κ (e.app κ (CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l S)),
      fun S S' h => OrderHomClass.mono (complexAnalyticDef_134.app κ) ((e.app κ).monotone (CoreArithmeticNs1264.mono_eq_lem_90 l h))⟩
  have h_step_hyp_26672 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), red S = complexAnalyticDef_134.app κ (e.app κ (CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l S)) :=
    fun _ => rfl
  have h_step_hyp_30630 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      (red S).map (t.map ι) = complexAnalyticDef_134.app κ' (e.app κ' ((CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l S).map t)) := by
    intro κ κ' _ _ t S
    rw [e.core_arithmetic_eq_lem_4674, complexAnalyticDef_134.core_arithmetic_eq_lem_4674, hcomp, h_step_hyp_26672]
  have h_step_hyp_34486 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), ConvexMeasureNs826.matrixLinearDef_900 (M := R) (red S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
    intro κ _ S
    rw [h_step_hyp_26672, h_eq_hyp_3330, l.matrixLinearDef_900, CoreArithmeticNs1264.core_arithmetic_eq_lem_21762, CoreArithmeticNs1264.core_arithmetic_eq_lem_3962, (B.prop_fld_224 S).2]
  refine ⟨R,
    { ker := det_exists_lem_30
      val_fld_6486 := hR
      red := red
      convex_measure_eq_lem_6836 := h_step_hyp_34486
      witt_subspace_eq_lem_2762 := ?_
      matrix_linear_eq_of_finrank_lem_2 := ?_
      convex_measure_le_of_matrix_lem_34 := ?_
      prop_fld_1956 := ?_
      prop_fld_2214 := ?_ }, matrixLinearDef_978, ?_⟩
  · by_contra h
    have hlt := ConvexMeasureNs826.tendsto_mono_exists_lem_2 (M := R) (lt_of_le_of_ne le_top h)
    rw [h_step_hyp_34486] at hlt
    have h1 : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : M.Sub Unit) = 1 := B.convex_measure_eq_lem_1214
    have h2 : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : R.Sub Unit) = 1 := hR
    linarith
  · intro κ κ' _ _ S S'
    rw [h_step_hyp_26672, h_step_hyp_26672, h_step_hyp_26672, ← complexAnalyticDef_134.matrix_linear_eq_lem_1308, ← CoreArithmeticNs1264.core_arithmetic_eq_lem_15632]
    congr 2
    apply CoreArithmeticNs1264.finrank_le_lem_160
    have ho : l.above (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 (CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l S) (CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l S')) =
        (l.above (CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l S)).convex_measure_eq_lem_4092 (l.above (CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l S')) :=
      (CoreArithmeticNs1264.coreArithmeticDef_1458 l).witt_subspace_eq_lem_242 _ _
    have hw : B.T.coreArithmeticDef_804 1 ((B.IsPolynomialRingsExistsPred102 S).convex_measure_eq_lem_4092 (B.IsPolynomialRingsExistsPred102 S')) =
        (B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S)).convex_measure_eq_lem_4092 (B.T.coreArithmeticDef_804 1 (B.IsPolynomialRingsExistsPred102 S')) := by
      show _ ⊔ WittSubspaceNs538.low B.T (κ ⊕ κ') = (_ ⊔ WittSubspaceNs538.low B.T κ).convex_measure_eq_lem_4092 (_ ⊔ WittSubspaceNs538.low B.T κ')
      rw [WittSubspaceNs538.witt_subspace_ne_lem_30, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_3912]
    rw [ho, CoreArithmeticNs1264.core_arithmetic_eq_lem_21762, CoreArithmeticNs1264.core_arithmetic_eq_lem_21762,
      ← hw, B.prop_fld_1888]
  · intro κ κ' _ _ t S
    rw [h_step_hyp_30630, h_step_hyp_26672]
    refine OrderHomClass.mono (complexAnalyticDef_134.app κ') ((e.app κ').monotone ?_)
    rw [← l.above.le_iff_le, h_step_hyp_58580, CoreArithmeticNs1264.core_arithmetic_eq_lem_21762]
    exact sup_le_sup_right (B.convex_measure_eq_of_matrix_lem_88 t S) _
  · intro κ κ' _ _ t S
    rw [h_step_hyp_30630, h_step_hyp_26672]
    rw [CoreArithmeticNs1264.core_arithmetic_eq_lem_20618 (fun X => complexAnalyticDef_134.app κ' (e.app κ' X))
      (fun X Y => by rw [OrderIso.map_sup]; exact (complexAnalyticDef_134.app κ').map_sup' _ _) h_eq_hyp_3330, CoreArithmeticNs1264.core_arithmetic_eq_lem_12446, h_step_hyp_58580, CoreArithmeticNs1264.core_arithmetic_eq_lem_21762]
    exact CoreArithmeticNs3730.convex_measure_le_lem_2880 _ _ _ _
  · intro κ κ' _ _ t S
    rw [h_step_hyp_30630, h_eq_hyp_3330, l.matrixLinearDef_900, h_step_hyp_58580]
    exact CoreArithmeticNs1264.core_arithmetic_eq_lem_3962 _
  · intro g κ _ S
    change complexAnalyticDef_134.app κ (e.app κ (CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l ((AlgClosureLoc2.hom g).app κ S))) =
      (matrixLinearDef_978.hom g).app κ (complexAnalyticDef_134.app κ (e.app κ (CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l S)))
    have hx : CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l ((AlgClosureLoc2.hom g).app κ S) = (coreArithmeticDef_1432.hom g).app κ (CoreArithmeticNs1264.IsSchemesCurvesNeZeroPred l S) := by
      apply CoreArithmeticNs1264.finrank_le_lem_160
      rw [haN, CoreArithmeticNs1264.core_arithmetic_eq_lem_21762]
      change a.app g (B.IsPolynomialRingsExistsPred102 S ⊔ WittSubspaceNs538.low B.T κ) = B.IsPolynomialRingsExistsPred102 _ ⊔ WittSubspaceNs538.low B.T κ
      rw [a.sup g _ (B.prop_fld_224 S).1.1 _ WittSubspaceNs538.core_arithmetic_mem_of_matrix_lem_40, h_step_hyp_40868, a.convex_measure_mem_lem_80]
    rw [hx, h_step_hyp_54410, h_mem_hyp_1580]

end ArtinDedekindLSeries.ArtinGaloisNs748
