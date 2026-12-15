import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Cone Genus PolynomialRingsNs50

variable {g n : ℕ}

private theorem artin_galois_prop_lem_412 (polynomial_rings_eq_lem_148 : Genus.IdealCoeffStruct) {R : Type} [CommRing R] {C C' C'' : CoreArithmeticNs2430 R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.MatrixLinearNs62 C' μ Φ) (h' : C'.MatrixLinearNs62 C'' ν Ψ) : C.MatrixLinearNs62 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((polynomial_rings_eq_lem_148 R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem artin_galois_prop_lem_2272 (polynomial_rings_eq_lem_148 : Genus.IdealCoeffStruct) {R : Type} [CommRing R] {C C' : CoreArithmeticNs2430 R g}
    (h : C.ring = C'.ring) : C.MatrixLinearNs62 C' 1 AlgEquiv.refl :=
  ⟨(polynomial_rings_eq_lem_148 R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private def coreArithmeticDef_2200 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') : R⸨X⸩ →+ R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private theorem artin_galois_le_of_inj_lem (hb : MatrixLinearNs1716) {R K : Type} [CommRing R] [CommRing K] (α : R →+* K)
    (hα : Function.Injective α) {A B : CoreArithmeticNs2430 R g} (hA : A.CoreArithmeticModelNs) (hB : B.CoreArithmeticModelNs)
    (h : (A.map α).ring ≤ (B.map α).ring) : A.ring ≤ B.ring := by
  rw [CoreArithmeticNs2430.ring, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have hmem : (A.f j).map α ∈ (B.map α).ring :=
    h (((hb R g A hA).2.2.2.2.2.1 K α).2.2.2.1 _ (Algebra.subset_adjoin ⟨j, rfl⟩))
  have h_eq_hyp_1406 := ((hb R g B hB).2.2.2.2.2.1 K α).1
  have e1 := ((hb K g (B.map α) h_eq_hyp_1406).1 _).1 hmem
  have hinj : Function.Injective (coreArithmeticDef_2200 α) := by
    intro a b hab
    ext n
    exact hα (congrArg (fun y : K⸨X⸩ => y.coeff n) hab)
  refine ((hb R g B hB).1 _).2 (hinj ?_)
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine e1.trans (finsum_congr fun l => ?_)
  ext n
  simp [coreArithmeticDef_2200, CoreArithmeticNs2430.map]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (MvPolynomial.aeval y p) = MvPolynomial.aeval (f ∘ y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem artin_galois_exists_of_ideal_lem_6 (cells : ConvexMeasureNs20) {O' K' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O'] [Field K'] [Algebra O' K']
    [IsFractionRing O' K'] (hg : 0 < g) (h_step_hyp_47216 : IsUnit (small g : O')) {D : CoreArithmeticNs2430 O' g} (hD : D.CoreArithmeticModelNs) :
    ∃ (D' : CoreArithmeticNs2430 O' g) (Φ : O'⸨X⸩ ≃ₐ[O'] O'⸨X⸩), D'.CoreArithmeticModelNs ∧ D'.PolynomialRingsNs74 ∧ IsUnit D'.matrix_linear_eq_lem_128 ∧ D.MatrixLinearNs62 D' 1 Φ := by
  have hb := cells.core_arithmetic_eq_lem_24118.val_fld_5560
  have polynomial_rings_eq_lem_148 := cells.core_arithmetic_eq_lem_24118.val_fld_4804
  set α := algebraMap O' K'
  have hα : Function.Injective α := IsFractionRing.injective O' K'
  have h_step_hyp_12852 := ((hb O' g D hD).2.2.2.2.2.1 K' α).1
  obtain ⟨D₁, h_le_hyp_11480, h_eq_hyp_6194, h_step_hyp_56470⟩ := cells.model O' K' g (D.map α) hg h_step_hyp_12852
    (fun j hj => ⟨(D.map α).f j, Algebra.subset_adjoin ⟨j, rfl⟩, (hb K' g _ h_step_hyp_12852).2.1 j hj.1,
      fun n => RingHom.mem_range.2 ⟨_, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => by rw [one_smul]; exact RingHom.mem_range.2 ⟨_, rfl⟩⟩)
  have heq : D.ring = D₁.ring := le_antisymm (artin_galois_le_of_inj_lem hb α hα hD h_le_hyp_11480 h_eq_hyp_6194.ge)
    (artin_galois_le_of_inj_lem hb α hα h_le_hyp_11480 hD h_eq_hyp_6194.le)
  obtain ⟨b, D', h_exists_hyp_20⟩ := cells.matrix_linear_prop_of_ideal_matrix_lem O' g D₁ hg h_step_hyp_47216 h_le_hyp_11480 h_step_hyp_56470
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := h_exists_hyp_20
  have h := artin_galois_prop_lem_412 polynomial_rings_eq_lem_148 (artin_galois_prop_lem_2272 polynomial_rings_eq_lem_148 heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem artin_galois_eq_lem_9782 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : SchemesCurvesNs12 R g n) :
    (M.map ρ).wittSubspaceDef_20 = ρ ∘ M.wittSubspaceDef_20 := by
  funext p
  cases p <;> rfl

private theorem artin_galois_eq_lem_2452 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (M : SchemesCurvesNs12 R g n) : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := rfl

private theorem artin_galois_prop_lem_3064 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M : SchemesCurvesNs12 R g n}
    (h : M.ArtinGaloisNs20) : (M.map ρ).ArtinGaloisNs20 := by
  intro L _ _ ρ₀
  rw [artin_galois_eq_lem_2452]
  simpa using h L (ρ₀.comp ρ)

private theorem matrix_linear_prop_lem_74 (hb : MatrixLinearNs1716) (hml : WittSubspaceStruct34) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] (ρ : R →+* R') {M : SchemesCurvesNs12 R g n} {S₀ : Finset ℕ} (h : M.IsForm S₀) : (M.map ρ).IsForm S₀ :=
  ⟨⟨((hb R g M.toCoreArithmeticNs2430 h.1.1).2.2.2.2.2.1 R' ρ).1,
    fun j w hw => by show ρ (M.c j w) = 0; rw [h.1.2.1 j w hw, map_zero],
    ((hb R g M.toCoreArithmeticNs2430 h.1.1).2.2.2.2.2.1 R' ρ).2.2.1 h.1.2.2.1, h.1.2.2.2⟩,
    ((hml R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩

private theorem artin_galois_eq_lem_3502 {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → WittSubspaceNs16 n}
    {cell : Fin Q.r → Finset ℕ} (hQ : ArtinGaloisNs138 g n S₀ Q co cell) {M M' : SchemesCurvesNs12 L g n} {μ : Lˣ}
    (hs : M.CoreArithmeticNs2712 μ M') : M'.wittSubspaceDef_20 ∘ co = Q.tensorLiouvilleDef_6 (μ : L) (M.wittSubspaceDef_20 ∘ co) := by
  funext p
  simp only [Function.comp_apply, System.tensorLiouvilleDef_6]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem artin_galois_prop_lem_1098 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M M' : SchemesCurvesNs12 R g n}
    {μ : Rˣ} (hs : M.CoreArithmeticNs2712 μ M') : (M.map ρ).CoreArithmeticNs2712 (Units.map (ρ : R →* R') μ) (M'.map ρ) := by
  refine ⟨hs.1, fun p => ?_⟩
  rw [artin_galois_eq_lem_9782, artin_galois_eq_lem_9782, Function.comp_apply, Function.comp_apply, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem artin_galois_prop_lem_282 {R : Type} [CommRing R] {M M' : SchemesCurvesNs12 R g n} {μ : Rˣ} (hs : M.CoreArithmeticNs2712 μ M') :
    M'.CoreArithmeticNs2712 μ⁻¹ M := by
  refine ⟨hs.1.symm, fun p => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem artin_galois_mem_lem_622 (hml : WittSubspaceStruct34) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → WittSubspaceNs16 n} {cell : Fin Q.r → Finset ℕ} (hQ : ArtinGaloisNs138 g n S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {M M' : SchemesCurvesNs12 L g n} (hM : M.IsForm S₀) (hM' : M'.IsForm S₀) {μ : Lˣ} (hs : M.CoreArithmeticNs2712 μ M')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.forms (M.wittSubspaceDef_20 ∘ co)) :
    (z.1, Q.tensorLiouvilleDef_6 (μ : L) z.2) ∈ Q.forms (M'.wittSubspaceDef_20 ∘ co) := by
  obtain ⟨b, D, h_exists_hyp_20, hDz⟩ := (hQ.forms L M hM z).1 hz
  obtain ⟨D', -, -, hDs, -, -⟩ := (hml L g n D hg h_exists_hyp_20.2.1).2.1 μ
  obtain ⟨b', hb'⟩ := (hml L g n M hg hM.2).2.2.2.2.1 μ M' D D' (cell z.1) b hs hDs h_exists_hyp_20
  refine (hQ.forms L M' hM' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact artin_galois_eq_lem_3502 hQ hDs

private theorem artin_galois_prop_lem_684 (hb : MatrixLinearNs1716) (hml : WittSubspaceStruct34) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → WittSubspaceNs16 n} {cell : Fin Q.r → Finset ℕ} (hQ : ArtinGaloisNs138 g n S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {M M' : SchemesCurvesNs12 E g n} (hM : M.IsForm S₀) (hM' : M'.IsForm S₀) {μ : Eˣ} (hs : M.CoreArithmeticNs2712 μ M')
    (h : Q.CombinatoricsGraphNs2 (M.wittSubspaceDef_20 ∘ co)) : Q.CombinatoricsGraphNs2 (M'.wittSubspaceDef_20 ∘ co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  rw [← Function.comp_assoc, ← artin_galois_eq_lem_9782] at hz
  have h1 := artin_galois_mem_lem_622 hml hg hQ (matrix_linear_prop_lem_74 hb hml hg ρ hM') (matrix_linear_prop_lem_74 hb hml hg ρ hM)
    (artin_galois_prop_lem_282 (artin_galois_prop_lem_1098 ρ hs)) hz
  rw [artin_galois_eq_lem_9782, Function.comp_assoc] at h1
  obtain ⟨z', hz', h_eq_hyp_7932⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.tensorLiouvilleDef_6 (μ : E) z'.2), artin_galois_mem_lem_622 hml hg hQ hM hM' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj h_eq_hyp_7932
  refine Prod.ext e1 (funext fun p => ?_)
  have matrix_linear_eq_lem_9940 := congrFun e2 p
  simp only [System.tensorLiouvilleDef_6, Function.comp_apply, map_mul, map_zpow₀] at matrix_linear_eq_lem_9940 ⊢
  rw [← matrix_linear_eq_lem_9940]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem artin_galois_eq_lem_836 : IsCoreArithmeticEqPred434 := by
  intro core_arithmetic_eq_lem_11594 matrix_linear_eq_lem_8968 hml _ g n S₀ Q co cell hg hQ F _ _ M S hM h_step_hyp_58940 E _ _ _ _ hsplit v core_arithmetic_eq_lem_15176 hW
  have hb := core_arithmetic_eq_lem_11594.cells.core_arithmetic_eq_lem_24118.val_fld_5560
  have hvu : v ∈ MatrixLinearNs110.InjSurjStruct E (Set.univ : Set (FinitePlace F)) := by
    rw [((core_arithmetic_eq_lem_11594.sums.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ MatrixLinearNs110.InjSurjStruct E {w} := ⟨w, rfl, hw⟩
  have h_step_hyp_60128 : w ∉ S := fun h_step_hyp_60128 => core_arithmetic_eq_lem_15176 ⟨w, h_step_hyp_60128, hw⟩
  have hcomp := (core_arithmetic_eq_lem_11594.sums.2.2.1 F E).2.2 w v hvw
  have h_ne_zero_hyp_1892 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_step_hyp_40134 : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.matrix_linear_le_lem_2140.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, h_le_hyp_4568, hiso⟩ := h_step_hyp_58940 w h_step_hyp_60128
  have h_step_hyp_57914 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, h_step_hyp_40134, inv_one]
    · simp [h_ne_zero_hyp_1892]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, zmodDef_48⟩ :=
    core_arithmetic_eq_lem_11594.discr_log_prime_le_lem F E w O hO v hvw
  have : CharZero L := charZero_of_injective_ringHom ι.injective
  have hθ : (τ.comp (algebraMap O' K')).comp ρ = (ι.comp (algebraMap F E)).comp O.subtype := by
    ext a
    have e1 := DFunLike.congr_fun h1 a
    have e2 := DFunLike.congr_fun h2 (a : F)
    simp only [RingHom.comp_apply] at e1 e2 ⊢
    rw [e1]
    exact e2
  set κ : F →+* L := ι.comp (algebraMap F E)
  set σ : O' →+* L := τ.comp (algebraMap O' K')
  have h_val_hyp_76 : (D.map ρ).CoreArithmeticModelNs := ((hml O g n D hg hD).2.2.2.2.2.2 O' ρ).1
  have h_step_hyp_42536 : IsUnit (small g : O') := by simpa using h_step_hyp_57914.map ρ
  obtain ⟨Dc, Φ, h_step_hyp_3686, h_step_hyp_28200, h_step_hyp_26260, h_step_hyp_12220⟩ := artin_galois_exists_of_ideal_lem_6 (K' := K') core_arithmetic_eq_lem_11594.cells hg h_step_hyp_42536 h_val_hyp_76.1
  have h_mem_hyp_2430 : ∀ i, ∃ p', IsWittSubspacePropPred52 Dc p' ∧ ∀ j, (D.map ρ).val i j = value_2 p' (Φ ((D.map ρ).f j)) := fun i =>
    (((matrix_linear_eq_lem_8968 O' g (D.map ρ).toCoreArithmeticNs2430 h_val_hyp_76.1).2 _ (h_val_hyp_76.2 i)).2.2.2.2.2 Dc 1 Φ h_step_hyp_3686 h_step_hyp_12220).1.exists
  choose coreArithmeticDef_584 h_step_hyp_45388 using h_mem_hyp_2430
  let contDerivSumDef : SchemesCurvesNs12 O' g n := ⟨Dc, coreArithmeticDef_584⟩
  have h_eq_hyp_6942 : contDerivSumDef.CoreArithmeticModelNs := ⟨h_step_hyp_3686, fun i => (h_step_hyp_45388 i).1⟩
  have h_eq_hyp_8544 : (D.map ρ).MatrixLinearNs62 contDerivSumDef 1 Φ := ⟨h_step_hyp_12220, fun i j => (h_step_hyp_45388 i).2 j⟩
  have h_step_hyp_41882 : contDerivSumDef.ArtinGaloisNs20 :=
    ((hml O' g n (D.map ρ) hg h_val_hyp_76).2.2.2.1 contDerivSumDef 1 Φ h_eq_hyp_6942 h_eq_hyp_8544).2.1 (artin_galois_prop_lem_3064 ρ h_le_hyp_4568)
  obtain ⟨Sc, hSc⟩ : contDerivSumDef.card_le_of_prime_lem_16 ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨h_step_hyp_3686.card, h_step_hyp_3686.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (contDerivSumDef.wittSubspaceDef_20 ∘ co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' contDerivSumDef Sc h_step_hyp_42536 h_eq_hyp_6942 h_step_hyp_28200 hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with h_le_hyp_2296
    have hic := (h_step_hyp_41882 _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra h_eq_hyp_2426
    apply hl
    have hm : MvPolynomial.aeval (contDerivSumDef.wittSubspaceDef_20 ∘ co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 h_eq_hyp_2426
    rw [h_le_hyp_2296, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨M₁, Φ₁, hM₁, hs, h_step_hyp_50402, h_step_hyp_55082⟩ := (hml F g n M hg hM.2).2.1 μ
  have h_step_hyp_34378 : M₁.IsForm S₀ := h_step_hyp_55082 S₀ hM
  have h_eq_hyp_3132 := (hml F g n M hg hM.2).2.2.2.2.2.2 L κ
  have h_eq_hyp_2916 := (hml F g n M₁ hg hM₁).2.2.2.2.2.2 L κ
  obtain ⟨h_step_hyp_43940, ha⟩ := h_eq_hyp_3132.2.2 M₁ μ Φ₁ hM₁ h_step_hyp_50402
  have prop_fld_2140 : (D.map O.subtype).CoreArithmeticModelNs := ((hml O g n D hg hD).2.2.2.2.2.2 F O.subtype).1
  obtain ⟨h_step_hyp_56054, hb'⟩ := h_eq_hyp_3132.2.2 _ μ Ψ prop_fld_2140 hiso
  rw [artin_galois_eq_lem_2452, ← hθ, ← artin_galois_eq_lem_2452] at hb'
  have h_eq_hyp_9786 := ((hml O' g n (D.map ρ) hg h_val_hyp_76).2.2.2.2.2.2 L σ)
  obtain ⟨h_step_hyp_20034, hc⟩ := h_eq_hyp_9786.2.2 contDerivSumDef 1 Φ h_eq_hyp_6942 h_eq_hyp_8544
  have h_eq_hyp_1850 := ((hml O' g n contDerivSumDef hg h_eq_hyp_6942).2.2.2.2.2.2 L σ).1
  have ha' := ((hml L g n (M.map κ) hg h_eq_hyp_3132.1).2.2.2.1 _ _ _ h_eq_hyp_2916.1 ha).1
  have val_fld_5668 := ((hml L g n (M₁.map κ) hg h_eq_hyp_2916.1).2.2.2.1 _ _ _ h_eq_hyp_3132.1 ha').2.2.2 _ _ _ h_eq_hyp_9786.1 hb'
  have hL := ((hml L g n (M₁.map κ) hg h_eq_hyp_2916.1).2.2.2.1 _ _ _ h_eq_hyp_9786.1 val_fld_5668).2.2.2 _ _ _ h_eq_hyp_1850 hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have h_eq_hyp_2134 := matrix_linear_prop_lem_74 hb hml hg κ h_step_hyp_34378
  have h_step_hyp_9502 : IsUnit (small g : L) := (Nat.cast_ne_zero.2 h_ne_zero_hyp_1892).isUnit
  have h_step_hyp_62584 := (hb O' g Dc h_step_hyp_3686).2.2.2.2.2.1 L σ
  obtain ⟨bL, hbL, h_coeff_mem_hyp_8⟩ := (core_arithmetic_eq_lem_11594.cells.val_fld_4310 L g (M₁.map κ).toCoreArithmeticNs2430 hg h_step_hyp_9502 h_eq_hyp_2134.1.1).2
    (contDerivSumDef.map σ).toCoreArithmeticNs2430 _ h_step_hyp_62584.1 hL.1 (h_step_hyp_62584.2.2.1 h_step_hyp_28200).1
  have h_eq_hyp_4732 : (M₁.map κ).CoreArithmeticNs3540 (cell Sc) bL (contDerivSumDef.map σ) := by
    rw [hSc]
    refine ⟨⟨hbL, h_step_hyp_62584.2.2.1 h_step_hyp_28200, ?_⟩, h_eq_hyp_1850, _, hL, h_coeff_mem_hyp_8⟩
    show IsUnit (Dc.map σ).matrix_linear_eq_lem_128
    rw [h_step_hyp_62584.2.1]
    exact h_step_hyp_26260.map σ
  have h_mem_hyp_504 : (Sc, (contDerivSumDef.map σ).wittSubspaceDef_20 ∘ co) ∈ Q.forms ((M₁.map κ).wittSubspaceDef_20 ∘ co) :=
    (hQ.forms L _ h_eq_hyp_2134 _).2 ⟨bL, contDerivSumDef.map σ, h_eq_hyp_4732, rfl⟩
  rw [artin_galois_eq_lem_9782 κ M₁, Function.comp_assoc] at h_mem_hyp_504
  have h_step_hyp_49368 : Q.CombinatoricsGraphNs2 ((M.map (algebraMap F E)).wittSubspaceDef_20 ∘ co) := by
    rw [artin_galois_eq_lem_9782, Function.comp_assoc]; exact hsplit
  have h_card_hyp_2 := artin_galois_prop_lem_684 hb hml hg hQ (matrix_linear_prop_lem_74 hb hml hg (algebraMap F E) hM)
    (matrix_linear_prop_lem_74 hb hml hg (algebraMap F E) h_step_hyp_34378) (artin_galois_prop_lem_1098 (algebraMap F E) hs) h_step_hyp_49368
  rw [artin_galois_eq_lem_9782, Function.comp_assoc] at h_card_hyp_2
  obtain ⟨z, hz, h_eq_hyp_7932⟩ := h_card_hyp_2 L ι _ h_mem_hyp_504
  obtain ⟨matrix_linear_eq_lem_13028, hz2⟩ := Prod.mk.inj h_eq_hyp_7932
  have h_step_hyp_23958 : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (contDerivSumDef.wittSubspaceDef_20 (co p))) := fun p =>
    (congrFun hz2 p).symm.trans (congrFun (artin_galois_eq_lem_9782 σ contDerivSumDef) (co p))
  have hx : Q.tensorLiouvilleDef_6 (μ : F) (M.wittSubspaceDef_20 ∘ co) = M₁.wittSubspaceDef_20 ∘ co := (artin_galois_eq_lem_3502 hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((zmodDef_48 _ _ (h_step_hyp_23958 p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (contDerivSumDef.wittSubspaceDef_20 ∘ co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have h_le_hyp_6602 : ι a = τ (algebraMap O' K' u) := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, ← matrix_linear_eq_lem_13028, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, artin_galois_eq_lem_9782]
      rfl
    have polynomial_rings_lt_lem_106 : v a ≤ 1 := ((zmodDef_48 _ _ h_le_hyp_6602).1).2 (RingHom.mem_range.2 ⟨u, rfl⟩)
    have hane : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h_le_hyp_6602
      exact (hl.map (τ.comp (algebraMap O' K'))).ne_zero h_le_hyp_6602.symm
    have h_le_hyp_12864 : ι a⁻¹ = τ (algebraMap O' K' ↑hl.unit⁻¹) := by
      rw [map_units_inv, IsUnit.unit_spec, map_inv₀, map_inv₀, h_le_hyp_6602]
    have hai : v a⁻¹ ≤ 1 := ((zmodDef_48 _ _ h_le_hyp_12864).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩)
    have mvpoly_poly_tot_deg_le_lem_206 : v a * v a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hane, map_one]
    exact le_antisymm polynomial_rings_lt_lem_106 (by nlinarith [apply_nonneg v a, apply_nonneg v a⁻¹])
  · intro a ha
    have hT : IntermediateField.adjoin F (Set.range z.2) ≤ ((τ.fieldRange).comap ι).toIntermediateField
        (fun c => (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨ρ' c, DFunLike.congr_fun h2 c⟩)) :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨p, rfl⟩
        exact (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨_, (h_step_hyp_23958 p).symm⟩))
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 ((Subfield.mem_comap).1 (hT ha))
    exact (zmodDef_48 a b hb.symm).2

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
