import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
open Cone PolynomialRingsNs50

variable {g : ℕ}

private theorem artin_galois_eq_lem_10350 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : CoreArithmeticNs2430 R g) (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem core_arithmetic_eq_lem_25308 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (C : CoreArithmeticNs2430 R g) : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem artin_galois_eq_lem_9350 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C : CoreArithmeticNs2430 R g}
    (h : C.CoreArithmeticNs946 fun _ : Unit => (1 : R)) : (C.map ρ).CoreArithmeticNs946 fun _ : Unit => (1 : R') := by
  intro L _ _ ρ₀
  rw [core_arithmetic_eq_lem_25308]
  simpa using h L (ρ₀.comp ρ)

private theorem core_arithmetic_prop_lem_64 (polynomial_rings_eq_lem_148 : IdealCoeffStruct) {R : Type} [CommRing R] {C C' C'' : CoreArithmeticNs2430 R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.MatrixLinearNs62 C' μ Φ) (h' : C'.MatrixLinearNs62 C'' ν Ψ) : C.MatrixLinearNs62 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((polynomial_rings_eq_lem_148 R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem matrix_linear_prop_lem_1214 (polynomial_rings_eq_lem_148 : IdealCoeffStruct) {R : Type} [CommRing R] {C C' : CoreArithmeticNs2430 R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.MatrixLinearNs62 C' μ Φ) : C'.MatrixLinearNs62 C μ⁻¹ Φ.symm := by
  refine ⟨(((polynomial_rings_eq_lem_148 R).2 μ).2 Φ h.1).1, ?_⟩
  have e : ((Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩).comp (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) = AlgHom.id R _ := by
    ext y; simp
  rw [← h.2, Subalgebra.map_map, e, Subalgebra.map_id]

private theorem artin_galois_prop_lem_810 (polynomial_rings_eq_lem_148 : IdealCoeffStruct) {R : Type} [CommRing R] {C C' : CoreArithmeticNs2430 R g}
    (h : C.ring = C'.ring) : C.MatrixLinearNs62 C' 1 AlgEquiv.refl :=
  ⟨(polynomial_rings_eq_lem_148 R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private theorem core_arithmetic_exists_lem_2 (hb : MatrixLinearNs1716) (polynomial_rings_eq_lem_148 : IdealCoeffStruct) {R R' : Type} [CommRing R] [CommRing R']
    (ρ : R →+* R') {C C' : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.MatrixLinearNs62 C' μ Φ) : ∃ Φ', (C.map ρ).MatrixLinearNs62 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', h1, h2⟩ := (((polynomial_rings_eq_lem_148 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hb R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h h1 h2⟩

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
  have h_eq_hyp_7980 := ((hb O' g D₁ h_le_hyp_11480).2.2.2.2.2.1 K' α).1
  have heq : D.ring = D₁.ring := le_antisymm (artin_galois_le_of_inj_lem hb α hα hD h_le_hyp_11480 h_eq_hyp_6194.ge)
    (artin_galois_le_of_inj_lem hb α hα h_le_hyp_11480 hD h_eq_hyp_6194.le)
  obtain ⟨b, D', h_exists_hyp_20⟩ := cells.matrix_linear_prop_of_ideal_matrix_lem O' g D₁ hg h_step_hyp_47216 h_le_hyp_11480 h_step_hyp_56470
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := h_exists_hyp_20
  have h := core_arithmetic_prop_lem_64 polynomial_rings_eq_lem_148 (artin_galois_prop_lem_810 polynomial_rings_eq_lem_148 heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem artin_galois_eq_lem_6338 {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hQ : ArtinGaloisNs138 g S₀ Q co cell) {C C' : CoreArithmeticNs2430 L g} {μ : Lˣ} (hs : C.CoreArithmeticNs2712 μ C') :
    C'.combinatorics_graph_eq_of_finrank_lem co = Q.tensorLiouvilleDef_6 (μ : L) (C.combinatorics_graph_eq_of_finrank_lem co) := by
  funext p
  simp only [CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem, System.tensorLiouvilleDef_6]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem artin_galois_prop_lem_1098 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C C' : CoreArithmeticNs2430 R g} {μ : Rˣ}
    (hs : C.CoreArithmeticNs2712 μ C') : (C.map ρ).CoreArithmeticNs2712 (Units.map (ρ : R →* R') μ) (C'.map ρ) := by
  refine ⟨hs.1, fun j w => ?_⟩
  rw [artin_galois_eq_lem_10350, artin_galois_eq_lem_10350, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem artin_galois_prop_lem_282 {R : Type} [CommRing R] {C C' : CoreArithmeticNs2430 R g} {μ : Rˣ} (hs : C.CoreArithmeticNs2712 μ C') :
    C'.CoreArithmeticNs2712 μ⁻¹ C := by
  refine ⟨hs.1.symm, fun j w => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem matrix_linear_prop_lem_74 (hb : MatrixLinearNs1716) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    {C : CoreArithmeticNs2430 R g} {S₀ : Finset ℕ} (h : C.IsForm S₀) : (C.map ρ).IsForm S₀ :=
  ⟨((hb R g C h.1).2.2.2.2.2.1 R' ρ).1, fun j w hw => by rw [artin_galois_eq_lem_10350, h.2.1 j w hw, map_zero],
    ((hb R g C h.1).2.2.2.2.2.1 R' ρ).2.2.1 h.2.2.1, h.2.2.2⟩

private theorem artin_galois_mem_lem_622 (hb : MatrixLinearNs1716) (mvpoly_poly_supp_mem_lem_114 : PolynomialRingsStruct76) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : ArtinGaloisNs138 g S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {C C' : CoreArithmeticNs2430 L g} (hC : C.IsForm S₀) (hC' : C'.IsForm S₀) {μ : Lˣ} (hs : C.CoreArithmeticNs2712 μ C')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.forms (C.combinatorics_graph_eq_of_finrank_lem co)) :
    (z.1, Q.tensorLiouvilleDef_6 (μ : L) z.2) ∈ Q.forms (C'.combinatorics_graph_eq_of_finrank_lem co) := by
  obtain ⟨b, D, h_exists_hyp_20, hDz⟩ := (hQ.forms L C hC z).1 hz
  obtain ⟨D', -, -, hDs, -⟩ := (hb L g D h_exists_hyp_20.1.2.1).2.2.2.2.1 μ
  obtain ⟨b', hb'⟩ := (mvpoly_poly_supp_mem_lem_114 L g C D hg hC.1).1 μ C' D' (cell z.1) b hs hDs h_exists_hyp_20
  refine (hQ.forms L C' hC' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact artin_galois_eq_lem_6338 hQ hDs

private theorem artin_galois_prop_lem_684 (hb : MatrixLinearNs1716) (mvpoly_poly_supp_mem_lem_114 : PolynomialRingsStruct76) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : ArtinGaloisNs138 g S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {C C' : CoreArithmeticNs2430 E g} (hC : C.IsForm S₀) (hC' : C'.IsForm S₀) {μ : Eˣ} (hs : C.CoreArithmeticNs2712 μ C')
    (h : Q.CombinatoricsGraphNs2 (C.combinatorics_graph_eq_of_finrank_lem co)) : Q.CombinatoricsGraphNs2 (C'.combinatorics_graph_eq_of_finrank_lem co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  have h1 := artin_galois_mem_lem_622 hb mvpoly_poly_supp_mem_lem_114 hg hQ (matrix_linear_prop_lem_74 hb ρ hC') (matrix_linear_prop_lem_74 hb ρ hC)
    (artin_galois_prop_lem_282 (artin_galois_prop_lem_1098 ρ hs)) (z := z) hz
  obtain ⟨z', hz', h_eq_hyp_7932⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.tensorLiouvilleDef_6 (μ : E) z'.2), artin_galois_mem_lem_622 hb mvpoly_poly_supp_mem_lem_114 hg hQ hC hC' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj h_eq_hyp_7932
  refine Prod.ext e1 (funext fun p => ?_)
  have matrix_linear_eq_lem_9940 := congrFun e2 p
  simp only [System.tensorLiouvilleDef_6, Function.comp_apply, map_mul, map_zpow₀] at matrix_linear_eq_lem_9940 ⊢
  rw [← matrix_linear_eq_lem_9940]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem artin_galois_eq_lem_8728 : IsCoreArithmeticEqPred1908 := by
  intro sums cells mvpoly_poly_supp_mem_lem_114 _ core_arithmetic_eq_lem_11162 g S₀ Q co cell hg hQ F _ _ C S hC h_step_hyp_58940 E _ _ _ _ hsplit v core_arithmetic_eq_lem_15176 hW
  have hb := cells.core_arithmetic_eq_lem_24118.val_fld_5560
  have polynomial_rings_eq_lem_148 := cells.core_arithmetic_eq_lem_24118.val_fld_4804
  have hvu : v ∈ MatrixLinearNs110.InjSurjStruct E (Set.univ : Set (FinitePlace F)) := by
    rw [((sums.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ MatrixLinearNs110.InjSurjStruct E {w} := ⟨w, rfl, hw⟩
  have h_step_hyp_60128 : w ∉ S := fun h_step_hyp_60128 => core_arithmetic_eq_lem_15176 ⟨w, h_step_hyp_60128, hw⟩
  have hcomp := (sums.2.2.1 F E).2.2 w v hvw
  have h_ne_zero_hyp_1892 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_step_hyp_40134 : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.matrix_linear_le_lem_2140.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, h_le_hyp_4568, hiso⟩ := h_step_hyp_58940 w h_step_hyp_60128
  have h_step_hyp_57914 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, h_step_hyp_40134, inv_one]
    · simp [h_ne_zero_hyp_1892]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, zmodDef_48⟩ := core_arithmetic_eq_lem_11162 F E w O hO v hvw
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
  have h_val_hyp_76 := ((hb O g D hD).2.2.2.2.2.1 O' ρ).1
  have h_step_hyp_42536 : IsUnit (small g : O') := by simpa using h_step_hyp_57914.map ρ
  obtain ⟨contDerivSumDef, Φ, h_eq_hyp_6942, h_step_hyp_3150, h_step_hyp_50264, h_eq_hyp_8544⟩ := artin_galois_exists_of_ideal_lem_6 (K' := K') cells hg h_step_hyp_42536 h_val_hyp_76
  have h_step_hyp_41882 : contDerivSumDef.CoreArithmeticNs946 fun _ : Unit => (1 : O') :=
    (mvpoly_poly_supp_mem_lem_114 O' g (D.map ρ) contDerivSumDef hg h_val_hyp_76).2.1 1 Φ h_eq_hyp_6942 h_eq_hyp_8544 (artin_galois_eq_lem_9350 ρ h_le_hyp_4568)
  obtain ⟨Sc, hSc⟩ : contDerivSumDef.card_le_of_prime_lem_16 ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨h_eq_hyp_6942.card, h_eq_hyp_6942.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (contDerivSumDef.combinatorics_graph_eq_of_finrank_lem co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' contDerivSumDef Sc h_step_hyp_42536 h_eq_hyp_6942 h_step_hyp_3150 hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with h_le_hyp_2296
    have hic := (h_step_hyp_41882 _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra h_eq_hyp_2426
    apply hl
    have hm : MvPolynomial.aeval (contDerivSumDef.combinatorics_graph_eq_of_finrank_lem co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 h_eq_hyp_2426
    rw [h_le_hyp_2296, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨C₁, Φ₁, hC₁, hs, h_step_hyp_50402, -, -, hn₁, he₁⟩ := (hb F g C hC.1).2.2.2.2.1 μ
  have h_step_hyp_1112 : C₁.IsForm S₀ := ⟨hC₁, he₁ hC.2.1, hn₁ hC.2.2.1, hs.1.trans hC.2.2.2⟩
  obtain ⟨h_step_hyp_43940, ha⟩ := core_arithmetic_exists_lem_2 hb polynomial_rings_eq_lem_148 κ hC.1 hC₁ h_step_hyp_50402
  have prop_fld_2140 := ((hb O g D hD).2.2.2.2.2.1 F O.subtype).1
  obtain ⟨h_step_hyp_56054, hb'⟩ := core_arithmetic_exists_lem_2 hb polynomial_rings_eq_lem_148 κ hC.1 prop_fld_2140 hiso
  rw [core_arithmetic_eq_lem_25308, ← hθ, ← core_arithmetic_eq_lem_25308] at hb'
  obtain ⟨h_step_hyp_20034, hc⟩ := core_arithmetic_exists_lem_2 hb polynomial_rings_eq_lem_148 σ h_val_hyp_76 h_eq_hyp_6942 h_eq_hyp_8544
  have hL := core_arithmetic_prop_lem_64 polynomial_rings_eq_lem_148 (core_arithmetic_prop_lem_64 polynomial_rings_eq_lem_148 (matrix_linear_prop_lem_1214 polynomial_rings_eq_lem_148 ha) hb') hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have h_eq_hyp_9626 := matrix_linear_prop_lem_74 hb κ h_step_hyp_1112
  have h_step_hyp_9502 : IsUnit (small g : L) := (Nat.cast_ne_zero.2 h_ne_zero_hyp_1892).isUnit
  obtain ⟨bL, hbL, -⟩ := (cells.val_fld_4310 L g (C₁.map κ) hg h_step_hyp_9502 h_eq_hyp_9626.1).2 (contDerivSumDef.map σ) _
    ((hb O' g contDerivSumDef h_eq_hyp_6942).2.2.2.2.2.1 L σ).1 hL (((hb O' g contDerivSumDef h_eq_hyp_6942).2.2.2.2.2.1 L σ).2.2.1 h_step_hyp_3150).1
  have h_eq_hyp_4732 : (C₁.map κ).CoreArithmeticNs3540 (cell Sc) bL (contDerivSumDef.map σ) := by
    rw [hSc]
    refine ⟨hbL, ((hb O' g contDerivSumDef h_eq_hyp_6942).2.2.2.2.2.1 L σ).2.2.1 h_step_hyp_3150, ?_⟩
    rw [((hb O' g contDerivSumDef h_eq_hyp_6942).2.2.2.2.2.1 L σ).2.1]
    exact h_step_hyp_50264.map σ
  have h_mem_hyp_504 : (Sc, (contDerivSumDef.map σ).combinatorics_graph_eq_of_finrank_lem co) ∈ Q.forms ((C₁.map κ).combinatorics_graph_eq_of_finrank_lem co) :=
    (hQ.forms L _ h_eq_hyp_9626 _).2 ⟨bL, contDerivSumDef.map σ, h_eq_hyp_4732, rfl⟩
  have h_card_hyp_2 := artin_galois_prop_lem_684 hb mvpoly_poly_supp_mem_lem_114 hg hQ (matrix_linear_prop_lem_74 hb (algebraMap F E) hC)
    (matrix_linear_prop_lem_74 hb (algebraMap F E) h_step_hyp_1112) (artin_galois_prop_lem_1098 (algebraMap F E) hs) hsplit
  obtain ⟨z, hz, h_eq_hyp_7932⟩ := h_card_hyp_2 L ι _ h_mem_hyp_504
  obtain ⟨matrix_linear_eq_lem_13028, hz2⟩ := Prod.mk.inj h_eq_hyp_7932
  have h_step_hyp_23958 : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (contDerivSumDef.combinatorics_graph_eq_of_finrank_lem co p)) := fun p => (congrFun hz2 p).symm
  have hx : Q.tensorLiouvilleDef_6 (μ : F) (C.combinatorics_graph_eq_of_finrank_lem co) = C₁.combinatorics_graph_eq_of_finrank_lem co := (artin_galois_eq_lem_6338 hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((zmodDef_48 _ _ (h_step_hyp_23958 p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (contDerivSumDef.combinatorics_graph_eq_of_finrank_lem co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have h_le_hyp_6602 : ι a = τ (algebraMap O' K' u) := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, ← matrix_linear_eq_lem_13028, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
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

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
