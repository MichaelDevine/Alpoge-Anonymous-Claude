import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172
import Proofs.CoreArithmetic.AbelianHeightsNs4CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs152AbsEq510
import Proofs.PolynomialRings.KPolynomialRingsEqPart2

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace ArtinGaloisKernelNs

section Kernel
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : PolynomialRingsNs1366 g k Γ)

def kernel (n : ℕ) : Subgroup Γ where
  carrier := {σ | ∀ y, n • y = 0 → X.action σ y = y}
  one_mem' y _ := by rw [map_one]; rfl
  mul_mem' {a b} ha hb y hy := by
    calc X.action (a * b) y = X.action a (X.action b y) := by rw [map_mul]; rfl
      _ = y := by rw [hb y hy, ha y hy]
  inv_mem' {a} ha y hy := by
    calc X.action a⁻¹ y = X.action a⁻¹ (X.action a y) := by rw [ha y hy]
      _ = X.action (a⁻¹ * a) y := by rw [map_mul]; rfl
      _ = y := by rw [inv_mul_cancel, map_one]; rfl

end Kernel

variable {K : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ}

def finrank_abs_zmod_ne_zero_lem (e : AlgebraicNumbers →+* ℂ) (H : Subgroup (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))) : AlgClosureLoc10 where
  carrier := {x | ∀ σ ∈ H, σ.1 (e x) = e x}
  mul_mem' {a b} ha hb σ hσ := by rw [map_mul, map_mul, ha σ hσ, hb σ hσ]
  one_mem' σ _ := by rw [map_one, map_one]
  add_mem' {a b} ha hb σ hσ := by rw [map_add, map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := by rw [map_zero, map_zero]
  algebraMap_mem' q σ _ := by rw [eq_ratCast (algebraMap ℚ AlgebraicNumbers) q, map_ratCast, map_ratCast]
  inv_mem' a ha σ hσ := by rw [map_inv₀, map_inv₀, ha σ hσ]

theorem artin_galois_iff_lem_676 {S : Set AlgebraicNumbers} {σ : RingAut ℂ} : σ ∈ SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' S) ↔ ∀ x ∈ S, σ (e x) = e x :=
  Set.forall_mem_image

theorem convex_measure_exists_lem_512 {H : Subgroup (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))} {N : AlgClosureLoc10} (hKN : K ≤ N)
    (hN : ∀ σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K), (∀ x ∈ N, σ.1 (e x) = e x) → σ ∈ H) {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) :
    ∃ x ∈ N, e x = z := by
  obtain ⟨n, hn⟩ := artin_galois_mem_lem_1382 1 (N.toSubfield.map e) (x := z) fun σ hσ => by
    have hσ' : ∀ x ∈ N, σ (e x) = e x := fun x hx => hσ _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)
    exact hz ⟨σ, artin_galois_iff_lem_676.2 fun x hx => hσ' x (hKN hx)⟩ (hN _ hσ')
  rw [one_pow, pow_one] at hn
  obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hn
  exact ⟨x, hx, rfl⟩

theorem core_arithmetic_eq_of_inj_lem_68 (N : AlgClosureLoc10) [Normal ℚ N] (σ : RingAut ℂ) : ∃ s : N ≃ₐ[ℚ] N, ∀ x : N, σ (e x) = e (s x) := by
  let : Algebra N ℂ := (e.comp (algebraMap N AlgebraicNumbers)).toAlgebra
  have : IsScalarTower ℚ N ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, eq_ratCast (algebraMap ℚ ℂ), eq_ratCast (algebraMap ℚ N),
      map_ratCast, map_ratCast]
  let ϕ : AlgebraicNumbers →ₐ[ℚ] ℂ := ((σ : ℂ →+* ℂ).comp e).toRatAlgHom
  exact ⟨ϕ.restrictNormal' N, fun x => (ϕ.restrictNormal_commutes N x).symm⟩

theorem artin_galois_mem_lem_940 {H : Subgroup (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))} {N : AlgClosureLoc10} [Normal ℚ N] [FiniteDimensional ℚ N]
    (hN : ∀ τ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K), (∀ x ∈ N, τ.1 (e x) = e x) → τ ∈ H) {σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)}
    (hσ : ∀ x ∈ finrank_abs_zmod_ne_zero_lem e H, σ.1 (e x) = e x) : σ ∈ H := by
  let CoreArithmeticNs2000 : Subgroup (N ≃ₐ[ℚ] N) :=
    { carrier := {s | ∃ τ ∈ H, ∀ x : N, τ.1 (e x) = e (s x)}
      one_mem' := ⟨1, H.one_mem, fun _ => rfl⟩
      mul_mem' := by
        rintro s₁ s₂ ⟨τ₁, h₁, e₁⟩ ⟨τ₂, h₂, e₂⟩
        exact ⟨τ₁ * τ₂, H.mul_mem h₁ h₂, fun x => by
          change τ₁.1 (τ₂.1 (e x)) = e (s₁ (s₂ x))
          rw [e₂, e₁]⟩
      inv_mem' := by
        rintro s ⟨τ, h, h_step_hyp_22512⟩
        refine ⟨τ⁻¹, H.inv_mem h, fun x => ?_⟩
        change τ.1.symm (e x) = e (s.symm x)
        rw [RingEquiv.symm_apply_eq, h_step_hyp_22512, AlgEquiv.apply_symm_apply] }
  obtain ⟨s, hs⟩ := core_arithmetic_eq_of_inj_lem_68 (e := e) N σ.1
  have matrix_linear_eq_lem_8860 (x : N) (hx : x ∈ IntermediateField.fixedField CoreArithmeticNs2000) : (x : AlgebraicNumbers) ∈ finrank_abs_zmod_ne_zero_lem e H := fun τ hτ => by
    obtain ⟨t, ht⟩ := core_arithmetic_eq_of_inj_lem_68 (e := e) N τ.1
    rw [ht, (IntermediateField.mem_fixedField_iff _ _).1 hx t ⟨τ, hτ, ht⟩]
  have finrank_le_lem_260 : s ∈ CoreArithmeticNs2000 := by
    rw [← IntermediateField.fixingSubgroup_fixedField CoreArithmeticNs2000, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    apply e.injective
    rw [← hs]
    exact hσ _ (matrix_linear_eq_lem_8860 x hx)
  obtain ⟨τ, hτ, h_step_hyp_22512⟩ := finrank_le_lem_260
  have hρ : τ⁻¹ * σ ∈ H := hN _ fun x hx => by
    change τ.1.symm (σ.1 (e x)) = e x
    rw [RingEquiv.symm_apply_eq]
    exact (hs ⟨x, hx⟩).trans (h_step_hyp_22512 ⟨x, hx⟩).symm
  simpa using H.mul_mem hτ hρ

theorem finrank_le_lem [NumberField K] {H : Subgroup (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))} (H₀ : H.index ≠ 0) (hKL : K ≤ finrank_abs_zmod_ne_zero_lem e H)
    [FiniteDimensional ℚ (finrank_abs_zmod_ne_zero_lem e H)] : finrank ℚ (finrank_abs_zmod_ne_zero_lem e H) ≤ finrank ℚ K * H.index := by
  have : Finite (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) ⧸ H) := Nat.finite_of_card_ne_zero H₀
  have : Countable (finrank_abs_zmod_ne_zero_lem e H) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  choose h_step_hyp_41754 h_step_hyp_33240 using fun φ : finrank_abs_zmod_ne_zero_lem e H →ₐ[ℚ] ℂ => polynomial_rings_eq_lem_1838 (e.comp (algebraMap (finrank_abs_zmod_ne_zero_lem e H) AlgebraicNumbers)) (φ : _ →+* ℂ)
  choose h_step_hyp_17352 h_eq_hyp_7896 using fun ψ : K →ₐ[ℚ] ℂ => polynomial_rings_eq_lem_1838 (e.comp (algebraMap K AlgebraicNumbers)) (ψ : K →+* ℂ)
  let γ (φ : finrank_abs_zmod_ne_zero_lem e H →ₐ[ℚ] ℂ) : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) :=
    ⟨(h_step_hyp_17352 (φ.comp (IntermediateField.inclusion hKL)))⁻¹ * h_step_hyp_41754 φ, artin_galois_iff_lem_676.2 fun x hx => by
      change (h_step_hyp_17352 (φ.comp (IntermediateField.inclusion hKL))).symm (h_step_hyp_41754 φ (e x)) = e x
      rw [RingEquiv.symm_apply_eq]
      exact (h_step_hyp_33240 φ ⟨x, hKL hx⟩).trans (h_eq_hyp_7896 (φ.comp (IntermediateField.inclusion hKL)) ⟨x, hx⟩).symm⟩
  have inj : Function.Injective fun φ : finrank_abs_zmod_ne_zero_lem e H →ₐ[ℚ] ℂ =>
      (φ.comp (IntermediateField.inclusion hKL), (γ φ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) ⧸ H)) := by
    intro φ φ' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [QuotientGroup.eq] at h₂
    have e₁ : ((γ φ)⁻¹ * γ φ').1 = (h_step_hyp_41754 φ)⁻¹ * h_step_hyp_41754 φ' := by
      simp only [γ, Subgroup.coe_mul, Subgroup.coe_inv, h₁]
      group
    ext x
    have hx := x.2 _ h₂
    rw [e₁] at hx
    change (h_step_hyp_41754 φ).symm (h_step_hyp_41754 φ' (e x)) = e x at hx
    rw [RingEquiv.symm_apply_eq] at hx
    exact (h_step_hyp_33240 φ x).symm.trans (hx.symm.trans (h_step_hyp_33240 φ' x))
  have c := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := K →ₐ[ℚ] ℂ), AlgHom.card,
    AlgHom.card] at c


section Theta
variable {g M : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g 1 Γ}

theorem artin_galois_eq_lem_586 (g₀ : g ≠ 0) (M₀ : M ≠ 0) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    σ.1 (ex (1 / M ^ 2)) = ex (1 / M ^ 2) := by
  have M₁ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  let i : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  let u : Fin g → ℚ := (M : ℚ)⁻¹ • Pi.single i 1
  have polynomial_rings_ne_zero_of_matrix_abs_lem (m : ℕ) (c : PolynomialRingsStruct384 (Fin g)) (h : m • c ∈ MatrixLinearNs2444 (Fin g)) : m • c ∈ X.lattice := by
    simpa using X.exponent _ h
  have int (m : ℕ) (j : Fin g) : ∃ z : ℤ, m * (M : ℚ) * u j = z := by
    by_cases h : j = i
    · exact ⟨m, by simp [u, h, M₁]⟩
    · exact ⟨0, by simp [u, h]⟩
  have ha : M • ((u, 0) : PolynomialRingsStruct384 (Fin g)) ∈ X.lattice := polynomial_rings_ne_zero_of_matrix_abs_lem _ _ (PolynomialRingsNs2200.convex_measure_mem_lem_12.2
    ⟨fun j => (int 1 j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩)
  have hb : M • ((0, u) : PolynomialRingsStruct384 (Fin g)) ∈ X.lattice := polynomial_rings_ne_zero_of_matrix_abs_lem _ _ (PolynomialRingsNs2200.convex_measure_mem_lem_12.2
    ⟨fun _ => ⟨0, by simp⟩, fun j => (int 1 j).imp fun z hz => by simpa using hz⟩)
  have mv (c : PolynomialRingsStruct384 (Fin g)) (hc : M ^ 3 • c ∈ MatrixLinearNs2444 (Fin g)) : ConvexMeasureNs1152 (X.action σ) (2 * M) c c := by
    refine hσ _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    convert polynomial_rings_ne_zero_of_matrix_abs_lem _ _ hc using 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    push_cast
    field_simp
  have hu (j : Fin g) : ∃ z : ℤ, ((M ^ 3 : ℕ) : ℚ) * u j = z := (int (M ^ 2) j).imp fun z hz => by
    rw [← hz]; push_cast; ring
  have p := core_arithmetic_eq_lem_15688 (X := X) (σ := σ) M₀ ha hb
    (mv _ (PolynomialRingsNs2200.convex_measure_mem_lem_12.2 ⟨fun j => (hu j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩))
    (mv _ (PolynomialRingsNs2200.convex_measure_mem_lem_12.2 ⟨fun _ => ⟨0, by simp⟩, fun j => (hu j).imp fun z hz => by simpa using hz⟩))
  have s : ((IsMatrixSumEqPred2 ((u, 0) : PolynomialRingsStruct384 (Fin g)) (0, u) : ℚ) : ℂ) = 1 / M ^ 2 := by
    simp [IsMatrixSumEqPred2, u, i]
    ring
  rwa [s] at p

theorem artin_galois_eq_lem_8044 (M₀ : M ≠ 0) (hM : Even M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    ∃ μ : ℂ, ∀ b, σ.1 (matrixMatrixDef_44 M X.Ω b) = μ * matrixMatrixDef_44 M X.Ω b := by
  obtain ⟨d, -, hd⟩ := matrix_linear_ne_zero_lem_348 (X := X) (σ := σ) M₀ hM fun y hy => hσ y (by
    rwa [show 2 * (M ^ 2 * 1 ^ 2) ^ 2 = 2 * M ^ 4 by ring] at hy)
  refine ⟨d, fun b => ?_⟩
  obtain ⟨n, -, hn⟩ := hd _ (CoreArithmeticNs3852.core_arithmetic_eq_lem_5148 M₀ b) 0
  have h := hn 0 (by simp [ConvexMeasureNs1152])
  have e₀ : wittSubspaceDef_16 X.Ω M (polynomialRingsDef_1072 b) (linear_recurrence_eq_of_computable_lem 0) = matrixMatrixDef_44 M X.Ω b := by
    rw [← CoreArithmeticNs3852.core_arithmetic_eq_lem_7756 (X := X)]
    simp [matrixDef_834, linear_recurrence_eq_of_computable_lem, witt_subspace_ne_zero_lem_248 X.absDef_314, mvpoly_poly_eq_lem_4, matrixMatrixDef_44, ← Pi.zero_def, Prod.mk_zero_zero, complex_analytic_eq_zero_lem_28, PolynomialRingsNs1402.torus_fourier_ne_zero_lem]
  rw [← e₀]
  simpa using h

theorem artin_galois_eq_lem_2962 (hM : 4 ∣ M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) : X.WittSubspacePointsNs4 σ (matrixDef_834 4 X.Ω) := by
  obtain ⟨m, rfl⟩ := hM
  obtain ⟨d, d₀, hd⟩ := matrix_linear_ne_zero_lem_348 (X := X) (σ := σ) (r := 4) (by norm_num) ⟨2, rfl⟩
    fun y hy => hσ y (by rw [show 2 * (4 * m) ^ 4 = m ^ 4 * (2 * (4 ^ 2 * 1 ^ 2) ^ 2) by ring, mul_smul, hy, smul_zero])
  exact ⟨d, d₀, fun b => by rw [CoreArithmeticNs3852.core_arithmetic_eq_lem_7756 (X := X)]; exact hd _ (CoreArithmeticNs3852.core_arithmetic_eq_lem_5148 (by norm_num) b)⟩

end Theta

end ArtinGaloisKernelNs

open ArtinGaloisKernelNs in
theorem artin_galois_eq_lem_10260 : IsFinrankExistsPred196 := by
  intro K _ e G M W G₀ M₀ hM hW
  set H := kernel W (2 * M ^ 4)
  obtain ⟨H₁, h_step_hyp_33220, h_step_hyp_43154, h_step_hyp_48120⟩ := CoreArithmeticNs3852.sum_ne_zero_of_mvpoly_poly_lem_10 W (n := 2 * M ^ 4) (by positivity)
  have le₁ : H₁ ≤ H := fun σ hσ => h_step_hyp_48120 σ hσ
  have H₀ : H.index ≠ 0 := ne_zero_of_dvd_ne_zero h_step_hyp_33220 (Subgroup.index_dvd_of_le le₁)
  have bound : H.index ≤ coreArithmeticDef_2762 G 1 M := by
    refine (Nat.le_of_dvd (Nat.pos_of_ne_zero h_step_hyp_33220) (Subgroup.index_dvd_of_le le₁)).trans (h_step_hyp_43154.trans_eq ?_)
    unfold coreArithmeticDef_2762
    congr 3
    ring
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := hW (2 * M ^ 4) (by positivity)
  let F : AlgClosureLoc10 := K ⊔ IntermediateField.adjoin ℚ (Z : Set AlgebraicNumbers)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Z : Set AlgebraicNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  let N : AlgClosureLoc10 := IntermediateField.normalClosure ℚ F AlgebraicNumbers
  have CoreArithmeticNs2614 : F ≤ N := IntermediateField.le_normalClosure F
  have CoreArithmeticNs3962 : K ≤ N := le_sup_left.trans CoreArithmeticNs2614
  have hN (σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)) (hσ : ∀ x ∈ N, σ.1 (e x) = e x) : σ ∈ H :=
    IsConvexMeasureExistsPred82 σ fun z hz => hσ z (CoreArithmeticNs2614 (le_sup_right (a := K) (IntermediateField.subset_adjoin ℚ _ hz)))
  set L := finrank_abs_zmod_ne_zero_lem e H
  have CombinatoricsGraphNs258 : K ≤ L := fun x hx σ _ => artin_galois_iff_lem_676.1 σ.2 x hx
  have IsDetMemPred2 : L ≤ N := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := convex_measure_exists_lem_512 CoreArithmeticNs3962 hN (z := e x) hx
    exact e.injective hyx ▸ hy
  have : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion IsDetMemPred2).toLinearMap (IntermediateField.inclusion IsDetMemPred2).injective
  have : NumberField L := {}
  have artin_galois_le_lem_1872 {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) : z ∈ (e.comp (algebraMap L AlgebraicNumbers)).range := by
    obtain ⟨x, -, rfl⟩ := convex_measure_exists_lem_512 CoreArithmeticNs3962 hN hz
    exact ⟨⟨x, hz⟩, rfl⟩
  obtain ⟨ζ, hζ⟩ := artin_galois_le_lem_1872 fun σ hσ => artin_galois_eq_lem_586 G₀ M₀ hσ
  have hM₂ : Even M := even_iff_two_dvd.2 ((by norm_num : (2 : ℕ) ∣ 4).trans hM)
  obtain ⟨y, hy⟩ := CoreArithmeticNs152.core_arithmetic_exists_lem_712 (H.map (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)).subtype) (e.comp (algebraMap L AlgebraicNumbers))
    (fun z hz => artin_galois_le_lem_1872 fun σ hσ => hz _ (Subgroup.mem_map_of_mem _ hσ)) (matrixMatrixDef_44 M W.Ω) fun σ hσ => by
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hσ
      exact artin_galois_eq_lem_8044 M₀ hM₂ hτ
  refine ⟨L, ‹_›, ⟨W.Ω, e.comp (algebraMap L AlgebraicNumbers), y, W.absDef_314, ⟨ζ, hζ⟩, hy⟩, CombinatoricsGraphNs258,
    (finrank_le_lem H₀ CombinatoricsGraphNs258).trans (Nat.mul_le_mul_left _ bound), rfl, rfl, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · exact artin_galois_eq_lem_2962 hM (artin_galois_mem_lem_940 hN (artin_galois_iff_lem_676.1 hσ))
  · exact artin_galois_iff_lem_676.2 fun x hx => hx σ hσ


end CoreArithmeticNs2522.RelativeForm
