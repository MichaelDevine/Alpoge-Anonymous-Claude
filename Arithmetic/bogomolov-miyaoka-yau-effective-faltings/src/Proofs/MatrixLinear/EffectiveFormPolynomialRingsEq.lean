import Proofs.PolynomialRings.EffectiveFormCardSumLe
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs414
open MvPolynomial CoreArithmeticNs3662
open scoped Classical

def IsPolynomialRingsEqPred224 (Γ : ComplexAnalyticNs64) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.IsArtinGaloisLtPred2 W) (Γ.IsArtinGaloisLtPred2 W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, ArtinGaloisNs2378.polynomial_rings_eq_lem_4632 ArtinGaloisNs2378.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem polynomial_rings_eq_lem_6652 {Γ : ComplexAnalyticNs64} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : PolynomialRingsNs1110 Γ W' a)
    (f : ∀ π, W π → W' π) : PolynomialRingsNs1110 Γ W fun π x w => a π x (f π w) := PolynomialRingsNs1346.pull h (IsPolynomialRingsEqPred224 Γ f)

def finPlaceAbsDef (val_fld_4704 : LinearRecurrenceNs64) {K : Type} [Field K] [Algebra ℂ K] [MatrixLinearNs232 ℂ K] (f : K)
    (h : ∀ c : ℂ, f ≠ algebraMap ℂ K c) : Frame ℂ K :=
  ⟨f, (val_fld_4704.val_fld_2444 ℂ K f h).choose, (val_fld_4704.val_fld_2444 ℂ K f h).choose_spec⟩

theorem matrix_linear_ne_lem_84 {K : Type} [Field K] [Algebra ℂ K] (X : Frame ℂ K) : ∀ c : ℂ, X.x ≠ algebraMap ℂ K c :=
  fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this

section
variable (hD : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) (hK : MatrixLinearStruct204) (h_eq_hyp_4996 : IsMatrixLinearEqPred566)
variable {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732}
include hD hT hK h_eq_hyp_4996

theorem sum_eq_lem_1916 (hC : ConvexMeasureNs1422 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (matrix_eq_zero_lem_168 : FewOptimal J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : ArtinGaloisNs2468 Γ C J φ) {a : ∀ π, Γ.X π → J π → ℂ} (ha : PolynomialRingsNs1110 Γ J a) :
    ArtinGaloisNs1644 Γ C fun π x => ∑ j, a π x j • φ π x j :=
  sum_eq_lem_320 hD hT hK h_eq_hyp_4996 hC matrix_eq_zero_lem_168 (φ := fun π x j => a π x j • φ π x j)
    (ArtinGaloisNs2468.intro fun _ ρ j => polynomial_rings_eq_lem_7238 hT hK (hC.pull ρ) (PolynomialRingsNs1110.core_arithmetic_exists_lem_24 ha ρ j) (ArtinGaloisNs2468.core_arithmetic_exists_lem_24 hφ ρ j))

theorem lin_indep_eq_lem_80 (hC : ConvexMeasureNs1422 Γ C) {J : Γ.P → Type} (matrix_eq_zero_lem_168 : FewOptimal J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : ArtinGaloisNs2468 Γ C J φ) : PolynomialRingsNs30 Γ fun π x => LinearIndependent ℂ (φ π x) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := matrix_eq_zero_lem_168.1 π; Fintype.ofFinite _
  refine PolynomialRingsNs30.congr (hD.prop_fld_1022 (W := J) (R := fun π x c => ∑ j, c j • φ π x j = 0 → ∀ j, c j = 0)
    fun Γ' ρ a ha => hD.imp (hK.eq (hC.pull ρ) (sum_eq_lem_1916 hD hT hK h_eq_hyp_4996 (hC.pull ρ) (matrix_eq_zero_lem_168.comp ρ.core_arithmetic_prop_of_prime_lem_8) (ArtinGaloisNs2468.pull hφ ρ) ha)
      (polynomial_rings_eq_lem_4240 hT hK (hC.pull ρ))) (hD.prop_fld_812 (matrix_eq_zero_lem_168.comp ρ.core_arithmetic_prop_of_prime_lem_8) fun _ ρ' j =>
        PolynomialRingsNs30.congr (hT.eq (PolynomialRingsNs1110.core_arithmetic_exists_lem_24 ha ρ' j) hT.zero) fun _ _ => Iff.rfl)) fun π x => Fintype.linearIndependent_iff

theorem submodule_mem_lem_70 (hC : ConvexMeasureNs1422 Γ C) {J : Γ.P → Type} (matrix_eq_zero_lem_168 : FewOptimal J) {φ : ∀ π x, J π → (C π x).K} {ψ : ∀ π x, (C π x).K}
    (hφ : ArtinGaloisNs2468 Γ C J φ) (hψ : ArtinGaloisNs1644 Γ C ψ) : PolynomialRingsNs30 Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x)) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := matrix_eq_zero_lem_168.1 π; Fintype.ofFinite _
  refine PolynomialRingsNs30.congr (hD.prop_fld_2224 (W := J) (R := fun π x c => ∑ j, c j • φ π x j = ψ π x)
    fun Γ' ρ a ha => hK.eq (hC.pull ρ) (sum_eq_lem_1916 hD hT hK h_eq_hyp_4996 (hC.pull ρ) (matrix_eq_zero_lem_168.comp ρ.core_arithmetic_prop_of_prime_lem_8) (ArtinGaloisNs2468.pull hφ ρ) ha)
      (hψ.pull ρ)) fun π x => by rw [Submodule.mem_span_range_iff_exists_fun]

theorem matrix_linear_eq_zero_lem_324 (Γ : ComplexAnalyticNs64) {D : Γ.P → ℕ} (coreArithmeticDef_2268 : ArtinGaloisNs2378 D) {a : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (ha : PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) a) (i : Fin 2) : PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) fun π x m =>
      if (if i = 0 then m.1 else m.2) < D π then ((if i = 0 then m.1 else m.2) + 1) *
        a π x (if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1)) else 0 := by
  have core_arithmetic_eq_lem_25240 : ArtinGaloisNs2378 fun p : (Σ _ : Γ.P, ℕ × ℕ) => if (if i = 0 then p.2.1 else p.2.2) < D p.1 then
      (if i = 0 then p.2.1 else p.2.2) + 1 else 0 :=
    (coreArithmeticDef_2268.comp (ArtinGaloisNs2378.matrixDetDef ArtinGaloisNs2378.id')).core_arithmetic_le_lem_78 fun p => by split_ifs <;> omega
  refine PolynomialRingsNs1346.congr (hT.ite (hD.pure (Γ := Γ.IsArtinGaloisLtPred2 fun _ => ℕ × ℕ) fun p => (if i = 0 then p.2.1 else p.2.2) < D p.1)
    (hT.mul (hT.nat core_arithmetic_eq_lem_25240) (polynomial_rings_eq_lem_6652 ha fun _ m => if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1))) hT.zero)
    fun p x => ?_
  by_cases h : (if i = 0 then p.2.1 else p.2.2) < D p.1 <;> simp [h]

omit h_eq_hyp_4996 in
include h_eq_hyp_4996 in
theorem matrix_linear_eq_lem_9708 (h_finite_hyp_38 : IsMatrixLinearEqPred118) (h_step_hyp_56208 : IsMvpolyPolyTotDegExistsPred34) (core_arithmetic_eq_lem_21646 : ArtinGaloisNs24) (hC : ConvexMeasureNs1422 Γ C) {φ : ∀ π x, (C π x).K}
    {X : ∀ π x, Frame ℂ (C π x).K} (hX : ArtinGaloisNs1644 Γ C fun π x => (X π x).x) (hφ : ArtinGaloisNs1644 Γ C φ) :
    ArtinGaloisNs1644 Γ C fun π x => (X π x).D (φ π x) := by
  obtain ⟨g, tg, hg⟩ := polynomial_rings_le_lem_1234 h_step_hyp_56208 hC
  obtain ⟨norm_sum_le_lem_4, h_step_hyp_21374, h_submodule_mem_hyp_8⟩ := hX.1
  obtain ⟨ev, h_step_hyp_45348, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hφ.1
  refine hK.graph hC (e := fun π => 2 * ev π + 2 * g π + 2 * norm_sum_le_lem_4 π)
    ((((ArtinGaloisNs2378.const 2).mul h_step_hyp_45348).add ((ArtinGaloisNs2378.const 2).mul tg)).add ((ArtinGaloisNs2378.const 2).mul h_step_hyp_21374))
    (fun π x => ((h_finite_hyp_38 ℂ _).deriv_sum_eq_of_coeff_lem _ _).trans (by
      have := hg π x; have : mvpolyPolyDef_1002 ℂ (X π x).x ≤ norm_sum_le_lem_4 π := h_submodule_mem_hyp_8 π x; have := matrix_linear_eq_of_mvpoly_poly_lem_12 π x; omega))
    fun Γ' ρ ψ hψ => ?_
  have coreArithmeticDef_2268 : ArtinGaloisNs2378 fun π => norm_sum_le_lem_4 (ρ.par π) + ev (ρ.par π) + 1 := ((h_step_hyp_21374.add h_step_hyp_45348).add (ArtinGaloisNs2378.const 1)).comp ρ.core_arithmetic_prop_of_prime_lem_8
  refine PolynomialRingsNs30.congr (hD.prop_fld_1022 (W := fun _ => ℕ × ℕ) (R := fun π x y =>
    aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (matrix_linear_eq_of_mvpoly_poly_lem_274 (norm_sum_le_lem_4 (ρ.par π) + ev (ρ.par π) + 1) y) = 0 →
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (matrix_linear_eq_of_mvpoly_poly_lem_274 (norm_sum_le_lem_4 (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.1 < norm_sum_le_lem_4 (ρ.par π) + ev (ρ.par π) + 1 then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (matrix_linear_eq_of_mvpoly_poly_lem_274 (norm_sum_le_lem_4 (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.2 < norm_sum_le_lem_4 (ρ.par π) + ev (ρ.par π) + 1 then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ π x = 0)
    fun Γ'' ρ' a ha => ?_) fun π x => (core_arithmetic_eq_lem_21646 _ _ _ _ (by have : mvpolyPolyDef_1002 ℂ (X (ρ.par π) (ρ.pt x)).x ≤ norm_sum_le_lem_4 (ρ.par π) := h_submodule_mem_hyp_8 _ _; omega)
      (by have := matrix_linear_eq_of_mvpoly_poly_lem_12 (ρ.par π) (ρ.pt x); omega)).2 _ _ rfl
  have val_fld_1540 := hC.pull (ρ'.trans ρ)
  have h_eq_hyp_4670 := coreArithmeticDef_2268.comp ρ'.core_arithmetic_prop_of_prime_lem_8
  have P0 := polynomial_rings_eq_lem_3966 hD hT hK h_eq_hyp_4996 val_fld_1540 h_eq_hyp_4670 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) ha
  have PolynomialRingsNs244 := polynomial_rings_eq_lem_3966 hD hT hK h_eq_hyp_4996 val_fld_1540 h_eq_hyp_4670 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (matrix_linear_eq_zero_lem_324 hD hT hK h_eq_hyp_4996 Γ'' h_eq_hyp_4670 ha 0)
  have BinaryPolynomial := polynomial_rings_eq_lem_3966 hD hT hK h_eq_hyp_4996 val_fld_1540 h_eq_hyp_4670 (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (matrix_linear_eq_zero_lem_324 hD hT hK h_eq_hyp_4996 Γ'' h_eq_hyp_4670 ha 1)
  exact PolynomialRingsNs30.congr (hD.imp (hK.eq val_fld_1540 P0 (polynomial_rings_eq_lem_4240 hT hK val_fld_1540))
    (hK.eq val_fld_1540 (hK.add val_fld_1540 PolynomialRingsNs244 (hK.mul val_fld_1540 BinaryPolynomial (hψ.pull ρ'))) (polynomial_rings_eq_lem_4240 hT hK val_fld_1540))) fun _ _ => by simp <;> exact Iff.rfl

omit hT h_eq_hyp_4996 in
theorem matrix_linear_exists_lem_436 (val_fld_4704 : LinearRecurrenceNs64) (h_finite_hyp_38 : IsMatrixLinearEqPred118) {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ)
    (hC : ConvexMeasureNs1422 Γ C) (core_arithmetic_eq_lem_17194 : ArtinGaloisNs2378 e) (hb : ∀ π x X, R π x X → ∃ X', mvpolyPolyDef_1002 ℂ X'.x ≤ e π ∧ R π x X')
    (hR : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) (X : ∀ π x, Frame ℂ (ρ.sumDef_12 C π x).K), (ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) fun π x => (X π x).x) →
      PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) : PolynomialRingsNs30 Γ fun π x => ∃ X, R π x X := by
  have ext : ∀ π x (X : Frame ℂ (C π x).K) h, finPlaceAbsDef val_fld_4704 X.x h = X := fun π x X _ => (h_finite_hyp_38 ℂ _).ext _ _ rfl
  refine PolynomialRingsNs30.congr (polynomial_rings_exists_lem_328 hK (R := fun π x f => ∃ h : ∀ c : ℂ, f ≠ algebraMap ℂ _ c, R π x (finPlaceAbsDef val_fld_4704 f h)) e hC core_arithmetic_eq_lem_17194
    (fun π x f ⟨h, hr⟩ => let ⟨X', h1, h2⟩ := hb π x _ hr; ⟨X'.x, h1, matrix_linear_ne_lem_84 X', by rw [ext]; exact h2⟩)
    fun Γ' ρ f hf => hD.given (R := fun π x => ∀ c : ℂ, f π x ≠ algebraMap ℂ _ c)
      (S := fun π x h => R (ρ.par π) (ρ.pt x) (finPlaceAbsDef val_fld_4704 (f π x) h))
      (hD.prop_fld_2034 fun Γ'' ρ' a ha => hD.not (hK.eq (hC.pull (ρ'.trans ρ)) (hf.pull ρ') (hK.const (hC.pull (ρ'.trans ρ)) ha)))
      fun Γ'' ρ' h => hR Γ'' (ρ'.trans ρ) (fun π x => finPlaceAbsDef val_fld_4704 (f (ρ'.par π) (ρ'.pt x)) (h π x)) (hf.pull ρ'))
    fun π x => ⟨fun ⟨X, hX⟩ => ⟨X.x, matrix_linear_ne_lem_84 X, by rw [ext]; exact hX⟩, fun ⟨_, _, hr⟩ => ⟨_, hr⟩⟩

end
end PolynomialRingsNs414
end Arithmetic2.EffectiveForm

