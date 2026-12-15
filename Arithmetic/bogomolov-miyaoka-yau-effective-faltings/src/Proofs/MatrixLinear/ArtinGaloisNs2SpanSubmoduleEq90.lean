import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662
open scoped NNReal Classical

namespace CoreArithmeticNs3364

section Span

variable {R K M : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M] [Module R M]
  [IsScalarTower R K M]

theorem submodule_eq_lem_90 (c : K) (S : Set M) :
    Submodule.span R ((c • ·) '' S) =
      (Submodule.span R S).map (DistribSMul.toLinearMap R M c) := by
  rw [← Submodule.span_image]
  rfl

theorem submodule_iff_lem_154 {c : K} (hc : c ≠ 0) (S : Set M) (w : M) :
    w ∈ Submodule.span R ((c • ·) '' S) ↔ c⁻¹ • w ∈ Submodule.span R S := by
  rw [submodule_eq_lem_90, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [inv_smul_smul₀ hc] using hy
  · intro h
    exact ⟨_, h, by simp [smul_inv_smul₀ hc]⟩

end Span

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem norm_eq_lem {ι : Type} {V : ValuationSubring F} (s : Finset ι) (a : V.ValueGroup) (f : ι → V.ValueGroup) :
    (s.sup fun i => a * f i) = a * s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih]
    exact (Monotone.map_sup (f := (a * ·)) (fun _ _ h => mul_le_mul_right h a) _ _).symm

theorem val_iff_lem_102 {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 :=
  (V.valuation_eq_one_iff ⟨_, hV c⟩).1
    (IsUnit.of_mul_eq_one (a := (⟨_, hV c⟩ : V)) ⟨_, hV c⁻¹⟩ (by ext; simp [hc]))

variable {c : Ω} (d : Finset (MatrixLinearBaseNs Ω F ρ))

theorem matrix_linear_eq_lem_7338 : ((sum_eq_lem_1098 (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) : Finset (Fin ρ → Ω)) : Set (Fin ρ → Ω)) =
    (c • ·) '' (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) := by
  simp only [sum_eq_lem_1098, Finset.coe_image, Set.image_image]
  rfl

theorem matrix_linear_eq_lem_14056 : ((subsetLogPrice (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) : Finset (IsMultiplicativeSpectrumPoint F ρ)) : Set (IsMultiplicativeSpectrumPoint F ρ)) =
    (algebraMap Ω F c • ·) '' (subsetLogPrice d : Set (IsMultiplicativeSpectrumPoint F ρ)) := by
  simp only [subsetLogPrice, Finset.coe_image, Set.image_image]
  congr 1
  funext i
  exact (algebraMap_smul F c i.g).symm

theorem val_eq_lem_438 (V : ValuationSubring F) :
    mvpoly_poly_ideal_mem_lem_34 (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) V = V.valuation (algebraMap Ω F c) * mvpoly_poly_ideal_mem_lem_34 d V := by
  unfold mvpoly_poly_ideal_mem_lem_34
  rw [Finset.sup_image, ← norm_eq_lem]
  congr 1
  funext i
  simp [MatrixLinearBaseNs.matrix_linear_le_lem_2338, Algebra.smul_def]

theorem val_eq_lem_272 (V : ValuationSubring F) :
    sumDef_8 (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) V = V.valuation (algebraMap Ω F c) * sumDef_8 d V := by
  unfold sumDef_8
  rw [Finset.sup_image, ← norm_eq_lem]
  congr 1
  funext i
  simp [MatrixLinearBaseNs.matrix_linear_le_lem_2338, Algebra.smul_def]

variable {d}

theorem matrix_linear_eq_lem_5560 (b : Valuation Ω ℝ≥0) (hc : c ≠ 0) : core_arithmetic_mem_lem_4 b (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) = core_arithmetic_mem_lem_4 b d := by
  ext v
  simp only [core_arithmetic_mem_lem_4, Set.mem_ofPred_eq, Finset.forall_mem_image]
  refine forall₂_congr fun i _ => ?_
  rw [matrix_linear_eq_lem_7338, submodule_iff_lem_154 hc, smul_smul]
  have h : c⁻¹ * (i.matrix_linear_le_lem_2338 c).c = i.c := by simp [MatrixLinearBaseNs.matrix_linear_le_lem_2338, hc]
  rw [h]

theorem matrix_linear_prop_lem_626 {E P : Set (Fin ρ → Ω)} {G : Set (IsMultiplicativeSpectrumPoint F ρ)} {V : ValuationSubring F} {u x σ : F}
    (hc : c ≠ 0) (h : WittSubspaceNs8 E P G V u x σ) :
    WittSubspaceNs8 E ((c • ·) '' P) ((algebraMap Ω F c • ·) '' G) V (algebraMap Ω F c * u) x (algebraMap Ω F c * σ) := by
  obtain ⟨p, hp, ⟨c₀, p₀, hp₀, rfl⟩, w, hw⟩ := h
  refine ⟨c₀ • p₀, hp, ⟨c₀ / c, c • p₀, ⟨p₀, hp₀, rfl⟩, ?_⟩, algebraMap Ω F c • w, ?_⟩
  · rw [smul_smul, div_mul_cancel₀ _ hc]
  have key : (fun e => (algebraMap Ω F c * u) • up F e) '' E ∪
      {((algebraMap Ω F c * u) / x) • up F (c₀ • p₀), (algebraMap Ω F c • w, algebraMap Ω F c * σ)} =
      (algebraMap Ω F c • ·) '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c₀ • p₀), (w, σ)}) := by
    rw [Set.image_union, Set.image_pair, Set.image_image]
    congr 1
    · congr 1
      funext e
      rw [smul_smul]
    · rw [smul_smul, mul_div_assoc]
      rfl
  rw [key, submodule_eq_lem_90, submodule_eq_lem_90, hw]

variable {t : Ω} {E : Ext Ω F ρ r} {n : ℕ} {b : Valuation Ω ℝ≥0}

theorem matrix_linear_prop_lem_424 (hc : c ≠ 0) (h : ConvexMeasureNs1540 E n d) : ConvexMeasureNs1540 E n (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) where
  base := by
    obtain ⟨⟨i, hi, hci⟩, hs⟩ := h.base
    refine ⟨⟨i.matrix_linear_le_lem_2338 c, Finset.mem_image_of_mem _ hi, mul_ne_zero hc hci⟩, ?_⟩
    rw [matrix_linear_eq_lem_7338, eq_top_iff]
    intro v _
    rw [submodule_iff_lem_154 hc, hs]
    trivial
  sec V hV := by
    have h1 := val_iff_lem_102 hV hc
    obtain ⟨h₁, h₂, h₃⟩ := h.sec V hV
    refine ⟨by rw [val_eq_lem_438, h1, one_mul, h₁], by rw [val_eq_lem_272, h1, one_mul, h₂], ?_⟩
    intro i' hi' j
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have e : (i.matrix_linear_le_lem_2338 c).g.1 j - (i.matrix_linear_le_lem_2338 c).g.2 * E.complexAnalyticDef_2 V j = algebraMap Ω F c * (i.g.1 j - i.g.2 * E.complexAnalyticDef_2 V j) := by
      simp only [MatrixLinearBaseNs.matrix_linear_le_lem_2338, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      simp only [Algebra.smul_def]
      ring
    rw [val_eq_lem_438, h1, one_mul, e, map_mul, h1, one_mul]
    exact h₃ i hi j

theorem matrix_linear_ne_zero_lem_472 (hc : c ≠ 0) {V : ValuationSubring F} (h : ConvexMeasureNs1206 t E b d V) : ConvexMeasureNs1206 t E b (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, h_coeff_eq_hyp_48, heq⟩ := h
  refine ⟨algebraMap Ω F c * u, x, algebraMap Ω F c * σ, mul_ne_zero hC hu, hx, mul_ne_zero hC hσ,
    by rw [map_mul, hvu, val_eq_lem_438], hxV, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_5560 b hc, matrix_linear_eq_lem_7338, matrix_linear_eq_lem_14056]
    exact matrix_linear_prop_lem_626 hc h_coeff_eq_hyp_48
  · rw [map_mul] at heq
    have := congrArg (V.valuation (algebraMap Ω F c) ^ 3 * ·) heq
    simp only [map_mul, mul_pow] at this ⊢
    simpa only [mul_assoc, mul_left_comm] using this

theorem matrix_linear_ne_zero_lem_204 (hc : c ≠ 0) {V : ValuationSubring F} (h : IsSubmoduleAbsExistsPred42 E d V) : IsSubmoduleAbsExistsPred42 E (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  intro i' hi'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
  have h_closed_hyp_32 : {ω | ∃ i' ∈ d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c), ∃ i'' ∈ d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c), ω = i'.s • matrixDef_2 E.a E.X.D i''.φ} =
      (algebraMap Ω F c • ·) '' {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • matrixDef_2 E.a E.X.D i''.φ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨core_arithmetic_le_lem_4728, h1, rfl⟩, _, ⟨core_arithmetic_le_lem_2850, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨core_arithmetic_le_lem_4728, h1, core_arithmetic_le_lem_2850, h2, rfl⟩, by rw [show (core_arithmetic_le_lem_4728.matrix_linear_le_lem_2338 c).s = algebraMap Ω F c * core_arithmetic_le_lem_4728.s from Algebra.smul_def c core_arithmetic_le_lem_4728.s, mul_smul]; rfl⟩
    · rintro ⟨_, ⟨core_arithmetic_le_lem_4728, h1, core_arithmetic_le_lem_2850, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨core_arithmetic_le_lem_4728, h1, rfl⟩, _, ⟨core_arithmetic_le_lem_2850, h2, rfl⟩, by rw [show (core_arithmetic_le_lem_4728.matrix_linear_le_lem_2338 c).s = algebraMap Ω F c * core_arithmetic_le_lem_4728.s from Algebra.smul_def c core_arithmetic_le_lem_4728.s, mul_smul]; rfl⟩
  have h_step_hyp_45502 : rho E.κ (i.matrix_linear_le_lem_2338 c).g = algebraMap Ω F c • rho E.κ i.g := by
    rw [← artin_galois_eq_lem_6238, ← artin_galois_eq_lem_6238, ← map_smul]
    congr 1
    exact (algebraMap_smul F c i.g).symm
  rw [h_closed_hyp_32, submodule_iff_lem_154 hC, h_step_hyp_45502, inv_smul_smul₀ hC]
  exact h i hi

theorem matrix_linear_eq_lem_8288 {μ : Place Ω F → ℝ} (h : IsValIffPred2 t E b d μ) : IsValIffPred2 t E b (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) μ := by
  intro y V hV
  obtain ⟨c₀, hc₀, hl, hle⟩ := h y V hV
  refine ⟨c₀, hc₀, hl, ?_⟩
  rw [val_eq_lem_438, val_eq_lem_272]
  have := mul_le_mul_right hle (V.valuation (algebraMap Ω F c) ^ 3)
  simp only [mul_pow] at this ⊢
  simpa only [mul_assoc, mul_left_comm] using this

theorem matrix_linear_eq_lem_9352 [MatrixLinearNs232 Ω F] (hM : ArtinGaloisStruct316) (hC : ArtinGaloisStruct412) (X : Frame Ω F) (μ : Place Ω F → ℝ) (m : ℤ)
    {a : Ω} (ha : a ≠ 0) (q : F) : matrixLinearDef_392 X μ m (a • q) = matrixLinearDef_392 X μ m q := by
  have : core_arithmetic_eq_lem_300 Ω (a • q) = core_arithmetic_eq_lem_300 Ω q := by
    unfold core_arithmetic_eq_lem_300
    congr 1
    funext P
    rw [Algebra.smul_def]
    exact P.matrix_linear_eq_lem_1704 hM hC ha q
  rw [matrixLinearDef_392, matrixLinearDef_392, this]

theorem matrix_linear_prop_lem_1204 [MatrixLinearNs232 Ω F] (hM : ArtinGaloisStruct316) (hO : ArtinGaloisStruct412) (hc : c ≠ 0) {μ : Place Ω F → ℝ}
    {𝒱 : Finset (ValuationSubring F)} {z : ℝ} (h : Count2 t E n b d μ 𝒱 z) :
    Count2 t E n b (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) μ 𝒱 z where
  conjecture_proved_entry := h.conjecture_proved_entry
  depth := matrix_linear_eq_lem_8288 h.depth
  top q hq polynomial_rings_eq_lem_1442 core_arithmetic_eq_lem_15176 := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) polynomial_rings_eq_lem_1442
    have := h.top (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, core_arithmetic_eq_lem_15176 V hV, val_eq_lem_272, ← mul_assoc, e, one_mul]
    rwa [matrix_linear_eq_lem_9352 hM hO _ _ _ (inv_ne_zero hc)] at this
  twist q hq polynomial_rings_eq_lem_1442 core_arithmetic_eq_lem_15176 := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) polynomial_rings_eq_lem_1442
    have := h.twist (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, core_arithmetic_eq_lem_15176 V hV, val_eq_lem_438, ← mul_assoc, e, one_mul]
    rwa [matrix_linear_eq_lem_9352 hM hO _ _ _ (inv_ne_zero hc)] at this
  can := h.can

theorem matrix_linear_prop_lem_2018 (hc : c ≠ 0) (h : PolynomialRingsNs232 L t E n b d) : PolynomialRingsNs232 L t E n b (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) where
  adm := matrix_linear_prop_lem_424 hc h.adm
  coreArithmeticDef_826 V hV := matrix_linear_ne_zero_lem_472 hc (h.coreArithmeticDef_826 V hV)
  log V hV := matrix_linear_ne_zero_lem_204 hc (h.log V hV)
  prop_fld_1032 := by
    rw [matrix_linear_eq_lem_5560 b hc]
    exact h.prop_fld_1032

theorem matrix_linear_eq_lem_12550 (hc : c ≠ 0) {z y : ℝ} (h : IsSubmoduleMatrixDetExistsPred4 E b d z y) : IsSubmoduleMatrixDetExistsPred4 E b (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) z y := by
  unfold IsSubmoduleMatrixDetExistsPred4 at h ⊢
  rw [matrix_linear_eq_lem_5560 b hc]
  exact h

end CoreArithmeticNs3364

open CoreArithmeticNs3364 in
theorem artin_galois_ne_zero_lem_468 : IsSchemesCurvesEqPred110 := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b n d y c hc hG
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨matrix_linear_prop_lem_2018 hc hF, z, μ, 𝒱, matrix_linear_eq_lem_12550 hc hP, matrix_linear_prop_lem_1204 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 hc hC⟩

end Arithmetic2.Parshin.ArtinGaloisNs2
