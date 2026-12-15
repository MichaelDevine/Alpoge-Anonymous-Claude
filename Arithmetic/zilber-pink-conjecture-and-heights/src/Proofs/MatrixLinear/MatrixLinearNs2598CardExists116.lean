import Proofs.CoreArithmetic.CoreArithmeticNs192MatrixMatrix34

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.MatrixLinearNs2598
open Matrix Complex CoreArithmeticNs192.ConvexMeasureNs1588
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 Lie IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g} {j : G → ArtinGaloisNs1088 g → ℂ} {w k : ℕ} {f : ArtinGaloisNs1088 g → ℂ}

theorem card_exists_lem_116 (Y : AbelianHeightsNs14 g ℝ) : (Yᵀ * Y).trace = ∑ x : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g), Y x.1 x.2 ^ 2 := by
  rw [Fintype.sum_prod_type_right]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, sq]

theorem matrix_linear_exists_lem_196 (Y : AbelianHeightsNs14 g ℝ) : 0 ≤ (Yᵀ * Y).trace := card_exists_lem_116 Y ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem artin_galois_le_lem_1308 (ψ : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ) : ∃ C : ℝ, ∀ Y, 1 + ((ψ Y)ᵀ * ψ Y).trace ≤ C * (1 + (Yᵀ * Y).trace) := by
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ Y, ((ψ Y)ᵀ * ψ Y).trace ≤ (Yᵀ * Y).trace * c := by
    refine ⟨∑ y : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g), ∑ x : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g),
      ψ (single x.1 x.2 1) y.1 y.2 ^ 2, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, fun Y => ?_⟩
    rw [card_exists_lem_116, card_exists_lem_116, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => le_trans (le_of_eq ?_) (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have h1 : Y = ∑ x : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g), Y x.1 x.2 • single x.1 x.2 (1 : ℝ) := by
      rw [Fintype.sum_prod_type]
      simpa only [smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single Y
    conv_lhs => rw [h1, map_sum, Matrix.sum_apply]
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
  refine ⟨1 + c, fun Y => ?_⟩
  nlinarith [hc Y, matrix_linear_exists_lem_196 Y]

theorem det_lt_lem {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : 0 < (τ.map im).det := PosDef.det_pos h.1.2

theorem artin_galois_ne_zero_lem_398 (D : SchemesCurvesNs262 𝔥 a j w) (γ : G) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : j γ τ ≠ 0 := fun h0 => by
  have := D.threeSiteGhzOrWittVar γ τ h
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul] at this
  exact (pow_pos (det_lt_lem h) w).ne this

def idealIdealDef (a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g) (j : G → ArtinGaloisNs1088 g → ℂ) (k : ℕ) (f : ArtinGaloisNs1088 g → ℂ) (γ : G) (τ : ArtinGaloisNs1088 g) : ℂ := f (a γ τ) / j γ τ ^ k

def PolynomialRingsNs712 (𝔥 : Lie g) (e : ℕ) (f : ArtinGaloisNs1088 g → ℂ) : Prop := ComplexAnalyticNs154 (IsAbsExistsPred6 𝔥) f ∧ ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ IsAbsExistsPred6 𝔥, ∀ Y,
  IsSubmoduleEqPred8 τ Y → ‖f τ‖ ^ 2 * (τ.map im).det ^ e ≤ C * (1 + (Yᵀ * Y).trace) ^ n

theorem sum_prod_mem_of_mvpoly_poly_lem_24 {ι : Type} {e : ℕ} (F : ι → ArtinGaloisNs1088 g → ℂ) (h : ∀ i, PolynomialRingsNs712 𝔥 e (F i)) (s : Finset ι) :
    PolynomialRingsNs712 𝔥 (e * s.card) fun τ => ∏ i ∈ s, F i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨differentiableOn_const 1, 1, 0, fun τ _ Y _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨h1, C, n, h2⟩ := h i
    obtain ⟨h3, C', n', h4⟩ := ih
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨DifferentiableOn.mul h1 h3, C * C', n + n', fun τ hτ Y hY => ?_⟩
    have p := det_lt_lem hτ
    rw [norm_mul, mul_pow, mul_add_one, add_comm _ e, pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm C]
    exact mul_le_mul (h2 τ hτ Y hY) (h4 τ hτ Y hY) (by positivity) (le_trans (by positivity) (h2 τ hτ Y hY))

theorem matrix_linear_eq_lem_1580 (D : SchemesCurvesNs262 𝔥 a j w) (h : PolynomialRingsNs712 𝔥 (w * k) f) (γ : G) : PolynomialRingsNs712 𝔥 (w * k) (idealIdealDef a j k f γ) := by
  obtain ⟨h1, C, n, h2⟩ := h
  obtain ⟨-, ψ, -, h3⟩ := D.rat γ
  obtain ⟨C', h4⟩ := artin_galois_le_lem_1308 ψ
  have a1 := DifferentiableOn.comp (f := fun (τ : Fin g → Fin g → ℂ) p q => a γ (Matrix.of τ) p q) h1
    (differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q => (D.artin_galois_prop_lem_1672 γ).2 p q) fun τ hτ => ((D.mul _ hτ).2 γ).1
  have a2 := (DifferentiableOn.pow (D.artin_galois_prop_lem_1672 γ).1 k).inv fun τ hτ => pow_ne_zero k (artin_galois_ne_zero_lem_398 D γ hτ)
  refine ⟨(a1.mul a2).congr fun τ _ => div_eq_mul_inv _ _, |C| * C' ^ n, n, fun τ hτ Y hY => ?_⟩
  have h5 := h2 _ ((D.mul τ hτ).2 γ).1 _ (h3 τ hτ Y hY)
  have core_arithmetic_eq_lem_23628 : 0 ≤ 1 + ((ψ Y)ᵀ * ψ Y).trace := add_nonneg zero_le_one (matrix_linear_exists_lem_196 _)
  have h7 : ‖j γ τ‖ ≠ 0 := norm_ne_zero_iff.2 (artin_galois_ne_zero_lem_398 D γ hτ)
  rw [idealIdealDef, norm_div, norm_pow, pow_mul, ← D.threeSiteGhzOrWittVar γ τ hτ, mul_pow, div_pow, pow_right_comm _ k 2, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ h7)), ← pow_mul, mul_assoc, ← mul_pow]
  exact h5.trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ core_arithmetic_eq_lem_23628 (h4 Y) n) (pow_nonneg core_arithmetic_eq_lem_23628 n) (abs_nonneg C))

theorem matrix_linear_mem_lem_518 (D : SchemesCurvesNs262 𝔥 a j w) (γ δ : G) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) :
    idealIdealDef a j k f γ (a δ τ) = j δ τ ^ k * idealIdealDef a j k f (γ * δ) τ := by
  obtain ⟨h1, h2⟩ := ((D.mul τ h).2 δ).2 γ
  rw [idealIdealDef, idealIdealDef, h1, h2, mul_pow, ← mul_div_assoc, mul_comm, mul_div_mul_right _ _ (pow_ne_zero _ (artin_galois_ne_zero_lem_398 D δ h))]

theorem matrix_linear_mem_lem_1726 (D : SchemesCurvesNs262 𝔥 a j w) {Λ : Subgroup G} (hf : IsForm 𝔥 a j w Λ k f) {γ δ : G} (hγ : γ * δ⁻¹ ∈ Λ)
    {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : idealIdealDef a j k f γ τ = idealIdealDef a j k f δ τ := by
  obtain ⟨h0, h3⟩ := (D.mul τ h).2 δ
  obtain ⟨h1, h2⟩ := h3 (γ * δ⁻¹)
  rw [inv_mul_cancel_right] at h1 h2
  rw [idealIdealDef, idealIdealDef, h1, h2, hf.inv _ hγ _ h0, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (artin_galois_ne_zero_lem_398 D _ h0))]

theorem artin_galois_eq_zero_lem_526 (D : SchemesCurvesNs262 𝔥 a j w) (γ : G) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : idealIdealDef a j k f γ τ = 0 ↔ f (a γ τ) = 0 := by
  rw [idealIdealDef, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (artin_galois_ne_zero_lem_398 D γ h))]

theorem norm_integral_eq_of_measurable_lem : MatrixLinearNs2598 := by
  intro g 𝔥 G _ a j w D Λ f ⟨k, hf⟩
  have h0 := fun γ => matrix_linear_eq_lem_1580 D ⟨hf.holo, hf.submodule_mem_lem_284⟩ γ
  refine ⟨fun hN γ => ⟨_, ⟨k, (h0 γ).1, fun δ hδ τ hτ => ?_, (h0 γ).2⟩, fun τ hτ => artin_galois_eq_zero_lem_526 D γ hτ⟩, fun hI Γ => ?_⟩
  · rw [matrix_linear_mem_lem_518 D _ _ hτ, matrix_linear_mem_lem_1726 D hf (hN.conj_mem δ hδ γ) hτ]
  haveI := Fintype.ofFinite (Γ ⧸ Λ.subgroupOf Γ)
  have h1 : ∀ (x : Γ) (q : Γ ⧸ Λ.subgroupOf Γ), (x : Γ ⧸ Λ.subgroupOf Γ) = q → ∀ τ ∈ IsAbsExistsPred6 𝔥,
      idealIdealDef a j k f x.1⁻¹ τ = idealIdealDef a j k f q.out.1⁻¹ τ := fun x q e τ hτ => matrix_linear_mem_lem_1726 D hf (by
    rw [inv_inv]
    exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (e.trans q.out_eq.symm))) hτ
  have h2 := sum_prod_mem_of_mvpoly_poly_lem_24 (fun q : Γ ⧸ Λ.subgroupOf Γ => idealIdealDef a j k f q.out.1⁻¹) (fun q => h0 _) Finset.univ
  rw [mul_assoc] at h2
  refine ⟨_, ⟨_, h2.1, fun δ hδ τ hτ => ?_, h2.2⟩, fun τ hτ => ?_⟩
  · rw [pow_mul, ← Finset.prod_const, ← Equiv.prod_comp (MulAction.toPerm (⟨δ, hδ⟩ : Γ)⁻¹)
      fun q : Γ ⧸ Λ.subgroupOf Γ => idealIdealDef a j k f q.out.1⁻¹ τ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [matrix_linear_mem_lem_518 D _ _ hτ, MulAction.toPerm_apply, ← h1 ((⟨δ, hδ⟩ : Γ)⁻¹ * q.out) _
      (MulAction.Quotient.coe_smul_out _ (⟨δ, hδ⟩ : Γ)⁻¹ q) τ hτ]
    simp
  · rw [Finset.prod_eq_zero_iff]
    refine ⟨fun ⟨q, _, h⟩ => ⟨_, inv_mem q.out.2, (artin_galois_eq_zero_lem_526 D _ hτ).1 h⟩, fun ⟨γ, hγ, h⟩ =>
      ⟨_, Finset.mem_univ _, (h1 (⟨γ, hγ⟩ : Γ)⁻¹ _ rfl τ hτ).symm.trans ((artin_galois_eq_zero_lem_526 D _ hτ).2 ?_)⟩⟩
    simpa using h

end CoreArithmeticNs192.MatrixLinearNs2598
