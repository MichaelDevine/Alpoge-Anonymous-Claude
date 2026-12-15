import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.MatrixLinear.MatrixLinearNs2372WittSubspace798
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def CoreArithmeticNs3616 (a b : AbelianHeightsNs14 g ℚ) (𝔩 h_step_hyp_27536 : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ a * A * b ∈ h_step_hyp_27536

private def matrixLinearDef_238 (c d : AbelianHeightsNs14 g ℚ) (hdc : d * c = 1) (𝔩 : Lie g) : Lie g where
  carrier := {A | c * A * d ∈ 𝔩}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, mul_add, add_mul] at *
    exact add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq, mul_smul_comm, smul_mul_assoc] at *
    exact 𝔩.smul_mem r hx
  lie_mem' := by
    intro x y hx hy
    have hl := 𝔩.lie_mem hx hy
    simp only [Set.mem_ofPred_eq, Ring.lie_def] at *
    convert hl using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc d c, hdc, one_mul, ← mul_assoc]

private lemma matrix_linear_prop_lem_224 (a b : AbelianHeightsNs14 g ℚ) (hba : b * a = 1) (h_step_hyp_27536 : Lie g) :
    CoreArithmeticNs3616 a b (matrixLinearDef_238 a b hba h_step_hyp_27536) h_step_hyp_27536 := fun _ => Iff.rfl

private lemma matrix_linear_prop_lem_1928 {a b : AbelianHeightsNs14 g ℚ} (hab : a * b = 1) {𝔩 h_step_hyp_27536 : Lie g}
    (h : CoreArithmeticNs3616 a b 𝔩 h_step_hyp_27536) : CoreArithmeticNs3616 b a h_step_hyp_27536 𝔩 := by
  intro B
  rw [h]
  have : a * (b * B * a) * b = B := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]
  rw [this]

private lemma core_arithmetic_exists_of_inj_sum_lem_2 {a b : AbelianHeightsNs14 g ℚ} (hab : a * b = 1) (hba : b * a = 1) (𝔩 : Lie g) :
    ∃ h_step_hyp_27536, CoreArithmeticNs3616 a b 𝔩 h_step_hyp_27536 :=
  ⟨matrixLinearDef_238 b a hab 𝔩, matrix_linear_prop_lem_1928 hba (matrix_linear_prop_lem_224 b a hab 𝔩)⟩

private lemma matrix_eq_lem_766 (A B : AbelianHeightsNs14 g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma matrix_eq_lem_2090 : toR (1 : AbelianHeightsNs14 g ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one

private lemma matrix_linear_mem_lem_2094 {a b : AbelianHeightsNs14 g ℚ} (hab : a * b = 1) : toR a * toR b = 1 := by
  rw [← matrix_eq_lem_766, hab, matrix_eq_lem_2090]

private lemma matrix_linear_mem_lem_2664 {a b : AbelianHeightsNs14 g ℚ} {𝔩 h_step_hyp_27536 : Lie g} (h : CoreArithmeticNs3616 a b 𝔩 h_step_hyp_27536) {Y : AbelianHeightsNs14 g ℝ}
    (hY : Y ∈ matrixLinearDef_666 𝔩) : toR a * Y * toR b ∈ matrixLinearDef_666 h_step_hyp_27536 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' : a * A * b ∈ h_step_hyp_27536 := (h A).1 hA
    have : toR a * A.map (Rat.cast : ℚ → ℝ) * toR b = toR (a * A * b) := by
      rw [matrix_eq_lem_766, matrix_eq_lem_766]; rfl
    rw [this]
    exact Submodule.subset_span ⟨_, hA', rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

private lemma matrix_linear_iff_lem_860 {a b : AbelianHeightsNs14 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_step_hyp_27536 : Lie g}
    (h : CoreArithmeticNs3616 a b 𝔩 h_step_hyp_27536) (Y : AbelianHeightsNs14 g ℝ) : Y ∈ matrixLinearDef_666 𝔩 ↔ toR a * Y * toR b ∈ matrixLinearDef_666 h_step_hyp_27536 := by
  refine ⟨matrix_linear_mem_lem_2664 h, fun hY => ?_⟩
  have := matrix_linear_mem_lem_2664 (matrix_linear_prop_lem_1928 hab h) hY
  have h_eq_hyp_4556 := matrix_linear_mem_lem_2094 hba
  rwa [← mul_assoc, ← mul_assoc, h_eq_hyp_4556, one_mul, mul_assoc, h_eq_hyp_4556, mul_one] at this

private lemma matrix_linear_prop_lem_340 {a b : AbelianHeightsNs14 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {A : AbelianHeightsNs14 g ℚ} (hA : PolynomialRingsNs660 A) : PolynomialRingsNs660 (a * A * b) := by
  have matrix_eq_zero_lem_168 : aᵀ * J (Fin g) ℚ * a = J (Fin g) ℚ := SymplecticGroup.mem_iff'.1 ha
  have hbt : bᵀ * aᵀ = 1 := by rw [← transpose_mul, hab, transpose_one]
  unfold PolynomialRingsNs660 at hA ⊢
  have key : aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a = 0 := by
    have e1 : aᵀ * (a * A * b)ᵀ = Aᵀ * aᵀ := by
      rw [← transpose_mul, ← transpose_mul, mul_assoc, mul_assoc, hba, mul_one]
    have e2 : (a * A * b) * a = a * A := by rw [mul_assoc, hba, mul_one]
    calc aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a
        = (aᵀ * (a * A * b)ᵀ) * J (Fin g) ℚ * a + aᵀ * J (Fin g) ℚ * ((a * A * b) * a) := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = Aᵀ * (aᵀ * J (Fin g) ℚ * a) + (aᵀ * J (Fin g) ℚ * a) * A := by
          rw [e1, e2]; simp only [mul_assoc]
      _ = 0 := by rw [matrix_eq_zero_lem_168, hA]
  calc (a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)
      = bᵀ * (aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a) * b := by
        rw [← mul_assoc bᵀ, ← mul_assoc bᵀ, hbt, one_mul, mul_assoc _ a b, hab, mul_one]
    _ = 0 := by rw [key, mul_zero, zero_mul]

private def matrixLinearDef_72 {K : Type} [Field K] (a b : AbelianHeightsNs14 g K) (hab : a * b = 1) (hba : b * a = 1) :
    AbelianHeightsNs14 g K ≃ₗ[K] AbelianHeightsNs14 g K where
  toFun Y := a * Y * b
  invFun Y := b * Y * a
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  left_inv x := by
    simp only [← mul_assoc, hba, one_mul]
    rw [mul_assoc, hba, mul_one]
  right_inv x := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]

private lemma finrank_eq_of_submodule_lem_28 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (p q : Submodule K V) (h : ∀ x, x ∈ p ↔ e x ∈ q) :
    Module.finrank K q = Module.finrank K p := by
  have : p.map (e : V →ₗ[K] V) = q := by
    ext x
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply]
  rw [← this]
  exact LinearEquiv.finrank_map_eq e p

private lemma matrix_linear_iff_lem_1248 {A B : AbelianHeightsNs14 g ℝ} (hBA : B * A = 1) {τ τ' : ArtinGaloisNs1088 g}
    (hcx : artinGaloisDef_132 τ' = A * artinGaloisDef_132 τ * B) (Y : AbelianHeightsNs14 g ℝ) : Y ∈ norm_sum_le_lem τ ↔ A * Y * B ∈ norm_sum_le_lem τ' := by
  simp only [norm_sum_le_lem, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, hcx]
  have e : A * artinGaloisDef_132 τ * B * (A * Y * B) + A * Y * B * (A * artinGaloisDef_132 τ * B) =
      A * (artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ) * B := by
    simp only [mul_add, add_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc B A, hBA, one_mul, ← mul_assoc]
  rw [e]
  constructor
  · intro h0; rw [h0, mul_zero, zero_mul]
  · intro h0
    have := congrArg (fun Z => B * Z * A) h0
    simpa only [← mul_assoc, hBA, one_mul, mul_assoc _ B A, mul_zero, zero_mul, mul_one] using this

private lemma matrix_linear_eq_lem_13280 {K : Type} [Field K] {A B : AbelianHeightsNs14 g K} (hBA : B * A = 1) (X Y : AbelianHeightsNs14 g K) :
    A * X * B * (A * Y * B) = A * (X * Y) * B := by
  simp only [mul_assoc]
  rw [← mul_assoc B A, hBA, one_mul]

private lemma matrix_linear_eq_lem_608 {K : Type} [Field K] {A B : AbelianHeightsNs14 g K} (hAB : A * B = 1) (X : AbelianHeightsNs14 g K) :
    A * (B * X * A) * B = X := by
  simp only [← mul_assoc, hAB, one_mul]
  rw [mul_assoc, hAB, mul_one]

private lemma matrix_linear_eq_lem_112 {K : Type} [Field K] {A B : AbelianHeightsNs14 g K} (hBA : B * A = 1) (X : AbelianHeightsNs14 g K) :
    (A * X * B).trace = X.trace := by
  rw [trace_mul_comm, ← mul_assoc, hBA, one_mul]

private lemma matrix_linear_eq_lem_4678 (a b X : AbelianHeightsNs14 g ℚ) : toR (a * X * b) = toR a * toR X * toR b := by
  rw [matrix_eq_lem_766, matrix_eq_lem_766]

private lemma matrix_linear_eq_lem_11424 {a b : AbelianHeightsNs14 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_step_hyp_27536 : Lie g}
    (h : CoreArithmeticNs3616 a b 𝔩 h_step_hyp_27536) {τ τ' : ArtinGaloisNs1088 g} (hcx : artinGaloisDef_132 τ' = toR a * artinGaloisDef_132 τ * toR b) :
    finrankDef_12 h_step_hyp_27536 τ' = finrankDef_12 𝔩 τ := by
  unfold finrankDef_12
  rw [finrank_eq_of_submodule_lem_28 (matrixLinearDef_72 (toR a) (toR b) (matrix_linear_mem_lem_2094 hab) (matrix_linear_mem_lem_2094 hba))
    (matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ) (matrixLinearDef_666 h_step_hyp_27536 ⊓ norm_sum_le_lem τ')]
  intro Y
  rw [Submodule.mem_inf, Submodule.mem_inf, matrix_linear_iff_lem_860 hab hba h Y, matrix_linear_iff_lem_1248 (matrix_linear_mem_lem_2094 hba) hcx Y]
  rfl

private lemma finrank_eq_lem_340 {a b : AbelianHeightsNs14 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_step_hyp_27536 : Lie g}
    (h : CoreArithmeticNs3616 a b 𝔩 h_step_hyp_27536) : Module.finrank ℚ h_step_hyp_27536 = Module.finrank ℚ 𝔩 :=
  finrank_eq_of_submodule_lem_28 (matrixLinearDef_72 a b hab hba) 𝔩.toSubmodule h_step_hyp_27536.toSubmodule h

private lemma matrix_linear_mem_lem_1690 (τ : ArtinGaloisNs1088 g) (A : AbelianHeightsNs14 g ℚ) : A ∈ submoduleDef_14 τ ↔ ∀ 𝔥 : Lie g, artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥 → A ∈ 𝔥 := by
  rw [submoduleDef_14, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

private lemma matrix_linear_prop_lem_1142 {a b : AbelianHeightsNs14 g ℚ} (hab : a * b = 1) (hba : b * a = 1) {τ τ' : ArtinGaloisNs1088 g}
    (hcx : artinGaloisDef_132 τ' = toR a * artinGaloisDef_132 τ * toR b) : CoreArithmeticNs3616 a b (submoduleDef_14 τ) (submoduleDef_14 τ') := by
  intro A
  rw [matrix_linear_mem_lem_1690, matrix_linear_mem_lem_1690]
  constructor
  · intro hA h_step_hyp_41076 h_step_hyp_56628
    have hc := matrix_linear_prop_lem_224 a b hba h_step_hyp_41076
    exact (hc A).1 (hA _ ((matrix_linear_iff_lem_860 hab hba hc _).2 (hcx ▸ h_step_hyp_56628)))
  · intro hA 𝔥 h_iff_hyp_74
    obtain ⟨h_step_hyp_41076, hc⟩ := core_arithmetic_exists_of_inj_sum_lem_2 hab hba 𝔥
    exact (hc A).2 (hA h_step_hyp_41076 (hcx ▸ matrix_linear_mem_lem_2664 hc h_iff_hyp_74))

private lemma matrix_linear_prop_lem_1966 {a b : AbelianHeightsNs14 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ)
    (hb : b ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1) (hba : b * a = 1) {τ τ' : ArtinGaloisNs1088 g}
    (hτ' : τ' ∈ absDef_314 g) (hcx : artinGaloisDef_132 τ' = toR a * artinGaloisDef_132 τ * toR b) (hτ : CombinatoricsGraphNs366 τ) : CombinatoricsGraphNs366 τ' := by
  obtain ⟨-, t, ht, abs_eq_lem_1044⟩ := hτ
  refine ⟨hτ', a * t * b, matrix_linear_prop_lem_340 ha hab hba ht, fun A hA h_le_hyp_8720 => ?_⟩
  have h_ne_zero_hyp_1368 : PolynomialRingsNs660 (b * A * a) := matrix_linear_prop_lem_340 hb hba hab hA
  have hcomm : b * A * a * t = t * (b * A * a) := by
    calc b * A * a * t = b * (A * (a * t * b)) * a := by simp only [mul_assoc, hba, mul_one]
      _ = b * ((a * t * b) * A) * a := by rw [h_le_hyp_8720]
      _ = t * (b * A * a) := by
        simp only [mul_assoc]
        rw [← mul_assoc b a, hba, one_mul]
  have h0 := abs_eq_lem_1044 _ h_ne_zero_hyp_1368 hcomm
  have hA : toR A = toR a * toR (b * A * a) * toR b := by
    rw [← matrix_linear_eq_lem_4678, matrix_linear_eq_lem_608 hab]
  rw [hcx, hA, matrix_linear_eq_lem_13280 (matrix_linear_mem_lem_2094 hba), matrix_linear_eq_lem_13280 (matrix_linear_mem_lem_2094 hba), h0]

private lemma matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma matrix_eq_lem_1702 : combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma matrix_linear_prop_lem_2230 {a b : AbelianHeightsNs14 g ℤ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 h_step_hyp_27536 : Lie g}
    (h : CoreArithmeticNs3616 (combinatoricsGraphDef_32 a) (combinatoricsGraphDef_32 b) 𝔩 h_step_hyp_27536) (N : ℕ) (hN : SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N) :
    SchemesCurvesNs30 (h_step_hyp_27536 : Set (AbelianHeightsNs14 g ℚ)) N := by
  have h_step_hyp_56538 : combinatoricsGraphDef_32 a * combinatoricsGraphDef_32 b = 1 := by rw [← matrix_eq_lem_772, hab, matrix_eq_lem_1702]
  have h_step_hyp_23566 : combinatoricsGraphDef_32 b * combinatoricsGraphDef_32 a = 1 := by rw [← matrix_eq_lem_772, hba, matrix_eq_lem_1702]
  obtain ⟨hN, hD⟩ := hN
  refine ⟨hN, fun A => ?_⟩
  obtain ⟨B₀, hB₀, hY⟩ := hD (b * A * a)
  refine ⟨a * B₀ * b, ?_, fun Y hY' => ?_⟩
  · rw [matrix_eq_lem_772, matrix_eq_lem_772]
    exact (h _).1 hB₀
  · have h_mem_hyp_3916 : combinatoricsGraphDef_32 b * Y * combinatoricsGraphDef_32 a ∈ 𝔩 := (matrix_linear_prop_lem_1928 h_step_hyp_56538 h Y).1 hY'
    have e₁ : combinatoricsGraphDef_32 a * ((N : ℚ) • combinatoricsGraphDef_32 (b * A * a) - combinatoricsGraphDef_32 B₀) * combinatoricsGraphDef_32 b =
        (N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 (a * B₀ * b) := by
      simp only [matrix_eq_lem_772]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, matrix_linear_eq_lem_608 h_step_hyp_56538]
    have e : ((N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 (a * B₀ * b)) * Y = combinatoricsGraphDef_32 a *
        ((((N : ℚ) • combinatoricsGraphDef_32 (b * A * a) - combinatoricsGraphDef_32 B₀) * (combinatoricsGraphDef_32 b * Y * combinatoricsGraphDef_32 a))) * combinatoricsGraphDef_32 b := by
      rw [← matrix_linear_eq_lem_13280 h_step_hyp_23566, e₁, matrix_linear_eq_lem_608 h_step_hyp_56538]
    rw [e, matrix_linear_eq_lem_112 h_step_hyp_23566]
    exact hY _ h_mem_hyp_3916

private lemma matrix_linear_prop_lem_1468 {a b : AbelianHeightsNs14 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_step_hyp_27536 : Lie g} (h : CoreArithmeticNs3616 a b 𝔩 h_step_hyp_27536) (mvpoly_poly_submodule_exists_lem_6 : IsMatrixMatrixEqZeroPred2 𝔩) : IsMatrixMatrixEqZeroPred2 h_step_hyp_27536 := by
  intro B hB
  have := matrix_linear_prop_lem_340 ha hab hba (mvpoly_poly_submodule_exists_lem_6 _ ((matrix_linear_prop_lem_1928 hab h B).1 hB))
  rwa [matrix_linear_eq_lem_608 hab] at this

private lemma matrix_linear_prop_lem_954 {a b : AbelianHeightsNs14 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_step_hyp_27536 : Lie g} (h : CoreArithmeticNs3616 a b 𝔩 h_step_hyp_27536) {τ τ' : ArtinGaloisNs1088 g} (hτ' : τ' ∈ absDef_314 g)
    (hcx : artinGaloisDef_132 τ' = toR a * artinGaloisDef_132 τ * toR b) (hN : ArtinGaloisNs1668 𝔩 τ) : ArtinGaloisNs1668 h_step_hyp_27536 τ' := by
  obtain ⟨-, mvpoly_poly_submodule_exists_lem_6, hn⟩ := hN
  refine ⟨hτ', matrix_linear_prop_lem_1468 ha hab hba h mvpoly_poly_submodule_exists_lem_6, fun B hB => ?_⟩
  have hB₀ := (matrix_linear_prop_lem_1928 hab h B).1 hB
  have hB : toR B = toR a * toR (b * B * a) * toR b := by
    rw [← matrix_linear_eq_lem_4678, matrix_linear_eq_lem_608 hab]
  have e : artinGaloisDef_132 τ' * toR B - toR B * artinGaloisDef_132 τ' =
      toR a * (artinGaloisDef_132 τ * toR (b * B * a) - toR (b * B * a) * artinGaloisDef_132 τ) * toR b := by
    rw [hcx, hB, matrix_linear_eq_lem_13280 (matrix_linear_mem_lem_2094 hba), matrix_linear_eq_lem_13280 (matrix_linear_mem_lem_2094 hba), mul_sub, sub_mul]
  rw [e]
  exact matrix_linear_mem_lem_2664 h (hn _ hB₀)

private lemma matrix_linear_prop_lem_2270 {a b : AbelianHeightsNs14 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_step_hyp_27536 : Lie g} (h : CoreArithmeticNs3616 a b 𝔩 h_step_hyp_27536) {τ τ' : ArtinGaloisNs1088 g} (hτ' : τ' ∈ absDef_314 g)
    (hcx : artinGaloisDef_132 τ' = toR a * artinGaloisDef_132 τ * toR b) (hT : CoreArithmeticNs236 𝔩 τ) : CoreArithmeticNs236 h_step_hyp_27536 τ' := by
  refine ⟨matrix_linear_prop_lem_954 ha hab hba h hτ' hcx hT.1, fun 𝔪 h_step_hyp_60104 => ?_⟩
  have hc := matrix_linear_prop_lem_224 a b hba 𝔪
  have hle : matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ ≤ matrixLinearDef_666 (matrixLinearDef_238 a b hba 𝔪) := by
    intro Y hY
    rw [Submodule.mem_inf] at hY
    exact (matrix_linear_iff_lem_860 hab hba hc Y).2
      (h_step_hyp_60104 (Submodule.mem_inf.2 ⟨matrix_linear_mem_lem_2664 h hY.1, (matrix_linear_iff_lem_1248 (matrix_linear_mem_lem_2094 hba) hcx Y).1 hY.2⟩))
  intro B hB
  have := (hc _).1 (hT.2 _ hle ((matrix_linear_prop_lem_1928 hab h B).1 hB))
  rwa [matrix_linear_eq_lem_608 hab] at this

private lemma matrix_linear_prop_lem_2174 {a b : AbelianHeightsNs14 g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 h_step_hyp_27536 : Lie g} (h : CoreArithmeticNs3616 a b 𝔩 h_step_hyp_27536) {τ τ' : ArtinGaloisNs1088 g} (hτ' : τ' ∈ absDef_314 g)
    (hcx : artinGaloisDef_132 τ' = toR a * artinGaloisDef_132 τ * toR b) (hA : ConvexMeasureNs1540 𝔩 τ) : ConvexMeasureNs1540 h_step_hyp_27536 τ' :=
  ⟨hτ', matrix_linear_prop_lem_1468 ha hab hba h hA.2.1, hcx ▸ matrix_linear_mem_lem_2664 h hA.2.2⟩

theorem det_eq_lem_296 : PolynomialRingsNs2336 := by
  intro g α hα
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα
  have hab : α * α⁻¹ = 1 := mul_nonsing_inv α hu
  have hba : α⁻¹ * α = 1 := nonsing_inv_mul α hu
  have hβ : α⁻¹ ∈ symplecticGroup (Fin g) ℚ := by
    have := (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ)⁻¹.2
    rwa [SymplecticGroup.coe_inv'] at this
  obtain ⟨-, -, matrix_linear_le_lem_796, hact⟩ := abelian_heights_eq_lem_1568 g
  have hR : (toR α)⁻¹ = toR α⁻¹ := inv_eq_right_inv (matrix_linear_mem_lem_2094 hab)
  have hcx : ∀ τ ∈ absDef_314 g, artinGaloisDef_1512 α τ ∈ absDef_314 g ∧ artinGaloisDef_132 (artinGaloisDef_1512 α τ) = toR α * artinGaloisDef_132 τ * toR α⁻¹ := by
    intro τ hτ
    obtain ⟨h1, h2, -⟩ := (hact α hα).2 τ hτ
    exact ⟨h1, by rw [h2, hR]⟩
  refine ⟨core_arithmetic_exists_of_inj_sum_lem_2 hab hba, fun τ hτ => ?_, fun 𝔩 h_step_hyp_27536 h => ?_⟩
  · obtain ⟨hs, hc⟩ := hcx τ hτ
    have hm := matrix_linear_prop_lem_1142 hab hba hc
    exact ⟨hm, matrix_linear_eq_lem_11424 hab hba hm hc, matrix_linear_prop_lem_1966 hα hβ hab hba hs hc⟩
  refine ⟨finrank_eq_lem_340 hab hba h, fun γ hγ N hN => ?_, fun τ hτ => ?_⟩
  · have h1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hq : combinatoricsGraphDef_32 (γ⁻¹).1 = α⁻¹ := by
      rw [hγ]
      exact (inv_eq_right_inv (by rw [← matrix_eq_lem_772, h1, matrix_eq_lem_1702])).symm
    refine matrix_linear_prop_lem_2230 h1 h2 ?_ N hN
    rw [← hγ, hq]
    exact h
  obtain ⟨hs, hc⟩ := hcx τ hτ
  refine ⟨matrix_linear_prop_lem_954 hα hab hba h hs hc, matrix_linear_prop_lem_2270 hα hab hba h hs hc,
    matrix_linear_prop_lem_2174 hα hab hba h hs hc, ?_, matrix_linear_eq_lem_11424 hab hba h hc⟩
  ext τ₂
  constructor
  · rintro ⟨τ₁, ⟨hτ₁, hd⟩, rfl⟩
    obtain ⟨hs₁, hc₁⟩ := hcx τ₁ hτ₁
    refine ⟨hs₁, ?_⟩
    rw [hc₁, hc, ← sub_mul, ← mul_sub]
    exact matrix_linear_mem_lem_2664 h hd
  · rintro ⟨hτ₂, hd⟩
    obtain ⟨hs₁, -, hcomp⟩ := (hact α⁻¹ hβ).2 τ₂ hτ₂
    have heq : artinGaloisDef_1512 α (artinGaloisDef_1512 α⁻¹ τ₂) = τ₂ := by
      rw [← hcomp α hα, hab, (matrix_linear_le_lem_796 τ₂).1]
    refine ⟨artinGaloisDef_1512 α⁻¹ τ₂, ⟨hs₁, ?_⟩, heq⟩
    rw [matrix_linear_iff_lem_860 hab hba h, mul_sub, sub_mul, ← (hcx _ hs₁).2, heq, ← hc]
    exact hd

end MatrixLinearNs2372
