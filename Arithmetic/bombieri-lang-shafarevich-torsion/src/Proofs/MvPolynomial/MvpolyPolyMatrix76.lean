import Proofs.General.Card8
import Proofs.MvPolynomial.MvpolyMatrixTrace6
import Proofs.MvPolynomial.MvpolyMatrixSubgroup
import Proofs.MvPolynomial.MvpolyMatrixSubmonoid3
import Proofs.MvPolynomial.MvpolyMatrixSubgroup4
import Proofs.Polynomial.PolyMatrixComplex
import Proofs.Matrix.MatrixLinearMapComplex7
import Proofs.MvPolynomial.MvpolyMatrixComplexLe5
import Proofs.Polynomial.PolyMatrixSubmodule
import Proofs.Matrix.MatrixComplexFilterLe2
import Proofs.Matrix.MatrixSubmonoidPrimeEq
import Proofs.MvPolynomial.MvpolyMatrixPrimeEq
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_9078.aux_sym_6091.aux_sym_6404
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open aux_sym_9078.aux_sym_6091.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def complexNormDef_32 : Prop := ∃ r₀ r₁ : ℂ, |‖r₀‖| ≤ 65536 ∧ |‖r₁‖| ≤ 65536 ∧ ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A),
  b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 → b * (a - b) - (a - b) * b = (2 * I) • (a - b) →
    complexDef_143 a = complexDef_143 a * (r₀ • 1 + r₁ • b) * complexDef_143 b
open Polynomial in
theorem aux_lem_31329 : complexNormDef_32 := by
  refine ⟨-7 * I / 192, -1 / 128, by norm_num [abs_le], by norm_num [abs_le], fun A _ _ a b hq hn => ?_⟩
  have hI : I ^ 2 = -1 := I_sq
  have ev : ∀ (x : A) (p q : ℂ[X]), (∀ z : ℂ, p.eval z = q.eval z) → aeval x p = aeval x q :=
    fun x p q h => by rw [Polynomial.funext h]
  have e1 := ev a (X * (X - C (2 * I)) * (X - C (4 * I))) ((X - C (4 * I)) * ((X - C (2 * I)) * X))
    fun z => by simp only [eval_mul]; ring
  have e2 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X - C (4 * I)) * ((X - C (2 * I)) * (X * ((X + C (2 * I)) * (X + C (4 * I)))))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have aux_sym_7858 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640) * (X - C (6 * I)) + C (3840 * I)) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have aux_sym_755 := ev b 1 ((C (-7 * I / 192) + C (-1 / 128) * X) * (X * (X - C (2 * I)) * (X - C (4 * I))) +
      (X + C (2 * I)) * (X + C (4 * I)) * (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]
      generalize I = j at hI
      grind
  generalize (X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640 : ℂ[X]) = s at aux_sym_7858
  generalize (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8) : ℂ[X]) = r at aux_sym_755
  generalize ((X + C (2 * I)) * (X + C (4 * I)) : ℂ[X]) = p at e2 aux_sym_755
  simp only [aeval_mul, aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C, aeval_one, map_ofNat,
    Algebra.algebraMap_eq_smul_one, smul_one_mul] at e1 e2 aux_sym_7858 aux_sym_755
  rw [hq] at e2 aux_sym_7858
  have hc : ∀ w : A, (b - (6 * I) • 1) * w = 0 → w = 0 := fun w hw => by
    have h1 := congrArg (· * w) aux_sym_7858
    simp only [zero_mul, add_mul, mul_assoc, hw, mul_zero, zero_add, smul_one_mul] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  generalize aeval b p = u at e2 aux_sym_755
  have hs : ∀ (t t' : ℂ) (w : A), t' = t + 2 * I → (b - t' • 1) * ((a - b) * w) = (a - b) * ((b - t • 1) * w) := by
    intro t t' w ht
    rw [← mul_assoc, ← mul_assoc, ht]
    congr 1
    generalize a - b = n at hn
    rw [sub_mul, mul_sub, smul_one_mul, mul_smul_comm, mul_one, add_smul, ← hn]
    abel
  have sp : ∀ (t : ℂ) (w : A), (a - t • 1) * w = (b - t • 1) * w + (a - b) * w := fun t w => by
    rw [← add_mul]; congr 1; abel
  have z0 : ∀ x : A, x = x - (0 : ℂ) • 1 := fun x => by rw [zero_smul, sub_zero]
  have h1 : (b - (4 * I) • 1) * ((b - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [z0 a, sp, mul_add, mul_add, mul_add, hs 0 _ _ (by ring), hs (2 * I) _ _ (by ring),
      hs (4 * I) _ _ (by ring), ← z0 b, ← e2, mul_zero, mul_zero, add_zero])
  have h2 : (b - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, mul_add, hs (2 * I) _ _ (by ring), hs (4 * I) _ _ (by ring), h1, mul_zero, mul_zero,
      add_zero])
  have h3 : (a - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, hs (4 * I) _ _ (by ring), h2, mul_zero, mul_zero, add_zero])
  have h4 : complexDef_143 a * u = 0 := by rw [complexDef_143, e1, mul_assoc, mul_assoc, h3]
  have h5 := congrArg (fun z => complexDef_143 a * z) aux_sym_755
  beta_reduce at h5
  rw [mul_one, mul_add, ← mul_assoc (complexDef_143 a) u, h4, zero_mul, add_zero, ← mul_assoc] at h5
  exact h5
end aux_sym_9078.aux_sym_6091.aux_sym_6404
end

section
namespace aux_sym_9078.aux_sym_6091.aux_sym_6404
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open aux_sym_9078.aux_sym_6091.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem aux_lem_9809 : AuxNs382 → auxDef_8332 → auxDef_10135 → complexNormDef_32 → complexDerivDef_12 := by
  intro l1 aux_sym_2347 _ ⟨r₀, r₁, b₁, b₂, ops⟩ g R₀ hR hg₀
  obtain ⟨C, b₀, hC, hE⟩ := aux_sym_2347 g R₀ hR hg₀
  set m : ℝ := (Fintype.card (aux_sym_6975 g × aux_sym_6975 g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := aux_sym_3620.aux_le_lem_373 ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 1 hg₀)
    have aux_sym_8407 := fun j => aux_sym_3620.AuxNs1116.aux_decl_256 (j := j) (zero_le_one.trans hC) (aux_sym_3620.aux_le_lem_10282 (k := 1) b₀)
    have aux_sym_6691 := fun j => aux_sym_3620.AuxNs1116.aux_lem_283 (j := j) (R := aux_sym_3620.E 1 R₀) (b₁)
    have aux_sym_5404 := fun j => aux_sym_3620.AuxNs1116.aux_lem_283 (j := j) (R := aux_sym_3620.E 1 R₀) (b₂)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hR ?_)
    rw [e₁, hm]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun y => ⟨fun w => complexDef_143 (aux_sym_4596 (aux_sym_1634 (sym w)) (aux_sym_1634 (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : aux_sym_7622 fun _ : complexDef_360 g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.aux_sym_302 (4 * I)).aux_sym_302 (2 * I)
    exact fun p q => (aux_lem_18663.mul h1 p q).sub (h1.mul aux_lem_18663 p q)
  change (aux_sym_4596 (aux_sym_822 (sym w)) (aux_sym_822 (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → aux_sym_5701 B (aux_sym_822 (sym w)) →
    _ ∧ (_ → aux_sym_5701 _ ((aux_sym_4596 (aux_sym_822 (sym w)) (aux_sym_822 (sym w)) ^ 2) y))
  have hτ : sym w ∈ aux_sym_5808 g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (aux_sym_822 τ) * toC (aux_sym_822 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := aux_eq_lem_10916 (aux_sym_1634 τ) (toC (aux_sym_822 τ))
  rw [aux_eq_lem_3097 l1 hτ, aux_eq_lem_551, aux_eq_lem_12910] at hb
  have hr := aux_eq_lem_4823 (aux_sym_822 τ)
  have aux_sym_9003 : ∀ B, aux_sym_5701 B (aux_sym_822 τ) → aux_sym_3631 (4 * m * B) (aux_sym_4596 (toC (aux_sym_822 τ)) (toC (aux_sym_822 τ))) := fun B h => card_lem_163 (iff_of_matrix_lem_45.2 h)
  have aux_sym_1323 := aux_eq_zero_lem_1877 _ hsq
  have aux_sym_1492 := aux_eq_zero_lem_1877 _ (aux_eq_lem_11248 τ)
  have aux_sym_6212 : ∀ B, aux_sym_5701 B (aux_sym_1634 τ) → aux_sym_3631 (4 * m * B) (aux_sym_4596 (aux_sym_1634 τ) (aux_sym_1634 τ)) := fun B h => card_lem_163 h
  generalize aux_sym_4596 (toC (aux_sym_822 τ)) (toC (aux_sym_822 τ)) = D at *
  generalize aux_sym_4596 (aux_sym_1634 τ) (aux_sym_1634 τ) = E at *
  generalize aux_sym_4596 (aux_sym_822 τ) (aux_sym_822 τ) = D₀ at *
  have aux_sym_5336 := ops _ E D aux_sym_1323 (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have aux_sym_5555 := ops _ D E aux_sym_1492 (by rw [← hb]; noncomm_ring)
  have aux_sym_3657 : complexDef_143 D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [complexDef_143, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB aux_sym_5952 => ?_⟩
  · have z : (0 : aux_decl_822 g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [aux_sym_5336, Module.End.mul_apply, aux_sym_3657, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have aux_sym_4104 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have h_step_10938 := (hE τ hτ).2.1 B (by linarith) aux_sym_5952
  have h_step_22564 : aux_sym_5701 (2 * (C * B ^ 2)) (aux_sym_1634 τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : aux_sym_3628 g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (aux_lem_5066 i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [h_step_10938 i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have h_step_43641 : aux_sym_3631 K E := aux_sym_6212 _ h_step_22564
  have h_step_36445 : aux_sym_3631 K D := aux_sym_9003 _ (aux_lem_804 aux_sym_5952 (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have h_step_2971 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((of_complex_lem_654 h_step_43641).mono (le_trans ?_ hK1)) μ _ (iff_of_matrix_lem_45.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right h_step_2971 (by nlinarith)
  · have aux_sym_2337 := ((of_complex_lem_654 h_step_36445).mul ((aux_lem_6275.smul r₀).add (h_step_43641.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) h_step_2971) hK1)
    have h1 := aux_sym_2337 μ _ hF p q
    rw [← Module.End.mul_apply, ← aux_sym_5555, aux_sym_3657] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]
end aux_sym_9078.aux_sym_6091.aux_sym_6404
end

section
set_option linter.deprecated false
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091.G
theorem aux_le_lem_5776 (A B : ℕ) : ∃ m, m = 2 * (2 * A + B) ∧ A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), rfl, ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]
theorem aux_lem_8747 : aux_sym_3740 → AuxNs5361 → distNormDef → aux_sym_2883 → auxDef_11482 → complexDistExpDef_4 := by
  intro aux_sym_10256 aux_sym_9088 aux_sym_2090 aux_sym_2347 aux_sym_10263 g c₀ R₀ hR hg₀ h_step_28007
  obtain ⟨C0, -, hE⟩ := aux_sym_2347 g
  obtain ⟨C, b₀, hC, hT⟩ := aux_sym_10263 g R₀ hR hg₀
  obtain ⟨c1, e₁, h1⟩ := aux_sym_3620.aux_le_lem_373 (16 * C) 4
  set n := Fintype.card (aux_sym_6975 g × aux_sym_6975 g) * Fintype.card (aux_sym_6975 g × aux_sym_6975 g) with hn
  obtain ⟨m, e₀, hm⟩ := aux_le_lem_5776 (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have h_step_48837 : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, e₂, h2⟩ := aux_sym_3620.aux_le_lem_373 p 1
  obtain ⟨aux_sym_10146, e₃, h3⟩ := aux_sym_3620.aux_le_lem_373 ((D + 6) ^ c₀) c₀
  refine ⟨c2 + aux_sym_10146, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 2 hg₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 2 h_step_28007)
    have aux_sym_6691 := fun j => aux_sym_3620.AuxNs1116.aux_decl_256 (j := j) (zero_le_one.trans hC) (aux_sym_3620.aux_le_lem_10282 (k := 2) b₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 2) hR ?_)
    rw [e₂, e₃, hD, hp, e₀, e₁, hn]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ h_step_4428 => ?_⟩
  clear e₀ e₁ e₂ e₃
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := hG.base
  have hY := hG.two
  have hR := aux_sym_8407.1
  have aux_sym_1266 : 1 ≤ Z := by linarith
  set E := Real.exp Z with h_step_42058
  have h_step_25909 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have aux_sym_4735 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_step_4428
  have h_step_40752 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with aux_sym_5952
  have aux_sym_1323 : 18 * E ≤ q := Nat.le_ceil _
  have aux_sym_6704 : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have aux_sym_9461 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_step_17208 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 aux_sym_9461
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have aux_sym_1492 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have aux_sym_2033 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ aux_sym_4735
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_step_17208, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul aux_sym_1492 aux_sym_2033 (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul aux_sym_5404 hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_step_17208, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [aux_sym_6691, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : aux_decl_822 g ℤ, j < J → aux_sym_5701 (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, auxDef_4041 𝔥 (τ false) ∧ AuxNs244 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + aux_sym_10146) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.aux_sym_6827 j (q * J) (mul_pos q0 aux_sym_9461)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((aux_sym_9088 g _).2.1 𝔥 a1.1).1
    obtain ⟨v, aux_sym_6589⟩ := ((aux_sym_10256 g 𝔥 _ hN).2.2.2.1 N).1 a2
    have aux_sym_6438 : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := aux_sym_2090 g a aux_sym_8407 (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, aux_sym_6691, ← aux_sym_7089] at e1
    have e2 := ((hE _ (hG.aux_sym_425.mem _ aux_sym_9087 false)).2.2.2 _ a1.1.1).2
    have aux_sym_7858 := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨aux_lem_804 ((hT 𝔥 _ N v hN aux_sym_6589).2.2.1 _ (by linarith) aux_sym_7858) ?_, τ, hτ1, hτ2, 𝔥, N, a1, aux_sym_6589, ?_⟩⟩
    · have aux_sym_6135 : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := aux_sym_6438.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (h_step_48837.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) aux_sym_6135 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at aux_sym_6438
      exact (aux_sym_6438.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  choose v aux_sym_6589 using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : aux_decl_822 g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    finset_card_le_of_norm_lem J v (E ^ p) E (one_le_pow₀ aux_sym_4735) (by linarith) (fun j hj => (aux_sym_6589 j hj).1) (by
    refine le_trans ?_ aux_sym_6704
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨aux_sym_3336, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 aux_sym_9461).ne')).1 h
  · refine aux_lem_804 ((p2 aux_sym_3336 hj0).2 ▸ (aux_sym_6589 aux_sym_3336 (p2 aux_sym_3336 hj0).1).1) ?_
    rw [h_step_42058, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (aux_sym_6589 j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)
end aux_sym_9078.aux_sym_6091
end

section
namespace aux_sym_9078.aux_sym_6091.aux_sym_6404
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open aux_sym_9078.aux_sym_6091.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Pointwise in
theorem aux_lem_12317 : AuxNs382 → AuxNs459 → submoduleLinIndepCardDef → auxDef_10135 → linIndepSubmonoidDef → auxDef_9844 → submonoidDef_8 := by
  intro l1 aux_sym_1247 gram _ aux_sym_4680 aux_sym_7454 g R₀ hR hg₀
  obtain ⟨c₁, b₁, hs⟩ := aux_sym_4680 g R₀ hR hg₀
  obtain ⟨c₂, b₂, hg⟩ := gram ((aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g)) (aux_sym_3620.E 1 R₀) (hR.E 1) (aux_sym_3620.aux_sym_10407 hR (aux_sym_3620.Le.card_lem_21 (aux_sym_3620.Le.aux_decl_256 hg₀)))
  rw [aux_sym_3620.aux_eq_lem_9873] at b₂
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (aux_sym_6975 g × aux_sym_6975 g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, e₁, h₃⟩ := aux_sym_3620.aux_le_lem_373 (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 2 hg₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 2) b₁)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 2) b₂)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 2) hR ?_)
    rw [e₁, hm, he]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A B η v F hA hB h_step_54327 aux_sym_6589 τ hτ aux_sym_5952 h0 hη hw
  obtain ⟨aux_sym_7917, n, w, hn, h_step_40688, hli, aux_sym_2720⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB aux_sym_6589 fun a ha => by
    have h := h_step_54327 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → aux_decl_822 g ℤ := fun γ => auxDef_6169 (ρ false γ) * v * auxDef_6169 (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, aux_eq_lem_8759, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, auxDef_6169 (ρ false γ) * z * auxDef_6169 (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, aux_eq_lem_740, mul_assoc]⟩
  have hW : submoduleDef_133 (Set.range y) = Submodule.span ℝ (Set.range fun i => aux_sym_7674 (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := aux_sym_2720 γ (hA' γ)
      rwa [submoduleDef_133, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (aux_sym_4596 (aux_sym_822 (τ false)) (aux_sym_822 (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (submoduleDef_133 (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((aux_sym_7454 g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (submoduleDef_133 (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [aux_eq_lem_12910, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have aux_sym_4104 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have h_step_12115 := le_of_lin_indep_sum_lem ((hg _ aux_sym_4104).1 n) (fun i => y (w i)) (fun i => aux_lem_804 (aux_sym_7917 _ _ (h_step_40688 i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at h_step_12115
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => aux_eq_lem_2947 _ (aux_eq_zero_lem_1877 _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, aux_sym_5701 ε (auxDef_8830 (aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false))) (aux_sym_7674 (y (w i))))) →
      ∀ i, auxDef_8830 (aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false))) (aux_sym_7674 (y (w i))) = 0 := by
    intro τ' hτ'
    refine eq_zero_of_submodule_sum_lem_2 _ _ (hq τ' hτ').1 (fun i => ?_) K ε h_step_12115 ?_
    · rw [← hW, aux_eq_lem_15684]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have h_step_31128 := hz τ hτ fun i p q => by
    obtain ⟨L, aux_sym_9303, hL2, aux_sym_7299⟩ := h_step_40688 i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact aux_sym_9303.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← aux_sym_7299, List.prod_inv_reverse]⟩
    rw [map_inv, (aux_eq_lem_16387 aux_sym_1247 _ (F.mem τ hτ false)).2] at h1
    have h_step_25833 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := aux_sym_7917 _ _ (h_step_40688 i)
    refine le_trans (of_card_lem_101 _ _ v hm hB aux_sym_5952 (aux_lem_804 aux_sym_8407 hBe) (aux_lem_804 aux_sym_6691 hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) h_step_25833).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → aux_sym_3628 g => aux_sym_822 (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have aux_sym_3246 := eq_zero_of_continuous_lem F.conn (fun τ' i => auxDef_8830 (aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false))) (aux_sym_7674 (y (w i))))
    (fun i => (continuous_lem_29 (aux_sym_7674 (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ h_step_31128
  intro τ' hτ'
  have h2 : auxDef_8830 (aux_sym_4596 (aux_sym_822 (τ' false)) (aux_sym_822 (τ' false))) (aux_sym_7674 v) = 0 := by
    have h3 : aux_sym_7674 v ∈ submoduleDef_133 (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (aux_sym_3246 τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]
end aux_sym_9078.aux_sym_6091.aux_sym_6404
end

section
namespace aux_sym_9078.aux_sym_6091.aux_sym_6404
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open aux_sym_9078.aux_sym_6091.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem exp_le_lem_228 (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ,
    c = ⌈(K * (1 + L) + 1) * (2 ^ (c₁ + 1 + 1) * (c₁ + 1 + 1).factorial) + 2 * M + 1⌉₊ + 1 ∧ ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have h_step_30850 : 0 ≤ W := by positivity
  obtain ⟨c, e₁, hc⟩ := aux_sym_3620.aux_le_lem_373 (W + 2 * M + 1) 1
  refine ⟨c, e₁, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have aux_sym_5944 : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ aux_sym_5944 (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ aux_sym_5944 (Nat.succ_ne_zero _)
  have aux_sym_10106 : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (aux_sym_10106.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]
theorem aux_lem_17172 : aux_sym_5475.aux_sym_2033 → aux_sym_1764 → AuxNs5361 → auxDef_8332 → aux_sym_8136 → auxDef_6249 → auxDef_12005 → complexDerivDef_12 → complexDistExpDef_4 → submonoidDef_8 → expDef_59 := by
  intro aux_sym_4350 aux_sym_3490 aux_sym_9088 aux_sym_2347 ch aux_sym_9222 prop aux_sym_10434 aux_sym_863 aux_sym_5145 g c₀ R₀ hR hg₀ h_step_28007
  obtain ⟨C, b₀, hC, hE⟩ := aux_sym_2347 g R₀ hR hg₀
  obtain ⟨C₃, -, hT⟩ := aux_sym_9222 g
  obtain ⟨cF, b₃, hF⟩ := aux_sym_10434 g R₀ hR hg₀
  obtain ⟨c₁, b₁, h₁⟩ := aux_sym_863 g c₀ R₀ hR hg₀ h_step_28007
  obtain ⟨c₂, b₂, h₂⟩ := aux_sym_5145 g R₀ hR hg₀
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := exp_le_lem_228 ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 3) b₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 3) b₂)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 3) b₃)
    have aux_sym_5404 := fun j => aux_sym_3620.AuxNs1116.aux_decl_256 (j := j) (zero_le_one.trans hC) (aux_sym_3620.aux_le_lem_10282 (k := 3) b₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 3) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨h_step_4428, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, aux_sym_6589, aux_sym_3246⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb h_step_4428
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, h_step_1097, 𝔥, N, h_step_39911, hpr, hN⟩ := aux_sym_3246 t₁ ht₁
  have F := D.aux_sym_425
  obtain ⟨h_step_6258, hc0, -, h_step_13602, h0⟩ := D.base
  rw [← hc0] at h0
  have h_step_11691 := F.mem τ₀ h_step_13602 false
  have hS := F.mem τ hτ false
  have aux_sym_9307 : ∀ (t : aux_sym_3628 g) (𝔩 : Lie g), auxDef_4041 𝔩 t → aux_sym_5787 𝔩 t := fun t 𝔩 h => ((aux_sym_9088 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, h_step_39911, ⟨hpr.1, fun X => ⟨aux_sym_387 v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have h_step_51685 : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have h_step_10441 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (exp_le_lem_72 k').trans (Real.exp_le_exp.2 h_step_51685)
  have h_step_28776 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have h_step_1054 : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have aux_sym_8118 : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have aux_sym_4104 : 2 ≤ B := aux_sym_8118.trans (exp_le_lem_239 U)
  have aux_sym_7699 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have aux_sym_8407 : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact exp_le_lem_239 C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have aux_sym_6691 : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact exp_le_lem_239 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have aux_sym_5404 : aux_sym_5701 B v := aux_lem_804 aux_sym_6589 (Real.exp_le_exp.2 (by nlinarith))
  have aux_sym_5952 : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ aux_sym_5808 g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → aux_sym_5701 B (aux_sym_822 t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine aux_lem_804 ((((hE _ h_step_11691).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ aux_sym_6691)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 h_step_10441 (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, h_step_30061⟩ := hF (aux_sym_7674 v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen aux_sym_4104 (fun γ hγ => by
      have h := (((hE _ h_step_11691).2.2.2 _ (F.mem _ (F.aux_sym_472 γ τ₀ h_step_13602) false)).2 _ aux_sym_7699 (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨aux_lem_804 h.1 aux_sym_8407, aux_lem_804 h.2 aux_sym_8407⟩) aux_sym_5404 τ hτ
    (aux_sym_5952 0 (Nat.zero_le _) _ hS (by
      rw [h_step_1097]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ h_step_6258 (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (aux_sym_9307 _ _ h_step_39911) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a h_step_6258).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : aux_sym_47 (ρ false γ).1 (τ false) ∈ aux_sym_5808 g := F.mem _ (F.aux_sym_472 γ τ hτ) false
      have hw : sym (auxDef_2809 (ρ false γ) (a.β t₁)) = aux_sym_47 (ρ false γ).1 (τ false) := by
        rw [auxDef_2809, ← h_step_1097, (aux_sym_4350 g).1 _ hS']
      have hw' : auxDef_2809 (ρ false γ) (a.β t₁) ∈ aux_sym_7103 g := by
        change sym _ ∈ aux_sym_5808 g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P h_step_6258 (hΦ p q) hst
        (fun w hw he => ((h_step_30061 w hw).2 B B aux_sym_4104 (aux_sym_5952 k' le_rfl _ hw he)).1 (iff_of_matrix_lem_4.2 aux_sym_5404) p q)
        (fun z hz => by
          obtain ⟨aux_sym_7014, t, ht, aux_sym_619, 𝔩, N', aux_sym_2634, aux_sym_6603, -⟩ := aux_sym_3246 z hz
          have h1 := (hT 𝔩 _ N' v (aux_sym_9307 _ _ aux_sym_2634) aux_sym_6603).1
          have h2 := F.mem t ht false
          rw [aux_sym_619] at h1 h2
          exact ⟨aux_sym_7014, by rw [(h_step_30061 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((h_step_30061 _ hw').2 B _ aux_sym_4104 (aux_sym_5952 k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, h_step_39911.1.2.1,
    ((aux_sym_3490 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (aux_sym_9307 _ _ h_step_39911) hpr).2.2.2.1 _ (key τ' hτ'))⟩
end aux_sym_9078.aux_sym_6091.aux_sym_6404
end

section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem aux_sym_6191 (aux_sym_4680 : linIndepSubmonoidDef) (gp : auxDef_5569) (g c₁ c₂ R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀) (hg₀ : g ≤ R₀) (b₁ : c₁ ≤ aux_sym_3620.E 4 R₀)
    (b₂ : c₂ ≤ aux_sym_3620.E 4 R₀) : ∃ c : ℕ, c ≤ aux_sym_3620.E 5 R₀ ∧ ∀ (G : Type) [Group G] (σ σ' : G →* aux_sym_5458 g) (A : Set G)
    (y : aux_decl_822 g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, AuxNs1940 4 (σ γ).1 1) → (∀ γ, AuxNs1940 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → aux_sym_5701 (Real.exp Y ^ c₁) y → AuxStruct242 σ A (Real.exp Y ^ c₁) → AuxStruct242 σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ aux_sym_2733 → ∀ v v' : aux_decl_822 g ℤ, ((∀ γ, aux_sym_4569 l (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹ * v - v' * (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹))) →
        l ∣ m) → aux_sym_907 K c fun γ => aux_sym_4569 l (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹ * v - v' * (auxDef_6169 (σ γ) * y * auxDef_6169 (σ' γ)⁻¹)) := by
  obtain ⟨c₃, b₃, aux_sym_4680⟩ := aux_sym_4680 g R₀ hR hg₀
  obtain ⟨c₄, b₄, gp⟩ := gp g R₀ hR hg₀
  obtain ⟨c, e₁, hc⟩ := aux_sym_3620.aux_le_lem_373 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 4) b₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 4) b₂)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 4) b₃)
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 4) b₄)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 aux_sym_1112 => ?_⟩
  obtain ⟨b, -⟩ := aux_sym_4680 G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (aux_decl_635 σ σ' f f' y) (hB.trans (aux_le_lem_10351 hB _))
    fun k γ hw => aux_lem_804 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * aux_sym_2733, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul aux_sym_1112 aux_sym_6544 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (aux_sym_1186 l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (aux_lem_26520 (fun _ k => k) (by omega))
theorem aux_lem_4178 (en : auxDef_10884) (aux_sym_10007 : expDef_59) (g c₀ R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀) (hg₀ : g ≤ R₀) (h_step_28007 : c₀ ≤ R₀) :
    ∃ c : ℕ, c ≤ aux_sym_3620.E 5 R₀ ∧ ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 g) 𝒯 A a τ₀ (Y : ℝ),
    AuxStruct77 c₀ ρ 𝒯 A a τ₀ Y → aux_sym_5701 (Real.exp Y) (aux_sym_822 (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, auxDef_4041 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → aux_sym_270 (s false) (Y ^ c) := by
  obtain ⟨c₁, b₁, en⟩ := en g R₀ hR hg₀
  obtain ⟨c₂, b₂, aux_sym_10007⟩ := aux_sym_10007 g c₀ R₀ hR hg₀ h_step_28007
  refine ⟨(c₂ + 2) * c₁, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 4) b₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 4) b₂)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 4) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, h_step_36266, N, h1, h2, h3, h4⟩ := aux_sym_10007 G ρ 𝒯 A a τ₀ Y D hb
  refine aux_lem_30828 ?_ (en G ρ 𝒯 𝔥 h_step_36266 N D.aux_sym_425 s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have aux_sym_10106 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem aux_le_lem_8621 (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, c = ⌈C⌉₊ + 4 ∧ ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, e₁, hc⟩ := aux_sym_3620.aux_le_lem_373 C 4
  refine ⟨c, e₁, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem aux_lem_820 : AuxNs459 → AuxNs5361 → auxDef_8332 → auxDef_10135 → linIndepSubmonoidDef → auxDef_6249 → auxDef_5569 → submonoidDef_12 → auxDef_10884 → expDef_59 → auxDef_1497 → primeExpDef_3 := fun aux_sym_1247 aux_sym_9088 aux_sym_2347 _ aux_sym_4680 aux_sym_9222 gp r2 en aux_sym_10007 aux_sym_3577 g c₀ R₀ hR hg₀ h_step_28007 => by
  obtain ⟨C, b₀, hC, aux_sym_2347⟩ := aux_sym_2347 g R₀ hR hg₀
  obtain ⟨_, -, aux_sym_9222⟩ := aux_sym_9222 g
  obtain ⟨c₁, e₁, sz⟩ := aux_le_lem_8621 C hC
  obtain ⟨c₂, b₂, r2⟩ := r2 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := aux_sym_6191 aux_sym_4680 gp g c₁ c₂ R₀ hR hg₀ (by
    have aux_sym_3389 := fun j => aux_sym_3620.AuxNs1116.aux_decl_256 (j := j) (zero_le_one.trans hC) (aux_sym_3620.aux_le_lem_10282 (k := 1) b₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)) b₂
  obtain ⟨c₄, b₄, aux_sym_8430⟩ := aux_lem_4178 en aux_sym_10007 g c₀ R₀ hR hg₀ h_step_28007
  refine ⟨2 * (c₃ + c₄), (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 5) b₃)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 5) b₄)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 5) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 h_step_37955 => ?_⟩
  have D' := (aux_sym_3577 g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (aux_sym_3577 g).2 α _ ha.1.1
  obtain ⟨h_step_36266, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (aux_sym_9222 𝔥 _ N v ((aux_sym_9088 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_step_36266 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_le_lem_26 D'.two
  obtain ⟨aux_sym_7014, -, aux_sym_2634, aux_sym_6603⟩ := sz _ hE
  have m0 := D.aux_sym_425.mem _ D.base.2.2.2.1 false
  have m1 := (aux_eq_lem_16387 aux_sym_1247 α m0).1
  have hb' := aux_lem_804 hb le
  have aux_sym_2926 : ∀ γ : aux_sym_5458 g, Eqv (Real.exp (Y + 1)) (aux_sym_47 α.1 (τ₀ false)) (aux_sym_47 γ.1 (aux_sym_47 α.1 (τ₀ false))) → _ := fun γ h =>
    (((aux_sym_2347 _ m1).2.2.2 _ (aux_eq_lem_16387 aux_sym_1247 γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : AuxStruct242 (auxDef_6215 α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨aux_lem_804 (aux_sym_2926 _ (D'.eq x hx false)).1 aux_sym_2634, aux_lem_804 (aux_sym_2926 _ (D'.eq x hx false)).2 aux_sym_2634⟩
  have e : ∀ γ, (auxDef_6215 α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, aux_eq_lem_12303]; rfl
  have aux_sym_1120 : aux_sym_5701 (Real.exp (Y + 1) ^ c₁) (aux_decl_677 ((auxDef_6215 α (ρ false) T).1 - 1)) := by
    refine aux_lem_804 (aux_lem_29361 (aux_lem_3376 (aux_sym_2926 _ ?_).1 aux_lem_5066)) aux_sym_6603
    have k := (((aux_sym_2347 _ m0).2.2.2 _ (aux_eq_lem_16387 aux_sym_1247 _ m0).1).2 _ (by linarith [exp_le_lem_26 hY]) hT).2.1 _ le
    have := (((aux_sym_2347 _ m0).2.2.2 _ (aux_eq_lem_16387 aux_sym_1247 _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← aux_sym_10662 aux_sym_1247 _ _ m0, aux_eq_lem_8186, inv_mul_cancel_right, aux_sym_10662 aux_sym_1247 _ _ m0]
  refine (r2 G _ _ A _ T h_step_36266 N _ D'.aux_sym_425 D.gen (hE.trans aux_sym_7014) sh aux_sym_1120 (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((aux_sym_9088 g _).2.1 h_step_36266 ha'.1).1 hp' (hN.trans (le.trans aux_sym_7014))).imp
    (fun h => g1 _ (aux_lem_30828 (up hY (by omega)) (aux_sym_8430 G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ h_step_36266 ha' h)))
    fun ⟨m, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ => ?_
  · simpa [aux_eq_lem_8186] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * aux_eq_lem_10173 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : aux_sym_5458 g, aux_sym_2041 ℤ γ = γ.1 := fun γ => by ext; simp [aux_sym_2041]
    have := aux_lem_31153 α _ h_step_37955
    rwa [auxDef_13176, z, z] at this
  · obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := fin G _ _ A _ _ K m D.gen (D'.aux_sym_425.four false) (D'.aux_sym_425.four false) D'.two
      (hE.trans aux_sym_7014) aux_sym_1120 sh sh aux_sym_5336 aux_sym_5555
    refine ⟨aux_sym_2733, n1, aux_sym_6544.trans (Real.exp_le_exp.2 ?_), fun l hl hd => aux_lem_26520 (fun γ h => ?_) (by omega)
      (aux_sym_1186 l hl hd _ _ fun h => aux_sym_3657 l fun γ => by simpa only [aux_eq_lem_11791] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [aux_eq_lem_11791, e, ← aux_eq_lem_4824]
      convert of_matrix_lem_129 (of_matrix_lem_354 (auxDef_6169 α) h) (auxDef_6169 α⁻¹) using 1
      generalize aux_decl_677 ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) auxDef_6169 α * x * aux_eq_lem_2144 α * v * auxDef_6169 α⁻¹ - auxDef_6169 α * v * aux_eq_lem_2144 α * x * auxDef_6169 α⁻¹
theorem aux_lem_13424 : AuxNs459 → AuxNs5361 → auxDef_8332 → auxDef_10135 → linIndepSubmonoidDef → auxDef_6249 → auxDef_5569 → auxDef_9844 → auxDef_1819 → auxDef_10884 → expDef_59 → auxDef_1497 → primeExpDef := fun aux_sym_1247 aux_sym_9088 aux_sym_2347 _ aux_sym_4680 aux_sym_9222 gp aux_sym_3081 r1 en aux_sym_10007 aux_sym_3577 g c₀ R₀ hR hg₀ h_step_28007 => by
  obtain ⟨C, b₀, hC, aux_sym_2347⟩ := aux_sym_2347 g R₀ hR hg₀
  obtain ⟨_, -, aux_sym_9222⟩ := aux_sym_9222 g
  obtain ⟨c₁, e₁, sz⟩ := aux_le_lem_8621 C hC
  obtain ⟨c₂, b₂, r1⟩ := r1 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := aux_sym_6191 aux_sym_4680 gp g c₁ c₂ R₀ hR hg₀ (by
    have aux_sym_3389 := fun j => aux_sym_3620.AuxNs1116.aux_decl_256 (j := j) (zero_le_one.trans hC) (aux_sym_3620.aux_le_lem_10282 (k := 1) b₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)) b₂
  obtain ⟨c₄, b₄, aux_sym_8430⟩ := aux_lem_4178 en aux_sym_10007 g c₀ R₀ hR hg₀ h_step_28007
  refine ⟨2 * (c₃ + c₄), (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 5) b₃)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 5) b₄)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 5) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN aux_sym_9404 cl q0 aux_sym_1323 ne => ?_⟩
  let β : Bool → aux_sym_5458 g := fun j => cond j (α * κ⁻¹) α
  have D' := (aux_sym_3577 g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (aux_sym_3577 g).2 α _ ha.1.1
  obtain ⟨h_step_36266, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (aux_sym_9222 𝔥 _ N v ((aux_sym_9088 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_step_36266 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_le_lem_26 D'.two
  have h_step_42058 : 1 ≤ Real.exp Y := by linarith [exp_le_lem_26 hY]
  obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634, -⟩ := sz _ hE
  have m0 := D.aux_sym_425.mem _ D.base.2.2.2.1
  have m1 := D'.aux_sym_425.mem _ D'.base.2.2.2.1
  have mb' := (aux_eq_lem_16387 aux_sym_1247 α aux_sym_9404).1
  have mk := (aux_eq_lem_16387 aux_sym_1247 κ aux_sym_9404).1
  have aux_sym_8738 : aux_sym_47 (α * κ⁻¹).1 (aux_sym_47 κ.1 b) = aux_sym_47 α.1 b := by rw [← aux_sym_10662 aux_sym_1247 _ _ aux_sym_9404, inv_mul_cancel_right]
  have hb' := aux_lem_804 hb le
  have aux_sym_8407 := (((aux_sym_2347 _ (m1 false)).2.2.2 _ mb').2 _ h_step_42058 ((((aux_sym_2347 _ (m0 false)).2.2.2 _ aux_sym_9404).2 _ h_step_42058 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have aux_sym_1492 := (((aux_sym_2347 _ (m0 true)).2.2.2 _ mk).2 _ h_step_42058 aux_sym_1323).2.2.2.1 (α * κ⁻¹)
  rw [aux_sym_8738] at aux_sym_1492
  have aux_sym_6691 := aux_lem_804 ((((aux_sym_2347 _ mb').2.2.2 _ (m1 true)).2 _ h_step_42058
    (((aux_sym_2347 _ (m1 true)).2.2.2 _ mb').2 _ h_step_42058 aux_sym_1492).1).2.2.2.2.1 _ aux_sym_8407)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have aux_sym_2926 : ∀ j, ∀ x ∈ A, ∀ B, aux_sym_5701 B (aux_sym_822 (aux_sym_192 β τ₀ j)) → _ := fun j x hx B h =>
    (((aux_sym_2347 _ (m1 j)).2.2.2 _ (aux_eq_lem_16387 aux_sym_1247 _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, AuxStruct242 (auxDef_6215 (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨aux_lem_804 (aux_sym_2926 false x hx _ hb').1 aux_sym_2634, aux_lem_804 (aux_sym_2926 false x hx _ hb').2 aux_sym_2634⟩
    · exact ⟨aux_lem_804 (aux_sym_2926 true x hx _ aux_sym_6691).1 aux_sym_619, aux_lem_804 (aux_sym_2926 true x hx _ aux_sym_6691).2 aux_sym_619⟩
  have h_step_55972 : (fun _ => aux_sym_47 α.1 b) ∈ closure (aux_sym_192 β '' 𝒯) := by
    have co : ContinuousOn (aux_sym_192 β) {τ | ∀ j, τ j ∈ aux_sym_5808 g} := continuousOn_pi.2 fun j => by
      simp only [aux_sym_192, (aux_sym_1247 g).1]
      exact ((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (aux_sym_47 κ.1 b) b) (by rintro (_ | _); exacts [aux_sym_9404, mk])).mono
      D.aux_sym_425.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact aux_sym_8738.symm
  have hs' : aux_sym_192 β s ∈ aux_sym_192 β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ h_step_36266 N _ ((aux_sym_3081 g).2 G _ _ D'.aux_sym_425).1 D.gen (hE.trans aux_sym_7014) sh ⟨h_step_55972, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.aux_sym_425.mem _ hs'⟩ ((aux_sym_9088 g _).2.1 h_step_36266 ha'.1).1 hp' (hN.trans (le.trans aux_sym_7014)) fun h => ne ?_).imp
    (fun h => g1 _ (aux_lem_30828 (up hY (by omega)) (aux_sym_8430 G _ _ A _ _ _ D' hb' _ hs' h_step_36266 ha' h)))
    fun ⟨m, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ => ?_
  · have : aux_sym_47 (κ * α⁻¹).1 (aux_sym_47 (α * κ⁻¹).1 (s true)) = aux_sym_47 (κ * α⁻¹).1 (aux_sym_47 α.1 (s false)) := congrArg _ h
    rwa [← aux_sym_10662 aux_sym_1247 _ _ (D.aux_sym_425.mem s hs _), ← aux_sym_10662 aux_sym_1247 _ _ (D.aux_sym_425.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, aux_sym_324 aux_sym_1247] at this
  · obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := fin G _ _ A 1 _ K m D.gen (D'.aux_sym_425.four true) (D'.aux_sym_425.four false) D'.two
      (hE.trans aux_sym_7014) (aux_lem_804 aux_lem_5066 (by linarith)) (sh true) (sh false) aux_sym_5336 aux_sym_5555
    refine ⟨aux_sym_2733, n1, aux_sym_6544.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => aux_lem_26520 (fun γ h => ?_) (by omega)
      (aux_sym_1186 l hl hd _ (auxDef_6169 (α * κ⁻¹) * v' * auxDef_6169 (α * κ⁻¹)⁻¹) fun h => aux_sym_3657 l _ fun γ => by
        simpa only [mul_one, ← aux_eq_lem_740] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : auxDef_6169 (auxDef_6215 (β true) (ρ true) γ) * 1 * auxDef_6169 (auxDef_6215 (β false) (ρ false) γ)⁻¹ =
          auxDef_6169 (α * κ⁻¹) * auxDef_6169 (ρ true γ * κ * (ρ false γ)⁻¹) * auxDef_6169 α⁻¹ := by
        simp only [mul_one, ← aux_eq_lem_740, aux_eq_lem_8186, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert of_matrix_lem_129 (of_matrix_lem_354 (auxDef_6169 (α * κ⁻¹)) h) (auxDef_6169 α⁻¹) using 1
      generalize auxDef_6169 (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) auxDef_6169 δ * x * aux_eq_lem_2144 α * v * auxDef_6169 α⁻¹ - auxDef_6169 δ * v' * aux_eq_lem_2144 δ * x * auxDef_6169 α⁻¹
end aux_sym_9078.aux_sym_6091.G
end

section
set_option linter.deprecated false
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}
theorem aux_lem_32178 : aux_sym_5475.aux_sym_2033 → complexDef_123 → mvpolySubgroupExpDef_2 → primeExpDef → primeExpDef_3 → auxDef_4500 := by
  intro aux_sym_4350 _ aux_sym_6178 aux_sym_3211 aux_sym_7970 g c₀ d _ R₀ hR hg₀ h_step_28007 _
  obtain ⟨c1, b₁, h1⟩ := aux_sym_6178 g c₀ R₀ hR hg₀ h_step_28007
  obtain ⟨c2, b₂, h2⟩ := aux_sym_3211 g c₀ R₀ hR hg₀ h_step_28007
  obtain ⟨aux_sym_10146, b₃, h3⟩ := aux_sym_7970 g c₀ R₀ hR hg₀ h_step_28007
  refine ⟨(c1 + 2) * (c2 + aux_sym_10146) + 2, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 6) b₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 6) b₂)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 6) b₃)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 6) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun e _ X h S Γ ρ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807 => ?_⟩
  obtain ⟨r, y, n, β, aux_sym_5201, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807
  refine ⟨r, y, n, β, aux_sym_5201, T, hP, fun s hs 𝔥 N v K κ aux_sym_8407 aux_sym_6691 aux_sym_5404 => ?_⟩
  by_cases aux_sym_4595 : aux_sym_270 (sym (auxDef_10143 false s.2.1)) (X ^ ((c1 + 2) * (c2 + aux_sym_10146) + 2))
  · exact Or.inl aux_sym_4595
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have aux_sym_6200 : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + aux_sym_10146, ¬ aux_sym_270 (sym (auxDef_10143 false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => aux_sym_4595 (aux_lem_21028 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ aux_sym_6200 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ aux_sym_6200 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + aux_sym_10146, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + aux_sym_10146))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ aux_sym_6200) hc))
  have hN := aux_sym_5404.trans (Real.exp_le_exp.2 hXY)
  have aux_sym_3753 : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + aux_sym_10146))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((prime_exp_le_lem_3 (B := (X + K) ^ ((c1 + 2) * (c2 + aux_sym_10146))) _ _ (fun i => ?_) fun i => ?_).imp
    fun aux_sym_2733 h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, AuxNs6770 (fun u => auxDef_10143 false (β i u).1) b ∧ AuxNs6770 (fun u => auxDef_10143 true (β i u).1) (auxDef_2809 (κ i) b)
    swap
    · exact ⟨1, one_pos, aux_sym_3753, fun _ _ _ h => absurd h hb⟩
    by_cases aux_sym_8036 : auxDef_10143 true s.2.1 = auxDef_2809 (κ i) (auxDef_10143 false s.2.1)
    · exact ⟨1, one_pos, aux_sym_3753, fun _ _ _ _ h => absurd aux_sym_8036 h⟩
    obtain ⟨b, l1, aux_sym_1247⟩ := hb
    have hk := aux_eq_lem_3614 aux_sym_4350 (κ i) l1.1
    obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := (h2 Γ ρ (aux_sym_9687 S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ aux_sym_8407 aux_sym_6691 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (auxDef_10143 j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (continuous_lem_166.tendsto _).comp l1.2
          · rw [← hk]
            exact (continuous_lem_166.tendsto _).comp aux_sym_1247.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.aux_sym_1028 i).2 (t * I) (by simpa [AuxNs14] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ aux_sym_1247)
      fun h => aux_sym_8036 (((aux_sym_4350 g).2.1 _).1.symm.trans (congrArg aux_sym_1184 h))).resolve_left (hno _ (by omega))
    exact ⟨aux_sym_2733, n1, aux_sym_6544.trans (hB _ (by omega)), fun l hl hd _ _ v' => aux_lem_22949 (aux_sym_1186 l hl hd v') (by nlinarith)⟩
  · by_cases aux_sym_8036 : ρ false (T i) = 1
    · exact ⟨1, one_pos, aux_sym_3753, fun _ _ _ h => absurd aux_sym_8036 h⟩
    obtain ⟨aux_sym_2733, n1, aux_sym_6544, aux_sym_1186⟩ := (h3 Γ ρ (aux_sym_9687 S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ aux_sym_8407 aux_sym_6691 hN (hE i false).1
      aux_sym_8036 (hP.aux_sym_3790 i false).1 (hP.aux_sym_3790 i false).2).resolve_left (hno _ (by omega))
    exact ⟨aux_sym_2733, n1, aux_sym_6544.trans (hB _ (by omega)), fun l hl hd _ => aux_lem_22949 (aux_sym_1186 l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + aux_sym_10146)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + aux_sym_10146))) := by gcongr <;> linarith
      _ = _ := by ring
end aux_sym_9078.aux_sym_6091
end
