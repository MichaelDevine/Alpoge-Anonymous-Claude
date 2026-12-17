import Mathlib
import Proofs.Matrix.MatrixComplexFinsetEq6
import Proofs.Matrix.MatrixTraceSubmoduleEq10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma aux_eq_lem_8769 (v : aux_decl_822 g ℝ) (X Y : AuxNs196 g ℝ) : aux_sym_387 v (X + Y) = aux_sym_387 v X + aux_sym_387 v Y := by
  ext i j
  simp [aux_sym_387, mul_add, Finset.sum_add_distrib]

private lemma aux_eq_lem_3926 (v : aux_decl_822 g ℝ) (a : ℝ) (X : AuxNs196 g ℝ) : aux_sym_387 v (a • X) = a • aux_sym_387 v X := by
  ext i j
  simp [aux_sym_387, Finset.mul_sum, mul_left_comm]

private lemma matrix_eq_lem_57 (v : aux_decl_822 g ℝ) (w : aux_sym_6975 g × aux_sym_6975 g → ℝ) :
    v *ᵥ w = fun q => aux_sym_387 v (Matrix.of fun i j => w (i, j)) q.1 q.2 :=
  rfl

private lemma matrix_eq_lem_265 (v : aux_decl_822 g ℝ) (w : aux_sym_6975 g × aux_sym_6975 g → ℝ) :
    (Matrix.of fun i j => (v *ᵥ w) (i, j)) = aux_sym_387 v (Matrix.of fun i j => w (i, j)) :=
  rfl

private lemma matrix_trace_lem_3 (M M' : AuxNs196 g ℝ) (x y : aux_sym_6975 g × aux_sym_6975 g → ℝ) :
    x ⬝ᵥ kroneckerMap (· * ·) M M' *ᵥ y =
      ((Matrix.of fun i j => x (i, j))ᵀ * M * (Matrix.of fun i j => y (i, j)) * M'ᵀ).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, transpose_apply, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma trace_card_le_of_matrix_lem_2 {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℝ)
    (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  have hf : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hf).trace]
  have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' P))
  rw [Module.finrank_fintype_fun_eq_card] at this
  exact_mod_cast this

private lemma eq_of_matrix_lem_492 {κ : Type} [Fintype κ] [DecidableEq κ] (M M' : Matrix κ κ ℝ)
    (h : ∀ x y : κ → ℝ, x ⬝ᵥ M *ᵥ y = x ⬝ᵥ M' *ᵥ y) : M = M' := by
  ext a b
  simpa [mulVec_single, single_dotProduct] using h (Pi.single a 1) (Pi.single b 1)

private lemma aux_eq_lem_12570 {𝔩 : Lie g} (h : auxDef_7669 𝔩) {Z : AuxNs196 g ℝ} (aux_sym_5944 : Z ∈ aux_sym_4713 𝔩) :
    J (Fin g) ℝ * Zᵀ * J (Fin g) ℝ = Z := by
  have aux_sym_5952 : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.J, Matrix.one_apply, apply_ite]
  have key : Zᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Z = 0 := by
    change Z ∈ Submodule.span ℝ _ at aux_sym_5944
    induction aux_sym_5944 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have h₀ := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
      rw [map_add, map_mul, map_mul, map_zero, aux_sym_5952] at h₀
      simpa [RingHom.mapMatrix_apply, Matrix.transpose_map] using h₀
    | zero => simp
    | add x y _ _ hx hy =>
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  have h₁ : Zᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Z) := eq_neg_of_add_eq_zero_left key
  rw [Matrix.mul_assoc, h₁, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, Matrix.neg_mul,
    Matrix.one_mul, neg_neg]

private lemma aux_eq_lem_13038 (e : AuxNs196 g ℝ → AuxNs196 g ℝ) (C : AuxNs196 g ℝ) (hC : C * C = -1)
    (aux_sym_1264 : ∀ X Y, e (X + Y) = e X + e Y) (aux_sym_2955 : ∀ (a : ℝ) X, e (a • X) = a • e X)
    (hcomm : ∀ Y, e (C * Y - Y * C) = C * e Y - e Y * C) (Y : AuxNs196 g ℝ) :
    e (C * Y * C) = C * e Y * C := by
  have hneg : ∀ X, e (-X) = -e X := fun X => by simpa using aux_sym_2955 (-1) X
  have key : ∀ M : AuxNs196 g ℝ,
      C * M * C = -M - (1 / 2 : ℝ) • (C * (C * M - M * C) - (C * M - M * C) * C) := by
    intro M
    have h2 : C * (C * M - M * C) - (C * M - M * C) * C =
        C * C * M - C * M * C - C * M * C + M * (C * C) := by noncomm_ring
    rw [h2, hC]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    module
  rw [key Y, key (e Y), sub_eq_add_neg, aux_sym_1264, hneg, hneg, aux_sym_2955, hcomm, hcomm, ← sub_eq_add_neg]

private lemma eq_of_trace_lem_3 {𝔩 : Lie g} (h : auxDef_7669 𝔩) (e : AuxNs196 g ℝ → AuxNs196 g ℝ) (N : ℝ)
    (hnd : ∀ Y ∈ aux_sym_4713 𝔩, (∀ Z ∈ aux_sym_4713 𝔩, (Y * Z).trace = 0) → Y = 0)
    (he1 : ∀ Y, e Y ∈ aux_sym_4713 𝔩) (aux_sym_5187 : ∀ Y ∈ aux_sym_4713 𝔩, e Y = N • Y)
    (h_step_9279 : ∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) (X : AuxNs196 g ℝ) :
    e (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ) = J (Fin g) ℝ * (e X)ᵀ * J (Fin g) ℝ := by
  rw [aux_eq_lem_12570 h (he1 X)]
  refine sub_eq_zero.1 (hnd _ (sub_mem (he1 _) (he1 _)) fun Z aux_sym_5944 => ?_)
  have hX : (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace = (X * Z).trace := by
    calc (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace
        = ((J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z)ᵀ).trace := (trace_transpose _).symm
      _ = (Zᵀ * (J (Fin g) ℝ)ᵀ * X * (J (Fin g) ℝ)ᵀ).trace := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((J (Fin g) ℝ)ᵀ * Zᵀ * (J (Fin g) ℝ)ᵀ * X).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Z * X).trace := by
        simp only [J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          aux_eq_lem_12570 h aux_sym_5944]
      _ = (X * Z).trace := trace_mul_comm _ _
  rw [Matrix.sub_mul, trace_sub, h_step_9279, h_step_9279, aux_sym_5187 Z aux_sym_5944, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
    trace_smul, hX, sub_self]

private lemma trace_lem_3 (τ : aux_sym_3628 g) (hC : aux_sym_822 τ * aux_sym_822 τ = -1) (X Y : AuxNs196 g ℝ) :
    (Xᵀ * aux_sym_9137 τ * Y * (aux_sym_9137 τ)⁻¹).trace =
      (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * (aux_sym_822 τ * Y * aux_sym_822 τ)).trace := by
  have hinv : (aux_sym_9137 τ)⁻¹ = -(aux_sym_822 τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [aux_sym_9137, neg_mul_neg, show J (Fin g) ℝ * aux_sym_822 τ * (aux_sym_822 τ * J (Fin g) ℝ) =
      J (Fin g) ℝ * (aux_sym_822 τ * aux_sym_822 τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc], hC,
      mul_neg_one, neg_mul, J_squared, neg_neg]
  rw [hinv, aux_sym_9137]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [show Xᵀ * (J (Fin g) ℝ * aux_sym_822 τ) * Y * (aux_sym_822 τ * J (Fin g) ℝ) =
      Xᵀ * J (Fin g) ℝ * (aux_sym_822 τ * Y * aux_sym_822 τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem aux_le_lem_9614 (aux_sym_9303 : AuxNs382) (aux_sym_3885 : aux_sym_3740) (g : ℕ) (c : ℝ) (R₀ : ℕ) (hR : aux_sym_3620.aux_sym_6058 R₀) (hκ : g ≤ R₀) (hc : 0 < c)
    (hcR : c⁻¹ ≤ R₀) : ∃ C : ℝ, C ≤ aux_sym_3620.E 10 R₀ ∧ aux_sym_3620.AuxNs3778 g c C := by
  have aux_sym_6639 := aux_lem_22147
  obtain ⟨c₁, aux_sym_8407, hc₁, h₄⟩ := aux_lem_20946 g c hc R₀ hR hκ hcR
  obtain ⟨c₂, aux_sym_6691, hc₂, h₁⟩ := aux_lem_13454 (aux_sym_6975 g) c₁ hc₁ _ (hR.E 2) (aux_sym_3620.up (aux_sym_3620.aux_sym_1244 hR hκ)) aux_sym_8407
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_6691
  have hc₃ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have aux_sym_5404 : (min c₁ c₂ ^ 2)⁻¹ ≤ aux_sym_3620.E 4 R₀ := aux_sym_3620.aux_decl_526 (k := 3) hR (by
    have := aux_sym_3620.aux_le_lem_6840 (aux_sym_3620.aux_le_lem_10282 (k := 3) aux_sym_8407) (aux_sym_3620.aux_le_lem_10282 aux_sym_6691); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)
  obtain ⟨_, -, -, h₁'⟩ := aux_lem_13454 (aux_sym_6975 g × aux_sym_6975 g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (aux_sym_3620.up (aux_sym_3620.aux_sym_3651 hR hκ)) aux_sym_5404
  obtain ⟨C₅, aux_sym_7089, h₅⟩ := aux_lem_13601 (aux_sym_6975 g × aux_sym_6975 g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (aux_sym_3620.up (aux_sym_3620.aux_sym_3651 hR hκ)) aux_sym_5404
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_7089
  refine ⟨C₅ * (4 * g ^ 2 + 1), aux_sym_3620.aux_le_lem_9081 (k := 9) hR (aux_sym_3620.aux_le_lem_10282 aux_sym_7089) (by positivity) (by have := aux_sym_3620.aux_sym_8093 9 hκ; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373),
    fun 𝔩 τ N hτ hN hD => ?_⟩
  clear aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_7089 hcR hκ hR
  set Q := aux_sym_9137 τ
  obtain ⟨hW, -⟩ := h₄ τ hτ
  obtain ⟨-, hW'⟩ := h₁ _ _ hW
  have hW₃ := (aux_sym_6639 (aux_sym_6975 g) (aux_sym_6975 g) c₁ Q _ hc₁ hW).1 _ hc₃ (min_le_left _ _)
  have h_step_23543 := (aux_sym_6639 (aux_sym_6975 g) (aux_sym_6975 g) c₂ Q⁻¹ _ hc₂ hW').1 _ hc₃ (min_le_right _ _)
  have hK := ((aux_sym_6639 (aux_sym_6975 g) (aux_sym_6975 g) _ Q _ hc₃ hW₃).2 Q⁻¹ _ h_step_23543).1
  set K := kroneckerMap (· * ·) Q Q⁻¹
  have hKu : IsUnit K.det := (isUnit_iff_isUnit_det K).1 (PosDef.isUnit (h₁' K _ hK).1)
  have hC : aux_sym_822 τ * aux_sym_822 τ = -1 := ((aux_sym_9303 g).1 τ hτ.1).1
  obtain ⟨-, hnd, -, h_step_6393, -, h_step_38097⟩ := aux_sym_3885 g 𝔩 τ hN
  obtain ⟨v, aux_sym_6589⟩ := (h_step_6393 N).1 hD
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast aux_sym_6589.1
  obtain ⟨he1, aux_sym_5187, h_step_9279, h_step_51153⟩ := h_step_38097 N v aux_sym_6589
  set V : aux_decl_822 g ℝ := v.map (Int.cast : ℤ → ℝ)
  have h_step_29830 : V * V = (N : ℝ) • V := by
    refine ext_of_mulVec_single fun b => ?_
    rw [← mulVec_mulVec, smul_mulVec, matrix_eq_lem_57 V (V *ᵥ _), matrix_eq_lem_265, aux_sym_5187 _ (he1 _)]
    rfl
  have hsym : K * V = Vᵀ * K := by
    refine eq_of_matrix_lem_492 _ _ fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Vᵀ, vecMul_transpose,
      matrix_trace_lem_3, matrix_trace_lem_3, hW'.1.eq, trace_lem_3 τ hC,
      trace_lem_3 τ hC, matrix_eq_lem_57 V x, matrix_eq_lem_57 V y]
    change (J (Fin g) ℝ * (Matrix.of fun i j => x (i, j))ᵀ * J (Fin g) ℝ *
        (aux_sym_822 τ * aux_sym_387 V (Matrix.of fun i j => y (i, j)) * aux_sym_822 τ)).trace =
      (J (Fin g) ℝ * (aux_sym_387 V (Matrix.of fun i j => x (i, j)))ᵀ * J (Fin g) ℝ *
        (aux_sym_822 τ * (Matrix.of fun i j => y (i, j)) * aux_sym_822 τ)).trace
    rw [← eq_of_trace_lem_3 hN.2.1 (aux_sym_387 V) N hnd he1 aux_sym_5187 h_step_9279, h_step_9279,
      aux_eq_lem_13038 (aux_sym_387 V) (aux_sym_822 τ) hC (aux_eq_lem_8769 V) (aux_eq_lem_3926 V) h_step_51153]
  have hadj : K⁻¹ * Vᵀ * K = V := by
    rw [Matrix.mul_assoc, ← hsym, ← Matrix.mul_assoc, nonsing_inv_mul K hKu, Matrix.one_mul]
  have aux_sym_6778 : (Vᵀ * K * V * K⁻¹).trace ≤ (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by
    have hP : ((N : ℝ)⁻¹ • V) * ((N : ℝ)⁻¹ • V) = (N : ℝ)⁻¹ • V := by
      rw [smul_mul_smul_comm, h_step_29830, smul_smul]
      congr 1
      field_simp
    have h1 := trace_card_le_of_matrix_lem_2 _ hP
    rw [trace_smul, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : V.trace ≤ N * ((g + g) * (g + g) : ℕ) := by
      rw [inv_mul_le_iff₀ aux_sym_6804] at h1
      exact h1
    rw [← hsym, Matrix.mul_assoc K, Matrix.mul_assoc K, trace_mul_comm K, Matrix.mul_assoc,
      nonsing_inv_mul K hKu, Matrix.mul_one, h_step_29830, trace_smul, smul_eq_mul]
    push_cast at h2
    nlinarith
  have hν : (0 : ℝ) < (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by positivity
  have hb := h₅ K _ _ {v} hK hν (by rintro A rfl; exact aux_sym_6778) v rfl
    (by change K⁻¹ * Vᵀ * K ∈ _; rw [hadj]; exact Submodule.subset_span ⟨v, rfl, rfl⟩)
  refine ⟨v, fun a b => ?_, aux_sym_6589.2⟩
  calc |(v a b : ℝ)| ≤ C₅ * ((4 * g ^ 2 + 1) * (N : ℝ) ^ 2) := hb a b
    _ = C₅ * (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by ring

theorem aux_lem_32967 (aux_sym_9303 : AuxNs382) (aux_sym_3885 : aux_sym_3740) : aux_sym_3620.auxDef_8300 := fun g c R₀ hR hκ hc hcR 𝔩 τ N h1 h2 h3 =>
  let ⟨_, b, H⟩ := aux_le_lem_9614 aux_sym_9303 aux_sym_3885 g c R₀ hR hκ hc hcR
  (H 𝔩 τ N h1 h2 h3).imp fun _ h => ⟨fun i j => (h.1 i j).trans
    (mul_le_mul_of_nonneg_right (aux_sym_3620.aux_le_lem_10282 b) (by positivity)), h.2⟩

end aux_sym_9078


