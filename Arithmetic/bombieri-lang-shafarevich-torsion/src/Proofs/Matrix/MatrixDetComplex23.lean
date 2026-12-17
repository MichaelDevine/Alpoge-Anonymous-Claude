import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

variable {g : ℕ}

private lemma of_matrix_complex_lem_92 {n : Type} [Fintype n] (Y : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ (Y *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ (Y *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, map_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

private lemma lt_of_matrix_complex_lem_2 {n : Type} [Fintype n] {Y : Matrix n n ℝ} (hY : Y.PosDef) {w : n → ℂ}
    (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re := by
  rw [of_matrix_complex_lem_92]
  have key : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (Y *ᵥ x) ∧ (x ≠ 0 → 0 < x ⬝ᵥ (Y *ᵥ x)) := fun x => by
    have h := hY.dotProduct_mulVec_pos (x := x)
    simp only [star_trivial] at h
    refine ⟨?_, h⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (h hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    exact add_pos_of_nonneg_of_pos (key _).1 ((key _).2 hb)
  · exact add_pos_of_pos_of_nonneg ((key _).2 ha) (key _).1

private lemma of_matrix_complex_lem_59 {n : Type} [Fintype n] {Z : Matrix n n ℝ} (aux_sym_5944 : Zᵀ = Z)
    (h : ∀ w : n → ℂ, w ≠ 0 → 0 < (star w ⬝ᵥ (Z.map ofReal *ᵥ w)).re) : Z.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, aux_sym_5944]
  · have hw : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      funext i
      simpa using congrFun h0 i
    have := h _ hw
    rw [of_matrix_complex_lem_92] at this
    simpa using this

private lemma complex_lem_136 (γ : AuxNs196 g ℤ) (τ : aux_sym_3628 g) :
    γ.map (Int.cast : ℤ → ℂ) * fromRows τ (1 : aux_sym_3628 g) =
      fromRows ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (den γ τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one, den]

private lemma aux_lem_7625 (γ : aux_sym_5458 g) :
    (aux_sym_2041 ℂ γ).toBlocks₂₁ᵀ * (aux_sym_2041 ℂ γ).toBlocks₁₁ = (aux_sym_2041 ℂ γ).toBlocks₁₁ᵀ * (aux_sym_2041 ℂ γ).toBlocks₂₁ ∧
    (aux_sym_2041 ℂ γ).toBlocks₁₁ᵀ * (aux_sym_2041 ℂ γ).toBlocks₂₂ - (aux_sym_2041 ℂ γ).toBlocks₂₁ᵀ * (aux_sym_2041 ℂ γ).toBlocks₁₂ = 1 ∧
    (aux_sym_2041 ℂ γ).toBlocks₂₂ᵀ * (aux_sym_2041 ℂ γ).toBlocks₁₂ = (aux_sym_2041 ℂ γ).toBlocks₁₂ᵀ * (aux_sym_2041 ℂ γ).toBlocks₂₂ := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have aux_sym_5952 : (J (Fin g) ℤ).map (Int.castRingHom ℂ) = fromBlocks 0 (-1) 1 0 := by
    simp only [J, fromBlocks_map]
    congr 1 <;> ext i j <;> simp [one_apply, apply_ite]
  have hM : γ.1.map (Int.castRingHom ℂ) = fromBlocks (aux_sym_2041 ℂ γ).toBlocks₁₁ (aux_sym_2041 ℂ γ).toBlocks₁₂
      (aux_sym_2041 ℂ γ).toBlocks₂₁ (aux_sym_2041 ℂ γ).toBlocks₂₂ := (fromBlocks_toBlocks _).symm
  rw [aux_sym_5952, hM, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg, neg_mul, ← sub_eq_add_neg] at h1 h2 h4
  exact ⟨sub_eq_zero.mp h1, by rw [← neg_sub, h2, neg_neg], sub_eq_zero.mp h4⟩

private lemma eq_of_matrix_complex_lem_221 {m n : Type} (N : Matrix m n ℂ) (h : ∀ i k, star (N i k) = N i k) :
    Nᴴ = Nᵀ := by
  ext i k
  simp [conjTranspose_apply, h]

private lemma aux_eq_lem_1650 {σ : aux_sym_3628 g} (hσ : σᵀ = σ) :
    σ - σᴴ = (2 * I) • (σ.map im).map ofReal := by
  ext i k
  have hik : σ k i = σ i k := by simpa using congrFun (congrFun hσ i) k
  apply Complex.ext
  · simp [conjTranspose_apply, hik]
  · simp [conjTranspose_apply, hik]
    ring

private lemma det_complex_ne_zero_lem_8 (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    (den γ.1 τ).det ≠ 0 ∧ aux_sym_47 γ.1 τ ∈ aux_sym_5808 g ∧
      aux_sym_2041 ℂ γ * fromRows τ (1 : aux_sym_3628 g) = fromRows (aux_sym_47 γ.1 τ) (1 : aux_sym_3628 g) * den γ.1 τ := by
  obtain ⟨hCA, hAD, h_step_35767⟩ := aux_lem_7625 γ
  have hDA : (aux_sym_2041 ℂ γ).toBlocks₂₂ᵀ * (aux_sym_2041 ℂ γ).toBlocks₁₁ -
      (aux_sym_2041 ℂ γ).toBlocks₁₂ᵀ * (aux_sym_2041 ℂ γ).toBlocks₂₁ = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have h_step_38824 : ∀ i k, star (aux_sym_2041 ℂ γ i k) = aux_sym_2041 ℂ γ i k := fun i k => by simp [aux_sym_2041]
  have ha := eq_of_matrix_complex_lem_221 (aux_sym_2041 ℂ γ).toBlocks₁₁ fun i k => h_step_38824 _ _
  have hb := eq_of_matrix_complex_lem_221 (aux_sym_2041 ℂ γ).toBlocks₁₂ fun i k => h_step_38824 _ _
  have hc := eq_of_matrix_complex_lem_221 (aux_sym_2041 ℂ γ).toBlocks₂₁ fun i k => h_step_38824 _ _
  have hd := eq_of_matrix_complex_lem_221 (aux_sym_2041 ℂ γ).toBlocks₂₂ fun i k => h_step_38824 _ _
  set a := (aux_sym_2041 ℂ γ).toBlocks₁₁
  set b := (aux_sym_2041 ℂ γ).toBlocks₁₂
  set c := (aux_sym_2041 ℂ γ).toBlocks₂₁
  set d := (aux_sym_2041 ℂ γ).toBlocks₂₂
  have hj : den γ.1 τ = c * τ + d := rfl
  have hact : aux_sym_47 γ.1 τ = (a * τ + b) * (den γ.1 τ)⁻¹ := rfl
  set X := a * τ + b with hX
  set j := den γ.1 τ
  have h_step_53543 : τᵀ = τ := hτ.1
  have hY : (τ.map im).PosDef := hτ.2
  have aux_sym_10280 : jᵀ * X = Xᵀ * j := by
    have e : jᵀ * X - Xᵀ * j = τ * (cᵀ * a - aᵀ * c) * τ + τ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [transpose_add, transpose_mul, h_step_53543]
      noncomm_ring
    rw [hCA, sub_self, ← neg_sub (aᵀ * d), hAD, hDA, h_step_35767, sub_self] at e
    simpa [sub_eq_zero] using e
  have E2 : jᴴ * X - Xᴴ * j = (2 * I) • (τ.map im).map ofReal := by
    have e : jᴴ * X - Xᴴ * j = τᴴ * (cᵀ * a - aᵀ * c) * τ + τᴴ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [conjTranspose_add, conjTranspose_mul, ha, hb, hc, hd]
      noncomm_ring
    rw [hCA, sub_self, ← neg_sub (aᵀ * d), hAD, hDA, h_step_35767, sub_self] at e
    rw [e, ← aux_eq_lem_1650 h_step_53543]
    noncomm_ring
  have hinj : ∀ w, j *ᵥ w = 0 → w = 0 := by
    intro w hw
    by_contra aux_sym_8036
    have hpos := lt_of_matrix_complex_lem_2 hY aux_sym_8036
    have h0 : star w ⬝ᵥ ((jᴴ * X - Xᴴ * j) *ᵥ w) = 0 := by
      rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_zero,
        dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, hw, star_zero, zero_dotProduct]
    rw [E2, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · simp at h
    · rw [h] at hpos
      simp at hpos
  have aux_sym_6395 : j.det ≠ 0 := by
    intro h
    obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := exists_mulVec_eq_zero_iff.mpr h
    exact aux_sym_6589 (hinj v aux_sym_10642)
  have hu : IsUnit j.det := isUnit_iff_ne_zero.mpr aux_sym_6395
  have h_step_39851 : j * j⁻¹ = 1 := mul_nonsing_inv j hu
  have hKj : j⁻¹ * j = 1 := nonsing_inv_mul j hu
  have hsym : (X * j⁻¹)ᵀ = X * j⁻¹ := by
    calc (X * j⁻¹)ᵀ = (j⁻¹)ᵀ * (Xᵀ * j) * j⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_step_39851, mul_one]
      _ = (j * j⁻¹)ᵀ * X * j⁻¹ := by
          rw [← aux_sym_10280, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = X * j⁻¹ := by rw [h_step_39851, transpose_one, one_mul]
  have e1 : (j⁻¹)ᴴ * (jᴴ * X) * j⁻¹ = X * j⁻¹ := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, h_step_39851, conjTranspose_one, one_mul]
  have e2 : (j⁻¹)ᴴ * (Xᴴ * j) * j⁻¹ = (X * j⁻¹)ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h_step_39851, mul_one, conjTranspose_mul]
  have aux_sym_5944 : ((X * j⁻¹).map im).map ofReal = (j⁻¹)ᴴ * (τ.map im).map ofReal * j⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    rw [← aux_eq_lem_1650 hsym, ← e2, ← e1, ← Matrix.sub_mul, ← Matrix.mul_sub, E2,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨aux_sym_6395, ⟨?_, ?_⟩, ?_⟩
  · rw [hact]
    exact hsym
  · rw [hact]
    refine of_matrix_complex_lem_59 (by rw [← transpose_map, hsym]) fun w hw => ?_
    have h_step_47033 : j⁻¹ *ᵥ w ≠ 0 := by
      intro h0
      apply hw
      rw [← one_mulVec w, ← h_step_39851, ← mulVec_mulVec, h0, mulVec_zero]
    rw [aux_sym_5944, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    exact lt_of_matrix_complex_lem_2 hY h_step_47033
  · rw [hact, fromRows_mul, Matrix.mul_assoc, hKj, mul_one, one_mul]
    exact complex_lem_136 γ.1 τ

private lemma aux_sym_10662 (γ γ' : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (γ' * γ).1 τ = aux_sym_47 γ'.1 (aux_sym_47 γ.1 τ) := by
  obtain ⟨aux_sym_1538, hs1, he1⟩ := det_complex_ne_zero_lem_8 γ hτ
  obtain ⟨aux_sym_5488, -, aux_sym_5187⟩ := det_complex_ne_zero_lem_8 γ' hs1
  have hmul : aux_sym_2041 ℂ (γ' * γ) = aux_sym_2041 ℂ γ' * aux_sym_2041 ℂ γ :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  have key : aux_sym_2041 ℂ (γ' * γ) * fromRows τ (1 : aux_sym_3628 g) =
      fromRows (aux_sym_47 γ'.1 (aux_sym_47 γ.1 τ) * (den γ'.1 (aux_sym_47 γ.1 τ) * den γ.1 τ))
        (den γ'.1 (aux_sym_47 γ.1 τ) * den γ.1 τ) := by
    rw [hmul, Matrix.mul_assoc, he1, ← Matrix.mul_assoc, aux_sym_5187, Matrix.mul_assoc, fromRows_mul,
      one_mul]
  obtain ⟨hN, hD⟩ := fromRows_inj ((complex_lem_136 (γ' * γ).1 τ).symm.trans key)
  have hu : IsUnit (den γ'.1 (aux_sym_47 γ.1 τ) * den γ.1 τ).det := by
    rw [det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero aux_sym_5488 aux_sym_1538)
  rw [aux_sym_47, hN, hD, Matrix.mul_assoc, mul_nonsing_inv _ hu, mul_one]

theorem aux_lem_4689 : aux_sym_2033 := by
  intro g
  have aux_sym_9897 : ∀ τ ∈ aux_sym_5808 g, sym (aux_sym_1184 τ) = τ := fun τ hτ => by
    ext i k
    simp only [sym, aux_sym_1184, of_apply]
    split_ifs with h
    · rfl
    · exact hτ.1.apply i k
  have hcs : ∀ v : complexDef_360 g, aux_sym_1184 (sym v) = v ∧ (sym v).IsSymm := fun v => by
    refine ⟨funext fun p => by simp [aux_sym_1184, sym, p.2], IsSymm.ext fun i k => ?_⟩
    simp only [sym, of_apply]
    split_ifs with h1 h2 h2
    · obtain rfl := le_antisymm h2 h1
      rfl
    · rfl
    · rfl
    · exact absurd (le_total i k) (by tauto)
  refine ⟨aux_sym_9897, hcs, fun v _ => ?_, fun γ v aux_sym_6589 => ?_⟩
  · have h1 : aux_sym_47 (1 : aux_sym_5458 g).1 (sym v) = sym v := by
      have h1 : (1 : AuxNs196 g ℂ) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
      simp only [aux_sym_47, den, OneMemClass.coe_one, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
      rw [h1]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, one_mul, add_zero, zero_mul, zero_add, inv_one, mul_one]
    rw [auxDef_2809, h1, (hcs v).1]
  · have hτ : sym v ∈ aux_sym_5808 g := aux_sym_6589
    obtain ⟨hd, hs, he⟩ := det_complex_ne_zero_lem_8 γ hτ
    have hsa : sym (auxDef_2809 γ v) = aux_sym_47 γ.1 (sym v) := aux_sym_9897 _ hs
    refine ⟨hd, ?_, ?_, fun γ' => ?_⟩
    · show sym (auxDef_2809 γ v) ∈ aux_sym_5808 g
      rw [hsa]
      exact hs
    · rw [hsa]
      exact he
    · show aux_sym_1184 (aux_sym_47 (γ' * γ).1 (sym v)) = aux_sym_1184 (aux_sym_47 γ'.1 (sym (auxDef_2809 γ v)))
      rw [hsa, aux_sym_10662 γ γ' hτ]

end aux_sym_9078.aux_sym_5475
