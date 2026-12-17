import Proofs.Matrix.MatrixLinearMapRingHom5
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section gen
variable {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n] in
theorem eq_of_matrix_lem_736 {H : Matrix n n ℝ} (h : H.PosSemidef) : Hᵀ = H := by
  have := h.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
theorem aux_lem_13115 {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {y : Matrix n n ℝ} (h0 : y ≠ 0) :
    0 < (y * P * yᵀ * Q).trace := by
  have aux_sym_6589 : vec yᵀ ≠ 0 := by rwa [Ne, vec_eq_zero_iff, transpose_eq_zero]
  have h := (hQ.kronecker hP).dotProduct_mulVec_pos aux_sym_6589
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, eq_of_matrix_lem_736 hQ.posSemidef, transpose_transpose] at h
  simpa only [Matrix.mul_assoc] using h
def aux_sym_3452 (P Q : Matrix n n ℝ) : LinearMap.BilinForm ℝ (Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun y z => (y * P * zᵀ * Q).trace) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add]) (fun _ _ _ => by simp)
theorem eq_of_matrix_lem_443 (P Q y z : Matrix n n ℝ) : aux_sym_3452 P Q y z = (y * P * zᵀ * Q).trace := rfl
omit [DecidableEq n] in
theorem trace_eq_of_matrix_lem_20 {P Q : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (y z : Matrix n n ℝ) :
    (y * P * zᵀ * Q).trace = (z * P * yᵀ * Q).trace := by
  rw [← trace_transpose]
  simp only [transpose_mul, hP, hQ, transpose_transpose]
  rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
theorem le_of_linear_map_lem {V : Type} [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (φ : V → V) (M : ℝ)
    (hM : 0 < M) (aux_sym_6198 : ∀ y z, Q (φ y) z = Q y (φ z)) (nn : ∀ y, 0 ≤ Q y y) (aux_sym_1945 : ∀ y, φ (φ (φ y)) = M • φ y) (y : V) :
    Q (φ y) (φ y) ≤ M * Q y y := by
  have h := nn (M • y - φ (φ y))
  have e1 := aux_sym_6198 y (φ y)
  have e2 := aux_sym_6198 (φ y) y
  have aux_sym_7858 := aux_sym_6198 (φ y) (φ (φ y))
  rw [aux_sym_1945] at aux_sym_7858
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h aux_sym_7858
  rw [aux_sym_7858, e2, ← e1] at h
  by_contra hc
  nlinarith [mul_pos hM (sub_pos.2 (not_le.1 hc))]
theorem le_of_matrix_lem_81 {P : Matrix n n ℝ} (h : P.PosSemidef) (i j : n) : 2 * |P i j| ≤ P i i + P j j := by
  have s : P j i = P i j := congrFun (congrFun (eq_of_matrix_lem_736 h) i) j
  have a := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at a b
  cases abs_cases (P i j) <;> linarith
theorem trace_card_le_of_matrix_lem_4 {H v : Matrix n n ℝ} {N : ℝ} (hH : H.PosDef) (hN : 0 < N) (hs : vᵀ * H = H * v)
    (aux_sym_6589 : v * v = N • v) : (∀ y, ((y * v - v * y) * H⁻¹ * (y * v - v * y)ᵀ * H).trace ≤ N ^ 2 * (y * H⁻¹ * yᵀ * H).trace) ∧
    ∀ b, aux_sym_5701 b H → aux_sym_5701 b H⁻¹ → aux_sym_5701 (Fintype.card n * (b * (N * b))) v := by
  have hd : IsUnit H.det := (isUnit_iff_isUnit_det _).1 hH.isUnit
  have aux_sym_7635 := mul_nonsing_inv H hd
  have aux_sym_4725 := nonsing_inv_mul H hd
  have hs' : v * H⁻¹ = H⁻¹ * vᵀ := by
    linear_combination (norm := noncomm_ring) H⁻¹ * vᵀ * aux_sym_7635 - aux_sym_4725 * v * H⁻¹ - H⁻¹ * hs * H⁻¹
  have hv' : ∀ z, v * (v * z) = N • (v * z) := fun z => by rw [← mul_assoc, aux_sym_6589, smul_mul_assoc]
  refine ⟨fun y => le_of_linear_map_lem (aux_sym_3452 H⁻¹ H) (fun y => y * v - v * y) _ (by positivity) (fun y z => ?_) (fun y => ?_)
    (fun y => ?_) y, fun b h1 h2 => ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, eq_of_matrix_lem_443, transpose_mul]
    congr 1
    · rw [mul_assoc y, hs']; simp only [mul_assoc]
    · simp only [mul_assoc, hs]
      rw [trace_mul_comm]; simp only [mul_assoc]
  · by_cases h0 : y = 0
    · simp [h0]
    · exact (aux_lem_13115 hH.inv hH h0).le
  · simp only [mul_sub, sub_mul, mul_assoc, aux_sym_6589, hv', mul_smul_comm, smul_mul_assoc, smul_sub]
    module
  · have p1 : (H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same v).smul (inv_pos.2 hN).le
      rwa [conjTranspose_eq_transpose_of_trivial, hs, mul_assoc, aux_sym_6589, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hN.ne', one_smul] at this
    have p2 : (N • H - H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same (N • 1 - v)).smul (inv_pos.2 hN).le
      have e : (N • 1 - v)ᵀ * H * (N • 1 - v) = N • (N • H - H * v) := by
        simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, hs, mul_sub, mul_assoc, aux_sym_6589, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rwa [conjTranspose_eq_transpose_of_trivial, e, smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at this
    have d : ∀ i, (H * v) i i ≤ N * b := fun i => by
      have := p2.diag_nonneg (i := i)
      have h3 := (le_abs_self _).trans (h1 i i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      nlinarith
    have k : aux_sym_5701 (N * b) (H * v) := fun i j => by
      have := le_of_matrix_lem_81 p1 i j
      rw [Real.norm_eq_abs]; linarith [d i, d j]
    have := aux_lem_9406 h2 k
    rwa [← mul_assoc H⁻¹, aux_sym_4725, one_mul] at this
end gen

theorem aux_lem_33447 {B : ℝ} {x : AuxNs196 g ℝ} (h : aux_sym_5701 B x) : aux_sym_5701 B (J (Fin g) ℝ * x) := by
  rintro (i | i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inr i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inl i) j
theorem aux_lem_30968 {B : ℝ} {x : AuxNs196 g ℝ} (h : aux_sym_5701 B x) : aux_sym_5701 B (x * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inr j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inl j)
theorem aux_eq_lem_3560 (a : AuxNs196 g ℝ) (h : a * a = -1) (z : aux_decl_822 g ℝ) : auxDef_2845 a z = (-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ := by
  have k := aux_eq_zero_lem_2076 a h
  have e : aux_decl_677 a * aux_decl_677 a = (-a) ⊗ₖ aᵀ + (-a) ⊗ₖ aᵀ - 1 - 1 := aux_eq_lem_4365 fun A => by
    simp only [aux_eq_lem_4098, aux_eq_lem_5425, aux_lem_29827, aux_eq_lem_14541, aux_eq_lem_597, aux_eq_lem_2903, transpose_transpose]
    linear_combination (norm := noncomm_ring) h * A + A * h
  have h_step_43846 : (aux_sym_4596 a a ^ 2 * (aux_sym_4596 a a ^ 2 + 16) : Module.End ℝ (aux_decl_822 g ℝ)) z = 24 • ((-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ - z) := by
    simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, aux_eq_lem_13019, Module.End.ofNat_apply]
    generalize aux_decl_677 a = E at k e
    generalize (-a) ⊗ₖ aᵀ = T at e
    linear_combination (norm := noncomm_ring) E * k * z - 4 * k * z * E - 4 * E * z * k + z * E * k + 12 * e * z
      + 12 * z * e + 6 * e * z * E * E + 6 * (T + T - 1 - 1) * z * e
  rw [auxDef_2845, LinearMap.add_apply, LinearMap.smul_apply, h_step_43846, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem aux_lem_17737 : auxDef_12735 := fun l1 _ g => ⟨1, le_rfl, fun τ hτ => by
  obtain ⟨h1, h2, h3, -⟩ := (l1 g).1 τ hτ
  have aux_sym_5952 := J_squared (Fin g) ℝ
  have hT := J_transpose (Fin g) ℝ
  unfold aux_sym_9137 at h3
  unfold aux_sym_2941 at h2
  generalize aux_sym_822 τ = a at *
  have e1 : (-a)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * a := by
    rw [transpose_neg]; linear_combination (norm := noncomm_ring) -h2
  have e2 : J (Fin g) ℝ * (-a)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_neg]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h2 * J (Fin g) ℝ - J (Fin g) ℝ * aᵀ * aux_sym_5952
      - aux_sym_5952 * a * J (Fin g) ℝ
  have aux_sym_7858 : J (Fin g) ℝ * a * (a * J (Fin g) ℝ) = 1 := by
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h1 * J (Fin g) ℝ - aux_sym_5952
  have aux_sym_755 : a * J (Fin g) ℝ * (J (Fin g) ℝ * a) = 1 := by
    linear_combination (norm := noncomm_ring) a * aux_sym_5952 * a - h1
  have aux_sym_6595 : (a * J (Fin g) ℝ)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_mul, hT, ← e2, transpose_neg]; simp
  have hi : ((J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ))⁻¹ = (a * J (Fin g) ℝ) ⊗ₖ (J (Fin g) ℝ * a) :=
    Matrix.inv_eq_right_inv (by rw [← mul_kronecker_mul, aux_sym_7858, aux_sym_755, one_kronecker_one])
  refine ⟨(J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ), ?_, fun y z => ?_, fun B hB => ?_, fun A B => ?_⟩
  · have := h3.kronecker h3.inv
    rw [Matrix.inv_eq_right_inv (B := -(a * J (Fin g) ℝ)) (by rw [neg_mul_neg, aux_sym_7858])] at this
    convert this using 1
    ext p q; simp [kroneckerMap_apply]
  · rw [hi, aux_eq_lem_3560 a h1, aux_sym_1120, aux_sym_10314]
    conv_rhs => rw [← e2, mul_kronecker_mul, e2, ← e1, mul_kronecker_mul]
    simp only [transpose_mul, ← kroneckerMap_transpose, transpose_transpose, mul_assoc]
  · rw [hi, pow_two]
    exact ⟨of_matrix_lem_266 (aux_lem_33447 hB) (aux_lem_30968 hB), of_matrix_lem_266 (aux_lem_30968 hB) (aux_lem_33447 hB)⟩
  · have : ∀ A B : AuxNs196 g ℝ, aux_sym_5049 A ⬝ᵥ aux_sym_5049 B = (Aᵀ * B).trace := fun A B => by
      simp only [aux_sym_5049, dotProduct, trace, diag_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    change aux_sym_5049 A ⬝ᵥ aux_sym_5049 (aux_sym_387 _ B) = _
    rw [this, aux_eq_lem_597, aux_sym_6595]; simp only [mul_assoc]⟩

theorem aux_sym_7332 {𝔩 : Lie g} {A : AuxNs196 g ℚ} (h : A ∈ 𝔩) : toR A ∈ aux_sym_4713 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem aux_sym_7129 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : aux_sym_4713 𝔩 ≤ aux_sym_4713 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem aux_lem_9645 (aux_sym_3490 : aux_sym_1764) {𝔩 : Lie g} (h : auxDef_7669 𝔩) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔩) : aux_sym_2941 Y := by
  obtain ⟨𝔰, a, b⟩ := (aux_sym_3490 g).2.1
  exact (b Y).1 (aux_sym_7129 (fun A hA => (a A).2 (h A hA)) hY)
theorem aux_sym_2869 (x y : AuxNs196 g ℤ) : aux_sym_345 (x * y) = aux_sym_345 x * aux_sym_345 y := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_eq_lem_4133 (x y : AuxNs196 g ℚ) : toR (x * y) = toR x * toR y := Matrix.map_mul (f := Rat.castHom ℝ)
theorem aux_eq_lem_7875 (x y : AuxNs196 g ℚ) : toR (x - y) = toR x - toR y := by ext; simp [toR]
theorem aux_iff_lem_2104 {α : aux_sym_5458 g} {𝔩 h_step_24355 : Lie g} (h : aux_sym_8668 (aux_sym_345 α.1) 𝔩 h_step_24355) (A : AuxNs196 g ℚ) : A ∈ 𝔩 ↔ auxDef_13176 ℚ α A ∈ h_step_24355 := by
  rw [h A, show (aux_sym_345 α.1)⁻¹ = aux_sym_2041 ℚ α⁻¹ from aux_eq_lem_2959 α]; rfl
theorem trace_eq_lem_71 {R : Type} [CommRing R] (α : aux_sym_5458 g) (x : AuxNs196 g R) : (auxDef_13176 R α x).trace = x.trace := by
  rw [auxDef_13176, trace_mul_comm, ← mul_assoc, aux_eq_lem_7315, one_mul]

theorem aux_sym_10263 : auxDef_5988 := fun l1 _ aux_sym_3490 aux_sym_10256 _ t2 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (aux_sym_6975 g × aux_sym_6975 g) + 1, le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, aux_sym_1912⟩ := aux_sym_10256 g 𝔩 τ hn
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_1912 N v hp
  change ∀ Y, aux_sym_387 (aux_sym_7674 v) Y ∈ _ at aux_sym_8407
  change ∀ Y ∈ _, aux_sym_387 (aux_sym_7674 v) Y = _ at aux_sym_6691
  change ∀ Y Z, (aux_sym_387 (aux_sym_7674 v) Y * Z).trace = (Y * aux_sym_387 (aux_sym_7674 v) Z).trace at aux_sym_5404
  change ∀ Y, aux_sym_387 (aux_sym_7674 v) _ = _ * aux_sym_387 (aux_sym_7674 v) Y - aux_sym_387 (aux_sym_7674 v) Y * _ at aux_sym_9087
  change ∀ A B, aux_sym_5049 A ⬝ᵥ H *ᵥ aux_sym_5049 B = _ at aux_sym_4257
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have aux_sym_6589 : aux_sym_7674 v * aux_sym_7674 v = (N : ℝ) • aux_sym_7674 v := aux_eq_lem_4365 fun Y => by rw [aux_lem_29827, aux_eq_lem_140, aux_sym_6691 _ (aux_sym_8407 Y)]
  have aux_sym_5952 := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ aux_sym_4713 𝔩, ∀ B, aux_sym_5049 Y ⬝ᵥ H *ᵥ aux_sym_5049 B = (aux_sym_822 τ * Y * aux_sym_822 τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (aux_lem_9645 aux_sym_3490 hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * aux_sym_822 τ * B * aux_sym_822 τ) = Y * aux_sym_822 τ * B * aux_sym_822 τ := by
      linear_combination (norm := noncomm_ring) -(aux_sym_5952 * Y * aux_sym_822 τ * B * aux_sym_822 τ)
    rw [aux_sym_4257, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (aux_sym_7674 v)ᵀ * H * aux_sym_7674 v = (N : ℝ) • ((aux_sym_7674 v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (aux_sym_8407 (aux_decl_215 x)) (aux_decl_215 y)
    have e2 := k _ (aux_sym_8407 (aux_decl_215 x)) (aux_sym_387 (aux_sym_7674 v) (aux_decl_215 y))
    rw [← aux_sym_5404, aux_sym_6691 _ (a1 _ (aux_sym_8407 (aux_decl_215 x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (aux_sym_7674 v *ᵥ x) ⬝ᵥ H *ᵥ (aux_sym_7674 v *ᵥ y) = _ • ((aux_sym_7674 v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (aux_sym_7674 v)ᵀ * H = H * aux_sym_7674 v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, eq_of_matrix_lem_736 hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := trace_card_le_of_matrix_lem_4 hH hN hs aux_sym_6589
  refine ⟨aux_eq_lem_4365 fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((aux_sym_3490 g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α h_step_24355 hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [aux_eq_lem_13019, aux_eq_lem_4098, aux_lem_29827, aux_eq_lem_14541, aux_eq_zero_lem_1081, aux_sym_9087, sub_self]
  · rw [aux_sym_1323, aux_sym_1323]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (aux_lem_13115 hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine aux_lem_804 (iff_of_matrix_lem_4.1 (f2 _ (aux_sym_1492 B h).1 (aux_sym_1492 B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => aux_sym_387 z (toR A)) hx
    simp only [aux_eq_lem_13019, aux_eq_lem_4098, aux_lem_29827, aux_eq_lem_14541, aux_eq_zero_lem_1081, aux_sym_6691 _ (aux_sym_7332 hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((aux_sym_4713 𝔩).smul_mem_iff hN.ne').1 (e ▸ aux_sym_8407 _)
  · obtain ⟨c1, c2⟩ := hp.2 (aux_sym_387 (auxDef_6169 α⁻¹) A)
    have e : ∀ (β : aux_sym_5458 g) X, aux_sym_345 (aux_sym_387 (auxDef_6169 β) X) = auxDef_13176 ℚ β (aux_sym_345 X) := fun β X => by
      rw [aux_eq_lem_15436, aux_sym_2869, aux_sym_2869]; rfl
    rw [aux_lem_29827, aux_lem_29827, e]
    refine ⟨(aux_iff_lem_2104 hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (auxDef_13176 ℚ α⁻¹ Y) ((aux_iff_lem_2104 hc _).2 (by rwa [aux_eq_lem_9726]))
    rw [← trace_eq_lem_71 α, aux_eq_lem_8543, aux_eq_lem_9542, aux_eq_lem_9726, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← aux_eq_lem_9726 α (aux_sym_345 A)]
    simp only [auxDef_13176, mul_smul_comm, smul_mul_assoc]

end aux_sym_9078.aux_sym_6091.G
