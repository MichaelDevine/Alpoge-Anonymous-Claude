import Proofs.Matrix.MatrixSubmoduleLinearMap105

set_option autoImplicit false
noncomputable section
namespace AuxNs383.aux_sym_3673
open Matrix Complex aux_sym_9078
open AuxNs383.AuxNs4960 (aux_sym_8406 aux_decl_194 aux_sym_192 AuxNs2406)
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
namespace N

def aux_sym_9084 (X Y Z : AuxNs196 g ℝ) : ℝ := (X * Y * X * Z).trace
theorem aux_eq_lem_8531 (X Y Z : AuxNs196 g ℝ) : aux_sym_9084 X (Y + Z) (Y + Z) = aux_sym_9084 X Y Y + 2 * aux_sym_9084 X Z Y + aux_sym_9084 X Z Z := by
  have : (X * Y * X * Z).trace = (X * Z * X * Y).trace := by
    rw [mul_assoc (X * Y), trace_mul_comm, ← mul_assoc]
  simp only [aux_sym_9084, mul_add, add_mul, trace_add, this]
  ring
theorem aux_lem_28626 {Y Z : AuxNs196 g ℝ} (a : aux_sym_2941 Y) (b : aux_sym_2941 Z) (t : ℝ) : aux_sym_2941 (Y + t • Z) := by
  unfold aux_sym_2941 at *
  rw [transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add, a, b,
    smul_zero, add_zero]
section
variable (l1 : AuxNs382) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {Y Z : AuxNs196 g ℝ} (a : aux_sym_2941 Y)
include l1 h a
theorem aux_eq_lem_5658 : (aux_sym_9137 τ)⁻¹ * Yᵀ * aux_sym_9137 τ = aux_sym_822 τ * Y * aux_sym_822 τ := by
  have s := ((l1 g).1 τ h).1
  rw [show (aux_sym_9137 τ)⁻¹ = -(aux_sym_822 τ * J _ ℝ) from inv_eq_right_inv (by
    rw [aux_sym_9137, neg_mul_neg, mul_assoc, ← mul_assoc (aux_sym_822 τ), s, neg_one_mul, mul_neg, J_squared, neg_neg]), aux_sym_9137]
  unfold aux_sym_2941 at a
  linear_combination (norm := noncomm_ring) aux_sym_822 τ * J (Fin g) ℝ * a * aux_sym_822 τ - aux_sym_822 τ * J_squared (Fin g) ℝ * Y * aux_sym_822 τ
theorem trace_eq_lem_40 : (Yᵀ * aux_sym_9137 τ * Y * (aux_sym_9137 τ)⁻¹).trace = aux_sym_9084 (aux_sym_822 τ) Y Y := by
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, aux_eq_lem_5658 l1 h a, aux_sym_9084]
theorem aux_lt_lem_587 (n : Y ≠ 0) : 0 < aux_sym_9084 (aux_sym_822 τ) Y Y := by
  have p := ((l1 g).1 τ h).2.2.1
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := Y.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_eq_lem_40 l1 h a] at this
theorem aux_le_lem_5115 : 0 ≤ aux_sym_9084 (aux_sym_822 τ) Y Y := by
  obtain rfl | n := eq_or_ne Y 0
  exacts [by simp [aux_sym_9084], (aux_lt_lem_587 l1 h a n).le]
theorem aux_lem_12023 (b : aux_sym_2941 Z) : 2 * |(Z * Y).trace| ≤ aux_sym_9084 (aux_sym_822 τ) Y Y + aux_sym_9084 (aux_sym_822 τ) Z Z := by
  obtain ⟨s, c, -⟩ := (l1 g).1 τ h
  have k : aux_sym_2941 (aux_sym_822 τ * Z * aux_sym_822 τ) := by
    unfold aux_sym_2941 at *
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (aux_sym_822 τ)ᵀ * Zᵀ * c - (aux_sym_822 τ)ᵀ * b * aux_sym_822 τ + c * Z * aux_sym_822 τ
  have e : aux_sym_822 τ * (aux_sym_822 τ * Z * aux_sym_822 τ) * aux_sym_822 τ = Z := by
    linear_combination (norm := noncomm_ring) s * Z * aux_sym_822 τ * aux_sym_822 τ - Z * s
  have p := fun t => aux_le_lem_5115 l1 h (aux_lem_28626 a k t)
  simp only [aux_eq_lem_8531] at p
  simp only [aux_sym_9084, mul_smul_comm, smul_mul_assoc, e, trace_smul, smul_eq_mul, trace_mul_comm Z (_ * _)] at p ⊢
  rcases abs_cases (Z * Y).trace with x | x <;> linarith [p 1, p (-1)]
end

def aux_sym_3459 : AuxNs196 g ℤ →+* AuxNs196 g ℝ := (Int.castRingHom ℝ).mapMatrix
theorem aux_eq_lem_2568 (A : AuxNs196 g ℤ) : toR (aux_sym_345 A) = aux_sym_3459 A := by ext; simp [toR, aux_sym_345, aux_sym_3459]
theorem aux_eq_lem_16609 (δ : aux_sym_5458 g) : aux_sym_3459 δ⁻¹.1 * aux_sym_3459 δ.1 = 1 := by
  rw [← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact map_one _
def ad (δ : aux_sym_5458 g) : AuxNs196 g ℝ →ₐ[ℝ] AuxNs196 g ℝ :=
  .ofLinearMap (.mulRight ℝ (aux_sym_3459 δ⁻¹.1) ∘ₗ .mulLeft ℝ (aux_sym_3459 δ.1))
    ((congrArg (· * _) (mul_one _)).trans (mul_eq_one_comm.1 (aux_eq_lem_16609 δ))) fun A B => (aux_sym_3673.D.aux_sym_828 (aux_eq_lem_16609 δ) A B).symm
theorem aux_eq_lem_170 (δ : aux_sym_5458 g) (Y : AuxNs196 g ℝ) : ad δ Y = aux_sym_3459 δ.1 * Y * aux_sym_3459 δ⁻¹.1 := rfl
theorem trace_eq_lem_34 (δ : aux_sym_5458 g) (Y : AuxNs196 g ℝ) : (ad δ Y).trace = Y.trace := by
  rw [aux_eq_lem_170, trace_mul_comm, ← mul_assoc, aux_eq_lem_16609, one_mul]
theorem aux_eq_lem_5275 (δ : aux_sym_5458 g) (X Y Z : AuxNs196 g ℝ) : aux_sym_9084 (ad δ X) (ad δ Y) (ad δ Z) = aux_sym_9084 X Y Z := by
  simp only [aux_sym_9084, ← map_mul, trace_eq_lem_34]
theorem aux_lem_29280 (δ : aux_sym_5458 g) {Y : AuxNs196 g ℝ} (a : aux_sym_2941 Y) : aux_sym_2941 (ad δ Y) := by
  have s := congrArg aux_sym_3459 (SymplecticGroup.mem_iff'.1 δ.2)
  rw [map_mul, map_mul, show aux_sym_3459 (J (Fin g) ℤ) = J (Fin g) ℝ from map_J _ _, show aux_sym_3459 δ.1ᵀ = (aux_sym_3459 δ.1)ᵀ from rfl] at s
  have i := mul_eq_one_comm.1 (aux_eq_lem_16609 δ)
  have j := congrArg transpose i
  unfold aux_sym_2941 at *
  rw [transpose_mul, transpose_one] at j
  rw [aux_eq_lem_170, transpose_mul, transpose_mul]
  generalize aux_sym_3459 δ⁻¹.1 = b at *
  generalize aux_sym_3459 δ.1 = r at *
  linear_combination (norm := noncomm_ring) bᵀ * a * b + bᵀ * Yᵀ * s * b + bᵀ * s * Y * b
    - bᵀ * Yᵀ * rᵀ * J (Fin g) ℝ * i - j * J (Fin g) ℝ * r * Y * b
theorem aux_eq_lem_10303 (aux_sym_1247 : AuxNs459) (δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_822 (aux_sym_47 δ.1 τ) = ad δ (aux_sym_822 τ) := by
  rw [(aux_sym_1247 g).1, (((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 δ).1).2 τ h).2.1, aux_eq_lem_2568, inv_eq_left_inv (aux_eq_lem_16609 δ), aux_eq_lem_170]
variable (K : AuxStruct249 Q g)
theorem aux_lem_739 : ∃ (D : ℕ) (C : Fin m → AuxNs196 g ℤ), 0 < D ∧ ∀ i, aux_sym_3459 (C i) = (D : ℝ) • K.aux_sym_3836 ℝ (Pi.single i 1) := by
  let q := fun p : Fin m × aux_sym_6975 g × aux_sym_6975 g => K.c p.1 p.2.1 p.2.2
  choose k hk using fun p => Finset.dvd_prod_of_mem (fun p => (q p).den) (Finset.mem_univ p)
  refine ⟨_, fun i => .of fun a b => k (i, a, b) * (q (i, a, b)).num,
    Finset.prod_pos fun p (_ : p ∈ Finset.univ) => (q p).den_pos, fun i => Matrix.ext fun a b => ?_⟩
  rw [hk (i, a, b), AuxStruct249.aux_sym_3836, Fintype.linearCombination_apply_single, one_smul]
  change ((_ * _ : ℤ) : ℝ) = _ * (q (i, a, b) : ℝ)
  rw [Int.cast_mul, ← Rat.cast_intCast (q _).num, ← Rat.mul_den_eq_num]
  push_cast; ring
theorem aux_sym_103 (δ : aux_sym_5458 g) (h : AuxNs4330 m ℤ) (e : ∀ v, ad δ (K.aux_sym_3836 ℝ v) = K.aux_sym_3836 ℝ (aux_sym_154 ℝ h *ᵥ v)) : K.Lift (aux_sym_345 δ.1) h 1 := fun v => by
  have c : ∀ v, toR (K.aux_sym_3836 ℚ v) = K.aux_sym_3836 ℝ fun i => v i := fun v => Matrix.ext fun _ _ => by
    simp [toR, AuxStruct249.aux_sym_3836, Fintype.linearCombination_apply, Matrix.sum_apply]
  have t : ∀ A B : AuxNs196 g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) ?_
  change toR _ = toR _
  rw [one_smul, t, t, c, c, aux_eq_lem_2568, show (fun i => ((aux_sym_154 ℚ h *ᵥ v) i : ℝ)) = aux_sym_154 ℝ h *ᵥ fun i => v i from
    funext fun i => by simp [aux_sym_154, mulVec, dotProduct], ← e, aux_eq_lem_170, mul_assoc, aux_eq_lem_16609, mul_one]
end N
open N

theorem aux_sym_9054 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (alg : auxDef_9491) (aux_sym_5201 : auxDef_6681) : aux_sym_1559 := by
  intro m g Q K N aux_sym_3759 z hz
  obtain ⟨-, q0, al, -⟩ := alg m g Q K
  obtain ⟨p1, p2, -⟩ := aux_sym_5201 m g Q K
  have sp := fun v => ((al ℝ).2.1 v).1
  have tr := fun v w => (((al ℝ).2.1 v).2 w).2.1
  have aux_sym_5344 : ∀ z ∈ K.AuxNs11, ∀ v, ∃ w, aux_sym_822 (K.aux_sym_1211 z) * K.aux_sym_3836 ℝ v * aux_sym_822 (K.aux_sym_1211 z) = K.aux_sym_3836 ℝ w := fun z h v =>
    let ⟨_, _, _, _, e⟩ := (p1 z h.1).2.2.2
    ⟨_, by rw [(p2 z h).2.1, e, ← map_neg]⟩
  clear al p1 alg aux_sym_5201
  obtain ⟨D, C, aux_sym_1531, hC⟩ := aux_lem_739 K
  obtain ⟨N₂, hN⟩ := exists_nat_gt (∑ i, aux_sym_9084 (aux_sym_822 (K.aux_sym_1211 z)) (K.aux_sym_3836 ℝ (Pi.single i 1)) (K.aux_sym_3836 ℝ (Pi.single i 1)))
  have aux_sym_6713 := K.pos
  refine ⟨2 * g * D ^ 2 * Q.det.natAbs ^ 2 * (N * (N₂ + 1)), by positivity, fun δ c ⟨z', hz', aux_sym_3994⟩ => ?_⟩
  choose X hX using c
  have aux_sym_4936 : aux_sym_3459 δ.1 = 1 + (2 * g * D ^ 2 * Q.det ^ 2 * (N * (N₂ + 1)) : ℝ) • aux_sym_3459 (.of X) := by
    rw [← sub_eq_iff_eq_add', ← map_one aux_sym_3459, ← map_sub]
    ext i j
    refine (congrArg (Int.cast : ℤ → ℝ) (hX i j)).trans ?_
    simp [aux_sym_3459]
  obtain ⟨V, hV⟩ : ∃ V : AuxNs4330 m ℤ, ∀ i j, (Q * V) i j = -Q.det ^ 2 * (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace :=
    ⟨-Q.det • (Q.adjugate * .of fun i j => (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace), fun i j => by
      rw [Matrix.mul_smul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul]
      simp only [Matrix.smul_apply, of_apply, smul_eq_mul]; ring⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + (N * (N₂ + 1) : ℤ) • V := ⟨_, rfl⟩
  let y := (ad δ).toLinearMap ∘ₗ K.aux_sym_3836 ℝ - K.aux_sym_3836 ℝ ∘ₗ (aux_sym_154 ℝ M).mulVecLin
  have hy : ∀ v, ad δ (K.aux_sym_3836 ℝ v) = y v + K.aux_sym_3836 ℝ (aux_sym_154 ℝ M *ᵥ v) := fun v => (sub_add_cancel _ _).symm
  clear_value y
  have aux_sym_4960 : ∀ v, aux_sym_2941 (y v) := fun v => by simpa [hy] using aux_lem_28626 (aux_lem_29280 δ (sp v)) (sp (aux_sym_154 ℝ M *ᵥ v)) (-1)
  have h0 : ∀ i j, (K.aux_sym_3836 ℝ (Pi.single i 1) * y (Pi.single j 1)).trace = 0 := fun i j => by
    have a := congrArg (Int.castRingHom ℝ) (hV i j)
    rw [map_mul, AddMonoidHom.map_trace] at a
    change _ = _ * (aux_sym_3459 _).trace at a
    have b : ∀ Y, ad δ Y = Y + (aux_sym_3459 δ.1 * Y - Y * aux_sym_3459 δ.1) * aux_sym_3459 δ⁻¹.1 := fun Y => by
      rw [sub_mul, mul_assoc Y, mul_eq_one_comm.1 (aux_eq_lem_16609 δ), mul_one, add_sub_cancel, aux_eq_lem_170]
    rw [eq_sub_of_add_eq (hy _).symm, b, aux_sym_4936, add_mul 1, mul_add (K.aux_sym_3836 ℝ _) 1, one_mul, mul_one, add_sub_add_left_eq_sub,
      mul_sub, mul_add (K.aux_sym_3836 ℝ _), trace_sub, trace_add, tr, tr, mulVec_mulVec, ← aux_sym_3673.D.aux_eq_lem_15579, hM, mul_add Q, mul_one, Matrix.mul_smul Q]
    simp only [map_mul, map_sub, hC, mul_smul_comm, smul_mul_assoc, ← smul_sub, trace_smul, smul_eq_mul, eq_intCast,
      aux_sym_154, mulVec_single_one, single_one_dotProduct, col_apply, map_apply, Matrix.add_apply, Matrix.smul_apply] at a ⊢
    push_cast at a ⊢
    linear_combination 2 * g * (N * (N₂ + 1)) * a
  have h1 : ∀ w v, (K.aux_sym_3836 ℝ w * y v).trace = 0 := fun w v => by
    rw [pi_eq_sum_univ' v, map_sum, pi_eq_sum_univ' w, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, h0,
      smul_zero, Finset.sum_const_zero]
  have h2 : ∀ v w, (y v * y w).trace = -2 * g * v ⬝ᵥ aux_sym_154 ℝ (Q - Mᵀ * Q * M) *ᵥ w := fun v w => by
    have := trace_eq_lem_34 δ (K.aux_sym_3836 ℝ v * K.aux_sym_3836 ℝ w)
    rw [map_mul, hy, hy, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_comm _ (K.aux_sym_3836 ℝ _), h1,
      h1, tr, tr, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    rw [show aux_sym_154 ℝ (Q - Mᵀ * Q * M) = aux_sym_154 ℝ Q - aux_sym_154 ℝ (Mᵀ * Q * M) by ext; simp [aux_sym_154], aux_sym_3673.D.aux_eq_lem_15579, aux_sym_3673.D.aux_eq_lem_15579, sub_mulVec,
      dotProduct_sub, show aux_sym_154 ℝ Mᵀ = (aux_sym_154 ℝ M)ᵀ from rfl]
    linarith
  have s := (p2 z hz).1
  have s' := (p2 z' hz').1
  have e' : aux_sym_822 (K.aux_sym_1211 z') = ad δ (aux_sym_822 (K.aux_sym_1211 z)) := aux_sym_3994 ▸ aux_eq_lem_10303 aux_sym_1247 δ s
  have h3 : ∀ w v, aux_sym_9084 (aux_sym_822 (K.aux_sym_1211 z')) (K.aux_sym_3836 ℝ w) (y v) = 0 := fun w v =>
    (aux_sym_5344 z' hz' w).elim fun u e => by rw [aux_sym_9084, e, h1]
  have h4 : ∀ i, aux_sym_9084 (aux_sym_822 (K.aux_sym_1211 z')) (y (Pi.single i 1)) (y (Pi.single i 1)) < N₂ := fun i => by
    refine lt_of_le_of_lt ?_ ((Finset.single_le_sum (fun i _ => aux_le_lem_5115 l1 s (sp _)) (Finset.mem_univ i)).trans_lt hN)
    rw [← aux_eq_lem_5275 δ (aux_sym_822 (K.aux_sym_1211 z)), ← e', hy, aux_eq_lem_8531, h3]
    linarith [aux_le_lem_5115 l1 s' (sp (aux_sym_154 ℝ M *ᵥ Pi.single i 1))]
  have h5 : Q - Mᵀ * Q * M = 0 := Matrix.ext fun i j => by
    refine Int.eq_zero_of_abs_lt_dvd (m := N₂ + 1) ⟨N * (-(Vᵀ * Q * M + Q * V)) i j, ?_⟩ ?_
    · rw [show Q - Mᵀ * Q * M = (N * (N₂ + 1) : ℤ) • -(Vᵀ * Q * M + Q * V) by
        nth_rewrite 1 [hM]
        rw [transpose_add, transpose_one, transpose_smul, add_mul, add_mul, one_mul]
        nth_rewrite 1 [hM]
        simp only [mul_add, mul_one, mul_smul_comm, smul_mul_assoc]
        module, Matrix.smul_apply, smul_eq_mul]
      ring
    · have := aux_lem_12023 l1 s' (aux_sym_4960 (Pi.single j 1)) (aux_sym_4960 (Pi.single i 1))
      rw [h2, mulVec_single_one, single_one_dotProduct, col_apply, aux_sym_154, map_apply, abs_mul, abs_mul, abs_neg, abs_two,
        Nat.abs_cast] at this
      have g1 : (1 : ℝ) ≤ g := by exact_mod_cast aux_sym_6713
      have : |(((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)| < N₂ + 1 := by
        nlinarith [h4 i, h4 j, abs_nonneg (((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)]
      exact_mod_cast this
  have aux_sym_10106 := aux_sym_103 K δ M fun v => by
    obtain ⟨u, e⟩ := aux_sym_5344 z hz v
    have a := congrArg (fun Y => (ad δ Y * y v).trace) e
    simp only [map_mul, ← e', hy, mul_add, add_mul, trace_add, h1, h2, h5] at a
    rw [hy, by_contra fun n : y v ≠ 0 => (aux_lt_lem_587 l1 s' (aux_sym_4960 v) n).ne' (by
      have b := h3 (aux_sym_154 ℝ M *ᵥ v) v
      rw [aux_sym_9084] at b ⊢
      rw [b] at a
      simpa [aux_sym_154] using a), zero_add]
  rw [sub_eq_zero] at h5
  have d := congrArg det h5
  rw [det_mul, det_mul, det_transpose, mul_right_comm, eq_comm, mul_eq_right₀ q0] at d
  obtain ⟨h, rfl⟩ := (isUnit_iff_isUnit_det M).2 (.of_mul_eq_one _ d)
  have t : ∀ δ : aux_sym_5458 g, aux_sym_345 δ⁻¹.1 * aux_sym_345 δ.1 = 1 := fun δ => by
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨h, ⟨h5.symm, Set.Subset.antisymm ?_ fun w hw => ⟨aux_sym_192 h⁻¹ w, ((p2 w hw).2.2.2.2 δ⁻¹ h⁻¹
    (aux_sym_3673.D.aux_lem_29857 aux_sym_10106 (one_mul 1) (mul_eq_one_comm.1 (t δ)) (t δ) h.mul_inv)).1, ?_⟩⟩, fun i j => ?_, aux_sym_10106⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ((p2 w hw).2.2.2.2 δ h aux_sym_10106).1
  · change aux_sym_154 ℂ _ *ᵥ aux_sym_154 ℂ _ *ᵥ w = w
    rw [mulVec_mulVec, ← aux_sym_3673.D.aux_eq_lem_15579, h.mul_inv, aux_sym_3673.D.aux_eq_lem_340, one_mulVec]
  · rw [hM, add_sub_cancel_left]
    exact (dvd_mul_right _ _).mul_right _

end AuxNs383.aux_sym_3673
