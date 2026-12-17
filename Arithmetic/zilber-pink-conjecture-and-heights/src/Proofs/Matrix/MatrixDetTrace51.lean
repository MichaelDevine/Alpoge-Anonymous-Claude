import Proofs.MvPolynomial.MvpolyMatrixDet193
import Proofs.Matrix.MatrixDetComplex13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5441
open Matrix aux_sym_9078
open aux_sym_10278 (aux_decl_777 aux_sym_9049 auxDef_3028)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (aux_sym_6975 g) κ R} {S' T' : Matrix κ (aux_sym_6975 g) R} {φ φ' : AuxNs196 g R}
def aux_sym_3866 (Ψ M M' : Matrix κ κ R) : Prop := Mᵀ * Ψ = Ψ * M'
theorem aux_sym_3866.mul (a : aux_sym_3866 Ψ M M') (b : aux_sym_3866 Ψ A A') : aux_sym_3866 Ψ (M * A) (A' * M') := by
  rw [aux_sym_3866, transpose_mul, mul_assoc, a, ← mul_assoc, b, mul_assoc]
theorem aux_sym_3866.aux_sym_62 : aux_sym_3866 Ψ 1 1 := by simp [aux_sym_3866]
theorem aux_sym_3866.aux_sym_60 (a : aux_sym_3866 Ψ M M') (b : aux_sym_3866 Ψ A A') : aux_sym_3866 Ψ (M - A) (M' - A') := by rw [aux_sym_3866, transpose_sub, sub_mul, mul_sub, a, b]
theorem aux_sym_3866.pow (a : aux_sym_3866 Ψ M M') (k : ℕ) : aux_sym_3866 Ψ (M ^ k) (M' ^ k) := by
  induction k with
  | zero => exact .aux_sym_62
  | succ k ih => rw [pow_succ, pow_succ']; exact ih.mul a
theorem aux_iff_lem_1478 : aux_sym_3866 Ψ M (-M) ↔ Mᵀ * Ψ + Ψ * M = 0 := by rw [aux_sym_3866, mul_neg, eq_neg_iff_add_eq_zero]
theorem aux_sym_3866.aux_sym_3452 {Φ B B' : Matrix ι ι R} (a : aux_sym_3866 Ψ M M') (b : Bᵀ * Φ = Φ * B') : (fromBlocks M 0 0 B)ᵀ * fromBlocks Ψ 0 0 (-Φ) =
    fromBlocks Ψ 0 0 (-Φ) * fromBlocks M' 0 0 B' := by simp [fromBlocks_transpose, fromBlocks_multiply, show _ = _ from a, b]
theorem trace_eq_lem_59 (a : aux_sym_3866 (J (Fin g) R) φ φ') : aux_decl_777 φ = (φ' * φ).trace := by
  rw [aux_decl_777, mul_assoc (J (Fin g) R), a, ← mul_assoc, J_squared, neg_mul, neg_mul, one_mul, trace_neg, neg_neg]
theorem eq_of_ring_hom_lem_84 (f : R →+* R') (φ : AuxNs196 g R) : aux_decl_777 (φ.map f) = f (aux_decl_777 φ) := by
  rw [aux_decl_777, aux_decl_777, map_neg, AddMonoidHom.map_trace, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J, transpose_map]
theorem aux_eq_lem_3541 (c : R) (φ : AuxNs196 g R) : aux_decl_777 (c • φ) = c ^ 2 * aux_decl_777 φ := by simp [aux_decl_777, sq, mul_assoc]
theorem trace_eq_of_matrix_lem_6 (A : Matrix κ κ R) (B : Matrix ι ι R) : (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [trace, Fintype.sum_sum_type]
variable (Ψ E S S') in
structure AuxStruct153 : Prop where
  i : S * S' = 1
  e : S' * S = E
  a : S'ᵀ * Ψ = -(J (Fin g) R * S)
  b : Sᵀ * J (Fin g) R = -(Ψ * S')
variable (F : AuxStruct153 Ψ E S S') (F' : AuxStruct153 Ψ E' T T')
include F
theorem AuxStruct153.map (f : R →+* R') : AuxStruct153 (Ψ.map f) (E.map f) (S.map f) (S'.map f) :=
  ⟨by rw [← Matrix.map_mul, F.i, Matrix.map_one _ (map_zero f) (map_one f)], by rw [← Matrix.map_mul, F.e],
    by rw [← transpose_map, ← Matrix.map_mul, F.a, Matrix.map_neg _ (map_neg f), Matrix.map_mul, map_J],
    by rw [← transpose_map, ← map_J _ f, ← Matrix.map_mul, F.b, Matrix.map_neg _ (map_neg f), Matrix.map_mul]⟩
theorem AuxStruct153.aux_sym_73 : S * E = S := by rw [← F.e, ← Matrix.mul_assoc, F.i, Matrix.one_mul]
theorem AuxStruct153.r : E * S' = S' := by rw [← F.e, Matrix.mul_assoc, F.i, Matrix.mul_one]
theorem AuxStruct153.mul : T * M * S' * (S * A * T') = T * (M * E * A) * T' := by simp only [← F.e, Matrix.mul_assoc]
theorem AuxStruct153.aux_sym_79 : (S * M * S').trace = (M * E).trace := by rw [trace_mul_cycle, F.e, trace_mul_comm]
theorem AuxStruct153.q : S'ᵀ * (Ψ * M * E) * S' = -(J (Fin g) R * (S * M * S')) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, F.r, Matrix.mul_assoc, ← Matrix.mul_assoc, F.a, Matrix.neg_mul, Matrix.mul_assoc,
    Matrix.mul_assoc]
include F'
theorem AuxStruct153.ext : T * M * S' = T * A * S' ↔ E' * M * E = E' * A * E :=
  ⟨fun h => by simpa only [← F.e, ← F'.e, Matrix.mul_assoc] using congrArg (T' * · * S) h, fun h => by
    have := congrArg (T * · * S') h
    simp only [← Matrix.mul_assoc, F'.aux_sym_73] at this
    simpa only [Matrix.mul_assoc, F.r] using this⟩
theorem AuxStruct153.aux_decl_76 (a : aux_sym_3866 Ψ M M') : aux_sym_3866 (J (Fin g) R) (T * M * S') (S * M' * T') := by
  rw [aux_sym_3866, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, F'.b, Matrix.mul_neg, ← Matrix.mul_assoc Mᵀ, a,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.a]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
theorem AuxStruct153.aux_decl_777 (a : aux_sym_3866 Ψ M M') : aux_decl_777 (T * M * S') = (M' * E' * M * E).trace := by rw [trace_eq_lem_59 (F.aux_decl_76 F' a), F'.mul, F.aux_sym_79]
end
open scoped MatrixOrder in
theorem aux_sym_233 {Ψ w w' M M' : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : aux_sym_3866 Ψ M M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', i, e⟩ : ∃ P P' : Matrix κ κ ℝ, P * P' = 1 ∧ Ψ * w = Pᵀ * P :=
    let ⟨P, ⟨u, a⟩, b⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
    ⟨P, ↑u⁻¹, a ▸ u.mul_inv, b⟩
  have u : w * P' * (P'ᵀ * Ψ) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, ← mul_assoc Ψ, e, mul_assoc, i, mul_one, ← transpose_mul, i, transpose_one])
  have s := h'.posSemidef.conjTranspose_mul_mul_same (M * P')
  have t : ((M * P')ᴴ * (Ψ * w') * (M * P')).trace = (M' * M).trace := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, show P'ᵀ * Mᵀ * (Ψ * w') * (M * P') = P'ᵀ * (Mᵀ * Ψ) * (w' * M) * P' by
      simp only [mul_assoc], a, ← c, show P'ᵀ * (Ψ * M') * (M * w) * P' = P'ᵀ * Ψ * (M' * M) * (w * P') by simp only [mul_assoc],
      trace_mul_cycle, u, one_mul]
  refine ⟨t ▸ s.trace_nonneg, fun z => ?_⟩
  rw [← mul_one M, ← mul_eq_one_comm.1 i, ← mul_assoc, show M * P' = 0 from Matrix.ext fun k j => by_contra fun n =>
    (h'.dotProduct_mulVec_pos (x := ((M * P') · j)) fun e => n (congrFun e k)).ne' (by
      have := congrFun₂ (s.trace_eq_zero_iff.1 (t.trans z)) j j
      rwa [mul_assoc] at this), zero_mul]
theorem aux_decl_365 {Ψ w w' M M' E : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : aux_sym_3866 Ψ M M')
    (i : E * E = E) (b : aux_sym_3866 Ψ E E) (d : Commute E w) : (M' * M * E).trace ≤ (M' * M).trace := by
  have := (aux_sym_233 h h' (by rw [mul_assoc, ((Commute.one_left w).sub_left d).eq, ← mul_assoc, c, mul_assoc]) (a.mul (aux_sym_3866.aux_sym_62.aux_sym_60 b))).1
  rwa [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, (IsIdempotentElem.one_sub i).eq, ← mul_assoc, mul_sub, mul_one, trace_sub,
    sub_nonneg] at this
abbrev aux_decl_24 (A : Matrix ν μ ℚ) : Matrix ν μ ℝ := A.map (Rat.castHom ℝ)
abbrev aux_sym_7755 (A : Matrix ν μ ℤ) : Matrix ν μ ℚ := A.map (Int.castRingHom ℚ)
theorem matrix_injective_lem_21 : Function.Injective (aux_decl_24 : Matrix ν μ ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem aux_injective_lem_79 : Function.Injective (aux_sym_7755 : Matrix ν μ ℤ → _) := Matrix.map_injective Int.cast_injective
def Z (A : Matrix ν μ ℚ) : Prop := ∀ i j, A i j ∈ (⊥ : Subring ℚ)
theorem Z.ex {A : Matrix ν μ ℚ} (h : Z A) : ∃ K, aux_sym_7755 K = A := by
  choose K k using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨of K, Matrix.ext k⟩
theorem aux_sym_5578 (K : Matrix ν μ ℤ) : Z (aux_sym_7755 K) := fun _ _ => intCast_mem _ _
theorem Z.mul {A : Matrix ν ι ℚ} {B : Matrix ι μ ℚ} (a : Z A) (b : Z B) : Z (A * B) := fun i j =>
  sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem aux_sym_7014 : Z (1 : Matrix κ κ ℚ) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem Z.aux_sym_3452 {ν' μ' : Type} {A : Matrix ν μ ℚ} {B : Matrix ν' μ' ℚ} (a : Z A) (b : Z B) : Z (fromBlocks A 0 0 B) := by
  rintro (i | i) (j | j)
  exacts [a i j, zero_mem _, zero_mem _, b i j]
theorem aux_iff_lem_501 {α : Matrix ν μ ℚ} : aux_sym_9049 N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ Z ((q : ℚ) • α) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot, Matrix.smul_apply, smul_eq_mul]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem aux_lem_17863 {α : Matrix ν μ ℚ} (h : aux_sym_9049 N α) (l : N ≤ N') : aux_sym_9049 N' α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem of_matrix_lem_57 {α : Matrix ν ι ℚ} {β : Matrix ι μ ℚ} (h : aux_sym_9049 N α) (k : aux_sym_9049 N' β) : aux_sym_9049 (N * N') (α * β) :=
  let ⟨q, a, b, h⟩ := aux_iff_lem_501.1 h; let ⟨p, c, d, k⟩ := aux_iff_lem_501.1 k
  aux_iff_lem_501.2 ⟨q * p, Nat.mul_pos a c, Nat.mul_le_mul b d, by
    rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]; exact h.mul k⟩
theorem of_matrix_lem_24 {ν' μ' : Type} {α : Matrix ν μ ℚ} {β : Matrix ν' μ' ℚ} (h : aux_sym_9049 N α) (k : Z β) : aux_sym_9049 N (fromBlocks α 0 0 β) :=
  let ⟨q, a, b, h⟩ := aux_iff_lem_501.1 h
  aux_iff_lem_501.2 ⟨q, a, b, by rw [fromBlocks_smul, smul_zero, smul_zero]; exact h.aux_sym_3452 fun i j => mul_mem (natCast_mem _ q) (k i j)⟩
theorem aux_eq_zero_lem_124 {τ τ' : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (h' : τ' ∈ aux_sym_5808 g) {M : AuxNs196 g ℚ} (c : aux_decl_24 M * aux_sym_822 τ = aux_sym_822 τ' * aux_decl_24 M) :
    0 ≤ aux_decl_777 M ∧ (aux_decl_777 M = 0 → M = 0) := by
  have a : aux_sym_3866 (J (Fin g) ℝ) (aux_decl_24 M) (-(J (Fin g) ℝ * ((aux_decl_24 M)ᵀ * J (Fin g) ℝ))) := by rw [aux_sym_3866, mul_neg, ← mul_assoc, J_squared]; simp
  have := aux_sym_233 (Ψ := -J (Fin g) ℝ) (neg_mul (J (Fin g) ℝ) _ ▸ ((aux_lem_18853 g).1 τ h).2.2.1) (neg_mul (J (Fin g) ℝ) _ ▸ ((aux_lem_18853 g).1 τ' h').2.2.1) c
    (show aux_sym_3866 _ _ _ by rw [aux_sym_3866, mul_neg, neg_mul]; exact congrArg _ a)
  rw [← trace_eq_lem_59 a, eq_of_ring_hom_lem_84] at this
  exact ⟨Rat.cast_nonneg.1 this.1, fun z => matrix_injective_lem_21 ((this.2 (by rw [z, map_zero])).trans (Matrix.map_zero _ (map_zero _)).symm)⟩
theorem small {τ τ' : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (h' : τ' ∈ aux_sym_5808 g) {M A K : AuxNs196 g ℚ} {d s : ℚ} (c : aux_decl_24 M * aux_sym_822 τ = aux_sym_822 τ' * aux_decl_24 M)
    (c' : aux_decl_24 A * aux_sym_822 τ = aux_sym_822 τ' * aux_decl_24 A) (e : M - A = d • K) (k : Z K) (b : aux_decl_777 M ≤ s) (b' : aux_decl_777 A ≤ s) (l : 4 * s < d ^ 2) : M = A := by
  obtain ⟨K, rfl⟩ := k.ex
  have p := (aux_eq_zero_lem_124 h h' (M := M + A) (by rw [aux_decl_24, Matrix.map_add _ (map_add _), add_mul, mul_add, c, c'])).1
  have q := aux_eq_zero_lem_124 h h' (M := M - A) (by rw [aux_decl_24, Matrix.map_sub _ (map_sub _), sub_mul, mul_sub, c, c'])
  have r : aux_decl_777 (M - A) + aux_decl_777 (M + A) = 2 * aux_decl_777 M + 2 * aux_decl_777 A := by
    simp only [aux_decl_777, transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub]; ring
  refine sub_eq_zero.1 (q.2 (q.1.eq_of_not_lt' fun u => ?_))
  rw [e, aux_eq_lem_3541, eq_of_ring_hom_lem_84, eq_intCast] at u r
  have : (1 : ℚ) ≤ (aux_decl_777 K : ℤ) := by exact_mod_cast (Int.cast_pos.1 (pos_of_mul_pos_right u (sq_nonneg d)) : 0 < aux_decl_777 K)
  nlinarith [sq_nonneg d]
theorem aux_sym_111 {e : aux_sym_5046 m ℚ} (h : e * e = e) : ∃ (U : Matrix (Fin m) (Fin e.rank) ℚ) (V : Matrix (Fin e.rank) (Fin m) ℚ), U * V = e ∧ V * U = 1 := by
  have b := Module.finBasisOfFinrankEq ℚ (LinearMap.range e.mulVecLin) (n := e.rank) rfl
  refine ⟨LinearMap.toMatrix b (Pi.basisFun ℚ _) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℚ _) b
    e.mulVecLin.rangeRestrict, ?_, ?_⟩ <;> rw [← LinearMap.toMatrix_comp]
  · exact LinearMap.toMatrix'_toLin' e
  · rw [← LinearMap.toMatrix_id b]
    refine congrArg _ (LinearMap.ext ?_)
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (show e *ᵥ e *ᵥ x = e *ᵥ x by rw [mulVec_mulVec, h])
theorem trace_eq_lem_73 {e : aux_sym_5046 m ℚ} (h : e * e = e) : e.trace = e.rank := by
  obtain ⟨U, V, a, b⟩ := aux_sym_111 h
  rw [← congrArg trace a, trace_mul_comm, b, trace_one, Fintype.card_fin]
theorem aux_lem_368 {e ψ : aux_sym_5046 m ℚ} (h : e * e = e) (s : ψᵀ = -ψ) (d : ψ.det ≠ 0) (j : aux_sym_3866 ψ e e) : Even e.rank := by
  obtain ⟨U, V, a, b⟩ := aux_sym_111 h
  have u : V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = 1 := by
    rw [show V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = V * (ψ⁻¹ * ((U * V)ᵀ * ψ)) * U by simp only [transpose_mul, Matrix.mul_assoc], a, j,
      nonsing_inv_mul_cancel_left _ _ d.isUnit, ← congrArg (V * · * U) a, ← Matrix.mul_assoc, b, Matrix.one_mul, b]
  have := det_transpose (Uᵀ * ψ * U)
  rw [transpose_mul, transpose_mul, transpose_transpose, s, Matrix.neg_mul, Matrix.mul_neg, det_neg, ← Matrix.mul_assoc, Fintype.card_fin,
    mul_eq_right₀ (isUnit_det_of_left_inverse u).ne_zero] at this
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 this
theorem sym (h : auxDef_3028) (m : ℕ) : ∃ c : ℕ, ∀ (ψ e : aux_sym_5046 m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → aux_sym_9049 B ψ → aux_sym_9049 B ψ⁻¹ → aux_sym_9049 B e → e * e = e →
    aux_sym_3866 ψ e e → e.rank = 2 * g → ∃ S S', AuxStruct153 (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      aux_sym_9049 ((B + 2) ^ c) S ∧ aux_sym_9049 ((B + 2) ^ c) S' := (h m).imp fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have aux_sym_5336 : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have aux_sym_5555 : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose aux_sym_5336).symm
  let P : aux_sym_6975 (g + g') ≃ aux_sym_6975 g ⊕ aux_sym_6975 g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have h_step_9913 : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : AuxNs196 g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : AuxNs196 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, aux_sym_5336]
  have aux_sym_1247 : (fromBlocks σ 0 0 (1 : AuxNs196 g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : AuxNs196 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, aux_sym_5555]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (of_matrix_lem_24 aux_sym_6438 aux_sym_7014).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (of_matrix_lem_24 aux_sym_6135 aux_sym_7014).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [h_step_9913, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [h_step_9913, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) aux_sym_1247

end aux_sym_6671.aux_sym_6529.AuxNs5441
