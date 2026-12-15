import Proofs.MatrixLinear.CoreArithmeticNs3740Matrix582
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
open Matrix MatrixLinearNs2372
open CoreArithmeticNs3740 (matrixDef_582 AbelianHeightsNs490 IsMvpolyPolyAbsExistsPred12)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (artinGaloisDef_1040 g) κ R} {S' T' : Matrix κ (artinGaloisDef_1040 g) R} {φ φ' : AbelianHeightsNs14 g R}
def MatrixLinearNs1012 (Ψ M M' : Matrix κ κ R) : Prop := Mᵀ * Ψ = Ψ * M'
theorem MatrixLinearNs1012.mul (a : MatrixLinearNs1012 Ψ M M') (b : MatrixLinearNs1012 Ψ A A') : MatrixLinearNs1012 Ψ (M * A) (A' * M') := by
  rw [MatrixLinearNs1012, transpose_mul, mul_assoc, a, ← mul_assoc, b, mul_assoc]
theorem MatrixLinearNs1012.mvpoly_poly_eq_lem : MatrixLinearNs1012 Ψ 1 1 := by simp [MatrixLinearNs1012]
theorem MatrixLinearNs1012.core_arithmetic_prop_lem_12 (a : MatrixLinearNs1012 Ψ M M') (b : MatrixLinearNs1012 Ψ A A') : MatrixLinearNs1012 Ψ (M - A) (M' - A') := by rw [MatrixLinearNs1012, transpose_sub, sub_mul, mul_sub, a, b]
theorem MatrixLinearNs1012.pow (a : MatrixLinearNs1012 Ψ M M') (k : ℕ) : MatrixLinearNs1012 Ψ (M ^ k) (M' ^ k) := by
  induction k with
  | zero => exact .mvpoly_poly_eq_lem
  | succ k ih => rw [pow_succ, pow_succ']; exact ih.mul a
theorem matrix_iff_lem_128 : MatrixLinearNs1012 Ψ M (-M) ↔ Mᵀ * Ψ + Ψ * M = 0 := by rw [MatrixLinearNs1012, mul_neg, eq_neg_iff_add_eq_zero]
theorem MatrixLinearNs1012.matrixLinearDef_486 {Φ B B' : Matrix ι ι R} (a : MatrixLinearNs1012 Ψ M M') (b : Bᵀ * Φ = Φ * B') : (fromBlocks M 0 0 B)ᵀ * fromBlocks Ψ 0 0 (-Φ) =
    fromBlocks Ψ 0 0 (-Φ) * fromBlocks M' 0 0 B' := by simp [fromBlocks_transpose, fromBlocks_multiply, show _ = _ from a, b]
theorem matrix_linear_eq_lem_9482 (a : MatrixLinearNs1012 (J (Fin g) R) φ φ') : matrixDef_582 φ = (φ' * φ).trace := by
  rw [matrixDef_582, mul_assoc (J (Fin g) R), a, ← mul_assoc, J_squared, neg_mul, neg_mul, one_mul, trace_neg, neg_neg]
theorem matrix_eq_lem_490 (f : R →+* R') (φ : AbelianHeightsNs14 g R) : matrixDef_582 (φ.map f) = f (matrixDef_582 φ) := by
  rw [matrixDef_582, matrixDef_582, map_neg, AddMonoidHom.map_trace, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J, transpose_map]
theorem matrix_eq_lem_666 (c : R) (φ : AbelianHeightsNs14 g R) : matrixDef_582 (c • φ) = c ^ 2 * matrixDef_582 φ := by simp [matrixDef_582, sq, mul_assoc]
theorem matrix_linear_eq_of_matrix_lem_322 (A : Matrix κ κ R) (B : Matrix ι ι R) : (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [trace, Fintype.sum_sum_type]
variable (Ψ E S S') in
structure ArtinGaloisNs1316 : Prop where
  i : S * S' = 1
  e : S' * S = E
  a : S'ᵀ * Ψ = -(J (Fin g) R * S)
  b : Sᵀ * J (Fin g) R = -(Ψ * S')
variable (F : ArtinGaloisNs1316 Ψ E S S') (F' : ArtinGaloisNs1316 Ψ E' T T')
include F
theorem ArtinGaloisNs1316.map (f : R →+* R') : ArtinGaloisNs1316 (Ψ.map f) (E.map f) (S.map f) (S'.map f) :=
  ⟨by rw [← Matrix.map_mul, F.i, Matrix.map_one _ (map_zero f) (map_one f)], by rw [← Matrix.map_mul, F.e],
    by rw [← transpose_map, ← Matrix.map_mul, F.a, Matrix.map_neg _ (map_neg f), Matrix.map_mul, map_J],
    by rw [← transpose_map, ← map_J _ f, ← Matrix.map_mul, F.b, Matrix.map_neg _ (map_neg f), Matrix.map_mul]⟩
theorem ArtinGaloisNs1316.core_arithmetic_mem_lem_6 : S * E = S := by rw [← F.e, ← Matrix.mul_assoc, F.i, Matrix.one_mul]
theorem ArtinGaloisNs1316.r : E * S' = S' := by rw [← F.e, Matrix.mul_assoc, F.i, Matrix.mul_one]
theorem ArtinGaloisNs1316.mul : T * M * S' * (S * A * T') = T * (M * E * A) * T' := by simp only [← F.e, Matrix.mul_assoc]
theorem ArtinGaloisNs1316.mvpoly_poly_eq_lem_4 : (S * M * S').trace = (M * E).trace := by rw [trace_mul_cycle, F.e, trace_mul_comm]
theorem ArtinGaloisNs1316.q : S'ᵀ * (Ψ * M * E) * S' = -(J (Fin g) R * (S * M * S')) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, F.r, Matrix.mul_assoc, ← Matrix.mul_assoc, F.a, Matrix.neg_mul, Matrix.mul_assoc,
    Matrix.mul_assoc]
include F'
theorem ArtinGaloisNs1316.ext : T * M * S' = T * A * S' ↔ E' * M * E = E' * A * E :=
  ⟨fun h => by simpa only [← F.e, ← F'.e, Matrix.mul_assoc] using congrArg (T' * · * S) h, fun h => by
    have := congrArg (T * · * S') h
    simp only [← Matrix.mul_assoc, F'.core_arithmetic_mem_lem_6] at this
    simpa only [Matrix.mul_assoc, F.r] using this⟩
theorem ArtinGaloisNs1316.matrix_linear_eventually_lem_2 (a : MatrixLinearNs1012 Ψ M M') : MatrixLinearNs1012 (J (Fin g) R) (T * M * S') (S * M' * T') := by
  rw [MatrixLinearNs1012, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, F'.b, Matrix.mul_neg, ← Matrix.mul_assoc Mᵀ, a,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.a]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
theorem ArtinGaloisNs1316.matrixDef_582 (a : MatrixLinearNs1012 Ψ M M') : matrixDef_582 (T * M * S') = (M' * E' * M * E).trace := by rw [matrix_linear_eq_lem_9482 (F.matrix_linear_eventually_lem_2 F' a), F'.mul, F.mvpoly_poly_eq_lem_4]
end
open scoped MatrixOrder in
theorem nat_deg_exists_lem_2 {Ψ w w' M M' : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : MatrixLinearNs1012 Ψ M M') :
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
theorem poly_tot_deg_mem_of_mvpoly_lem {Ψ w w' M M' E : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : MatrixLinearNs1012 Ψ M M')
    (i : E * E = E) (b : MatrixLinearNs1012 Ψ E E) (d : Commute E w) : (M' * M * E).trace ≤ (M' * M).trace := by
  have := (nat_deg_exists_lem_2 h h' (by rw [mul_assoc, ((Commute.one_left w).sub_left d).eq, ← mul_assoc, c, mul_assoc]) (a.mul (MatrixLinearNs1012.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 b))).1
  rwa [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, (IsIdempotentElem.one_sub i).eq, ← mul_assoc, mul_sub, mul_one, trace_sub,
    sub_nonneg] at this
abbrev sumDef (A : Matrix ν μ ℚ) : Matrix ν μ ℝ := A.map (Rat.castHom ℝ)
abbrev submoduleDef_248 (A : Matrix ν μ ℤ) : Matrix ν μ ℚ := A.map (Int.castRingHom ℚ)
theorem matrix_inj_eq_lem_30 : Function.Injective (sumDef : Matrix ν μ ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem matrix_inj_eq_lem_4 : Function.Injective (submoduleDef_248 : Matrix ν μ ℤ → _) := Matrix.map_injective Int.cast_injective
def Z (A : Matrix ν μ ℚ) : Prop := ∀ i j, A i j ∈ (⊥ : Subring ℚ)
theorem Z.ex {A : Matrix ν μ ℚ} (h : Z A) : ∃ K, submoduleDef_248 K = A := by
  choose K k using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨of K, Matrix.ext k⟩
theorem submoduleDef_176 (K : Matrix ν μ ℤ) : Z (submoduleDef_248 K) := fun _ _ => intCast_mem _ _
theorem Z.mul {A : Matrix ν ι ℚ} {B : Matrix ι μ ℚ} (a : Z A) (b : Z B) : Z (A * B) := fun i j =>
  sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem matrix_linear_mem_lem_1776 : Z (1 : Matrix κ κ ℚ) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem Z.matrixLinearDef_486 {ν' μ' : Type} {A : Matrix ν μ ℚ} {B : Matrix ν' μ' ℚ} (a : Z A) (b : Z B) : Z (fromBlocks A 0 0 B) := by
  rintro (i | i) (j | j)
  exacts [a i j, zero_mem _, zero_mem _, b i j]
theorem val_iff_lem_124 {α : Matrix ν μ ℚ} : AbelianHeightsNs490 N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ Z ((q : ℚ) • α) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot, Matrix.smul_apply, smul_eq_mul]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem tensor_liouville_le_lem_152 {α : Matrix ν μ ℚ} (h : AbelianHeightsNs490 N α) (l : N ≤ N') : AbelianHeightsNs490 N' α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem matrix_eq_lem_466 {α : Matrix ν ι ℚ} {β : Matrix ι μ ℚ} (h : AbelianHeightsNs490 N α) (k : AbelianHeightsNs490 N' β) : AbelianHeightsNs490 (N * N') (α * β) :=
  let ⟨q, a, b, h⟩ := val_iff_lem_124.1 h; let ⟨p, c, d, k⟩ := val_iff_lem_124.1 k
  val_iff_lem_124.2 ⟨q * p, Nat.mul_pos a c, Nat.mul_le_mul b d, by
    rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]; exact h.mul k⟩
theorem matrix_linear_eq_of_matrix_lem_100 {ν' μ' : Type} {α : Matrix ν μ ℚ} {β : Matrix ν' μ' ℚ} (h : AbelianHeightsNs490 N α) (k : Z β) : AbelianHeightsNs490 N (fromBlocks α 0 0 β) :=
  let ⟨q, a, b, h⟩ := val_iff_lem_124.1 h
  val_iff_lem_124.2 ⟨q, a, b, by rw [fromBlocks_smul, smul_zero, smul_zero]; exact h.matrixLinearDef_486 fun i j => mul_mem (natCast_mem _ q) (k i j)⟩
theorem matrix_linear_eq_zero_lem_58 {τ τ' : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (h' : τ' ∈ absDef_314 g) {M : AbelianHeightsNs14 g ℚ} (c : sumDef M * artinGaloisDef_132 τ = artinGaloisDef_132 τ' * sumDef M) :
    0 ≤ matrixDef_582 M ∧ (matrixDef_582 M = 0 → M = 0) := by
  have a : MatrixLinearNs1012 (J (Fin g) ℝ) (sumDef M) (-(J (Fin g) ℝ * ((sumDef M)ᵀ * J (Fin g) ℝ))) := by rw [MatrixLinearNs1012, mul_neg, ← mul_assoc, J_squared]; simp
  have := nat_deg_exists_lem_2 (Ψ := -J (Fin g) ℝ) (neg_mul (J (Fin g) ℝ) _ ▸ ((matrix_linear_eq_lem_7998 g).1 τ h).2.2.1) (neg_mul (J (Fin g) ℝ) _ ▸ ((matrix_linear_eq_lem_7998 g).1 τ' h').2.2.1) c
    (show MatrixLinearNs1012 _ _ _ by rw [MatrixLinearNs1012, mul_neg, neg_mul]; exact congrArg _ a)
  rw [← matrix_linear_eq_lem_9482 a, matrix_eq_lem_490] at this
  exact ⟨Rat.cast_nonneg.1 this.1, fun z => matrix_inj_eq_lem_30 ((this.2 (by rw [z, map_zero])).trans (Matrix.map_zero _ (map_zero _)).symm)⟩
theorem small {τ τ' : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (h' : τ' ∈ absDef_314 g) {M A K : AbelianHeightsNs14 g ℚ} {d s : ℚ} (c : sumDef M * artinGaloisDef_132 τ = artinGaloisDef_132 τ' * sumDef M)
    (c' : sumDef A * artinGaloisDef_132 τ = artinGaloisDef_132 τ' * sumDef A) (e : M - A = d • K) (k : Z K) (b : matrixDef_582 M ≤ s) (b' : matrixDef_582 A ≤ s) (l : 4 * s < d ^ 2) : M = A := by
  obtain ⟨K, rfl⟩ := k.ex
  have p := (matrix_linear_eq_zero_lem_58 h h' (M := M + A) (by rw [sumDef, Matrix.map_add _ (map_add _), add_mul, mul_add, c, c'])).1
  have q := matrix_linear_eq_zero_lem_58 h h' (M := M - A) (by rw [sumDef, Matrix.map_sub _ (map_sub _), sub_mul, mul_sub, c, c'])
  have r : matrixDef_582 (M - A) + matrixDef_582 (M + A) = 2 * matrixDef_582 M + 2 * matrixDef_582 A := by
    simp only [matrixDef_582, transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub]; ring
  refine sub_eq_zero.1 (q.2 (q.1.eq_of_not_lt' fun u => ?_))
  rw [e, matrix_eq_lem_666, matrix_eq_lem_490, eq_intCast] at u r
  have : (1 : ℚ) ≤ (matrixDef_582 K : ℤ) := by exact_mod_cast (Int.cast_pos.1 (pos_of_mul_pos_right u (sq_nonneg d)) : 0 < matrixDef_582 K)
  nlinarith [sq_nonneg d]
theorem computable_abs_exists_lem {e : CoreArithmeticNs1920 m ℚ} (h : e * e = e) : ∃ (U : Matrix (Fin m) (Fin e.rank) ℚ) (V : Matrix (Fin e.rank) (Fin m) ℚ), U * V = e ∧ V * U = 1 := by
  have b := Module.finBasisOfFinrankEq ℚ (LinearMap.range e.mulVecLin) (n := e.rank) rfl
  refine ⟨LinearMap.toMatrix b (Pi.basisFun ℚ _) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℚ _) b
    e.mulVecLin.rangeRestrict, ?_, ?_⟩ <;> rw [← LinearMap.toMatrix_comp]
  · exact LinearMap.toMatrix'_toLin' e
  · rw [← LinearMap.toMatrix_id b]
    refine congrArg _ (LinearMap.ext ?_)
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (show e *ᵥ e *ᵥ x = e *ᵥ x by rw [mulVec_mulVec, h])
theorem matrix_linear_eq_lem_11092 {e : CoreArithmeticNs1920 m ℚ} (h : e * e = e) : e.trace = e.rank := by
  obtain ⟨U, V, a, b⟩ := computable_abs_exists_lem h
  rw [← congrArg trace a, trace_mul_comm, b, trace_one, Fintype.card_fin]
theorem witt_subspace_eq_lem_30 {e ψ : CoreArithmeticNs1920 m ℚ} (h : e * e = e) (s : ψᵀ = -ψ) (d : ψ.det ≠ 0) (j : MatrixLinearNs1012 ψ e e) : Even e.rank := by
  obtain ⟨U, V, a, b⟩ := computable_abs_exists_lem h
  have u : V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = 1 := by
    rw [show V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = V * (ψ⁻¹ * ((U * V)ᵀ * ψ)) * U by simp only [transpose_mul, Matrix.mul_assoc], a, j,
      nonsing_inv_mul_cancel_left _ _ d.isUnit, ← congrArg (V * · * U) a, ← Matrix.mul_assoc, b, Matrix.one_mul, b]
  have := det_transpose (Uᵀ * ψ * U)
  rw [transpose_mul, transpose_mul, transpose_transpose, s, Matrix.neg_mul, Matrix.mul_neg, det_neg, ← Matrix.mul_assoc, Fintype.card_fin,
    mul_eq_right₀ (isUnit_det_of_left_inverse u).ne_zero] at this
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 this
theorem sym (h : IsMvpolyPolyAbsExistsPred12) (m : ℕ) : ∃ c : ℕ, ∀ (ψ e : CoreArithmeticNs1920 m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → AbelianHeightsNs490 B ψ → AbelianHeightsNs490 B ψ⁻¹ → AbelianHeightsNs490 B e → e * e = e →
    MatrixLinearNs1012 ψ e e → e.rank = 2 * g → ∃ S S', ArtinGaloisNs1316 (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      AbelianHeightsNs490 ((B + 2) ^ c) S ∧ AbelianHeightsNs490 ((B + 2) ^ c) S' := (h m).imp fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have linear_recurrence_eq_lem_486 : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have linear_recurrence_eq_lem_500 : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose linear_recurrence_eq_lem_486).symm
  let P : artinGaloisDef_1040 (g + g') ≃ artinGaloisDef_1040 g ⊕ artinGaloisDef_1040 g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have h_step_hyp_11276 : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : AbelianHeightsNs14 g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : AbelianHeightsNs14 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, linear_recurrence_eq_lem_486]
  have sqrtNormIntegralDef : (fromBlocks σ 0 0 (1 : AbelianHeightsNs14 g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : AbelianHeightsNs14 g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, linear_recurrence_eq_lem_500]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (matrix_linear_eq_of_matrix_lem_100 polynomial_rings_le_lem_1128 matrix_linear_mem_lem_1776).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (matrix_linear_eq_of_matrix_lem_100 polynomial_rings_le_lem_1056 matrix_linear_mem_lem_1776).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [h_step_hyp_11276, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [h_step_hyp_11276, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) sqrtNormIntegralDef

end PureShimura.MatrixLinearNs1676.CoreArithmeticNs3178
