import Proofs.MvPolynomial.MvpolyPolyMatrix230
import Proofs.Polynomial.PolyMatrixComplexDefs3
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Polynomial.PolyMatrixRingHomEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix Metric Polynomial aux_sym_6671.L
open aux_sym_6671.aux_sym_7836 (aux_sym_3395 aux_sym_10647)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701)
variable {D : AuxStruct54} {V : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} {N N' : ℕ} {α α' : aux_sym_5046 D.n ℚ}

theorem aux_eq_lem_7136 {n : ℕ} (A B : aux_sym_5046 n ℤ) : aux_sym_3395 (A * B) = aux_sym_3395 A * aux_sym_3395 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_eq_lem_11993 (α β : aux_sym_5046 D.n ℚ) : aux_sym_9701 (α * β) = aux_sym_9701 α * aux_sym_9701 β := Matrix.map_mul (f := Rat.castHom ℂ)
variable (D) in
structure aux_sym_9324 (N : ℕ) (α : aux_sym_5046 D.n ℚ) : Prop where
  hom : D.Hom D α
  det : α.det ≠ 0
  int : 0 < N ∧ ∃ A, aux_sym_3395 A = (N : ℚ) • α
theorem aux_sym_9324.mul (h : aux_sym_9324 D N α) (h' : aux_sym_9324 D N' α') : aux_sym_9324 D (N * N') (α * α') := by
  obtain ⟨a, A, e⟩ := h.int
  obtain ⟨a', A', e'⟩ := h'.int
  refine ⟨⟨aux_sym_10576.mul h.hom.1 h'.hom.1, fun y hy => ?_⟩, (det_mul _ _).trans_ne (mul_ne_zero h.det h'.det), mul_pos a a', A * A', ?_⟩
  · show aux_sym_4062 (α * α') *ᵥ y ∈ D.X
    rw [aux_eq_lem_15563, ← mulVec_mulVec]
    exact h.hom.2 _ (h'.hom.2 y hy)
  · rw [aux_eq_lem_7136, e, e', smul_mul_smul_comm, Nat.cast_mul]
theorem aux_sym_9324.aux_sym_5088 {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) : aux_sym_9324 D 1 (aux_sym_5088 γ) :=
  ⟨⟨aux_eq_lem_13218 h, fun y hy => (congrFun (aux_sym_122.aux_eq_lem_9447 γ) y).symm ▸ aux_sym_122.aux_sym_7798 h hy⟩, (isUnit_det_of_right_inverse (aux_eq_lem_10532 (R := ℚ) γ).1).ne_zero,
    one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
theorem aux_sym_9324.aux_sym_9054 (h : aux_sym_9324 D N α) : aux_sym_10647 ((aux_sym_9261 D.L ℤ).det.natAbs ^ 2 * N) α := by
  obtain ⟨a, A, e⟩ := h.int
  have aux_sym_5270 : ((aux_sym_9261 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (det_ne_zero_lem_7 (R := ℚ) D.mem)
  have aux_sym_9445 : ∀ (k : ℤ) (M : aux_sym_5046 D.n ℤ), aux_sym_3395 (k • M) = (k : ℚ) • aux_sym_3395 M := fun k M => Matrix.ext fun i j => Int.cast_mul _ _
  have u := mul_nonsing_inv α h.det.isUnit
  have aux_sym_5336 : αᵀ * aux_sym_3395 (aux_sym_9261 D.L ℤ) = aux_sym_3395 (aux_sym_9261 D.L ℤ) * α⁻¹ := by
    have : αᵀ * aux_sym_3395 (aux_sym_9261 D.L ℤ) * α = aux_sym_3395 (aux_sym_9261 D.L ℤ) := aux_sym_10576.aux_sym_9261 h.hom.1 u
    rw [← mul_one (αᵀ * _), ← u, ← mul_assoc, this]
  have aux_sym_5555 : aux_sym_3395 (aux_sym_9261 D.L ℤ).adjugate * aux_sym_3395 (aux_sym_9261 D.L ℤ) = ((aux_sym_9261 D.L ℤ).det : ℚ) • 1 := by
    rw [← aux_eq_lem_7136, adjugate_mul, aux_sym_9445]; exact congrArg _ (Matrix.map_one _ Int.cast_zero Int.cast_one)
  have aux_sym_3657 : aux_sym_3395 Aᵀ = (N : ℚ) • αᵀ := congrArg transpose e
  have c : (((aux_sym_9261 D.L ℤ).det.natAbs ^ 2 * N : ℕ) : ℚ) = (aux_sym_9261 D.L ℤ).det * ((aux_sym_9261 D.L ℤ).det * N) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, sq, mul_assoc]
  refine ⟨mul_pos (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 aux_sym_5270)) 2) a, h.det, (aux_sym_9261 D.L ℤ).det • (aux_sym_9261 D.L ℤ).det • A,
    (aux_sym_9261 D.L ℤ).det • ((aux_sym_9261 D.L ℤ).adjugate * (Aᵀ * aux_sym_9261 D.L ℤ)), ?_, ?_⟩
  · rw [aux_sym_9445, aux_sym_9445, e, c, mul_smul, mul_smul]
  · rw [aux_sym_9445, aux_eq_lem_7136, aux_eq_lem_7136, aux_sym_3657, smul_mul_assoc, aux_sym_5336, mul_smul_comm, ← mul_assoc, aux_sym_5555, smul_mul_assoc, one_mul, c, mul_smul, mul_smul,
      smul_comm (N : ℚ)]

theorem aux_decl_445 (o : D.aux_sym_5787 V y) {a : aux_sym_3583 D.n ℚ} (ha : a ∈ V) (h : α ∈ Algebra.adjoin ℚ {ad D.L ℚ a})
    (f : ∀ b, ad D.L ℚ a *ᵥ b = 0 → α *ᵥ b = b) {x : aux_sym_3583 D.n ℝ} (hx : x - y ∈ aux_sym_4713 V) : aux_sym_4062 α *ᵥ x - y ∈ aux_sym_4713 V := by
  rcases eq_or_ne a 0 with rfl | a0
  · rw [show α = 1 from ext_iff_mulVec.2 fun b => (f b (by rw [aux_eq_zero_lem_1359, zero_mulVec])).trans (one_mulVec b).symm, aux_eq_lem_4667, one_mulVec]
    exact hx
  have st : ∀ v ∈ aux_sym_4713 V, aux_sym_4062 (ad D.L ℚ a) *ᵥ v ∈ aux_sym_4713 V := fun v aux_sym_6589 => by rw [← aux_eq_lem_11692]; exact aux_lem_13239 o.2.1 _ (aux_sym_7515 ha) v aux_sym_6589
  have s0 : aux_sym_4062 (ad D.L ℚ a) *ᵥ x ∈ aux_sym_4713 V := by
    rw [← sub_add_cancel x y, mulVec_add]
    refine add_mem (st _ hx) ?_
    rw [← aux_eq_lem_11692, aux_eq_lem_10312]
    exact neg_mem (o.2.2 a ha)
  have k : ∃ c : ℚ, α *ᵥ a = c • a ∧ aux_sym_4062 α *ᵥ x - (c : ℝ) • x ∈ aux_sym_4713 V ∧ ∀ v ∈ aux_sym_4713 V, aux_sym_4062 α *ᵥ v ∈ aux_sym_4713 V := by
    clear f
    induction h using Algebra.adjoin_induction with
    | mem β m =>
      obtain rfl := Set.mem_singleton_iff.1 m
      exact ⟨0, (aux_sym_6513 a).trans (zero_smul _ _).symm, by rwa [Rat.cast_zero, zero_smul, sub_zero], st⟩
    | algebraMap r =>
      have e : ∀ v : aux_sym_3583 D.n ℝ, aux_sym_4062 (algebraMap ℚ (aux_sym_5046 D.n ℚ) r) *ᵥ v = (r : ℝ) • v := fun v => by
        rw [algebraMap_eq_diagonal, aux_sym_4062, diagonal_map Rat.cast_zero]
        exact funext fun i => mulVec_diagonal _ _ _
      exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by rw [e, sub_self]; exact zero_mem _,
        fun v aux_sym_6589 => by rw [e]; exact Submodule.smul_mem _ _ aux_sym_6589⟩
    | add β β' _ _ i i' =>
      obtain ⟨c, c1, c2, aux_sym_10146⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      have e : aux_sym_4062 (β + β') = aux_sym_4062 β + aux_sym_4062 β' := Matrix.ext fun _ _ => Rat.cast_add _ _
      refine ⟨c + d, by rw [add_mulVec, c1, d1, add_smul], ?_, fun v aux_sym_6589 => by rw [e, add_mulVec]; exact add_mem (aux_sym_10146 v aux_sym_6589) (d3 v aux_sym_6589)⟩
      rw [e, add_mulVec, Rat.cast_add, add_smul, add_sub_add_comm]
      exact add_mem c2 d2
    | mul β β' _ _ i i' =>
      obtain ⟨c, c1, c2, aux_sym_10146⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      refine ⟨d * c, by rw [← mulVec_mulVec, d1, mulVec_smul, c1, mul_smul], ?_,
        fun v aux_sym_6589 => by rw [aux_eq_lem_15563, ← mulVec_mulVec]; exact aux_sym_10146 _ (d3 v aux_sym_6589)⟩
      have := add_mem (aux_sym_10146 _ d2) (Submodule.smul_mem _ (d : ℝ) c2)
      rwa [mulVec_sub, mulVec_smul, smul_sub, sub_add_sub_cancel, mulVec_mulVec, ← aux_eq_lem_15563, smul_smul, ← Rat.cast_mul] at this
  obtain ⟨c, c1, c2, -⟩ := k
  obtain rfl : 1 = c := smul_left_injective ℚ a0 ((one_smul _ _).trans ((f a (aux_sym_6513 a)).symm.trans c1))
  rw [Rat.cast_one, one_smul] at c2
  rw [← sub_add_sub_cancel _ x]
  exact add_mem c2 hx

end aux_sym_6671.aux_sym_2639.aux_sym_4937
