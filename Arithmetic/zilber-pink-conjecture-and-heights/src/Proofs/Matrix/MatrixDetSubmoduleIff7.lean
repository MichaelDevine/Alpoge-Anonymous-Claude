import Proofs.MvPolynomial.MvpolyMatrixFinrank21
import Proofs.Matrix.MatrixDetLinearMapEq19
import Proofs.Matrix.MatrixTraceSubmodule6
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_7990
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467 aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458)

section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
theorem aux_iff_lem_1642 : matrixDef_334 N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ i j, (q : ℚ) * α i j ∈ (⊥ : Subring ℚ) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem aux_lem_9774 (h : matrixDef_334 N α) (l : N ≤ M) : matrixDef_334 M α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem aux_lem_296 (h : matrixDef_334 N α) (k : matrixDef_334 M β) : matrixDef_334 (N * M) (α * β) := by
  obtain ⟨q, q0, aux_sym_1323, h⟩ := aux_iff_lem_1642.1 h
  obtain ⟨p, p0, p1, k⟩ := aux_iff_lem_1642.1 k
  refine aux_iff_lem_1642.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul aux_sym_1323 p1, fun i j => ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun l _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact mul_mem (h i l) (k l j)
theorem aux_lem_2670 (h : matrixDef_334 N α) (k : matrixDef_334 M α') : matrixDef_334 (N * M) (α + α') := by
  obtain ⟨q, q0, aux_sym_1323, h⟩ := aux_iff_lem_1642.1 h
  obtain ⟨p, p0, p1, k⟩ := aux_iff_lem_1642.1 k
  refine aux_iff_lem_1642.2 ⟨q * p, Nat.mul_pos q0 p0, Nat.mul_le_mul aux_sym_1323 p1, fun i j => ?_⟩
  convert add_mem (mul_mem (natCast_mem _ p) (h i j)) (mul_mem (natCast_mem _ q) (k i j)) using 1
  rw [Matrix.add_apply]; push_cast; ring
theorem aux_lem_11501 (A : Matrix (Fin a) (Fin b) ℤ) : matrixDef_334 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨1, one_pos, le_rfl, fun _ _ => by simp⟩
theorem aux_lem_1240 (h : matrixDef_334 N α) : matrixDef_334 N αᵀ := h.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩
theorem aux_le_lem_5732 (h : matrixDef_334 N α) : ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∀ x, ∃ y, aux_sym_7755 y = (q : ℚ) • α *ᵥ aux_sym_7755 x := by
  obtain ⟨q, q0, aux_sym_1323, h⟩ := aux_iff_lem_1642.1 h
  choose A hA using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨q, q0, aux_sym_1323, fun x => ⟨of A *ᵥ x, funext fun i => by simp [aux_sym_7755, mulVec, dotProduct, hA, Finset.mul_sum, mul_assoc]⟩⟩
theorem aux_le_lem_10351 (K X : ℕ) : K ≤ (X + 2) ^ K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)
end
variable {D₀ D : AuxStruct54} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem aux_sym_119 {ω : aux_sym_5046 D.n ℚ} (h : ω ∈ auxDef_2239 D) : aux_sym_9224 D ω := fun z => (h z).symm
theorem aux_sym_5119 (D : AuxStruct54) : aux_sym_9261 D.L ℚ = (aux_sym_9261 D.L ℤ).map (Int.cast : ℤ → ℚ) := rfl
theorem gen (b : aux_sym_8415 D₀ D ι N X) {P : aux_sym_5898 D.n} (h : ∀ ω ∈ auxDef_2239 D, ∀ x, ω *ᵥ ι *ᵥ x ∈ P) (v : aux_sym_3583 D.n ℚ) : v ∈ P :=
  (b.2.2.2.2.2.trans (Submodule.span_le.2 (by rintro _ ⟨ω, x, w, rfl⟩; exact h ω w x))) trivial
theorem aux_lem_361 (b : aux_sym_8415 D₀ D ι N X) {s t : aux_sym_5046 D.n ℚ} (hs : ∀ ω ∈ auxDef_2239 D, ω * s = s * ω) (ht : ∀ ω ∈ auxDef_2239 D, ω * t = t * ω)
    (e : s * ι = t * ι) : s = t := mulVec_injective (funext (gen b (P := LinearMap.eqLocus s.mulVecLin t.mulVecLin) fun ω w x => by
  change s *ᵥ _ = t *ᵥ _
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← hs ω w, ← ht ω w]
  rw [Matrix.mul_assoc, e, Matrix.mul_assoc]))
theorem ext (s₀ : auxDef_194 D₀) {s : aux_sym_5046 D₀.n ℚ} (h : ∀ ω ∈ auxDef_2239 D₀, ω * s = s * ω) : ∃ c : ℕ, ∀ D ι N X, aux_sym_8415 D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ auxDef_2239 D, ω * t = t * ω) ∧ matrixDef_334 ((N + 2) ^ c) t := by
  let R := Algebra.adjoin ℚ (Set.range fun x => toLinAlgEquiv' (ad D₀.L ℚ x))
  haveI : Nontrivial (aux_sym_3583 D₀.n ℚ) := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 s₀.1
    haveI : Nonempty (Fin D₀.n) := ⟨i⟩
    infer_instance
  haveI : IsSimpleModule R (aux_sym_3583 D₀.n ℚ) := 
    { eq_bot_or_eq_top := fun U => Or.imp (Submodule.restrictScalars_eq_bot_iff _ _ _).1
        (Submodule.restrictScalars_eq_top_iff _ _ _).1
        (s₀.2 (U.restrictScalars ℚ) fun x y m => U.smul_mem (⟨_, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : R) m) }
  obtain ⟨⟨r, hr⟩, e⟩ := jacobson_density (R := R) ⟨s.mulVecLin.toAddHom, fun φ v => by
    have k : ∀ v, LinearMap.toMatrix' (φ.restrictScalars ℚ) *ᵥ v = φ v := fun v => LinearMap.toMatrix'_mulVec _ v
    have := h (LinearMap.toMatrix' (φ.restrictScalars ℚ)) fun z => mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, k, k]
      exact φ.map_smul (⟨_, Algebra.subset_adjoin ⟨z, rfl⟩⟩ : R) v)
    change s *ᵥ φ v = φ (s *ᵥ v)
    rw [← k, ← k, mulVec_mulVec, mulVec_mulVec, this]⟩ (Finset.univ.image fun i => Pi.single i 1)
  obtain rfl : s = toLinAlgEquiv'.symm r := Matrix.ext fun i j => by
    have := congrFun (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
    change (s *ᵥ _) i = r _ i at this
    rw [mulVec_single_one] at this
    refine this.trans (congrFun (congrArg r (funext fun k => by simp [Pi.single_apply])) i)
  clear e h
  induction hr using Algebra.adjoin_induction with
  | mem r m =>
    obtain ⟨x, rfl⟩ := m
    refine ⟨1 + ∏ k, (x k).den, fun D ι N X b => ⟨ad D.L ℚ (ι *ᵥ x), by rw [AlgEquiv.symm_apply_apply, b.2.2.1], fun ω w => w _, ?_⟩⟩
    obtain ⟨q, q0, aux_sym_1323, k⟩ := aux_iff_lem_1642.1 (aux_lem_296 b.1 (β := of fun k (_ : Fin 1) => x k)
      ⟨_, Finset.prod_pos fun k _ => (x k).pos, le_rfl, fun i _ => Finset.dvd_prod_of_mem (fun k => (x k).den) (Finset.mem_univ i)⟩)
    refine aux_iff_lem_1642.2 ⟨q, q0, aux_sym_1323.trans (by rw [pow_add, pow_one]; exact Nat.mul_le_mul (by omega) (aux_le_lem_10351 _ _)), fun i j => ?_⟩
    rw [ad, Matrix.sum_apply, Finset.mul_sum]
    exact sum_mem fun l _ => by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; exact mul_mem (k l 0) (intCast_mem _ _)
  | algebraMap q => exact ⟨q.den, fun D ι N X b => ⟨q • 1, by simp [Algebra.algebraMap_eq_smul_one], fun ω _ => by simp,
      q.den, q.pos, aux_le_lem_10351 _ _, fun i j => by rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp⟩⟩
  | add r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, aux_sym_838⟩, t', aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := p D ι N X b, q D ι N X b
    exact ⟨t + t', by rw [map_add, Matrix.add_mul, Matrix.mul_add, p1, aux_sym_1323], fun ω w => by rw [mul_add, add_mul, p2 ω w, aux_sym_1492 ω w],
      pow_add (N + 2) c d ▸ aux_lem_2670 aux_sym_838 aux_sym_4257⟩
  | mul r r' _ _ p q =>
    obtain ⟨⟨c, p⟩, d, q⟩ := p, q
    refine ⟨c + d, fun D ι N X b => ?_⟩
    obtain ⟨⟨t, p1, p2, aux_sym_838⟩, t', aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := p D ι N X b, q D ι N X b
    exact ⟨t * t', by rw [map_mul, Matrix.mul_assoc, aux_sym_1323, ← Matrix.mul_assoc, p1, Matrix.mul_assoc],
      fun ω w => by rw [← mul_assoc, p2 ω w, mul_assoc, aux_sym_1492 ω w, mul_assoc], pow_add (N + 2) c d ▸ aux_lem_296 aux_sym_838 aux_sym_4257⟩
theorem aux_lem_10058 : auxDef_11780 := fun D₀ D ι N X t₀ s₀ _ b h => by
  choose c hc using fun i => ext s₀ (h i)
  choose t h1 h2 _ using fun i => hc i D ι N X b
  exact ⟨t, fun i => ⟨h1 i, h2 i⟩⟩
theorem aux_eq_lem_13612 (s₀ : auxDef_194 D₀) (b : aux_sym_8415 D₀ D ι N X) {h_step_36316 : aux_sym_5046 D₀.n ℚ} (h : h_step_36316 ∈ auxDef_2239 D₀) : ∃ ω ∈ auxDef_2239 D, ι * h_step_36316 = ω * ι := by
  obtain ⟨c, k⟩ := ext s₀ fun ω w => (aux_sym_119 w).aux_lem_290 (aux_sym_119 h)
  obtain ⟨t, h1, h2, -⟩ := k D ι N X b
  refine ⟨t, gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ t ∘ₗ aux_sym_5248 D.L ℚ) (LinearMap.mulRight ℚ t ∘ₗ aux_sym_5248 D.L ℚ))
    fun ω w x => ?_, h1.symm⟩
  change t * ad D.L ℚ _ = ad D.L ℚ _ * t
  rw [(aux_sym_119 w).ad, ← mul_assoc, ← h2 ω w, mul_assoc, mul_assoc]
  refine congrArg _ (aux_lem_361 b (fun ω w => by rw [← mul_assoc, h2 ω w, mul_assoc, w, mul_assoc])
    (fun ω w => by rw [← mul_assoc, w, mul_assoc, h2 ω w, mul_assoc]) ?_)
  rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, b.2.2.1]
theorem aux_sym_303 {α : aux_sym_5046 D.n ℚ} : α.rank = D.n ↔ IsUnit α := ⟨fun e => mulVec_surjective_iff_isUnit.1
  (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range α.mulVecLin)
    (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit α u).trans (Fintype.card_fin _)⟩
theorem aux_lem_28435 {α β : aux_sym_5046 D.n ℚ} (a : D.AuxNs199 D α) (b : D.AuxNs199 D β) : D.AuxNs199 D (α * β) :=
  ⟨aux_sym_303.2 ((aux_sym_303.1 a.1).mul (aux_sym_303.1 b.1)), rfl, aux_sym_10576.mul a.2.2.1 b.2.2.1, fun y h =>
    ((congrArg (· *ᵥ y) (aux_eq_lem_15563 α β)).trans (mulVec_mulVec y _ _).symm).symm ▸ a.2.2.2 _ (b.2.2.2 y h)⟩
theorem aux_decl_695 {α : aux_sym_5046 D.n ℚ} (a : D.AuxNs199 D α) : α * α⁻¹ = 1 := mul_nonsing_inv α ((isUnit_iff_isUnit_det α).1 (aux_sym_303.1 a.1))
theorem aux_lem_153 {α : aux_sym_5046 D.n ℚ} (a : D.AuxNs199 D α) : Is D.L D.L (aux_sym_4062 α) (aux_sym_4062 α⁻¹) := ⟨by rw [← aux_eq_lem_15563, aux_decl_695 a, aux_eq_lem_4667], aux_eq_lem_6556 a.2.2⟩
theorem aux_lem_29732 {α : aux_sym_5046 D.n ℚ} (a : D.AuxNs199 D α) : D.AuxNs199 D α⁻¹ := ⟨aux_sym_303.2 (isUnit_nonsing_inv_iff.2 (aux_sym_303.1 a.1)), rfl,
  aux_sym_10576.aux_decl_130 a.2.2.1 (aux_decl_695 a), fun y h => by
    obtain ⟨x, m, rfl⟩ := (matrix_subset_lem a).2 h
    exact ((aux_lem_153 a).aux_sym_73 x).symm ▸ m⟩
theorem of_det_lem_2 {α : aux_sym_5046 D.n ℚ} (a : D.AuxNs199 D α) (k : |(aux_sym_9261 D.L ℤ).det| ≤ X) (h : matrixDef_334 N α) : matrixDef_334 (X * N) α⁻¹ := by
  have u := det_ne_zero_lem_7 (R := ℚ) D.mem
  have e : (aux_sym_9261 D.L ℚ).det = ((aux_sym_9261 D.L ℤ).det : ℤ) := ((Int.castRingHom ℚ).map_det _).symm
  have : matrixDef_334 X (aux_sym_9261 D.L ℚ)⁻¹ := aux_iff_lem_1642.2 ⟨(aux_sym_9261 D.L ℤ).det.natAbs, Int.natAbs_pos.2 fun z => u (by rw [e, z, Int.cast_zero]),
    by rwa [← Int.ofNat_le, Int.natCast_natAbs], fun i j => by
      have aux_sym_7167 : adjugate (aux_sym_9261 D.L ℚ) i j = ((adjugate (aux_sym_9261 D.L ℤ) i j : ℤ) : ℚ) :=
        (congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate (aux_sym_9261 D.L ℤ)) i) j).symm
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← mul_assoc, aux_sym_7167, Nat.cast_natAbs, Int.cast_abs, ← e]
      refine mul_mem ?_ (intCast_mem _ _)
      rcases abs_choice (aux_sym_9261 D.L ℚ).det with c | c <;> simp [c, u]⟩
  rw [inv_eq_left_inv (show (aux_sym_9261 D.L ℚ)⁻¹ * αᵀ * aux_sym_9261 D.L ℚ * α = 1 by
    rw [mul_assoc, mul_assoc, ← mul_assoc αᵀ, aux_sym_10576.aux_sym_9261 a.2.2.1 (aux_decl_695 a), nonsing_inv_mul _ u.isUnit])]
  exact mul_one (X * N) ▸ aux_lem_296 (aux_lem_296 this (aux_lem_1240 h)) (aux_lem_11501 (aux_sym_9261 D.L ℤ))
theorem aux_eq_lem_3820 {n : ℕ} (c : ℚ) (x : aux_sym_3583 n ℚ) : aux_sym_8218 (c • x) = (c : ℝ) • aux_sym_8218 x := funext fun _ => Rat.cast_mul _ _
theorem aux_le_lem_9115 {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) (v : aux_sym_3583 D.n ℝ) : 0 ≤ aux_sym_8639 D y v := (aux_lem_13689 (aux_sym_10142 h)).posSemidef.dotProduct_mulVec_nonneg v
theorem aux_lem_18024 {T T' : ℕ} {y : aux_sym_3583 D.n ℝ} (h : AuxNs5263 D T y) (l : T ≤ T') : AuxNs5263 D T' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (aux_le_lem_9115 h.1 _))⟩
theorem aux_lem_29261 {T T' : ℕ} {y : aux_sym_3583 D.n ℝ} (h : aux_sym_5458 D T y) (l : T ≤ T') : aux_sym_5458 D T' y :=
  ⟨aux_lem_18024 h.1 l, h.2.1, h.2.2.imp fun _ k => ⟨k.1.trans l, k.2⟩⟩
theorem aux_lem_19203 {α : aux_sym_5046 D.n ℚ} {T : ℕ} {y : aux_sym_3583 D.n ℝ} (a : D.AuxNs199 D α) (k : matrixDef_334 N α⁻¹) (h : AuxNs5263 D T y) :
    AuxNs5263 D (T * N ^ 2) (aux_sym_816 α y) := by
  obtain ⟨q, q0, aux_sym_1323, k⟩ := aux_le_lem_5732 k
  refine aux_lem_18024 ⟨a.2.2.2 y h.1, fun x n => ?_⟩ (Nat.mul_le_mul_left T (Nat.pow_le_pow_left aux_sym_1323 2))
  obtain ⟨z, e⟩ := k x
  have e' : α *ᵥ aux_sym_7755 z = (q : ℚ) • aux_sym_7755 x := by rw [e, mulVec_smul, mulVec_mulVec, aux_decl_695 a, one_mulVec]
  have := h.2 z fun o => n (funext fun i => by simpa [o, aux_sym_7755, q0.ne', mulVec, dotProduct] using congrFun e' i)
  change 1 ≤ T * aux_sym_8639 D y _ at this
  rw [← (aux_lem_153 a).aux_sym_8639 (m' := D.mem), eq_of_matrix_lem_481, e', aux_eq_lem_3820] at this
  refine this.trans_eq ?_
  simp only [aux_sym_8639, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [pow_two, mul_assoc, mul_assoc]
  rfl
theorem aux_lem_21359 {α : aux_sym_5046 D.n ℚ} {T M : ℕ} {y : aux_sym_3583 D.n ℝ} (a : D.AuxNs199 D α) (k' : matrixDef_334 M α) (k : matrixDef_334 N α⁻¹) (h : aux_sym_5458 D T y) :
    aux_sym_5458 D (T * N ^ 2 * M) (aux_sym_816 α y) := by
  obtain ⟨h1, h2, T', l, U, u1, aux_sym_8753, aux_sym_10939, u4⟩ := h
  obtain ⟨p, p0, p1, k'⟩ := aux_le_lem_5732 k'
  obtain ⟨-, -, m1, aux_sym_1112, -⟩ := aux_lem_25332 D D α _ y a (aux_lem_4423 (aux_lem_32166 h1.1))
  have n := (aux_lem_25332 D D α U y a (aux_lem_4423 u1)).1
  refine ⟨aux_lem_18024 (aux_lem_19203 a k h1) (Nat.le_mul_of_pos_right _ (by omega)), (congrArg (D.aux_sym_5355 · _) aux_sym_1112).trans (m1.trans h2), ?_⟩
  obtain ⟨q, q0, aux_sym_1323, k⟩ := aux_le_lem_5732 k
  refine ⟨T' * q * p, Nat.mul_le_mul (Nat.mul_le_mul l (aux_sym_1323.trans (Nat.le_self_pow two_ne_zero N))) p1, U.map α.mulVecLin,
    ⟨n.1, n.2.1, aux_lem_7492 α ▸ Submodule.mem_map_of_mem u1.2.2⟩, ?_, by positivity, fun x => ?_⟩
  · rintro _ ⟨x, m, rfl⟩ _ ⟨x', m', rfl⟩
    exact aux_sym_1112.ge ⟨_, aux_sym_8753 x m x' m', aux_sym_10576.aux_sym_1028 a.2.2.1 x x'⟩
  obtain ⟨z, e⟩ := k x
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := u4 z
  obtain ⟨v, e'⟩ := k' w
  refine ⟨v, e' ▸ Submodule.smul_mem _ _ ⟨_, aux_sym_3055, rfl⟩, ?_⟩
  rintro _ ⟨u, m, rfl⟩
  have : ((T' * q * p : ℕ) : ℚ) • aux_sym_7755 x - aux_sym_7755 v = (p : ℚ) • α *ᵥ ((T' : ℚ) • aux_sym_7755 z - aux_sym_7755 w) := by
    rw [e', e, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, aux_decl_695 a, one_mulVec]; push_cast; module
  rw [this, smul_dotProduct, mulVecLin_apply, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    aux_sym_10576.aux_sym_9261 a.2.2.1 (aux_decl_695 a), aux_sym_2416 u m, smul_zero]
theorem aux_sym_1427 : auxDef_5151 := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := of_det_lem_2 a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have aux_sym_9577 : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (aux_lem_153 a).e), (aux_lem_153 a).h⟩, a.2.2.2⟩, aux_lem_29732 a, aux_lem_9774 i ?_,
    fun t => aux_lem_18024 (aux_lem_19203 a i t) ((Nat.le_mul_of_pos_right _ aux_sym_9577).trans l), fun t => aux_lem_29261 (aux_lem_21359 a h i t) l,
    fun e j => ⟨fun t => by simpa using aux_lem_19203 a j t, fun t => by simpa [e] using aux_lem_21359 a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end aux_sym_6671.aux_sym_6529.aux_sym_7990
