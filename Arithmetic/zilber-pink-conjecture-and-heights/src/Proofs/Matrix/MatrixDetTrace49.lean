import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs4
import Proofs.Polynomial.PolyMatrixTraceEq3
import Proofs.Matrix.MatrixTraceSubmoduleMem2
import Proofs.MvPolynomial.MvpolyMatrixDetEqZero3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.Ab
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2902.aux_sym_463 Filter
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509)
open aux_sym_9078 (matrixDef_73)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_9406 aux_lem_4824 aux_lem_14407 of_matrix_lem_127 iff_of_matrix_lem_4 aux_le_lem_373 trace_card_le_of_matrix_lem_8 eq_of_matrix_lem_736 aux_lem_13115 trace_eq_of_matrix_lem_20 aux_sym_3452 trace_card_le_of_matrix_lem_4 of_matrix_lem_354
  of_matrix_lem_129)
variable {n : ℕ} {D : AuxStruct54}

section
variable {X R : Type} [NormedField R] (w : X → ℝ → Prop) (m : X → ℝ)
def aux_sym_10252 (A : X → aux_sym_5046 n R) : Prop := ∃ c : ℕ, ∀ x B, 2 ≤ B → w x B → aux_sym_5701 (B ^ c * |m x|) (A x)
variable {w m} {A A' : X → aux_sym_5046 n R}
theorem aux_sym_10252.aux_decl_157 (K : ℝ) (c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → aux_sym_5701 (K * B ^ c * |m x|) (A x)) : aux_sym_10252 w m A :=
  (aux_le_lem_373 K c).imp fun _ k x B b p => aux_lem_804 (h x B b p) (mul_le_mul_of_nonneg_right (k B b) (abs_nonneg _))
theorem aux_sym_10252.ev : aux_sym_10252 w m A → ∀ᶠ c : ℕ in atTop, ∀ x B, 2 ≤ B → w x B → aux_sym_5701 (B ^ c * |m x|) (A x) := fun ⟨c, h⟩ =>
  (eventually_ge_atTop c).mono fun _ l x B b p => aux_lem_804 (h x B b p)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem aux_sym_10252.aux_sym_73 : aux_sym_10252 w 1 A → aux_sym_10252 w m A' → aux_sym_10252 w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .aux_decl_157 (Fintype.card (Fin n)) (c + c') fun x B b p => aux_lem_804 (aux_lem_9406 (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem aux_sym_10252.r : aux_sym_10252 w m A → aux_sym_10252 w 1 A' → aux_sym_10252 w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .aux_decl_157 (Fintype.card (Fin n)) (c + c') fun x B b p => aux_lem_804 (aux_lem_9406 (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem aux_sym_10252.add (h : aux_sym_10252 w m A) (k : aux_sym_10252 w m A') : aux_sym_10252 w m fun x => A x + A' x := (h.ev.and k.ev).exists.elim fun c e =>
  .aux_decl_157 2 c fun x B b p => aux_lem_804 (aux_lem_4824 (e.1 x B b p) (e.2 x B b p)) (le_of_eq (by ring))
theorem aux_sym_10252.aux_sym_191 (h : aux_sym_10252 w m A) : aux_sym_10252 w m fun x => -A x := h.imp fun _ e x B b p => aux_lem_14407 (e x B b p)
theorem aux_sym_10252.aux_sym_79 (h : aux_sym_10252 w m A) : aux_sym_10252 w m fun x => (A x)ᵀ := h.imp fun _ e x B b p => of_matrix_lem_127 (e x B b p)
theorem aux_sym_10252.aux_sym_60 (h : aux_sym_10252 w m A) (k : aux_sym_10252 w m A') : aux_sym_10252 w m fun x => A x - A' x := by
  simpa only [sub_eq_add_neg] using h.add k.aux_sym_191
theorem aux_sym_10252.smul (r : R) : aux_sym_10252 w m A → aux_sym_10252 w m fun x => r • A x := fun ⟨c, h⟩ => .aux_decl_157 ‖r‖ c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul_of_nonneg_left (h x B b p i j) (norm_nonneg r)).trans_eq (mul_assoc _ _ _).symm)
theorem aux_sym_10252.const (C : aux_sym_5046 n R) : aux_sym_10252 w 1 fun _ => C := (Finite.exists_le fun p : Fin n × Fin n => ‖C p.1 p.2‖).elim fun K h =>
  .aux_decl_157 K 0 fun _ _ _ _ i j => (h (i, j)).trans_eq (by simp)
theorem aux_sym_10252.aux_sym_353 (h : ∀ x B, w x B → aux_sym_5701 B (A x)) : aux_sym_10252 w 1 A := ⟨1, fun x B _ p => aux_lem_804 (h x B p) (by simp)⟩
theorem aux_sym_10252.wt (h : ∀ x B, w x B → aux_sym_5701 (m x) (A x)) : aux_sym_10252 w m A :=
  ⟨0, fun x B _ p => aux_lem_804 (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)⟩
theorem aux_sym_10252.aux_decl_76 {v : X → aux_sym_3583 D.n R} (K : ℝ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ K * B) : aux_sym_10252 w 1 fun x => ad D.L R (v x) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => ‖(D.L.c p.1 p.2.1 p.2.2 : R)‖
  refine .aux_decl_157 (D.n * (K * C)) 1 fun x B b p i j => ?_
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * B * C) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC (l, i, j)) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  ring
end

theorem aux_eq_lem_1406 (a b : aux_sym_5046 n ℤ) : aux_sym_7674 (a * b) = aux_sym_7674 a * aux_sym_7674 b := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem aux_eq_lem_15106 (a b : aux_sym_5046 n ℤ) : aux_sym_7674 (a - b) = aux_sym_7674 a - aux_sym_7674 b := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem aux_eq_lem_15978 : aux_sym_7674 (1 : aux_sym_5046 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_mem_lem_1948 {Λ : Set (aux_sym_5046 n ℤ)} {y : aux_sym_5046 n ℤ} (h : y ∈ Λ) : aux_sym_7674 y ∈ submoduleDef_133 Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem mem_of_submodule_linear_map_lem_4 {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (aux_sym_5046 n ℤ)} (f : aux_sym_5046 n ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (aux_sym_7674 y) ∈ U) : ∀ y ∈ submoduleDef_133 Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem aux_mem_lem_2444 {Λ : Set (aux_sym_5046 n ℤ)} {P Q : aux_sym_5046 n ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ) : ∀ y ∈ submoduleDef_133 Λ, aux_sym_7674 P * y * aux_sym_7674 Q ∈ submoduleDef_133 Λ :=
  mem_of_submodule_linear_map_lem_4 (LinearMap.mulRight ℝ (aux_sym_7674 Q) ∘ₗ LinearMap.mulLeft ℝ (aux_sym_7674 P)) _ fun y hy => by
    have := aux_mem_lem_1948 (h y hy)
    rwa [aux_eq_lem_1406, aux_eq_lem_1406] at this
theorem submodule_eq_lem_2 {ι : Type} (x : ι → aux_sym_5046 n ℤ) : submoduleDef_133 (Set.range x) = Submodule.span ℝ (Set.range fun i => aux_sym_7674 (x i)) := by
  rw [submoduleDef_133, ← Set.range_comp]; rfl
theorem aux_eq_lem_13019 (a b : aux_sym_3583 D.n ℝ) (z : aux_sym_5046 D.n ℝ) : aux_sym_4596 a b z = ad D.L ℝ a * z - z * ad D.L ℝ b := rfl
theorem aux_eq_lem_12910 (a b a' b' : aux_sym_3583 D.n ℝ) (z : aux_sym_5046 D.n ℝ) : aux_sym_4596 (a - a') (b - b') z + aux_sym_4596 a' b' z = aux_sym_4596 a b z := by
  simp only [aux_eq_lem_13019, aux_sym_6328]; noncomm_ring

variable {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} {N : ℕ} {v : aux_sym_5046 D.n ℤ} {γ : aux_sym_5527 D.n}
theorem aux_sym_5271 : IsUnit (aux_sym_9261 D.L ℝ).det := (det_ne_zero_lem_7 D.mem).isUnit
theorem aux_eq_lem_6873 (h : y ∈ D.X) : (D.aux_sym_6532 y)⁻¹ = -(aux_sym_2332 D.L y * (aux_sym_9261 D.L ℝ)⁻¹) := inv_eq_right_inv (by
  change -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) * _ = 1
  rw [neg_mul_neg, mul_assoc, ← mul_assoc (aux_sym_2332 D.L y), aux_eq_lem_5418 (aux_sym_122.aux_sym_4841 h).1, one_mul, mul_nonsing_inv _ aux_sym_5271])
theorem aux_sym_9366 (p : D.AuxNs244 U N v) (o : D.aux_sym_5787 U y) : matrixDef_73 v * matrixDef_73 v = (N : ℝ) • matrixDef_73 v := Matrix.ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, aux_sym_838 p o (aux_decl_233 p _), smul_mulVec]
theorem aux_iff_lem_339 (p : D.AuxNs244 U N v) (o : D.aux_sym_5787 U y) (x : aux_sym_3583 D.n ℝ) :
    aux_sym_4596 x x (aux_sym_7674 v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ aux_sym_8218 a ∈ aux_sym_4713 U := by
  rw [aux_eq_lem_13019, sub_eq_zero]
  change _ * matrixDef_73 v = matrixDef_73 v * _ ↔ _
  refine ⟨fun e a m => ((aux_sym_4713 U).smul_mem_iff (aux_decl_421 p).ne').1 ?_, fun h => ((isUnit_iff_isUnit_det _).2 aux_sym_5271).mul_left_cancel
    (aux_lem_10768 fun u w => mul_left_cancel₀ (aux_decl_421 p).ne' ?_)⟩
  · rw [← mulVec_smul, ← aux_sym_838 p o (aux_sym_7515 m), mulVec_mulVec, e, ← mulVec_mulVec]
    exact aux_decl_233 p _
  · have s := fun w => aux_sym_10238 h _ (aux_decl_233 p w)
    simp only [← mulVec_mulVec]
    rw [← aux_decl_287 p u (s w), ← aux_decl_287 p u (aux_decl_233 p _), aux_eq_lem_3627 _ (matrixDef_73 v *ᵥ ad D.L ℝ x *ᵥ w), aux_decl_287 p _ (aux_decl_233 p u), aux_eq_lem_8861 x w, mul_neg,
      ← aux_decl_287 p w (s u), ← aux_eq_lem_8861, aux_eq_lem_3627]
theorem aux_lem_212 (h : auxDef_4889 D.L D.y₀ γ) (p : D.AuxNs244 U N v) : D.AuxNs244 (U.map (aux_sym_5088 γ).mulVecLin) N (γ.1 * v * γ⁻¹.1) := by
  refine ⟨p.1, fun a => ?_⟩
  obtain ⟨hb, o⟩ := p.2 (γ⁻¹.1 *ᵥ a)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  generalize v *ᵥ γ⁻¹.1 *ᵥ a = b at hb o ⊢
  refine ⟨⟨_, hb, (aux_eq_lem_11509 _ _).symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have e : (N : ℚ) • aux_sym_7755 a - aux_sym_7755 (γ.1 *ᵥ b) = aux_sym_7426 ℚ γ *ᵥ ((N : ℚ) • aux_sym_7755 (γ⁻¹.1 *ᵥ a) - aux_sym_7755 b) := by
    rw [mulVec_sub, mulVec_smul, aux_eq_lem_11509, aux_eq_lem_11509, mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]
  rw [e, ← o u hu, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ aux_sym_7426 ℚ γ *ᵥ u = _
  rw [mulVec_mulVec, mulVec_mulVec, aux_eq_lem_15457 h]

theorem aux_sym_3763 (lv : F.aux_sym_3085) : auxDef_3040 := fun D => by
  have a : aux_sym_10252 (fun (y : aux_sym_3583 D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => ad D.L ℝ y := .aux_decl_76 1 fun _ _ _ h => by rwa [one_mul]
  have t : aux_sym_10252 (fun (y : aux_sym_3583 D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => aux_sym_2332 D.L y := by
    simp only [aux_sym_2332, pow_two]
    exact (aux_sym_10252.const 1).add ((a.aux_sym_73 a).smul 2)
  obtain ⟨c, h, h'⟩ := (((aux_sym_10252.const (aux_sym_9261 D.L ℝ)).aux_sym_73 t).aux_sym_191.ev.and (t.aux_sym_73 (.const (aux_sym_9261 D.L ℝ)⁻¹)).aux_sym_191.ev).exists
  obtain ⟨k, hk⟩ := aux_le_lem_373 (Fintype.card (Fin D.n)) (c * 2)
  refine ⟨k, fun U y N v o p => ⟨fun B b q => ?_, aux_iff_lem_339 p o, fun γ m => aux_lem_212 (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine aux_lem_804 (iff_of_matrix_lem_4.1 ((trace_card_le_of_matrix_lem_4 (aux_sym_122.aux_lem_24295 o.1) (aux_decl_421 p) (aux_sym_2364 p o) (aux_sym_9366 p o)).2 _ (h y B b q)
    (by rw [aux_eq_lem_6873 o.1]; exact h' y B b q))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (aux_decl_421 p).le))
  rw [Pi.one_apply, abs_one]
  ring

theorem aux_lem_2473 {l : ℕ} {a b : aux_sym_5046 n ℤ} (h : Commute (H.aux_sym_3555 l a) (H.aux_sym_3555 l b)) : aux_sym_4569 l (a * b - b * a) := fun i j =>
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun₂ (show (Int.castRingHom (ZMod l)).mapMatrix (a * b - b * a) = 0 by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.2 h) i j)
theorem aux_sym_198 {W : aux_sym_5046 D.n ℝ} {δ : ℝ} (e : W * aux_sym_9261 D.L ℝ = δ • 1) (h : y ∈ D.X) (u w : aux_sym_5046 D.n ℝ) :
    aux_sym_3452 W (aux_sym_9261 D.L ℝ) u (aux_sym_2332 D.L y * w * aux_sym_2332 D.L y) = δ * (u * (D.aux_sym_6532 y)⁻¹ * wᵀ * D.aux_sym_6532 y).trace := by
  have s1 : (aux_sym_2332 D.L y)ᵀ * aux_sym_9261 D.L ℝ = -D.aux_sym_6532 y := by
    rw [← aux_sym_4960 h]
    change _ = -(-(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y))ᵀ
    rw [transpose_neg, neg_neg, transpose_mul, aux_eq_lem_13520]
  have s2 : W * (aux_sym_2332 D.L y)ᵀ = -(δ • (D.aux_sym_6532 y)⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right _ (aux_sym_2332 D.L y)ᵀ aux_sym_5271, s1, aux_eq_lem_6873 h, smul_neg, neg_neg]
    change _ * (-(-(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y)) * _) = _
    rw [neg_neg, ← mul_assoc, ← mul_assoc, e, smul_mul_assoc, one_mul, smul_mul_assoc]
  rw [aux_sym_9078.aux_sym_6091.G.eq_of_matrix_lem_443, show u * W * (aux_sym_2332 D.L y * w * aux_sym_2332 D.L y)ᵀ * aux_sym_9261 D.L ℝ =
    u * (W * (aux_sym_2332 D.L y)ᵀ) * wᵀ * ((aux_sym_2332 D.L y)ᵀ * aux_sym_9261 D.L ℝ) by simp only [transpose_mul, mul_assoc], s1, s2]
  simp only [mul_neg, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
theorem aux_mem_lem_1355 {Λ : Set (aux_sym_5046 D.n ℤ)} (h : y ∈ D.X) (st : Stab (aux_sym_4596 y y) Λ) {z : aux_sym_5046 D.n ℝ} (m : z ∈ submoduleDef_133 Λ) :
    aux_sym_2332 D.L y * z * aux_sym_2332 D.L y ∈ submoduleDef_133 Λ := by
  have k := (aux_sym_122.aux_sym_4841 h).1
  have a := st _ (st _ m)
  refine ((submoduleDef_133 Λ).smul_mem_iff (show ((3 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert add_mem (nsmul_mem m 3) (nsmul_mem (add_mem (st _ (st _ a)) (nsmul_mem a 4)) 2) using 1
  simp only [aux_eq_lem_13019, aux_sym_2332, two_smul ℝ]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) 8 * k * z * A + 8 * A * z * k - 2 * A * k * z - 2 * z * A * k

theorem aux_sym_7030 : linIndepDef_5 := fun D => by
  let W := (aux_sym_9261 D.L ℤ).det • (aux_sym_9261 D.L ℤ).adjugate
  obtain ⟨e, he⟩ := (((aux_sym_10252.aux_sym_353 (w := fun (p : aux_sym_5046 D.n ℝ × aux_sym_5046 D.n ℝ) B => aux_sym_5701 B p.1 ∧ aux_sym_5701 B p.2) fun _ _ => And.left).aux_sym_73
    (.const (aux_sym_7674 W))).aux_sym_73 (aux_sym_10252.aux_sym_353 fun _ _ => And.right).aux_sym_79).aux_sym_73 (.const (aux_sym_9261 D.L ℝ))
  obtain ⟨c, hc⟩ := aux_le_lem_373 ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((aux_sym_9261 D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (det_ne_zero_lem_7 (R := ℝ) D.mem))
  have h_step_35953 : aux_sym_7674 W * aux_sym_9261 D.L ℝ = ((aux_sym_9261 D.L ℤ).det : ℝ) ^ 2 • 1 := (aux_eq_lem_1406 W (aux_sym_9261 D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← aux_eq_lem_15978]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have aux_sym_10091 : ∀ a b, ((a * W * bᵀ * aux_sym_9261 D.L ℤ).trace : ℤ) = aux_sym_3452 (aux_sym_7674 W) (aux_sym_9261 D.L ℝ) (aux_sym_7674 a) (aux_sym_7674 b) := fun a b => by
    rw [← trace_eq_lem_80]
    change (aux_sym_7674 _).trace = _
    rw [aux_eq_lem_1406, aux_eq_lem_1406, aux_eq_lem_1406]
    rfl
  refine ⟨c, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := aux_sym_122.aux_lem_24295 o.1
  have aux_sym_1323 := aux_sym_198 h_step_35953 o.1
  have c0 : Commute (ad D.L ℝ y) (aux_sym_7674 v) := sub_eq_zero.1 ((aux_iff_lem_339 p o y).2 o.2.2)
  have c1 : aux_sym_2332 D.L y * aux_sym_7674 v = aux_sym_7674 v * aux_sym_2332 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (aux_sym_5046 D.n ℝ) := LinearMap.mulRight ℝ (aux_sym_7674 v) - LinearMap.mulLeft ℝ (aux_sym_7674 v)
  have hφ : ∀ z, φ (aux_sym_7674 z) = aux_sym_7674 (z * v - v * z) := fun z => by rw [aux_eq_lem_15106, aux_eq_lem_1406, aux_eq_lem_1406]; rfl
  let aux_sym_10880 : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * aux_sym_9261 D.L ℤ).trace
  let h_step_10951 : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * aux_sym_9261 D.L ℤ).trace
  have := aux_sym_9078.aux_sym_6091.aux_sym_6874 _ (aux_sym_3452 (aux_sym_7674 W) (aux_sym_9261 D.L ℝ)) (LinearMap.mulRight ℝ (aux_sym_2332 D.L y) ∘ₗ LinearMap.mulLeft ℝ (aux_sym_2332 D.L y)) φ n
    (fun i => aux_sym_7674 (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix aux_sym_10880) ((Int.castRingHom ℝ).mapMatrix h_step_10951)
    (fun u w => (aux_sym_1323 u w).trans ((congrArg _ (trace_eq_of_matrix_lem_20 (eq_of_matrix_lem_736 hH.inv.posSemidef) (aux_sym_4960 o.1) _ _)).trans (aux_sym_1323 w u).symm))
    (fun u hu => (mul_pos δ0 (aux_lem_13115 hH.inv hH hu)).trans_eq (aux_sym_1323 u u).symm)
    (LinearMap.ext fun z => by
      change aux_sym_2332 D.L y * (z * aux_sym_7674 v - aux_sym_7674 v * z) * aux_sym_2332 D.L y =
        aux_sym_2332 D.L y * z * aux_sym_2332 D.L y * aux_sym_7674 v - aux_sym_7674 v * (aux_sym_2332 D.L y * z * aux_sym_2332 D.L y)
      linear_combination (norm := noncomm_ring) -(aux_sym_2332 D.L y * z * c1) - c1 * z * aux_sym_2332 D.L y)
    (fun u => (aux_sym_1323 _ _).trans_le ((mul_le_mul_of_nonneg_left ((trace_card_le_of_matrix_lem_4 hH (aux_decl_421 p) (aux_sym_2364 p o) (aux_sym_9366 p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (aux_sym_1323 u u).symm)))) li
    (fun i => submodule_eq_lem_2 x ▸ aux_mem_lem_1355 o.1 st (aux_mem_lem_1948 ⟨i, rfl⟩)) (fun i j => ⟨aux_sym_10091 _ _, by rw [hφ, hφ]; exact aux_sym_10091 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (mem_of_submodule_linear_map_lem_4 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix aux_sym_10880).adjugate * (Int.castRingHom ℝ).mapMatrix h_step_10951).trace =
      ((aux_sym_10880.adjugate * h_step_10951).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(aux_sym_10880.adjugate * h_step_10951).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have aux_sym_8407 : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix aux_sym_10880 i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := trace_card_le_of_matrix_lem_8 (he (aux_sym_7674 (x i), aux_sym_7674 (x j)) B hB ⟨iff_of_matrix_lem_4.2 (hx i), iff_of_matrix_lem_4.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (aux_sym_10091 (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) aux_sym_8407
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : aux_sym_5046 m ℤ}, aux_sym_4569 l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (of_matrix_lem_354 _ fun i j =>
      t (of_matrix_lem_129 (of_matrix_lem_129 (of_matrix_lem_129 (aux_lem_2473 (hl i)) W) (x j * v - v * x j)ᵀ) (aux_sym_9261 D.L ℤ))))

end aux_sym_6671.aux_sym_4730.Ab
