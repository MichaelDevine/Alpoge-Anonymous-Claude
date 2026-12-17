import Proofs.Polynomial.PolyMatrixTrace16
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq7

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.AuxNs176
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_4958 Polynomial Submodule
open Lie (aux_sym_1028)
open scoped ComplexOrder
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {T U V A B : aux_sym_5898 D.n} {v : aux_sym_3583 D.n ℚ}

theorem aux_eq_lem_5730 (u v : aux_sym_3583 D.n ℚ) : aux_sym_8218 u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 v = ((u ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [aux_sym_8218, aux_sym_9261, dotProduct, mulVec]
theorem aux_eq_zero_lem_1852 {u : aux_sym_3583 D.n ℝ} (o : ∀ v ∈ V, u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 v = 0) : ∀ w ∈ aux_sym_4713 V, u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w = 0 :=
  (aux_lem_31391 (W := LinearMap.ker (dotProductBilin ℝ ℝ u ∘ₗ (aux_sym_9261 D.L ℝ).mulVecLin))).2 o
theorem aux_sym_115 (h : D.aux_sym_5787 V y) {u : aux_sym_3583 D.n ℝ} (m : u ∈ aux_sym_4713 V) (o : ∀ v ∈ V, u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 v = 0) : u = 0 :=
  by_contra fun n => (aux_lt_lem_951 h.1 n).ne (aux_eq_zero_lem_1852 o _ (aux_mem_lem_908 h u m))
theorem aux_eq_zero_lem_1919 (h : D.aux_sym_5787 V y) (m : v ∈ V) (o : ∀ w ∈ V, v ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ w = 0) : v = 0 :=
  funext fun i => (Rat.cast_eq_zero (α := ℝ)).1 (congrFun (aux_sym_115 h (aux_sym_7515 m) fun w b => by rw [aux_eq_lem_5730, o w b, Rat.cast_zero]) i)
theorem aux_sym_8686 (l : A ≤ V) (h : ∀ v ∈ V, (∀ a ∈ A, v ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ a = 0) → v = 0) : A = V :=
  eq_of_le_of_finrank_le l ((LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.domRestrict₁₂ (Matrix.toBilin' (aux_sym_9261 D.L ℚ)) V A) ((injective_iff_map_eq_zero _).2 fun v e =>
      Subtype.ext (h v v.2 fun a m => (Matrix.toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩)))).trans
    Subspace.dual_finrank_eq.le)
theorem aux_sym_472 (l : A ≤ V) (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ V, ad D.L ℚ (φ ∘ y) *ᵥ v ∈ A) :
    ∀ x ∈ D.aux_decl_364 y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A := by
  obtain ⟨N, n⟩ : ∃ N : aux_sym_5898 D.n, ∀ x, x ∈ N ↔ ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A :=
    ⟨⨅ v ∈ V, A.comap (ad D.L ℚ v).mulVecLin, fun x => by
      simp only [mem_iInf, mem_comap, mulVecLin_apply, aux_eq_lem_10312 x, neg_mem_iff]⟩
  refine fun x m => (n x).1 (sInf_le (s := {U | D.Sub U ∧ y ∈ aux_sym_4713 U}) (a := N)
    ⟨fun a p b q => (n _).2 fun v c => ?_, aux_lem_33201.2 fun φ => (n _).2 (h φ)⟩ m)
  rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((n a).1 p _ (l ((n b).1 q v c))) ((n b).1 q _ (l ((n a).1 p v c)))
theorem aux_sym_35 (h : ad D.L ℝ y *ᵥ aux_sym_8218 v = 0) : v ∈ D.aux_sym_5619 (D.aux_decl_364 y) := aux_iff_lem_1823.2 fun x m =>
  aux_sym_472 (A := ⊥) (V := ⨅ φ : ℝ →ₗ[ℚ] ℚ, LinearMap.ker (ad D.L ℚ (φ ∘ y)).mulVecLin) bot_le
    (fun φ _ c => (mem_iInf _).1 c φ) x m v
    ((mem_iInf _).2 fun φ => (aux_eq_lem_3564 φ y v).symm.trans (by rw [h]; exact funext fun _ => map_zero φ))
theorem aux_sym_407 (h : D.aux_sym_5787 V y) : ∀ x ∈ D.aux_decl_364 y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V :=
  aux_sym_472 le_rfl fun φ v c => aux_eq_lem_3564 φ y v ▸ aux_lem_33201.1 (h.2.2 v c) φ
theorem aux_mem_lem_1864 (h : D.aux_sym_5787 V y) : ∀ x ∈ D.aux_decl_364 y, ∀ v ∈ V, ad D.L ℚ v *ᵥ x ∈ V := fun x a v c => by
  rw [aux_eq_lem_10312]; exact neg_mem (aux_sym_407 h x a v c)
theorem aux_sym_9307 (hy : y ∈ D.X) (l : V ≤ D.aux_decl_364 y) (h : ∀ x ∈ D.aux_decl_364 y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : D.aux_sym_5787 V y :=
  ⟨hy, fun x a => h x (l a), fun v c => aux_lem_33201.2 fun φ => by
    rw [aux_eq_lem_3564]; exact h _ (aux_lem_33201.1 (aux_lem_32166 hy).2.2 φ) v c⟩
theorem aux_mem_lem_985 {x : aux_sym_3583 D.n ℚ} (a : x ∈ V) (b : v ∈ V) : ad D.L ℚ x *ᵥ v ∈ D.aux_sym_1508 V := subset_span ⟨x, a, v, b, rfl⟩
theorem aux_le_lem_3419 (s : ∀ x ∈ V, ∀ z ∈ V, ad D.L ℚ x *ᵥ z ∈ A) : D.aux_sym_1508 V ≤ A :=
  span_le.2 (by rintro _ ⟨x, a, z, b, rfl⟩; exact s x a z b)
theorem aux_sym_3558 (hy : y ∈ D.X) : D.aux_sym_1508 (D.aux_decl_364 y) ≤ D.aux_decl_364 y := aux_le_lem_3419 (aux_lem_32166 hy).2.1
theorem aux_lem_7577 (hy : y ∈ D.X) : D.aux_sym_5787 (D.aux_sym_1508 (D.aux_decl_364 y)) y := aux_sym_9307 hy (aux_sym_3558 hy) fun _ a _ c => aux_mem_lem_985 a (aux_sym_3558 hy c)
theorem aux_eq_zero_lem_682 (hy : y ∈ D.X) (a : v ∈ D.aux_sym_1508 (D.aux_decl_364 y)) (c : v ∈ D.aux_sym_5619 (D.aux_decl_364 y)) : v = 0 :=
  aux_eq_zero_lem_1919 (aux_lem_7577 hy) a (aux_le_lem_3419 (A := LinearMap.ker (dotProductBilin ℚ ℚ v ∘ₗ (aux_sym_9261 D.L ℚ).mulVecLin)) fun x m z _ => by
    change v ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0
    rw [← neg_eq_zero, ← aux_eq_lem_8861, aux_iff_lem_1823.1 c x m, zero_dotProduct])
theorem aux_lem_29613 (t : D.aux_sym_5787 T y) (l : T ≤ D.aux_decl_364 y) (h : D.aux_sym_5787 V y) : D.aux_sym_5787 (T ⊓ D.aux_sym_5619 V) y :=
  aux_sym_9307 h.1 (inf_le_left.trans l) fun x a v c => ⟨aux_sym_407 t x a v c.1, aux_iff_lem_1823.2 fun u b => by
    rw [aux_sym_211, aux_iff_lem_1823.1 c.2 u b, aux_iff_lem_1823.1 c.2 _ (aux_mem_lem_1864 h x a u b), mulVec_zero, add_zero]⟩
theorem split (t : D.aux_sym_5787 T y) (l : T ≤ D.aux_decl_364 y) (h : D.aux_sym_5787 V y) (w : D.aux_sym_1508 V ≤ A) (w' : A ≤ T) : T ⊓ D.aux_sym_5619 V ⊔ A = T :=
  aux_sym_8686 (sup_le inf_le_left w') fun v m o => aux_eq_zero_lem_1919 (aux_lem_29613 t l h) ⟨m, aux_iff_lem_1823.2 fun u a => aux_eq_zero_lem_1919 h (aux_mem_lem_1864 h v (l m) u a) fun z b => by
    rw [aux_eq_lem_8861, o _ (mem_sup_right (w (aux_mem_lem_985 a b))), neg_zero]⟩ fun w c => o w (mem_sup_left c)
theorem aux_sym_27 (hy : y ∈ D.X) : aux_sym_5578 y ⊔ D.aux_sym_1508 (D.aux_decl_364 y) = D.aux_decl_364 y :=
  split (aux_lem_4423 (aux_lem_32166 hy)) le_rfl (aux_lem_4423 (aux_lem_32166 hy)) le_rfl (aux_sym_3558 hy)
theorem aux_sym_10867 (h : D.aux_sym_5787 V y) (l : V ≤ D.aux_sym_1508 (D.aux_decl_364 y)) : D.AuxNs458 V y :=
  ⟨h, fun U' _ p => inf_eq_left.1 (aux_sym_8686 inf_le_left fun v m o => aux_eq_zero_lem_682 h.1 (l m) (aux_sym_35 (aux_sym_115 h (h.2.2 v m) fun w b => by
    rw [aux_eq_lem_8861, aux_eq_zero_lem_1852 (V := V ⊓ U') (fun z c => by rw [aux_eq_lem_5730, o z c, Rat.cast_zero]) _
      (aux_eq_lem_7561.ge ⟨h.2.2 w b, p ⟨h.2.2 w b, _, rfl⟩⟩), neg_zero])))⟩
theorem aux_sym_2866 (h : D.aux_sym_5787 V y) (l : V ≤ D.aux_sym_1508 (D.aux_decl_364 y)) (a : v ∈ V) (c : v ∈ D.aux_sym_5619 V) : v = 0 :=
  aux_eq_zero_lem_682 h.1 (l a) (aux_iff_lem_1823.2 fun x m => aux_eq_zero_lem_1919 h (aux_sym_407 h x m v a) fun u b => by
    rw [aux_eq_lem_10312, neg_dotProduct, aux_eq_lem_8861, aux_eq_lem_10312 v, aux_iff_lem_1823.1 c u b]; simp)

theorem aux_sym_8406 {M : Type} [AddCommGroup M] [Module ℂ M] (Φ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_3583 D.n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ A, ∀ z ∈ B, Φ (aux_sym_135 (aux_sym_8218 x)) (aux_sym_135 (aux_sym_8218 z)) = 0) : ∀ x ∈ aux_sym_13 A, ∀ z ∈ aux_sym_13 B, Φ x z = 0 := fun _ a z b =>
  aux_lem_4604 (W := LinearMap.ker (Φ.flip z)) (fun x a => aux_lem_4604 (W := LinearMap.ker (Φ _)) (h x a) b) a
theorem complex_eq_lem_413 (x z : aux_sym_3583 D.n ℚ) : ad D.L ℂ (aux_sym_135 (aux_sym_8218 x)) *ᵥ aux_sym_135 (aux_sym_8218 z) = aux_sym_135 (aux_sym_8218 (ad D.L ℚ x *ᵥ z)) := by
  rw [← aux_eq_lem_7051, complex_eq_lem_619]; rfl
theorem aux_sym_65 {n : ℕ} : aux_sym_135 (aux_sym_8218 (0 : aux_sym_3583 n ℚ)) = 0 := funext fun _ => by simp [aux_sym_135, aux_sym_8218]
theorem aux_sym_1126 (h : B ≤ D.aux_sym_5619 A) : ∀ x ∈ aux_sym_13 A, ∀ z ∈ aux_sym_13 B, ad D.L ℂ x *ᵥ z = 0 :=
  aux_sym_8406 (toLin'.toLinearMap ∘ₗ aux_sym_5248 D.L ℂ) fun x a z b => (complex_eq_lem_413 x z).trans (by rw [aux_iff_lem_1823.1 (h b) x a, aux_sym_65])
theorem aux_sym_138 (W : aux_sym_10453 D.n ℂ) : ∃ U : aux_sym_5898 D.n, ∀ x, x ∈ U ↔ aux_sym_135 (aux_sym_8218 x) ∈ W :=
  ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [complex_eq_lem_441]; rfl⟩
theorem aux_decl_411 (m : v ∈ U) : aux_sym_135 (aux_sym_8218 v) ∈ aux_sym_13 U := aux_sym_3800.2 (aux_sym_7515 m)
theorem aux_lem_24476 {x : aux_sym_3583 D.n ℂ} (h : ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 :=
  aux_lem_4604 (U := ⊥) (W := ⊥) (fun x a => by rw [(mem_bot ℚ).1 a, aux_sym_65]; rfl) (aux_lem_3956.2 h)

theorem aux_sym_8293 {ι : Type} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ} (p : H.PosDef) (e : Xᴴ * H = H * X) {c : ℕ}
    (h : ∀ (t : ℂ) v, v ≠ 0 → X *ᵥ v = t • v → ‖t‖ ≤ c ∧ ∃ k : ℤ, t = k) : aux_sym_9732 c X := by
  unfold aux_sym_9732
  generalize hq : (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - C i : ℤ[X])) = q
  have k := card_aeval_eq_zero_of_poly_lem (X := X) (p := q.map (algebraMap ℤ ℂ)) fun t v n a => by
    obtain ⟨aux_sym_5336, k, rfl⟩ := h t v n a
    rw [← hq, Polynomial.map_prod, eval_prod]
    rw [Complex.norm_intCast] at aux_sym_5336
    exact Finset.prod_eq_zero (i := k) (Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast aux_sym_5336))) (by simp)
  rw [map_pow, aeval_map_algebraMap] at k
  have e' : (aeval X q)ᴴ * H = H * aeval X q := by
    clear hq k
    induction q using Polynomial.induction_on with
    | C a => rw [aeval_C, eq_intCast, conjTranspose_intCast, Int.cast_comm]
    | add p q a b => rw [map_add, conjTranspose_add, add_mul, mul_add, a, b]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * Polynomial.X ^ n = r at h
      conv_rhs => rw [mul_comm r]
      rw [map_mul, map_mul, aeval_X, conjTranspose_mul, mul_assoc, h, ← mul_assoc, e, mul_assoc]
  generalize aeval X q = N at k e'
  have z : ∀ j u, N ^ j *ᵥ N *ᵥ u = 0 → N *ᵥ u = 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun u h => by_contra fun n => (p.dotProduct_mulVec_pos n).ne' (by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e', ← mulVec_mulVec,
          ih _ (by rwa [pow_succ, ← mulVec_mulVec] at h)]; simp)
  exact toLin'.map_eq_zero_iff.1 (LinearMap.ext fun u => z _ u (by rw [k, zero_mulVec]))
theorem complex_lem_263 (hy : y ∈ D.X) {a b : aux_sym_3583 D.n ℝ} (aux_sym_9440 : a ∈ aux_sym_4713 (aux_sym_5578 y)) (aux_sym_9404 : b ∈ aux_sym_4713 (D.aux_sym_1508 (D.aux_decl_364 y))) (e : a + b = y) :
    aux_sym_9732 (D.n.factorial * (1 + D.n ^ 2)) (ad D.L ℂ ((D.n.factorial : ℂ) • I • aux_sym_135 a)) := by
  have aux_sym_3184 := (aux_lem_32166 hy).2.2
  refine aux_sym_8293 (H := aux_sym_5816 (D.aux_sym_6532 y)) (of_matrix_lem_20 (aux_mem_lem_2605 hy).2) ?_ fun t v n h => ?_
  · have := aux_eq_lem_8102 hy a
    rw [aux_eq_lem_1590, aux_iff_lem_1689.1 (aux_sym_2070.2 inf_le_right aux_sym_9440) y aux_sym_3184, mulVec_zero, smul_zero, add_zero] at this
    have := congrArg aux_sym_5816 this
    rw [map_mul, map_neg, map_mul, ← eq_of_matrix_lem_864, show aux_sym_5816 (ad D.L ℝ a) = ad D.L ℂ (aux_sym_135 a) from (complex_eq_lem_106 a).symm] at this
    generalize aux_sym_5816 (D.aux_sym_6532 y) = H at this
    simp [aux_sym_8511, this]
  have c : ∀ x ∈ aux_sym_13 (D.aux_decl_364 y), ad D.L ℂ x *ᵥ (I • aux_sym_135 a) = 0 := fun x m =>
    aux_sym_1126 (B := aux_sym_5578 y) inf_le_right x m _ (smul_mem _ _ (aux_sym_3800.2 aux_sym_9440))
  have m : I • aux_sym_135 y ∈ aux_sym_13 (D.aux_decl_364 y) := smul_mem _ _ (aux_sym_3800.2 aux_sym_3184)
  have h_step_28263 : ∀ x, ad D.L ℂ (I • aux_sym_135 y) *ᵥ ad D.L ℂ (I • aux_sym_135 y) *ᵥ ad D.L ℂ (I • aux_sym_135 y) *ᵥ x = ad D.L ℂ (I • aux_sym_135 y) *ᵥ x := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', aux_sym_8511, _root_.smul_pow, complex_eq_lem_155 (aux_mem_lem_2605 hy), I_pow_three, neg_smul_neg]
  have e' : I • aux_sym_135 b = I • aux_sym_135 y - I • aux_sym_135 a := by rw [← e]; ext i; simp [aux_sym_135, mul_add]
  have st : ∀ x ∈ aux_sym_13 (D.aux_decl_364 y), ad D.L ℂ (I • aux_sym_135 y) *ᵥ x ∈ aux_sym_13 (D.aux_decl_364 y) := aux_sym_2353 (aux_lem_32166 hy).2.1 _ m
  have k : ∀ x ∈ aux_sym_13 (D.aux_decl_364 y), ad D.L ℂ (I • aux_sym_135 b) * ad D.L ℂ x - ad D.L ℂ x * ad D.L ℂ (I • aux_sym_135 b) =
      ad D.L ℂ (ad D.L ℂ (I • aux_sym_135 y) *ᵥ x) := fun x m => by
    rw [← aux_eq_lem_5927, e', aux_sym_6328, sub_mulVec, aux_eq_lem_10312 (I • aux_sym_135 a), c x m, neg_zero, sub_zero]
  obtain ⟨Q, q⟩ := aux_sym_138 ((span ℂ {Z | ∃ Y ∈ ad D.L ℂ '' aux_sym_13 (D.aux_decl_364 y), ∃ Y' ∈ ad D.L ℂ '' aux_sym_13 (D.aux_decl_364 y),
    Y * Y' - Y' * Y = Z}).comap (aux_sym_5248 D.L ℂ))
  have g := fun (l : ℂ) w => norm_card_le_of_complex_lem_31 (X := ad D.L ℂ (I • aux_sym_135 b)) (aux_lem_4604 (fun x a => (q x).1 (aux_le_lem_3419 (fun x a z b => (q _).2
    (subset_span ⟨_, ⟨_, aux_decl_411 a, rfl⟩, _, ⟨_, aux_decl_411 b, rfl⟩, by rw [← aux_eq_lem_5927, complex_eq_lem_413]; rfl⟩)) a)) (smul_mem _ I (aux_sym_3800.2 aux_sym_9404)))
    (by
      rintro _ ⟨x, m, rfl⟩ _ _ rfl rfl
      rw [k x m, k _ (st x m), k _ (st _ (st x m)), h_step_28263]) (l := l) (v := w)
  have aux_sym_1371 := aux_eq_lem_5927 (L := D.L) (I • aux_sym_135 y) (I • aux_sym_135 a)
  rw [c _ m, aux_eq_zero_lem_1359, eq_comm, sub_eq_zero] at aux_sym_1371
  rw [e', aux_sym_6328, Fintype.card_fin] at g
  rw [aux_sym_8511, smul_mulVec] at h
  have aux_sym_1305 : (D.n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.n.factorial_ne_zero
  obtain ⟨l, rfl⟩ : ∃ l, t = D.n.factorial * l := ⟨_, (mul_div_cancel₀ t aux_sym_1305).symm⟩
  rw [mul_smul] at h
  replace h := smul_right_injective _ aux_sym_1305 h
  generalize ad D.L ℂ (I • aux_sym_135 y) = Y at g aux_sym_1371 h_step_28263
  generalize ad D.L ℂ (I • aux_sym_135 a) = A at g aux_sym_1371 h
  have u : ∀ w, A *ᵥ w = l • w → A *ᵥ Y *ᵥ w = l • Y *ᵥ w := fun w h => by
    rw [mulVec_mulVec, ← aux_sym_1371, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨s, s1, w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ : ∃ s : ℤ, ‖(s : ℂ)‖ ≤ 1 ∧ ∃ w ≠ 0, Y *ᵥ w = (s : ℂ) • w ∧ A *ᵥ w = l • w := by
    by_cases h1 : Y *ᵥ v = 0
    · exact ⟨0, by simp, v, n, by simpa, h⟩
    by_cases h2 : Y *ᵥ Y *ᵥ v = Y *ᵥ v
    · exact ⟨1, by simp, _, h1, by rw [h2, Int.cast_one, one_smul], u _ h⟩
    exact ⟨-1, by simp, _, sub_ne_zero.2 h2, by rw [mulVec_sub, h_step_28263, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub],
      by rw [mulVec_sub, u _ h, u _ (u _ h), smul_sub]⟩
  obtain ⟨g1, j, g2⟩ := g (s - l) w aux_sym_6643 (by rw [sub_mulVec, aux_sym_3055, aux_sym_2416, sub_smul])
  refine ⟨?_, D.n.factorial * s - j, by push_cast; linear_combination -g2⟩
  rw [norm_mul, Complex.norm_natCast]; push_cast
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub _ _).trans (add_le_add s1 g1)) (Nat.cast_nonneg _)
theorem aux_sym_1289 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (D : AuxStruct54) : ∃ c : ℕ, ∀ y ∈ D.X, aux_sym_13 (aux_sym_5578 y) ≤ span ℂ {z ∈ aux_sym_13 (aux_sym_5578 y) | aux_sym_9732 c (ad D.L ℂ z)} := by
  refine ⟨D.n.factorial * (1 + D.n ^ 2), fun y hy => ?_⟩
  obtain ⟨a, aux_sym_9440, b, aux_sym_9404, e⟩ := mem_sup.1 (aux_eq_lem_6613.le (aux_sym_2070.2 (aux_sym_27 hy).ge (aux_lem_32166 hy).2.2))
  have k := complex_lem_263 hy aux_sym_9440 aux_sym_9404 e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := aux_sym_138 (span ℂ {z ∈ aux_sym_13 (aux_sym_5578 y) | aux_sym_9732 c (ad D.L ℂ z)})
  have l : Q ≤ aux_sym_5578 y := fun x m => aux_iff_lem_1369.1 (aux_sym_3800.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ aux_sym_13 Q := aux_decl_209 (fun _ => aux_sym_6671.aux_sym_2962.AuxNs5446.eq_of_complex_lem_251 a2) (W := span ℂ {z ∈ aux_sym_13 (aux_sym_5578 y) | aux_sym_9732 c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨mem_of_ring_hom_complex_lem_6 τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], aux_sym_9732,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : aux_sym_3583 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← complex_eq_lem_441] at m ⊢; exact aux_decl_411 ((q x).2 m)
  have l' : Q ⊔ D.aux_sym_1508 (D.aux_decl_364 y) ≤ D.aux_decl_364 y := sup_le (l.trans inf_le_left) (aux_sym_3558 hy)
  have s : D.aux_decl_364 y ≤ Q ⊔ D.aux_sym_1508 (D.aux_decl_364 y) := sInf_le ⟨fun _ a _ b => mem_sup_right (aux_mem_lem_985 (l' a) (l' b)),
    aux_eq_lem_6613.ge (mem_sup.2 ⟨a, aux_sym_3800.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (aux_sym_3800.2 aux_sym_9440)), k⟩)))), b, aux_sym_9404, e⟩)⟩
  refine aux_lem_4604 fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, aux_sym_3055, rfl⟩ := mem_sup.1 (s m.1)
  rwa [aux_eq_zero_lem_682 hy aux_sym_3055 ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]

theorem aux_eq_lem_3453 {g : ℕ} {τ : aux_sym_9078.aux_sym_3628 g} (h : τ ∈ aux_sym_9078.aux_sym_5808 g) : aux_sym_9078.aux_sym_822 τ * aux_sym_9078.aux_sym_822 τ = -1 := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := mul_nonsing_inv _ u
  have b := nonsing_inv_mul _ u
  unfold aux_sym_9078.aux_sym_822
  generalize (τ.map im)⁻¹ = R at a b
  generalize τ.map im = Q at a b
  generalize τ.map re = P
  have c : Q * (R * P) = P := by rw [← mul_assoc, a, one_mul]
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj]
  simp only [mul_neg, neg_mul, mul_add, add_mul, mul_assoc, a, b, c, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
section
variable {E : Type} [Ring E] [Algebra ℂ E] {σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] E}
variable (y U σ) in
def aux_sym_5458 : Prop := ∀ x ∈ aux_sym_13 U, (∀ x' ∈ aux_sym_13 U, σ (aux_sym_1028 D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.aux_sym_68 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
theorem aux_sym_5458.aux_decl_68 [FiniteDimensional ℂ E] (s : aux_sym_5458 y U σ) (i : ∀ x ∈ aux_sym_13 U, σ x = 0 → x = 0) :
    ∃ (m : ℕ) (σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ), aux_sym_1043 y U σ ∧ Set.InjOn σ (aux_sym_13 U) :=
  ⟨_, (Algebra.leftMulMatrix (Module.finBasis ℂ E)).toLinearMap ∘ₗ σ, fun x a =>
    ⟨fun z b => by simp [(s x a).1 z b], fun p τ => (map_pow (Algebra.leftMulMatrix (Module.finBasis ℂ E)) _ _).symm.trans
      (by rw [(s x a).2 p τ, map_zero])⟩,
    fun x a z b e => sub_eq_zero.1 (i _ (sub_mem a b) ((map_sub σ x z).trans
      (sub_eq_zero.2 (Algebra.leftMulMatrix_injective (Module.finBasis ℂ E) e))))⟩
theorem aux_lem_30431 : aux_sym_13 (A ⊔ B) ≤ aux_sym_13 A ⊔ aux_sym_13 B := by
  obtain ⟨Q, q⟩ := aux_sym_138 (aux_sym_13 A ⊔ aux_sym_13 B)
  exact aux_lem_4604 fun x a => (q x).1 (sup_le (c := Q) (fun x a => (q x).2 (mem_sup_left (aux_decl_411 a)))
    (fun x a => (q x).2 (mem_sup_right (aux_decl_411 a))) a)
theorem aux_lem_2054 (h : D.aux_sym_5787 A y) {x : aux_sym_3583 D.n ℂ} (a : x ∈ aux_sym_13 A) : D.aux_sym_68 y *ᵥ x ∈ aux_sym_13 A ∧ D.pm y *ᵥ x ∈ aux_sym_13 A := by
  have k : ∀ x ∈ aux_sym_13 A, D.aux_sym_905 y *ᵥ x ∈ aux_sym_13 A := aux_lem_4604 (W := (aux_sym_13 A).comap (D.aux_sym_905 y).mulVecLin) fun x a =>
    (congrArg (· ∈ aux_sym_13 A) (complex_eq_lem_619 y (aux_sym_8218 x))).mp (aux_sym_3800.2 (h.2.2 x a))
  simp only [AuxStruct54.aux_sym_68, AuxStruct54.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec]
  exact ⟨neg_mem (smul_mem _ _ (add_mem (smul_mem _ _ (k x a)) (k _ (k x a)))),
    smul_mem _ _ (sub_mem (smul_mem _ _ (k x a)) (k _ (k x a)))⟩
theorem aux_sym_5458.ext (s : aux_sym_5458 y A σ) (h : D.aux_sym_5787 A y) (h' : D.aux_sym_5787 B y) (c : B ≤ D.aux_sym_5619 A) {π : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_3583 D.n ℂ}
    (p : ∀ a ∈ aux_sym_13 A, ∀ b ∈ aux_sym_13 B, π (a + b) = a) : aux_sym_5458 y (A ⊔ B) (σ ∘ₗ π) := fun x m => by
  obtain ⟨a, aux_sym_9440, b, aux_sym_9404, rfl⟩ := mem_sup.1 (aux_lem_30431 m)
  refine ⟨fun z m => ?_, fun e τ => ?_⟩
  · obtain ⟨a', ma', b', mb', rfl⟩ := mem_sup.1 (aux_lem_30431 m)
    simp only [LinearMap.comp_apply]
    rw [p a aux_sym_9440 b aux_sym_9404, p a' ma' b' mb', ← (s a aux_sym_9440).1 a' ma', ← p _ (aux_sym_2353 h.2.1 a aux_sym_9440 a' ma') _ (aux_sym_2353 h'.2.1 b aux_sym_9404 b' mb')]
    simp only [aux_sym_1028, aux_sym_5935, add_mulVec, mulVec_add, aux_sym_1126 c a aux_sym_9440 b' mb', aux_eq_lem_10312 b a', aux_sym_1126 c a' ma' b aux_sym_9404, neg_zero, add_zero,
      zero_add]
  rw [LinearMap.comp_apply, show τ ∘ (a + b) = τ ∘ a + τ ∘ b from funext fun _ => map_add τ _ _,
    p _ (mem_of_ring_hom_complex_lem_6 τ aux_sym_9440) _ (mem_of_ring_hom_complex_lem_6 τ aux_sym_9404)]
  exact (s a aux_sym_9440).2 (e.imp (fun e => by rw [← p _ (aux_lem_2054 h aux_sym_9440).1 _ (aux_lem_2054 h' aux_sym_9404).1, ← mulVec_add, e, p a aux_sym_9440 b aux_sym_9404])
    fun e => by rw [← p _ (aux_lem_2054 h aux_sym_9440).2 _ (aux_lem_2054 h' aux_sym_9404).2, ← mulVec_add, e, p a aux_sym_9440 b aux_sym_9404]) τ
theorem aux_sym_7449 {J X : E} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0) (h : J * X - X * J = s • X) : X ^ 2 = 0 := by
  have a : J * X = -(X * J) := smul_right_injective _ s0 (by
    change s • _ = s • _
    rw [smul_neg, ← mul_smul_comm, ← smul_mul_assoc, ← h, mul_sub, sub_mul, ← mul_assoc, mul_assoc X, j]; noncomm_ring)
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : J * X * X = X * X * J := by rw [a, neg_mul, mul_assoc, a, mul_neg, neg_neg, mul_assoc]
  rw [mul_smul, two_smul, pow_two]
  nth_rewrite 1 [← smul_mul_assoc]
  rw [← mul_smul_comm, ← h, sub_mul, b]; noncomm_ring
end
theorem aux_lem_29 {g : ℕ} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ} {τ : aux_sym_9078.aux_sym_3628 g} (h : Real D U ρ y τ) :
    aux_sym_5458 y U (aux_sym_6249 ρ ℂ) ∧ ∀ x ∈ aux_sym_13 U, aux_sym_6249 ρ ℂ x = 0 → x = 0 := by
  obtain ⟨t, s, i, b, r, r1, r2⟩ := h
  have q : ∀ x, aux_sym_6249 ρ ℂ (aux_sym_135 (aux_sym_8218 x)) = (Rat.castHom ℂ).mapMatrix (ρ x) := fun x => by rw [complex_eq_lem_441, aux_eq_lem_6151]; rfl
  refine ⟨fun x m => ⟨fun z m' => sub_eq_zero.1 (aux_sym_8406 ((toLin'.toLinearMap ∘ₗ aux_sym_5248 D.L ℂ).compr₂ (aux_sym_6249 ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (aux_sym_6249 ρ ℂ) (aux_sym_6249 ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (aux_sym_6249 ρ ℂ) (aux_sym_6249 ρ ℂ)).flip))
    (fun x a z c => ?_) x m z m'), fun e τ' => ?_⟩, fun x m e => aux_lem_24476 fun φ => i (aux_lem_3956.1 m φ) (zero_mem U) ?_⟩
  · change aux_sym_6249 ρ ℂ (ad D.L ℂ _ *ᵥ _) - (aux_sym_6249 ρ ℂ _ * aux_sym_6249 ρ ℂ _ - aux_sym_6249 ρ ℂ _ * aux_sym_6249 ρ ℂ _) = 0
    rw [complex_eq_lem_413, q, q, q, (b x a).2 z c, map_sub, map_mul, map_mul, sub_self]
  · have aux_sym_1252 : ∀ x, aux_sym_5816 (r x) = aux_sym_6249 ρ ℂ (aux_sym_135 x) := fun x => (congrArg aux_sym_5816 ((aux_lem_31391 (U := ⊤) (W := LinearMap.eqLocus r (aux_sym_6249 ρ ℝ))).2
      (fun x _ => (r1 x).trans (aux_eq_lem_11698 ρ x).symm) aux_lem_29828)).trans (complex_eq_lem_393 ρ x).symm
    have k : aux_sym_5816 (aux_sym_9078.aux_sym_822 τ) * aux_sym_6249 ρ ℂ x - aux_sym_6249 ρ ℂ x * aux_sym_5816 (aux_sym_9078.aux_sym_822 τ) = (2 : ℂ) • aux_sym_6249 ρ ℂ (D.aux_sym_905 y *ᵥ x) :=
      aux_lem_4604 (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ (aux_sym_5816 (aux_sym_9078.aux_sym_822 τ)) - LinearMap.mulRight ℂ (aux_sym_5816 (aux_sym_9078.aux_sym_822 τ))) ∘ₗ aux_sym_6249 ρ ℂ)
        ((2 : ℂ) • aux_sym_6249 ρ ℂ ∘ₗ (D.aux_sym_905 y).mulVecLin)) (fun x a => by
          have := congrArg aux_sym_5816 (r2 _ (aux_sym_7515 a))
          rw [two_smul, map_sub, map_mul, map_mul, map_add, aux_sym_1252, aux_sym_1252, complex_eq_lem_619, ← two_smul ℂ] at this
          exact this) m
    have h_step_28263 : D.aux_sym_905 y * D.aux_sym_905 y ^ 2 = -D.aux_sym_905 y := (pow_succ' _ 2).symm.trans (complex_eq_lem_155 (aux_mem_lem_2605 t.1.1))
    obtain ⟨c, c0, c1⟩ : ∃ c : ℂ, c ≠ 0 ∧ D.aux_sym_905 y *ᵥ x = c • x := by
      refine e.elim (fun e => ⟨I, I_ne_zero, ?_⟩) fun e => ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩ <;>
        rw [← e, mulVec_mulVec, ← smul_mulVec] <;> congr 1 <;>
        simp only [AuxStruct54.aux_sym_68, AuxStruct54.pm, mul_neg, mul_smul_comm, mul_add, mul_sub, h_step_28263, ← pow_two] <;>
        match_scalars <;> ring_nf <;> norm_num
    rw [c1, map_smul, smul_smul] at k
    rw [show aux_sym_6249 ρ ℂ (τ' ∘ x) = τ'.toRingHom.mapMatrix (aux_sym_6249 ρ ℂ x) by
      ext; simp [aux_sym_6249, Fintype.linearCombination_apply, Matrix.sum_apply], ← map_pow,
      aux_sym_7449 (by rw [← map_mul, aux_eq_lem_3453 s, map_neg, map_one]) (mul_ne_zero two_ne_zero c0) k, map_zero]
  rw [map_zero, pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext i j
  have := congrArg φ (congrFun (congrFun e i) j)
  simp only [aux_sym_6249, Fintype.linearCombination_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, map_apply, smul_eq_mul,
    mul_comm (x _), ← Rat.smul_def, map_smul, Matrix.zero_apply, map_zero] at this
  simpa [Matrix.sum_apply, mul_comm] using this
theorem ex (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) : ∃ 𝔢 U, AuxNs998 (D := D) y U 𝔢 := by
  obtain ⟨U, ⟨n, l, m, σ, s, i⟩, aux_sym_4537⟩ := wellFounded_gt.has_min {U : aux_sym_5898 D.n | D.aux_sym_5787 U y ∧ U ≤ D.aux_sym_1508 (D.aux_decl_364 y) ∧
    ∃ (m : ℕ) (σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ), aux_sym_1043 y U σ ∧ Set.InjOn σ (aux_sym_13 U)} ⟨⊥, aux_sym_9307 hy bot_le (by simp), bot_le,
      aux_sym_5458.aux_decl_68 (E := ℂ) (σ := 0) (fun _ _ => by simp) fun _ a _ => aux_lem_24476 (aux_lem_3956.1 a)⟩
  refine ⟨_, U, ⟨aux_sym_10867 (aux_lem_29613 (aux_lem_7577 hy) (aux_sym_3558 hy) n) inf_le_left, inf_le_left.trans (aux_sym_3558 hy), fun V l' n0 g ρ τ r => ?_⟩,
    aux_sym_10867 n l, split (aux_lem_7577 hy) (aux_sym_3558 hy) n (aux_le_lem_3419 n.2.1) l, inf_le_right, m, σ, s, i⟩
  have d : ∀ v ∈ U, v ∈ V → v = 0 := fun v a b => aux_sym_2866 n l a (l' b).2
  have aux_sym_1247 := sup_le l (l'.trans inf_le_left)
  obtain ⟨f, f1⟩ := LinearMap.exists_leftInverse_of_injective ((aux_sym_13 V).mkQ ∘ₗ (aux_sym_13 U).subtype) (LinearMap.ker_eq_bot'.2
    fun x e => Subtype.ext (aux_lem_24476 fun φ => d _ (aux_lem_3956.1 x.2 φ) (aux_lem_3956.1 ((Quotient.mk_eq_zero _).1 e) φ)))
  obtain ⟨π, p⟩ : ∃ π : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_3583 D.n ℂ, ∀ a ∈ aux_sym_13 U, ∀ b ∈ aux_sym_13 V, π (a + b) = a :=
    ⟨(aux_sym_13 U).subtype ∘ₗ f ∘ₗ (aux_sym_13 V).mkQ, fun a c b e => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, map_add, mkQ_apply _ b, (Quotient.mk_eq_zero _).2 e, add_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun f1 ⟨a, c⟩)⟩
  have p' : ∀ b ∈ aux_sym_13 V, ∀ a ∈ aux_sym_13 U, (1 - π) (b + a) = b := fun b e a c => by
    rw [add_comm, LinearMap.sub_apply, p a c b e]; exact add_sub_cancel_left a b
  have s1 := aux_sym_5458.ext (σ := σ) s n r.1.1 (l'.trans inf_le_right) p
  have s2 := (aux_lem_29 r).1.ext r.1.1 n (fun u a => aux_iff_lem_1823.2 fun v b => by rw [aux_eq_lem_10312, aux_iff_lem_1823.1 (l' b).2 u a, neg_zero]) p'
  rw [sup_comm] at s2
  refine aux_sym_4537 (U ⊔ V) ⟨aux_sym_9307 hy (aux_sym_1247.trans (aux_sym_3558 hy)) fun x a => sup_le (c := (U ⊔ V).comap (ad D.L ℚ x).mulVecLin)
    (fun v c => mem_sup_left (aux_sym_407 n x a v c)) fun v c => mem_sup_right (aux_sym_407 r.1.1 x a v c), aux_sym_1247,
    aux_sym_5458.aux_decl_68 (σ := (σ ∘ₗ π).prod (aux_sym_6249 ρ ℂ ∘ₗ (1 - π))) (fun x a => ⟨fun z b => Prod.ext ((s1 x a).1 z b) ((s2 x a).1 z b),
      fun e τ => Prod.ext ((s1 x a).2 e τ) ((s2 x a).2 e τ)⟩) fun x c e => ?_⟩
    (left_lt_sup.2 fun c => n0 (eq_bot_iff.2 fun v a => d v (c a) a))
  obtain ⟨a, aux_sym_9440, b, aux_sym_9404, rfl⟩ := mem_sup.1 (aux_lem_30431 c)
  have e1 : σ (π (a + b)) = σ 0 := (congrArg Prod.fst e).trans σ.map_zero.symm
  have e2 : aux_sym_6249 ρ ℂ ((1 - π) (a + b)) = 0 := congrArg Prod.snd e
  rw [p a aux_sym_9440 b aux_sym_9404] at e1
  rw [add_comm, p' b aux_sym_9404 a aux_sym_9440] at e2
  rw [i aux_sym_9440 (zero_mem _) e1, (aux_lem_29 r).2 b aux_sym_9404 e2, add_zero]

end aux_sym_6671.aux_sym_3199.AuxNs176
