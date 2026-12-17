import Proofs.Polynomial.PolyMatrixTraceIff
import Proofs.Polynomial.PolyMatrixSubmodule18
import Proofs.Matrix.MatrixLinearMapAlgHomMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_3199 Polynomial
open Lie (aux_sym_1028)
open scoped ComplexOrder
def aux_sym_2733 (c c' : ℕ) (t : ℂ) : Prop := ∃ a : ℕ, a ≤ c' ∧ c * t = a
theorem of_complex_lem_401 {c c' d e : ℕ} {t : ℂ} (h : aux_sym_2733 c c' (t * d)) (d0 : 0 < d) (d1 : d ≤ e) : aux_sym_2733 (c * e.factorial) (c' * e.factorial) t := by
  obtain ⟨a, a1, a2⟩ := h
  obtain ⟨j, k⟩ := Nat.dvd_factorial d0 d1
  exact ⟨a * j, Nat.mul_le_mul a1 (k ▸ Nat.le_mul_of_pos_left j d0), by rw [k]; push_cast; linear_combination j * a2⟩
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c c' : ℕ}
theorem trace_card_of_matrix_lem {s : Matrix ι ι ℂ} (h : ∀ (t : ℂ) v, v ≠ 0 → s *ᵥ v = t • v → aux_sym_2733 c c' t) (c0 : 0 < c) :
    aux_sym_2733 c (Fintype.card ι * c') s.trace := by
  have k : ∀ (t : ℂ) v, v ≠ 0 → ((c : ℂ) • s) *ᵥ v = t • v → ∃ a : ℕ, a ≤ c' ∧ (a : ℂ) = t := fun t v v0 e => by
    have aux_sym_1305 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    obtain ⟨l, rfl⟩ : ∃ l, t = c * l := ⟨_, (mul_inv_cancel_left₀ aux_sym_1305 t).symm⟩
    rw [smul_mulVec, mul_smul] at e
    exact (h l v v0 (smul_right_injective _ aux_sym_1305 e)).imp fun a b => ⟨b.1, b.2.symm⟩
  obtain ⟨a, e⟩ := aux_mem_lem_2491 (Nat.castRingHom ℂ).rangeS.toAddSubmonoid fun t v a b => (k t v a b).imp fun _ c => c.2
  have := aux_lem_12023 (r := c') fun t v a b => by obtain ⟨a', b', rfl⟩ := k t v a b; simpa using b'
  replace e : (a : ℂ) = _ := e
  rw [← e, Complex.norm_natCast] at this
  exact ⟨a, by exact_mod_cast this, by rw [e, trace_smul, smul_eq_mul]⟩
theorem aux_sym_9911 {x : Matrix ι ι ℚ} (h : ∀ (t : ℂ) v, v ≠ 0 → aux_sym_7848 ℂ x *ᵥ v = t • v → aux_sym_2733 c c' t) (c0 : 0 < c)
    (n : ∀ w : Matrix ι ι ℚ, x * (x * w) = 0 → x * w = 0) (Γ : Subring ℚ) (m : x ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ c' → (a : ℚ)⁻¹ ∈ Γ) : ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ x * (1 - y * x) = 0 := by
  let S : Submonoid ℚ[X] :=
    { carrier := {p | ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ aeval x p = 1 - y * x}
      one_mem' := ⟨0, zero_mem _, zero_mem _, by simp⟩
      mul_mem' := fun ⟨y, a, b, e⟩ ⟨y', a', b', e'⟩ => ⟨y + y' - y * x * y', sub_mem (add_mem a a') (mul_mem (mul_mem a m) a'),
        sub_mem (add_mem b b') (mul_mem (mul_mem b (Algebra.self_mem_adjoin_singleton _ _)) b'), by
          rw [map_mul, e, e']; noncomm_ring⟩ }
  obtain ⟨p, p1, p2⟩ : ∃ p ∈ S, ∀ t, aux_sym_2733 c c' t → aeval t (X * p) = 0 := by
    refine ⟨∏ a ∈ Finset.range (c' + 1), (1 - C ((c : ℚ) * (a : ℚ)⁻¹) * X), S.prod_mem fun a k =>
      ⟨algebraMap ℚ _ ((c : ℚ) * (a : ℚ)⁻¹), fun i j => ?_, algebraMap_mem _ _, by rw [map_sub, map_mul, aeval_C, aeval_X, map_one]⟩,
      fun t ⟨a, a1, a2⟩ => ?_⟩
    · rw [algebraMap_matrix_apply]; split_ifs
      exacts [Γ.mul_mem (natCast_mem Γ c) (u a (Nat.le_of_lt_succ (Finset.mem_range.1 k))), zero_mem _]
    rw [map_mul, aeval_X, map_prod]
    by_cases z : t = 0
    · rw [z, zero_mul]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le a1)) ?_)
    have : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_one, map_inv₀, map_natCast, ← a2]; field_simp; ring
  obtain ⟨y, a, b, e⟩ := S.pow_mem p1 (Fintype.card ι)
  refine ⟨y, a, b, ?_⟩
  have := card_aeval_eq_zero_of_poly_lem (X := aux_sym_7848 ℂ x) (p := (X * p).map (algebraMap ℚ ℂ)) fun t v v0 k => by rw [eval_map_algebraMap, p2 t (h t v v0 k)]
  rw [← Polynomial.map_pow, aeval_map_algebraMap] at this
  replace this := (map_eq_zero_iff _ (Matrix.map_injective (algebraMap ℚ ℂ).injective)).1
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix x _).symm.trans this)
  rw [mul_pow, map_mul, e, aeval_X_pow] at this
  generalize 1 - y * x = w, Fintype.card ι = k at this
  induction k generalizing w with
  | zero => rw [pow_zero, one_mul] at this; rw [this, mul_zero]
  | succ k ih => exact n w (ih _ (by rw [← mul_assoc, ← pow_succ, this]))
end
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n}
structure aux_sym_2950 (U : aux_sym_5898 D.n) {κ : Type} [Fintype κ] (x x' : κ → aux_sym_3583 D.n ℂ) : Prop where
  m : ∀ j, x j ∈ aux_sym_13 U ∧ x' j ∈ aux_sym_13 U
  e : ∀ a ∈ aux_sym_13 U, ∑ j, (a ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ x' j) • x j = a ∧ ∑ j, (a ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ x j) • x' j = a
theorem aux_sym_2950.aux_sym_2220 {κ κ' N : Type} [Fintype κ] [Fintype κ'] [AddCommGroup N] [Module ℂ N] {x x' : κ → aux_sym_3583 D.n ℂ} {u u' : κ' → aux_sym_3583 D.n ℂ}
    (f : aux_sym_2950 U x x') (g : aux_sym_2950 U u u') (φ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_3583 D.n ℂ →ₗ[ℂ] N) {A B : aux_sym_3583 D.n ℂ → aux_sym_3583 D.n ℂ}
    (h : ∀ a ∈ aux_sym_13 U, A a ∈ aux_sym_13 U ∧ B a ∈ aux_sym_13 U) (k : ∀ a b, A a ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ b = B b ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ a) :
    ∑ j, φ (A (x j)) (x' j) = ∑ j, φ (u j) (B (u' j)) := by
  have h1 : ∀ j, φ (A (x j)) (x' j) = ∑ l, (A (x j) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun j => by
    conv_lhs => rw [← (g.e _ (h _ (f.m j).1).1).1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∀ l, φ (u l) (B (u' l)) = ∑ j, (A (x j) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun l => by
    conv_lhs => rw [← (f.e _ (h _ (g.m l).2).2).2]
    simp only [map_sum, map_smul, k]
  simp only [h1, h2]; exact Finset.sum_comm
theorem aux_lem_10805 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.AuxNs458 U y) {W : Submodule ℂ (aux_sym_3583 D.n ℂ)}
    (w : Lie.Sub D.L W) (s : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ W, τ ∘ x ∈ W) (p : ∀ x ∈ aux_sym_4713 U ⊓ D.pp y, aux_sym_135 x ∈ W) : aux_sym_13 U ≤ W := by
  obtain ⟨U', u⟩ : ∃ U' : aux_sym_5898 D.n, ∀ x, x ∈ U' ↔ aux_sym_135 (aux_sym_8218 x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [complex_eq_lem_441]; rfl⟩
  have d : W ≤ aux_sym_13 U' := aux_decl_209 fx s fun q a => by rw [← complex_eq_lem_441] at a ⊢; exact aux_sym_3800.2 (aux_sym_7515 ((u q).2 a))
  refine aux_lem_4604 fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => aux_sym_3800.1 (d (p x a))) a)
  rw [← aux_eq_lem_7051, complex_eq_lem_619]; exact w _ ((u x).1 a) _ ((u z).1 b)
def linearMapComplexDef_12 (n : ℕ) : aux_sym_3583 n ℝ →ₗ[ℝ] aux_sym_3583 n ℂ := ofRealAm.toLinearMap.compLeft _
theorem mem_of_submodule_linear_map_lem_15 (d : D.aux_sym_1508 U = U) {M : Type} [AddCommGroup M] [Module ℂ M] (f : aux_sym_3583 D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M}
    (h : ∀ x ∈ aux_sym_13 U, ∀ z ∈ aux_sym_13 U, f (aux_sym_1028 D.L ℂ x z) ∈ W) : ∀ x ∈ aux_sym_13 U, f x ∈ W := fun _ a =>
  aux_lem_4604 (W := W.comap f) (fun x b => aux_sym_10098 d (linearMapComplexDef_12 _) (W := W.comap f)
    (fun x b z c => (congrArg (f · ∈ W) (complex_eq_lem_619 x z)).mpr (h _ (aux_sym_3800.2 b) _ (aux_sym_3800.2 c))) _ (aux_sym_7515 b)) a
theorem eq_of_complex_lem_67 (t : D.aux_sym_5787 U y) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (R : aux_sym_3583 D.n ℂ →ₗ[ℂ] Matrix ι κ ℂ)
    (R' : aux_sym_3583 D.n ℂ →ₗ[ℂ] Matrix κ ι ℂ) {H : Matrix ι ι ℂ}
    (h : ∀ x ∈ aux_sym_4713 U, (R (aux_sym_135 x))ᴴ * H = R' (aux_sym_135 (aux_sym_2332 D.L y *ᵥ x))) : ∀ x ∈ aux_sym_13 U, ∃ z ∈ aux_sym_13 U, (R x)ᴴ * H = R' z := fun x b => by
  induction b using Submodule.span_induction with
  | mem _ b => obtain ⟨x, b, rfl⟩ := b; exact ⟨_, aux_sym_3800.2 (aux_mem_lem_908 t _ (aux_sym_7515 b)), h _ (aux_sym_7515 b)⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨Y, p, p'⟩ := p
    obtain ⟨Z, q, q'⟩ := q
    exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, Matrix.add_mul, p', q', map_add]⟩
  | smul c _ _ p =>
    obtain ⟨Y, p, p'⟩ := p
    exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, Matrix.smul_mul, p', map_smul]⟩
theorem aux_eq_lem_8102 (h : y ∈ D.X) (x : aux_sym_3583 D.n ℝ) : (ad D.L ℝ x)ᵀ * D.aux_sym_6532 y = -(D.aux_sym_6532 y * ad D.L ℝ (aux_sym_2332 D.L y *ᵥ x)) := by
  have h_step_28263 := (aux_mem_lem_2605 h).1
  change _ * -(_ * aux_sym_2332 D.L y) = -(-(_ * aux_sym_2332 D.L y) * _)
  rw [mul_neg, ← mul_assoc, aux_eq_lem_351, neg_mul, neg_mul, mul_assoc, mul_assoc, aux_lem_19859 h_step_28263, mulVec_mulVec, aux_eq_lem_5418 h_step_28263, one_mulVec]
section
variable (t : D.aux_sym_5787 U y) (d : D.aux_sym_1508 U = U) {κ : Type} [Fintype κ] {x x' : κ → aux_sym_3583 D.n ℂ} (f : aux_sym_2950 U x x')
include f
theorem aux_sym_2950.aux_sym_115 {a b : aux_sym_3583 D.n ℂ} (m : a ∈ aux_sym_13 U) (m' : b ∈ aux_sym_13 U) (h : ∀ z ∈ aux_sym_13 U, a ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ z = b ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ z) :
    a = b := by
  rw [← (f.e a m).1, ← (f.e b m').1]; simp only [(f.e b m').1, h _ (f.m _).2]
include t d
theorem eq_zero_of_complex_lem_47 {I : Set (aux_sym_3583 D.n ℂ)} (aux_sym_7635 : I ⊆ aux_sym_13 U) (aux_sym_4725 : ∀ z ∈ aux_sym_13 U, ∀ a ∈ I, ad D.L ℂ z *ᵥ a ∈ I)
    (aux_sym_5959 : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0) {a : aux_sym_3583 D.n ℂ} (m : a ∈ I) : a = 0 := by
  have p := of_matrix_lem_20 (aux_mem_lem_2605 t.1).2
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := eq_of_complex_lem_67 t (aux_sym_5248 D.L ℂ) (-LinearMap.mulLeft ℂ (aux_sym_5816 (D.aux_sym_6532 y)) ∘ₗ aux_sym_5248 D.L ℂ) (H := aux_sym_5816 (D.aux_sym_6532 y)) (fun x _ => by
    change (ad D.L ℂ _)ᴴ * _ = -(_ * ad D.L ℂ _)
    rw [complex_eq_lem_106, complex_eq_lem_106]
    exact (congrArg (· * _) (eq_of_matrix_lem_864 (ad D.L ℝ x))).trans (by rw [← map_mul, aux_eq_lem_8102 t.1, map_neg, map_mul]; rfl)) a (aux_sym_7635 m)
  change (ad D.L ℂ a)ᴴ * _ = -(_ * ad D.L ℂ b) at aux_sym_6691
  change (aux_sym_5816 (D.aux_sym_6532 y)).PosDef at p
  generalize aux_sym_5816 (D.aux_sym_6532 y) = H at p aux_sym_6691
  have k : ∀ {A B : aux_sym_5046 D.n ℂ} {u}, Aᴴ * H = -(H * B) → B *ᵥ A *ᵥ u = 0 → A *ᵥ u = 0 := fun e z => by_contra fun n =>
    (p.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e, neg_mulVec, ← mulVec_mulVec, z]; simp)
  have aux_sym_5404 : (ad D.L ℂ b)ᴴ * H = -(H * ad D.L ℂ a) := by
    simpa [p.1.eq, neg_eq_iff_eq_neg] using (congrArg conjTranspose aux_sym_6691).symm
  refine f.aux_sym_115 (aux_sym_7635 m) (zero_mem _) fun z c => ?_
  rw [zero_dotProduct]
  refine mem_of_submodule_linear_map_lem_15 d ((dotProductBilin ℂ ℂ a) ∘ₗ (aux_sym_9261 D.L ℂ).mulVecLin) (W := ⊥) (fun z c w _ => ?_) z c
  have : ad D.L ℂ a *ᵥ z = 0 := k aux_sym_6691 (k aux_sym_5404 (by
    rw [aux_eq_lem_10312 a z, mulVec_neg, mulVec_neg, aux_sym_5959 a m _ (aux_sym_4725 b aux_sym_8407 _ (aux_sym_4725 z c a m)), neg_zero]))
  change a ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ad D.L ℂ z *ᵥ w = 0
  rw [← neg_eq_zero, ← aux_eq_lem_8861, aux_eq_lem_10312, this]; simp
end
variable (U) in
def AuxStruct245 : Subalgebra ℂ (aux_sym_5046 D.n ℂ) where
  carrier := {s | ∀ x ∈ aux_sym_13 U, s *ᵥ x ∈ aux_sym_13 U ∧ ∀ z ∈ aux_sym_13 U, s *ᵥ ad D.L ℂ z *ᵥ x = ad D.L ℂ z *ᵥ s *ᵥ x}
  mul_mem' a b x m := by
    simp only [← mulVec_mulVec]; exact ⟨(a _ (b x m).1).1, fun z c => by rw [(b x m).2 z c, (a _ (b x m).1).2 z c]⟩
  add_mem' a b x m := by
    simp only [add_mulVec, mulVec_add]; exact ⟨add_mem (a x m).1 (b x m).1, fun z c => by rw [(b x m).2 z c, (a x m).2 z c]⟩
  algebraMap_mem' c x m := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, mulVec_smul]
    exact ⟨Submodule.smul_mem _ _ m, fun _ _ => trivial⟩
theorem complex_eq_lem_345 {s : aux_sym_5046 D.n ℂ} (h : s ∈ AuxStruct245 U) {x z : aux_sym_3583 D.n ℂ} (a : x ∈ aux_sym_13 U) (b : z ∈ aux_sym_13 U) :
    ad D.L ℂ (s *ᵥ x) *ᵥ z = s *ᵥ ad D.L ℂ x *ᵥ z := by rw [aux_eq_lem_10312, ← (h x a).2 z b, aux_eq_lem_10312 x, mulVec_neg]
def aux_decl_57 (n : ℕ) := n ^ 5 * n.factorial ^ 2

variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.AuxNs458 U y) (d : D.aux_sym_1508 U = U) {a : aux_sym_3583 D.n ℝ}
  (a1 : a ∈ aux_sym_4713 U) (a2 : ∀ x ∈ aux_sym_4713 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {x x' : κ → aux_sym_3583 D.n ℂ} (f : aux_sym_2950 U x x') {R : aux_sym_3583 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
  (r : ∀ x ∈ aux_sym_13 U, ∀ z ∈ aux_sym_13 U, R (aux_sym_1028 D.L ℂ x z) = R x * R z - R z * R x)
include d t r in
theorem aux_sym_1134 {ν : aux_sym_3583 D.n ℂ} (m : ν ∈ aux_sym_13 U) (h : ∀ x ∈ aux_sym_13 U, aux_sym_1028 D.L ℂ ν (aux_sym_1028 D.L ℂ ν (aux_sym_1028 D.L ℂ ν x)) = aux_sym_1028 D.L ℂ ν x) :
    ∃ k : ℕ, k ≤ aux_decl_57 (Fintype.card ι) ∧ (Fintype.card ι).factorial ^ 2 * (R ν * R ν).trace = k ∧
      (k = 0 → ∀ (l : ℂ) v, v ≠ 0 → R ν *ᵥ v = l • v → l = 0) := by
  have s := aux_sym_2353 t.1.2.1 ν m
  refine trace_complex_ne_zero_lem (𝒴 := R '' aux_sym_13 U) (mem_of_submodule_linear_map_lem_15 d R (fun x b z c => Submodule.subset_span ?_) ν m) ?_
  · exact ⟨_, ⟨x, b, rfl⟩, _, ⟨z, c, rfl⟩, (r x b z c).symm⟩
  · rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
    rw [← r ν m x b, ← r ν m _ (s x b), ← r ν m _ (s _ (s x b)), h x b]
include fx t a1 a2 in
theorem aux_sym_344 {e : aux_sym_5046 D.n ℂ} (e1 : e ∈ AuxStruct245 U) (e2 : e * e = e) {v : aux_sym_3583 D.n ℂ} (v1 : v ∈ aux_sym_13 U) (v0 : e *ᵥ v ≠ 0) :
    ∃ ν ∈ aux_sym_13 U, e *ᵥ ν = ν ∧ (∀ x ∈ aux_sym_13 U, aux_sym_1028 D.L ℂ ν (aux_sym_1028 D.L ℂ ν (aux_sym_1028 D.L ℂ ν x)) = aux_sym_1028 D.L ℂ ν x) ∧
      ∃ x ∈ aux_sym_13 U, aux_sym_1028 D.L ℂ ν x ≠ 0 := by
  have s := aux_sym_2353 t.1.2.1
  have aux_sym_741 := Submodule.smul_mem _ I (aux_sym_3800.2 a1)
  have a3 : ∀ z ∈ aux_sym_13 U, aux_sym_1028 D.L ℂ (I • aux_sym_135 a) z = I • D.aux_sym_905 y *ᵥ z := fun z b => by
    rw [aux_sym_1028, aux_sym_8511, smul_mulVec]
    exact congrArg _ (aux_lem_4604 (W := LinearMap.eqLocus (ad D.L ℂ (aux_sym_135 a)).mulVecLin (D.aux_sym_905 y).mulVecLin)
      (fun x b => (complex_eq_lem_619 _ _).symm.trans ((congrArg aux_sym_135 (a2 _ (aux_sym_7515 b))).trans (complex_eq_lem_619 _ _))) b)
  have aux_sym_10146 : ∀ x ∈ aux_sym_13 U, aux_sym_1028 D.L ℂ (I • aux_sym_135 a) (aux_sym_1028 D.L ℂ (I • aux_sym_135 a) (aux_sym_1028 D.L ℂ (I • aux_sym_135 a) x)) = aux_sym_1028 D.L ℂ (I • aux_sym_135 a) x := fun x b => by
    rw [a3 _ (s _ aux_sym_741 _ (s _ aux_sym_741 x b)), a3 _ (s _ aux_sym_741 x b), a3 x b, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_mulVec,
      mulVec_mulVec, ← pow_three', AuxStruct54.aux_sym_905, complex_eq_lem_155 (aux_mem_lem_2605 t.1.1), neg_mulVec]
    match_scalars; linear_combination -I * I_mul_I
  generalize I • aux_sym_135 a = μ at aux_sym_741 a3 aux_sym_10146
  by_contra! z
  replace z : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ aux_sym_13 U, e *ᵥ (τ ∘ aux_sym_1028 D.L ℂ μ x) = 0 := fun τ x b => by
    have m := mem_of_ring_hom_complex_lem_6 τ aux_sym_741
    rw [aux_eq_lem_10829, aux_sym_1028, ← complex_eq_lem_345 e1 m (mem_of_ring_hom_complex_lem_6 τ b)]
    refine z _ (e1 _ m).1 (by rw [mulVec_mulVec, e2]) (fun x b => ?_) _ (mem_of_ring_hom_complex_lem_6 τ b)
    have := congrArg (τ ∘ ·) (aux_sym_10146 _ (mem_of_ring_hom_complex_lem_6 τ.symm b))
    simp only [aux_eq_lem_10829, show τ ∘ τ.symm ∘ x = x from funext fun _ => τ.apply_symm_apply _] at this
    have k : ∀ x ∈ aux_sym_13 U, aux_sym_1028 D.L ℂ (e *ᵥ (τ ∘ μ)) (e *ᵥ x) = e *ᵥ aux_sym_1028 D.L ℂ (τ ∘ μ) x := fun x b => by
      rw [aux_sym_1028, aux_sym_1028, complex_eq_lem_345 e1 m (e1 x b).1, ← (e1 x b).2 _ m, mulVec_mulVec, e2]
    rw [show aux_sym_1028 D.L ℂ _ x = e *ᵥ aux_sym_1028 D.L ℂ (τ ∘ μ) x from complex_eq_lem_345 e1 m b, k _ (s _ m x b), k _ (s _ m _ (s _ m x b)), this]
  let K : Submodule ℂ (aux_sym_3583 D.n ℂ) :=
    { carrier := {x | x ∈ aux_sym_13 U ∧ ∀ τ : ℂ ≃+* ℂ, e *ᵥ (τ ∘ x) = 0}
      zero_mem' := ⟨zero_mem _, fun τ => by rw [show τ ∘ (0 : aux_sym_3583 D.n ℂ) = 0 from funext fun _ => map_zero τ, mulVec_zero]⟩
      add_mem' := fun {x z} a b => ⟨add_mem a.1 b.1, fun τ => by
        rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, mulVec_add, a.2, b.2, add_zero]⟩
      smul_mem' := fun c x a => ⟨Submodule.smul_mem _ _ a.1, fun τ => by
        rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, mulVec_smul, a.2, smul_zero]⟩ }
  refine v0 ((aux_lem_10805 fx t (W := K) (fun x b w c => ⟨s x b.1 w c.1, fun τ => ?_⟩)
    (fun τ x b => ⟨mem_of_ring_hom_complex_lem_6 τ b.1, fun τ' => b.2 (τ.trans τ')⟩) (fun x b => ⟨aux_sym_3800.2 b.1, fun τ => ?_⟩) v1).2 (.refl ℂ))
  · rw [aux_eq_lem_10829, aux_sym_1028, (e1 _ (mem_of_ring_hom_complex_lem_6 τ c.1)).2 _ (mem_of_ring_hom_complex_lem_6 τ b.1), c.2, mulVec_zero]
  · have o := Submodule.smul_mem _ I (aux_sym_3800.2 (aux_sym_10238 t.1.2.2 x b.1))
    rw [← z τ _ o, a3 _ o, mulVec_smul, AuxStruct54.aux_sym_905, complex_eq_lem_106, ← eq_of_matrix_lem_759, aux_eq_lem_12914 t.1.1 b.2, smul_smul, I_mul_I,
      show aux_sym_135 (-x) = -aux_sym_135 x from funext fun _ => ofReal_neg _, neg_smul_neg, one_smul]
include fx t d a1 a2 f r
theorem aux_sym_1110 : aux_sym_2733 ((Fintype.card ι).factorial ^ 2 * (aux_decl_57 D.n).factorial)
    (D.n * (aux_decl_57 (Fintype.card ι) * D.n.factorial ^ 2 * (aux_decl_57 D.n).factorial)) (∑ j, R (x j) * R (x' j)).trace := by
  have aux_sym_6682 := aux_sym_2353 t.1.2.1
  obtain ⟨s, s1, s2⟩ : ∃ s : aux_sym_5046 D.n ℂ, (∀ v, s *ᵥ v = ∑ j, (R (x j) * R v).trace • x' j) ∧
      s.trace = (∑ j, R (x j) * R (x' j)).trace := ⟨LinearMap.toMatrix' (∑ j, (traceLinearMap ι ℂ ℂ ∘ₗ
        LinearMap.mulLeft ℂ (R (x j)) ∘ₗ R).smulRight (x' j)), fun v => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; simp, by
      rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']; simp [LinearMap.trace_smulRight]⟩
  have aux_sym_10448 : ∀ v, s *ᵥ v ∈ aux_sym_13 U := fun v => s1 v ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (f.m j).2
  have sk : ∀ v, ∀ z ∈ aux_sym_13 U, (s *ᵥ v) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ z = (R z * R v).trace := fun v z c => by
    conv_rhs => rw [← (f.e z c).1]
    simp only [s1, sum_dotProduct, smul_dotProduct, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul,
      smul_eq_mul, aux_eq_lem_3627 z, mul_comm (trace _)]
  have sc : s ∈ AuxStruct245 U := fun v b => ⟨aux_sym_10448 v, fun z c => f.aux_sym_115 (aux_sym_10448 _) (aux_sym_6682 z c _ (aux_sym_10448 v)) fun w e => by
    rw [sk _ w e, aux_eq_lem_8861, sk v (ad D.L ℂ z *ᵥ w) (aux_sym_6682 z c w e), show R (_ *ᵥ v) = _ from r z c v b, show R (_ *ᵥ w) = _ from r z c w e,
      ← aux_sym_1026, ← trace_neg, ← neg_mul, neg_sub]⟩
  rw [← s2]
  simpa only [Fintype.card_fin] using trace_card_of_matrix_lem (s := s) (c := (Fintype.card ι).factorial ^ 2 * (aux_decl_57 D.n).factorial)
    (c' := aux_decl_57 (Fintype.card ι) * D.n.factorial ^ 2 * (aux_decl_57 D.n).factorial) (fun l v v0 h => by
    by_cases aux_sym_7933 : l = 0
    · exact ⟨0, Nat.zero_le _, by simp [aux_sym_7933]⟩
    have v1 : v ∈ aux_sym_13 U := (Submodule.smul_mem_iff _ aux_sym_7933).1 (h ▸ aux_sym_10448 v)
    have n1 := sub_mem sc ((AuxStruct245 U).smul_mem (one_mem _) l)
    have aux_sym_6544 : ∀ v, (s - l • 1) *ᵥ v = 0 ↔ s *ᵥ v = l • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    generalize s - l • 1 = n at n1 aux_sym_6544
    obtain ⟨e, e1, e2, aux_sym_7858, w, -, aux_sym_755⟩ := aux_sym_1480 n
    replace e1 : e ∈ AuxStruct245 U := Algebra.adjoin_le (Set.singleton_subset_iff.2 n1) e1
    obtain ⟨ν, m, aux_sym_5336, aux_sym_5555, u, u1, aux_sym_8753⟩ := aux_sym_344 fx t a1 a2 e1 e2 v1 (by
      rwa [eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 aux_sym_755), sub_mulVec, one_mulVec, ← mulVec_mulVec, (aux_sym_6544 v).2 h, mulVec_zero, sub_zero])
    have aux_sym_1186 : ∀ k, (∀ v ∈ aux_sym_13 U, (n ^ (k + 1) * e) *ᵥ v = 0) → n *ᵥ ν = 0 := fun k => by
      induction k with
      | zero => exact fun z => by rw [← aux_sym_5336, mulVec_mulVec, ← z ν m, zero_add, pow_one]
      | succ k ih =>
        have o := mul_mem (pow_mem n1 (k + 1)) e1
        refine fun z => ih fun v b => eq_zero_of_complex_lem_47 t.1 d f (I := (n ^ (k + 1) * e).mulVec '' aux_sym_13 U) ?_ ?_ ?_ ⟨v, b, rfl⟩
        · rintro _ ⟨v, b, rfl⟩; exact (o v b).1
        · rintro w c _ ⟨v, b, rfl⟩; exact ⟨_, aux_sym_6682 w c v b, (o v b).2 w c⟩
        · rintro _ ⟨v, b, rfl⟩ _ ⟨w, c, rfl⟩
          have o' := (mul_mem (pow_mem n1 k) e1 v b).1
          nth_rw 1 [pow_succ']
          rw [mul_assoc, ← mulVec_mulVec v n, complex_eq_lem_345 n1 o' (o w c).1, (n1 _ (o w c).1).2 _ o', mulVec_mulVec w n, ← mul_assoc,
            ← pow_succ', z w c, mulVec_zero]
    obtain ⟨i, aux_sym_7635, aux_sym_4725, -⟩ := aux_sym_1134 t d r m aux_sym_5555
    obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := aux_sym_1134 t d (R := aux_sym_5248 D.L ℂ) (fun x _ z _ => aux_eq_lem_5927 x z) m aux_sym_5555
    rw [Fintype.card_fin] at aux_sym_7167 aux_sym_4350
    refine of_complex_lem_401 ⟨i * D.n.factorial ^ 2, Nat.mul_le_mul_right _ aux_sym_7635, ?_⟩ (Nat.pos_of_ne_zero fun aux_sym_3336 => aux_sym_8753 ?_) aux_sym_7167
    · rw [← sk ν ν m, (aux_sym_6544 ν).1 (aux_sym_1186 _ fun v _ => by rw [pow_succ', mul_assoc, aux_sym_7858, mul_zero, zero_mulVec]), smul_dotProduct, trace_eq_lem_82,
        smul_eq_mul] at aux_sym_4725
      rw [← aux_eq_lem_15803] at aux_sym_4350
      push_cast; linear_combination (D.n.factorial : ℂ) ^ 2 * aux_sym_4725 - (Fintype.card ι).factorial ^ 2 * l * aux_sym_4350
    · have q := aux_sym_5555 u u1
      generalize aux_sym_1028 D.L ℂ ν u = Y at q
      have aux_sym_1323 : aux_sym_1028 D.L ℂ ν Y + Y = 0 := by_contra fun o => one_ne_zero (aux_sym_725 aux_sym_3336 1 _ o (by
        rw [mulVec_add, one_smul, add_comm]; exact congrArg _ q))
      exact by_contra fun o => neg_ne_zero.2 one_ne_zero (aux_sym_725 aux_sym_3336 (-1) Y o (by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left aux_sym_1323))) (by positivity)

end aux_sym_6671.aux_sym_4958
