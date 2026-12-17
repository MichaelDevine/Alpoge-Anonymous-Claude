module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs370
open NumberField Filter MvPolynomial

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : AuxNs6563 U J F)

private lemma aux_sym_290 : ∀ᶠ i in U, 𝔸.val i 0 = 0 := by
  filter_upwards [𝔸.val_add 0 0] with i h
  rw [add_zero] at h
  linear_combination (-1 : F i) * h

private lemma aux_eq_lem_77 (x : 𝔸.L) : ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x := by
  filter_upwards [𝔸.val_add x (-x), aux_sym_290 𝔸] with i h h0
  rw [add_neg_cancel, h0] at h
  linear_combination (-1 : F i) * h

private lemma aux_lem_432 (x y : 𝔸.L) : ∀ᶠ i in U, 𝔸.val i (x - y) = 𝔸.val i x - 𝔸.val i y := by
  filter_upwards [𝔸.val_add x (-y), aux_eq_lem_77 𝔸 y] with i h h1
  rw [sub_eq_add_neg, h, h1, sub_eq_add_neg]

private lemma aux_eq_lem_4 (n : ℕ) : ∀ᶠ i in U, 𝔸.val i (n : 𝔸.L) = n := by
  induction n with
  | zero => simpa using aux_sym_290 𝔸
  | succ n ih =>
    filter_upwards [ih, 𝔸.val_add n 1, 𝔸.val_one] with i h1 h2 h3
    push_cast
    rw [h2, h1, h3]

private lemma aux_eq_lem_60 (n : ℤ) : ∀ᶠ i in U, 𝔸.val i (n : 𝔸.L) = n := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using aux_eq_lem_4 𝔸 n
  · filter_upwards [aux_eq_lem_4 𝔸 n, aux_eq_lem_77 𝔸 n] with i h1 h2
    push_cast
    rw [h2, h1]

private lemma aux_eq_lem_4002 (q : ℚ) : ∀ᶠ i in U, 𝔸.val i (q : 𝔸.L) = q := by
  filter_upwards [𝔸.val_mul q q.den, aux_eq_lem_4 𝔸 q.den, aux_eq_lem_60 𝔸 q.num] with i h1 h2 h3
  have e := congrArg (Rat.cast : ℚ → 𝔸.L) (Rat.mul_den_eq_num q)
  push_cast at e
  rw [e, h3, h2] at h1
  have hd : (q.den : F i) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  rw [Rat.cast_def (K := F i) q, eq_div_iff hd]
  exact h1.symm

private lemma aux_sym_63 (x : 𝔸.L) : ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    filter_upwards [aux_sym_290 𝔸] with i h
    simp [h]
  · filter_upwards [𝔸.val_mul x x⁻¹, 𝔸.val_one] with i h1 h2
    rw [mul_inv_cancel₀ hx, h2] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm

private lemma aux_lem_253 {x : 𝔸.L} (hx : x ≠ 0) : ∀ᶠ i in U, 𝔸.val i x ≠ 0 := by
  filter_upwards [𝔸.val_mul x x⁻¹, 𝔸.val_one] with i h1 h2 h
  rw [mul_inv_cancel₀ hx, h2, h, zero_mul] at h1
  exact one_ne_zero h1

private lemma aux_lem_223 (x y : 𝔸.L) (h : ∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) : x = y := by
  by_contra hxy
  obtain ⟨i, h1, h2, h3⟩ :=
    ((aux_lem_432 𝔸 x y).and ((aux_lem_253 𝔸 (sub_ne_zero.2 hxy)).and h)).exists
  rw [h1, h3, sub_self] at h2
  exact h2 rfl

private lemma eventually_sum_eq_of_finset_lem {τ : Type} (t : Finset τ) (v : τ → 𝔸.L) : ∀ᶠ i in U,
    𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · filter_upwards [aux_sym_290 𝔸, 𝔸.val_one] with i h0 h1
    simp [h0, h1]
  · intro a t ha ih
    filter_upwards [ih, 𝔸.val_add (v a) (∑ k ∈ t, v k), 𝔸.val_mul (v a) (∏ k ∈ t, v k)] with i h h1 h2
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    rw [h1, h2, h.1, h.2]
    exact ⟨rfl, rfl⟩

private lemma aux_sym_10227 {τ : Type} (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ) :
    ∀ᶠ i in U, 𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [aux_eq_lem_60 𝔸 a] with i h
    simpa using h
  | add p q hp hq =>
    filter_upwards [hp, hq, 𝔸.val_add (aeval v p) (aeval v q)] with i h1 h2 h3
    simp only [map_add]
    rw [h3, h1, h2]
  | mul_X p k hp =>
    filter_upwards [hp, 𝔸.val_mul (aeval v p) (v k)] with i h1 h2
    simp only [map_mul, aeval_X]
    rw [h2, h1]

private lemma matrix_det_lem_9 {τ : Type} [Fintype τ] [DecidableEq τ] {R : Type} [CommRing R] (N : Matrix τ τ R) :
    aeval (fun p : τ × τ => N p.1 p.2) (Matrix.mvPolynomialX τ τ ℤ).det = N.det := by
  rw [AlgHom.map_det]
  congr 1
  ext a b
  simp [Matrix.mvPolynomialX_apply]

private lemma det_eq_of_matrix_lem_29 {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i M.det = (M.map (𝔸.val i)).det := by
  filter_upwards [aux_sym_10227 𝔸 (fun p : τ × τ => M p.1 p.2) (Matrix.mvPolynomialX τ τ ℤ).det] with i h
  rw [← matrix_det_lem_9 M, h, ← matrix_det_lem_9 (M.map (𝔸.val i))]
  rfl

theorem aux_sym_2805 : AuxNs1781 := fun _ _ _ _ _ 𝔸 =>
  ⟨aux_eq_lem_4002 𝔸, aux_eq_lem_77 𝔸, aux_sym_63 𝔸, fun _ hx => aux_lem_253 𝔸 hx, aux_lem_223 𝔸,
    fun _ t v => eventually_sum_eq_of_finset_lem 𝔸 t v, fun _ v f => aux_sym_10227 𝔸 v f, fun _ _ _ M => det_eq_of_matrix_lem_29 𝔸 M⟩

end aux_sym_5167.V.aux_sym_6479.AuxNs370
