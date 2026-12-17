import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.MvPolynomial.MvpolyPolyAlgHom57
import Proofs.Matrix.MatrixSubmoduleLinearMap88

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.aux_sym_8426
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.U Submodule
open aux_sym_6671.W (AuxNs5263)
open scoped aux_sym_6671.N.aux_sym_10325

def aux_sym_1942 (b : ℝ) (i : ℕ) {n : ℕ} (v : aux_sym_3583 n ℝ) : Prop := ∀ k, |v k| ≤ b ^ i
section
variable {n i j : ℕ} {b : ℝ} {D : AuxStruct54}
theorem aux_decl_179 (l : (n : ℝ) ≤ b) {u v : aux_sym_3583 n ℝ} (p : aux_sym_1942 b i u) (q : aux_sym_1942 b j v) : |u ⬝ᵥ v| ≤ b ^ (i + j + 1) :=
  have aux_sym_3389 := n.cast_nonneg.trans l
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (b ^ (i + j)) fun k _ => by
    rw [abs_mul, pow_add]; exact mul_le_mul (p k) (q k) (abs_nonneg _) (pow_nonneg aux_sym_3389 _)).trans (by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ']; exact mul_le_mul_of_nonneg_right l (pow_nonneg aux_sym_3389 _)))
theorem aux_sym_5581 (l : (D.n : ℝ) ≤ b) (t : 2 ≤ b) (c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ b ^ 1) {x v : aux_sym_3583 D.n ℝ} (p : aux_sym_1942 b 4 x) (q : aux_sym_1942 b 1 v) :
    𝐐[D, x] v v ≤ b ^ 24 := by
  have a : ∀ i, aux_sym_1942 b 6 (ad D.L ℝ x i) := fun i j => by
    have := aux_decl_179 l p (v := fun k => (D.L.c k i j : ℝ)) (j := 1) fun k => c k i j
    simpa [ad, Matrix.sum_apply, dotProduct] using this
  have k : ∀ i, aux_sym_1942 b 4 (aux_sym_9261 D.L ℝ i) := fun i j => by
    have := aux_decl_179 l (u := fun _ => 1) (i := 0) (v := fun k => (fun m => (D.L.c i k m : ℝ)) ⬝ᵥ fun m => (D.L.c j m k : ℝ)) (j := 3)
      (fun _ => by simp) fun k => aux_decl_179 (i := 1) (j := 1) l (c i k) fun m => c j m k
    simpa [aux_sym_9261, trace, mul_apply, dotProduct] using this
  have h : aux_sym_1942 b 15 (ad D.L ℝ x *ᵥ ad D.L ℝ x *ᵥ v) := fun i => aux_decl_179 (j := 8) l (a i) fun j => aux_decl_179 l (a j) q
  have w : aux_sym_1942 b 17 (aux_sym_2332 D.L x *ᵥ v) := fun i => by
    rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, two_smul]
    exact (abs_add_le _ _).trans (aux_lem_18243 (i := 16) t ((q i).trans (aux_sym_5684 t (by norm_num))) ((abs_add_le _ _).trans (aux_lem_18243 t (h i) (h i))))
  exact (neg_le_abs (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_2332 D.L x *ᵥ v)).trans (aux_decl_179 (j := 22) l q fun i => aux_decl_179 l (k i) w)
end
variable {D : AuxStruct54} {b i j : ℕ} {x : aux_sym_3583 D.n ℝ}
theorem aux_decl_368 {P : aux_sym_5527 D.n} (r : D.aux_sym_22 P (1 / b) x) (h : AuxNs5263 D (b ^ i) x) (aux_sym_3389 : (0 : ℝ) < b) (m : aux_sym_3583 D.n ℤ)
    (q : 𝐐[D, x] (aux_sym_3459 (P.1 *ᵥ m)) (aux_sym_3459 (P.1 *ᵥ m)) ≤ b ^ j) : aux_sym_1942 b (i + j + 2) (aux_sym_3459 m) := fun k => by
  obtain ⟨-, χ, -, c0, c1, c2⟩ := r
  have e : ∀ m : aux_sym_3583 D.n ℤ, aux_sym_3459 m ⬝ᵥ ((aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 x * aux_sym_7426 ℝ P) *ᵥ aux_sym_3459 m = aux_sym_3459 (P.1 *ᵥ m) ⬝ᵥ D.aux_sym_6532 x *ᵥ aux_sym_3459 (P.1 *ᵥ m) := fun m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_7753]
  have h1 := h.2 (P.1 *ᵥ Pi.single k 1) fun z => by
    have := congrArg (P⁻¹.1 *ᵥ ·) z
    simp only [mulVec_mulVec, P.inv_mul, one_mulVec, mulVec_zero] at this
    simpa using congrFun this k
  have h2 := (e (Pi.single k 1)).symm
  rw [show aux_sym_3459 (Pi.single k 1 : aux_sym_3583 D.n ℤ) = Pi.single k 1 from funext fun l => by simp [Pi.single_apply], mulVec_single_one (_ * _),
    single_dotProduct, one_mul] at h2
  replace h1 : (1 : ℝ) ≤ (b ^ i : ℕ) * _ := h1.trans_eq (congrArg _ h2)
  have h3 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => χ l * aux_sym_3459 m l ^ 2)
    (fun l _ => mul_nonneg (c0 l).le (sq_nonneg _)) (Finset.mem_univ k)) (one_div_pos.2 aux_sym_3389).le).trans
      ((c2 (aux_sym_3459 m)).trans ((e m).trans_le ((aux_sym_6671.N.aux_sym_10325.aux_sym_1750 x _ _).ge.trans q)))
  have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (one_div_pos.2 aux_sym_3389).le).trans (c1 k k)
  rw [one_div, inv_mul_le_iff₀ aux_sym_3389] at h3 h4
  have h5 : |aux_sym_3459 m k| ≤ aux_sym_3459 m k ^ 2 := by rw [aux_eq_lem_11203, ← sq_abs]; exact_mod_cast Int.le_self_sq |m k|
  have aux_sym_10106 := h1.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
  rw [Nat.cast_pow] at aux_sym_10106
  calc _ ≤ 1 * aux_sym_3459 m k ^ 2 := h5.trans_eq (one_mul _).symm
    _ ≤ b ^ i * (b * χ k) * aux_sym_3459 m k ^ 2 := mul_le_mul_of_nonneg_right aux_sym_10106 (sq_nonneg _)
    _ = b ^ i * b * (χ k * aux_sym_3459 m k ^ 2) := by ring
    _ ≤ b ^ i * b * (b * b ^ j) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring
theorem aux_sym_5058 (r : auxDef_12768 D b) (l : D.n ≤ b) (t : (2 : ℝ) ≤ b) {ι : Type} (v : ι → aux_sym_3583 D.n ℤ) (m : x ∈ D.X)
    (q : ∀ s, 𝐐[D, x] (aux_sym_3459 (v s)) (aux_sym_3459 (v s)) ≤ b ^ (j + 1)) (sp : x ∈ span ℝ (Set.range fun s => aux_sym_3459 (v s))) :
    ∃ δ ∈ D.aux_sym_5807 3, ∀ s, aux_sym_1942 b (1 + ((j + 1) * b + (j + 1) + 2) + 1) (aux_sym_3459 (δ.1 *ᵥ v s)) := by
  obtain ⟨δ, d, P, p, r⟩ := r x m
  have q' : ∀ s, 𝐐[D, aux_sym_47 δ x] (aux_sym_3459 (δ.1 *ᵥ v s)) (aux_sym_3459 (δ.1 *ᵥ v s)) ≤ b ^ (j + 1) := fun s => by
    rw [aux_eq_lem_7753]; exact (aux_eq_lem_3448 (aux_lem_11007 d).1 x _ _).trans_le (q s)
  have h : AuxNs5263 D (b ^ ((j + 1) * b)) (aux_sym_47 δ x) := aux_sym_6529.aux_sym_5268.aux_sym_8070 (T := b ^ (j + 1)) l (t.trans (le_self_pow₀ (by linarith) j.succ_ne_zero)) r.1
    ((span_le (p := comap (aux_sym_7426 ℝ δ).mulVecLin (span ℝ _))).2 (Set.range_subset_iff.2 fun s => subset_span
      (show aux_sym_7426 ℝ δ *ᵥ aux_sym_3459 (v s) ∈ aux_sym_6529.aux_sym_5268.aux_sym_9112 D _ _ from aux_eq_lem_7753 δ.1 (v s) ▸ ⟨aux_mem_lem_517 _, q' s⟩)) sp) (by rw [Nat.cast_pow, pow_mul])
  refine ⟨δ, d, fun s k => ?_⟩
  have e : δ.1 *ᵥ v s = P.1 *ᵥ P⁻¹.1 *ᵥ δ.1 *ᵥ v s := by rw [mulVec_mulVec _ P.1, P.mul_inv, one_mulVec]
  rw [e, aux_eq_lem_7753]
  exact aux_decl_179 (Nat.cast_le.2 l) (u := aux_sym_7426 ℝ P k) (fun i => show |((P.1 k i : ℤ) : ℝ)| ≤ b ^ 1 by
    rw [pow_one]; exact_mod_cast (p k i).1) (aux_decl_368 r h (by linarith) _ (e ▸ q' s))
theorem aux_sym_6806 {n M R : ℕ} (𝓜 : Set (aux_sym_3583 n ℤ)) (h : ∀ m ∈ 𝓜, ∀ i, |m i| ≤ M) (l : n ≤ R) : ∃ a : Fin n → aux_sym_3583 n ℤ,
    (∀ j i, |a j i| ≤ ((2 * (R * M) + 1) ^ 2 ^ R : ℕ)) ∧ (∀ j, ∀ m ∈ 𝓜, ∑ i, m i * aux_sym_7755 (a j) i = 0) ∧
      ∀ x : aux_sym_3583 n ℚ, (∀ m ∈ 𝓜, ∑ i, m i * x i = 0) → ∃ c : aux_sym_3583 n ℚ, x = ∑ j, c j • aux_sym_7755 (a j) := by
  obtain ⟨s, a, p, q, r⟩ := K.AuxNs4807.aux_decl_255 𝓜 (C := 2 * (R * M) + 1) h (by
    have := Nat.mul_le_mul_right M l; rw [Fintype.card_fin]; omega) (by omega) R Finset.univ
    (fun j i => if j = i then 1 else 0) 1 (by simpa using l) fun j i => by split_ifs <;> simp
  rw [mul_one] at p
  refine ⟨fun j => if j ∈ s then a j else 0, fun j i => ?_, fun j m u => ?_, fun x u => ?_⟩
  · dsimp only
    split_ifs
    exacts [p j i, abs_zero.trans_le (Nat.cast_nonneg _)]
  · dsimp only
    split_ifs with k
    · simp only [aux_sym_7755]
      exact_mod_cast q j k m u
    · simp [aux_sym_7755]
  have : K.AuxNs4807.aux_sym_3044 Finset.univ (fun j i => if j = i then 1 else 0) x = x := funext fun i => by simp [K.AuxNs4807.aux_sym_3044]
  obtain ⟨c, e⟩ := r x (by rw [this]; exact u)
  refine ⟨c, (e.trans this).symm.trans (funext fun i => ?_)⟩
  simp [K.AuxNs4807.aux_sym_3044, aux_sym_7755, Finset.sum_apply, ite_apply]

end aux_sym_4729.aux_sym_6445.aux_sym_8426
