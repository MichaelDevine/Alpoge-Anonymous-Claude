import Proofs.Matrix.MatrixDetSubmoduleMem7
import Proofs.Matrix.MatrixNormFinsetEq
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]

variable (H) in
def aux_sym_92 (t : Fin l → R) : aux_sym_5046 n R := diagonal fun a => (fun k => (H.wt a k : R)) ⬝ᵥ t
theorem aux_eq_lem_6703 (t : Fin l → R) (i) : ad H.L R (aux_sym_92 H t *ᵥ Pi.single i 1) = aux_sym_92 H t * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * aux_sym_92 H t := by
  rw [aux_sym_92, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul, aux_sym_8511, aux_sym_7816]
  ext a b
  by_cases e : H.L.c i a b = 0
  · simp [e]
  · simp [H.aux_sym_8744 _ _ _ e, dotProduct, mul_add, Finset.sum_add_distrib, mul_comm]
theorem aux_mem_lem_1427 (t : Fin l → R) : aux_sym_92 H t ∈ AuxStruct242 H R {0} := fun _ _ h => diagonal_apply_ne _ fun e => h (by simp [e])
theorem Std.aux_lem_26825 (σ : Std H) : AuxStruct77 H ℝ := σ.aux_sym_1573 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem Std.aux_sym_378 (σ : Std H) {y : aux_sym_3583 n ℝ} (hy : AuxStruct67 H y) : ∃ t, ad H.L ℝ y = aux_sym_92 H t := by
  choose z hz using fun k => σ.aux_lem_26825.aux_decl_300 (aux_eq_lem_6703 (Pi.single k 1))
  have h1 : ∀ t : Fin l → ℝ, ad H.L ℝ (∑ k, t k • z k) = aux_sym_92 H t := fun t => by
    simp only [sum_eq_of_finset_lem_161, aux_sym_8511, ← hz]
    ext a b
    by_cases e : a = b <;> simp [aux_sym_92, Matrix.sum_apply, e, dotProduct, Pi.single_apply, mul_comm]
  let ζ := LinearMap.funLeft ℝ ℝ (Subtype.val : {i // H.wt i = 0} → Fin n) ∘ₗ Fintype.linearCombination ℝ z
  have h2 : ∀ (t : Fin l → ℝ) (y : aux_sym_3583 n ℝ), AuxStruct67 H y → (ζ t = fun i => y i.1) → ad H.L ℝ y = aux_sym_92 H t := fun t y a b => by
    rw [← h1]
    refine congrArg _ (funext fun i => ?_)
    by_cases e : H.wt i = 0
    · exact (congrFun b ⟨i, e⟩).symm
    · rw [a i e, σ.aux_lem_26825.aux_decl_429 (S := {0}) (y := ∑ k, t k • z k) (by rw [h1]; exact aux_mem_lem_1427 t) e]
  obtain ⟨t, ht⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ζ) (by
    simp [Fintype.card_subtype, σ.rank])).1 ((injective_iff_map_eq_zero _).2 fun t h => funext fun k => by
      obtain ⟨i, hi⟩ := σ.base.1 k
      simpa [aux_eq_zero_lem_1359, aux_sym_92, hi, dotProduct, Pi.single_apply, eq_comm] using congrFun₂ (h2 t 0 (fun _ _ => rfl) h) i i) fun i => y i.1
  exact ⟨t, h2 t y hy ht⟩
theorem Std.aux_sym_2786 (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 ∧ aux_sym_6671.aux_sym_9261 H.L ℝ i j ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, aux_sym_6671.aux_sym_9261 H.L ℝ i j ≠ 0 := not_forall.1 fun h => σ.aux_lem_26825.aux_sym_9261.ne_zero (det_eq_zero_of_row_eq_zero i h)
  refine ⟨j, by_contra fun e => hj ?_, hj⟩
  have := trace_eq_lem_82 (L := H.L) (R := ℝ) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact this.trans (Finset.sum_eq_zero fun a _ => aux_mem_lem_1909 (S'' := {H.wt i + H.wt j}) (aux_mem_lem_2560 (S := {H.wt i}) rfl)
    (aux_mem_lem_2560 (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))

variable (H) in
structure AuxNs1361 (i j : Fin n) (m : ℤ) (ν : Fin l → ℤ) : Prop where
  aux_sym_2786 : H.wt i + H.wt j = 0
  ne : m ≠ 0
  two : H.wt i ⬝ᵥ ν = 2
  aux_sym_1028 : (2 : ℤ) • (H.L.c i * H.L.c j - H.L.c j * H.L.c i) = m • diagonal fun a => H.wt a ⬝ᵥ ν
  aux_sym_2926 : ∀ a, -2 ≤ H.wt a ⬝ᵥ ν ∧ H.wt a ⬝ᵥ ν ≤ 2
  form : ∀ k, 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a k = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i k
theorem Std.aux_sym_3150 (σ : Std H) {i j} (hi : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : ∃ m ν, AuxNs1361 H i j m ν := by
  have γ := σ.aux_lem_26825
  have hj : H.wt j ≠ 0 := fun a => hi (by simpa [a] using e)
  obtain ⟨j', e', aux_sym_5270⟩ := σ.aux_sym_2786 i
  obtain rfl := H.one j j' (add_left_cancel (e.trans e'.symm)) hj
  obtain ⟨t, ht⟩ := σ.aux_sym_378 (y := ad H.L ℝ (Pi.single i 1) *ᵥ Pi.single j 1) fun a b => by
    simpa using aux_mem_lem_2560 (H := H) (R := ℝ) (S := {H.wt i}) rfl a j fun c => b ((sub_eq_iff_eq_add.1 c).trans e)
  let w : Fin n → (Fin l → ℝ) → ℝ := fun a s => (fun k => (H.wt a k : ℝ)) ⬝ᵥ s
  have aux_sym_3055 : ∀ {a b}, H.wt a + H.wt b = 0 → ∀ s, w b s = -w a s := fun h s => by
    simp [w, eq_neg_of_add_eq_zero_right h, dotProduct]
  have aux_sym_2416 : ∀ s a, aux_sym_92 H s *ᵥ Pi.single a 1 = w a s • Pi.single a 1 := fun s a => by
    rw [aux_sym_92, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul]
  have f1 : ∀ s, ∑ a, w a t * w a s = w i s * aux_sym_6671.aux_sym_9261 H.L ℝ i j := fun s => by
    obtain ⟨z, hz⟩ := γ.aux_decl_300 (aux_eq_lem_6703 s)
    have := trace_eq_lem_82 (L := H.L) (ad H.L ℝ (Pi.single i 1) *ᵥ Pi.single j 1) z
    rw [ht, ← hz, aux_eq_lem_8861, aux_eq_lem_10312, ← hz, aux_sym_2416, mulVec_neg, dotProduct_neg, neg_neg, aux_eq_lem_3627, aux_sym_92, aux_sym_92, diagonal_mul_diagonal,
      trace_diagonal] at this
    rw [← this]; simp
  have m0 : w i t ≠ 0 := fun a => hi (funext fun k => by
    have b := f1 t
    rw [a, zero_mul, Finset.sum_mul_self_eq_zero_iff] at b
    have c := f1 (Pi.single k 1)
    rw [Finset.sum_eq_zero fun a h => by rw [b a h, zero_mul]] at c
    simpa [w] using (mul_eq_zero.1 c.symm).resolve_right aux_sym_5270)
  have aux_sym_5336 : ∀ a, ad H.L ℝ (ad H.L ℝ (Pi.single i 1) *ᵥ (-(2 * w i t)⁻¹ • Pi.single j 1)) *ᵥ Pi.single a 1 =
      (-(2 * w a t / w i t) / 4) • Pi.single a 1 := fun a => by
    rw [mulVec_smul, aux_sym_8511, ht, smul_mulVec, aux_sym_2416, smul_smul]
    congr 1; field_simp; ring
  have aux_sym_5555 := fun a => aux_ne_zero_lem_1155 (L := H.L) (e := Pi.single i 1) (f := -(2 * w i t)⁻¹ • Pi.single j 1) rfl
    (by rw [mulVec_smul _ _ (Pi.single j 1), aux_sym_5336, smul_comm, aux_sym_3055 e]; congr 1; field_simp; ring)
    (by rw [aux_sym_8511, smul_pow, γ.aux_sym_8728 j hj, smul_zero]) (by rw [aux_sym_5336]; congr 1; field_simp; ring) (γ.aux_sym_8728 i hi)
    (by simp) (aux_sym_5336 a)
  choose s hs using σ.base.1
  choose ν hν using fun k => (aux_sym_5555 (s k)).2.1
  have n1 : ∀ a, ((H.wt a ⬝ᵥ ν : ℤ) : ℝ) = 2 * w a t / w i t := fun a => by
    have : ∀ k, w (s k) t = t k := fun k => by simp [w, hs, dotProduct, Pi.single_apply]
    generalize w i t = m at hν
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hν, this]
    simp only [w, dotProduct, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have aux_sym_6544 : ∀ a b, (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) a b : ℤ) : ℝ) = aux_sym_92 H t a b := fun a b => by
    rw [← ht, aux_eq_lem_5927, aux_sym_7816, aux_sym_7816]; simp [Matrix.mul_apply]
  have aux_sym_1186 : ∀ a, H.wt a ⬝ᵥ ν ≤ 2 := fun a => by exact_mod_cast (n1 a).trans_le (aux_sym_5555 a).1
  refine ⟨(H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i, ν, e, fun a => m0 (by simpa [a, aux_sym_92] using (aux_sym_6544 i i).symm),
    by exact_mod_cast (n1 i).trans (mul_div_cancel_right₀ _ m0), Matrix.ext fun a b => Int.cast_injective (α := ℝ) ?_,
    fun a => ⟨?_, aux_sym_1186 a⟩, fun k => Int.cast_injective (α := ℝ) ?_⟩
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_mul, aux_sym_6544, aux_sym_6544, aux_sym_92, diagonal_apply_eq,
      diagonal_apply, diagonal_apply]
    split_ifs
    · rw [n1]; exact (mul_div_cancel₀ _ m0).symm
    · simp
  · obtain ⟨b, h, -⟩ := σ.aux_sym_2786 a
    have := aux_sym_1186 b
    rw [eq_neg_of_add_eq_zero_right h, neg_dotProduct] at this
    omega
  · have a1 := f1 (Pi.single k 1)
    have a2 := f1 t
    simp only [show ∀ a, w a (Pi.single k 1) = H.wt a k by simp [w]] at a1
    simp only [Int.cast_mul, Int.cast_sum, Int.cast_pow, n1, show ∀ a b : ℝ, 2 * a / w i t * b = 2 / w i t * (a * b) by intros; ring,
      show ∀ a : ℝ, (2 * a / w i t) ^ 2 = (2 / w i t) ^ 2 * (a * a) by intros; ring, ← Finset.mul_sum, a1, a2]
    field_simp
    norm_num
theorem AuxNs1361.aux_sym_7140 {i j m ν} (c : AuxNs1361 H i j m ν) (s : Fin l → ℤ) :
    2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem AuxNs1361.aux_sym_233 {i j m ν} (c : AuxNs1361 H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem Std.aux_sym_8482 (σ : Std H) {i j} (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) :
    ∃ ν, 0 < H.wt i ⬝ᵥ ν ∧ 0 < H.wt j ⬝ᵥ ν := by
  obtain ⟨_, ν, c⟩ := σ.aux_sym_3150 hi (σ.aux_sym_2786 i).choose_spec.1
  obtain ⟨_, μ, d⟩ := σ.aux_sym_3150 hj (σ.aux_sym_2786 j).choose_spec.1
  have h1 := (c.aux_sym_2926 j).1
  have h2 := (d.aux_sym_2926 i).1
  by_cases h : H.wt j ⬝ᵥ ν = -2 ∧ H.wt i ⬝ᵥ μ = -2
  · have a1 := c.aux_sym_7140 μ
    have a2 := d.aux_sym_7140 ν
    rw [h.2] at a1
    rw [h.1, Finset.sum_congr rfl fun a _ => mul_comm _ _] at a2
    have a3 := fun a => pow_eq_zero_iff two_ne_zero |>.1 <| (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      sq_nonneg (H.wt a ⬝ᵥ ν + H.wt a ⬝ᵥ μ)).1 (by
      simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; omega) a (Finset.mem_univ a)
    refine (e (funext fun k => mul_left_cancel₀ c.aux_sym_233.ne' ?_)).elim
    rw [Pi.add_apply, mul_add, ← c.form, show ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 = ∑ a, (H.wt a ⬝ᵥ μ) ^ 2 by omega, ← d.form, ← mul_add,
      ← Finset.sum_add_distrib]
    simp [← add_mul, a3]
  · by_cases k : H.wt j ⬝ᵥ ν = -2
    · exact ⟨(2 : ℤ) • ν + (3 : ℤ) • μ, by simp only [dotProduct_add, dotProduct_smul, c.two, d.two, smul_eq_mul]; omega⟩
    · exact ⟨(3 : ℤ) • ν + (2 : ℤ) • μ, by simp only [dotProduct_add, dotProduct_smul, c.two, d.two, smul_eq_mul]; omega⟩

end aux_sym_6671.aux_sym_5566
