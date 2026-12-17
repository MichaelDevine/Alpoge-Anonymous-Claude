import Proofs.NumberField.NumberFieldFinrankAlgHomLe2
import Proofs.MvPolynomial.MvpolyMatrixFinset13
import Proofs.NumberField.NumberFieldCard3

open scoped BigOperators

noncomputable section

namespace aux_sym_4781

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

private theorem aux_le_lem_8066 {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s)
    (hw : 1 ≤ w) (hy : 0 ≤ y) (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y)
    (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) +
      22 * w * y ≤ T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hL : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have hwy : y ≤ w * y := le_mul_of_one_le_left hy hw
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) +
      22 * w * y ≤ (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity :
        0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w)),
      mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ 3 * s + 1),
      mul_le_mul_of_nonneg_left hwy hs, mul_nonneg hs hy, le_mul_of_one_le_right hs hw]
  have h_step_53920 : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  nlinarith [mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hL),
    le_mul_of_one_le_left (by positivity : 0 ≤ 22 * w * y) h_step_53920,
    mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)]

private theorem aux_le_lem_1166 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ)
    (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G) (hS0 : 0 ≤ S) (ho : 0 ≤ o)
    (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o) (hN : d * (h - o) ≤ N) :
    d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have h_step_12727 : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have aux_sym_1374 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)]
  have hN' : d * h - h / 8 ≤ N := by nlinarith
  have hμ' : μ ≤ 9 / 8 * h := by nlinarith
  have h_step_46578 : 8 * (d * κ) ≤ G := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G),
    mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hN' (by linarith : 0 ≤ G),
    mul_le_mul_of_nonneg_left hμ' (by positivity : 0 ≤ d * κ),
    mul_le_mul_of_nonneg_left h_step_46578 h0, mul_le_mul_of_nonneg_left aux_sym_1374 h0, mul_nonneg h0 hS0]

theorem aux_eq_lem_2434 (d r s l m κ : ℕ) (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) {J : ℝ} (aux_sym_5952 : 0 < J)
    (j : ℕ) : aux_sym_5167.aux_sym_349.aux_sym_9676 d r s l m κ (fun x => τ x / J) j = aux_sym_5167.aux_sym_349.aux_sym_9676 d r s l m κ τ j / J := by
  cases j with
  | zero => simp only [aux_sym_5167.aux_sym_349.aux_sym_9676]; ring
  | succ j => simp only [aux_sym_5167.aux_sym_349.aux_sym_9676, max_div_div_right aux_sym_5952.le]; ring

theorem aux_le_lem_1103 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ}
    (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_9676 d r s l m κ τ j := by
  have := hτ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275
  have := hτ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389
  have := hτ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274
  have := hτ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246
  have := hτ aux_sym_5167.aux_sym_349.AuxStruct24.c
  have := hτ aux_sym_5167.aux_sym_349.AuxStruct24.m
  have : 0 ≤ max (τ aux_sym_5167.aux_sym_349.AuxStruct24.a) (max (τ aux_sym_5167.aux_sym_349.AuxStruct24.b) (τ aux_sym_5167.aux_sym_349.AuxStruct24.c)) :=
    (hτ _).trans (le_max_left _ _)
  have : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j <;> simp only [aux_sym_5167.aux_sym_349.aux_sym_9676] <;> positivity

theorem aux_le_lem_554 (d t : ℕ) : 8 * d ≤ aux_sym_5167.aux_sym_349.aux_sym_9056 d t := by
  have : d < 2 ^ d := Nat.lt_two_pow_self
  rw [aux_sym_5167.aux_sym_349.aux_sym_9056, pow_add]
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem aux_le_lem_4092 (s d t : ℕ) :
    2 * s + 1 ≤ aux_sym_5167.aux_sym_349.aux_sym_9989 s d t := by
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) (by positivity : 0 < (t + 2) * 2 ^ (d + 2))
  rw [aux_sym_5167.aux_sym_349.aux_sym_9989, mul_assoc]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem norm_le_lem_306 {s m κ d t : ℕ} {h o : ℝ}
    {z : aux_sym_5167.aux_sym_349.AuxStruct24 (aux_sym_5167.aux_sym_349.aux_sym_9056 d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : aux_sym_5167.aux_sym_349.aux_sym_4804 d (aux_sym_5167.aux_sym_349.aux_sym_9056 d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o)
    (hr : aux_sym_5167.aux_sym_349.aux_sym_9056 d t * o ≤ h) (j : ℕ) :
    aux_sym_5167.aux_sym_349.aux_sym_9676 d (aux_sym_5167.aux_sym_349.aux_sym_9056 d t) s (aux_sym_5167.aux_sym_349.aux_sym_9989 s d t) m κ (fun x => aux_sym_5167.aux_sym_349.aux_sym_2211 (z x)) j +
        h ≤
      aux_sym_5167.aux_sym_349.aux_sym_157 d s (aux_sym_5167.aux_sym_349.aux_sym_9989 s d t) m κ j *
        aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (aux_sym_5167.aux_sym_349.aux_sym_734 (aux_sym_5167.aux_sym_349.aux_sym_9056 d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le
      (by linarith [t.cast_nonneg (α := ℝ)]) (one_le_pow₀ one_le_two)
    have aux_sym_5656 : (aux_sym_5167.aux_sym_349.aux_sym_9056 d t : ℝ) = 22 * w := by rw [hw, aux_sym_5167.aux_sym_349.aux_sym_9056]; push_cast; ring
    have el : (aux_sym_5167.aux_sym_349.aux_sym_9989 s d t : ℝ) = 40 * (s + 1) * w := by
      rw [hw, aux_sym_5167.aux_sym_349.aux_sym_9989]; push_cast; ring
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have h_step_29871 : o ≤ y := by rwa [hy, le_div_iff₀ (by positivity), mul_comm, ← aux_sym_5656]
    have hy0 : 0 ≤ y := ho.trans h_step_29871
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have aux_sym_8600 : h = 22 * w * y := by rw [hy]; field_simp
    have h1 := fd.aux_sym_7269 aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 (by simp)
    have h2 := fd.aux_sym_7269 aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [aux_sym_5656, ← hy] at h3 h4
    have aux_sym_8197 : h * (1 / (t + 2) / 2 ^ (d + 2) - 6 / (22 * w)) = 16 * y := by
      rw [hy, hw]; field_simp; ring
    rw [aux_sym_5656, aux_sym_8197] at h5
    have hT : (1 : ℝ) ≤ aux_sym_5167.aux_sym_349.aux_sym_4230 m :=
      Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold aux_sym_5167.aux_sym_349.aux_sym_4230; positivity))
    have := aux_le_lem_8066 (S := aux_sym_5167.aux_sym_349.aux_sym_2211 (z .aux_decl_275) + aux_sym_5167.aux_sym_349.aux_sym_2211 (z .aux_sym_3389))
      (a := aux_sym_5167.aux_sym_349.aux_sym_2211 (z .aux_decl_274) + aux_sym_5167.aux_sym_349.aux_sym_2211 (z .aux_sym_246))
      (N := aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z .aux_sym_18))) hd' hT (Nat.cast_nonneg s) hw1 hy0
      (by linarith) (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans h5)
    have aux_sym_4538 : ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (aux_sym_5167.aux_sym_349.aux_sym_9989 s d t - (2 * s + 1)) : ℕ) : ℝ) =
        aux_sym_5167.aux_sym_349.aux_sym_4230 m * (40 * (s + 1) * w - (2 * s + 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (aux_le_lem_4092 s d t), el]
      push_cast
      ring
    dsimp only [aux_sym_5167.aux_sym_349.aux_sym_9676, aux_sym_5167.aux_sym_349.aux_sym_157, aux_sym_5167.aux_sym_349.aux_sym_734]
    rw [aux_sym_4538, aux_sym_5656, el]
    linarith
  | succ j =>
    have h1 := fd.aux_sym_7269 aux_sym_5167.aux_sym_349.AuxStruct24.a (by simp)
    have h2 := fd.aux_sym_7269 aux_sym_5167.aux_sym_349.AuxStruct24.b (by simp)
    have h3 := fd.aux_sym_7269 aux_sym_5167.aux_sym_349.AuxStruct24.c (by simp)
    have h4 : (8 * d : ℝ) ≤ aux_sym_5167.aux_sym_349.aux_sym_9056 d t := by exact_mod_cast aux_le_lem_554 d t
    dsimp only [aux_sym_5167.aux_sym_349.aux_sym_9676, aux_sym_5167.aux_sym_349.aux_sym_157, aux_sym_5167.aux_sym_349.aux_sym_734]
    rw [Finset.sum_range_succ]
    exact aux_le_lem_1166 hd' κ.cast_nonneg (by exact_mod_cast aux_le_lem_1672 hd κ j)
      (by exact_mod_cast finset_sum_le_lem_90 hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3
      fd.small fd.aux_sym_6833

end aux_sym_4781
