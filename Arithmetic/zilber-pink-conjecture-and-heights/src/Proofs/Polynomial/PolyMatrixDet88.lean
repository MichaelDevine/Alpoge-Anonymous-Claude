import Proofs.Polynomial.PolyMatrixDetEqZero6
import Proofs.Matrix.MatrixDetTrace61
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.Finset.ExpLogFinset14
import Proofs.Polynomial.PolyCoprimeComplexLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs3513
open aux_sym_6671 aux_sym_6671.L Matrix
variable {K : Type} [Field K] [CharZero K]
section
variable {n : ℕ} {A E F H H' : aux_sym_5046 n K} {u v : aux_sym_3583 n K} {l : ℤ}

def aux_sym_2651 (H : aux_sym_5046 n K) (v : aux_sym_3583 n K) : Prop := H *ᵥ H *ᵥ H *ᵥ H *ᵥ H *ᵥ v = (5 : K) • H *ᵥ H *ᵥ H *ᵥ v - (4 : K) • H *ᵥ v
def aux_decl_381 (H : aux_sym_5046 n K) (c : ℤ) (v w : aux_sym_3583 n K) : aux_sym_3583 n K := H *ᵥ w + (c : K) • v
def aux_decl_188 (H : aux_sym_5046 n K) (l : ℤ) (v : aux_sym_3583 n K) : aux_sym_3583 n K :=
  (24 : K)⁻¹ • aux_decl_381 H (l ^ 4 - 5 * l ^ 2 + 4) v (aux_decl_381 H (l ^ 3 - 5 * l) v (aux_decl_381 H (l ^ 2 - 5) v (aux_decl_381 H l v v)))
theorem aux_eq_lem_4524 (p : aux_sym_2651 H v) (b : |l| ≤ 2) : H *ᵥ aux_decl_188 H l v = (l : K) • aux_decl_188 H l v := by
  simp only [aux_decl_188, aux_decl_381, mulVec_add, mulVec_smul]
  rw [p]
  obtain ⟨b, c⟩ := abs_le.1 b
  interval_cases l <;> (push_cast; module)
theorem mem_of_submodule_lem_65 (H : aux_sym_5046 n K) {W : Submodule K (aux_sym_3583 n K)} (h : ∀ l : ℤ, |l| ≤ 2 → aux_decl_188 H l v ∈ W) : v ∈ W := by
  have : v = aux_decl_188 H (-2) v + (-4 : K) • aux_decl_188 H (-1) v + (6 : K) • aux_decl_188 H 0 v + (-4 : K) • aux_decl_188 H 1 v + aux_decl_188 H 2 v := by
    simp only [aux_decl_188, aux_decl_381, mulVec_add, mulVec_smul]; push_cast; module
  rw [this]
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (h _ (by decide)) (W.smul_mem _ (h _ (by decide))))
    (W.smul_mem _ (h _ (by decide)))) (W.smul_mem _ (h _ (by decide)))) (h _ (by decide))
theorem aux_eq_lem_5618 {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v) (w : A *ᵥ v = μ • v) : A *ᵥ aux_decl_188 H l v = μ • aux_decl_188 H l v := by
  simp only [aux_decl_188, aux_decl_381, mulVec_add, mulVec_smul, c, w]; module
theorem aux_eq_lem_896 {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v - μ • A *ᵥ v) (w : A *ᵥ v = u) (q : H *ᵥ u = (μ - 2) • u) :
    A *ᵥ aux_decl_188 H (-2) v = u := by
  simp only [aux_decl_188, aux_decl_381, mulVec_add, mulVec_sub, mulVec_smul, c, w, q]; push_cast; module
theorem aux_sym_249 (p : aux_sym_2651 H v) (w : H *ᵥ v = (l : K) • v) (b : 2 < |l|) : v = 0 := by
  have z : (((l + 2) * (l + 1) * l * (l - 1) * (l - 2) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by
    simp only [ne_eq, mul_eq_zero, not_or]; rcases lt_abs.1 b with b | b <;> omega)
  simp only [aux_sym_2651, w, mulVec_smul] at p
  refine (smul_eq_zero.1 ?_).resolve_left z
  push_cast
  linear_combination (norm := module) p

variable (aux_sym_7858 : ∀ v, E *ᵥ E *ᵥ E *ᵥ v = 0) (aux_sym_2110 : ∀ v, E *ᵥ F *ᵥ v = F *ᵥ E *ᵥ v + H *ᵥ v)
  (he : ∀ v, H *ᵥ E *ᵥ v = E *ᵥ H *ᵥ v + (2 : K) • E *ᵥ v)
include aux_sym_7858 aux_sym_2110 he
theorem aux_decl_67 (v) : E *ᵥ E *ᵥ H *ᵥ v = (-2 : K) • E *ᵥ E *ᵥ v := by
  have := aux_sym_7858 (F *ᵥ v)
  simp only [aux_sym_2110, he, mulVec_add, mulVec_smul] at this
  rw [aux_sym_7858, mulVec_zero] at this
  linear_combination (norm := module) (3 : K)⁻¹ • this
theorem aux_eq_lem_2958 (z : E *ᵥ E *ᵥ v = 0) : H *ᵥ H *ᵥ E *ᵥ v = (3 : K) • H *ᵥ E *ᵥ v - (2 : K) • E *ᵥ v := by
  have : H *ᵥ E *ᵥ E *ᵥ F *ᵥ v = (2 : K) • E *ᵥ E *ᵥ F *ᵥ v := by
    generalize F *ᵥ v = w
    simp only [he, mulVec_add, mulVec_smul, aux_decl_67 aux_sym_7858 aux_sym_2110 he]; module
  simp only [aux_sym_2110, he, mulVec_add, mulVec_smul, z, mulVec_zero] at this ⊢
  linear_combination (norm := module) (2 : K)⁻¹ • this
theorem aux_lem_31893 (z : E *ᵥ v = 0) : H *ᵥ H *ᵥ H *ᵥ v = (3 : K) • H *ᵥ H *ᵥ v - (2 : K) • H *ᵥ v := by
  have e : E *ᵥ F *ᵥ v = H *ᵥ v := by rw [aux_sym_2110, z, mulVec_zero, zero_add]
  refine e ▸ aux_eq_lem_2958 aux_sym_7858 aux_sym_2110 he ?_
  simpa only [e, z, mulVec_zero, smul_zero, add_zero] using (he v).symm
theorem aux_lem_18266 (z : E *ᵥ (H *ᵥ v + (2 : K) • v) = 0) : aux_sym_2651 H v := by
  have k := aux_lem_31893 aux_sym_7858 aux_sym_2110 he z
  have k' := congrArg (H *ᵥ ·) k
  simp only [aux_sym_2651, mulVec_add, mulVec_sub, mulVec_smul] at k k' ⊢
  linear_combination (norm := module) k + k'
theorem aux_decl_362 (v) : E *ᵥ (H *ᵥ H *ᵥ H *ᵥ v + (3 : K) • H *ᵥ H *ᵥ v + (2 : K) • H *ᵥ v) = 0 := by
  have := aux_eq_lem_2958 aux_sym_7858 aux_sym_2110 he (v := H *ᵥ v + (2 : K) • v) (by simp only [mulVec_add, mulVec_smul, aux_decl_67 aux_sym_7858 aux_sym_2110 he]; module)
  simp only [he, mulVec_add, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
theorem aux_sym_8279 (v) : aux_sym_2651 H (H *ᵥ v) := by
  have k := aux_lem_31893 aux_sym_7858 aux_sym_2110 he (aux_decl_362 aux_sym_7858 aux_sym_2110 he v)
  simp only [aux_sym_2651, mulVec_add, mulVec_smul] at k ⊢
  linear_combination (norm := module) k
variable (hf : ∀ v, H *ᵥ F *ᵥ v = F *ᵥ H *ᵥ v - (2 : K) • F *ᵥ v)
include hf
theorem aux_sym_7449 (z : H *ᵥ H *ᵥ v = 0) : H *ᵥ v = 0 := by
  have h1 : E *ᵥ H *ᵥ v = 0 := by
    have := aux_decl_362 aux_sym_7858 aux_sym_2110 he v
    simp only [z, mulVec_add, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h2 : E *ᵥ E *ᵥ v = 0 := by
    have := aux_decl_67 aux_sym_7858 aux_sym_2110 he v
    rw [h1, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h3 : F *ᵥ H *ᵥ v = 0 := by
    have := aux_sym_8279 aux_sym_7858 aux_sym_2110 he (F *ᵥ v)
    simp only [aux_sym_2651, hf, z, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (-48 : K)⁻¹ • this
  have h4 : F *ᵥ F *ᵥ v = 0 := by
    have := aux_sym_8279 aux_sym_7858 aux_sym_2110 he (F *ᵥ F *ᵥ v)
    simp only [aux_sym_2651, hf, h3, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2880 : K)⁻¹ • this
  have h5 : E *ᵥ E *ᵥ F *ᵥ F *ᵥ v = 0 := by rw [h4, mulVec_zero, mulVec_zero]
  simp only [aux_sym_2110, he, hf, h1, h2, h3, mulVec_add, mulVec_sub, mulVec_smul, mulVec_zero] at h5
  linear_combination (norm := module) (-2 : K)⁻¹ • h5
theorem aux_sym_7726 (v) : aux_sym_2651 H v := by
  have k := aux_sym_8279 aux_sym_7858 aux_sym_2110 he v
  have := aux_sym_7449 aux_sym_7858 aux_sym_2110 he hf (v := H *ᵥ H *ᵥ H *ᵥ H *ᵥ v - (5 : K) • H *ᵥ H *ᵥ v + (4 : K) • v) (by
    simp only [aux_sym_2651, mulVec_add, mulVec_sub, mulVec_smul] at k ⊢; linear_combination (norm := module) k)
  simp only [aux_sym_2651, mulVec_add, mulVec_sub, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
end

variable {D : AuxStruct54}
section
variable {e h f x v : aux_sym_3583 D.n K} {μ ν : K}
def aux_sym_6445 (e h f : aux_sym_3583 D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
omit [CharZero K] in
theorem aux_sym_10146 (t : ad D.L K e ^ 3 = 0) (v) : ad D.L K e *ᵥ ad D.L K e *ᵥ ad D.L K e *ᵥ v = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', t, zero_mulVec]
omit [CharZero K] in
theorem aux_sym_3044 (t : ad D.L K e *ᵥ f = h) (v) : ad D.L K e *ᵥ ad D.L K f *ᵥ v = ad D.L K f *ᵥ ad D.L K e *ᵥ v + ad D.L K h *ᵥ v := by
  rw [aux_sym_211, t, add_comm]
omit [CharZero K] in
theorem aux_sym_4323 (t : ad D.L K h *ᵥ e = μ • e) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v + μ • ad D.L K e *ᵥ v := by
  rw [aux_sym_3044 t, aux_sym_8511, smul_mulVec]
omit [CharZero K] in
theorem aux_eq_lem_4035 (t : ad D.L K h *ᵥ e = μ • e) (s : ad D.L K h *ᵥ v = ν • v) :
    ad D.L K h *ᵥ ad D.L K e *ᵥ v = (ν + μ) • ad D.L K e *ᵥ v := by rw [aux_sym_4323 t, s, mulVec_smul, add_smul]
omit [CharZero K] in
theorem aux_decl_411 (t : ad D.L K h *ᵥ e = 0) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v := by
  rw [aux_sym_3044 t, aux_eq_zero_lem_1359, zero_mulVec, add_zero]
theorem aux_lem_32386 (t : aux_sym_6445 e h f) (v) : aux_sym_2651 (ad D.L K h) v := aux_sym_7726 (aux_sym_10146 t.1) (aux_sym_3044 t.2.1) (aux_sym_4323 t.2.2.1) (fun v => by
  rw [aux_sym_3044 t.2.2.2, aux_eq_lem_14178, aux_sym_8511, neg_mulVec, smul_mulVec, sub_eq_add_neg]) v
theorem aux_lem_6049 (t : ad D.L K e ^ 3 = 0) (s : (ad D.L K e * ad D.L K e) *ᵥ f = (-2 : K) • e) :
    aux_sym_6445 e (ad D.L K e *ᵥ f) (aux_decl_188 (ad D.L K (ad D.L K e *ᵥ f)) (-2) f) := by
  have w : ad D.L K (ad D.L K e *ᵥ f) *ᵥ e = (2 : K) • e := by rw [aux_eq_lem_10312, mulVec_mulVec, s, neg_smul, neg_neg]
  refine ⟨t, aux_eq_lem_896 (fun v => eq_sub_of_add_eq (aux_sym_4323 w v).symm) rfl (by rw [aux_sym_6513, sub_self, zero_smul]), w, ?_⟩
  rw [aux_eq_lem_4524 (aux_lem_18266 (aux_sym_10146 t) (aux_sym_3044 rfl) (aux_sym_4323 w) (by rw [mulVec_add, mulVec_smul, ← aux_sym_4323 w, aux_sym_6513])) (by decide)]
  push_cast; module
theorem aux_lem_30394 (t : aux_sym_6445 e h f) (o : ∀ l : ℤ, -1 ≤ l → ∀ w, ad D.L K h *ᵥ w = (l : K) • w → w ⬝ᵥ aux_sym_9261 D.L K *ᵥ x = 0) :
    ad D.L K h *ᵥ x = (2 : K) • x := by
  refine sub_eq_zero.1 (aux_sym_5566.aux_sym_5531.aux_sym_115 (det_ne_zero_lem_7 D.mem) fun v => ?_)
  refine mem_of_submodule_lem_65 (ad D.L K h) (W := LinearMap.ker ((dotProductBilin K K).flip _)) fun l b => ?_
  have g := aux_eq_lem_4524 (aux_lem_32386 t v) b
  show aux_decl_188 _ l v ⬝ᵥ _ = 0
  generalize aux_decl_188 _ l v = w at g
  have k := aux_eq_lem_8861 (L := D.L) h w x
  rw [g, smul_dotProduct] at k
  rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← neg_eq_iff_eq_neg.2 k]
  rcases (abs_le.1 b).1.eq_or_lt with rfl | c
  · push_cast; module
  · rw [o l c w g]; module
theorem aux_sym_94 {h₁ h₂ : aux_sym_3583 D.n K} {l₁ l₂ : ℤ} (t : ad D.L K e *ᵥ f = h) (p₁ : ∀ v, aux_sym_2651 (ad D.L K h₁) v) (p₂ : ∀ v, aux_sym_2651 (ad D.L K h₂) v)
    (w₁ : ad D.L K h₁ *ᵥ e = (2 : K) • e) (w₂ : ad D.L K h₂ *ᵥ f = (-2 : K) • f) (v₁ : ad D.L K h₁ *ᵥ v = (l₁ : K) • v)
    (v₂ : ad D.L K h₂ *ᵥ v = (l₂ : K) • v) (b₁ : 0 < l₁) (b₂ : l₂ < 0) : ad D.L K h *ᵥ v = 0 := by
  have := aux_sym_3044 t v
  rw [aux_sym_249 (l := l₁ + 2) (p₁ (ad D.L K e *ᵥ v)) (by push_cast; exact aux_eq_lem_4035 w₁ v₁) (lt_abs.2 (.inl (by omega))),
    aux_sym_249 (l := l₂ + -2) (p₂ (ad D.L K f *ᵥ v)) (by push_cast; exact aux_eq_lem_4035 w₂ v₂) (lt_abs.2 (.inr (by omega))), mulVec_zero, mulVec_zero, zero_add] at this
  exact this.symm
end

open aux_sym_4729.B aux_sym_4729.B.AuxNs3076 Finset
open aux_sym_3620 (E)
variable {R Q j k a : ℕ} {e x v w : aux_sym_3583 D.n ℚ} {q : ℚ}
theorem aux_sym_10103 (h : aux_sym_1701 R q) : aux_sym_4554 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, K.AuxNs6209.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := K.AuxNs6209.aux_decl_130 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ K.AuxNs6209.den p1 c' e']
open Polynomial in
theorem aux_sym_8854 (h : aux_sym_4554 R q) : aux_sym_1701 R q := by
  have a0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  refine ⟨C (q.den : ℤ) * X + C (-q.num), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)),
    natDegree_linear_le.trans (q.den_pos.trans_le h.2), fun i => ?_, by simp⟩
  have := h.1
  have := h.2
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, Int.abs_eq_natAbs]
  split_ifs <;> omega
theorem aux_sym_253 (g : aux_sym_6058 R) (l : k ≤ 9 * (R * R)) : E k R ≤ A 1 R := by
  have t : ∀ x j, aux_sym_3620.aux_sym_8248 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [aux_sym_3620.aux_eq_lem_13993, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  have u : ∀ k, E k R ≤ ack 5 (R + 2 * k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 5 R).le
    | succ k i =>
      rw [aux_sym_3620.aux_eq_lem_13095, show R + 2 * (k + 1) = R + 2 * k + 1 + 1 from rfl, ack_succ_succ 4, ack_succ_succ 4]
      exact (t _ _).trans (ack_mono_right 4 ((show _ ≤ ack 2 (ack 5 (R + 2 * k)) by rw [ack_two]; omega).trans
        (ack_mono_left _ (show 2 ≤ 4 by omega))))
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by unfold aux_sym_6058 at g; omega⟩
  refine (u k).trans (le_of_le_of_eq (ack_mono_right 5 (le_trans ?_ ((N.aux_sym_302 r).trans (N.aux_sym_7269 r)))) (ack_succ_succ 5 r).symm)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 ≤ r + 3 by omega))
  have : 20 * (r + 3) ^ 2 ≤ (r + 3) * (r + 3) ^ 2 := Nat.mul_le_mul_right _ (by unfold aux_sym_6058 at g; omega)
  nlinarith
theorem aux_decl_33 {n : ℕ} {T : Set (aux_sym_3583 n ℤ)} (h : ⊤ ≤ Submodule.span ℚ (aux_sym_7755 '' T)) : ∃ P : aux_sym_5046 n ℤ, P.det ≠ 0 ∧ ∀ i, Pᵀ i ∈ T := by
  obtain ⟨κ, f, -, s, l⟩ := exists_linearIndependent' ℚ fun w : T => aux_sym_7755 w.1
  rw [Set.image_eq_range, ← s] at h
  let σ := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk l h)
  refine ⟨(of fun i => (f (σ i)).1)ᵀ, fun z => ?_, fun i => (f (σ i)).2⟩
  have : IsUnit (of fun i => aux_sym_7755 (f (σ i)).1) := linearIndependent_rows_iff_isUnit.1 (l.comp σ σ.injective)
  rw [det_transpose] at z
  exact ((isUnit_iff_isUnit_det _).1 this).ne_zero ((Int.cast_det (R := ℚ) _).symm.trans ((congrArg _ z).trans Int.cast_zero))

def aux_sym_8288 (R j : ℕ) (v : aux_sym_3583 D.n ℚ) : Prop := ∀ i, aux_sym_4554 (E j R) (v i)
theorem aux_sym_8288.mono (h : aux_sym_8288 R j v) (l : j ≤ k) : aux_sym_8288 R k v := fun i => aux_lem_31587 (h i) (aux_sym_3620.aux_le_lem_9176 l R)
theorem aux_sym_8288.aux_decl_295 (h : aux_sym_8288 R j v) (k i) : aux_sym_3383 k (E j R) (v i) := .aux_decl_256 (h i) le_rfl
theorem aux_decl_106 {c : ℤ} (b : |c| ≤ 99) : aux_sym_3383 j Q c := ⟨99, aux_lem_20228 b (by decide), .aux_sym_373⟩
theorem aux_sym_6589 (g : aux_sym_6058 Q) (l : D.n ≤ Q) {M : aux_sym_5046 D.n ℚ} (m : AuxNs643 j Q M) (b : ∀ i, aux_sym_3383 j Q (v i)) (i) : aux_sym_3383 (j + 4) Q ((M *ᵥ v) i) :=
  aux_sym_3383.aux_sym_39 g (.aux_decl_256 ((Fintype.card_fin _).trans_le l)) fun i' => (m i i').mul (b i')
theorem aux_sym_260 (g : aux_sym_6058 Q) (l : D.n ≤ Q) {M : aux_sym_5046 D.n ℚ} (m : AuxNs643 4 Q M) (b : ∀ i, aux_sym_3383 0 Q (v i)) {c : ℤ} (d : |c| ≤ 99)
    (p : ∀ i, aux_sym_3383 j Q (w i)) (i) : aux_sym_3383 (j + 10) Q (aux_decl_381 M c v w i) :=
  (aux_sym_6589 (j := j + 4) g l m.mono (fun i => (p i).mono) i).add ((aux_decl_106 d).mul (b i)).mono
variable (g : aux_sym_6058 R) (s : aux_sym_270 D.L R)
include g
theorem aux_sym_3560 (h : aux_sym_8288 R j v) : ∃ (d : ℚ) (w : aux_sym_3583 D.n ℤ), d ≠ 0 ∧ aux_sym_7755 w = d • v ∧ ∀ i, |w i| ≤ E (j + 1) R := by
  have p := (E j R).factorial_pos
  refine ⟨(E j R).factorial, fun i => (((E j R).factorial : ℚ) * v i).num, Nat.cast_ne_zero.2 p.ne', funext fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, e⟩ := Nat.dvd_factorial (v i).den_pos (h i).2
    refine Rat.coe_int_num_of_den_eq_one ?_
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  · rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 ((aux_sym_3383.mul ⟨_, ⟨by simp, p⟩, (aux_sym_3620.Le.aux_decl_256 (j := 0) le_rfl).aux_lem_357⟩ (h.aux_decl_295 2 i)).aux_sym_302 g).1
include s
theorem aux_lem_19021 (h : aux_sym_8288 R j x) : AuxNs643 4 (E j R) (ad D.L ℚ x) := aux_lem_22365 s (aux_sym_3620.aux_sym_6058.E g j) (aux_sym_3620.aux_le_lem_6896 j R) (h.aux_decl_295 0)
theorem aux_lem_16305 (h : aux_sym_8288 R j x) (b : aux_sym_8288 R j v) : aux_sym_8288 R (j + 1) (ad D.L ℚ x *ᵥ v) := fun i =>
  (aux_sym_6589 (aux_sym_3620.aux_sym_6058.E g j) (aux_sym_3620.aux_sym_8093 j s.1) (aux_lem_19021 g s h) (b.aux_decl_295 4) i).aux_sym_302 g
theorem aux_lem_18705 (h : aux_sym_8288 R j x) (b : aux_sym_8288 R j v) {l : ℤ} (c : |l| ≤ 2) : aux_sym_8288 R (j + 1) (aux_decl_188 (ad D.L ℚ x) l v) := fun i => by
  have t := fun j' w => @aux_sym_260 D _ j' v w (aux_sym_3620.aux_sym_6058.E g j) (aux_sym_3620.aux_sym_8093 j s.1) _ (aux_lem_19021 g s h) (b.aux_decl_295 0)
  obtain ⟨c, d⟩ := abs_le.1 c
  refine (aux_sym_3383.mul ((aux_decl_106 (c := 24) (by decide)).imp fun _ a => ⟨aux_lem_7544 a.1, a.2⟩)
    (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (b.aux_decl_295 0)))) i)).aux_sym_302 g <;> interval_cases l <;> decide
theorem aux_eq_lem_16510 (h : aux_sym_8288 R j e) (c : ad D.L ℚ e ^ 3 = 0) : ∃ z, aux_sym_8288 R (j + 3) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e := by
  obtain ⟨z, hz'⟩ := aux_sym_5566.aux_sym_5531.aux_eq_lem_15592 (det_ne_zero_lem_7 D.mem) ⟨3, c⟩
  have n := fun j => (Fintype.card_fin _).trans_le (aux_sym_3620.aux_sym_8093 j s.1)
  obtain ⟨G, p, b⟩ := aux_sym_378 _ _ _ _ (aux_sym_3620.aux_sym_6058.E g (j + 1)) (n _) (n _) fun x y =>
    (AuxNs643.mul (aux_sym_3620.aux_sym_6058.E g j) (n j) (aux_lem_19021 g s h) (aux_lem_19021 g s h) x y).aux_sym_302 g
  refine ⟨G *ᵥ ((-2 : ℚ) • e), fun i => (aux_sym_6589 (j := 1) (aux_sym_3620.aux_sym_6058.E g (j + 2)) (aux_sym_3620.aux_sym_8093 _ s.1) (fun x y => .aux_decl_256 (b x y) le_rfl)
    (fun i => (aux_decl_106 (c := -2) (by decide)).mul ((h.mono (by omega)).aux_decl_295 0 i)) i).aux_sym_302 g, ?_⟩
  generalize ad D.L ℚ e * ad D.L ℚ e = M at *
  rw [← hz', mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, p]
theorem aux_sym_5325 {h : Fin a → aux_sym_3583 D.n ℚ} (b : aux_sym_8288 R j e) (c : ad D.L ℚ e ^ 3 = 0) (t : Finset (Fin a))
    (H : ∀ l ∈ t, aux_sym_8288 R j (h l) ∧ (∀ v, aux_sym_2651 (ad D.L ℚ (h l)) v) ∧ ad D.L ℚ (h l) *ᵥ e = (2 : ℚ) • e ∧ ∀ k ∈ t, ad D.L ℚ (h k) *ᵥ h l = 0) :
    ∃ z, aux_sym_8288 R (j + 3 + #t) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e ∧ ∀ l ∈ t, ad D.L ℚ (h l) *ᵥ z = (-2 : ℚ) • z := by
  induction t using Finset.cons_induction with
  | empty => exact (aux_eq_lem_16510 g s b c).imp fun z a => ⟨a.1, a.2, by simp⟩
  | cons k t m ih =>
    obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := ih fun l p => let ⟨a, b, c, d⟩ := H l (mem_cons_of_mem p); ⟨a, b, c, fun k q => d k (mem_cons_of_mem q)⟩
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := H k (mem_cons_self _ _)
    refine ⟨aux_decl_188 (ad D.L ℚ (h k)) (-2) z, card_cons m ▸ aux_lem_18705 g s (aux_sym_5336.mono (by omega)) aux_sym_7014 (by decide), aux_eq_lem_896 (μ := 4) (fun v => ?_) aux_sym_619 ?_,
      (forall_mem_cons _ _).2 ⟨aux_eq_lem_4524 (aux_sym_5555 z) (by decide), fun l p => aux_eq_lem_5618 (aux_decl_411 (aux_sym_9236 l (mem_cons_of_mem p))) (aux_sym_2634 l p)⟩⟩
    · simp only [← mulVec_mulVec, aux_sym_4323 aux_sym_3657, mulVec_add, mulVec_smul]; module
    · rw [mulVec_smul, aux_sym_3657]; module
theorem aux_lem_16391 {e : Fin a → aux_sym_3583 D.n ℚ} (b : ∀ k, aux_sym_8288 R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, aux_sym_6445 (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) (t : Finset (Fin a)) :
    ∃ p : Fin a → aux_sym_3583 D.n ℚ × aux_sym_3583 D.n ℚ, ∀ k ∈ t, aux_sym_8288 R (#t * (a + 5) + 1) (p k).1 ∧ aux_sym_8288 R (#t * (a + 5) + 1) (p k).2 ∧
      aux_sym_6445 (e k) (p k).1 (p k).2 ∧ ∀ l ∈ t, (k ≤ l → ad D.L ℚ (p l).1 *ᵥ (p k).2 = (-2 : ℚ) • (p k).2) ∧ ad D.L ℚ (p l).1 *ᵥ (p k).1 = 0 := by
  induction t using Finset.induction_on_min with
  | empty => exact ⟨0, by simp⟩
  | insert k t m ih =>
    obtain ⟨p, H⟩ := ih
    have w := fun l o => key l _ _ (H l o).2.2.1 k (m l o).le
    obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_5325 g s ((b k).mono le_add_self) (c k) t fun l o =>
      ⟨(H l o).1, aux_lem_32386 (H l o).2.2.1, w l o, fun i r => ((H l o).2.2.2 i r).2⟩
    have T := aux_lem_6049 (c k) aux_sym_619
    have h0 : ∀ l ∈ t, ad D.L ℚ (p l).1 *ᵥ ad D.L ℚ (e k) *ᵥ z = 0 := fun l o => by rw [aux_eq_lem_4035 (w l o) (aux_sym_2634 l o)]; module
    have h1 := aux_lem_16305 g s ((b k).mono (by omega)) aux_sym_7014
    have h2 := aux_lem_18705 g s h1 (aux_sym_7014.mono (by omega)) (l := -2) (by decide)
    have aux_sym_741 : #t ≤ a := (card_le_univ t).trans_eq (Fintype.card_fin a)
    have u : ∀ x, ∀ l ∈ t, Function.update p k x l = p l := fun x l o => Function.update_of_ne (m l o).ne' _ _
    rw [card_insert_of_notMem fun o => (m k o).false, add_one_mul]
    generalize ad D.L ℚ (e k) *ᵥ z = y at *
    use Function.update p k (y, aux_decl_188 (ad D.L ℚ y) (-2) z)
    refine (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩
    · rw [Function.update_self]
      refine ⟨h1.mono (by omega), h2.mono (by omega), T, (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩⟩
      · rw [Function.update_self]; exact ⟨fun _ => T.2.2.2.trans (neg_smul _ _).symm, aux_sym_6513 _⟩
      · rw [u _ l o]; exact ⟨fun _ => aux_eq_lem_5618 (aux_decl_411 (h0 l o)) (aux_sym_2634 l o), h0 l o⟩
    obtain ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := H l o
    rw [u _ l o]
    refine ⟨l1.mono (by omega), aux_sym_1247.mono (by omega), aux_sym_2187, (forall_mem_insert _ _ _).2 ⟨?_, fun i r => ?_⟩⟩
    · rw [Function.update_self]; exact ⟨fun x => absurd (m l o) x.not_gt, by rw [aux_eq_lem_10312, h0 l o, neg_zero]⟩
    · rw [u _ i r]; exact aux_sym_3490 i r
theorem aux_sym_7358 {h : Fin a → aux_sym_3583 D.n ℚ} (b : ∀ k, aux_sym_8288 R j (h k)) (p : ∀ k v, aux_sym_2651 (ad D.L ℚ (h k)) v) (c : ∀ k l, ad D.L ℚ (h k) *ᵥ h l = 0)
    (t : Finset (Fin a)) : ⊤ ≤ Submodule.span ℚ {v | aux_sym_8288 R (j + 1 + #t) v ∧ ∀ k ∈ t, ∃ l : ℤ, ad D.L ℚ (h k) *ᵥ v = (l : ℚ) • v} := by
  induction t using Finset.cons_induction with
  | empty =>
    refine (Pi.basisFun ℚ _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨fun x => ?_, by simp⟩))
    rw [Pi.basisFun_apply, Pi.single_apply]
    exact (aux_sym_3383.aux_lem_591 _ (aux_sym_3383.aux_sym_62 (j := 0))).aux_sym_302 g
  | cons k t m ih =>
    exact ih.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => mem_of_submodule_lem_65 (ad D.L ℚ (h k)) fun l d => Submodule.subset_span
      ⟨card_cons m ▸ aux_lem_18705 g s ((b k).mono (by omega)) v1 d, (forall_mem_cons _ _).2 ⟨⟨l, aux_eq_lem_4524 (p k v) d⟩,
        fun i r => (v2 i r).imp fun _ => aux_eq_lem_5618 (aux_decl_411 (c i k))⟩⟩)
theorem aux_sym_299 (la : a ≤ R) {e : Fin a → aux_sym_3583 D.n ℚ} (b : ∀ k, aux_sym_8288 R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, aux_sym_6445 (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) :
    ∃ (h f : Fin a → aux_sym_3583 D.n ℚ) (P : aux_sym_5046 D.n ℤ) (l : Fin a → Fin D.n → ℤ), (∀ k i, aux_sym_1701 (A 1 R) (h k i)) ∧ (∀ k i, aux_sym_1701 (A 1 R) (f k i)) ∧
      P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, aux_sym_6445 (e k) (h k) (f k) ∧ (∀ j, ad D.L ℚ (h k) *ᵥ h j = 0) ∧
        ∀ i, ad D.L ℚ (h k) *ᵥ aux_sym_7755 (Pᵀ i) = (l k i : ℚ) • aux_sym_7755 (Pᵀ i) ∧ ∀ j, 0 < l k i → 0 ≤ l j i := by
  obtain ⟨p, H⟩ := aux_lem_16391 g s b c key univ
  simp only [mem_univ, forall_true_left, card_fin] at H
  choose H1 H2 aux_sym_5587 aux_sym_9345 aux_sym_7683 using H
  have e1 := aux_sym_7358 g s H1 (fun k => aux_lem_32386 (aux_sym_5587 k)) (fun k l => aux_sym_7683 l k) univ
  simp only [mem_univ, forall_true_left, card_fin] at e1
  have y : E (a * (a + 5) + 1 + 1 + a + 1) R ≤ A 1 R := aux_sym_253 g (by unfold aux_sym_6058 at g; nlinarith)
  obtain ⟨P, d, o⟩ := aux_decl_33 (T := {w | (∀ i, |w i| ≤ A 1 R) ∧ ∀ k, ∃ l : ℤ, ad D.L ℚ (p k).1 *ᵥ aux_sym_7755 w = (l : ℚ) • aux_sym_7755 w})
    (e1.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => by
      obtain ⟨d, w, d0, d1, d2⟩ := aux_sym_3560 g v1
      exact (Submodule.smul_mem_iff _ d0).1 (Submodule.subset_span ⟨w, ⟨fun i => (d2 i).trans (Int.ofNat_le.2 y), fun k =>
        (v2 k).imp fun l z => by rw [d1, mulVec_smul, z, smul_comm]⟩, d1⟩)))
  choose aux_sym_9003 l aux_sym_6212 using o
  refine ⟨_, _, P, fun k i => l i k, fun k i => aux_sym_8854 (aux_lem_31587 ((H1 k).mono (by omega) i) y), fun k i =>
    aux_sym_8854 (aux_lem_31587 ((H2 k).mono (by omega) i) y), d, fun i j => aux_sym_9003 j i, fun k => ⟨aux_sym_5587 k, fun j => aux_sym_7683 j k, fun i => ⟨aux_sym_6212 i k, fun j (z : 0 < l i k) => ?_⟩⟩⟩
  by_contra! z'
  have := aux_sym_94 (aux_sym_5587 (min j k)).2.1 (aux_lem_32386 (aux_sym_5587 k)) (aux_lem_32386 (aux_sym_5587 j)) (key k _ _ (aux_sym_5587 k) _ (min_le_right _ _)) (aux_sym_9345 _ j (min_le_left _ _))
    (aux_sym_6212 i k) (aux_sym_6212 i j) z z'
  rw [aux_sym_6212, smul_eq_zero, Int.cast_eq_zero] at this
  rcases this with t | t
  · rcases min_choice j k with r | r <;> rw [r] at t <;> omega
  · exact d (det_eq_zero_of_column_eq_zero i fun x => Int.cast_eq_zero.1 (congrFun t x))

end aux_sym_4729.AuxNs475.AuxNs3513
