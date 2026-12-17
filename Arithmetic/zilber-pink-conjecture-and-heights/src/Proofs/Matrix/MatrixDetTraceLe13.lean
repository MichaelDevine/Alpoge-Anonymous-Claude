import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs3
import Proofs.Polynomial.PolyMatrixTraceEqZero3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix

section h_step_44320
variable {K : Type} [Field K] (v : Val K)

theorem aux_le_lem_681 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; exact (v.aux_sym_2268 _ _).trans (max_le ih (by simp))

theorem aux_le_lem_7712 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using aux_le_lem_681 v k
  · simpa using aux_le_lem_681 v k

theorem trace_le_lem_9 {M : ℕ} {r : ℝ} (hr : 0 ≤ r) {A : aux_sym_5046 M K} (h : aux_sym_8736 v r A) : v.ν A.trace ≤ r := by
  show v.ν (∑ i, A i i) ≤ r
  exact aux_le_lem_93 _ hr fun i _ => h i i

theorem aux_lem_31548 {M : ℕ} (k : Fin M) : AuxNs34 v 1 (Pi.single k (1 : K)) := by
  intro i
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem aux_le_lem_8139 {M : ℕ} {x : aux_sym_3583 M K} (hx : x ≠ 0) (β : K) {B : ℝ} (h : ∀ σ, 0 ≤ σ → AuxNs34 v σ x → AuxNs34 v (B * σ) (β • x)) :
    v.ν β ≤ B := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra hc; push_neg at hc; exact hx (funext hc)
  have aux_sym_8036 : (Finset.univ : Finset (Fin M)).Nonempty := ⟨p, Finset.mem_univ _⟩
  set σ := Finset.univ.sup' aux_sym_8036 fun k => v.ν (x k)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' aux_sym_8036 fun k => v.ν (x k)
  have hσ : AuxNs34 v σ x := fun k => Finset.le_sup' (fun k => v.ν (x k)) (Finset.mem_univ k)
  have h_step_11501 : 0 < σ := lt_of_lt_of_le (v.ν.pos hp) (hσ p)
  have := h σ h_step_11501.le hσ q
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hq] at this
  exact le_of_mul_le_mul_right this h_step_11501

end h_step_44320

section h_step_21526
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] (v : Val K)

theorem aux_lem_9200 {s : ℝ} (hs : 0 ≤ s) {x : aux_sym_3583 n K} (hx : AuxNs34 v s x) : aux_sym_8736 v s (ad L K x) := by
  intro i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact aux_le_lem_93 _ hs fun k _ => by
    rw [map_mul]
    exact (mul_le_mul (hx k) (aux_le_lem_7712 v _) (v.ν.nonneg _) hs).trans (by rw [mul_one])

theorem matrix_trace_eq_lem_2 : aux_sym_9261 L K = (Int.castRingHom K).mapMatrix (Matrix.of fun i j => (L.c i * L.c j).trace) := by
  ext i j; simp [aux_sym_9261]

theorem det_le_lem_2 : v.ν (aux_sym_9261 L K).det ≤ 1 := by
  rw [matrix_trace_eq_lem_2, ← RingHom.map_det]; exact aux_le_lem_7712 v _

theorem matrix_le_lem_36 (i j : Fin n) : v.ν ((aux_sym_9261 L K).adjugate i j) ≤ 1 := by
  rw [matrix_trace_eq_lem_2, ← RingHom.map_adjugate]; exact aux_le_lem_7712 v _

variable {c : ℕ} {b : ℝ}

theorem det_le_lem_12 (h : AuxNs149 L v c b) : 1 ≤ b ∧ 0 < v.ν (aux_sym_9261 L K).det ∧ (v.ν (aux_sym_9261 L K).det)⁻¹ ≤ b ∧
    ∀ m : ℕ, 0 < m → m ≤ 2 * c → (v.ν (m : K))⁻¹ ≤ b := by
  obtain ⟨-, h2⟩ := h
  rw [map_mul] at h2
  have hF := aux_le_lem_681 v (2 * c).factorial
  have hD := det_le_lem_2 (L := L) v
  have hF0 := v.ν.nonneg ((2 * c).factorial : K)
  have hD0 := v.ν.nonneg (aux_sym_9261 L K).det
  have hb : 0 ≤ b := by
    by_contra hb; push_neg at hb
    have : b * (v.ν ((2 * c).factorial : K) * v.ν (aux_sym_9261 L K).det) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb.le (mul_nonneg hF0 hD0)
    linarith
  have h_step_13365 : 0 < v.ν (aux_sym_9261 L K).det := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, mul_zero] at h2; linarith
  refine ⟨?_, h_step_13365, ?_, ?_⟩
  · nlinarith [mul_le_one₀ hF hD0 hD]
  · rw [inv_le_iff_one_le_mul₀ h_step_13365]
    nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.2 hF)) hD0]
  · intro m hm aux_sym_2239
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm aux_sym_2239
    have hmp : 0 < v.ν (m : K) := by
      have : v.ν ((2 * c).factorial : K) * v.ν (aux_sym_9261 L K).det > 0 := by
        by_contra hc; push_neg at hc; nlinarith
      have hF' : 0 < v.ν ((2 * c).factorial : K) := pos_of_mul_pos_left this hD0
      rw [hk, Nat.cast_mul, map_mul] at hF'
      exact pos_of_mul_pos_left hF' (v.ν.nonneg _)
    rw [hk, Nat.cast_mul, map_mul] at h2
    have aux_sym_6640 := aux_le_lem_681 v k
    rw [inv_le_iff_one_le_mul₀ hmp]
    calc (1 : ℝ) ≤ b * (v.ν (m : K) * v.ν (k : K) * v.ν (aux_sym_9261 L K).det) := h2
      _ ≤ b * (v.ν (m : K) * 1 * 1) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_6640 (v.ν.nonneg _)) hD hD0 (by positivity)
      _ = b * v.ν (m : K) := by ring

theorem aux_lem_12943 (h : AuxNs149 L v c b) {y : aux_sym_3583 n K} {s : ℝ} (hs : 0 ≤ s) (hy : AuxNs34 v s (aux_sym_9261 L K *ᵥ y)) : AuxNs34 v (b * s) y := by
  obtain ⟨hb, h_step_13365, h_step_46571, -⟩ := det_le_lem_12 v h
  have h1 : (aux_sym_9261 L K).det • y = (aux_sym_9261 L K).adjugate *ᵥ (aux_sym_9261 L K *ᵥ y) := by
    rw [mulVec_mulVec, Matrix.adjugate_mul, aux_eq_lem_640, one_mulVec]
  have h2 : AuxNs34 v (1 * s) ((aux_sym_9261 L K).adjugate *ᵥ (aux_sym_9261 L K *ᵥ y)) :=
    aux_sym_8736.aux_sym_317 (fun i j => matrix_le_lem_36 v i j) hy zero_le_one hs
  intro l
  have := h2 l
  rw [← h1, one_mul, Pi.smul_apply, smul_eq_mul, map_mul] at this
  have aux_sym_4173 : v.ν (y l) ≤ s / v.ν (aux_sym_9261 L K).det := by rw [le_div_iff₀ h_step_13365]; linarith
  calc v.ν (y l) ≤ s / v.ν (aux_sym_9261 L K).det := aux_sym_4173
    _ = (v.ν (aux_sym_9261 L K).det)⁻¹ * s := by ring
    _ ≤ b * s := mul_le_mul_of_nonneg_right h_step_46571 hs

end h_step_21526

section h_step_31933
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) (v : Val K)

theorem aux_eq_lem_3788 {c : ℕ} {a : aux_sym_3583 n K} (ha : a ∈ T) (hz : aux_sym_9732 L c a) (j : Fin R.m) : ∃ k : ℤ, R.α j a = k := by
  by_contra hk
  push_neg at hk
  have aux_sym_398 : R.z j ∈ Module.End.eigenspace (ad L K a).mulVecLin (R.α j a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ((R.aux_sym_7358 a ha).2 j).1]
  have aux_sym_7472 : R.z j ∈ ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ := by
    have : R.z j ∈ (⊤ : Submodule K (aux_sym_3583 n K)) := Submodule.mem_top
    rw [← hz] at this
    have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L a i) ≤
        ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ :=
      iSup₂_le fun k hk => le_iSup₂_of_le (f := fun μ (_ : μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c)) =>
        Module.End.eigenspace (ad L K a).mulVecLin μ) (k : K) ⟨k, hk, rfl⟩ le_rfl
    exact hle this
  have hnot : R.α j a ∉ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c) := by
    rintro ⟨k, -, hk'⟩; exact hk k hk'.symm
  have hd := (Module.End.eigenspaces_iSupIndep (ad L K a).mulVecLin).disjoint_biSup hnot
  have := Submodule.disjoint_def.1 hd _ aux_sym_398 aux_sym_7472
  exact aux_ne_zero_lem_548 R j this

theorem sum_eq_lem_766 {s : aux_sym_3583 n K} (hs : s ∈ T) : ad L K s = ∑ j, R.α j s • R.π j := by
  refine aux_eq_lem_12154 fun y => ?_
  rw [sum_eq_lem_525 R hs, Matrix.sum_mulVec]
  simp only [aux_eq_lem_640]

theorem aux_lem_10288 {c : ℕ} {b : ℝ} (ok : AuxNs149 L v c b) (hπ : ∀ i, aux_sym_8736 v b (R.π i)) {a : aux_sym_3583 n K} (ha : a ∈ T)
    (hz : aux_sym_9732 L c a) : AuxNs34 v (b * b) a := by
  obtain ⟨hb, -⟩ := det_le_lem_12 v ok
  refine aux_lem_12943 v ok (by linarith) fun k => ?_
  have e1 : (aux_sym_9261 L K *ᵥ a) k = Pi.single k 1 ⬝ᵥ aux_sym_9261 L K *ᵥ a := by rw [single_dotProduct, one_mul]
  rw [e1, aux_sym_6671.L.trace_eq_lem_82, sum_eq_lem_766 R ha, Finset.mul_sum, Matrix.trace_sum]
  refine aux_le_lem_93 _ (by linarith) fun j _ => ?_
  obtain ⟨m, hm⟩ := aux_eq_lem_3788 R ha hz j
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, map_mul, hm]
  have h1 := trace_le_lem_9 v (by linarith : (0 : ℝ) ≤ 1 * b)
    (aux_sym_8736.mul (aux_lem_9200 (L := L) v zero_le_one (aux_lem_31548 v k)) (hπ j) zero_le_one (by linarith))
  calc v.ν (m : K) * v.ν (ad L K (Pi.single k 1) * R.π j).trace ≤ 1 * (1 * b) :=
        mul_le_mul (aux_le_lem_7712 v m) h1 (v.ν.nonneg _) zero_le_one
    _ = b := by ring

end h_step_31933

section h_step_4849
variable {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {K : Type} [Field K] [CharZero K]

def matrixTraceLinearMapDef (L : MatrixSumStruct n) (e : aux_sym_5046 n K) (b : aux_sym_3583 n K) : aux_sym_3583 n K →ₗ[K] K where
  toFun a := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
  map_add' x y := by simp only [mulVec_add, aux_sym_6671.L.aux_sym_5935, add_mul, Matrix.trace_add]
  map_smul' c x := by
    simp only [mulVec_smul, aux_sym_6671.L.aux_sym_8511, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]

theorem trace_eq_lem_76 (e : aux_sym_5046 n K) (a b : aux_sym_3583 n K) :
    matrixTraceLinearMapDef L e b a = (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := rfl

theorem aux_eq_lem_15670 {e : aux_sym_5046 n K} (he : e * e = e) (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (a b : aux_sym_3583 n K) :
    matrixTraceLinearMapDef L e b a = matrixTraceLinearMapDef L e a b := by
  have hA := h_step_50760 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  rw [trace_eq_lem_76, trace_eq_lem_76, mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]

theorem aux_eq_lem_4139 {e : aux_sym_5046 n K} (he : e * e = e) (a b : aux_sym_3583 n K) : matrixTraceLinearMapDef L e (e *ᵥ b) a = matrixTraceLinearMapDef L e b a := by
  have h2 : e *ᵥ (e *ᵥ b) = e *ᵥ b := by rw [mulVec_mulVec, he]
  rw [trace_eq_lem_76, trace_eq_lem_76, h2]

theorem aux_eq_lem_13056 {e : aux_sym_5046 n K} (he : e * e = e) (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (x y b : aux_sym_3583 n K) : matrixTraceLinearMapDef L e b (ad L K (e *ᵥ x) *ᵥ y) = -matrixTraceLinearMapDef L e (ad L K (e *ᵥ x) *ᵥ b) y := by
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := h_step_50760 _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (aux_eq_lem_15838 hX z).symm
  rw [trace_eq_lem_76, trace_eq_lem_76, h2, h2, aux_sym_6671.L.aux_eq_lem_5927, aux_sym_6671.L.aux_eq_lem_5927]
  set X := ad L K (e *ᵥ x)
  set Y := ad L K (e *ᵥ y)
  set Z := ad L K (e *ᵥ b)
  have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
    rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
  simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [key]; ring

theorem eq_zero_of_submodule_lem_2 {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) {e : aux_sym_5046 n K} (he : e * e = e)
    (h_step_50760 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    (∀ s ∈ T, matrixTraceLinearMapDef L e s (R.z i) = 0) ∧ ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.aux_sym_6568 i → matrixTraceLinearMapDef L e (R.z j) (R.z i) = 0 := by
  have aux_sym_7728 := aux_eq_lem_15537 R he h_step_50760 hT hi
  have aux_sym_514 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 i).1, aux_eq_lem_7623]
  have hinv := aux_eq_lem_13056 (L := L) he h_step_50760
  have hs := aux_eq_lem_15670 (L := L) he h_step_50760
  have h0 : ∀ a, matrixTraceLinearMapDef L e 0 a = 0 := fun a => by rw [hs, map_zero]
  constructor
  · intro s hs'
    have h := hinv (R.c i) (R.z i) s
    rw [aux_sym_7728, aux_sym_514, (R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).1 s hs', h0, neg_zero, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  · intro j hj hj2
    obtain ⟨s, hs', aux_sym_8036⟩ : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.aux_sym_6568 i) fun s hs => by rw [((R.aux_sym_7358 s hs).2 i).2]; linear_combination hc s hs)
    have aux_sym_2136 := aux_sym_3887 R hT hs'
    have h := hinv s (R.z i) (R.z j)
    rw [((R.aux_sym_7358 _ aux_sym_2136).2 i).1, ((R.aux_sym_7358 _ aux_sym_2136).2 j).1, aux_eq_lem_8627 R h_step_50760 hT hi hs', aux_eq_lem_8627 R h_step_50760 hT hj hs', map_smul,
      smul_eq_mul, ← hs (R.α j s • R.z j) (R.z i), map_smul, smul_eq_mul, hs (R.z j) (R.z i)] at h
    have h2 : (R.α i s + R.α j s) * matrixTraceLinearMapDef L e (R.z j) (R.z i) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left aux_sym_8036

theorem trace_eq_of_submodule_lem {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) (j : Fin R.m) (M : aux_sym_5046 n K) :
    ∃ β : K, R.π j *ᵥ (M *ᵥ R.z j) = β • R.z j ∧ (R.π j * M).trace = β := by
  obtain ⟨p, hp⟩ : ∃ p, R.z j p ≠ 0 := by
    by_contra hc; push_neg at hc; exact aux_ne_zero_lem_548 R j (funext hc)
  obtain ⟨r, hrd⟩ : ∃ r : aux_sym_3583 n K, r = fun q => R.π j p q / R.z j p := ⟨_, rfl⟩
  have hr : ∀ y, R.π j *ᵥ y = (r ⬝ᵥ y) • R.z j := by
    intro y
    obtain ⟨c, hc⟩ := aux_eq_lem_4626 R j y
    have hcp : c = (R.π j *ᵥ y) p / R.z j p := by
      rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hp, mul_one]
    rw [hc, hcp]
    congr 1
    simp only [hrd, dotProduct, mulVec, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hπ : R.π j = Matrix.vecMulVec (R.z j) r := by
    refine aux_eq_lem_12154 fun y => ?_
    rw [hr]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  refine ⟨r ⬝ᵥ (M *ᵥ R.z j), hr _, ?_⟩
  rw [hπ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem eq_of_submodule_lem_35 {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) {e : aux_sym_5046 n K} (he : e * e = e)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) (y : aux_sym_3583 n K) :
    R.π i *ᵥ (e *ᵥ y) = e *ᵥ (R.π i *ᵥ y) := by
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  have hpj : ∀ j, R.π i *ᵥ (e *ᵥ (R.π j *ᵥ y)) = if i = j then e *ᵥ (R.π j *ᵥ y) else 0 := by
    intro j
    obtain ⟨c, hc⟩ := aux_eq_lem_4626 R j y
    rw [hc, mulVec_smul, mulVec_smul]
    rcases aux_sym_3177 R he hT j with h | h
    · rw [h, aux_eq_lem_9363]; split_ifs <;> simp
    · rw [h, mulVec_zero]; simp
  rw [hd, mulVec_add, aux_sym_3700 R i (aux_sym_3887 R hT (R.dec y).1), zero_add, mulVec_sum]
  simp_rw [hpj]
  simp

end h_step_4849

section auxDef_11606
variable {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (aux_sym_3583 n K)}
  (R : AuxNs2394 L T) (v : Val K)

theorem aux_lem_13215 {M : ℕ} {s s' : ℝ} {x : aux_sym_3583 M K} (h : AuxNs34 v s x) (hs : s ≤ s') : AuxNs34 v s' x := fun i => (h i).trans hs

theorem aux_eq_lem_4387 {M : ℕ} {e' A : aux_sym_5046 M K} (h : e'ᵀ * A = A * e') (u x : aux_sym_3583 M K) :
    (e' *ᵥ u) ⬝ᵥ A *ᵥ x = u ⬝ᵥ A *ᵥ (e' *ᵥ x) := by
  rw [← vecMul_transpose e' u, ← dotProduct_mulVec, mulVec_mulVec, h, ← mulVec_mulVec]

theorem aux_lem_14185 {c : ℕ} {b : ℝ} (h_step_33489 : AuxNs149 L' v c b) {u : aux_sym_3583 n' K} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ k, v.ν (u ⬝ᵥ aux_sym_9261 L' K *ᵥ Pi.single k 1) ≤ s) : AuxNs34 v (b * s) u :=
  aux_lem_12943 v h_step_33489 hs fun k => by
    have e1 : (aux_sym_9261 L' K *ᵥ u) k = u ⬝ᵥ aux_sym_9261 L' K *ᵥ Pi.single k 1 := by
      rw [aux_sym_6671.L.aux_eq_lem_3627, single_dotProduct, one_mul]
    rw [e1]; exact h k

theorem of_matrix_lem_128 {c : ℕ} {b : ℝ} (h_step_33489 : AuxNs149 L' v c b) (hc : 2 * n ≤ c) {e : aux_sym_5046 n K} {e' : aux_sym_5046 n' K}
    {φ : Matrix (Fin n') (Fin n) K} (hp : AuxNs30 L L' e e' φ) (aux_sym_8119 : R.aux_sym_9112 e) (aux_sym_7719 : aux_sym_8736 v b e') (hgd : R.AuxStruct77 v φ b) :
    R.aux_sym_9917 v e φ (b ^ 6) := by
  obtain ⟨hb, -, -, hm⟩ := det_le_lem_12 v h_step_33489
  have aux_sym_989 : (0 : ℝ) ≤ b := by linarith
  have h_step_51704 : (0 : ℝ) ≤ b * b := mul_nonneg aux_sym_989 aux_sym_989
  have hinj := eq_zero_of_matrix_lem_9 hp
  obtain ⟨q, q', aux_sym_2439, hq4, -, -, h_step_55426⟩ := trace_le_of_matrix_lem_3 R hp aux_sym_8119
  have hp' := hp
  obtain ⟨⟨he, -, h_step_50760, -, -⟩, ⟨h_step_43535, h_step_42146, -, -, -⟩, hpe, hr, hpa⟩ := hp'
  obtain ⟨hT, h_step_19544, -⟩ := aux_sym_8119
  have hqb : (v.ν (q : K))⁻¹ ≤ b := hm q aux_sym_2439 (by omega)
  have h2b : (v.ν (2 : K))⁻¹ ≤ b := by
    have := hm 2 (by norm_num) (by have := h_step_33489.1; omega)
    simpa using this
  have hψ : ∀ w y, φ *ᵥ (ad L K (e *ᵥ w) *ᵥ y) = ad L' K (φ *ᵥ w) *ᵥ (φ *ᵥ y) := fun w y => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hκ : ∀ a w, v.ν ((φ *ᵥ a) ⬝ᵥ aux_sym_9261 L' K *ᵥ (φ *ᵥ w)) ≤ b * v.ν (matrixTraceLinearMapDef L e w a) := by
    intro a w
    have h := h_step_55426 a w
    have h_step_20504 : (q : K) ≠ 0 := by exact_mod_cast aux_sym_2439.ne'
    have e1 : (φ *ᵥ a) ⬝ᵥ aux_sym_9261 L' K *ᵥ (φ *ᵥ w) = (q' : K) * matrixTraceLinearMapDef L e w a / q := by
      rw [eq_div_iff h_step_20504, mul_comm, h, trace_eq_lem_76]
    rw [e1, map_div₀, map_mul, div_eq_mul_inv]
    calc v.ν (q' : K) * v.ν (matrixTraceLinearMapDef L e w a) * (v.ν (q : K))⁻¹ ≤ 1 * v.ν (matrixTraceLinearMapDef L e w a) * b :=
          mul_le_mul (mul_le_mul_of_nonneg_right (aux_le_lem_681 v q') (v.ν.nonneg _)) hqb (inv_nonneg.2 (v.ν.nonneg _))
            (mul_nonneg zero_le_one (v.ν.nonneg _))
      _ = b * v.ν (matrixTraceLinearMapDef L e w a) := by ring
  have hku : ∀ u, e' *ᵥ u = u → ∀ k, ∃ w, AuxNs34 v b (φ *ᵥ w) ∧
      u ⬝ᵥ aux_sym_9261 L' K *ᵥ Pi.single k 1 = u ⬝ᵥ aux_sym_9261 L' K *ᵥ (φ *ᵥ w) := by
    intro u hu k
    have hmem : e' *ᵥ Pi.single k 1 ∈ LinearMap.range φ.mulVecLin := by rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    have hw' : φ *ᵥ w = e' *ᵥ Pi.single k 1 := hw
    refine ⟨w, ?_, ?_⟩
    · rw [hw']; exact aux_lem_13215 v (aux_sym_8736.aux_sym_317 aux_sym_7719 (aux_lem_31548 v k) aux_sym_989 zero_le_one) (by rw [mul_one])
    · rw [hw', ← aux_eq_lem_4387 h_step_42146, hu]
  have h_step_47391 : ∀ a, e' *ᵥ (φ *ᵥ a) = φ *ᵥ a := by
    intro a
    have : φ *ᵥ a ∈ LinearMap.range e'.mulVecLin := by rw [← hr]; exact ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := this
    have hy' : e' *ᵥ y = φ *ᵥ a := hy
    rw [← hy', mulVec_mulVec, h_step_43535]
  have h_step_16381 : ∀ j y s, 0 ≤ s → AuxNs34 v s (φ *ᵥ y) → AuxNs34 v (b * s) (φ *ᵥ (R.π j *ᵥ y)) := hgd
  refine ⟨?_, ?_⟩
  · intro i hi j k
    by_cases hx0 : v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k) = 0
    · rw [hx0, mul_zero]; exact pow_nonneg aux_sym_989 6
    have hxp : 0 < v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k) := lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm hx0)
    have aux_sym_7728 := aux_eq_lem_15537 R he h_step_50760 hT hi
    have aux_sym_514 : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.aux_sym_7358 _ (aux_mem_lem_2639 R i)).2 i).1, aux_eq_lem_7623]
    obtain ⟨q0, h_step_23465, -, -⟩ := trace_ne_zero_of_alg_hom_lem (ad L K (R.c i) * ad L K (R.c i) * e) 4
      (alg_hom_ne_zero_lem_42 _ (aux_lem_10565 R he h_step_50760 hT h_step_19544 hi))
    have hcc : matrixTraceLinearMapDef L e (R.c i) (R.c i) = q0 := by rw [trace_eq_lem_76, aux_sym_7728]; exact h_step_23465
    have h_step_16059 : (2 : K) * matrixTraceLinearMapDef L e (R.z (R.aux_sym_6568 i)) (R.z i) = q0 := by
      have h := aux_eq_lem_13056 (L := L) he h_step_50760 (R.z i) (R.z (R.aux_sym_6568 i)) (R.c i)
      have e0 : ad L K (R.z i) *ᵥ R.z (R.aux_sym_6568 i) = R.c i := rfl
      have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by rw [aux_sym_6671.L.aux_eq_lem_10312, aux_sym_514, neg_smul]
      rw [hi, e0, e1, aux_eq_lem_15670 he h_step_50760 (R.z (R.aux_sym_6568 i)) ((-2 : K) • R.z i), map_smul, smul_eq_mul] at h
      linear_combination -h + hcc
    have hX : v.ν (matrixTraceLinearMapDef L e (R.z (R.aux_sym_6568 i)) (R.z i)) ≤ b := by
      have h_step_21213 : (2 : K) ≠ 0 := two_ne_zero
      have : matrixTraceLinearMapDef L e (R.z (R.aux_sym_6568 i)) (R.z i) = (q0 : K) / 2 := by rw [eq_div_iff h_step_21213, mul_comm, h_step_16059]
      rw [this, map_div₀, div_eq_mul_inv]
      calc v.ν (q0 : K) * (v.ν (2 : K))⁻¹ ≤ 1 * b := mul_le_mul (aux_le_lem_681 v q0) h2b (inv_nonneg.2 (v.ν.nonneg _)) zero_le_one
        _ = b := one_mul b
    have hl : ∀ l, v.ν ((φ *ᵥ R.z i) ⬝ᵥ aux_sym_9261 L' K *ᵥ Pi.single l 1) ≤
        b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k)) := by
      intro l
      obtain ⟨w, hw, aux_sym_5848⟩ := hku _ (h_step_47391 _) l
      rw [aux_sym_5848]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ aux_sym_989)
      obtain ⟨μ, hμ⟩ := aux_eq_lem_4626 R (R.aux_sym_6568 i) (e *ᵥ w)
      have hsum : matrixTraceLinearMapDef L e w (R.z i) = μ * matrixTraceLinearMapDef L e (R.z (R.aux_sym_6568 i)) (R.z i) := by
        rw [← aux_eq_lem_4139 he, aux_eq_lem_15670 he h_step_50760 (R.z i) (e *ᵥ w)]
        have h_step_33282 : e *ᵥ w = (e *ᵥ w - ∑ j, R.π j *ᵥ (e *ᵥ w)) + ∑ j, R.π j *ᵥ (e *ᵥ w) := by abel
        rw [h_step_33282, map_add, map_sum, aux_eq_lem_15670 he h_step_50760 _ (R.z i), (eq_zero_of_submodule_lem_2 R he h_step_50760 hT hi).1 _ (R.dec _).1, zero_add,
          Finset.sum_eq_single (R.aux_sym_6568 i)]
        · rw [hμ, map_smul, smul_eq_mul, aux_eq_lem_15670 he h_step_50760 (R.z (R.aux_sym_6568 i)) (R.z i)]
        · intro j _ hj
          obtain ⟨h_step_10221, h_step_14393⟩ := aux_eq_lem_4626 R j (e *ᵥ w)
          rw [h_step_14393, map_smul, smul_eq_mul, aux_eq_lem_15670 he h_step_50760 (R.z j) (R.z i)]
          rcases aux_sym_3177 R he hT j with hj' | hj'
          · rw [(eq_zero_of_submodule_lem_2 R he h_step_50760 hT hi).2 j hj' hj, mul_zero]
          · rw [trace_eq_lem_76, hj', aux_sym_6671.L.aux_eq_zero_lem_1359]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, map_mul]
      have h_step_34433 : v.ν μ * v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k) ≤ b * b := by
        have hy2 : AuxNs34 v b (φ *ᵥ (e *ᵥ w)) := by rw [mulVec_mulVec, hpe]; exact hw
        have := h_step_16381 (R.aux_sym_6568 i) (e *ᵥ w) b aux_sym_989 hy2 k
        rwa [hμ, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul] at this
      have hμ' : v.ν μ ≤ b * b / v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k) := by rw [le_div_iff₀ hxp]; exact h_step_34433
      calc v.ν μ * v.ν (matrixTraceLinearMapDef L e (R.z (R.aux_sym_6568 i)) (R.z i)) ≤ (b * b / v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k)) * b :=
            mul_le_mul hμ' hX (v.ν.nonneg _) (div_nonneg h_step_51704 hxp.le)
        _ = b * (b * b) / v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k) := by ring
    have hu := aux_lem_14185 v h_step_33489 (mul_nonneg aux_sym_989 (div_nonneg (mul_nonneg aux_sym_989 h_step_51704) hxp.le)) hl j
    calc v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k)
        ≤ b * (b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k))) * v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k) :=
          mul_le_mul_of_nonneg_right hu hxp.le
      _ = b * (b * (b * (b * b))) * ((v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k))⁻¹ * v.ν ((φ *ᵥ R.z (R.aux_sym_6568 i)) k)) := by ring
      _ = b ^ 5 := by rw [inv_mul_cancel₀ hxp.ne']; ring
      _ ≤ b ^ 6 := pow_le_pow_right₀ hb (by norm_num)
  · intro s hs r hr0 h_step_26456
    have aux_sym_2136 := aux_sym_3887 R hT hs
    have h_step_7635 : e *ᵥ (e *ᵥ s) = e *ᵥ s := by rw [mulVec_mulVec, he]
    have aux_sym_9763 : 0 ≤ r * (b * b) := mul_nonneg hr0 h_step_51704
    have hk : ∀ k, v.ν ((φ *ᵥ (e *ᵥ s)) ⬝ᵥ aux_sym_9261 L' K *ᵥ Pi.single k 1) ≤ b * (r * (b * b)) := by
      intro k
      obtain ⟨w, hw, aux_sym_5848⟩ := hku _ (h_step_47391 _) k
      rw [aux_sym_5848]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ aux_sym_989)
      rw [trace_eq_lem_76, h_step_7635, sum_eq_lem_766 R aux_sym_2136, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
      refine aux_le_lem_93 _ aux_sym_9763 fun j _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, map_mul, Matrix.mul_assoc (R.π j)]
      obtain ⟨β, h_step_10953, h_step_6493⟩ := trace_eq_of_submodule_lem R j (ad L K (e *ᵥ w) * e)
      rw [h_step_6493]
      rcases aux_sym_3177 R he hT j with hj | hj
      · rw [aux_eq_lem_8627 R h_step_50760 hT hj hs]
        refine mul_le_mul (h_step_26456 j hj) ?_ (v.ν.nonneg _) hr0
        refine aux_le_lem_8139 v (fun h0 => aux_ne_zero_lem_548 R j (hinj _ hj h0)) β fun σ hσ hx => ?_
        rw [← mulVec_mulVec, hj] at h_step_10953
        have e2 : β • (φ *ᵥ R.z j) = φ *ᵥ (R.π j *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [h_step_10953, mulVec_smul]
        rw [e2]
        have h3 : AuxNs34 v (b * σ) (φ *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [hψ]; exact aux_sym_8736.aux_sym_317 (aux_lem_9200 v aux_sym_989 hw) hx aux_sym_989 hσ
        exact aux_lem_13215 v (h_step_16381 j _ _ (mul_nonneg aux_sym_989 hσ) h3) (le_of_eq (by ring))
      · have h_step_45916 : β = 0 := by
          rw [← mulVec_mulVec, hj, mulVec_zero, mulVec_zero] at h_step_10953
          exact (smul_eq_zero.1 h_step_10953.symm).resolve_right (aux_ne_zero_lem_548 R j)
        rw [h_step_45916, map_zero, mul_zero]; exact aux_sym_9763
    intro k'
    refine ((aux_lem_14185 v h_step_33489 (mul_nonneg aux_sym_989 aux_sym_9763) hk) k').trans ?_
    calc b * (b * (r * (b * b))) = b ^ 4 * r := by ring
      _ ≤ b ^ 6 * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by norm_num)) hr0

end auxDef_11606

theorem aux_lem_17065 : aux_sym_7279 := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, h_step_33489⟩, ⟨hps, aux_sym_8119, -⟩, ⟨hbe, h_step_41068, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := aux_sym_8119
  obtain ⟨hT, -, -⟩ := hsl'
  have h_step_23778 := hps
  obtain ⟨aux_sym_4595, -, -, -, -⟩ := h_step_23778
  have h_step_27032 := aux_sym_4595
  obtain ⟨he, -, h_step_50760, -, -⟩ := h_step_27032
  obtain ⟨hb, -⟩ := det_le_lem_12 v ok
  have aux_sym_989 : (0 : ℝ) ≤ b := by linarith
  refine ⟨of_matrix_lem_128 R v h_step_33489 (by omega) hps aux_sym_8119 h_step_41068 hgd,
    of_matrix_lem_128 R v ok (by omega) ⟨aux_sym_4595, aux_sym_4595, he, rfl, fun a => ?_⟩ aux_sym_8119 hbe ?_, ?_⟩
  · exact (h_step_50760 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show AuxNs34 v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← eq_of_submodule_lem_35 R he hT j y]
    exact aux_sym_8736.aux_sym_317 (hπ j) hy aux_sym_989 hs
  · intro a ha hz
    exact aux_lem_13215 v (aux_lem_10288 R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])

end aux_sym_6671.aux_sym_6929
