import Mathlib
import Proofs.Matrix.MatrixDetFinrank24
import Proofs.Polynomial.PolyMatrixDetLe23
import Proofs.Polynomial.PolyMatrixDetLe22

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] (v : Val K)

theorem aux_le_lem_9728 (a : ℕ) : v.ν (a : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) v.aux_sym_2268

theorem aux_le_lem_1839 (a : ℤ) : v.ν (a : K) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp only [Int.cast_natCast]; exact aux_le_lem_9728 v m
  · simp only [Int.cast_neg, Int.cast_natCast, AbsoluteValue.map_neg]; exact aux_le_lem_9728 v m

theorem det_eq_lem_31 (L : MatrixSumStruct n) : (aux_sym_9261 L K).det = (((aux_sym_9261 L ℤ).det : ℤ) : K) := (Int.cast_det (aux_sym_9261 L ℤ)).symm

theorem aux_le_lem_8817 {c : ℕ} {b : ℝ} (h : AuxNs149 L v c b) : 1 ≤ b := by
  have h1 := h.2
  have h2 : v.ν ((2 * c).factorial * (aux_sym_9261 L K).det) ≤ 1 := by
    rw [det_eq_lem_31]; exact_mod_cast aux_le_lem_1839 v (((2 * c).factorial : ℤ) * (aux_sym_9261 L ℤ).det)
  have h3 := v.ν.nonneg ((2 * c).factorial * (aux_sym_9261 L K).det)
  rcases le_or_gt b 0 with hb | hb
  · nlinarith
  · nlinarith

theorem aux_le_lem_6572 {c : ℕ} {b : ℝ} (h : AuxNs149 L v c b) {a : ℕ} (ha : a ∣ (2 * c).factorial) : v.ν ((a : K)⁻¹) ≤ b := by
  obtain ⟨q, hq⟩ := ha
  have h1 := h.2
  rw [hq, det_eq_lem_31, Nat.cast_mul, map_mul, map_mul] at h1
  have e1 := aux_le_lem_9728 v (K := K) q
  have e2 := aux_le_lem_1839 v (K := K) (aux_sym_9261 L ℤ).det
  have p0 := v.ν.nonneg (a : K)
  have p1 := v.ν.nonneg (q : K)
  have p2 := v.ν.nonneg (((aux_sym_9261 L ℤ).det : ℤ) : K)
  have hb := aux_le_lem_8817 L v h
  have aux_sym_4153 : 1 ≤ b * v.ν (a : K) := by
    calc 1 ≤ b * (v.ν (a : K) * v.ν (q : K) * v.ν (((aux_sym_9261 L ℤ).det : ℤ) : K)) := h1
      _ ≤ b * (v.ν (a : K) * 1 * 1) := by gcongr
      _ = b * v.ν (a : K) := by ring
  have hpos : 0 < v.ν (a : K) := by
    rcases p0.lt_or_eq with p | p
    · exact p
    · rw [← p] at aux_sym_4153; simp at aux_sym_4153; linarith
  rw [map_inv₀, inv_le_iff_one_le_mul₀ hpos]
  linarith [mul_comm b (v.ν (a : K))]

theorem aux_le_lem_9844 {c : ℕ} {b : ℝ} (h : AuxNs149 L v c b) {i : ℕ} (hi : i ≤ 2 * c) : v.ν ((i.factorial : K)⁻¹) ≤ b :=
  aux_le_lem_6572 L v h (Nat.factorial_dvd_factorial hi)

theorem aux_le_lem_5038 {c : ℕ} {b : ℝ} (h : AuxNs149 L v c b) {j : ℤ} (h0 : j ≠ 0) (hj : |j| ≤ c) : v.ν ((j : K)⁻¹) ≤ b := by
  have e0 : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
  have hd : j.natAbs ∣ (2 * c).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 h0) (by omega)
  have := aux_le_lem_6572 L v h hd
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using this
  · simpa [inv_neg, AbsoluteValue.map_neg] using this
end

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K]

theorem aux_eq_lem_7531 (a : K) (M : aux_sym_5046 n K) (x : aux_sym_3583 n K) : (a • M) *ᵥ x = a • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aux_iff_lem_1164 {H y : aux_sym_3583 n K} {i : ℤ} : y ∈ wt L H i ↔ ad L K H *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem aux_mem_lem_918 {H x y : aux_sym_3583 n K} {i j : ℤ} (hx : x ∈ wt L H i) (hy : y ∈ wt L H j) :
    ad L K x *ᵥ y ∈ wt L H (i + j) := by
  rw [aux_iff_lem_1164] at *
  rw [aux_sym_6671.L.aux_sym_211 (L := L), hx, hy, aux_sym_6671.L.aux_sym_8511, aux_eq_lem_7531, mulVec_smul, ← add_smul]
  push_cast; rfl

theorem aux_le_lem_8250 (H : aux_sym_3583 n K) {i j : ℤ} (h : i ≤ j) : lo L H i ≤ lo L H j :=
  iSup₂_mono' fun k hk => ⟨k, hk.trans h, le_rfl⟩

theorem aux_le_lem_3808 (H : aux_sym_3583 n K) (i : ℤ) : wt L H i ≤ lo L H i := le_iSup₂_of_le i le_rfl le_rfl

def linearMapDef_87 (y : aux_sym_3583 n K) : aux_sym_3583 n K →ₗ[K] aux_sym_3583 n K where
  toFun x := ad L K x *ᵥ y
  map_add' a b := by simp [aux_sym_6671.L.aux_sym_5935, add_mulVec]
  map_smul' a b := by simp [aux_sym_6671.L.aux_sym_8511, aux_eq_lem_7531]

theorem aux_mem_lem_74 {H x y : aux_sym_3583 n K} {i j : ℤ} (hx : x ∈ lo L H i) (hy : y ∈ lo L H j) :
    ad L K x *ᵥ y ∈ lo L H (i + j) := by
  have key : ∀ k ≤ i, ∀ x ∈ wt L H k, ad L K x *ᵥ y ∈ lo L H (i + j) := by
    intro k hk x hx
    have : lo L H j ≤ (lo L H (i + j)).comap ((ad L K x).mulVecLin) := by
      refine iSup₂_le fun l hl => ?_
      intro z hz
      exact aux_le_lem_8250 L H (by omega : k + l ≤ i + j) (aux_le_lem_3808 L H _ (aux_mem_lem_918 L hx hz))
    exact this hy
  have : lo L H i ≤ (lo L H (i + j)).comap (linearMapDef_87 L y) := iSup₂_le fun k hk z hz => key k hk z hz
  exact this hx

theorem aux_eq_lem_5647 (H : aux_sym_3583 n K) (i : ℤ) : wt L (-H) i = wt L H (-i) := by
  ext y
  rw [aux_iff_lem_1164, aux_iff_lem_1164, aux_sym_6671.L.aux_eq_lem_14178, Matrix.neg_mulVec, Int.cast_neg, neg_smul, neg_eq_iff_eq_neg]

theorem aux_lem_18057 {c : ℕ} {H : aux_sym_3583 n K} (h : aux_sym_9732 L c H) : aux_sym_9732 L c (-H) := by
  refine eq_top_iff.2 (h.symm.le.trans (iSup₂_le fun i hi => ?_))
  have : wt L H i = wt L (-H) (-i) := by rw [aux_eq_lem_5647, neg_neg]
  rw [this]
  exact le_iSup₂_of_le (-i) (by simp only [Set.mem_Icc] at hi ⊢; omega) le_rfl

theorem aux_eq_lem_12703 {A B : aux_sym_5046 n K} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

variable [CharZero K]

theorem aux_lem_12112 (H : aux_sym_3583 n K) : iSupIndep (wt L H) :=
  (Module.End.eigenspaces_iSupIndep (ad L K H).mulVecLin).comp Int.cast_injective

theorem aux_eq_zero_lem_976 {H x : aux_sym_3583 n K} {i : ℤ} (h1 : x ∈ wt L H i) (h2 : x ∈ lo L H (i - 1)) : x = 0 := by
  have d := (aux_lem_12112 L H).disjoint_biSup (x := i) (y := {j | j ≤ i - 1}) (by simp)
  exact (Submodule.disjoint_def.1 d) x h1 h2

theorem aux_eq_lem_11788 {c : ℕ} {H : aux_sym_3583 n K} (hz : aux_sym_9732 L c H) {k : ℤ} (hk : k ∉ Set.Icc (-c : ℤ) c) : wt L H k = ⊥ := by
  have d := (aux_lem_12112 L H).disjoint_biSup hk
  rw [show (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L H i) = ⊤ from hz, disjoint_top] at d
  exact d

theorem aux_eq_lem_15686 {c : ℕ} {H : aux_sym_3583 n K} (hz : aux_sym_9732 L c H) {j : ℤ} (hj : j < -c) : lo L H j = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun k hk => ?_)
  rw [aux_eq_lem_11788 L hz (by simp only [Set.mem_Icc]; omega)]

theorem aux_eq_lem_2385 {c : ℕ} {H : aux_sym_3583 n K} (hz : aux_sym_9732 L c H) : lo L H c = ⊤ :=
  eq_top_iff.2 (hz.symm.le.trans (iSup₂_le fun i hi => le_iSup₂_of_le i hi.2 le_rfl))

theorem aux_mem_lem_2230 {H y : aux_sym_3583 n K} (hy : y ∈ lo L H (-1)) (k : ℕ) {x : aux_sym_3583 n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l - k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := aux_mem_lem_74 L hy ih
    convert this using 2; push_cast; ring

theorem aux_eq_zero_lem_1456 {c : ℕ} {H y : aux_sym_3583 n K} (hz : aux_sym_9732 L c H) (hy : y ∈ lo L H (-1)) : ad L K y ^ (2 * c + 1) = 0 := by
  refine aux_eq_lem_12703 fun x => ?_
  have hx : x ∈ lo L H c := by rw [aux_eq_lem_2385 L hz]; trivial
  have := aux_mem_lem_2230 L hy (2 * c + 1) hx
  rw [aux_eq_lem_15686 L hz (by push_cast; omega)] at this
  simpa using this
end

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem aux_eq_lem_8005 (q : ℚ) (M : aux_sym_5046 n K) (x : aux_sym_3583 n K) : (q • M) *ᵥ x = (q : K) • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Rat.smul_def, mul_assoc]

theorem sum_eq_of_finset_lem_66 {ι : Type} (s : Finset ι) (M : ι → aux_sym_5046 n K) (x : aux_sym_3583 n K) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

theorem exp_finset_eq_lem {A : aux_sym_5046 n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) :
    IsNilpotent.exp A - 1 = ∑ i ∈ Finset.range (N - 1), ((i + 1).factorial : ℚ)⁻¹ • A ^ (i + 1) := by
  rw [IsNilpotent.exp_eq_sum hN]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, add_sub_cancel_right]

theorem exp_mem_of_submodule_lem_2 {A : aux_sym_5046 n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {W W' : Submodule K (aux_sym_3583 n K)}
    (hW : ∀ i : ℕ, ∀ x ∈ W, A ^ (i + 1) *ᵥ x ∈ W') {x : aux_sym_3583 n K} (hx : x ∈ W) : (IsNilpotent.exp A - 1) *ᵥ x ∈ W' := by
  rw [exp_finset_eq_lem hN h1, sum_eq_of_finset_lem_66]
  exact Submodule.sum_mem _ fun i _ => by rw [aux_eq_lem_8005]; exact W'.smul_mem _ (hW i x hx)

omit [CharZero K] in
theorem of_matrix_lem_312 {ι κ : Type} {A : Matrix ι κ K} {r s : ℝ} (h : aux_sym_8736 v r A) (hs : r ≤ s) : aux_sym_8736 v s A :=
  fun i j => (h i j).trans hs

omit [CharZero K] in
theorem aux_lem_20014 {ι : Type} {x : ι → K} {r s : ℝ} (h : AuxNs34 v r x) (hs : r ≤ s) : AuxNs34 v s x :=
  fun i => (h i).trans hs

omit [CharZero K] in
theorem aux_lem_4399 {A : aux_sym_5046 n K} {R : ℝ} (h : aux_sym_8736 v R A) (h0 : 0 ≤ R) (i : ℕ) : aux_sym_8736 v (R ^ i) (A ^ i) := by
  induction i with
  | zero => simpa using (aux_lem_25994 : aux_sym_8736 v 1 (1 : aux_sym_5046 n K))
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h (pow_nonneg h0 i) h0

theorem exp_lem_13 {A : aux_sym_5046 n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {R B b : ℝ} (hA : aux_sym_8736 v R A) (h0 : 0 ≤ R)
    (h_step_30675 : R ≤ B) (hB : 1 ≤ B) (hb : 0 ≤ b) (hf : ∀ i, i < N → v.ν ((i.factorial : K)⁻¹) ≤ b) :
    aux_sym_8736 v (b * B ^ N * R) (IsNilpotent.exp A - 1) := by
  rw [exp_finset_eq_lem hN h1]
  intro j k
  rw [Matrix.sum_apply]
  refine aux_le_lem_93 _ (mul_nonneg (mul_nonneg hb (pow_nonneg (by linarith) _)) h0) fun i hi => ?_
  have hi' : i + 1 < N := by simp at hi; omega
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  have e1 : v.ν (((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K)) ≤ b := by push_cast; exact hf _ hi'
  have e2 := aux_lem_4399 v hA h0 (i + 1) j k
  have aux_sym_7858 : R ^ (i + 1) ≤ B ^ N * R := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h0 h_step_30675 i).trans (pow_le_pow_right₀ hB (by omega))) h0
  calc _ ≤ b * R ^ (i + 1) := mul_le_mul e1 e2 (v.ν.nonneg _) hb
    _ ≤ b * (B ^ N * R) := by gcongr
    _ = _ := by ring

omit [CharZero K] in
theorem aux_lem_5323 {y : aux_sym_3583 n K} {R : ℝ} (h : AuxNs34 v R y) (h0 : 0 ≤ R) : aux_sym_8736 v R (ad L K y) := by
  intro j k
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine aux_le_lem_93 _ h0 fun i _ => ?_
  rw [map_mul]
  calc _ ≤ R * 1 := mul_le_mul (h i) (aux_le_lem_1839 v _) (v.ν.nonneg _) h0
    _ = R := mul_one R
end

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem mem_of_submodule_lem_120 {V : Submodule K (aux_sym_3583 n K)} (hV : Lie.Sub L V) {y : aux_sym_3583 n K} (hy : y ∈ V) (k : ℕ) {x : aux_sym_3583 n K}
    (hx : x ∈ V) : (ad L K y ^ k) *ᵥ x ∈ V := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV y hy _ ih

theorem aux_eq_lem_4643 (g : GL (Fin n) K) (x : aux_sym_3583 n K) : g.1 *ᵥ x = x + (g.1 - 1) *ᵥ x := by
  rw [sub_mulVec, one_mulVec, add_sub_cancel]

theorem mem_of_submodule_lem_128 {c : ℕ} {V : Submodule K (aux_sym_3583 n K)} (hV : Lie.Sub L V) {H y : aux_sym_3583 n K} (hz : aux_sym_9732 L c H)
    (hy : y ∈ V ⊓ lo L H (-1)) {g : GL (Fin n) K} (hg : aux_sym_2678 L y g) {x : aux_sym_3583 n K} (hx : x ∈ V) : g.1 *ᵥ x ∈ V := by
  rw [aux_eq_lem_4643, hg.2]
  exact V.add_mem hx (exp_mem_of_submodule_lem_2 (aux_eq_zero_lem_1456 L hz hy.2) (by omega) (fun i x hx => mem_of_submodule_lem_120 L hV hy.1 _ hx) hx)

theorem aux_mem_lem_119 {c : ℕ} {H y : aux_sym_3583 n K} (hz : aux_sym_9732 L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : aux_sym_2678 L y g)
    {i : ℤ} {x : aux_sym_3583 n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  rw [aux_eq_lem_4643, add_sub_cancel_left, hg.2]
  refine exp_mem_of_submodule_lem_2 (aux_eq_zero_lem_1456 L hz hy) (by omega) (W := lo L H i) (fun k x hx => ?_) hx
  exact aux_le_lem_8250 L H (by push_cast; omega) (aux_mem_lem_2230 L hy (k + 1) hx)

theorem aux_mem_lem_1553 {c : ℕ} {H y : aux_sym_3583 n K} (hz : aux_sym_9732 L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : aux_sym_2678 L y g)
    {i : ℤ} {x : aux_sym_3583 n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x ∈ lo L H i := by
  have := aux_le_lem_8250 L H (by omega : i - 1 ≤ i) (aux_mem_lem_119 L hz hy hg hx)
  simpa using (lo L H i).add_mem hx this

theorem aux_lem_3312 {y : aux_sym_3583 n K} {g : GL (Fin n) K} (hg : aux_sym_2678 L y g) : aux_sym_2678 L (-y) g⁻¹ := by
  have hn : IsNilpotent (ad L K (-y)) := by rw [aux_sym_6671.L.aux_eq_lem_14178]; exact hg.1.neg
  refine ⟨hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [hg.2, aux_sym_6671.L.aux_eq_lem_14178, ← IsNilpotent.exp_add_of_commute (Commute.neg_right (Commute.refl _)) hg.1 hg.1.neg,
    add_neg_cancel, IsNilpotent.exp_zero]

variable (c : ℕ) (V : Submodule K (aux_sym_3583 n K)) (H : aux_sym_3583 n K)
def listDef_43 (r : ℝ) (s : List (GL (Fin n) K)) : Prop := ∀ g ∈ s, ∃ y ∈ V ⊓ lo L H (-1), AuxNs34 v r y ∧ aux_sym_2678 L y g
variable {c V H}

theorem prod_mem_of_list_lem (hV : Lie.Sub L V) (hz : aux_sym_9732 L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : listDef_43 L v V H r s)
    {x : aux_sym_3583 n K} (hx : x ∈ V) : s.prod.1 *ᵥ x ∈ V := by
  induction s generalizing x with
  | nil => simpa using hx
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    exact mem_of_submodule_lem_128 L hV hz hy hg (ih (fun g' h' => hs g' (by simp [h'])) hx)

theorem prod_mem_of_list_lem_3 (hz : aux_sym_9732 L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : listDef_43 L v V H r s) {i : ℤ}
    {x : aux_sym_3583 n K} (hx : x ∈ lo L H i) : s.prod.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  induction s with
  | nil => simp
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    have e : g.1 *ᵥ (s.prod.1 *ᵥ x) - x = g.1 *ᵥ (s.prod.1 *ᵥ x - x) + (g.1 *ᵥ x - x) := by
      rw [mulVec_sub]; abel
    rw [e]
    exact (lo L H (i - 1)).add_mem (aux_mem_lem_1553 L hz hy.2 hg ih') (aux_mem_lem_119 L hz hy.2 hg hx)

theorem prod_mem_of_list_lem_2 {r : ℝ} {s : List (GL (Fin n) K)} (hs : listDef_43 L v V H r s) : s.prod ∈ aux_sym_9965 L K :=
  (aux_sym_9965 L K).list_prod_mem fun g hg => Subgroup.subset_closure (by
    obtain ⟨y, -, -, e⟩ := hs g hg; exact ⟨y, e⟩)

theorem of_list_lem_18 {r : ℝ} {s : List (GL (Fin n) K)} (hs : listDef_43 L v V H r s) :
    listDef_43 L v V H r (s.map (·⁻¹)).reverse := by
  intro g hg
  simp only [List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  obtain ⟨y, hy, hl, he⟩ := hs g' hg'
  refine ⟨-y, ⟨V.neg_mem hy.1, (lo L H (-1)).neg_mem hy.2⟩, fun i => ?_, aux_lem_3312 L he⟩
  simpa [AbsoluteValue.map_neg] using hl i

theorem prod_of_list_lem_5 (hz : aux_sym_9732 L c H) {b r : ℝ} (h_step_6258 : AuxNs149 L v c b) (h0 : 0 ≤ r) (hr : r ≤ b) {s : List (GL (Fin n) K)}
    (hs : listDef_43 L v V H r s) : aux_sym_8736 v (b ^ ((2 * c + 3) * s.length) * r) (s.prod.1 - 1) := by
  have hb := aux_le_lem_8817 L v h_step_6258
  induction s with
  | nil => intro i j; simpa using h0
  | cons g s ih =>
    obtain ⟨y, hy, hl, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    have e1 : aux_sym_8736 v (b * b ^ (2 * c + 1) * r) (g.1 - 1) := by
      rw [hg.2]
      exact exp_lem_13 v (aux_eq_zero_lem_1456 L hz hy.2) (by omega) (aux_lem_5323 L v hl h0) h0 hr hb (by linarith)
        (fun i hi => aux_le_lem_9844 L v h_step_6258 (by omega))
    have e2 : aux_sym_8736 v (b ^ (2 * c + 3)) g.1 := by
      have : g.1 = (g.1 - 1) + 1 := by abel
      rw [this]
      refine aux_sym_8736.add (of_matrix_lem_312 v e1 ?_) (of_matrix_lem_312 v aux_lem_25994 ?_)
      · calc b * b ^ (2 * c + 1) * r ≤ b * b ^ (2 * c + 1) * b := by gcongr
          _ = b ^ (2 * c + 3) := by ring
      · exact one_le_pow₀ hb
    rw [List.prod_cons, Units.val_mul, List.length_cons]
    have e : g.1 * s.prod.1 - 1 = g.1 * (s.prod.1 - 1) + (g.1 - 1) := by noncomm_ring
    rw [e]
    have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
    refine aux_sym_8736.add (of_matrix_lem_312 v (e2.mul ih' (by linarith [hp (2 * c + 3)]) (mul_nonneg (pow_nonneg (by linarith) _) h0)) ?_)
      (of_matrix_lem_312 v e1 ?_)
    · apply le_of_eq; rw [show (2 * c + 3) * (s.length + 1) = (2 * c + 3) + (2 * c + 3) * s.length by ring, pow_add]; ring
    · rw [show b * b ^ (2 * c + 1) = b ^ (2 * c + 2) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by have := Nat.zero_le s.length; nlinarith)) h0

theorem aux_eq_lem_2267 {c : ℕ} {H : aux_sym_3583 n K} (hz : aux_sym_9732 L c H) {w : GL (Fin n) K} (hm : aux_sym_6671.L.aux_sym_10576 L w.1) (hH : w.1 *ᵥ H = H)
    (hl : ∀ i x, x ∈ lo L H i → w.1 *ᵥ x - x ∈ lo L H (i - 1)) : w = 1 := by
  have key : ∀ i, wt L H i ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) := by
    intro i x hx
    have h1 : w.1 *ᵥ x ∈ wt L H i := by
      rw [aux_iff_lem_1164] at hx ⊢
      have := congrArg (· *ᵥ x) (hm H)
      simp only [← mulVec_mulVec, hH] at this
      rw [← this, hx, mulVec_smul]
    have h2 := aux_eq_zero_lem_976 L ((wt L H i).sub_mem h1 hx) (hl i x (aux_le_lem_3808 L H i hx))
    simpa [sub_eq_zero] using h2
  have : (⊤ : Submodule K (aux_sym_3583 n K)) ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) :=
    hz.symm.le.trans (iSup₂_le fun i _ => key i)
  refine Units.ext (aux_eq_lem_12703 fun x => ?_)
  have := this (Submodule.mem_top (x := x))
  simpa [sub_eq_zero] using this
end

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem aux_mem_lem_786 {H y : aux_sym_3583 n K} {j : ℤ} (hy : y ∈ lo L H j) (k : ℕ) {x : aux_sym_3583 n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l + k * j) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := aux_mem_lem_74 L hy ih
    convert this using 2; push_cast; ring

theorem exp_eq_lem_77 {A : aux_sym_5046 n K} {N : ℕ} (hN : A ^ N = 0) (h2 : 2 ≤ N) {x z : aux_sym_3583 n K} (h1 : A *ᵥ x = z)
    (hz : A *ᵥ z = 0) : (IsNilpotent.exp A - 1) *ᵥ x = z := by
  rw [exp_finset_eq_lem hN (by omega), sum_eq_of_finset_lem_66]
  obtain ⟨M, hM⟩ : ∃ M, N - 1 = M + 1 := ⟨N - 2, by omega⟩
  rw [hM, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range M, (((i + 1 + 1).factorial : ℚ)⁻¹ • A ^ (i + 1 + 1)) *ᵥ x = 0 := by
    intro i _
    rw [aux_eq_lem_8005, pow_succ, ← mulVec_mulVec, h1, pow_succ, ← mulVec_mulVec, hz, mulVec_zero, smul_zero]
  rw [Finset.sum_eq_zero this, zero_add, aux_eq_lem_8005]
  simp [h1]

theorem aux_mem_lem_2551 {H : aux_sym_3583 n K} {π : aux_sym_5046 n K} {j : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L H i, (i ∈ ({j} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({j} : Set ℤ) → π *ᵥ y = 0))
    {e : aux_sym_3583 n K} (he : e ∈ lo L H j) : π *ᵥ e ∈ wt L H j ∧ e - π *ᵥ e ∈ lo L H (j - 1) := by
  let W : Submodule K (aux_sym_3583 n K) := (wt L H j).comap π.mulVecLin ⊓ (lo L H (j - 1)).comap (1 - π).mulVecLin
  have key : lo L H j ≤ W := by
    refine iSup₂_le fun l hl x hx => ?_
    simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec]
    rcases hl.lt_or_eq with hl | hl
    · rw [(hπ l x hx).2 (by simp; omega)]
      exact ⟨Submodule.zero_mem _, by simpa using aux_le_lem_8250 L H (by omega) (aux_le_lem_3808 L H l hx)⟩
    · subst hl
      rw [(hπ l x hx).1 (Set.mem_singleton _)]; exact ⟨hx, by simp⟩
  have := key he
  simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec] at this
  exact this

theorem mem_of_submodule_lem_99 {V : Submodule K (aux_sym_3583 n K)} {A π : aux_sym_5046 n K} (hA : ∀ x ∈ V, A *ᵥ x ∈ V)
    (hπ : π ∈ Algebra.adjoin ℚ {A}) {x : aux_sym_3583 n K} (hx : x ∈ V) : π *ᵥ x ∈ V := by
  induction hπ using Algebra.adjoin_induction generalizing x with
  | mem a ha => rw [Set.mem_singleton_iff.1 ha]; exact hA x hx
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, aux_eq_lem_8005, one_mulVec]; exact V.smul_mem _ hx
  | add a b _ _ iha ihb => rw [add_mulVec]; exact V.add_mem (iha hx) (ihb hx)
  | mul a b _ _ iha ihb => rw [← mulVec_mulVec]; exact iha (ihb hx)

omit [CharZero K] in
theorem aux_lem_16629 {x : aux_sym_3583 n K} {r : ℝ} (h : AuxNs34 v r x) : AuxNs34 v r (-x) := fun i => by
  simpa [AbsoluteValue.map_neg] using h i

omit [CharZero K] in
theorem aux_lem_17132 {x y : aux_sym_3583 n K} {r : ℝ} (hx : AuxNs34 v r x) (hy : AuxNs34 v r y) : AuxNs34 v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (aux_lem_16629 v hy)

omit [CharZero K] in
theorem aux_lem_9868 {a : K} {x : aux_sym_3583 n K} {s r : ℝ} (ha : v.ν a ≤ s) (h : AuxNs34 v r x) (hs : 0 ≤ s) :
    AuxNs34 v (s * r) (a • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_mul ha (h i) (v.ν.nonneg _) hs

theorem of_submodule_list_lem {V : Submodule K (aux_sym_3583 n K)} {H : aux_sym_3583 n K} {r r' : ℝ} {s : List (GL (Fin n) K)}
    (hs : listDef_43 L v V H r s) (h : r ≤ r') : listDef_43 L v V H r' s := fun g hg => by
  obtain ⟨y, hy, hl, he⟩ := hs g hg; exact ⟨y, hy, aux_lem_20014 v hl h, he⟩

def auxDef_8538 (c aux_sym_7491 d : ℕ) : ℕ := 3 + (2 + aux_sym_7491 + d) * (2 * c + 1) + aux_sym_7491 + 2 * d
def auxDef_711 (c aux_sym_7491 k : ℕ) : ℕ := (auxDef_8538 c aux_sym_7491)^[k] 0
end

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem list_prod_eq_of_submodule_lem {c aux_sym_7491 : ℕ} {b r : ℝ} (h_step_6258 : AuxNs149 L v c b) {V : Submodule K (aux_sym_3583 n K)} (hV : Lie.Sub L V)
    {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c (-h)) (aux_sym_8532 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V)
    (h_step_26577 : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K (-h)}, aux_sym_8736 v (b ^ aux_sym_7491) π ∧
      ∀ i, ∀ y ∈ wt L (-h) i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (h0 : 0 ≤ r) (hr : r ≤ b) {m : aux_sym_3583 n K} (hm : m ∈ V ⊓ lo L (-h) (-1)) (h_step_37784 : AuxNs34 v r m) :
    ∃ s : List (GL (Fin n) K), s.length = c ∧ listDef_43 L v V (-h) (b ^ (1 + aux_sym_7491 + auxDef_711 c aux_sym_7491 c) * r) s ∧
      s.prod.1 *ᵥ h = h + m := by
  have hb := aux_le_lem_8817 L v h_step_6258
  have hc : 2 ≤ c := by have := h_step_6258.1; omega
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hF : ∀ d, d ≤ auxDef_8538 c aux_sym_7491 d := fun d => by unfold auxDef_8538; omega
  have hDs : ∀ k, auxDef_711 c aux_sym_7491 (k + 1) = auxDef_8538 c aux_sym_7491 (auxDef_711 c aux_sym_7491 k) := fun k => by
    simp only [auxDef_711, Function.iterate_succ_apply']
  have h_step_48837 : ∀ k ≤ c, auxDef_711 c aux_sym_7491 k ≤ auxDef_711 c aux_sym_7491 c := fun k hk =>
    (monotone_nat_of_le_succ fun k => by rw [hDs]; exact hF _) hk
  have inv : ∀ k, k ≤ c → ∃ s : List (GL (Fin n) K), ∃ e, s.length = k ∧
      listDef_43 L v V (-h) (b ^ (1 + aux_sym_7491 + auxDef_711 c aux_sym_7491 c) * r) s ∧ e ∈ V ∧ e ∈ lo L (-h) (-(k : ℤ) - 1) ∧
      AuxNs34 v (b ^ auxDef_711 c aux_sym_7491 k * r) e ∧ s.prod.1 *ᵥ h = h + m - e := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], m, rfl, fun g hg => by simp at hg, hm.1, by simpa using hm.2, by simpa [auxDef_711] using h_step_37784, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, e, hs1, aux_sym_4074, he1, aux_sym_5187, h_step_9279, h_step_51153⟩ := ih (by omega)
      set j : ℤ := -(k : ℤ) - 1 with hj
      obtain ⟨π, h_step_13317, h_step_44567, h_step_17110⟩ := h_step_26577 {j}
      have h_step_40064 : π *ᵥ e ∈ V := mem_of_submodule_lem_99 aux_sym_8532 h_step_13317 he1
      obtain ⟨h_step_38512, aux_sym_7039⟩ := aux_mem_lem_2551 L h_step_17110 aux_sym_5187
      have aux_sym_2101 : AuxNs34 v (b ^ aux_sym_7491 * (b ^ auxDef_711 c aux_sym_7491 k * r)) (π *ᵥ e) :=
        h_step_44567.aux_sym_317 h_step_9279 (hp0 _) (mul_nonneg (hp0 _) h0)
      have hj0 : j ≠ 0 := by omega
      have h_step_44046 : v.ν ((j : K)⁻¹) ≤ b := aux_le_lem_5038 L v h_step_6258 hj0 (abs_le.2 ⟨by omega, by omega⟩)
      set p := π *ᵥ e with h_step_12248
      set y : aux_sym_3583 n K := (j : K)⁻¹ • p with h_step_11123
      have h_step_39851 : (j : K) ≠ 0 := Int.cast_ne_zero.2 hj0
      have h_step_22707 : (j : K) • y = p := by rw [h_step_11123, smul_smul, mul_inv_cancel₀ h_step_39851, one_smul]
      have hyw : y ∈ wt L (-h) j := (wt L (-h) j).smul_mem _ h_step_38512
      have hyv : y ∈ V := V.smul_mem _ h_step_40064
      have aux_sym_4173 : y ∈ lo L (-h) (-1) := aux_le_lem_8250 L (-h) (by omega) (aux_le_lem_3808 L (-h) j hyw)
      set aux_sym_9604 := auxDef_711 c aux_sym_7491 k
      set aux_sym_6256 : ℝ := b ^ (1 + aux_sym_7491 + aux_sym_9604) * r with h_step_9160
      have h_step_18595 : AuxNs34 v aux_sym_6256 y := by
        have := aux_lem_9868 v h_step_44046 aux_sym_2101 (by linarith)
        refine aux_lem_20014 v this (le_of_eq ?_)
        rw [h_step_9160, pow_add, pow_add, pow_one]; ring
      have hN := aux_eq_zero_lem_1456 L hz aux_sym_4173
      let g : GL (Fin n) K := (IsNilpotent.isUnit_exp ⟨2 * c + 1, hN⟩).unit
      have hg : aux_sym_2678 L y g := ⟨⟨2 * c + 1, hN⟩, IsUnit.unit_spec _⟩
      have hyh : ad L K y *ᵥ h = p := by
        rw [aux_sym_6671.L.aux_eq_lem_10312, ← Matrix.neg_mulVec, ← aux_sym_6671.L.aux_eq_lem_14178, (aux_iff_lem_1164 L).1 hyw, h_step_22707]
      have hyp : ad L K y *ᵥ p = 0 := by rw [← h_step_22707, mulVec_smul, aux_sym_6671.L.aux_sym_6513, smul_zero]
      have hgh : (g.1 - 1) *ᵥ h = p := by rw [hg.2]; exact exp_eq_lem_77 hN (by omega) hyh hyp
      have h_step_2717 : m - e ∈ lo L (-h) (-1) :=
        (lo L (-h) (-1)).sub_mem hm.2 (aux_le_lem_8250 L (-h) (by omega) aux_sym_5187)
      have hX : (g.1 - 1) *ᵥ (m - e) ∈ lo L (-h) (j - 1) := by
        rw [hg.2]
        refine exp_mem_of_submodule_lem_2 hN (by omega) (W := lo L (-h) (-1)) (fun i x hx => ?_) h_step_2717
        refine aux_le_lem_8250 L (-h) ?_ (aux_mem_lem_786 L (aux_le_lem_3808 L (-h) j hyw) (i + 1) hx)
        push_cast
        have : (0 : ℤ) ≤ i := by positivity
        nlinarith
      have h_step_12402 : (g.1 - 1) *ᵥ (m - e) ∈ V := by
        rw [sub_mulVec, one_mulVec]
        have h_step_51600 : m - e ∈ V := V.sub_mem hm.1 he1
        exact V.sub_mem (mem_of_submodule_lem_128 L hV hz ⟨hyv, aux_sym_4173⟩ hg h_step_51600) h_step_51600
      set B : ℝ := b ^ (2 + aux_sym_7491 + aux_sym_9604) with hB
      have h_step_30675 : aux_sym_6256 ≤ B := by
        rw [h_step_9160, hB, show 2 + aux_sym_7491 + aux_sym_9604 = (1 + aux_sym_7491 + aux_sym_9604) + 1 by ring, pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (hp0 _)
      have hgb : aux_sym_8736 v (b * B ^ (2 * c + 1) * aux_sym_6256) (g.1 - 1) := by
        rw [hg.2]
        exact exp_lem_13 v hN (by omega) (aux_lem_5323 L v h_step_18595 (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
          h_step_30675 (hp _) (by linarith) (fun i hi => aux_le_lem_9844 L v h_step_6258 (by omega))
      have h_step_20887 : AuxNs34 v (b ^ aux_sym_9604 * r) (m - e) :=
        aux_lem_17132 v (aux_lem_20014 v h_step_37784 (by nlinarith [hp aux_sym_9604])) h_step_9279
      have h_step_42629 := hgb.aux_sym_317 h_step_20887 (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _))
        (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
      set F := auxDef_8538 c aux_sym_7491 aux_sym_9604 with h_step_29193
      have aux_sym_8407 : b ^ aux_sym_9604 * r ≤ b ^ F * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (hF _)) h0
      have aux_sym_6691 : b ^ aux_sym_7491 * (b ^ aux_sym_9604 * r) ≤ b ^ F * r := by
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by rw [h_step_29193]; unfold auxDef_8538; omega)) h0
      have aux_sym_5404 : b * B ^ (2 * c + 1) * aux_sym_6256 * (b ^ aux_sym_9604 * r) ≤ b ^ F * r := by
        have : b * B ^ (2 * c + 1) * aux_sym_6256 * (b ^ aux_sym_9604 * r) ≤ b * B ^ (2 * c + 1) * aux_sym_6256 * (b ^ aux_sym_9604 * b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hp0 _))
            (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _)) (mul_nonneg (hp0 _) h0))
        refine this.trans (le_of_eq ?_)
        rw [hB, h_step_9160, h_step_29193]; unfold auxDef_8538
        rw [← pow_mul]
        ring
      refine ⟨g :: s, e - p - (g.1 - 1) *ᵥ (m - e), by simp [hs1], ?_, ?_, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact ⟨y, ⟨hyv, aux_sym_4173⟩, aux_lem_20014 v h_step_18595 (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hb (by have := h_step_48837 k (by omega); omega)) h0), hg⟩
        · exact aux_sym_4074 g' hg'
      · exact V.sub_mem (V.sub_mem he1 h_step_40064) h_step_12402
      · have e0 : (-((k + 1 : ℕ) : ℤ) - 1) = j - 1 := by rw [hj]; push_cast; ring
        rw [e0]
        exact (lo L (-h) (j - 1)).sub_mem aux_sym_7039 hX
      · rw [hDs]
        exact aux_lem_17132 v (aux_lem_17132 v (aux_lem_20014 v h_step_9279 aux_sym_8407) (aux_lem_20014 v aux_sym_2101 aux_sym_6691)) (aux_lem_20014 v h_step_42629 aux_sym_5404)
      · rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec, h_step_51153, aux_eq_lem_4643,
          show h + m - e = h + (m - e) by abel, mulVec_add, hgh]
        abel
  obtain ⟨s, e, hs1, aux_sym_4074, -, aux_sym_5187, -, h_step_51153⟩ := inv c le_rfl
  rw [aux_eq_lem_15686 L hz (by omega : -(c : ℤ) - 1 < -c), Submodule.mem_bot] at aux_sym_5187
  exact ⟨s, hs1, aux_sym_4074, by rw [h_step_51153, aux_sym_5187, sub_zero]⟩
end

theorem aux_lem_4202 (hG : auxDef_9884) (hE : auxDef_9297) : auxDef_14023 := by
  intro c
  obtain ⟨aux_sym_7491, h_step_48981⟩ := hG c
  obtain ⟨aux_sym_1549, hCE⟩ := hE c
  refine ⟨max (1 + aux_sym_7491 + auxDef_711 c aux_sym_7491 c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b h_step_6258 V h r hz hh hV h_step_12512 h0 hr
  have hb := aux_le_lem_8817 L v h_step_6258
  have hz' := aux_lem_18057 L hz
  have aux_sym_8532 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [aux_sym_6671.L.aux_eq_lem_14178, Matrix.neg_mulVec]; exact V.neg_mem (hV h h_step_12512 x hx)
  have h_step_26577 := h_step_48981 n L K v b h_step_6258 (-h) hz' (aux_lem_16629 v hh)
  obtain ⟨h_step_38913, -, -⟩ := hCE n L K v b h_step_6258
  refine ⟨fun m hm h_step_37784 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, aux_sym_4074, h_step_49251⟩ := list_prod_eq_of_submodule_lem L v h_step_6258 hV hz' aux_sym_8532 h_step_26577 h0 hr hm h_step_37784
    exact ⟨s.prod, ⟨s, hs1.le, rfl, of_submodule_list_lem L v aux_sym_4074
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, h_step_49251⟩
  obtain ⟨s, hs1, rfl, aux_sym_4074⟩ := hu
  have h_step_4906 : listDef_43 L v V (-h) r s := aux_sym_4074
  have hinv : listDef_43 L v V (-h) r (s.map (·⁻¹)).reverse := of_list_lem_18 L v h_step_4906
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨prod_mem_of_list_lem_2 L v h_step_4906, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => prod_mem_of_list_lem_3 L v hz' h_step_4906 hy, ?_⟩
  · refine of_matrix_lem_312 v (prod_of_list_lem_5 L v hz' h_step_6258 h0 hr h_step_4906) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => prod_mem_of_list_lem L v hV hz' h_step_4906 hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact prod_mem_of_list_lem L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : listDef_43 L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ aux_sym_9965 L K :=
        (aux_sym_9965 L K).mul_mem ((aux_sym_9965 L K).inv_mem (prod_mem_of_list_lem_2 L v h_step_4906)) (prod_mem_of_list_lem_2 L v hs'')
      have hm : aux_sym_6671.L.aux_sym_10576 L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (h_step_38913 hmem).1).1
      refine aux_eq_lem_2267 L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := prod_mem_of_list_lem_3 L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact prod_mem_of_list_lem_3 L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact prod_mem_of_list_lem_3 L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (aux_le_lem_8250 L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)

theorem aux_lem_30072 : auxDef_14023 := aux_lem_4202 aux_lem_7604 aux_lem_1069

end aux_sym_6671.aux_sym_6929
