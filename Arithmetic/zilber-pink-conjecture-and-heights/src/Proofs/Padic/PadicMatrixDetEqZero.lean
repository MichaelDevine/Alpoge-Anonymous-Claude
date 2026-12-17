import Proofs.Padic.PadicMatrixRingHom
import Proofs.Padic.PadicPolyMatrixEq12
import Proofs.Polynomial.PolyMatrixDetLe22

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs1546
open Matrix Finset aux_sym_6671.L aux_sym_4990 AuxNs5756
section
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : aux_sym_3583 n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
theorem aux_sym_10379 (d : aux_sym_9732 L c x) (m : y ∈ wt L x k) (o : c < |k|) : y = 0 :=
  Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (ad L K x).mulVecLin k) y m (d.ge.trans (iSup₂_le fun j a =>
    le_iSup₂_of_le (j : K) (fun e => o.not_ge ((Int.cast_injective (α := K) e : j = k) ▸ abs_le.2 a)) le_rfl) trivial)
theorem aux_lem_31247 (d : aux_sym_9732 L c x) (m : y ∈ wt L x k) (o : k ≠ 0) : IsNilpotent (ad L K y) := ⟨2 * c + 1, aux_decl_456 d fun i a z p => by
  have : ∀ j : ℕ, ad L K y ^ j *ᵥ z ∈ wt L x (j * k + i) := fun j => by
    induction j with
    | zero => simpa using p
    | succ j q => rw [pow_succ', ← mulVec_mulVec, show ((j + 1 : ℕ) : ℤ) * k + i = k + (j * k + i) by push_cast; ring]; exact aux_mem_lem_1383 m q
  rw [zero_mulVec]
  refine aux_sym_10379 d (this _) ?_
  push_cast
  rcases o.lt_or_gt with o | o
  · exact lt_abs.2 (Or.inr (by nlinarith [a.2]))
  · exact lt_abs.2 (Or.inl (by nlinarith [a.1]))⟩
theorem mem_of_submodule_lem_32 (e : aux_sym_2678 L y g) (W : Submodule K (aux_sym_3583 n K)) (s : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) (p : ad L K y *ᵥ ad L K y *ᵥ z ∈ W) :
    g.1 *ᵥ z - (z + ad L K y *ᵥ z) ∈ W := by
  obtain ⟨j, hj⟩ := e.1
  rw [e.2, IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right j 2) hj), sum_range_succ', sum_range_succ']
  simp only [add_mulVec, sum_mulVec, smul_mulVec, zero_add, pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, one_mulVec, add_assoc, add_comm z, add_sub_cancel_right]
  refine sum_mem fun i m => W.smul_of_tower_mem _ ?_
  clear m
  rw [pow_add, ← mulVec_mulVec]
  induction i with
  | zero => rwa [pow_zero, one_mulVec, pow_succ, pow_one, ← mulVec_mulVec]
  | succ i q => rw [pow_succ' _ i, ← mulVec_mulVec]; exact s _ q
theorem aux_eq_lem_5636 (e : aux_sym_2678 L y g) (p : ad L K y *ᵥ ad L K y *ᵥ z = 0) : g.1 *ᵥ z = z + ad L K y *ᵥ z :=
  sub_eq_zero.1 (mem_of_submodule_lem_32 e ⊥ (fun w m => by rw [m]; exact mulVec_zero _) p)
theorem aux_sym_3393 (e : aux_sym_2678 L y g) (p : ad L K y *ᵥ z = 0) : g ∈ aux_decl_371 z := aux_iff_lem_665.2 (by rw [aux_eq_lem_5636 e (by rw [p, mulVec_zero]), p, add_zero])
theorem aux_eq_lem_10596 (e : aux_sym_2678 L y g) (e' : aux_sym_2678 L y g') : g = g' := Units.ext (e.2.trans e'.2.symm)
theorem aux_lem_32162 (e : aux_sym_2678 L y g) (e' : aux_sym_2678 L y' g') (p : ad L K y *ᵥ y' = 0) : aux_sym_2678 L (y + y') (g * g') := by
  have : Commute (ad L K y) (ad L K y') := sub_eq_zero.1 (by rw [← aux_eq_lem_5927, p, aux_eq_zero_lem_1359])
  rw [aux_sym_2678, aux_sym_5935, Units.val_mul, e.2, e'.2]
  exact ⟨this.isNilpotent_add e.1 e'.1, (IsNilpotent.exp_add_of_commute this e.1 e'.1).symm⟩
theorem aux_lem_30449 : aux_sym_2678 L (0 : aux_sym_3583 n K) 1 := by rw [aux_sym_2678, aux_eq_zero_lem_1359]; exact ⟨.zero, IsNilpotent.exp_zero.symm⟩
theorem aux_mem_lem_443 (e : aux_sym_2678 L y g) : g ∈ G L K := mem_of_exp_lem_2 e.1 e.2
theorem aux_sym_187 (p : IsNilpotent (ad L K y)) : ∃ X : K → GL (Fin n) K, ∀ s, aux_sym_2678 L (s • y) (X s) ∧ ∀ s', (X s')⁻¹ * X s = X (s - s') := by
  have k : ∀ s : K, ∃ g, aux_sym_2678 L (s • y) g := fun s => have : IsNilpotent (ad L K (s • y)) := aux_sym_8511 (L := L) s y ▸ p.smul s
    ⟨expDef_39 this, this, rfl⟩
  choose X hX using k
  refine ⟨X, fun s => ⟨hX s, fun s' => inv_mul_eq_of_eq_mul (aux_eq_lem_10596 (hX s) ?_)⟩⟩
  have := aux_lem_32162 (hX s') (hX (s - s')) (by rw [aux_sym_8511, smul_mulVec, mulVec_smul, aux_sym_6513, smul_zero, smul_zero])
  rwa [← add_smul, add_sub_cancel] at this
omit [CharZero K]
theorem aux_eq_lem_2579 (a : g ∈ G L K) (f : g ∈ aux_decl_371 h) : g.1 * ad L K h = ad L K h * g.1 := by rw [(aux_iff_lem_718.1 a).1, aux_iff_lem_665.1 f]
theorem aux_mem_lem_804 (p : 0 ≤ r) (a : g ∈ aux_sym_10459 L v r) (f : g ∈ aux_decl_371 h) : g ∈ aux_sym_7328 L v h r' := by
  have k : ∀ g ∈ aux_sym_10459 L v r, g ∈ aux_decl_371 h → aux_sym_8736 v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → AuxNs34 v s x → ∃ y ∈ lo L h i, AuxNs34 v s y ∧
      AuxNs34 v (|r'| * s) (g.1 *ᵥ x - y) := fun g a f => have := ((aux_iff_lem_1094 p).1 a).2.1.1
    ⟨this, fun i x m s q u => ⟨_, mem_of_matrix_lem_24 (aux_eq_lem_2579 a.1 f) m, one_mul s ▸ this.aux_sym_317 u one_pos.le q, fun j => by simp; positivity⟩⟩
  exact ⟨k g a f, k _ (inv_mem a) (inv_mem f)⟩
theorem aux_mem_lem_537 (p : 0 ≤ r) (a : g ∈ aux_sym_10459 L v r) : g ∈ aux_sym_7328 L v h r := by
  have k : ∀ g ∈ aux_sym_10459 L v r, aux_sym_8736 v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → AuxNs34 v s x → ∃ y ∈ lo L h i, AuxNs34 v s y ∧
      AuxNs34 v (|r| * s) (g.1 *ᵥ x - y) := fun g a => ⟨a.2.1.1, fun i x m s q u => ⟨x, m, u, by
    simpa only [sub_mulVec, one_mulVec] using aux_sym_8736.aux_sym_317 (A := g.1 - 1) a.2.1.2 u (abs_nonneg r) q⟩⟩
  exact ⟨k g a, k _ (inv_mem a)⟩
theorem aux_lem_13227 {ι : Type} {x : ι → K} {s : K} (a : v.ν s ≤ r) (p : AuxNs34 v r' x) : AuxNs34 v (r * r') (s • x) := fun j =>
  (map_mul _ _ _).trans_le (mul_le_mul a (p j) (v.ν.nonneg _) ((v.ν.nonneg _).trans a))
theorem aux_lem_24951 {ι : Type} {x : ι → K} (p : AuxNs34 v r x) (l : r ≤ r') : AuxNs34 v r' x := fun j => (p j).trans l
theorem aux_lem_26867 {ι : Type} {x : ι → K} (p : AuxNs34 v r x) : AuxNs34 v r (-x) := fun j => (v.ν.map_neg _).trans_le (p j)
theorem aux_eq_lem_10268 (v : Val K) (d : y ≠ 0) : ∃ (s : K) (j : Fin n), (s • y) j = 1 ∧ AuxNs34 v 1 (s • y) := by
  obtain ⟨j₀, h₀⟩ := Function.ne_iff.1 d
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => v.ν (y j)) ⟨j₀, mem_univ _⟩
  have p := (v.ν.pos h₀).trans_le (hj j₀ (mem_univ _))
  exact ⟨(y j)⁻¹, j, inv_mul_cancel₀ (v.ν.pos_iff.1 p), fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ p, mul_one]; exact hj i (mem_univ _)⟩
theorem det_ne_zero_lem_14 (o : AuxNs149 L v c b) : (aux_sym_9261 L K).det ≠ 0 := fun e => by simpa [e, not_le.2 one_pos] using o.2
end
theorem aux_lem_7144 {l : ℕ} [Fact l.Prime] {a u p j j' : ℕ} (h : j < l ^ (a - u)) (h' : j' < l ^ (a - u)) (pu : p ≤ u)
    (d : ‖(j : ℚ_[l]) - j'‖ * l ^ a ≤ l ^ p) : j = j' := by
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt
  rcases le_total a u with o | o
  · rw [Nat.sub_eq_zero_of_le o, pow_zero] at h h'; omega
  have := (Padic.norm_int_le_pow_iff_dvd (p := l) (j - j') (a - u)).1 (by
    rw [Nat.cast_sub o, neg_sub, zpow_sub₀ (one_pos.trans l1).ne', zpow_natCast, zpow_natCast, le_div_iff₀ (by positivity)]
    push_cast
    exact d.trans (pow_le_pow_right₀ l1.le pu))
  have := Int.eq_zero_of_abs_lt_dvd this (by rw [← Nat.cast_pow, abs_lt]; omega)
  omega
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : aux_sym_9710 n l} (d : aux_sym_5268 L l c a β B δ w t)
  {y : aux_sym_3583 n ℚ_[l]}
theorem aux_sym_17 (k : ℕ) : (1 : ℝ) ≤ l ^ k := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
theorem aux_sym_6169 {j k : ℕ} (h : j ≤ k) : (l : ℝ) ^ j ≤ l ^ k := pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) h
theorem aux_le_lem_2281 {j k : ℕ} (h : j ≤ k) : ((l : ℝ) ^ k)⁻¹ ≤ ((l : ℝ) ^ j)⁻¹ := inv_anti₀ (one_pos.trans_le (aux_sym_17 j)) (aux_sym_6169 h)
theorem aux_sym_1545 (k : ℤ) : (aux_sym_10744 l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := Padic.norm_p_zpow k
include d in
theorem aux_sym_1186 {k : ℕ} (h : k ≤ 3) (j : ℕ) (m : j ∣ k.factorial) : ((l : ℝ) ^ β)⁻¹ ≤ ‖(j : ℚ_[l])‖ := by
  obtain ⟨i, e⟩ := m
  have := (aux_le_lem_6719 _ L d.ok.1).2 k (by have := d.ok.1.1; omega)
  rw [e, Nat.cast_mul, map_mul] at this
  exact (inv_le_iff_one_le_mul₀' (one_pos.trans_le (aux_sym_17 β))).2 (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right ((aux_sym_10744 l).ν.nonneg _) (aux_le_lem_10243 _ i)) (by positivity)))
include d in
theorem aux_sym_3657 {k : ℕ} (h : β ≤ k) : aux_sym_10459 L (aux_sym_10744 l) (l ^ k)⁻¹ ≤ aux_sym_5953 L l := aux_le_lem_5754 (by positivity) ((aux_le_lem_2281 h).trans (aux_sym_1186 d le_rfl 3 ⟨2, rfl⟩))
theorem aux_sym_8402 (e : aux_sym_2678 L y g) (m : d.e *ᵥ y = y) : g ∈ aux_decl_411 {d.e, w.1} ∧ g ∈ aux_decl_371 (d.x - d.e *ᵥ d.x) ∧ g ∈ aux_decl_371 d.h' ∧
    (y ∈ wt L d.h 0 → g ∈ aux_decl_371 d.h ∧ g ∈ aux_decl_411 {δ.1, w.1}) := by
  have k : ad L _ y * (1 - d.e₁) = 0 := by
    rw [mul_sub, ← d.cut.1, ← aux_eq_lem_1350 d.cut.1, ← m, mulVec_mulVec, d.cut.2.2.1, mul_one, sub_self]
  have aux_sym_4323 : w.1 * g.1 = g.1 * w.1 := e.2 ▸ aux_sym_10870 e.1 (aux_eq_lem_2579 d.ww.1 (aux_iff_lem_665.2 (by rw [← m, mulVec_mulVec, d.ww.2.1])))
  refine ⟨aux_iff_lem_396.2 (by rintro _ (rfl | rfl); exacts [e.2 ▸ aux_sym_10870 e.1 (d.ty.1.aux_sym_3817.2.2 y m).1.symm, aux_sym_4323]), aux_sym_3393 e (by
    rw [aux_eq_lem_10312, ← m, mulVec_mulVec, d.ty.1.mem.2.2.2.1, zero_mulVec, neg_zero]), aux_sym_3393 e (by
      simpa only [← mulVec_mulVec, sub_mulVec, one_mulVec, d.cut.2.2.2.2, sub_zero, zero_mulVec] using congrArg (· *ᵥ d.h') k),
    fun p => ?_⟩
  have f := aux_sym_3393 e (z := d.h) (by rw [aux_eq_lem_10312, aux_iff_lem_1775.1 p, Int.cast_zero, zero_smul, neg_zero])
  exact ⟨f, aux_iff_lem_396.2 (by
    rintro _ (rfl | rfl)
    exacts [aux_iff_lem_1168.1 ((d.ww.2.2 g (aux_mem_lem_443 e)).1 (aux_eq_lem_4159 fun z => (mulVec_mulVec _ _ _).symm.trans
      (aux_iff_lem_665.1 (aux_sym_3393 e (by rw [mulVec_mulVec, k, zero_mulVec])))) f), aux_sym_4323])⟩
theorem aux_mem_lem_1672 (a : g ∈ G L ℚ_[l]) (m : g ∈ aux_decl_411 {δ.1, w.1}) : g ∈ aux_decl_371 d.h ⊓ aux_decl_371 d.h' :=
  (d.ww.2.2 g a).2.1 (aux_iff_lem_1168.2 (aux_iff_lem_396.1 m _ (Or.inl rfl)))
theorem aux_eq_lem_12033 {i : ℤ} (m : y ∈ wt L d.x i) : d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-(a * i)) • y := by
  rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)), ← mulVec_smul,
    ← d.tt.2.2 i y m, mulVec_mulVec, Units.inv_mul, one_mulVec]
theorem aux_sym_4502 : d.e * ad L _ d.x = ad L _ d.x * d.e := by
  have k := d.ty.1.mem.2.2.2.1
  have : d.e * ad L _ (d.x - d.e *ᵥ d.x) = 0 := (isUnit_iff_isUnit_det _ |>.2 (det_ne_zero_lem_14 d.ok.1).isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← d.ty.1.aux_sym_3817.2.1, mul_assoc, ← neg_eq_zero, ← mul_neg, ← aux_eq_lem_351, ← mul_assoc, ← transpose_mul, k,
      transpose_zero, zero_mul])
  rw [aux_sym_6328, mul_sub, sub_eq_zero] at this
  rw [aux_sym_6328, sub_mul, sub_eq_zero] at k
  rw [this, k, (d.ty.1.aux_sym_3817.2.2 _ (by rw [mulVec_mulVec, d.ty.1.aux_sym_3817.1])).1]
theorem aux_sym_6955 (aux_sym_5325 : auxDef_9884) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
    (d : aux_sym_5268 L l c a β B δ w t), ∃ π : ℤ → aux_sym_5046 n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, aux_sym_8736 (aux_sym_10744 l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, aux_sym_5325⟩ := aux_sym_5325 c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.aux_sym_1289.2.1
  choose π p1 p2 aux_sym_838 using fun k => aux_sym_5325 _ L _ _ _ d.ok.1 d.x (aux_lem_25887 z (by have := d.ok.1.1; omega)) (d.aux_sym_2926.1 _ (by simp)) {k}
  refine ⟨π, aux_decl_456 z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨aux_lem_27012 z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (aux_sym_4502 d)).eq, ← mulVec_mulVec, m],
    fun i => mem_of_matrix_lem_18 (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← aux_eq_lem_5927, aux_iff_lem_1775.1 d.ty.1.aux_sym_1289.2.2.1, Int.cast_zero, zero_smul, aux_eq_zero_lem_1359]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (aux_sym_838 k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (aux_sym_838 i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(aux_sym_838 k j y q).1 o, ← o]
    · rw [(aux_sym_838 k j y q).2 o]; exact zero_mem _
theorem aux_sym_6667 (aux_sym_2719 : auxDef_9297) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {β : ℕ}, AuxNs149 L (aux_sym_10744 l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], aux_sym_2678 L y g → aux_sym_2678 L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), aux_sym_2678 L y g → AuxNs34 (aux_sym_10744 l) (l ^ (C * β + j))⁻¹ y → g ∈ aux_sym_10459 L (aux_sym_10744 l) (l ^ j)⁻¹ := by
  obtain ⟨C, aux_sym_2719⟩ := aux_sym_2719 c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (aux_sym_2719 _ L _ _ _ o).2.1 y g k⁻¹ e (aux_iff_lem_718.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, aux_sym_2678 L y g → AuxNs34 (aux_sym_10744 l) (l ^ (C * β + j))⁻¹ y → aux_sym_2678 L (-y) g⁻¹ ∧ aux_sym_8736 (aux_sym_10744 l) (l ^ j)⁻¹ (g.1 - 1) ∧ aux_sym_8736 (aux_sym_10744 l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (aux_sym_2719 _ L _ _ _ o).2.2 y e.1
      obtain rfl := aux_eq_lem_10596 e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (aux_sym_17 _)).trans (aux_sym_17 β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (aux_sym_17 _)).ne'] at this
      exact ⟨a, this, by simpa using (of_matrix_lem_337 this (inv_le_one_of_one_le₀ (aux_sym_17 j))).add aux_lem_25994⟩
  exact (aux_iff_lem_1094 (by positivity)).2 ⟨aux_mem_lem_443 e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (aux_lem_26867 p)).2.2⟩, (k y g e p).2.1⟩

end aux_sym_6671.aux_sym_6929.AuxNs1546
