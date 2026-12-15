import Proofs.CoreArithmetic.CoreArithmeticNs3380MatrixEq2668
import Proofs.MatrixLinear.MatrixLinearNs1282MatrixLinearEqPart3
import Proofs.LinearRecurrence.CoreArithmeticNs2568AbsLe2350

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs600
open Matrix Finset PureShimura.L MatrixLinearNs1282 CoreArithmeticNs3380
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : IsPolynomialRingsEqPred490 n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
theorem submodule_eq_zero_of_abs_lem (d : MatrixLinearNs2588 L c x) (m : y ∈ wt L x k) (o : c < |k|) : y = 0 :=
  Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (ad L K x).mulVecLin k) y m (d.ge.trans (iSup₂_le fun j a =>
    le_iSup₂_of_le (j : K) (fun e => o.not_ge ((Int.cast_injective (α := K) e : j = k) ▸ abs_le.2 a)) le_rfl) trivial)
theorem matrix_linear_mem_lem_2638 (d : MatrixLinearNs2588 L c x) (m : y ∈ wt L x k) (o : k ≠ 0) : IsNilpotent (ad L K y) := ⟨2 * c + 1, matrix_linear_exists_lem_22 d fun i a z p => by
  have : ∀ j : ℕ, ad L K y ^ j *ᵥ z ∈ wt L x (j * k + i) := fun j => by
    induction j with
    | zero => simpa using p
    | succ j q => rw [pow_succ', ← mulVec_mulVec, show ((j + 1 : ℕ) : ℤ) * k + i = k + (j * k + i) by push_cast; ring]; exact matrix_linear_ne_zero_lem_444 m q
  rw [zero_mulVec]
  refine submodule_eq_zero_of_abs_lem d (this _) ?_
  push_cast
  rcases o.lt_or_gt with o | o
  · exact lt_abs.2 (Or.inr (by nlinarith [a.2]))
  · exact lt_abs.2 (Or.inl (by nlinarith [a.1]))⟩
theorem matrix_linear_mem_of_submodule_lem_64 (e : WittSubspaceNs304 L y g) (W : Submodule K (IsPolynomialRingsEqPred490 n K)) (s : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) (p : ad L K y *ᵥ ad L K y *ᵥ z ∈ W) :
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
theorem matrix_linear_eq_zero_lem_568 (e : WittSubspaceNs304 L y g) (p : ad L K y *ᵥ ad L K y *ᵥ z = 0) : g.1 *ᵥ z = z + ad L K y *ᵥ z :=
  sub_eq_zero.1 (matrix_linear_mem_of_submodule_lem_64 e ⊥ (fun w m => by rw [m]; exact mulVec_zero _) p)
theorem matrix_linear_mem_lem_814 (e : WittSubspaceNs304 L y g) (p : ad L K y *ᵥ z = 0) : g ∈ abs_exists_lem z := artin_galois_iff_lem_228.2 (by rw [matrix_linear_eq_zero_lem_568 e (by rw [p, mulVec_zero]), p, add_zero])
theorem complex_analytic_eq_lem_660 (e : WittSubspaceNs304 L y g) (e' : WittSubspaceNs304 L y g') : g = g' := Units.ext (e.2.trans e'.2.symm)
theorem artin_galois_eq_lem_10166 (e : WittSubspaceNs304 L y g) (e' : WittSubspaceNs304 L y' g') (p : ad L K y *ᵥ y' = 0) : WittSubspaceNs304 L (y + y') (g * g') := by
  have : Commute (ad L K y) (ad L K y') := sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, p, sum_eq_zero_lem_176])
  rw [WittSubspaceNs304, matrix_linear_eq_lem_7480, Units.val_mul, e.2, e'.2]
  exact ⟨this.isNilpotent_add e.1 e'.1, (IsNilpotent.exp_add_of_commute this e.1 e'.1).symm⟩
theorem core_arithmetic_eq_lem_23546 : WittSubspaceNs304 L (0 : IsPolynomialRingsEqPred490 n K) 1 := by rw [WittSubspaceNs304, sum_eq_zero_lem_176]; exact ⟨.zero, IsNilpotent.exp_zero.symm⟩
theorem polynomial_rings_mem_lem_104 (e : WittSubspaceNs304 L y g) : g ∈ G L K := linear_recurrence_mem_lem_106 e.1 e.2
theorem matrix_linear_eq_of_matrix_lem_4 (p : IsNilpotent (ad L K y)) : ∃ X : K → GL (Fin n) K, ∀ s, WittSubspaceNs304 L (s • y) (X s) ∧ ∀ s', (X s')⁻¹ * X s = X (s - s') := by
  have k : ∀ s : K, ∃ g, WittSubspaceNs304 L (s • y) g := fun s => have : IsNilpotent (ad L K (s • y)) := matrix_linear_eq_zero_lem_1314 (L := L) s y ▸ p.smul s
    ⟨linearRecurrenceDef_106 this, this, rfl⟩
  choose X hX using k
  refine ⟨X, fun s => ⟨hX s, fun s' => inv_mul_eq_of_eq_mul (complex_analytic_eq_lem_660 (hX s) ?_)⟩⟩
  have := artin_galois_eq_lem_10166 (hX s') (hX (s - s')) (by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, matrix_linear_eq_zero_lem_986, smul_zero, smul_zero])
  rwa [← add_smul, add_sub_cancel] at this
omit [CharZero K]
theorem matrix_linear_le_lem_374 (a : g ∈ G L K) (f : g ∈ abs_exists_lem h) : g.1 * ad L K h = ad L K h * g.1 := by rw [(submodule_iff_lem_66.1 a).1, artin_galois_iff_lem_228.1 f]
theorem abs_exists_lem_154 (p : 0 ≤ r) (a : g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r) (f : g ∈ abs_exists_lem h) : g ∈ CoreArithmeticNs2718 L v h r' := by
  have k : ∀ g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r, g ∈ abs_exists_lem h → MatrixLinearNs2280 v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s x → ∃ y ∈ lo L h i, ConvexMeasureSitesNs v s y ∧
      ConvexMeasureSitesNs v (|r'| * s) (g.1 *ᵥ x - y) := fun g a f => have := ((core_arithmetic_iff_lem_560 p).1 a).2.1.1
    ⟨this, fun i x m s q u => ⟨_, matrix_linear_mem_of_matrix_lem_40 (matrix_linear_le_lem_374 a.1 f) m, one_mul s ▸ this.suppCoeffDef u one_pos.le q, fun j => by simp; positivity⟩⟩
  exact ⟨k g a f, k _ (inv_mem a) (inv_mem f)⟩
theorem abs_exists_lem_106 (p : 0 ≤ r) (a : g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r) : g ∈ CoreArithmeticNs2718 L v h r := by
  have k : ∀ g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r, MatrixLinearNs2280 v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s x → ∃ y ∈ lo L h i, ConvexMeasureSitesNs v s y ∧
      ConvexMeasureSitesNs v (|r| * s) (g.1 *ᵥ x - y) := fun g a => ⟨a.2.1.1, fun i x m s q u => ⟨x, m, u, by
    simpa only [sub_mulVec, one_mulVec] using MatrixLinearNs2280.suppCoeffDef (A := g.1 - 1) a.2.1.2 u (abs_nonneg r) q⟩⟩
  exact ⟨k g a, k _ (inv_mem a)⟩
theorem matrix_linear_le_lem_958 {ι : Type} {x : ι → K} {s : K} (a : v.ν s ≤ r) (p : ConvexMeasureSitesNs v r' x) : ConvexMeasureSitesNs v (r * r') (s • x) := fun j =>
  (map_mul _ _ _).trans_le (mul_le_mul a (p j) (v.ν.nonneg _) ((v.ν.nonneg _).trans a))
theorem matrix_linear_eq_lem_10578 {ι : Type} {x : ι → K} (p : ConvexMeasureSitesNs v r x) (l : r ≤ r') : ConvexMeasureSitesNs v r' x := fun j => (p j).trans l
theorem matrix_linear_exists_lem_1228 {ι : Type} {x : ι → K} (p : ConvexMeasureSitesNs v r x) : ConvexMeasureSitesNs v r (-x) := fun j => (v.ν.map_neg _).trans_le (p j)
theorem matrix_linear_exists_lem_928 (v : Val K) (d : y ≠ 0) : ∃ (s : K) (j : Fin n), (s • y) j = 1 ∧ ConvexMeasureSitesNs v 1 (s • y) := by
  obtain ⟨j₀, h₀⟩ := Function.ne_iff.1 d
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => v.ν (y j)) ⟨j₀, mem_univ _⟩
  have p := (v.ν.pos h₀).trans_le (hj j₀ (mem_univ _))
  exact ⟨(y j)⁻¹, j, inv_mul_cancel₀ (v.ν.pos_iff.1 p), fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ p, mul_one]; exact hj i (mem_univ _)⟩
theorem det_prime_norm_ne_zero_lem (o : ConvexMeasureSitesNs2 L v c b) : (matrix_linear_mem_lem_2370 L K).det ≠ 0 := fun e => by simpa [e, not_le.2 one_pos] using o.2
end
theorem matrix_linear_eq_of_prime_norm_lem {l : ℕ} [Fact l.Prime] {a u p j j' : ℕ} (h : j < l ^ (a - u)) (h' : j' < l ^ (a - u)) (pu : p ≤ u)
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
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : PolynomialRingsNs2040 n l} (d : ArtinGaloisNs1516 L l c a β B δ w t)
  {y : IsPolynomialRingsEqPred490 n ℚ_[l]}
theorem artinGaloisDef (k : ℕ) : (1 : ℝ) ≤ l ^ k := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
theorem prime_le_lem_54 {j k : ℕ} (h : j ≤ k) : (l : ℝ) ^ j ≤ l ^ k := pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) h
theorem matrix_linear_le_lem_564 {j k : ℕ} (h : j ≤ k) : ((l : ℝ) ^ k)⁻¹ ≤ ((l : ℝ) ^ j)⁻¹ := inv_anti₀ (one_pos.trans_le (artinGaloisDef j)) (prime_le_lem_54 h)
theorem matrixLinearDef_216 (k : ℤ) : (polynomialRingsDef_1212 l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := Padic.norm_p_zpow k
include d in
theorem convexMeasureDef_106 {k : ℕ} (h : k ≤ 3) (j : ℕ) (m : j ∣ k.factorial) : ((l : ℝ) ^ β)⁻¹ ≤ ‖(j : ℚ_[l])‖ := by
  obtain ⟨i, e⟩ := m
  have := (linear_recurrence_le_lem_80 _ L d.ok.1).2 k (by have := d.ok.1.1; omega)
  rw [e, Nat.cast_mul, map_mul] at this
  exact (inv_le_iff_one_le_mul₀' (one_pos.trans_le (artinGaloisDef β))).2 (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right ((polynomialRingsDef_1212 l).ν.nonneg _) (abs_le_lem_2350 _ i)) (by positivity)))
include d in
theorem linear_recurrence_eq_lem_320 {k : ℕ} (h : β ≤ k) : IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) (l ^ k)⁻¹ ≤ PolynomialRingsNs1298 L l := core_arithmetic_le_lem_3772 (by positivity) ((matrix_linear_le_lem_564 h).trans (convexMeasureDef_106 d le_rfl 3 ⟨2, rfl⟩))
theorem artin_galois_iff_of_mvpoly_poly_lem_62 (e : WittSubspaceNs304 L y g) (m : d.e *ᵥ y = y) : g ∈ sum_iff_lem {d.e, w.1} ∧ g ∈ abs_exists_lem (d.x - d.e *ᵥ d.x) ∧ g ∈ abs_exists_lem d.h' ∧
    (y ∈ wt L d.h 0 → g ∈ abs_exists_lem d.h ∧ g ∈ sum_iff_lem {δ.1, w.1}) := by
  have k : ad L _ y * (1 - d.e₁) = 0 := by
    rw [mul_sub, ← d.cut.1, ← cont_eq_lem_42 d.cut.1, ← m, mulVec_mulVec, d.cut.2.2.1, mul_one, sub_self]
  have mvpolyPolyDef_574 : w.1 * g.1 = g.1 * w.1 := e.2 ▸ linear_recurrence_eq_lem_1006 e.1 (matrix_linear_le_lem_374 d.ww.1 (artin_galois_iff_lem_228.2 (by rw [← m, mulVec_mulVec, d.ww.2.1])))
  refine ⟨combinatorics_graph_iff_lem_98.2 (by rintro _ (rfl | rfl); exacts [e.2 ▸ linear_recurrence_eq_lem_1006 e.1 (d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.2.2 y m).1.symm, mvpolyPolyDef_574]), matrix_linear_mem_lem_814 e (by
    rw [matrix_eq_lem_1910, ← m, mulVec_mulVec, d.ty.1.mem.2.2.2.1, zero_mulVec, neg_zero]), matrix_linear_mem_lem_814 e (by
      simpa only [← mulVec_mulVec, sub_mulVec, one_mulVec, d.cut.2.2.2.2, sub_zero, zero_mulVec] using congrArg (· *ᵥ d.h') k),
    fun p => ?_⟩
  have f := matrix_linear_mem_lem_814 e (z := d.h) (by rw [matrix_eq_lem_1910, matrix_linear_iff_lem_1094.1 p, Int.cast_zero, zero_smul, neg_zero])
  exact ⟨f, combinatorics_graph_iff_lem_98.2 (by
    rintro _ (rfl | rfl)
    exacts [matrix_linear_iff_lem_714.1 ((d.ww.2.2 g (polynomial_rings_mem_lem_104 e)).1 (matrix_eq_lem_776 fun z => (mulVec_mulVec _ _ _).symm.trans
      (artin_galois_iff_lem_228.1 (matrix_linear_mem_lem_814 e (by rw [mulVec_mulVec, k, zero_mulVec])))) f), mvpolyPolyDef_574])⟩
theorem matrix_linear_mem_lem_1698 (a : g ∈ G L ℚ_[l]) (m : g ∈ sum_iff_lem {δ.1, w.1}) : g ∈ abs_exists_lem d.h ⊓ abs_exists_lem d.h' :=
  (d.ww.2.2 g a).2.1 (matrix_linear_iff_lem_714.2 (combinatorics_graph_iff_lem_98.1 m _ (Or.inl rfl)))
theorem prime_eq_lem_196 {i : ℤ} (m : y ∈ wt L d.x i) : d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-(a * i)) • y := by
  rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)), ← mulVec_smul,
    ← d.tt.2.2 i y m, mulVec_mulVec, Units.inv_mul, one_mulVec]
theorem coreArithmeticDef_1180 : d.e * ad L _ d.x = ad L _ d.x * d.e := by
  have k := d.ty.1.mem.2.2.2.1
  have : d.e * ad L _ (d.x - d.e *ᵥ d.x) = 0 := (isUnit_iff_isUnit_det _ |>.2 (det_prime_norm_ne_zero_lem d.ok.1).isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.2.1, mul_assoc, ← neg_eq_zero, ← mul_neg, ← matrix_linear_eq_lem_290, ← mul_assoc, ← transpose_mul, k,
      transpose_zero, zero_mul])
  rw [matrix_linear_eq_lem_7996, mul_sub, sub_eq_zero] at this
  rw [matrix_linear_eq_lem_7996, sub_mul, sub_eq_zero] at k
  rw [this, k, (d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.2.2 _ (by rw [mulVec_mulVec, d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.1])).1]
theorem sum_mem_of_prime_lem_40 (convexMeasureDef_422 : IsFinrankEqPred26) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
    (d : ArtinGaloisNs1516 L l c a β B δ w t), ∃ π : ℤ → CoreArithmeticNs1920 n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, convexMeasureDef_422⟩ := convexMeasureDef_422 c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.sum_prop_of_coeff_lem.2.1
  choose π p1 p2 core_arithmetic_ne_zero_lem_70 using fun k => convexMeasureDef_422 _ L _ _ _ d.ok.1 d.x (matrix_linear_eq_lem_10942 z (by have := d.ok.1.1; omega)) (d.IsMvpolyPolyCardExistsPred10.1 _ (by simp)) {k}
  refine ⟨π, matrix_linear_exists_lem_22 z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨matrix_linear_eq_of_abs_lem_14 z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (coreArithmeticDef_1180 d)).eq, ← mulVec_mulVec, m],
    fun i => matrix_linear_mem_of_matrix_lem_32 (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← matrix_linear_eq_lem_4996, matrix_linear_iff_lem_1094.1 d.ty.1.sum_prop_of_coeff_lem.2.2.1, Int.cast_zero, zero_smul, sum_eq_zero_lem_176]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (core_arithmetic_ne_zero_lem_70 k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (core_arithmetic_ne_zero_lem_70 i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(core_arithmetic_ne_zero_lem_70 k j y q).1 o, ← o]
    · rw [(core_arithmetic_ne_zero_lem_70 k j y q).2 o]; exact zero_mem _
theorem prime_mem_lem_22 (core_arithmetic_exists_lem_338 : IsArtinGaloisExistsPred356) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {β : ℕ}, ConvexMeasureSitesNs2 L (polynomialRingsDef_1212 l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], WittSubspaceNs304 L y g → WittSubspaceNs304 L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), WittSubspaceNs304 L y g → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (l ^ (C * β + j))⁻¹ y → g ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) (l ^ j)⁻¹ := by
  obtain ⟨C, core_arithmetic_exists_lem_338⟩ := core_arithmetic_exists_lem_338 c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (core_arithmetic_exists_lem_338 _ L _ _ _ o).2.1 y g k⁻¹ e (submodule_iff_lem_66.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, WittSubspaceNs304 L y g → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (l ^ (C * β + j))⁻¹ y → WittSubspaceNs304 L (-y) g⁻¹ ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ j)⁻¹ (g.1 - 1) ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (core_arithmetic_exists_lem_338 _ L _ _ _ o).2.2 y e.1
      obtain rfl := complex_analytic_eq_lem_660 e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (artinGaloisDef _)).trans (artinGaloisDef β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (artinGaloisDef _)).ne'] at this
      exact ⟨a, this, by simpa using (matrix_eq_lem_2668 this (inv_le_one_of_one_le₀ (artinGaloisDef j))).add mvpoly_poly_matrix_le_lem_16⟩
  exact (core_arithmetic_iff_lem_560 (by positivity)).2 ⟨polynomial_rings_mem_lem_104 e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (matrix_linear_exists_lem_1228 p)).2.2⟩, (k y g e p).2.1⟩

end PureShimura.CoreArithmeticNs2568.MatrixLinearNs600
