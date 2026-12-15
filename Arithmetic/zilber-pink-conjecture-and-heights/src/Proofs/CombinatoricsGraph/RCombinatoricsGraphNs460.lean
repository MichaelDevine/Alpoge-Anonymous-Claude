import Proofs.LinearRecurrence.RMvpolyPolyCard

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Complex Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.LT
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

section
variable {l m n B B' : ℕ} {ψ ψ' : CombinatoricsGraphNs978 m n ℂ}
def CombinatoricsGraphNs460 (B : ℕ) (ψ : CombinatoricsGraphNs978 m n ℂ) : Prop := ∃ N, 0 < N ∧ N ≤ B ∧ ∀ i j, IsIntegral ℤ (N * ψ i j)
theorem combinatorics_graph_le_lem_2518 (z : ℤ) : IsIntegral ℤ (z : ℂ) := isIntegral_algebraMap
theorem CombinatoricsGraphNs460.le (h : CombinatoricsGraphNs460 B ψ) (k : B ≤ B') : CombinatoricsGraphNs460 B' ψ := h.imp fun _ u => ⟨u.1, u.2.1.trans k, u.2.2⟩
theorem CombinatoricsGraphNs460.mvpoly_poly_eq_lem_4 (h : CombinatoricsGraphNs460 B ψ) : CombinatoricsGraphNs460 B ψᵀ := h.imp fun _ u => ⟨u.1, u.2.1, fun i j => u.2.2 j i⟩
theorem CombinatoricsGraphNs460.mul {χ : CombinatoricsGraphNs978 n l ℂ} : CombinatoricsGraphNs460 B ψ → CombinatoricsGraphNs460 B' χ → CombinatoricsGraphNs460 (B * B') (ψ * χ) := fun ⟨N, a, b, c⟩ ⟨N', a', b', c'⟩ =>
  ⟨N * N', Nat.mul_pos a a', Nat.mul_le_mul b b', fun i j => by
    rw [mul_apply, Finset.mul_sum]
    exact IsIntegral.sum _ fun k _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact (c i k).mul (c' k j)⟩
theorem combinatorics_graph_eq_lem_5430 (A : CombinatoricsGraphNs978 m n ℤ) : CombinatoricsGraphNs460 1 (A.map Int.cast) := ⟨1, one_pos, le_rfl, fun i j => by simpa using combinatorics_graph_le_lem_2518 (A i j)⟩
theorem card_sum_le_lem_142 : CombinatoricsGraphNs460 1 (0 : CombinatoricsGraphNs978 m n ℂ) := ⟨1, one_pos, le_rfl, fun i j => by simpa using isIntegral_zero⟩
theorem sum_mem_of_card_lem_18 {κ : Type} {s : Finset κ} {f : κ → CombinatoricsGraphNs978 m n ℂ} (h : ∀ i ∈ s, CombinatoricsGraphNs460 B (f i)) (b : 0 < B) (c : s.card ≤ l) :
    CombinatoricsGraphNs460 (B ^ l) (∑ i ∈ s, f i) := by
  choose! N a1 a2 a3 using h
  refine ⟨∏ i ∈ s, N i, Finset.prod_pos a1, (Finset.prod_le_pow_card _ _ _ a2).trans (Nat.pow_le_pow_right b c), fun i j => ?_⟩
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k u => (Finset.dvd_prod_of_mem N u).elim fun c e => ?_
  rw [e, Nat.cast_mul, mul_right_comm]
  exact (a3 k u i j).mul (combinatorics_graph_le_lem_2518 c)
theorem combinatorics_graph_exists_lem_172 (A : CombinatoricsGraphNs978 m n ℚ) : ∃ B, CombinatoricsGraphNs460 B (polynomial_rings_eq_of_matrix_lem_166 A) := by
  obtain ⟨d, Z, -, p, e, -⟩ := core_arithmetic_exists_lem_184 A A
  exact ⟨d, d, p, le_rfl, fun i j => (show ((Z i j : ℤ) : ℂ) = d * (A i j : ℂ) by
    exact_mod_cast (show ((Z i j : ℤ) : ℚ) = d * A i j from congrFun₂ e i j)) ▸ combinatorics_graph_le_lem_2518 _⟩
theorem CombinatoricsGraphNs460.core_arithmetic_eq_lem_300 (h : CombinatoricsGraphNs460 B ψ') {a b : ℕ} (p : 0 < a) (e : (a : ℂ) • ψ = (b : ℂ) • ψ') : CombinatoricsGraphNs460 (B * a) ψ := h.elim fun N u =>
  ⟨N * a, Nat.mul_pos u.1 p, Nat.mul_le_mul_right a u.2.1, fun i j => by
    rw [Nat.cast_mul, mul_assoc, show a * ψ i j = b * ψ' i j from congrFun₂ e i j, mul_left_comm]
    exact (combinatorics_graph_le_lem_2518 b).mul (u.2.2 i j)⟩
end

variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {S : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} {S' : Submodule ℂ (IsPolynomialRingsEqPred490 n' ℂ)} {P : CoreArithmeticNs1920 n ℂ}
  {e : CoreArithmeticNs1920 n' ℂ} {A : CombinatoricsGraphNs978 n' n ℂ}
theorem core_arithmetic_iff_of_poly_prod_lem (M : CoreArithmeticNs1920 n ℂ) (z : ℂ) : z ∈ M.charpoly.roots ↔ ∃ v ≠ 0, M *ᵥ v = z • v := by
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, diagonal_const_mulVec, sub_eq_zero, eq_comm]
theorem card_le_of_matrix_lem_2 (M : CoreArithmeticNs1920 n ℂ) : M.charpoly.roots.card ≤ n :=
  (Polynomial.card_roots' _).trans_eq (M.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))
theorem combinatorics_graph_lt_lem_394 {x a b v : M.G L} (t : IsSl2Triple x a b) {k : ℤ} (d : v ≠ 0) (u : ⁅x, v⁆ = (k : ℂ) • v) : k < 2 * n := by
  classical
  refine lt_of_not_ge fun w => Nat.not_succ_le_self n ((Finset.card_range _).ge.trans ((Finset.card_le_card_of_injOn
    (fun i : ℕ => ((k - 2 * i : ℤ) : ℂ)) (fun i m => Multiset.mem_toFinset.2 ((core_arithmetic_iff_of_poly_prod_lem (ad L ℂ x) _).2 ?_)) fun i _ j _ e => by
      have := Int.cast_injective e; omega).trans ((Multiset.toFinset_card_le _).trans (card_le_of_matrix_lem_2 _))))
  replace m : i < n + 1 := Finset.mem_range.1 m
  induction i with
  | zero => exact ⟨v, d, u.trans (congrArg (· • v) (by simp))⟩
  | succ i ih =>
    obtain ⟨y, sumDef_200, core_arithmetic_le_lem_1694⟩ : ∃ y : M.G L, y ≠ 0 ∧ ⁅x, y⁆ = ((k - 2 * i : ℤ) : ℂ) • y := ih (by omega)
    refine ⟨(⁅b, y⁆ : M.G L), fun z => ?_, show ⁅x, ⁅b, y⁆⁆ = ((k - 2 * (i + 1 : ℕ) : ℤ) : ℂ) • ⁅b, y⁆ from ?_⟩
    · obtain ⟨c, h⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t.symm) (μ := -((k - 2 * i : ℤ) : ℂ))
        ⟨sumDef_200, by rw [neg_lie, core_arithmetic_le_lem_1694, neg_smul], z⟩
      have : -(k - 2 * i) = (c : ℤ) := by exact_mod_cast h
      omega
    · rw [leibniz_lie, t.lie_lie_smul_f ℂ, core_arithmetic_le_lem_1694, neg_lie, smul_lie, lie_smul, ← neg_smul, ← add_smul]
      exact congrArg (· • _) (by push_cast; ring)
theorem det_eq_lem_342 {x a b : IsPolynomialRingsEqPred490 n ℂ} (d : a ≠ 0) (h1 : matrix_linear_le_of_matrix_lem_2 L a b = x) (h2 : matrix_linear_le_of_matrix_lem_2 L x a = a + a) (h3 : matrix_linear_le_of_matrix_lem_2 L x b = -(b + b)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ matrixLinearDef_2 L x x = m := by
  have t : IsSl2Triple (L := M.G L) x a b := ⟨fun (z : x = 0) => d (by
    rwa [z, matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_176, zero_mulVec, ← two_smul ℂ, eq_comm, smul_eq_zero_iff_right two_ne_zero] at h2), h1,
    h2.trans (two_nsmul a).symm, h3.trans (congrArg _ (two_nsmul b).symm)⟩
  have k : ∀ (z : ℂ) v, v ≠ 0 → ad L ℂ x *ᵥ v = z • v → ∃ j ≤ (2 * n) ^ 2, z ^ 2 = (j : ℕ) := fun z v v0 u => by
    obtain ⟨k, rfl⟩ := (M.matrix_linear_prop_of_surj_lem_4 (V := M.G L) t v0 u).1
    have := combinatorics_graph_lt_lem_394 t v0 u
    have := combinatorics_graph_lt_lem_394 t.symm (k := -k) v0 ((neg_lie _ _).trans ((congrArg _ u).trans (by
      rw [Int.cast_neg]; exact (neg_smul (k : ℂ) v).symm)))
    exact ⟨k.natAbs ^ 2, Nat.pow_le_pow_left (by omega) 2, by
      rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]⟩
  have k' : ∀ μ ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots, ∃ j ≤ (2 * n) ^ 2, μ = (j : ℕ) := fun μ u => by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq μ two_pos
    obtain ⟨v, v0, w⟩ := (core_arithmetic_iff_of_poly_prod_lem _ _).1 u
    by_cases c : ad L ℂ x *ᵥ v + z • v = 0
    · exact neg_sq z ▸ k (-z) v v0 ((eq_neg_of_add_eq_zero_left c).trans (neg_smul z v).symm)
    · exact k z _ c (by rw [mulVec_add, mulVec_mulVec, w, mulVec_smul, smul_add, smul_smul, sq, add_comm])
  choose! j mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 using k'
  have u : (4 : ℂ) ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots := (core_arithmetic_iff_of_poly_prod_lem _ _).2 ⟨a, d, by
    rw [← mulVec_mulVec, show _ *ᵥ a = _ from h2, mulVec_add, show _ *ᵥ a = _ from h2]; module⟩
  refine ⟨_, (Nat.pos_of_ne_zero fun z => by simpa [z] using core_arithmetic_eq_lem_9840 4 u).trans_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem j u)),
    (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 mvpolyPolyDef_950)).trans (Nat.mul_le_mul_right _ (by simpa using card_le_of_matrix_lem_2 _)), ?_⟩
  rw [matrixLinearDef_2, matrix_linear_eq_lem_12614, trace_eq_sum_roots_charpoly, Nat.cast_multiset_sum, Multiset.map_map]
  exact congrArg _ ((Multiset.map_id _).symm.trans (Multiset.map_congr rfl core_arithmetic_eq_lem_9840))
theorem MatrixLinearNs1762.combinatorics_graph_exists_lem_2 (h : MatrixLinearNs1762 L S P) (s : WittSubspaceNs628 L S) : ∃ x a b, P *ᵥ x = x ∧ P *ᵥ a = a ∧ a ≠ 0 ∧ matrix_linear_le_of_matrix_lem_2 L a b = x ∧ matrix_linear_le_of_matrix_lem_2 L x a = a + a ∧
    matrix_linear_le_of_matrix_lem_2 L x b = -(b + b) := by
  obtain ⟨𝔤, _, _, _, _, j, p, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := h.sum_eq_lem_6 s
  obtain ⟨_, c⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ 𝔤
  obtain ⟨r, ⟨b⟩⟩ := matrix_linear_exists_lem_1214 c
  obtain ⟨i⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => LieAlgebra.IsSimple.non_abelian ℂ (L := 𝔤) ⟨fun x y => by
    simpa [Set.range_eq_empty] using b.span_ef.ge (LieSubalgebra.mem_top ⁅x, y⁆)⟩
  have t := b.sl2 i
  exact ⟨j (b.h i), j (b.e i), j (b.f i), by rw [← core_arithmetic_eq_lem_9840, mvpolyPolyDef_950], by rw [← core_arithmetic_eq_lem_9840, mvpolyPolyDef_950], fun z => t.e_ne_zero (by rw [← mvpolyPolyDef_950 (b.e i), z, map_zero]),
    by rw [← prop_fld_68, t.2], by rw [← prop_fld_68, t.3, two_nsmul, map_add], by rw [← prop_fld_68, t.4, two_nsmul, map_neg, map_add]⟩
theorem core_arithmetic_eq_lem_90 (s : WittSubspaceNs628 L S) (s' : WittSubspaceNs628 L' S') (h : MatrixLinearNs1762 L S P) (h' : MatrixLinearNs1762 L' S' e) (a1 : ∀ a b, A *ᵥ matrix_linear_le_of_matrix_lem_2 L a b = matrix_linear_le_of_matrix_lem_2 L' (A *ᵥ a) (A *ᵥ b))
    (a2 : ∀ a ∈ S, A *ᵥ a ∈ S') (a3 : ∀ b, ∃ a ∈ S, (e * A) *ᵥ a = e *ᵥ b) (d : e * A * P ≠ 0) {κ : CoreArithmeticNs1920 n ℂ} {κ' : CoreArithmeticNs1920 n' ℂ}
    (k : matrix_linear_mem_lem_2370 L ℂ * κ = 1) (k' : κ' * matrix_linear_mem_lem_2370 L' ℂ = 1) : (∀ a ∈ S, (e * A) *ᵥ a = (e * A) *ᵥ P *ᵥ a) ∧ ∃ g : CombinatoricsGraphNs978 n n' ℂ, g * e = g ∧
      P * g = g ∧ g * (e * A * P) = P ∧ ∃ m m' : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ (m : ℂ) • P = (m' : ℂ) • (g * κ' * (gᵀ * matrix_linear_mem_lem_2370 L ℂ)) := by
  have f1 : ∀ a ∈ S, ∀ b, (e * A) *ᵥ matrix_linear_le_of_matrix_lem_2 L a b = matrix_linear_le_of_matrix_lem_2 L' ((e * A) *ᵥ a) ((e * A) *ᵥ b) := fun a u b => by
    simp only [← mulVec_mulVec, a1, h'.hom s' (s'.sub _ (a2 a u))]
  have f2 : ∀ a, e *ᵥ (e * A) *ᵥ a = (e * A) *ᵥ a := fun a => by rw [← mulVec_mulVec, h'.complexAnalyticDef_42]
  generalize e * A = f at a3 d f1 f2
  obtain ⟨v, v0⟩ : ∃ v, f *ᵥ P *ᵥ v ≠ 0 := not_forall.1 fun z => d (ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, z, zero_mulVec])
  have linear_recurrence_eq_lem_228 : ∀ b, P *ᵥ b = b → f *ᵥ b = 0 → b = 0 := fun b u w => by_contra fun z => v0 (h.min (LinearMap.ker f.mulVecLin)
    (fun a u b (w : f *ᵥ b = 0) _ => (f1 a u b).trans (by rw [w, matrix_linear_le_of_matrix_lem_2, mulVec_zero])) b w u z v)
  have linear_recurrence_eq_lem_836 : ∀ w, ∃ b, f *ᵥ P *ᵥ b = e *ᵥ w := h'.min (LinearMap.range (f.mulVecLin.comp P.mulVecLin)) (fun a u _ ⟨b, w⟩ t =>
    (a3 a).elim fun c o => ⟨matrix_linear_le_of_matrix_lem_2 L c b, show f *ᵥ P *ᵥ _ = _ by
      rw [h.matrix_linear_mem_lem_14 s (s.sub c o.1), f1 c o.1, o.2, h'.arithmeticAction s' (s'.sub a u) t, ← w]; rfl⟩) _ ⟨v, rfl⟩ (f2 _) v0
  obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ : ∃ g : CombinatoricsGraphNs978 n n' ℂ, g * e = g ∧ P * g = g ∧ f * g = e := by
    choose r hr using fun i => linear_recurrence_eq_lem_836 (Pi.single i 1)
    refine ⟨P * (of r)ᵀ * e, by rw [Matrix.mul_assoc, h'.id], by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.id], ?_⟩
    rw [← Matrix.mul_assoc, show f * (P * (of r)ᵀ) = e from ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one]; exact hr i, h'.id]
  have artin_galois_eq_lem_10278 : g * (f * P) = P := ext_iff_mulVec.2 fun w => sub_eq_zero.1 (linear_recurrence_eq_lem_228 _ (by
    rw [mulVec_sub, h.complexAnalyticDef_42, mulVec_mulVec, ← Matrix.mul_assoc, g2]) (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, coreArithmeticDef_2204, ← mulVec_mulVec, ← mulVec_mulVec, f2, sub_self]))
  have t1 : ∀ a b, matrixLinearDef_2 L ((P * κ * (fᵀ * matrix_linear_mem_lem_2370 L' ℂ * f)) *ᵥ b) a = matrixLinearDef_2 L' (f *ᵥ b) (f *ᵥ P *ᵥ a) := fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.polynomialRingsDef_692, matrixLinearDef_2, matrix_linear_eq_lem_2948, mulVec_mulVec _ (matrix_linear_mem_lem_2370 L ℂ), k, one_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_linear_eq_lem_2948]
  obtain ⟨z, t2⟩ := h.matrix_det_eq_lem_316 (P * κ * (fᵀ * matrix_linear_mem_lem_2370 L' ℂ * f)) fun b u => ⟨by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, h.id], fun a w => s.ext fun c => by
      rw [t1, f1 a w, matrixLinearDef_2, matrixLinearDef_2, matrix_eq_lem_1636, matrix_eq_lem_1636, ← matrixLinearDef_2, ← matrixLinearDef_2, t1, ← matrix_linear_le_of_matrix_lem_2, ← matrix_linear_le_of_matrix_lem_2, h.matrix_linear_mem_lem_14 s (s.sub a w), f1 a w]⟩
  have matrix_linear_le_lem_2088 : ∀ a b, matrixLinearDef_2 L' (f *ᵥ P *ᵥ b) (f *ᵥ P *ᵥ a) = z * matrixLinearDef_2 L (P *ᵥ b) a := fun a b => by
    rw [← t1, mulVec_mulVec, t2, smul_mulVec, matrixLinearDef_2, smul_dotProduct, smul_eq_mul]
  have matrix_linear_lt_lem_352 : matrix_linear_mem_lem_2370 L' ℂ * (f * P) = z • (gᵀ * matrix_linear_mem_lem_2370 L ℂ) := Matrix.ext fun i j => by
    have := matrix_linear_le_lem_2088 (Pi.single j 1) (g *ᵥ Pi.single i 1)
    rw [mulVec_mulVec _ P, g2, mulVec_mulVec _ f, coreArithmeticDef_2204, h'.polynomialRingsDef_692, f2, matrixLinearDef_2, matrixLinearDef_2, ← vecMul_transpose g, ← dotProduct_mulVec] at this
    simp only [mulVec_mulVec] at this
    simp only [single_dotProduct, one_mul, mulVec_single_one] at this
    exact this
  obtain ⟨x, a, b, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382, core_arithmetic_le_lem_2118⟩ := h.combinatorics_graph_exists_lem_2 s
  obtain ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := det_eq_lem_342 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 core_arithmetic_le_lem_2382 core_arithmetic_le_lem_2118
  obtain ⟨m', -, -, val_fld_1812⟩ := det_eq_lem_342 (L := L') (x := f *ᵥ x) (b := f *ᵥ b) (mt (linear_recurrence_eq_lem_228 a core_arithmetic_le_lem_5742) core_arithmetic_le_lem_5916) (by rw [← f1 a (core_arithmetic_le_lem_5742 ▸ h.le a), core_arithmetic_le_lem_306])
    (by rw [← f1 x (x1 ▸ h.le x), core_arithmetic_le_lem_2382, mulVec_add]) (by rw [← f1 x (x1 ▸ h.le x), core_arithmetic_le_lem_2118, mulVec_neg, mulVec_add])
  refine ⟨fun a u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (h'.matrix_linear_exists_lem_604 s' (f2 _) fun w t => (linear_recurrence_eq_lem_836 w).elim fun c o => ?_)),
    g, g1, g2, artin_galois_eq_lem_10278, m, m', m1, log_sum_prod_exists_lem, ?_⟩
  · rw [← t, ← o, ← f1 _ (h.le c), matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, matrix_linear_eq_lem_7996, sub_mulVec, ← matrix_linear_le_of_matrix_lem_2, h.arithmeticAction s (s.sub a u) (h.complexAnalyticDef_42 c), sub_self, neg_zero, mulVec_zero]
  · have := matrix_linear_le_lem_2088 x x
    rw [x1, abelian_heights_eq_lem_2914, val_fld_1812, mul_comm] at this
    rw [this, mul_smul, ← Matrix.mul_smul (g * κ'), ← matrix_linear_lt_lem_352, Matrix.mul_assoc g, ← Matrix.mul_assoc κ', k', Matrix.one_mul, artin_galois_eq_lem_10278]

variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_eq_lem_2202 {a b c : ℕ} (A : CombinatoricsGraphNs978 a b ℚ) (B : CombinatoricsGraphNs978 b c ℚ) : polynomial_rings_eq_of_matrix_lem_166 (A * B) = polynomial_rings_eq_of_matrix_lem_166 A * polynomial_rings_eq_of_matrix_lem_166 B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_mem_lem_8 (D : PolynomialRingsNs280) : matrix_linear_mem_lem_2370 D.L ℂ * polynomial_rings_eq_of_matrix_lem_166 (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ = 1 := by
  rw [show matrix_linear_mem_lem_2370 D.L ℂ = polynomial_rings_eq_of_matrix_lem_166 (matrix_linear_mem_lem_2370 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← matrix_eq_lem_2202,
    mul_nonsing_inv _ (det_ne_zero_lem_14 D.mem).isUnit]
  exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem combinatorics_graph_mem_lem_312 {m : ℕ} {A B : CombinatoricsGraphNs978 m D.n ℂ} (h : ∀ a ∈ U, A *ᵥ matrixLinearDef_828 D.n a = B *ᵥ matrixLinearDef_828 D.n a) : ∀ a ∈ core_arithmetic_le_lem U, A *ᵥ a = B *ᵥ a :=
  (submodule_le_lem_38 (S := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem combinatorics_graph_exists_lem_358 (o : D.ArtinGaloisNs1668 U y) (s : WittSubspaceNs628 D.L (core_arithmetic_le_lem U)) {B : ℕ} (b : 0 < B) (h : ∀ P, MatrixLinearNs1762 D.L (core_arithmetic_le_lem U) P → CombinatoricsGraphNs460 B P) :
    ∃ N ≤ B ^ D.n, D.SchemesCurvesNs30 U N := by
  obtain ⟨T, t0, t1, t2⟩ := s.matrix_linear_exists_lem_22
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := sum_mem_of_card_lem_18 (f := id) (fun P u => h P ((t1 P).1 u)) b t0
  refine ⟨N, polynomial_rings_not_lem_24, n1, fun a => ?_⟩
  obtain ⟨v, v1, v2⟩ := complex_analytic_exists_of_submodule_lem U (fun _ => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 o) (submoduleDef_248 a)
  have e1 : ∀ x ∈ core_arithmetic_le_lem U, matrixLinearDef_2 D.L (matrixLinearDef_828 D.n (submoduleDef_248 a - v)) x = 0 := fun x u => (toBilin'_apply' _ _ _).symm.trans
    ((submodule_le_lem_38 (S := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℂ) _))).2 (fun c w => (toBilin'_apply' _ _ _).trans (by
      simpa [matrixLinearDef_828, matrix_linear_mem_lem_2370, mulVec, dotProduct] using congrArg (Rat.cast (K := ℂ)) (v2 c w))) u)
  have e2 : (∑ P ∈ T, id P) *ᵥ matrixLinearDef_828 D.n (submoduleDef_248 a) = matrixLinearDef_828 D.n v := by
    rw [sum_mulVec, ← t2 _ (submodule_le_lem_132 v1)]
    exact Finset.sum_congr rfl fun P u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.polynomial_rings_dvd_of_mvpoly_poly_lem fun x => (((t1 P).1 u).polynomialRingsDef_692 _ _).trans
      (map_sub (matrixLinearDef_828 D.n) _ _ ▸ e1 _ (((t1 P).1 u).le x))))
  have matrix_linear_eq_lem_9940 : ∀ i, ∃ z : ℤ, (z : ℚ) = N * v i := fun i => IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) (algebraMap ℚ ℂ).injective).1
      (show IsIntegral ℤ (algebraMap ℚ ℂ (N * v i)) by
      rw [map_mul, map_natCast, show algebraMap ℚ ℂ (v i) = _ from (congrFun e2 i).symm, mulVec, dotProduct, Finset.mul_sum]
      exact IsIntegral.sum _ fun j _ => mul_assoc (N : ℂ) _ _ ▸ (convexMeasureDef_106 i j).mul ((congrArg _ (Rat.cast_intCast (α := ℂ) (a j))).mpr
        (combinatorics_graph_le_lem_2518 (a j)))))
  choose z hz using matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 : submoduleDef_248 z = (N : ℚ) • v := funext hz
  exact ⟨z, matrix_linear_eq_lem_662 ▸ U.smul_mem _ v1, fun x u => by rw [matrix_linear_eq_lem_662, ← smul_sub, smul_dotProduct, v2 x u, smul_zero]⟩

end PureShimura.PolynomialRingsNs606.R
