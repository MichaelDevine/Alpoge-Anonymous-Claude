import Proofs.MvPolynomial.MvpolyMatrixFinrankEqZero2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Complex Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.LT
open aux_sym_10278 (aux_sym_9701)

section
variable {l m n B B' : ℕ} {ψ ψ' : aux_sym_9930 m n ℂ}
def aux_sym_4528 (B : ℕ) (ψ : aux_sym_9930 m n ℂ) : Prop := ∃ N, 0 < N ∧ N ≤ B ∧ ∀ i j, IsIntegral ℤ (N * ψ i j)
theorem aux_lem_27147 (z : ℤ) : IsIntegral ℤ (z : ℂ) := isIntegral_algebraMap
theorem aux_sym_4528.le (h : aux_sym_4528 B ψ) (k : B ≤ B') : aux_sym_4528 B' ψ := h.imp fun _ u => ⟨u.1, u.2.1.trans k, u.2.2⟩
theorem aux_sym_4528.aux_sym_79 (h : aux_sym_4528 B ψ) : aux_sym_4528 B ψᵀ := h.imp fun _ u => ⟨u.1, u.2.1, fun i j => u.2.2 j i⟩
theorem aux_sym_4528.mul {χ : aux_sym_9930 n l ℂ} : aux_sym_4528 B ψ → aux_sym_4528 B' χ → aux_sym_4528 (B * B') (ψ * χ) := fun ⟨N, a, b, c⟩ ⟨N', a', b', c'⟩ =>
  ⟨N * N', Nat.mul_pos a a', Nat.mul_le_mul b b', fun i j => by
    rw [mul_apply, Finset.mul_sum]
    exact IsIntegral.sum _ fun k _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact (c i k).mul (c' k j)⟩
theorem aux_lem_28457 (A : aux_sym_9930 m n ℤ) : aux_sym_4528 1 (A.map Int.cast) := ⟨1, one_pos, le_rfl, fun i j => by simpa using aux_lem_27147 (A i j)⟩
theorem complex_lem_295 : aux_sym_4528 1 (0 : aux_sym_9930 m n ℂ) := ⟨1, one_pos, le_rfl, fun i j => by simpa using isIntegral_zero⟩
theorem sum_mem_of_complex_finset_lem_24 {κ : Type} {s : Finset κ} {f : κ → aux_sym_9930 m n ℂ} (h : ∀ i ∈ s, aux_sym_4528 B (f i)) (b : 0 < B) (c : s.card ≤ l) :
    aux_sym_4528 (B ^ l) (∑ i ∈ s, f i) := by
  choose! N a1 a2 a3 using h
  refine ⟨∏ i ∈ s, N i, Finset.prod_pos a1, (Finset.prod_le_pow_card _ _ _ a2).trans (Nat.pow_le_pow_right b c), fun i j => ?_⟩
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k u => (Finset.dvd_prod_of_mem N u).elim fun c e => ?_
  rw [e, Nat.cast_mul, mul_right_comm]
  exact (a3 k u i j).mul (aux_lem_27147 c)
theorem aux_exists_lem_211 (A : aux_sym_9930 m n ℚ) : ∃ B, aux_sym_4528 B (aux_sym_9701 A) := by
  obtain ⟨d, Z, -, p, e, -⟩ := aux_lt_lem_165 A A
  exact ⟨d, d, p, le_rfl, fun i j => (show ((Z i j : ℤ) : ℂ) = d * (A i j : ℂ) by
    exact_mod_cast (show ((Z i j : ℤ) : ℚ) = d * A i j from congrFun₂ e i j)) ▸ aux_lem_27147 _⟩
theorem aux_sym_4528.aux_decl_448 (h : aux_sym_4528 B ψ') {a b : ℕ} (p : 0 < a) (e : (a : ℂ) • ψ = (b : ℂ) • ψ') : aux_sym_4528 (B * a) ψ := h.elim fun N u =>
  ⟨N * a, Nat.mul_pos u.1 p, Nat.mul_le_mul_right a u.2.1, fun i j => by
    rw [Nat.cast_mul, mul_assoc, show a * ψ i j = b * ψ' i j from congrFun₂ e i j, mul_left_comm]
    exact (aux_lem_27147 b).mul (u.2.2 i j)⟩
end

variable {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {S : Submodule ℂ (aux_sym_3583 n ℂ)} {S' : Submodule ℂ (aux_sym_3583 n' ℂ)} {P : aux_sym_5046 n ℂ}
  {e : aux_sym_5046 n' ℂ} {A : aux_sym_9930 n' n ℂ}
theorem aux_iff_lem_1714 (M : aux_sym_5046 n ℂ) (z : ℂ) : z ∈ M.charpoly.roots ↔ ∃ v ≠ 0, M *ᵥ v = z • v := by
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, diagonal_const_mulVec, sub_eq_zero, eq_comm]
theorem aux_lem_451 (M : aux_sym_5046 n ℂ) : M.charpoly.roots.card ≤ n :=
  (Polynomial.card_roots' _).trans_eq (M.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))
theorem aux_lt_lem_652 {x a b v : M.G L} (t : IsSl2Triple x a b) {k : ℤ} (d : v ≠ 0) (u : ⁅x, v⁆ = (k : ℂ) • v) : k < 2 * n := by
  classical
  refine lt_of_not_ge fun w => Nat.not_succ_le_self n ((Finset.card_range _).ge.trans ((Finset.card_le_card_of_injOn
    (fun i : ℕ => ((k - 2 * i : ℤ) : ℂ)) (fun i m => Multiset.mem_toFinset.2 ((aux_iff_lem_1714 (ad L ℂ x) _).2 ?_)) fun i _ j _ e => by
      have := Int.cast_injective e; omega).trans ((Multiset.toFinset_card_le _).trans (aux_lem_451 _))))
  replace m : i < n + 1 := Finset.mem_range.1 m
  induction i with
  | zero => exact ⟨v, d, u.trans (congrArg (· • v) (by simp))⟩
  | succ i ih =>
    obtain ⟨y, aux_sym_3129, aux_sym_2778⟩ : ∃ y : M.G L, y ≠ 0 ∧ ⁅x, y⁆ = ((k - 2 * i : ℤ) : ℂ) • y := ih (by omega)
    refine ⟨(⁅b, y⁆ : M.G L), fun z => ?_, show ⁅x, ⁅b, y⁆⁆ = ((k - 2 * (i + 1 : ℕ) : ℤ) : ℂ) • ⁅b, y⁆ from ?_⟩
    · obtain ⟨c, h⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t.symm) (μ := -((k - 2 * i : ℤ) : ℂ))
        ⟨aux_sym_3129, by rw [neg_lie, aux_sym_2778, neg_smul], z⟩
      have : -(k - 2 * i) = (c : ℤ) := by exact_mod_cast h
      omega
    · rw [leibniz_lie, t.lie_lie_smul_f ℂ, aux_sym_2778, neg_lie, smul_lie, lie_smul, ← neg_smul, ← add_smul]
      exact congrArg (· • _) (by push_cast; ring)
theorem aux_sym_9805 {x a b : aux_sym_3583 n ℂ} (d : a ≠ 0) (h1 : aux_sym_1028 L a b = x) (h2 : aux_sym_1028 L x a = a + a) (h3 : aux_sym_1028 L x b = -(b + b)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ aux_decl_12 L x x = m := by
  have t : IsSl2Triple (L := M.G L) x a b := ⟨fun (z : x = 0) => d (by
    rwa [z, aux_sym_1028, aux_eq_zero_lem_1359, zero_mulVec, ← two_smul ℂ, eq_comm, smul_eq_zero_iff_right two_ne_zero] at h2), h1,
    h2.trans (two_nsmul a).symm, h3.trans (congrArg _ (two_nsmul b).symm)⟩
  have k : ∀ (z : ℂ) v, v ≠ 0 → ad L ℂ x *ᵥ v = z • v → ∃ j ≤ (2 * n) ^ 2, z ^ 2 = (j : ℕ) := fun z v v0 u => by
    obtain ⟨k, rfl⟩ := (M.aux_sym_10407 (V := M.G L) t v0 u).1
    have := aux_lt_lem_652 t v0 u
    have := aux_lt_lem_652 t.symm (k := -k) v0 ((neg_lie _ _).trans ((congrArg _ u).trans (by
      rw [Int.cast_neg]; exact (neg_smul (k : ℂ) v).symm)))
    exact ⟨k.natAbs ^ 2, Nat.pow_le_pow_left (by omega) 2, by
      rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]⟩
  have k' : ∀ μ ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots, ∃ j ≤ (2 * n) ^ 2, μ = (j : ℕ) := fun μ u => by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq μ two_pos
    obtain ⟨v, v0, w⟩ := (aux_iff_lem_1714 _ _).1 u
    by_cases c : ad L ℂ x *ᵥ v + z • v = 0
    · exact neg_sq z ▸ k (-z) v v0 ((eq_neg_of_add_eq_zero_left c).trans (neg_smul z v).symm)
    · exact k z _ c (by rw [mulVec_add, mulVec_mulVec, w, mulVec_smul, smul_add, smul_smul, sq, add_comm])
  choose! j aux_sym_7167 aux_sym_4350 using k'
  have u : (4 : ℂ) ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots := (aux_iff_lem_1714 _ _).2 ⟨a, d, by
    rw [← mulVec_mulVec, show _ *ᵥ a = _ from h2, mulVec_add, show _ *ᵥ a = _ from h2]; module⟩
  refine ⟨_, (Nat.pos_of_ne_zero fun z => by simpa [z] using aux_sym_4350 4 u).trans_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem j u)),
    (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 aux_sym_7167)).trans (Nat.mul_le_mul_right _ (by simpa using aux_lem_451 _)), ?_⟩
  rw [aux_decl_12, trace_eq_lem_82, trace_eq_sum_roots_charpoly, Nat.cast_multiset_sum, Multiset.map_map]
  exact congrArg _ ((Multiset.map_id _).symm.trans (Multiset.map_congr rfl aux_sym_4350))
theorem aux_sym_6941.aux_decl_94 (h : aux_sym_6941 L S P) (s : aux_sym_5784 L S) : ∃ x a b, P *ᵥ x = x ∧ P *ᵥ a = a ∧ a ≠ 0 ∧ aux_sym_1028 L a b = x ∧ aux_sym_1028 L x a = a + a ∧
    aux_sym_1028 L x b = -(b + b) := by
  obtain ⟨𝔤, _, _, _, _, j, p, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := h.aux_decl_27 s
  obtain ⟨_, c⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ 𝔤
  obtain ⟨r, ⟨b⟩⟩ := aux_lem_26476 c
  obtain ⟨i⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => LieAlgebra.IsSimple.non_abelian ℂ (L := 𝔤) ⟨fun x y => by
    simpa [Set.range_eq_empty] using b.span_ef.ge (LieSubalgebra.mem_top ⁅x, y⁆)⟩
  have t := b.sl2 i
  exact ⟨j (b.h i), j (b.e i), j (b.f i), by rw [← aux_sym_4350, aux_sym_7167], by rw [← aux_sym_4350, aux_sym_7167], fun z => t.e_ne_zero (by rw [← aux_sym_7167 (b.e i), z, map_zero]),
    by rw [← aux_sym_725, t.2], by rw [← aux_sym_725, t.3, two_nsmul, map_add], by rw [← aux_sym_725, t.4, two_nsmul, map_neg, map_add]⟩
theorem aux_decl_130 (s : aux_sym_5784 L S) (s' : aux_sym_5784 L' S') (h : aux_sym_6941 L S P) (h' : aux_sym_6941 L' S' e) (a1 : ∀ a b, A *ᵥ aux_sym_1028 L a b = aux_sym_1028 L' (A *ᵥ a) (A *ᵥ b))
    (a2 : ∀ a ∈ S, A *ᵥ a ∈ S') (a3 : ∀ b, ∃ a ∈ S, (e * A) *ᵥ a = e *ᵥ b) (d : e * A * P ≠ 0) {κ : aux_sym_5046 n ℂ} {κ' : aux_sym_5046 n' ℂ}
    (k : aux_sym_9261 L ℂ * κ = 1) (k' : κ' * aux_sym_9261 L' ℂ = 1) : (∀ a ∈ S, (e * A) *ᵥ a = (e * A) *ᵥ P *ᵥ a) ∧ ∃ g : aux_sym_9930 n n' ℂ, g * e = g ∧
      P * g = g ∧ g * (e * A * P) = P ∧ ∃ m m' : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ (m : ℂ) • P = (m' : ℂ) • (g * κ' * (gᵀ * aux_sym_9261 L ℂ)) := by
  have f1 : ∀ a ∈ S, ∀ b, (e * A) *ᵥ aux_sym_1028 L a b = aux_sym_1028 L' ((e * A) *ᵥ a) ((e * A) *ᵥ b) := fun a u b => by
    simp only [← mulVec_mulVec, a1, h'.hom s' (s'.sub _ (a2 a u))]
  have f2 : ∀ a, e *ᵥ (e * A) *ᵥ a = (e * A) *ᵥ a := fun a => by rw [← mulVec_mulVec, h'.aux_sym_2758]
  generalize e * A = f at a3 d f1 f2
  obtain ⟨v, v0⟩ : ∃ v, f *ᵥ P *ᵥ v ≠ 0 := not_forall.1 fun z => d (ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, z, zero_mulVec])
  have aux_sym_2616 : ∀ b, P *ᵥ b = b → f *ᵥ b = 0 → b = 0 := fun b u w => by_contra fun z => v0 (h.min (LinearMap.ker f.mulVecLin)
    (fun a u b (w : f *ᵥ b = 0) _ => (f1 a u b).trans (by rw [w, aux_sym_1028, mulVec_zero])) b w u z v)
  have aux_sym_9157 : ∀ w, ∃ b, f *ᵥ P *ᵥ b = e *ᵥ w := h'.min (LinearMap.range (f.mulVecLin.comp P.mulVecLin)) (fun a u _ ⟨b, w⟩ t =>
    (a3 a).elim fun c o => ⟨aux_sym_1028 L c b, show f *ᵥ P *ᵥ _ = _ by
      rw [h.aux_lem_290 s (s.sub c o.1), f1 c o.1, o.2, h'.aux_sym_47 s' (s'.sub a u) t, ← w]; rfl⟩) _ ⟨v, rfl⟩ (f2 _) v0
  obtain ⟨g, g1, g2, aux_sym_8244⟩ : ∃ g : aux_sym_9930 n n' ℂ, g * e = g ∧ P * g = g ∧ f * g = e := by
    choose r hr using fun i => aux_sym_9157 (Pi.single i 1)
    refine ⟨P * (of r)ᵀ * e, by rw [Matrix.mul_assoc, h'.id], by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.id], ?_⟩
    rw [← Matrix.mul_assoc, show f * (P * (of r)ᵀ) = e from ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one]; exact hr i, h'.id]
  have aux_sym_10718 : g * (f * P) = P := ext_iff_mulVec.2 fun w => sub_eq_zero.1 (aux_sym_2616 _ (by
    rw [mulVec_sub, h.aux_sym_2758, mulVec_mulVec, ← Matrix.mul_assoc, g2]) (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, aux_sym_8244, ← mulVec_mulVec, ← mulVec_mulVec, f2, sub_self]))
  have t1 : ∀ a b, aux_decl_12 L ((P * κ * (fᵀ * aux_sym_9261 L' ℂ * f)) *ᵥ b) a = aux_decl_12 L' (f *ᵥ b) (f *ᵥ P *ᵥ a) := fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.aux_sym_6198, aux_decl_12, aux_eq_lem_3627, mulVec_mulVec _ (aux_sym_9261 L ℂ), k, one_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_3627]
  obtain ⟨z, t2⟩ := h.aux_sym_9457 (P * κ * (fᵀ * aux_sym_9261 L' ℂ * f)) fun b u => ⟨by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, h.id], fun a w => s.ext fun c => by
      rw [t1, f1 a w, aux_decl_12, aux_decl_12, aux_eq_lem_8861, aux_eq_lem_8861, ← aux_decl_12, ← aux_decl_12, t1, ← aux_sym_1028, ← aux_sym_1028, h.aux_lem_290 s (s.sub a w), f1 a w]⟩
  have aux_sym_9222 : ∀ a b, aux_decl_12 L' (f *ᵥ P *ᵥ b) (f *ᵥ P *ᵥ a) = z * aux_decl_12 L (P *ᵥ b) a := fun a b => by
    rw [← t1, mulVec_mulVec, t2, smul_mulVec, aux_decl_12, smul_dotProduct, smul_eq_mul]
  have aux_sym_8421 : aux_sym_9261 L' ℂ * (f * P) = z • (gᵀ * aux_sym_9261 L ℂ) := Matrix.ext fun i j => by
    have := aux_sym_9222 (Pi.single j 1) (g *ᵥ Pi.single i 1)
    rw [mulVec_mulVec _ P, g2, mulVec_mulVec _ f, aux_sym_8244, h'.aux_sym_6198, f2, aux_decl_12, aux_decl_12, ← vecMul_transpose g, ← dotProduct_mulVec] at this
    simp only [mulVec_mulVec] at this
    simp only [single_dotProduct, one_mul, mulVec_single_one] at this
    exact this
  obtain ⟨x, a, b, x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929, aux_sym_3541⟩ := h.aux_decl_94 s
  obtain ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ := aux_sym_9805 aux_sym_9616 aux_sym_647 aux_sym_3929 aux_sym_3541
  obtain ⟨m', -, -, aux_sym_3185⟩ := aux_sym_9805 (L := L') (x := f *ᵥ x) (b := f *ᵥ b) (mt (aux_sym_2616 a aux_sym_9368) aux_sym_9616) (by rw [← f1 a (aux_sym_9368 ▸ h.le a), aux_sym_647])
    (by rw [← f1 x (x1 ▸ h.le x), aux_sym_3929, mulVec_add]) (by rw [← f1 x (x1 ▸ h.le x), aux_sym_3541, mulVec_neg, mulVec_add])
  refine ⟨fun a u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (h'.aux_eq_zero_lem_871 s' (f2 _) fun w t => (aux_sym_9157 w).elim fun c o => ?_)),
    g, g1, g2, aux_sym_10718, m, m', m1, aux_sym_1112, ?_⟩
  · rw [← t, ← o, ← f1 _ (h.le c), aux_sym_1028, aux_eq_lem_10312, aux_sym_6328, sub_mulVec, ← aux_sym_1028, h.aux_sym_47 s (s.sub a u) (h.aux_sym_2758 c), sub_self, neg_zero, mulVec_zero]
  · have := aux_sym_9222 x x
    rw [x1, aux_sym_9946, aux_sym_3185, mul_comm] at this
    rw [this, mul_smul, ← Matrix.mul_smul (g * κ'), ← aux_sym_8421, Matrix.mul_assoc g, ← Matrix.mul_assoc κ', k', Matrix.one_mul, aux_sym_10718]

variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ}
theorem aux_eq_lem_11993 {a b c : ℕ} (A : aux_sym_9930 a b ℚ) (B : aux_sym_9930 b c ℚ) : aux_sym_9701 (A * B) = aux_sym_9701 A * aux_sym_9701 B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem complex_eq_lem_42 (D : AuxStruct54) : aux_sym_9261 D.L ℂ * aux_sym_9701 (aux_sym_9261 D.L ℚ)⁻¹ = 1 := by
  rw [show aux_sym_9261 D.L ℂ = aux_sym_9701 (aux_sym_9261 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← aux_eq_lem_11993,
    mul_nonsing_inv _ (det_ne_zero_lem_7 D.mem).isUnit]
  exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem eq_of_complex_lem_866 {m : ℕ} {A B : aux_sym_9930 m D.n ℂ} (h : ∀ a ∈ U, A *ᵥ aux_sym_5937 D.n a = B *ᵥ aux_sym_5937 D.n a) : ∀ a ∈ aux_sym_13 U, A *ᵥ a = B *ᵥ a :=
  (aux_lem_4604 (S := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem aux_lem_23574 (o : D.aux_sym_5787 U y) (s : aux_sym_5784 D.L (aux_sym_13 U)) {B : ℕ} (b : 0 < B) (h : ∀ P, aux_sym_6941 D.L (aux_sym_13 U) P → aux_sym_4528 B P) :
    ∃ N ≤ B ^ D.n, D.AuxNs313 U N := by
  obtain ⟨T, t0, t1, t2⟩ := s.aux_decl_456
  obtain ⟨N, n1, aux_sym_6544, aux_sym_1186⟩ := sum_mem_of_complex_finset_lem_24 (f := id) (fun P u => h P ((t1 P).1 u)) b t0
  refine ⟨N, aux_sym_6544, n1, fun a => ?_⟩
  obtain ⟨v, v1, v2⟩ := eq_zero_of_submodule_lem_9 U (fun _ => aux_sym_122.aux_sym_5360 o) (aux_sym_7755 a)
  have e1 : ∀ x ∈ aux_sym_13 U, aux_decl_12 D.L (aux_sym_5937 D.n (aux_sym_7755 a - v)) x = 0 := fun x u => (toBilin'_apply' _ _ _).symm.trans
    ((aux_lem_4604 (S := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℂ) _))).2 (fun c w => (toBilin'_apply' _ _ _).trans (by
      simpa [aux_sym_5937, aux_sym_9261, mulVec, dotProduct] using congrArg (Rat.cast (K := ℂ)) (v2 c w))) u)
  have e2 : (∑ P ∈ T, id P) *ᵥ aux_sym_5937 D.n (aux_sym_7755 a) = aux_sym_5937 D.n v := by
    rw [sum_mulVec, ← t2 _ (aux_lem_15541 v1)]
    exact Finset.sum_congr rfl fun P u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.aux_sym_115 fun x => (((t1 P).1 u).aux_sym_6198 _ _).trans
      (map_sub (aux_sym_5937 D.n) _ _ ▸ e1 _ (((t1 P).1 u).le x))))
  have aux_sym_7858 : ∀ i, ∃ z : ℤ, (z : ℚ) = N * v i := fun i => IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) (algebraMap ℚ ℂ).injective).1
      (show IsIntegral ℤ (algebraMap ℚ ℂ (N * v i)) by
      rw [map_mul, map_natCast, show algebraMap ℚ ℂ (v i) = _ from (congrFun e2 i).symm, mulVec, dotProduct, Finset.mul_sum]
      exact IsIntegral.sum _ fun j _ => mul_assoc (N : ℂ) _ _ ▸ (aux_sym_1186 i j).mul ((congrArg _ (Rat.cast_intCast (α := ℂ) (a j))).mpr
        (aux_lem_27147 (a j)))))
  choose z hz using aux_sym_7858
  have aux_sym_755 : aux_sym_7755 z = (N : ℚ) • v := funext hz
  exact ⟨z, aux_sym_755 ▸ U.smul_mem _ v1, fun x u => by rw [aux_sym_755, ← smul_sub, smul_dotProduct, v2 x u, smul_zero]⟩

end aux_sym_6671.aux_sym_2639.R
