import Proofs.MatrixLinear.WMatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.W
open Matrix Module PureShimura.L
open Lie (Sub)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K F : Type} [Field K] [Field F] [CharZero K] {O : ValuationSubring K} {J : IsPolynomialRingsEqPred490 n ℝ}

variable (L) in
abbrev combinatorics_graph_eq_lem_5482 (v : IsPolynomialRingsEqPred490 n K) : CoreArithmeticNs3798 n K := LinearMap.ker ((dotProductBilin K K).flip (matrix_linear_mem_lem_2370 L K *ᵥ v))
theorem matrix_linear_eq_zero_lem_506 (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {v : IsPolynomialRingsEqPred490 n K} (h : ⊤ ≤ combinatorics_graph_eq_lem_5482 L v) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 matrix_eq_zero_lem_168) (funext fun i => (single_one_dotProduct i _).symm.trans (h trivial))
omit [CharZero K] in
theorem matrix_linear_eq_lem_2948 (x y : IsPolynomialRingsEqPred490 n K) : x ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = y ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ x := by rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, trace_mul_comm]

theorem matrix_linear_eq_lem_11516 (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) {U : CoreArithmeticNs3798 n K} (s : Sub L U) (u : ∀ x ∈ U, IsNilpotent (ad L K x)) {A : Set (IsPolynomialRingsEqPred490 n K)}
    (hA : ∀ z ∈ A, ∀ x ∈ U, ad L K z *ᵥ x ∈ U) (f : ∀ h (N : CoreArithmeticNs3798 n K), (∀ z ∈ A, ∀ w ∈ (K ∙ h) ⊔ N, ad L K z *ᵥ w ∈ N) →
      ∃ h', h - h' ∈ N ∧ ∀ x ∈ U, ad L K h' *ᵥ x = 0) : U ≤ ⊥ := by
  obtain ⟨N, ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩, IsMatrixLinearLePred76⟩ := (wellFounded_gt (α := CoreArithmeticNs3798 n K)).has_min {N | U ≤ N ∧ Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z ∈ A, ∀ x ∈ N, ad L K z *ᵥ x ∈ N} ⟨U, le_rfl, s, u, hA⟩
  obtain ⟨m, e⟩ := matrix_linear_exists_of_submodule_lem_30 polynomial_rings_not_lem_24 convexMeasureDef_106
  obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := submodule_iff_lem_82 (K := K) matrix_eq_zero_lem_168
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := submodule_iff_lem_80 L N
  have l1 : N ≤ Q := fun x a => (core_arithmetic_exists_lem_182 x).2 (polynomial_rings_not_lem_24 x a)
  have sqrtNormIntegralDef : N ≤ o Q := fun x a => (matrix_linear_le_lem_2040 _ x).2 fun z b => (matrix_linear_eq_lem_12614 _ _).trans (matrix_linear_eq_zero_of_submodule_lem_50 (fun k => (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact matrix_linear_mem_lem_1502 ((core_arithmetic_exists_lem_182 z).1 b) (fun _ _ => Submodule.mem_top) _ _ (tac_step_2 k x a v c))
  have core_arithmetic_le_lem_1308 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (matrix_linear_le_lem_2040 _ _).2 fun w c =>
    neg_eq_zero.1 ((matrix_eq_lem_1636 z w x).symm.trans ((matrix_linear_le_lem_2040 _ x).1 b _ (witt_subspace_eq_lem_336 z a w c)))
  have core_arithmetic_le_lem_2090 : Q ⊓ o Q = N := ((le_inf l1 sqrtNormIntegralDef).eq_of_not_lt (IsMatrixLinearLePred76 _ ⟨n1.trans (le_inf l1 sqrtNormIntegralDef), fun x a z b =>
    ⟨witt_subspace_eq_lem_336 x a.1 z b.1, core_arithmetic_le_lem_1308 x a.1 z b.2⟩, fun x a => matrix_linear_prop_lem_1802 matrix_eq_zero_lem_168 ((core_arithmetic_exists_lem_182 x).1 a.1) fun w c => (matrix_linear_le_lem_2040 _ x).1 a.2 w ((core_arithmetic_exists_lem_182 w).2 c),
    fun z a x b => ⟨witt_subspace_eq_lem_336 z ((core_arithmetic_exists_lem_182 z).2 (polynomial_rings_le_lem_1608 z a)) x b.1, core_arithmetic_le_lem_1308 z ((core_arithmetic_exists_lem_182 z).2 (polynomial_rings_le_lem_1608 z a)) x b.2⟩⟩)).symm
  have core_arithmetic_le_lem_6338 : ∀ k, (IsSubmoduleAbsSubmoduleExistsPred2 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => core_arithmetic_le_lem_2090.le ⟨(core_arithmetic_exists_lem_182 v).2 fun x b => matrix_eq_lem_1910 v x ▸ neg_mem (c (tac_step_2 k x b v a)),
        mono_eq_lem_20 (fun x b => core_arithmetic_le_lem_1308 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := matrix_linear_eq_lem_1496 matrix_eq_zero_lem_168 (e N) (fun x a z b => (matrix_linear_le_lem_2040 _ z).1 (sqrtNormIntegralDef b) x (l1 a)) fun z c =>
    (core_arithmetic_exists_lem_182 z).1 ((polynomial_rings_le_lem_1078 Q).le ((matrix_linear_le_lem_2040 _ z).2 fun x a => c x (core_arithmetic_le_lem_6338 m ((e _).trans_le bot_le) a)))
  have matrix_linear_eq_lem_5210 : ∀ {i j : K} {y}, i + j ≠ 0 → ad L K h *ᵥ y = j • y → End.eigenspace (ad L K h).mulVecLin i ≤ combinatorics_graph_eq_lem_5482 L y :=
    fun {i j y} d b x a => by
      have := matrix_eq_lem_1636 (L := L) h x y
      rw [b, show ad L K h *ᵥ x = _ from End.mem_eigenspace_iff.1 a, mulVec_smul, dotProduct_smul, smul_dotProduct,
        eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero_iff_right d] at this
      exact this
  have up : ∀ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k ≤ N := fun k p => h2 ▸ le_iSup₂_of_le k p le_rfl
  have hN : N ≤ N.comap (ad L K h).mulVecLin := h2.trans_le (iSup₂_le fun k p x a =>
    (congrArg (· ∈ N) (End.mem_eigenspace_iff.1 a)).mpr (N.smul_mem _ (up k p a)))
  have hQ : Q ≤ N.comap (ad L K h).mulVecLin := (Q.eq_iSup_inf_genEigenspace (f := (ad L K h).mulVecLin) 1
    (witt_subspace_eq_lem_336 h ((core_arithmetic_exists_lem_182 h).2 hN)) (top_le_iff.1 (h1.ge.trans (iSup_le fun k => le_iSup_of_le (k : K) le_rfl)))).trans_le
      (iSup_le fun μ x a => by
        have b := End.mem_eigenspace_iff.1 a.2
        refine (congrArg (· ∈ N) b).mpr (by_contra fun d => d (matrix_linear_eq_zero_lem_506 matrix_eq_zero_lem_168 (v := x) (h1.ge.trans (iSup_le fun k => ?_)) ▸ by simp))
        obtain p | p := lt_or_ge 0 k
        · exact fun y c => (matrix_linear_eq_lem_2948 y x).trans ((matrix_linear_le_lem_2040 _ y).1 (sqrtNormIntegralDef (up k p c)) x a.1)
        refine matrix_linear_eq_lem_5210 (fun z => d ?_) b
        obtain rfl := neg_eq_of_add_eq_zero_right z
        exact p.eq_or_lt.elim (by simp [·]) fun p => N.smul_mem _ (up (-k) (neg_pos.2 p) (Int.cast_neg (R := K) k ▸ a.2)))
  have inj : ∀ x ∈ N, ad L K h *ᵥ x = 0 → x = 0 := fun x a b => matrix_linear_eq_zero_lem_506 matrix_eq_zero_lem_168 (h1.ge.trans (iSup_le fun k =>
    (eq_or_ne k 0).elim (fun z y c => (matrix_linear_eq_lem_2948 y x).trans (h2.trans_le (iSup₂_le fun j p => matrix_linear_eq_lem_5210 (by simpa [z] using p.ne')
      (End.mem_eigenspace_iff.1 c)) a)) fun z => matrix_linear_eq_lem_5210 (j := 0) (by simpa using z) (b.trans (zero_smul K x).symm)))
  obtain ⟨h', a, b⟩ := f h N fun z a => show _ ≤ N.comap (ad L K z).mulVecLin from sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((congrArg (· ∈ N) (matrix_eq_lem_1910 z h)).mpr (neg_mem (hQ ((core_arithmetic_exists_lem_182 z).2 (polynomial_rings_le_lem_1608 z a))))))
      (polynomial_rings_le_lem_1608 z a)
  refine fun x p => e N ▸ m.rec (n1 p) fun k ih => ?_
  have le := mono_eq_lem_20 polynomial_rings_not_lem_24 (k + 1).zero_le
  obtain ⟨y, t⟩ := LinearMap.surjective_of_injective (f := (ad L K h).mulVecLin.restrict (matrix_linear_mem_lem_1502 hN hN (k + 1)))
    ((injective_iff_map_eq_zero _).2 fun y t => Subtype.ext (inj _ (le y.2) (congrArg Subtype.val t))) ⟨_, tac_step_2 k _ a x ih⟩
  refine sub_eq_zero.1 (inj _ (sub_mem (le y.2) (n1 p)) ?_) ▸ y.2
  rw [mulVec_sub, show ad L K h *ᵥ y.1 = _ from congrArg Subtype.val t]
  simp [matrix_linear_eq_lem_7996, sub_mulVec, b x p]

variable [CharZero F] {φ : O →+* F} {hs : Function.Surjective φ} (hQ : ∀ q : ℚ, (q : K) ∈ O) {Z S U : CoreArithmeticNs3798 n K}
  (s : Sub L S) (h : MatrixLinearNs2734 L (zmodZmodDef φ hs S)) (it : Z ≤ Submodule.span K {z ∈ Z | ArtinGaloisNs846 O z ∧ ∃ c, MatrixLinearNs2588 c (ad L K z)})
include hQ s h it
theorem IsIntegralExistsPred (submoduleDef_248 : ∀ a ∈ Z, ConvexMeasureCellNs6 L a (Z ⊔ S)) {P Q : CoreArithmeticNs3798 n F} (l : Q ≤ P)
    (p : ∀ x ∈ (zmodZmodDef φ hs Z ∪ zmodZmodDef φ hs S : Set _), ∀ w ∈ P, ad L F x *ᵥ w ∈ Q) {m} (a : m ∈ P) :
    ∃ c : IsPolynomialRingsEqPred490 n O, m - φ ∘ c ∈ Q ∧ ConvexMeasureCellNs6 L (O.subtype ∘ c) (Z ⊔ S) := by
  obtain ⟨T, ⟨t1, t2, c, g⟩, IsMatrixLinearLePred76⟩ := (wellFounded_gt (α := CoreArithmeticNs3798 n K)).has_min {T | S ≤ T ∧ T ≤ Z ⊔ S ∧ ∃ c : IsPolynomialRingsEqPred490 n O,
      m - φ ∘ c ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ c) = 0} ⟨S, le_rfl, le_sup_right, by
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := h.matrix_linear_exists_lem_988 l (fun x a => p x (.inr a)) a
    obtain ⟨c, rfl, e⟩ := lift s h matrix_linear_mem_lem_1776
    exact ⟨c, matrix_linear_ne_zero_lem_38, e⟩⟩
  refine ⟨c, g.1, fun b q => (matrix_eq_lem_1910 _ b).trans (neg_eq_zero.2 (g.2 b (sup_le (it.trans (Submodule.span_le.2
    fun z ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, k, matrix_linear_mem_lem_616⟩ => ?_)) t1 q)))⟩
  obtain ⟨b, rfl⟩ : ∃ b : IsPolynomialRingsEqPred490 n O, z = O.subtype ∘ b := ⟨fun i => ⟨_, matrix_linear_ne_zero_lem_38 i⟩, rfl⟩
  have key : ∀ t : Finset ℤ, 0 ∉ t → ∃ d : IsPolynomialRingsEqPred490 n O, (m - φ ∘ d ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ d) = 0) ∧ ∃ u : K,
      O.subtype ∘ d = u • Polynomial.aeval (ad L K (O.subtype ∘ b)) (∏ i ∈ t, (Polynomial.X - Polynomial.C i)) *ᵥ
        (O.subtype ∘ c) := Finset.induction (fun _ => ⟨c, g, 1, by simp⟩) fun i t core_arithmetic_eq_lem_18448 ih i0 => by
    obtain ⟨d, ⟨d1, d2⟩, u, e⟩ := ih (mt Finset.mem_insert_of_mem i0)
    have r : O.subtype ∘ (d - (⟨_, hQ (i : ℚ)⁻¹⟩ : O) • ad L O b *ᵥ d) =
        O.subtype ∘ d - (i : K)⁻¹ • ad L K (O.subtype ∘ b) *ᵥ (O.subtype ∘ d) := by
      rw [← matrix_linear_eq_lem_8840]; ext; simp
    refine ⟨_, ⟨?_, fun x a => ?_⟩, -(i : K)⁻¹ * u, r.trans ?_⟩
    · convert add_mem d1 (Q.smul_mem (φ ⟨_, hQ (i : ℚ)⁻¹⟩) (p _ (.inl ⟨b, matrix_linear_mem_lem_1776, rfl⟩) (φ ∘ d) (by simpa using sub_mem a (l d1))))
        using 1
      rw [← matrix_linear_eq_lem_8840]; ext; simp [sub_add]
    · rw [r, mulVec_sub, mulVec_smul, matrix_linear_eq_lem_128, d2 x a, matrix_eq_lem_1910 x, show ad L K _ *ᵥ x = 0 from submoduleDef_248 _ matrix_linear_mem_lem_1776 x (t2 a)]
      simp [sum_eq_zero_lem_176]
    · rw [Finset.prod_insert core_arithmetic_eq_lem_18448, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← mulVec_mulVec, mul_smul,
        ← mulVec_smul _ u, ← e, sub_mulVec, eq_intCast, intCast_mulVec, neg_smul, smul_sub, neg_sub,
        inv_smul_smul₀ (Int.cast_ne_zero.2 fun z => i0 (z ▸ Finset.mem_insert_self i t))]
  obtain ⟨d, g', u, e⟩ := key _ ((Finset.Icc (-k : ℤ) k).notMem_erase 0)
  refine (le_sup_left.eq_of_not_lt (IsMatrixLinearLePred76 (T ⊔ K ∙ _) ⟨le_sup_of_le_left t1, sup_le t2 ((Submodule.span_singleton_le_iff_mem
    _ _).2 (Submodule.mem_sup_left matrix_linear_mem_lem_1776)), d, g'.1, show _ ≤ LinearMap.ker ((mulVecBilin K K).flip _ ∘ₗ matrixDef_478 L K) from sup_le
      g'.2 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  rw [MatrixLinearNs2588, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul, map_zero, sub_zero, Polynomial.aeval_X] at matrix_linear_mem_lem_616
  change ad L K _ *ᵥ _ = 0
  rw [e, mulVec_smul, mulVec_mulVec, matrix_linear_mem_lem_616, zero_mulVec, smul_zero]

theorem IsMatrixLinearPropPred (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (hU : MatrixLinearNs2734 L U) (l : S ≤ U) (submoduleDef_248 : ∀ a ∈ Z, ConvexMeasureCellNs6 L a (Z ⊔ U))
    (fx : ∀ a, ConvexMeasureCellNs6 L a (Z ⊔ S) → ConvexMeasureCellNs6 L a U) : CoreArithmeticNs466 L O 1 U := matrix_linear_eq_lem_9044 (φ := φ) (hs := hs) fun x m a => by
  obtain ⟨o, matrix_linear_le_lem_2040, -⟩ := submodule_iff_lem_82 (K := F) matrix_eq_zero_lem_168
  have u := matrix_linear_mem_lem_2040 (φ := φ) (hs := hs) hU.1
  have le : zmodZmodDef φ hs S ≤ zmodZmodDef φ hs U := fun _ a => a.imp fun _ b => ⟨l b.1, b.2⟩
  have z : ∀ a ∈ zmodZmodDef φ hs Z, ∀ b ∈ zmodZmodDef φ hs U, ad L F a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact core_arithmetic_eq_zero_lem_196 (submoduleDef_248 _ p _ (Submodule.mem_sup_right q))
  have v := @IsIntegralExistsPred _ _ _ _ _ _ _ _ _ _ _ hQ _ _ s h it fun a p b q => submoduleDef_248 a p b (sup_le_sup_left l Z q)
  have r : ∀ a ∈ zmodZmodDef φ hs U, ∀ b ∈ zmodZmodDef φ hs U ⊓ o (zmodZmodDef φ hs U), ad L F a *ᵥ b ∈ zmodZmodDef φ hs U ⊓ o (zmodZmodDef φ hs U) :=
    fun a p b q => ⟨u a p b q.1, (matrix_linear_le_lem_2040 _ _).2 fun w c =>
      neg_eq_zero.1 ((matrix_eq_lem_1636 a w b).symm.trans ((matrix_linear_le_lem_2040 _ b).1 q.2 _ (u a p w c)))⟩
  have r1 := fun a p => (tac_step_18.2 r (x := a) p).1
  have r2 := fun a p => matrix_linear_mem_lem_1502 (u a p) (r a p) 1
  have c := tac_step_18.1 (matrix_linear_eq_lem_11516 matrix_eq_zero_lem_168 (fun a p => r2 a (r1 a p)) (fun a p => matrix_linear_prop_lem_1802 matrix_eq_zero_lem_168 (u a (r1 a p)) fun w t =>
    (matrix_linear_eq_lem_2948 _ _).trans ((tac_step_18 (V := zmodZmodDef φ hs U ⊓ o (zmodZmodDef φ hs U)) (Q := combinatorics_graph_eq_lem_5482 L w)).2 (fun a p b q => (matrix_eq_lem_1636 a b w).trans (neg_eq_zero.2 ((matrix_linear_eq_lem_2948 _ _).trans
      ((matrix_linear_le_lem_2040 _ b).1 q.2 _ (matrix_eq_lem_1910 a w ▸ neg_mem (t a p)))))) p)) (A := zmodZmodDef φ hs Z ∪ zmodZmodDef φ hs S)
    (fun a p b q => p.elim (fun p => z a p b (r1 b q) ▸ zero_mem _) fun p => r2 a (le p) b q) fun g N p => by
      obtain ⟨c, c1, c2⟩ := v le_sup_right p (Submodule.mem_sup_left (Submodule.mem_span_singleton_self g))
      exact ⟨_, c1, fun y q => (r1 y q).elim fun b t => t.2 ▸ core_arithmetic_eq_zero_lem_196 (fx _ c2 _ t.1)⟩)
  refine matrix_linear_eq_zero_lem_506 matrix_eq_zero_lem_168 fun y _ => ?_
  obtain ⟨d, d1, d2⟩ := v (Q := combinatorics_graph_eq_lem_5482 L x) le_top (fun b p w _ => (matrix_eq_lem_1636 b w x).trans (by
    rw [p.elim (z b · x m) fun p => c b (le p) x ⟨m, (matrix_linear_le_lem_2040 _ x).2 fun w t => (matrix_linear_eq_lem_2948 _ _).trans (a w t)⟩, mulVec_zero,
      dotProduct_zero, neg_zero])) (m := y) trivial
  obtain ⟨x, m, rfl⟩ := m
  have k : x ⬝ᵥ matrix_linear_mem_lem_2370 L O *ᵥ d = 0 := Subtype.ext ((ideal_matrix_prime_exists_lem O.subtype x d).trans (hU.abs_eq_lem_542 (Q := combinatorics_graph_eq_lem_5482 L (O.subtype ∘ d))
    (fun a p b _ => (matrix_eq_lem_1636 a b _).trans (by
      rw [matrix_eq_lem_1910 a, show ad L K _ *ᵥ a = 0 from fx _ d2 a p, neg_zero, mulVec_zero, dotProduct_zero, neg_zero])) m :))
  exact (Submodule.sub_mem_iff_left _ (show φ ∘ d ∈ combinatorics_graph_eq_lem_5482 L (φ ∘ x) from (matrix_linear_eq_lem_2948 _ _).trans
    ((ideal_matrix_prime_exists_lem φ x d).symm.trans (k ▸ map_zero φ)))).1 d1

end PureShimura.BinaryPolynomial.W
