import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs170
open Matrix Finset
abbrev M (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
variable {m : ℕ}
def matrixDef_730 : M m ℚ →ₐ[ℚ] M m ℝ := (Algebra.ofId ℚ ℝ).mapMatrix
def matrixMatrixDef_34 : M m ℤ →+* M m ℝ := (Int.castRingHom ℝ).mapMatrix
theorem matrix_inj_eq_lem_40 : Function.Injective (matrixDef_730 (m := m)) := Matrix.map_injective (f := algebraMap ℚ ℝ) Rat.cast_injective
theorem submodule_mem_lem_234 (A : M m ℚ) : matrixDef_730 Aᵀ = (matrixDef_730 A)ᵀ := rfl

theorem artin_galois_exists_lem_598 {κ : Type} [Fintype κ] {W : Submodule ℝ (κ → ℝ)} {x : κ → ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, (fun i => (φ (x i) : ℝ)) ∈ W) :
    x ∈ W := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  rw [show x = ∑ j ∈ univ.biUnion fun i => (b.repr (x i)).support, b j • fun i => (b.coord j (x i) : ℝ) from funext fun i => by
    rw [Finset.sum_apply, ← sum_subset (subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (mem_univ i)) fun j _ n => by
      simp [Finsupp.notMem_support_iff.1 n]]
    exact (b.linearCombination_repr (x i)).symm.trans (sum_congr rfl fun j _ => by simp [Rat.smul_def, mul_comm])]
  exact sum_mem fun j _ => W.smul_mem _ (h _)
theorem matrix_linear_mem_of_submodule_lem_230 {W : Submodule ℝ (M m ℝ)} {S : Set (M m ℚ × M m ℚ)} (h : ∀ c, (∀ s ∈ S, c * s.1 = s.2 * c) → matrixDef_730 c ∈ W) {x : M m ℝ}
    (a : ∀ s ∈ S, x * matrixDef_730 s.1 = matrixDef_730 s.2 * x) : x ∈ W :=
  artin_galois_exists_lem_598 (W := W.comap (LinearEquiv.curry ℝ ℝ _ _).toLinearMap) (x := fun i : Fin m × Fin m => x i.1 i.2) fun φ =>
    h (x.map φ) fun s u => Matrix.ext fun i j => by
      simpa [mul_apply, matrixDef_730, mul_comm _ ((s.1 _ _ : ℚ) : ℝ), ← Rat.smul_def, mul_comm (s.1 _ _)] using
        congrArg φ (congrFun₂ (a s u) i j)

section
variable {S : Set (M m ℚ)} {ψ a : M m ℚ} {w : M m ℝ} (sk : ∀ s ∈ S, sᵀ * ψ + ψ * s = 0) (al : ψᵀ = -ψ)
  (hw : w ∈ Algebra.adjoin ℝ (matrixDef_730 '' S)) (pos : (matrixDef_730 ψ * w).PosDef) (ir : Irreducible (minpoly ℚ a))
  (convex_measure_eq_lem_564 : ∀ c, (∀ s ∈ S, c * s = s * c) → c ∈ Algebra.adjoin ℚ {a})
include ir in
theorem polynomialRingsDef_528 {c : M m ℚ} (h : c ∈ Algebra.adjoin ℚ {a}) (n : c ≠ 0) : IsUnit c := by
  obtain ⟨p, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ a ▸ h
  obtain ⟨u, v, e⟩ := ir.coprime_iff_not_dvd.2 (mt minpoly.dvd_iff.1 n)
  exact .of_mul_eq_one_right (Polynomial.aeval a v) (by simpa using congrArg (Polynomial.aeval a) e)
include sk al hw pos ir convex_measure_eq_lem_564
theorem poly_deriv_ne_zero_lem (W : Submodule ℚ (Fin m → ℚ)) (h : ∀ s ∈ S, ∀ v ∈ W, s *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have c : IsCompl W ((toBilin' ψ).orthogonal W) := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y e => by
    rwa [toBilin'_apply', dotProduct_mulVec, ← mulVec_transpose, al, neg_mulVec, neg_dotProduct, dotProduct_comm, neg_eq_zero,
      ← toBilin'_apply'] at e).2 (Submodule.disjoint_def.2 fun v a b => by_contra fun n => by
      let matrix_linear_prop_of_prime_lem_26 := fun (u : Fin m → ℚ) i => (u i : ℝ)
      let V := Submodule.span ℝ (matrix_linear_prop_of_prime_lem_26 '' W)
      have k : ∀ u ∈ V, w *ᵥ u ∈ V := by
        refine Algebra.adjoin_induction (p := fun w _ => ∀ u ∈ V, w *ᵥ u ∈ V) ?_ (fun t u m => ?_) (fun x y _ _ p q u m =>
          add_mulVec x y u ▸ add_mem (p u m) (q u m)) (fun x y _ _ p q u m => mulVec_mulVec u x y ▸ p _ (q u m)) hw
        · rintro _ ⟨s, m, rfl⟩
          exact Submodule.span_le (p := V.comap (matrixDef_730 s).mulVecLin).2 (Set.forall_mem_image.2 fun u t => Submodule.subset_span
            ⟨_, h s m u t, funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, matrixDef_730, mulVec, dotProduct]⟩)
        · simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec] using V.smul_mem t m
      have z := Submodule.span_le (p := LinearMap.ker ((toBilin' (matrixDef_730 ψ)).flip (matrix_linear_prop_of_prime_lem_26 v))).2 (Set.forall_mem_image.2 fun u t => by
        simpa [matrix_linear_prop_of_prime_lem_26, matrixDef_730, mulVec, dotProduct, toBilin'_apply'] using congrArg ((↑) : ℚ → ℝ) ((toBilin'_apply' _ _ _).symm.trans (b u t)))
        (k _ (Submodule.subset_span ⟨v, a, rfl⟩))
      refine (pos.dotProduct_mulVec_pos (x := matrix_linear_prop_of_prime_lem_26 v) fun e => n (funext fun i => by simpa [matrix_linear_prop_of_prime_lem_26] using congrFun e i)).ne' ?_
      rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← submodule_mem_lem_234, al, map_neg, neg_mulVec, neg_dotProduct,
        dotProduct_comm, neg_eq_zero]
      exact (toBilin'_apply' _ _ _).symm.trans z)
  have h' : ∀ s ∈ S, ∀ v ∈ (toBilin' ψ).orthogonal W, s *ᵥ v ∈ (toBilin' ψ).orthogonal W := fun s m v b u t => by
    have := (toBilin'_apply' _ _ _).symm.trans (b _ (h s m u t))
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right (sk s m), neg_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec,
      vecMul_transpose, this, neg_zero]
  have p := convex_measure_eq_lem_564 (LinearMap.toMatrix' (W.projection _ c)) fun s m => toLin'.injective (LinearMap.ext fun v => by
    obtain ⟨x, p, y, q, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := v)))
    simp [toLin'_mul, mulVec_add, Submodule.projection_apply_left c ⟨x, p⟩, Submodule.projection_apply_left c ⟨_, h s m x p⟩,
      (Submodule.projection_apply_eq_zero_iff c).2 q, (Submodule.projection_apply_eq_zero_iff c).2 (h' s m y q)])
  refine or_iff_not_imp_left.2 fun n => eq_top_iff.2 fun v _ => ?_
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.2 (polynomialRingsDef_528 ir p fun z => n (by
    rw [← Submodule.range_projection c, LinearMap.toMatrix'.map_eq_zero_iff.1 z, LinearMap.range_zero])) v
  simp
theorem matrix_linear_mem_lem_1512 {x : M m ℝ} (h : x * matrixDef_730 a = matrixDef_730 a * x) : x ∈ Algebra.adjoin ℝ (matrixDef_730 '' S) := by
  refine matrix_linear_mem_of_submodule_lem_230 (W := (Algebra.adjoin ℝ (matrixDef_730 '' S)).toSubmodule) (S := {(a, a)}) (fun c e => ?_) (by simpa using h)
  let R := Algebra.adjoin ℚ (toLinAlgEquiv' '' S)
  have submodule_iff_lem_122 := fun s (u : s ∈ S) => Algebra.subset_adjoin (R := ℚ) (Set.mem_image_of_mem toLinAlgEquiv' u)
  have : IsSemisimpleModule R (Fin m → ℚ) := (isSemisimpleModule_iff _ _).2 ⟨fun W =>
    (poly_deriv_ne_zero_lem sk al hw pos ir convex_measure_eq_lem_564 (W.restrictScalars ℚ) fun s u v => W.smul_mem ⟨_, submodule_iff_lem_122 s u⟩).elim
      (fun z => ⟨⊤, (Submodule.restrictScalars_eq_bot_iff _ _ _).1 z ▸ isCompl_bot_top⟩)
      fun z => ⟨⊥, (Submodule.restrictScalars_eq_top_iff _ _ _).1 z ▸ isCompl_top_bot⟩⟩
  obtain ⟨r, e⟩ := jacobson_density (R := R) (M := Fin m → ℚ) ⟨(toLin' c).toAddHom, fun f v => by
    simpa [← mulVec_mulVec] using congrArg (· *ᵥ v) (Algebra.commute_of_mem_adjoin_singleton_of_commute (convex_measure_eq_lem_564 (LinearMap.toMatrix'
      (f.restrictScalars ℚ)) fun s u => toLin'.injective (LinearMap.ext fun v => by
        simpa [toLin'_mul] using show f (s *ᵥ v) = s *ᵥ f v from f.map_smul ⟨_, submodule_iff_lem_122 s u⟩ v)) (e _ rfl)).eq⟩ (univ.image fun i => Pi.single i 1)
  rw [show c = toLinAlgEquiv'.symm r.1 from toLinAlgEquiv'.eq_symm_apply.2 ((Pi.basisFun ℚ _).ext fun i =>
    Pi.basisFun_apply ℚ _ i ▸ e _ (mem_image_of_mem _ (mem_univ i)))]
  exact Algebra.adjoin_le (S := (((Algebra.adjoin ℝ (matrixDef_730 '' S)).restrictScalars ℚ).comap matrixDef_730).comap toLinAlgEquiv'.symm.toAlgHom)
    (Set.forall_mem_image.2 fun s u => by simpa using Algebra.subset_adjoin (Set.mem_image_of_mem matrixDef_730 u)) r.2
end

theorem core_arithmetic_exists_lem_600 {P : M m ℝ} (m0 : 0 < m) (d : P.det ≠ 0) {t : ℝ} (t0 : 0 < t) (h : |P.det| ≤ t ^ m) :
    ∃ v : Fin m → ℤ, v ≠ 0 ∧ ∀ i, |(P *ᵥ fun j => (v j : ℝ)) i| ≤ t := by
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  let b := (Pi.basisFun ℝ (Fin m)).map (toLinearEquiv (Pi.basisFun ℝ _) P d.isUnit)
  have e : ∀ j, b j = Pᵀ j := fun j => funext fun i => by simp [b, toLin_eq_toLin']
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have : DiscreteTopology (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  obtain ⟨⟨x, u⟩, n, k⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b MeasureTheory.volume) (s := Metric.closedBall 0 t) (by simp) (convex_closedBall _ _)
    (isCompact_closedBall _ _) (by
      rw [ZSpan.volume_fundamentalDomain, Real.volume_pi_closedBall _ t0.le, show of ⇑b = Pᵀ from funext e, det_transpose,
        Module.finrank_fin_fun, Fintype.card_fin, mul_pow, mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow two_pos.le,
        ENNReal.ofReal_ofNat]
      gcongr)
  obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 u
  refine ⟨v, fun z => n (by simp [z]), fun i => ?_⟩
  simpa [e, mulVec, dotProduct, mul_comm] using (norm_le_pi_norm _ i).trans (mem_closedBall_zero_iff.1 k)

theorem finrank_submodule_matrix_exists_lem {A : M m ℝ} (h : A * A = A) : 0 ≤ A.trace ∧ (A.trace = 0 → A = 0) := by
  have := (LinearMap.IsIdempotentElem.isProj_range (toLin' A) (by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, h])).trace
  rw [trace_toLin'_eq] at this
  exact ⟨this ▸ Nat.cast_nonneg _, fun z => toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1
    (Submodule.finrank_eq_zero.1 (Nat.cast_eq_zero.1 (this.symm.trans z))))⟩
theorem matrix_linear_eq_of_submodule_lem_42 {Λ : Submodule ℤ (M m ℝ)} (int : ∀ x ∈ Λ, x ∈ Set.range matrixMatrixDef_34) (φ : M m ℝ →ₐ[ℝ] M m ℝ)
    (h : ∀ x ∈ Λ, ∃ y ∈ Λ, φ x = x + 3 • y) {e : M m ℝ} {N : ℕ} (MatrixLinearNs996 : 0 < N) (a : N • e ∈ Λ) (b : e * e = e)
    (c : ∀ k, Commute ((φ ^ k) e) e) : φ e = e := by
  have : IsAddTorsionFree (M m ℝ) := .of_isTorsionFree ℝ _
  have p : ∀ k, ∀ x ∈ Λ, ∃ y ∈ Λ, (φ ^ 3 ^ k) x = x + 3 • 3 ^ k • y := fun k => by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro x u
      obtain ⟨y, v, e1⟩ := ih x u
      obtain ⟨z, v', e2⟩ := ih y v
      obtain ⟨t, v'', matrix_linear_eq_lem_9940⟩ := ih z v'
      refine ⟨y + 3 • 3 ^ k • z + 3 • 3 ^ k • 3 ^ k • t, add_mem (add_mem v (nsmul_mem (nsmul_mem v' _) _))
        (nsmul_mem (nsmul_mem (nsmul_mem v'' _) _) _), ?_⟩
      simp only [pow_succ 3 k, pow_mul, pow_three, AlgHom.mul_apply, e1, e2, matrix_linear_eq_lem_9940, map_add, map_nsmul]
      module
  have q : ∀ k, (φ ^ 3 ^ k) (N • e) = N • e → φ (N • e) = N • e := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro u
      have g := p k
      simp only [pow_succ 3 k, pow_mul, pow_three, AlgHom.mul_apply] at u
      generalize φ ^ 3 ^ k = f at *
      have val_iff_lem_160 : ∀ j, ∀ y ∈ Λ, f (f y) + f y + y = 0 → ∃ z ∈ Λ, y = 3 ^ j • z := fun j => by
        induction j with
        | zero => exact fun y v _ => ⟨y, v, by simp⟩
        | succ j ih =>
          intro y v s
          obtain ⟨z, v', rfl⟩ := ih y v s
          obtain ⟨t, w, e1⟩ := g z v'
          obtain ⟨r, w', e2⟩ := g t w
          refine ⟨-(3 ^ k • t + 3 ^ k • 3 ^ k • r), by apply_rules [neg_mem, add_mem, nsmul_mem], smul_right_injective _ (three_ne_zero' ℝ) ?_⟩
          simp only [e1, e2, map_add, map_nsmul] at s
          linear_combination (norm := module) s
      obtain ⟨y, v, e1⟩ := g _ a
      obtain ⟨Y, rfl⟩ := int y v
      suffices Y = 0 by exact ih (by simpa [this] using e1)
      ext i j
      obtain ⟨z, v', e2⟩ := val_iff_lem_160 (Y i j).natAbs _ v (smul_right_injective _ (by positivity : (3 * 3 ^ k : ℝ) ≠ 0) (by
        generalize N • e = x at *
        simp only [e1, map_add, map_nsmul] at u
        linear_combination (norm := module) u))
      obtain ⟨Z, rfl⟩ := int z v'
      refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := 3 ^ (Y i j).natAbs) ⟨Z i j, ?_⟩ (by simpa using Nat.lt_pow_self (by norm_num))
      exact_mod_cast (by simpa [matrixMatrixDef_34] using congrFun₂ e2 i j : (Y i j : ℝ) = 3 ^ (Y i j).natAbs * Z i j)
  refine nsmul_right_injective MatrixLinearNs996.ne' ((map_nsmul φ _ _).symm.trans (q (N ^ 2 * m) ?_))
  obtain ⟨_, v, e1⟩ := p (N ^ 2 * m) _ a
  obtain ⟨Y, rfl⟩ := int _ v
  have b' := (map_mul (φ ^ 3 ^ (N ^ 2 * m)) e e).symm.trans (congrArg _ b)
  have c' := (c (3 ^ (N ^ 2 * m))).eq
  rw [map_nsmul] at e1 ⊢
  generalize (φ ^ 3 ^ (N ^ 2 * m)) e = f at *
  have wittMvpolyPolyDef_84 : (f - e) * (f - e) * (f - e) = f - e := by
    simp only [mul_sub, sub_mul, b, b', c', mul_assoc, ← mul_assoc e e]
    abel
  have core_arithmetic_le_lem_4728 := finrank_submodule_matrix_exists_lem (A := (f - e) * (f - e)) (by rw [← mul_assoc, wittMvpolyPolyDef_84])
  have core_arithmetic_le_lem_2850 := (finrank_submodule_matrix_exists_lem (A := 1 - (f - e) * (f - e)) (by rw [sub_mul 1, one_mul, mul_sub _ 1, mul_one, ← mul_assoc, wittMvpolyPolyDef_84, sub_self, sub_zero])).1
  have t : (N : ℝ) ^ 2 * ((f - e) * (f - e)).trace = (3 ^ (N ^ 2 * m) * (9 * 3 ^ (N ^ 2 * m) * (Y * Y).trace) : ℤ) := by
    have := congrArg (fun x => (x * x).trace) ((smul_sub N f e).trans (sub_eq_of_eq_add' e1))
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, ← map_mul] at this
    rw [show (matrixMatrixDef_34 (Y * Y)).trace = ((Y * Y).trace : ℤ) by simp [matrixMatrixDef_34, trace, mul_apply]] at this
    simp only [nsmul_eq_mul] at this
    push_cast at this ⊢
    linear_combination this
  rw [trace_sub, trace_one, Fintype.card_fin, sub_nonneg] at core_arithmetic_le_lem_2850
  rw [Int.eq_zero_of_dvd_of_nonneg_of_lt (m := 3 ^ (N ^ 2 * m) * _) (n := 3 ^ (N ^ 2 * m)) (by
    exact_mod_cast t ▸ mul_nonneg (sq_nonneg _) core_arithmetic_le_lem_4728.1) (by
      exact_mod_cast t ▸ (mul_le_mul_of_nonneg_left core_arithmetic_le_lem_2850 (sq_nonneg (N : ℝ))).trans_lt (by
        exact_mod_cast Nat.lt_pow_self (by norm_num) : _ < (3 : ℝ) ^ (N ^ 2 * m))) (dvd_mul_right _ _)] at t
  rw [core_arithmetic_le_lem_4728.2 (by simpa [MatrixLinearNs996.ne'] using t), zero_mul] at wittMvpolyPolyDef_84
  rw [sub_eq_zero.1 wittMvpolyPolyDef_84.symm]

end PureShimura.MatrixLinearNs1676.CoreArithmeticNs170
