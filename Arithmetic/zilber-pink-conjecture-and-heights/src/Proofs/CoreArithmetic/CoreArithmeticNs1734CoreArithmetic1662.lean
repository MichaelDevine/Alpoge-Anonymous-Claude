import Proofs.MatrixLinear.MatrixLinearNs1444Rep
import Proofs.ArtinGalois.CoreArithmeticNs1734ComplexAnalyticNs18

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452.MatrixLinearNs1444 Polynomial
open IsNilpotent (exp)
variable {K : Type} [Field K] [CharZero K]
theorem core_arithmetic_prop_lem_1662 {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] {H F : A} (h : H * F = F * H - (2 : K) • F) :
    IsNilpotent F := by
  have k : ∀ m : ℕ, H * F ^ m - F ^ m * H = (-2 * m : K) • F ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, eq_add_of_sub_eq ih, add_mul, mul_assoc _ H, h, mul_sub, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
      push_cast
      module
  by_contra a
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (-2 * m : K)) (fun i j e => by simpa using e) (fun m => ?_)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (k m), fun e => a ⟨m, e⟩⟩
theorem core_arithmetic_eq_zero_lem_344 {V : Type} [AddCommGroup V] [Module K V] {E F H : Module.End K V} (h1 : ∀ v, E (F v) = F (E v) + H v)
    (h2 : ∀ v, E (H v) = H (E v) - (2 : K) • E v) (h3 : ∀ v, H (F v) = F (H v) - (2 : K) • F v) (n : IsNilpotent F) {W : Set V}
    (w : ∀ v ∈ W, ∀ i : ℕ, H v - (i : K) • v ∈ W ∧ (H v = (i : K) • v → v = 0)) : ∀ v ∈ W, E v = 0 → v = 0 := by
  have a : ∀ (i : ℕ) v, H ((F ^ i) v) = (F ^ i) (H v) - (2 * i : K) • (F ^ i) v := fun i v => by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ', Module.End.mul_apply, h3, ih, map_sub, map_smul]
      push_cast
      module
  have b : ∀ (i : ℕ) v, E v = 0 → E ((F ^ (i + 1)) v) = (i + 1 : K) • (F ^ i) (H v - (i : K) • v) := fun i v e => by
    induction i with
    | zero => simp [h1, e]
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, h1, ih, a]
      simp only [pow_succ', Module.End.mul_apply, map_sub, map_smul]
      push_cast
      module
  have c : ∀ m : ℕ, ∀ v ∈ W, E v = 0 → (F ^ m) v = 0 → v = 0 := fun m => by
    induction m with
    | zero => exact fun _ _ _ e => e
    | succ m ih =>
      refine fun v s e f => (w v s m).2 (sub_eq_zero.1 (ih _ (w v s m).1 (by simp [h2, e]) ?_))
      have := b m v e
      rw [f, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero m)
  obtain ⟨m, hm⟩ := n
  exact fun v s e => c m v s e (by rw [hm]; rfl)
variable {n : ℕ} {L : MatrixMatrixSumStruct n}
omit [CharZero K] in
theorem core_arithmetic_iff_lem_304 (g : CoreArithmeticNs1920 n K) : minpoly K (toLinAlgEquiv' g) = minpoly K g := minpoly.algEquiv_eq toLinAlgEquiv' g
theorem core_arithmetic_iff_lem_568 {g : CoreArithmeticNs1920 n K} : CoreArithmeticNs3092 g ↔ Module.End.IsSemisimple (toLinAlgEquiv' g) :=
  ⟨fun h => Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.squarefree (core_arithmetic_iff_lem_304 g ▸ minpoly.aeval _ _),
    fun h => PerfectField.separable_iff_squarefree.2 (core_arithmetic_iff_lem_304 g ▸ h.minpoly_squarefree)⟩
theorem CoreArithmeticNs3092.cont_measurable_norm_eq_lem {g : CoreArithmeticNs1920 n K} (h : CoreArithmeticNs3092 g) (c : K) {N : CoreArithmeticNs1920 n K} (matrixLinearDef_216 : IsNilpotent N) (k : Commute g N) {v : IsPolynomialRingsEqPred490 n K}
    (e : g *ᵥ v - c • v = N *ᵥ v) : g *ᵥ v = c • v :=
  sub_eq_zero.1 (IsDerivExistsPred14 (D := toLinAlgEquiv' g - algebraMap K _ c) (M := toLinAlgEquiv' N)
    (Module.End.isSemisimple_sub_algebraMap_iff.2 (core_arithmetic_iff_lem_568.1 h)) (matrixLinearDef_216.map toLinAlgEquiv')
    ((k.map toLinAlgEquiv').sub_left (Algebra.commutes c _)) (β := v) (by simpa using e) :)
theorem CoreArithmeticNs3092.IsCoreArithmeticEqPred2 {g : CoreArithmeticNs1920 n K} (h : CoreArithmeticNs3092 g) (c : K) {v : IsPolynomialRingsEqPred490 n K} (e : g *ᵥ (g *ᵥ v - c • v) = c • (g *ᵥ v - c • v)) :
    g *ᵥ v = c • v := by
  obtain ⟨q, a, b, d⟩ := submodule_exists_lem_6 (core_arithmetic_iff_lem_568.1 h) (toLinAlgEquiv' g - algebraMap K (Module.End K (IsPolynomialRingsEqPred490 n K)) c :) fun v e => by
    simpa [mulVec_sub, mulVec_smul] using congrArg (g *ᵥ ·) e
  obtain ⟨w, m, k⟩ := d v
  refine sub_eq_zero.1 (b (g *ᵥ v - c • v) ?_ (by simpa [sub_eq_zero, -map_sub] using e))
  exact (show _ = g *ᵥ v - c • v from k) ▸ q.sub_mem (a w m) (q.smul_mem c m)
theorem core_arithmetic_exists_of_det_lem_2 (u : (matrix_linear_mem_lem_2370 L K).det ≠ 0) (h : IsPolynomialRingsEqPred490 n K) : ∃ (s : IsPolynomialRingsEqPred490 n K) (N : CoreArithmeticNs1920 n K), CoreArithmeticNs3092 (ad L K s) ∧ IsNilpotent N ∧
    ad L K h = ad L K s + N ∧ ∀ x, Commute x (ad L K h) → Commute x N := by
  obtain ⟨m, m1, s, -, log_sum_prod_exists_lem, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K h))
  obtain ⟨N, rfl⟩ := toLinAlgEquiv'.surjective m
  obtain ⟨S, rfl⟩ := toLinAlgEquiv'.surjective s
  have c : ∀ x, Commute x (ad L K h) → Commute x N := fun x a => toLinAlgEquiv'.injective (by
    rw [map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute m1 (a.map toLinAlgEquiv'))
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq, add_comm] at e
  have n : IsNilpotent N := (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 log_sum_prod_exists_lem
  have k : Commute S N := by
    rw [eq_sub_of_add_eq e.symm]
    exact (c _ (Commute.refl _)).sub_left (Commute.refl N)
  have q := (core_arithmetic_iff_lem_568.2 s2).squarefree
  have z := minpoly.aeval K S
  obtain ⟨s, rfl⟩ := tot_deg_ne_zero_lem_2 u (δ := S) fun x => by
    have := IsDerivExistsPred14 (D := matrix_linear_mem_lem_2048 S + submodule_iff_lem_122 S - matrixLinearDef_444 S) (M := matrixLinearDef_444 N - (matrix_linear_mem_lem_2048 N + submodule_iff_lem_122 N)) (β := matrixDef_478 L K)
      (Module.End.IsSemisimple.sub_of_commute ((matrix_linear_eq_lem_11604 S S).add_right (matrix_linear_eq_lem_10508 S S)).symm
        (Module.End.IsSemisimple.add_of_commute (det_exists_lem_38 S S) (matrix_linear_eq_lem_5414.matrixLinearDef_1370 q z) (matrix_linear_eq_lem_12936.matrixLinearDef_1370 q z)) (combinatoricsGraphDef_230.matrixLinearDef_1370 q z))
      (((matrix_linear_eq_lem_11604 N N).add_right (matrix_linear_eq_lem_10508 N N)).isNilpotent_sub (combinatoricsGraphDef_230.witt_subspace_exists_lem_2 n) ((det_exists_lem_38 N N).isNilpotent_add (matrix_linear_eq_lem_5414.witt_subspace_exists_lem_2 n) (matrix_linear_eq_lem_12936.witt_subspace_exists_lem_2 n)))
      ((((matrix_linear_eq_lem_11604 N S).symm.sub_right ((matrix_linear_eq_lem_5414.matrix_linear_mem_lem_14 k).add_right (det_exists_lem_38 S N))).add_left
        ((matrix_linear_eq_lem_10508 N S).symm.sub_right ((det_exists_lem_38 N S).symm.add_right (matrix_linear_eq_lem_12936.matrix_linear_mem_lem_14 k)))).sub_left
        ((combinatoricsGraphDef_230.matrix_linear_mem_lem_14 k).sub_right ((matrix_linear_eq_lem_11604 S N).add_right (matrix_linear_eq_lem_10508 S N)))) (LinearMap.ext fun x => by
        have := matrix_linear_eq_lem_4996 (L := L) h x
        rw [e, add_mulVec, matrix_linear_eq_lem_7480] at this
        simp only [LinearMap.sub_apply, LinearMap.add_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584, ← matrix_linear_eq_lem_13338]
        rw [eq_sub_of_add_eq this]
        noncomm_ring)
    have := LinearMap.congr_fun this x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584, ← matrix_linear_eq_lem_13338, LinearMap.zero_apply] at this
    exact eq_sub_of_add_eq (sub_eq_zero.1 this)
  exact ⟨s, N, core_arithmetic_iff_lem_568.2 s2, n, e, c⟩
theorem core_arithmetic_eq_lem_130 {A : Type} [Ring A] [Algebra ℚ A] {x y : A} (a : IsNilpotent x) (k : Commute y (exp x)) : Commute y x := by
  obtain ⟨m, hm⟩ := a.isNilpotent_exp_sub_one
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := abs_exists_lem_232 m (exp x - 1) (by rw [pow_succ, hm, zero_mul])
  have c := convexMeasureDef_106 x ((matrix_linear_exists_lem_704 (Commute.refl x)).sub_right (Commute.one_right x))
  have z := c.neg_left.isNilpotent_add a.neg n1
  obtain ⟨d, d1, d2⟩ := sum_eq_lem_1124 z
  rw [IsNilpotent.exp_add_of_commute c.neg_left a.neg n1, polynomial_rings_not_lem_24, add_sub_cancel, IsNilpotent.exp_neg_mul_exp_self a, add_assoc,
    left_eq_add, mul_assoc, ← mul_one_add, ((d2 _ (Commute.refl _)).isNilpotent_mul_right z).isUnit_one_add.mul_left_eq_zero,
    neg_add_eq_zero] at d1
  exact d1 ▸ convexMeasureDef_106 y (k.sub_right (Commute.one_right y))
theorem matrix_linear_lt_lem_312 {S : CoreArithmeticNs1920 n K} (h : ∀ v, (∀ i : ℤ, ∃ w, v = S *ᵥ w - (i : K) • w) → v = 0) :
    ∃ s : Finset ℤ, aeval S (∏ i ∈ s, (X - C i : ℤ[X])) = 0 := by
  classical
  have f := (Module.End.finite_hasEigenvalue (toLinAlgEquiv' S)).preimage (f := Int.cast) Int.cast_injective.injOn
  refine ⟨f.toFinset, mulVec_injective (funext fun v => (h _ fun i => ?_).trans (zero_mulVec v).symm)⟩
  by_cases m : i ∈ f.toFinset
  · refine ⟨aeval S (∏ j ∈ f.toFinset.erase i, (X - C j : ℤ[X])) *ᵥ v, ?_⟩
    rw [← Finset.mul_prod_erase _ _ m, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  · obtain ⟨w, e⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero
      (toLinAlgEquiv' S - algebraMap K (Module.End K (IsPolynomialRingsEqPred490 n K)) i :)).2 fun w e => by_contra fun z => m (f.mem_toFinset.2
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 e), z⟩))) _
    exact ⟨w, e.symm⟩
theorem det_ne_zero_lem_172 (u : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) : (matrix_linear_mem_lem_2370 L K).det ≠ 0 := by
  rw [show matrix_linear_mem_lem_2370 L K = (Rat.castHom K).mapMatrix (matrix_linear_mem_lem_2370 L ℚ) from Matrix.ext fun i j => by simp [matrix_linear_mem_lem_2370], ← RingHom.map_det]
  exact (_root_.map_ne_zero _).2 u
theorem prod_exists_of_det_lem (u : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) {g : CoreArithmeticNs1920 n K} (a : Lie.MatrixLinearNs34 L g) : ∃ (s : CoreArithmeticNs1920 n K) (e h : IsPolynomialRingsEqPred490 n K),
    (∃ t : Finset ℤ, aeval (ad L K h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) ∧ ad L K h *ᵥ e = (2 : K) • e ∧ IsNilpotent (ad L K e) ∧
    g = s * exp (ad L K e) ∧ Commute s (ad L K h) ∧ Commute s (ad L K e) ∧ (e = 0 → CoreArithmeticNs3092 g) ∧
    (∀ x, Commute x g → Commute x (ad L K e)) ∧
    ∀ x (k : ℤ), k < 0 → Commute x (ad L K e) → ad L K h * x - x * ad L K h = (k : K) • x → x = 0 := by
  obtain ⟨s, e, h, f, s1, s2, witt_subspace_eq_lem_2272, matrixLinearDef_216, e1, e2, matrix_linear_eq_lem_9940, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := MatrixLinearNs1452.MatrixLinearNs1444.det_eq_lem_128 _ L K u g a
  obtain ⟨h', N, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := core_arithmetic_exists_of_det_lem_2 (det_ne_zero_lem_172 u) h
  simp only [Lie.matrix_linear_le_of_matrix_lem_2] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  have cN : Commute (ad L K h') N := by
    rw [eq_sub_of_add_eq matrix_linear_le_lem_2088.symm]
    exact (matrix_linear_lt_lem_352 _ (Commute.refl _)).sub_left (Commute.refl N)
  have sq : ∀ (c : K) v, ad L K h *ᵥ v = c • v → ad L K h' *ᵥ v = c • v := fun c v e => t1.cont_measurable_norm_eq_lem c t2.neg cN.neg_right (by
    rw [← e, matrix_linear_le_lem_2088, add_mulVec, neg_mulVec, sub_add_cancel_left])
  have r1 : ad L K e * ad L K f = ad L K f * ad L K e + ad L K h := by rw [← mvpoly_poly_eq_lem_1986, matrix_linear_eq_lem_4996, add_sub_cancel]
  have r2 : ∀ {h}, ad L K h *ᵥ e = (2 : K) • e → ad L K e * ad L K h = ad L K h * ad L K e - (2 : K) • ad L K e := fun b => by
    rw [← matrix_linear_eq_zero_lem_1314, ← b, matrix_linear_eq_lem_4996, sub_sub_cancel]
  have matrix_linear_le_lem_238 : ad L K h * ad L K f = ad L K f * ad L K h - (2 : K) • ad L K f := by
    rw [← matrix_linear_eq_zero_lem_1314, sub_eq_add_neg, ← matrix_linear_eq_lem_11984, ← polynomial_rings_eq_lem_3516, matrix_linear_eq_lem_4996, add_sub_cancel]
  have cs : ∀ {x}, s *ᵥ x = x → Commute s (ad L K x) := fun {x} b => (s1.2 x).trans (by rw [b])
  have ch : Commute s (ad L K h) := cs (by rw [← mvpoly_poly_eq_lem_1986, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 s1.2, e2, matrix_linear_eq_lem_9940])
  have cH : Commute (ad L K h') (ad L K h) := matrix_linear_le_lem_2088 ▸ (Commute.refl _).add_right cN
  refine ⟨s, e, h', matrix_linear_lt_lem_312 fun v w => ?_, sq _ _ polynomial_rings_eq_lem_4406, matrixLinearDef_216, e1, ?_, cs e2, fun z => ?_, fun x c => core_arithmetic_eq_lem_130 matrixLinearDef_216 ?_, fun x k linear_recurrence_eq_lem_476 c d => ?_⟩
  · let W := {v | ∀ i : ℤ, ∃ w, v = ad L K h' *ᵥ w - (i : K) • w}
    have p := core_arithmetic_eq_zero_lem_344 (W := W) (E := toLin' (ad L K e)) (F := toLin' (ad L K f)) (H := toLin' (ad L K h))
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, r1, add_mulVec])
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, r2 polynomial_rings_eq_lem_4406, sub_mulVec, smul_mulVec])
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, matrix_linear_le_lem_238, sub_mulVec, smul_mulVec]) ((core_arithmetic_prop_lem_1662 matrix_linear_le_lem_238).map toLinAlgEquiv')
      fun v m i => ⟨fun j => (m j).elim fun w b => ⟨ad L K h *ᵥ w - (i : K) • w, by
        simp only [b, toLin'_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, cH.eq]
        module⟩, fun b => by
        obtain ⟨w, rfl⟩ := m i
        exact sub_eq_zero.2 (t1.IsCoreArithmeticEqPred2 _ (by simpa using sq _ _ b))⟩
    obtain ⟨m, hm⟩ := matrixLinearDef_216
    suffices ∀ m : ℕ, ∀ v ∈ W, ad L K e ^ m *ᵥ v = 0 → v = 0 from this m v w (by rw [hm, zero_mulVec])
    intro m
    induction m with
    | zero => exact fun v _ b => by simpa using b
    | succ m ih =>
      refine fun v w b => p v w (ih _ (fun i => (w (i - 2)).elim fun w b => ⟨ad L K e *ᵥ w, ?_⟩)
        (by rwa [toLin'_apply, mulVec_mulVec, ← pow_succ]))
      simp only [b, toLin'_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, r2 (sq _ _ polynomial_rings_eq_lem_4406), sub_mulVec, smul_mulVec]
      push_cast
      module
  · rw [eq_sub_of_add_eq matrix_linear_le_lem_2088.symm]
    exact ch.sub_right (matrix_linear_lt_lem_352 s ch)
  · rw [e1, z, sum_eq_zero_lem_176, IsNilpotent.exp_zero, mul_one]
    exact core_arithmetic_iff_lem_568.2 s2
  · obtain ⟨s, rfl⟩ := s1.1
    rw [← Units.inv_mul_eq_iff_eq_mul] at e1
    exact e1 ▸ (Algebra.commute_of_mem_adjoin_singleton_of_commute witt_subspace_eq_lem_2272 c).units_inv_right.mul_right c
  · let A : CoreArithmeticNs1920 n K → Module.End K (CoreArithmeticNs1920 n K) := fun y => LinearMap.mulLeft K y - LinearMap.mulRight K y
    have A1 : ∀ y z, A y z = y * z - z * y := fun _ _ => rfl
    have CombinatoricsGraphNs1064 : ∀ {y}, IsNilpotent y → IsNilpotent (A y) := fun {y} b => (LinearMap.commute_mulLeft_right y y).isNilpotent_sub
      ((LinearMap.isNilpotent_mulLeft_iff K y).2 b) ((LinearMap.isNilpotent_mulRight_iff K y).2 b)
    have A2 : ∀ {a b c : CoreArithmeticNs1920 n K}, a * b = b * a + c → ∀ v, A a (A b v) = A b (A a v) + A c v := fun {a b c} r v => by
      simp only [A1, eq_sub_of_add_eq' r.symm]
      noncomm_ring
    have MatrixLinearNs2338 : ∀ {a b c : CoreArithmeticNs1920 n K}, a * b = b * a - (2 : K) • c → ∀ v, A a (A b v) = A b (A a v) - (2 : K) • A c v :=
      fun {a b c} r v => by
        rw [A2 (r.trans (sub_eq_add_neg _ _)), A1 (-_), A1 c, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_sub]
        abel
    refine core_arithmetic_eq_zero_lem_344 (W := {x | A (ad L K h') x = (k : K) • x}) (A2 r1) (MatrixLinearNs2338 (r2 polynomial_rings_eq_lem_4406)) (MatrixLinearNs2338 matrix_linear_le_lem_238) (CombinatoricsGraphNs1064 (core_arithmetic_prop_lem_1662 matrix_linear_le_lem_238))
      (fun v (m : _ = _) i => ⟨?_, fun b => ?_⟩) x d (sub_eq_zero.2 c.eq.symm)
    · show _ = _
      rw [map_sub, A2 (c := 0) (cH.eq.trans (add_zero _).symm), m, map_smul, map_smul, m, A1 0]
      simp only [zero_mul, mul_zero, sub_zero, add_zero]
      module
    · have := IsDerivExistsPred14 (D := algebraMap K _ ((i : K) - k)) (M := A N) (β := v) (Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id) (CombinatoricsGraphNs1064 t2)
        (Algebra.commutes _ _) (by
          rw [Module.algebraMap_end_apply, sub_smul, ← b, ← m, matrix_linear_le_lem_2088, A1, A1, A1]
          noncomm_ring)
      exact (smul_eq_zero.1 (show ((i : K) - k) • v = 0 from this)).resolve_left (sub_ne_zero.2 fun z => by
        have : (i : ℤ) = k := by exact_mod_cast z
        omega)

end PureShimura.CoreArithmeticNs1734
