import Proofs.MatrixLinear.E7AbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module Filter Topology PureShimura.MatrixLinearNs806 MvPolynomial
open PureShimura.E.MatrixLinearNs1720 hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open scoped PureShimura.E.MatrixLinearNs1720
open E (AlgClosureLoc10 CoreArithmeticNs92 ArtinGaloisNs2082 core_arithmetic_eq_lem_218 CoreArithmeticNs1252)
variable {n : ℕ} {L : MatrixMatrixSumStruct n}
section
variable {K : Type} [Field K] {𝒮 : Set (CoreArithmeticNs1920 n K)} {g g' ε H : CoreArithmeticNs1920 n K} {z : K} {b : IsPolynomialRingsEqPred490 n K}
def MatrixLinearNs332 (𝒮 : Set (CoreArithmeticNs1920 n K)) (g : CoreArithmeticNs1920 n K) : Prop := ∀ Q : MvPolynomial (Fin n × Fin n) K,
  (∀ a ∈ 𝒮, eval (fun i => a i.1 i.2) Q = 0) → eval (fun i => g i.1 i.2) Q = 0
theorem submodule_sum_mem_of_mvpoly_poly_lem (φ : CoreArithmeticNs1920 n K →ₗ[K] K) : ∃ Q : MvPolynomial (Fin n × Fin n) K, ∀ a : CoreArithmeticNs1920 n K, eval (fun i => a i.1 i.2) Q = φ a :=
  ⟨∑ i, ∑ j, X (i, j) * C (φ (single i j 1)), fun a => by
    conv_rhs => rw [matrix_eq_sum_single a]
    simp only [map_sum, map_mul, eval_X, eval_C]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]⟩
theorem MatrixLinearNs332.matrix_linear_prop_of_mvpoly_poly_lem_16 (h : MatrixLinearNs332 𝒮 g) {W : Submodule K (CoreArithmeticNs1920 n K)} (e : ∀ a ∈ 𝒮, a ∈ W) : g ∈ W :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W g).1 fun φ u => by
    obtain ⟨Q, q⟩ := submodule_sum_mem_of_mvpoly_poly_lem φ
    exact (q g).symm.trans (h Q fun a m => (q a).trans ((Submodule.mem_dualAnnihilator φ).1 u a (e a m)))
theorem MatrixLinearNs332.map (h : MatrixLinearNs332 𝒮 g) (f : CoreArithmeticNs1920 n K →ₗ[K] CoreArithmeticNs1920 n K) (c : CoreArithmeticNs1920 n K) {𝒯 : Set (CoreArithmeticNs1920 n K)} (e : ∀ a ∈ 𝒮, f a + c ∈ 𝒯) :
    MatrixLinearNs332 𝒯 (f g + c) := fun Q u => by
  obtain ⟨Q', q⟩ : ∃ Q' : MvPolynomial (Fin n × Fin n) K, ∀ a : CoreArithmeticNs1920 n K,
      eval (fun i => a i.1 i.2) Q' = eval (fun i => (f a + c) i.1 i.2) Q := by
    clear u
    induction Q using MvPolynomial.induction_on with
    | C t => exact ⟨C t, fun _ => by simp only [eval_C]⟩
    | add p q a b => exact a.elim fun p' a => b.elim fun q' b => ⟨p' + q', fun x => by rw [map_add, map_add, a, b]⟩
    | mul_X p i a =>
      obtain ⟨p', a⟩ := a
      obtain ⟨r, b⟩ := submodule_sum_mem_of_mvpoly_poly_lem (entryLinearMap K K i.1 i.2 ∘ₗ f)
      exact ⟨p' * (r + C (c i.1 i.2)), fun x => by rw [map_mul, map_mul, map_add, a, b, eval_C, eval_X]; rfl⟩
  exact (q g).symm.trans (h Q' fun a m => (q a).trans (u _ (e a m)))
def tensor_liouville_eq_lem (ε g : CoreArithmeticNs1920 n K) : CoreArithmeticNs1920 n K := ε * g + (1 - ε)
theorem linear_recurrence_eq_lem_594 : tensor_liouville_eq_lem ε 1 = 1 := by rw [tensor_liouville_eq_lem, mul_one, add_sub_cancel]
theorem linear_recurrence_eq_lem_72 (i : ε * ε = ε) (c : g * ε = ε * g) : tensor_liouville_eq_lem ε (g * g') = tensor_liouville_eq_lem ε g * tensor_liouville_eq_lem ε g' := by
  have h : ε * g * ε = ε * g := by rw [mul_assoc, c, ← mul_assoc, i]
  simp only [tensor_liouville_eq_lem, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul]
  abel
theorem linear_recurrence_eq_lem_858 (i : ε * ε = ε) : ε * tensor_liouville_eq_lem ε g = ε * g := by rw [tensor_liouville_eq_lem, mul_add, mul_sub, ← mul_assoc, i, mul_one, sub_self, add_zero]
theorem linear_recurrence_mem_lem_110 (i : ε * ε = ε) (c : g * ε = ε * g) : tensor_liouville_eq_lem ε g * ε = ε * g := by
  rw [tensor_liouville_eq_lem, add_mul, sub_mul, mul_assoc, c, ← mul_assoc, i, one_mul, sub_self, add_zero]
theorem linear_recurrence_eq_lem_142 (e : ε ∈ coeff_eq_lem_6 L K) (i : ε * ε = ε) (h : MatrixLinearNs2814 L g) : MatrixLinearNs2814 L (tensor_liouville_eq_lem ε g) := fun x => by
  have a : ∀ y, ε * ad L K y * ε = ε * ad L K y := fun y => by rw [mul_assoc, ← mvpoly_poly_eq_lem_914.1 e, ← mul_assoc, i]
  rw [tensor_liouville_eq_lem, add_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_7480, submodule_matrix_mem_lem_6 e, submodule_matrix_mem_lem_6 (sub_mem (one_mem _) e), add_mul, mul_assoc, h]
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, a, mul_one, one_mul, ← mvpoly_poly_eq_lem_914.1 e]
  abel
theorem poly_card_ncard_le_lem (g : CoreArithmeticNs1920 n K) : (spectrum K g).ncard ≤ n := by
  classical
  refine (Set.ncard_le_ncard (t := g.charpoly.roots.toFinset) (fun a u => ?_) (Finset.finite_toSet _)).trans ?_
  · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots g.charpoly_monic.ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 u))
  · rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (by simp))
variable [CharZero K]
def core_arithmetic_le_lem_90 (H : CoreArithmeticNs1920 n K) (z : K) : CoreArithmeticNs1920 n K := 1 + (z - 1) • (2 : K)⁻¹ • (H ^ 2 + H) + (z⁻¹ - 1) • (2 : K)⁻¹ • (H ^ 2 - H)
theorem submodule_mem_lem_286 (h : H ^ 3 = H) : ⨆ k, ConvexMeasureNs1494 H k = ⊤ := Submodule.eq_top_iff'.2 fun v => by
  have e : ∀ (k : ℤ) (M : CoreArithmeticNs1920 n K), H * M = (k : K) • M → M *ᵥ v ∈ ⨆ k, ConvexMeasureNs1494 H k := fun k M e =>
    Submodule.mem_iSup_of_mem k (coeff_iff_lem_68.2 (by rw [mulVec_mulVec, e, smul_mulVec]))
  have := add_mem (e 0 (1 - H ^ 2) (by rw [mul_sub, ← pow_succ', h]; simp)) (Submodule.smul_mem _ (2 : K)⁻¹ (add_mem
    (e 1 (H ^ 2 + H) (by rw [mul_add, ← pow_succ', h, ← sq, add_comm]; simp))
    (e (-1) (H ^ 2 - H) (by rw [mul_sub, ← pow_succ', h, ← sq]; simp))))
  rwa [← add_mulVec, ← smul_mulVec, ← add_mulVec, add_add_sub_cancel, ← two_smul K, inv_smul_smul₀ two_ne_zero, sub_add_cancel,
    one_mulVec] at this
theorem linear_recurrence_mem_lem_6 (h : H ^ 3 = H) (z : K) (k : ℤ) : ∀ w ∈ ConvexMeasureNs1494 H k, core_arithmetic_le_lem_90 H z *ᵥ w = z ^ k • w := fun w u => by
  have e := coeff_iff_lem_68.1 u
  have e2 : H ^ 2 *ᵥ w = ((k : K) * k) • w := by rw [sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul]
  have matrix_linear_eq_lem_9940 : ((k * (k - 1) * (k + 1) : ℤ) : K) • w = 0 := by
    have := congrArg (· *ᵥ w) h
    simp only [pow_succ' H 2, ← mulVec_mulVec, e2, mulVec_smul, e, smul_smul] at this
    rw [← sub_eq_zero.2 this, ← sub_smul]
    congr 1
    push_cast
    ring
  rcases smul_eq_zero.1 matrix_linear_eq_lem_9940 with matrix_linear_eq_lem_9940 | rfl
  · simp only [core_arithmetic_le_lem_90, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, e, e2]
    rcases mul_eq_zero.1 (Int.cast_eq_zero.1 matrix_linear_eq_lem_9940) with matrix_linear_eq_lem_9940 | matrix_linear_eq_lem_9940
    · rcases mul_eq_zero.1 matrix_linear_eq_lem_9940 with rfl | matrix_linear_eq_lem_9940
      · simp
      · rw [sub_eq_zero.1 matrix_linear_eq_lem_9940, zpow_one, Int.cast_one]; module
    · rw [eq_neg_of_add_eq_zero_left matrix_linear_eq_lem_9940, _root_.zpow_neg_one, Int.cast_neg, Int.cast_one]; module
  · rw [mulVec_zero, smul_zero]
theorem linear_recurrence_ne_zero_lem_20 (h : H ^ 3 = H) (z0 : z ≠ 0) : core_arithmetic_le_lem_90 H z * core_arithmetic_le_lem_90 H z⁻¹ = 1 := matrix_linear_eq_lem_8432 (submodule_mem_lem_286 h) fun k w u => by
  rw [← mulVec_mulVec, linear_recurrence_mem_lem_6 h _ k w u, mulVec_smul, linear_recurrence_mem_lem_6 h _ k w u, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ z0,
    _root_.one_zpow, one_smul, one_mulVec]
theorem linear_recurrence_eq_lem_222 (h : ad L K b ^ 3 = ad L K b) (z0 : z ≠ 0) : MatrixLinearNs2814 L (core_arithmetic_le_lem_90 (ad L K b) z) := by
  obtain ⟨s, a, e⟩ := matrix_linear_mem_lem_92 (submodule_mem_lem_286 h) z0
  rwa [matrix_linear_eq_lem_8432 (submodule_mem_lem_286 h) fun k w u => (linear_recurrence_mem_lem_6 h z k w u).trans (e k w u).symm]
omit [CharZero K] in
theorem linear_recurrence_eq_lem_706 (c : Commute H g) : core_arithmetic_le_lem_90 H z * g = g * core_arithmetic_le_lem_90 H z :=
  ((Commute.one_left g).add_left ((((c.pow_left 2).add_left c).smul_left _).smul_left _)).add_left
    ((((c.pow_left 2).sub_left c).smul_left _).smul_left _)
omit [CharZero K] in
theorem linear_recurrence_eq_lem_510 (i : ε * ε = ε) (c : ε * H = H * ε) : tensor_liouville_eq_lem ε (core_arithmetic_le_lem_90 H z) = core_arithmetic_le_lem_90 (ε * H) z := by
  rw [core_arithmetic_le_lem_90, core_arithmetic_le_lem_90, tensor_liouville_eq_lem, Commute.mul_pow c, sq ε, i]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  abel
omit [CharZero K] in
theorem linear_recurrence_eq_lem_542 (i : g * g' = 1) : g * core_arithmetic_le_lem_90 H z * g' = core_arithmetic_le_lem_90 (g * H * g') z := by
  rw [core_arithmetic_le_lem_90, core_arithmetic_le_lem_90, core_arithmetic_eq_lem_21700 i (mul_eq_one_comm.1 i)]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, i]
omit [CharZero K] in
theorem core_arithmetic_prop_lem_900 {K' : Type} [Field K'] (f : K →+* K') : (core_arithmetic_le_lem_90 H z).map f = core_arithmetic_le_lem_90 (H.map f) (f z) := Matrix.ext fun i j => by
  simp [core_arithmetic_le_lem_90, one_apply, sq, mul_apply, apply_ite f, map_ofNat]
theorem submodule_mem_lem_290 {s : Set (IsPolynomialRingsEqPred490 n ℚ)} {V : CoreArithmeticNs2466 n K} (e : ∀ v ∈ s, polynomialRingsDef_1212 K v ∈ V) : ∀ v ∈ Submodule.span ℚ s, polynomialRingsDef_1212 K v ∈ V :=
  (Submodule.span_le (p := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 e
theorem linear_recurrence_mem_lem_136 {V : CoreArithmeticNs2466 n K} (e : ∀ v, polynomialRingsDef_1212 K v ∈ V) (y : IsPolynomialRingsEqPred490 n K) : y ∈ V := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => V.smul_mem _ (matrix_linear_lt_lem_236 (R := K) i ▸ e _)
omit [CharZero K] in
theorem IsMatrixLinearLePred72 (U : CoreArithmeticNs2466 n K) : ∃ A : CoreArithmeticNs1920 n K, (∀ a, A *ᵥ a ∈ U) ∧ ∀ a ∈ U, A *ᵥ a = a := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have q := LinearMap.toMatrix'_mulVec (U.subtype ∘ₗ f)
  exact ⟨_, fun a => q a ▸ (f a).2, fun a u => (q a).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))⟩
variable (L) in
def matrix_linear_exists_lem_470 (A : CoreArithmeticNs1920 n K) : CoreArithmeticNs2466 n K where
  carrier := {v | ∃ f : CoreArithmeticNs1920 n K →ₗ[K] IsPolynomialRingsEqPred490 n K, ∀ g, (∀ X ∈ coeff_eq_lem_6 L K, g * X = X * g) → f (g * A) = g *ᵥ v}
  add_mem' := fun ⟨f, a⟩ ⟨f', b⟩ => ⟨f + f', fun g c => by rw [LinearMap.add_apply, a g c, b g c, mulVec_add]⟩
  zero_mem' := ⟨0, fun g _ => (mulVec_zero g).symm⟩
  smul_mem' := fun t _ ⟨f, a⟩ => ⟨t • f, fun g c => by rw [LinearMap.smul_apply, a g c, mulVec_smul]⟩
omit [CharZero K] in
theorem tendsto_ne_zero_lem_4 {A X : CoreArithmeticNs1920 n K} (c : X ∈ coeff_eq_lem_6 L K) (v : IsPolynomialRingsEqPred490 n K) : X *ᵥ A *ᵥ v ∈ matrix_linear_exists_lem_470 L A :=
  ⟨X.mulVecLin ∘ₗ (mulVecBilin K K).flip v, fun g e => show X *ᵥ (g * A) *ᵥ v = _ by
    rw [← mulVec_mulVec, mulVec_mulVec, ← e X c, ← mulVec_mulVec]⟩
end
theorem tendsto_eq_lem_40 {K : Type} [NormedField K] [CharZero K] (H : CoreArithmeticNs1920 n K) {t : ℕ → K} (z : ∀ j, t j ≠ 0 ∧ 1 + t j ≠ 0)
    (h : Tendsto t atTop (𝓝 0)) : Tendsto (fun j => (t j)⁻¹ • (core_arithmetic_le_lem_90 H (1 + t j) - 1)) atTop (𝓝 H) := by
  have := ((((h.const_add 1).inv₀ (by simp)).neg.smul_const ((2 : K)⁻¹ • (H ^ 2 - H))).const_add ((2 : K)⁻¹ • (H ^ 2 + H))).congr
    (f₂ := fun j => (t j)⁻¹ • (core_arithmetic_le_lem_90 H (1 + t j) - 1)) fun j => by
      have := (z j).1
      have := (z j).2
      rw [core_arithmetic_le_lem_90]
      match_scalars <;> field_simp <;> ring
  rwa [show (2 : K)⁻¹ • (H ^ 2 + H) + -(1 + 0 : K)⁻¹ • (2 : K)⁻¹ • (H ^ 2 - H) = H by rw [add_zero, inv_one]; module] at this

variable {l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {k : AlgClosureLoc10} {S : WittSubspaceNs1120}
theorem matrix_iff_lem_10 : Continuous (abelian_heights_le_lem_112 l) := continuous_algebraMap _ _
theorem IsMatrixLinearExistsPred212 (j : ℕ) : abelian_heights_le_lem_112 l (l ^ (j + 1)) ≠ 0 ∧ 1 + abelian_heights_le_lem_112 l (l ^ (j + 1)) ≠ 0 :=
  ⟨(map_ne_zero _).2 (pow_ne_zero _ convexMeasureDef_642), by
    have : ((1 + l ^ (j + 1) : ℕ) : IsAbsIffPred30 l) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this⟩
theorem tendsto_prime_eq_zero_lem : Tendsto (fun j : ℕ => abelian_heights_le_lem_112 l (l ^ (j + 1))) atTop (𝓝 0) :=
  map_zero (abelian_heights_le_lem_112 l) ▸ (matrix_iff_lem_10.tendsto 0).comp (core_arithmetic_ne_zero_lem_778.comp (tendsto_add_atTop_nat 1))
omit [Fact l.Prime] in
theorem linear_recurrence_mem_lem_72 {s : ℕ} {Z : Fin s → IsPolynomialRingsEqPred490 D.n ℂ} (h : ∀ i, ad D.L ℂ (Z i) ^ 3 = 0) {P : Submonoid (CoreArithmeticNs1920 D.n ℂ)}
    (e : ∀ i, Lie.MatrixLinearNs34 D.L (D.e2 (Z i)) → D.e2 (Z i) ∈ P) : (List.ofFn fun i => D.e2 (Z i)).prod ∈ P :=
  P.list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => e i ⟨.of_mul_eq_one _ (core_arithmetic_eq_lem_2490 (h i)), core_arithmetic_eq_lem_6198 (h i)⟩)
def IsSubmoduleAbsExistsPred30 {K : Type} [Field K] (L : MatrixMatrixSumStruct n) : Submonoid (CoreArithmeticNs1920 n K) :=
  ⟨⟨{g | Lie.MatrixLinearNs34 L g}, fun a b => ⟨a.1.mul b.1, MatrixLinearNs2814.mul a.2 b.2⟩⟩, isUnit_one, fun x => by rw [one_mul, mul_one, one_mulVec]⟩
theorem abs_exists_of_submodule_lem_2 (ht : CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S) (h : (S.C D).ArtinGaloisNs846 k y) (σ : ℂ ≃+* IsAbsIffPred30 l) : ∃ (s : ℕ) (Z : Fin s → IsPolynomialRingsEqPred490 D.n ℂ) (b : IsPolynomialRingsEqPred490 D.n (IsAbsIffPred30 l)),
    (∀ i, Z i ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 (D.submoduleDef_14 y) : Set (IsPolynomialRingsEqPred490 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
    b = σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • mvpoly_poly_eq_lem_10 y)) ∧ ad D.L _ b ^ 3 = ad D.L _ b ∧
    ∀ A : CoreArithmeticNs1920 D.n ℚ, (∀ a, A *ᵥ a ∈ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) → ∀ z ≠ 0,
      MatrixLinearNs332 {X | ∃ g ∈ IsAbsExistsPred234 l (S.C D) k y, X = g.map (abelian_heights_le_lem_112 l) * mvpolyPolyMvpolyDef_106 _ A} (core_arithmetic_le_lem_90 (ad D.L _ b) z * mvpolyPolyMvpolyDef_106 _ A) := by
  obtain ⟨φ, f⟩ := E.ArtinGaloisNs2094.norm_le_lem_920 l
  obtain ⟨s, Z, g, IsConvexMeasureExistsPred82, e, H⟩ := ht D y k h l ⟨(NormedField.toAbsoluteValue _).comp (f := σ.toRingHom) σ.injective,
    σ.trans (φ.toRingEquiv.trans σ.symm), fun a b => (congrArg norm (map_add σ a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ⟨Fact.out, (congrArg norm ((map_natCast σ l).trans (map_natCast (abelian_heights_le_lem_112 l) l).symm)).trans ((norm_algebraMap' _ _).trans Padic.norm_p)⟩,
    fun a => ⟨(congrArg norm (σ.apply_symm_apply _)).trans (E.ArtinGaloisNs2094.norm_exists_lem_102 l φ _), fun u => show ‖σ (σ.symm (φ (σ a)) - a ^ l)‖ < 1 by
      rw [map_sub, map_pow, σ.apply_symm_apply]; exact f _ u⟩⟩
  have complex_analytic_eq_lem_432 : Lie.MatrixLinearNs34 D.L g := e ▸ linear_recurrence_mem_lem_72 (P := IsSubmoduleAbsExistsPred30 D.L) (fun i => (IsConvexMeasureExistsPred82 i).2) fun _ a => a
  obtain ⟨i, i', -⟩ := matrix_linear_eq_lem_110 complex_analytic_eq_lem_432
  have e1 : ad D.L _ (σ ∘ (g *ᵥ (-I • mvpoly_poly_eq_lem_10 y))) = (g * (-I • D.artinGaloisDef_152 y) * g⁻¹).map σ := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, ← matrix_linear_eq_zero_lem_1314, ← MatrixLinearNs2814.matrix_linear_eq_lem_11628 complex_analytic_eq_lem_432.2 i]
    exact (matrix_sum_eq_lem_132 σ.toRingHom _).symm
  have q : ∀ (x : Fin D.n × Fin D.n → ℂ) (Q : MvPolynomial _ (IsAbsIffPred30 l)), σ (eval x (map σ.symm.toRingHom Q)) = eval (σ ∘ x) Q :=
    fun x Q => by induction Q using MvPolynomial.induction_on <;> simp_all
  refine ⟨s, Z, _, IsConvexMeasureExistsPred82, rfl, ?_, fun A hA z z0 Q hQ => ?_⟩
  · rw [← e, e1]
    refine (map_pow σ.toRingHom.mapMatrix _ 3).symm.trans (congrArg σ.toRingHom.mapMatrix ?_)
    rw [core_arithmetic_eq_lem_21700 i i', smul_pow, PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_lem_2648 (connectedComponentIn_subset _ _ h.1), neg_pow, I_pow_three]
    simp [show (-1 : ℂ) ^ 3 = -1 by norm_num]
  · have := congrArg σ (H A (map σ.symm.toRingHom Q) hA (fun τ u a m => by
      obtain ⟨g, t⟩ := norm_le_lem_530 (l := l) m
      have := (((continuous_eval Q).comp (continuous_pi fun i : Fin D.n × Fin D.n => ((continuous_id.matrix_map matrix_iff_lem_10).matrix_mul
        (continuous_const (y := mvpolyPolyMvpolyDef_106 (IsAbsIffPred30 l) A))).matrix_elem i.1 i.2)).norm.tendsto g).comp t
      simp only [Function.comp_apply, id, hQ _ ⟨g, ⟨u, ⟨τ, a, m⟩, t⟩, rfl⟩, norm_zero] at this
      refine this.congr fun j => congrArg norm (Eq.trans ?_ (q _ Q).symm)
      exact congrArg (eval · Q) (funext fun i => by simp [mul_apply, mvpolyPolyMvpolyDef_106, PolynomialRingsNs1684.matrixMatrixDef_106])) (σ.symm z) ((map_ne_zero _).2 z0))
    rw [q, map_zero, show 1 + (σ.symm z - 1) • D.mvpoly_poly_coeff_ne_zero_lem y + ((σ.symm z)⁻¹ - 1) • D.pm y = core_arithmetic_le_lem_90 (-I • D.artinGaloisDef_152 y) (σ.symm z) by
      rw [core_arithmetic_le_lem_90, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, smul_pow, neg_sq, I_sq]; module, linear_recurrence_eq_lem_542 i] at this
    rw [← e, e1, ← σ.apply_symm_apply z, ← matrix_eq_lem_874 σ.toRingHom, ← show _ = core_arithmetic_le_lem_90 (Matrix.map _ σ) (σ _) from core_arithmetic_prop_lem_900 σ.toRingHom,
      ← Matrix.map_mul]
    exact this
end PureShimura.E7
