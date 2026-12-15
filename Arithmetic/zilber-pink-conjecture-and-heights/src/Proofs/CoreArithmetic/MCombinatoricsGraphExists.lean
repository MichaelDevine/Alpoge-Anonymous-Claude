import Proofs.MatrixLinear.MCoreArithmetic2006
import Proofs.MatrixLinear.CoreArithmeticNs3740CardIff18
import Proofs.MatrixLinear.PContEq186

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.MatrixLinearNs1720
open W (CoreArithmeticNs4008 artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs)
variable {D : PolynomialRingsNs280} {r M : ℕ} [hr : Fact r.Prime] {α β : CoreArithmeticNs1920 D.n ℚ}

theorem combinatorics_graph_exists_lem_358 {x : ℚ} {q : ℕ} {z : ℤ} (q0 : 0 < q) (h : q * x = z) : x.den ∣ q := by
  have := Rat.den_dvd z q
  rwa [Rat.divInt_eq_div, ← h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne'), Int.natCast_dvd_natCast] at this
theorem core_arithmetic_eq_lem_17034 {x : ℚ} {q : ℕ} (h : x.den ∣ q) : ∃ z : ℤ, q * x = z :=
  h.elim fun c e => ⟨c * x.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring⟩
theorem cont_eq_lem_14 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : IsPolynomialRingsEqPred490 D.n R) : (ad D.L R x).map φ = ad D.L S (φ ∘ x) := by
  ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp]
theorem matrix_inj_mem_lem_2 {n : ℕ} : Function.Injective (core_arithmetic_eq_lem_218 (l := r) (n := n)) := Matrix.map_injective Rat.cast_injective
theorem matrix_linear_eq_lem_7206 (a : α ∈ CoreArithmeticNs1252 D r M) (b : β ∈ CoreArithmeticNs1252 D r M) : α * β ∈ CoreArithmeticNs1252 D r M :=
  let ⟨_, c, e⟩ := (subsetEqualIndicator r D M).mul_mem ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  matrix_inj_mem_lem_2 (r := r) ((map_mul (coeff_deg_sum_mem_lem ℚ_[r]) α β).trans e) ▸ c
theorem core_arithmetic_ne_zero_lem_188 (a : α ∈ CoreArithmeticNs1252 D r M) : ∃ β ∈ CoreArithmeticNs1252 D r M, α * β = 1 := by
  obtain ⟨h, β, B, i, a1, a2, a3, e⟩ := (core_arithmetic_iff_lem_988 hr.1.pos).1 a
  have i' : submoduleMatrixMatrixDef_2 α * submoduleMatrixMatrixDef_2 β = 1 := by rw [← matrix_eq_lem_2850, i, matrix_eq_lem_870]
  refine ⟨β, (core_arithmetic_iff_lem_988 hr.1.pos).2 ⟨⟨MatrixLinearNs2814.core_arithmetic_eq_lem_90 h.1 i, (inv_eq_right_inv i' ▸ CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_916 ⟨⟨isUnit_det_of_right_inverse i', submodule_abs_mem_lem_16 h⟩, h.2⟩).2⟩,
    α, -(B * β), mul_eq_one_comm.1 i, a2, a1, fun p q => neg_mem (a3.mul a2 p q), ?_⟩, i⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem core_arithmetic_mem_of_coprime_lem_2 (matrix_linear_le_lem_238 : 3 < r) (sum_eq_lem_2258 : ∀ α (q : ℕ), D.MatrixLinearNs62 D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D)
    (a : α ∈ CoreArithmeticNs1252 D r 3) : artin_galois_iff_lem_86 α ∈ CoreArithmeticNs4008 D := by
  obtain ⟨j, A, e⟩ := a.2.2
  refine sum_eq_lem_2258 α (r ^ j) (det_card_eq_lem_14 a) (((Nat.coprime_primes hr.1 Nat.prime_three).2 matrix_linear_le_lem_238.ne').pow_left j) ?_
  rw [div_eq_inv_mul, mul_smul, Nat.cast_pow, e, Nat.cast_ofNat, inv_smul_smul₀ three_ne_zero]
  exact A.isIntegral.map (IsAbsPropPred2 ℚ).toIntAlgHom
theorem core_arithmetic_eq_of_norm_lem_6 (a : α ∈ CoreArithmeticNs1252 D r M) {B : ℕ} (constantZero : B ≠ 0) (h : ‖core_arithmetic_eq_lem_218 (l := r) α‖ ≤ B) : IsMatrixMatrixExistsPred24 (B * r) α := by
  obtain ⟨-, _, _, -, a1, -⟩ := (core_arithmetic_iff_lem_988 hr.1.pos).1 a
  refine ⟨r ^ (Nat.log r B + 1), pow_pos hr.1.pos _, Nat.mul_le_mul_right r (Nat.pow_log_le_self r constantZero), fun p q =>
    (matrix_linear_eq_of_norm_lem_16 (mul_mem (natCast_mem _ _) (a1 p q)) ?_).elim fun z => combinatorics_graph_exists_lem_358 (pow_pos hr.1.pos _)⟩
  rw [Rat.cast_mul, norm_mul, Rat.cast_natCast, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ (pow_pos (Nat.cast_pos.2 hr.1.pos) _)]
  exact ((norm_le_lem_1184 (Nat.cast_nonneg B)).1 h p q).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self hr.1.one_lt B).le)
theorem norm_le_lem_978 {j : ℕ} {γ : matrixLinearDef_768 D.n} (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * r ^ j)) : ‖core_arithmetic_eq_lem_218 (l := r) (matrixMatrixDef_106 γ) - 1‖ ≤ ‖(r : ℚ_[r])‖ ^ j := by
  choose B hB using (((card_abs_eq_lem_4 D _).1 γ).1 m).2
  have e : γ.1 - 1 = ((r : ℤ) ^ j) • ((3 : ℤ) • of B) := Matrix.ext fun p q => (hB p q).trans (by simp; ring)
  rw [show core_arithmetic_eq_lem_218 (matrixMatrixDef_106 γ) = IsAbsPropPred2 ℚ_[r] γ.1 from MatrixLinearNs1604.matrix_eventually_lem_2 γ, ← (IsAbsPropPred2 ℚ_[r]).map_one, ← map_sub, e, matrix_eq_lem_2082, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (nz _)).trans_eq (by simp)
theorem core_arithmetic_exists_of_norm_lem (matrix_linear_le_lem_238 : 3 < r) (a : α ∈ CoreArithmeticNs1252 D r 3) {j : ℕ} (h : ‖core_arithmetic_eq_lem_218 (l := r) α - 1‖ < ‖(r : ℚ_[r])‖ ^ j) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * r ^ j), matrixMatrixDef_106 γ = α := by
  obtain ⟨β, b, i⟩ := core_arithmetic_ne_zero_lem_188 a
  obtain ⟨-, _, B, -, a1, -, a3, e⟩ := (core_arithmetic_iff_lem_988 hr.1.pos).1 a
  obtain ⟨-, _, _, -, mvpoly_poly_eq_lem_1986, -⟩ := (core_arithmetic_iff_lem_988 hr.1.pos).1 b
  obtain ⟨v, core_arithmetic_iff_lem_206, n1, polynomial_rings_not_lem_24⟩ := core_arithmetic_prop_lem_1014 (h.trans_le (pow_le_one₀ abelianHeightsDef_526.le matrixDef_4.le))
  obtain rfl : v = core_arithmetic_eq_lem_218 β := (inv_eq_right_inv core_arithmetic_iff_lem_206).symm.trans (inv_eq_right_inv ((map_mul (coeff_deg_sum_mem_lem ℚ_[r]) α β).symm.trans (by rw [i, map_one])))
  choose A hA using fun p q => matrix_linear_eq_of_norm_lem_16 (a1 p q) ((norm_le_lem_1184 zero_le_one).1 n1 p q)
  choose A' hA' using fun p q => matrix_linear_eq_of_norm_lem_16 (mvpoly_poly_eq_lem_1986 p q) ((norm_le_lem_1184 zero_le_one).1 polynomial_rings_not_lem_24 p q)
  obtain rfl : α = IsAbsPropPred2 ℚ (of A) := Matrix.ext hA
  obtain rfl : β = IsAbsPropPred2 ℚ (of A') := Matrix.ext hA'
  have core_arithmetic_eq_of_matrix_lem_184 : Function.Injective (IsAbsPropPred2 ℚ (n := D.n)) := Matrix.map_injective Int.cast_injective
  have i' : of A * of A' = 1 := core_arithmetic_eq_of_matrix_lem_184 (by rw [map_mul, i, map_one])
  have c : ∀ x, IsAbsPropPred2 ℚ (ad D.L ℤ x) = ad D.L ℚ (Int.castRingHom ℚ ∘ x) := cont_eq_lem_14 _
  have iR : IsAbsPropPred2 ℝ (of A) * submoduleMatrixMatrixDef_2 (IsAbsPropPred2 ℚ (of A')) = 1 :=
    (congrArg (· * submoduleMatrixMatrixDef_2 (IsAbsPropPred2 ℚ (of A'))) (matrix_linear_eq_lem_10664 (K := ℝ) _).symm).trans ((matrix_eq_lem_2850 _ _).symm.trans (by rw [i, matrix_eq_lem_870]))
  refine ⟨⟨_, _, i', mul_eq_one_comm.1 i'⟩, ((card_abs_eq_lem_4 D _).1 _).2 ⟨⟨?_, subset_antisymm ?_ ?_⟩, ?_⟩, rfl⟩
  · refine fun x => core_arithmetic_eq_of_matrix_lem_184 ?_
    rw [map_mul, map_mul, c, c, a.1.1]
    exact congrArg (ad D.L ℚ · * _) (funext fun k => (RingHom.map_mulVec _ _ x k).symm)
  · rintro _ ⟨y, m, rfl⟩
    exact Set.mem_of_eq_of_mem (congrArg (· *ᵥ y) (matrix_linear_eq_lem_10664 (K := ℝ) _).symm) (a.1.2 y m)
  · exact fun y m => ⟨_, b.1.2 y m, (mulVec_mulVec y _ _).trans ((congrArg (· *ᵥ y) iR).trans (one_mulVec y))⟩
  intro p q
  have e1 : (((of A - 1 : CoreArithmeticNs1920 D.n ℤ) p q : ℤ) : ℚ) = (3 : ℕ) * B p q :=
    congrFun₂ (show IsAbsPropPred2 ℚ (of A - 1) = ((3 : ℕ) : ℚ) • B by rw [map_sub, map_one, e, add_sub_cancel_left]) p q
  have e2 := ((matrix_norm_iff_lem (pow_pos abelianHeightsDef_526 j)).1 h p q).le
  rw [show core_arithmetic_eq_lem_218 (IsAbsPropPred2 ℚ (of A)) = IsAbsPropPred2 ℚ_[r] (of A) from matrix_linear_eq_lem_10664 _, ← (IsAbsPropPred2 ℚ_[r]).map_one, ← map_sub] at e2
  obtain ⟨k, z, matrix_linear_eq_lem_9940⟩ := a3 p q
  have cp : ∀ k, IsCoprime ((3 : ℕ) : ℤ) (r ^ k) := fun k =>
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_three hr.1).2 matrix_linear_le_lem_238.ne)).pow_right
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (cp j).mul_dvd ((cp k).dvd_of_dvd_mul_left ⟨z, Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, e1, Int.cast_mul, ← matrix_linear_eq_lem_9940]; push_cast; ring)⟩) (val_iff_lem_160 e2)

omit hr in
theorem IsConvexMeasureLePred100 (num : CoreArithmeticNs938) (tr : ArtinGaloisNs3102) (polynomial_rings_iff_lem_218 : IsArtinGaloisExistsPred328) {D₀ : PolynomialRingsNs280} (s₀ : W.IsPolynomialRingsNeZeroPred D₀) {y₀} (hy : y₀ ∈ D₀.X) (n : ℕ) : ∃ d : ℕ, ∀ D ι (X : ℕ),
    W.IsPolynomialRingsNeZeroPred D → D.n ≤ n → W.IsMatrixPrimeNormExistsPred4 D₀ D ι X X → MatrixLinearReductionNs D (2 * (d * X) ^ 2) (coreArithmeticDef_224 ι y₀) := by
  obtain ⟨c, c0, num⟩ := num n
  have ev : ∀ m : Fin (n + 1), ∀ᶠ t in 𝓝 y₀, ∀ D ι (X : ℕ), W.IsPolynomialRingsNeZeroPred D → D.n = m → W.IsMatrixPrimeNormExistsPred4 D₀ D ι X X →
      256 * c * euclid_norm_eq_lem_8 D (coreArithmeticDef_224 ι y₀) (coreArithmeticDef_224 ι (t - y₀)) < 1 := fun m => by
    by_cases! h : ∀ D ι (X : ℕ), W.IsPolynomialRingsNeZeroPred D → D.n = m → ¬ W.IsMatrixPrimeNormExistsPred4 D₀ D ι X X
    · exact .of_forall fun _ D ι X a b c => (h D ι X a b c).elim
    obtain ⟨D', ι', X', a', b', c'⟩ := h
    have k : Continuous fun t => coreArithmeticDef_224 ι' (t - y₀) := continuous_const.matrix_mulVec (continuous_sub_right y₀)
    filter_upwards [(((k.dotProduct ((continuous_const (y := D'.exp_norm_exists_lem_6 (coreArithmeticDef_224 ι' y₀))).matrix_mulVec k)).const_mul (256 * c : ℝ)).tendsto
      y₀).eventually_lt_const (u := 1) (by simp [coreArithmeticDef_224])] with t l D ι X a b d
    obtain ⟨g, g1, g2, -⟩ := polynomial_rings_iff_lem_218 D₀ D ι D' ι' _ _ _ _ s₀ a a' d c' (b.trans b'.symm)
    have e : ∀ v, g *ᵥ coreArithmeticDef_224 ι v = coreArithmeticDef_224 ι' v := fun v => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) g2)
    rwa [← (tr D D' g g1).2.1, e, e]
  obtain ⟨t, ht⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (eventually_all.2 ev)
  refine ⟨∏ i, (t i).den, fun D ι X sp le complexAnalyticDef_134 => ⟨complexAnalyticDef_134.2.2.2.1 _ hy, fun a a0 => ?_⟩⟩
  replace ht : 256 * c * euclid_norm_eq_lem_8 D (coreArithmeticDef_224 ι y₀) (submoduleMatrixMatrixDef_2 ι *ᵥ (matrix_linear_prop_of_prime_lem_26 t - y₀)) < 1 := ht ⟨D.n, Nat.lt_succ_of_le le⟩ D ι X sp rfl complexAnalyticDef_134
  obtain ⟨⟨q, q0, mvpoly_poly_tot_deg_eq_lem_10, deriv_norm_integral_le_lem_2⟩, -, -, m, -⟩ := complexAnalyticDef_134
  obtain ⟨-, -, -, -, -, -, n1, polynomial_rings_not_lem_24⟩ := num D le _ (m _ hy) _ (m _ hy)
  have pd : ∀ v, v ≠ 0 → 0 < euclid_norm_eq_lem_8 D (coreArithmeticDef_224 ι y₀) v := fun v => (matrix_linear_mem_lem_2604 (m _ hy)).2.dotProduct_mulVec_pos
  have nn : ∀ v, 0 ≤ euclid_norm_eq_lem_8 D (coreArithmeticDef_224 ι y₀) v := fun v => (matrix_linear_mem_lem_2604 (m _ hy)).2.posSemidef.dotProduct_mulVec_nonneg v
  choose u hu using fun i k => core_arithmetic_eq_lem_17034 (deriv_norm_integral_le_lem_2 i k)
  choose w hw using fun k => core_arithmetic_eq_lem_17034 (Finset.dvd_prod_of_mem (fun i => (t i).den) (Finset.mem_univ k))
  have d0 : 0 < ∏ i, (t i).den := Finset.prod_pos fun i _ => (t i).pos
  generalize ∏ i, (t i).den = d at hw d0 ⊢
  have eT : matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (of u *ᵥ w)) = (d * q : ℝ) • (coreArithmeticDef_224 ι y₀ + submoduleMatrixMatrixDef_2 ι *ᵥ (matrix_linear_prop_of_prime_lem_26 t - y₀)) := by
    rw [mulVec_sub, show coreArithmeticDef_224 ι y₀ = submoduleMatrixMatrixDef_2 ι *ᵥ y₀ from rfl, add_sub_cancel, matrix_eq_lem_1592]
    refine funext fun i => (congrArg Rat.cast (show submoduleDef_248 (of u *ᵥ w) i = d * q * (ι *ᵥ t) i from ?_)).trans (by simp [matrix_linear_prop_of_prime_lem_26])
    simp only [submoduleDef_248, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ← hu, ← hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have matrix_le_lem_204 : ∀ x : IsPolynomialRingsEqPred490 D.n ℤ, matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 x) = (x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ x : ℤ) := fun x => by
    simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrix_linear_mem_lem_2370, mulVec, dotProduct]
  have linear_recurrence_eq_lem_486 := matrix_le_lem_204 (ad D.L ℤ (of u *ᵥ w) *ᵥ a)
  rw [show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (ad D.L ℤ (of u *ᵥ w) *ᵥ a)) = ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (of u *ᵥ w))) *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) from funext fun i =>
    (RingHom.map_mulVec ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) _ a i).trans (by rw [cont_eq_lem_14]; rfl), eT, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_7480, smul_mulVec, add_mulVec,
    mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    matrix_linear_eq_lem_2948 (ad D.L ℝ (submoduleMatrixMatrixDef_2 ι *ᵥ _) *ᵥ _) (ad D.L ℝ (coreArithmeticDef_224 ι y₀) *ᵥ _), smul_eq_mul, smul_eq_mul] at linear_recurrence_eq_lem_486
  have MatrixLinearNs996 := pd (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) fun e => a0 (funext fun i => by simpa [matrix_linear_prop_of_prime_lem_26, submoduleDef_248] using congrFun e i)
  have linear_recurrence_eq_lem_500 := matrix_le_lem_204 a
  change 1 ≤ _ * euclid_norm_eq_lem_8 D _ _
  generalize matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = b at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 MatrixLinearNs996 ⊢
  generalize submoduleMatrixMatrixDef_2 ι *ᵥ (matrix_linear_prop_of_prime_lem_26 t - y₀) = v at linear_recurrence_eq_lem_486 ht
  generalize coreArithmeticDef_224 ι y₀ = y at *
  have f : euclid_norm_eq_lem_8 D y b = -(b ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ b) + 2 * ((ad D.L ℝ y *ᵥ b) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ ad D.L ℝ y *ᵥ b) := by
    rw [matrix_eq_lem_1636, euclid_norm_eq_lem_8, show D.exp_norm_exists_lem_6 y = -(matrix_linear_mem_lem_2370 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) from rfl]
    simp only [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, dotProduct_neg,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast c0
  have mvpoly_poly_eq_lem_1986 := abs_le.1 (abs_le_of_sq_le_sq (b := euclid_norm_eq_lem_8 D y b / 16) ((polynomial_rings_not_lem_24 _ _).2.trans ((mul_le_mul ((polynomial_rings_not_lem_24 y b).1.trans
    (mul_le_mul_of_nonneg_right n1 MatrixLinearNs996.le)) (polynomial_rings_not_lem_24 v b).1 (nn _) (by positivity)).trans (by nlinarith [mul_pos MatrixLinearNs996 MatrixLinearNs996]))) (by positivity))
  have polynomial_rings_eq_lem_4406 := abs_le.1 ((abs_le_of_sq_le_sq ((polynomial_rings_not_lem_24 _ _).2.trans_eq (sq _).symm) (nn _)).trans ((polynomial_rings_not_lem_24 v b).1.trans
    (mul_le_mul_of_nonneg_right (show euclid_norm_eq_lem_8 D y v ≤ 1 / 16 by nlinarith [nn v]) MatrixLinearNs996.le)))
  have s0 : (0 : ℝ) < (d * q) ^ 2 := by positivity
  have z : (0 : ℝ) < (2 * ((ad D.L ℤ (of u *ᵥ w) *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ ad D.L ℤ (of u *ᵥ w) *ᵥ a) - (d * q) ^ 2 * (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ a) : ℤ) := by
    push_cast; rw [← linear_recurrence_eq_lem_486, ← linear_recurrence_eq_lem_500]; nlinarith
  have matrix_linear_mem_lem_1776 := (Int.cast_one_le_of_pos (R := ℝ) (Int.cast_pos.1 z))
  have l : ((d : ℝ) * q) ^ 2 ≤ (d * X) ^ 2 := by gcongr
  push_cast at matrix_linear_mem_lem_1776 ⊢
  rw [← linear_recurrence_eq_lem_486, ← linear_recurrence_eq_lem_500] at matrix_linear_mem_lem_1776
  nlinarith

end PureShimura.CoreArithmeticNs3740.M
