import Proofs.ArtinGalois.AMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
variable {n r : ℕ} {L : MatrixMatrixSumStruct n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : IsPolynomialRingsEqPred490 n ℝ}

theorem polynomial_rings_eq_lem_4386 (cm : CombinatoricsGraphNs366 E) (σ : LinearRecurrenceNs94) {a : ℂ} (m : a ∈ E) (s : star a = a) : ((σ a).re : ℂ) = σ a :=
  conj_eq_iff_re.1 ((cm.2.2 σ a m).2.symm.trans (congrArg σ s))
theorem artin_galois_exists_lem_970 {y z : IsPolynomialRingsEqPred490 n ℝ} (a : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (b : z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y) : z ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J := (connectedComponentIn_eq a).ge b

theorem IsAbsExistsPred256 {e f : Fin r → IsPolynomialRingsEqPred490 n ℂ} {c : Fin r → ℂ} (t : CoreArithmeticNs1322 L E A e f c) (cm : CombinatoricsGraphNs366 E) {i : Fin r} (Ne : ArtinGaloisNs2240 L (e i))
    (Nf : ArtinGaloisNs2240 L (f i)) {x l : ℂ} (x1 : x ∈ E) (core_arithmetic_le_lem_5742 : star x = x) (l1 : l ∈ E) (sqrtNormIntegralDef : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ) (c' : Fin r → ℂ), CoreArithmeticNs1322 L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
      (∀ v ∈ CoreArithmeticNs2152 L e f, g v ∈ CoreArithmeticNs2152 L e f) ∧ CoreArithmeticNs2152 L e f ≤ CoreArithmeticNs2152 L (g ∘ e) (g ∘ f) ∧
      g (B L (e i) (f i)) = (2 * l - 1) • B L (e i) (f i) - (2 * (x * l)) • (e i - c i • f i) ∧
      ∀ (σ : LinearRecurrenceNs94) z v (a : ℂ), B L z (S σ (e i)) = 0 → B L z (S σ (f i)) = 0 → B L z (S σ v) = a • S σ v →
        B L z (S σ (g v)) = a • S σ (g v) := by
  have hf : B L (B L (e i) (f i)) (f i) = -(2 : ℂ) • f i := by rw [t.coreArithmeticDef_20, t.two]; simp
  obtain ⟨g, hg⟩ : ∃ g : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ, ∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v) :=
    ⟨X L _ ∘ₗ X L _, fun _ => rfl⟩
  have matrix_linear_eq_of_cont_lem_18 : ∀ u v, g (B L u v) = B L (g u) (g v) := fun u v => by rw [hg, hg, hg, artin_galois_eq_lem_10124 (Ne.smul _), artin_galois_eq_lem_10124 (Nf.smul _)]
  have h_step_hyp_1028 : ∀ v, ArtinGaloisNs846 E v → ArtinGaloisNs846 E (g v) := fun v a =>
    by rw [hg]; exact artin_galois_eq_lem_8636 ((t.supp_coeff_eq_lem_2 i).smul (mul_mem (t.IsSumEqPred54 i cm) x1)) (artin_galois_eq_lem_8636 ((t.polynomial_rings_mem_lem_312 i).smul (mul_mem x1 l1)) a)
  have inj : ∀ w v, ArtinGaloisNs2240 L w → X L w v = 0 → v = 0 := fun w v N z => by
    have := artin_galois_eq_lem_10 (N.smul (-1)) v
    rwa [neg_one_smul, neg_neg, z, map_zero, eq_comm] at this
  have : ∀ j, ∃ s : ℂ, S val_lt_lem_128 (g (e j)) = s • g (f j) := fun j => by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, X L (x • e i) (X L ((x * l * c i) • f i) (f j)) = s • g (f j) := by
      rw [hg]
      obtain rfl | d := eq_or_ne i j
      exacts [⟨_, (core_arithmetic_eq_of_matrix_lem_356 rfl hf hl (t.artinGaloisDef_18 i)).1⟩, artin_galois_eq_lem_6348 rfl hf hl Nf (t.coreArithmeticDef_570 i j d) (t.coreArithmeticDef_20 j i)]
    refine ⟨c j * s, ?_⟩
    rw [hg (e j), mvpoly_poly_abs_eq_lem_34, mvpoly_poly_abs_eq_lem_34, artin_galois_eq_lem_8172, artin_galois_eq_lem_8172, t.polynomial_rings_eq_lem_2330, t.polynomial_rings_eq_lem_2330, t.sf, poly_ideal_mem_lem_2, poly_ideal_mem_lem_2, star_mul', star_mul', core_arithmetic_le_lem_5742, sqrtNormIntegralDef, t.sumDef, smul_smul, smul_smul,
      mul_right_comm, mul_inv_cancel₀ (t.coeff_eq_lem_2 i), one_mul, map_smul, map_smul, hs, smul_smul]
  choose c' hc using this
  have polynomial_rings_mem_lem_312 := fun a : ℂ => (CoreArithmeticNs2152 L e f).smul_mem a (submodule_mem_lem_332 i)
  have supp_coeff_eq_lem_2 := fun a : ℂ => (CoreArithmeticNs2152 L e f).smul_mem a (submodule_le_lem_174 i)
  refine ⟨g, c', ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => h_step_hyp_1028 _ (t.polynomial_rings_mem_lem_312 j),
    fun j => h_step_hyp_1028 _ (t.supp_coeff_eq_lem_2 j), hc, fun a b => ?_, fun a b d => ?_⟩, matrix_linear_eq_of_cont_lem_18, fun v a => Set.mem_of_eq_of_mem (hg v) (mvpoly_poly_mem_lem_184 matrix_linear_mem_lem_2038 (supp_coeff_eq_lem_2 _) (mvpoly_poly_mem_lem_184 matrix_linear_mem_lem_2038 (polynomial_rings_mem_lem_312 _) a)),
    fun v a => ?_, (hg _).trans (core_arithmetic_eq_of_matrix_lem_356 rfl hf hl (t.artinGaloisDef_18 i)).2, fun σ z v a matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 => ?_⟩
  · simp only [Function.comp, ← matrix_linear_eq_of_cont_lem_18, t.he, map_smul]
  · simp only [Function.comp, ← matrix_linear_eq_of_cont_lem_18, t.coreArithmeticDef_570 a b d, map_zero]
  · have : g _ ∈ CoreArithmeticNs2152 L (g ∘ e) (g ∘ f) := core_arithmetic_prop_lem_1694 (artin_galois_prop_lem_1438 matrix_linear_eq_of_cont_lem_18 matrix_linear_mem_lem_2038) (fun j => ⟨submodule_mem_lem_332 j, submodule_le_lem_174 j⟩)
      (mvpoly_poly_mem_lem_184 matrix_linear_mem_lem_2038 (neg_mem (polynomial_rings_mem_lem_312 (x * l))) (mvpoly_poly_mem_lem_184 matrix_linear_mem_lem_2038 (neg_mem (supp_coeff_eq_lem_2 (c i * x))) a))
    rwa [hg, artin_galois_eq_lem_10 (Ne.smul _), artin_galois_eq_lem_10 (Nf.smul _)] at this
  · rw [hg, mvpoly_poly_abs_eq_lem_34, mvpoly_poly_abs_eq_lem_34, artin_galois_eq_lem_4146 (by rw [artin_galois_eq_lem_8172, map_smul, matrix_linear_ne_zero_lem_38, smul_zero]), artin_galois_eq_lem_4146 (by rw [artin_galois_eq_lem_8172, map_smul, matrix_linear_mem_lem_1776, smul_zero]), matrix_linear_mem_lem_616,
      map_smul (X L _), map_smul (X L _)]

section
variable (cm : CombinatoricsGraphNs366 E) (P : MatrixLinearNs946 L J E A ⊤) (σ : LinearRecurrenceNs94) (i : Fin r)
theorem artin_galois_eq_lem_10008 (j : Fin r) : B L (S σ (B L (P.e i) (P.f i))) (S σ (P.e j)) = (A j i : ℂ) • S σ (P.e j) := by
  rw [← matrix_eq_lem_1498, (det_eq_lem_342 P).he, artin_galois_eq_lem_8172, map_intCast]
theorem artin_galois_exists_lem_314 : B L (S σ (B L (P.e i) (P.f i))) (S σ (P.f i)) = -(2 : ℂ) • S σ (P.f i) := by
  rw [← matrix_eq_lem_1498, (det_eq_lem_342 P).coreArithmeticDef_20, (det_eq_lem_342 P).two, artin_galois_eq_lem_8172, map_neg, map_intCast]; simp
include cm
theorem core_arithmetic_prop_lem_2588 {y : IsPolynomialRingsEqPred490 n ℝ} (hy : y ∈ matrix_linear_nonempty_lem_12 L) (a : ∀ z ∈ CoreArithmeticNs2152 L P.e P.f, B L (mvpoly_poly_eq_lem_10 y) (S σ z) = B L (mvpoly_poly_eq_lem_10 J) (S σ z)) (m : P.μ σ i ≠ 0) :
    (P.μ σ i : ℂ) ^ 2 = 1 ∧ 0 < (σ (P.c i)).re ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * (σ (P.c i)).re * q ^ 2 = 1 → ∃ y' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y,
      mvpoly_poly_eq_lem_10 y' = mvpoly_poly_eq_lem_10 y + (P.μ σ i * I / 2) • ((p - 1 : ℂ) • S σ (B L (P.e i) (P.f i)) -
        (2 * q : ℂ) • (S σ (P.e i) - ((σ (P.c i)).re : ℂ) • S σ (P.f i))) := by
  have t := det_eq_lem_342 P
  have rc := polynomial_rings_eq_lem_4386 cm σ (t.IsSumEqPred54 i cm) (t.sumDef i)
  exact core_arithmetic_prop_lem_2390 hy (matrix_eq_lem_1498 σ (P.e i) (P.f i)).symm (by rw [artin_galois_eq_lem_10008, t.two]; simp) (artin_galois_exists_lem_314 P σ i) (by rw [(t.polynomial_rings_mem_lem_312 i).matrix_linear_eq_lem_2540 cm, t.polynomial_rings_eq_lem_2330, artin_galois_eq_lem_8172, rc])
    (by rw [((t.polynomial_rings_mem_lem_312 i).matrix_linear_le_of_matrix_lem_2 (t.supp_coeff_eq_lem_2 i)).matrix_linear_eq_lem_2540 cm, t.mvpolyPolyDef_12, map_neg]) (by rw [a _ (submodule_mem_lem_332 i), matrix_linear_eq_lem_5466]) (by rw [a _ (submodule_le_lem_174 i), artin_galois_eq_lem_6832 P cm]) (artin_galois_exists_lem_728 (t.tensorLiouvilleDef_12 i))
    (fun z => (map_ne_zero σ).2 (t.coeff_eq_lem_2 i) (by rw [← rc, z, ofReal_zero])) m
theorem core_arithmetic_eq_lem_18356 (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (m1 : (P.μ σ i : ℂ) ^ 2 = 1) : ArtinGaloisNs2240 L (P.e i) ∧ ArtinGaloisNs2240 L (P.f i) := by
  have t := det_eq_lem_342 P
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans m1) with k | k
  · have a := (matrix_linear_eq_zero_lem_726 matrix_eq_zero_lem_168 ((artin_galois_eq_lem_6832 P cm σ i).trans (by rw [k, mul_one]))).val_lt_lem_128 σ.symm
    rw [artin_galois_eq_lem_2466] at a
    have b := (a.val_lt_lem_128 val_lt_lem_128).smul (P.c i)
    rw [t.sf, smul_inv_smul₀ (t.coeff_eq_lem_2 i)] at b
    exact ⟨b, a⟩
  · have a := (matrix_linear_eq_zero_lem_726 matrix_eq_zero_lem_168 ((matrix_linear_eq_lem_5466 P σ i).trans (by rw [k, mul_neg_one]))).val_lt_lem_128 σ.symm
    rw [artin_galois_eq_lem_2466] at a
    have b := (a.val_lt_lem_128 val_lt_lem_128).smul (P.c i)⁻¹
    rw [t.polynomial_rings_eq_lem_2330, inv_smul_smul₀ (t.coeff_eq_lem_2 i)] at b
    exact ⟨a, b⟩
open Classical in
theorem matrix_linear_eq_of_matrix_lem_4 {c : ℂ} (IsSumEqPred54 : c ∈ E) (cr : star c = c) (c1 : 0 < (σ c).re) (T : Finset LinearRecurrenceNs94) : ∃ x ∈ E, ∃ l ∈ E, star x = x ∧ star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if CoreArithmeticNs226 E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  obtain ⟨θ, h_le_hyp_7984, -, h_step_hyp_47404, h_step_hyp_20378, -⟩ := norm_lt_of_prime_lem cm
  have rc := fun σ => polynomial_rings_eq_lem_4386 cm σ IsSumEqPred54 cr
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ : ∃ x ∈ E, star x = x ∧ 1 < (σ c).re * (σ x).re ^ 2 ∧
      ∀ ρ ∈ T, ¬ CoreArithmeticNs226 E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
    obtain ⟨s, q, a, b⟩ := artin_galois_exists_lem_670 T (fun σ => (σ θ).re) (fun σ => (σ c).re) (t₀ := (σ θ).re) c1
    have k : ∀ σ : LinearRecurrenceNs94, (σ (s / (θ - q))).re = s / ((σ θ).re - q) := fun σ => by
      rw [map_div₀, map_sub, map_ratCast, map_ratCast, ← polynomial_rings_eq_lem_4386 cm σ h_le_hyp_7984 h_step_hyp_47404]; norm_cast
    exact ⟨s / (θ - q), div_mem (SubfieldClass.ratCast_mem E s) (sub_mem h_le_hyp_7984 (SubfieldClass.ratCast_mem E q)),
      by rw [star_div₀, star_sub, h_step_hyp_47404, star_ratCast, star_ratCast], by rwa [k], fun ρ m p => by
        rw [k]; exact b ρ m fun z => p (h_step_hyp_20378 _ _ (by rw [← polynomial_rings_eq_lem_4386 cm ρ h_le_hyp_7984 h_step_hyp_47404, ← polynomial_rings_eq_lem_4386 cm σ h_le_hyp_7984 h_step_hyp_47404, z]))⟩
  have convexMeasureDef_866 := fun σ => polynomial_rings_eq_lem_4386 cm σ x1 core_arithmetic_le_lem_5742
  obtain ⟨l, l1, sqrtNormIntegralDef, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem IsSumEqPred54 (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, core_arithmetic_le_lem_5742, cr], inv_mul_cancel₀ fun z =>
      core_arithmetic_le_lem_5916.ne (ofReal_injective (by push_cast; rw [rc, convexMeasureDef_866, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨x, x1, l, l1, core_arithmetic_le_lem_5742, sqrtNormIntegralDef, hl, fun ρ m ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, convexMeasureDef_866, polynomial_rings_eq_lem_4386 cm ρ l1 sqrtNormIntegralDef]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ IsSumEqPred54 cr, ← p _ x1 core_arithmetic_le_lem_5742] at core_arithmetic_le_lem_5916
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (core_arithmetic_le_lem_306 ρ m p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
end

theorem mvpoly_poly_eq_lem (cm : CombinatoricsGraphNs366 E) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (P : MatrixLinearNs946 L J E A ⊤) (F : P.Full) (σ₀ : LinearRecurrenceNs94) (i : Fin r) :
    ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ P' : MatrixLinearNs946 L J' E A ⊤, P'.Full ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ CoreArithmeticNs226 E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn matrix_eq_zero_lem_168, P, F, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, h_le_hyp_7984, -, h_step_hyp_47404, h_step_hyp_20378, T, T1, MatrixLinearNs352⟩ := norm_lt_of_prime_lem cm
  have t := det_eq_lem_342 P
  replace F : SchemesCurvesStruct258 L E P.e P.f := F
  have rc := fun σ => polynomial_rings_eq_lem_4386 cm σ (t.IsSumEqPred54 i cm) (t.sumDef i)
  obtain ⟨m1, c1, -⟩ := core_arithmetic_prop_lem_2588 cm P σ₀ i matrix_eq_zero_lem_168 (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := core_arithmetic_eq_lem_18356 cm P σ₀ i matrix_eq_zero_lem_168 m1
  obtain ⟨x, x1, l, l1, core_arithmetic_le_lem_5742, sqrtNormIntegralDef, hl, xl⟩ := matrix_linear_eq_of_matrix_lem_4 cm σ₀ (t.IsSumEqPred54 i cm) (t.sumDef i) c1 T
  have convexMeasureDef_866 := fun σ => polynomial_rings_eq_lem_4386 cm σ x1 core_arithmetic_le_lem_5742
  have matrix_linear_iff_lem_120 := fun σ => polynomial_rings_eq_lem_4386 cm σ l1 sqrtNormIntegralDef
  obtain ⟨g, c', t', matrix_linear_eq_of_cont_lem_18, IsConvexMeasureExistsPred54, mvpolyPolyDef_250, polyDef_88, submoduleZmodDef_2⟩ := IsAbsExistsPred256 t cm Ne Nf x1 core_arithmetic_le_lem_5742 l1 sqrtNormIntegralDef hl
  obtain ⟨ε, hε⟩ : ∃ ε : LinearRecurrenceNs94 → ℝ, ∀ σ, ε σ = if CoreArithmeticNs226 E σ σ₀ then -1 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : LinearRecurrenceNs94 → IsPolynomialRingsEqPred490 n ℂ, ∀ σ, Δ σ = (P.μ σ i * I / 2) •
    ((ε σ : ℂ) • S σ (g (B L (P.e i) (P.f i))) - S σ (B L (P.e i) (P.f i))) := ⟨_, fun _ => rfl⟩
  have hW := artin_galois_mem_lem_134 (L := L) (submodule_mem_lem_332 (e := P.e) (f := P.f) i) (submodule_le_lem_174 i)
  have off : ∀ σ ∈ T, ∀ T' ⊆ T, σ ∉ T' → ∀ z ∈ CoreArithmeticNs2152 L P.e P.f, B L (mvpoly_poly_eq_lem_10 J + ∑ ρ ∈ T', Δ ρ) (S σ z) = B L (mvpoly_poly_eq_lem_10 J) (S σ z) :=
    fun σ m T' s d z w => by
      rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
      intro ρ k
      have p : ¬ CoreArithmeticNs226 E ρ σ := fun p => d (MatrixLinearNs352 ρ (s k) σ m (p θ h_le_hyp_7984 h_step_hyp_47404) ▸ k)
      simp only [hΔ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, t.polynomialRingsDef_124 F p hW w, t.polynomialRingsDef_124 F p (IsConvexMeasureExistsPred54 _ hW) w,
        smul_zero, sub_zero]
  have ind : ∀ T' ⊆ T, ∃ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 J + ∑ σ ∈ T', Δ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn matrix_eq_zero_lem_168, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := ih s
      rw [Finset.sum_insert d, add_left_comm, ← y2, hΔ, add_comm]
      by_cases z : P.μ σ i = 0
      · exact ⟨y, core_arithmetic_le_lem_1694, by simp [z]⟩
      obtain ⟨y', a, b⟩ := (core_arithmetic_prop_lem_2588 cm P σ i (connectedComponentIn_subset _ _ core_arithmetic_le_lem_1694) (by rw [y2]; exact off σ m T' s d) z).2.2 _ _
        (xl σ m _ (hε σ)).1 (xl σ m _ (hε σ)).2
      refine ⟨y', artin_galois_exists_lem_970 core_arithmetic_le_lem_1694 a, b.trans ?_⟩
      push_cast
      simp only [polyDef_88, map_sub, artin_galois_eq_lem_8172, map_mul, map_one, map_ofNat, rc, convexMeasureDef_866, matrix_linear_iff_lem_120]
      module
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := ind T subset_rfl
  have hd : ∀ σ ∈ T, ∀ j, B L (mvpoly_poly_eq_lem_10 y) (S σ (g (P.e j))) =
      (I * (P.μ σ j - if CoreArithmeticNs226 E σ σ₀ then A j i * P.μ σ i else 0 : ℤ)) • S σ (g (P.e j)) := fun σ m j => by
    have a := submoduleZmodDef_2 σ (mvpoly_poly_eq_lem_10 J - (P.μ σ i * I / 2) • S σ (B L (P.e i) (P.f i))) (P.e j) (I * P.μ σ j - P.μ σ i * I / 2 * A j i) ?_ ?_ ?_
    · have b := congrArg (fun v => S σ (g v)) (t.he j i)
      beta_reduce at b
      rw [matrix_linear_eq_of_cont_lem_18, matrix_eq_lem_1498, map_smul, artin_galois_eq_lem_8172, map_intCast] at b
      rw [y2, ← Finset.add_sum_erase T _ m, add_left_comm, map_add, LinearMap.add_apply,
        off σ m _ (T.erase_subset σ) (T.notMem_erase σ) _ (IsConvexMeasureExistsPred54 _ (submodule_mem_lem_332 j)), hΔ, hε]
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, b] at a ⊢
      split_ifs <;> push_cast <;> linear_combination (norm := module) a
    all_goals
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, artin_galois_eq_lem_10008, artin_galois_exists_lem_314, matrix_linear_eq_lem_5466, artin_galois_eq_lem_6832 P cm, t.two]
      push_cast; module
  have F' : ∀ σ, ¬ CoreArithmeticNs226 E σ (.refl ℂ) → ∀ u ∈ CoreArithmeticNs2152 L P.e P.f, ∀ v ∈ CoreArithmeticNs2152 L P.e P.f, B L (S σ (g u)) (g v) = 0 := fun σ p u a v b =>
    (t.polynomialRingsDef_124 F p (IsConvexMeasureExistsPred54 u a) (IsConvexMeasureExistsPred54 v b) :)
  have k := t'.mk' cm P.matrix_linear_le_lem_378 (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (submodule_mem_lem_332 a) _ (submodule_mem_lem_332 b),
    F' σ p _ (submodule_mem_lem_332 a) _ (submodule_le_lem_174 b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if CoreArithmeticNs226 E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (mvpolyPolyDef_250 (submodule_mem_lem_332 j))) (convex_measure_iff_lem_52.2 fun _ => trivial)
  · obtain ⟨P', a, b⟩ := k
    exact ⟨y, core_arithmetic_le_lem_1694, P', a, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
      rw [b]; exact funext fun j => by simp only [if_neg p, sub_zero]⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  replace p := h_step_hyp_20378 _ _ p
  have q : CoreArithmeticNs226 E ρ σ₀ ↔ CoreArithmeticNs226 E σ σ₀ := forall₃_congr fun u v w => by rw [p u v w]
  simp only [q]
  rcases p.IsCoreArithmeticEqPred2 cm with k | k
  · rw [(t'.polynomial_rings_mem_lem_312 j).congr k, polynomial_rings_eq_lem_2986 P k]; exact hd σ m j
  · rw [(t'.polynomial_rings_mem_lem_312 j).conj k, artin_galois_eq_lem_8808 P k]
    refine (artin_galois_ne_zero_lem_696 (hd σ m j)).trans (congrArg (fun a : ℤ => (I * a) • _) ?_)
    simp only [Pi.neg_apply]
    split_ifs <;> ring

theorem abs_sum_exists_of_deg_lem (cm : CombinatoricsGraphNs366 E) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (P : MatrixLinearNs946 L J E A ⊤) (F : P.Full) (σ₀ : LinearRecurrenceNs94) {μ : Fin r → ℤ} (w : IsMatrixLinearExistsPred280 A (P.μ σ₀) μ) :
    ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ P' : MatrixLinearNs946 L J' E A ⊤, P'.Full ∧ P'.μ σ₀ = μ ∧ ∀ σ, ¬ CoreArithmeticNs226 E σ σ₀ → P'.μ σ = P.μ σ := by
  obtain ⟨m, o, rfl⟩ := w
  induction o with
  | z => exact ⟨J, mem_connectedComponentIn matrix_eq_zero_lem_168, P, F, by simp, fun _ _ => rfl⟩
  | s m i _ ih =>
    obtain ⟨y, core_arithmetic_le_lem_1694, P', a, b, c⟩ := ih
    obtain ⟨z, matrix_linear_mem_lem_1776, P'', a', b', c'⟩ := mvpoly_poly_eq_lem cm (connectedComponentIn_subset _ _ core_arithmetic_le_lem_1694) P' a σ₀ i
    refine ⟨z, artin_galois_exists_lem_970 core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776, P'', a', funext fun j => ?_, fun σ p => (c' σ p).trans (c σ p)⟩
    rw [b', b, vecMul_transpose, mulVec_add, ← sub_sub]
    exact congrArg _ (dotProduct_single (A j) _ i).symm

theorem move : PolynomialRingsStruct36 := fun n L J matrix_eq_zero_lem_168 E r A P cm F μ w h => by
  classical
  obtain ⟨θ, h_le_hyp_7984, -, h_step_hyp_47404, h_step_hyp_20378, T, T1, MatrixLinearNs352⟩ := norm_lt_of_prime_lem cm
  have ind : ∀ T' ⊆ T, ∃ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ P' : MatrixLinearNs946 L y E A ⊤, P'.Full ∧ ∀ σ ∈ T, P'.μ σ = if σ ∈ T' then μ σ else P.μ σ :=
    fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn matrix_eq_zero_lem_168, P, F, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, core_arithmetic_le_lem_1694, P', a, b⟩ := ih s
      obtain ⟨z, matrix_linear_mem_lem_1776, P'', a', b', c'⟩ := abs_sum_exists_of_deg_lem cm (connectedComponentIn_subset _ _ core_arithmetic_le_lem_1694) P' a σ (μ := μ σ)
        (by rw [b σ m, if_neg d]; exact w σ)
      refine ⟨z, artin_galois_exists_lem_970 core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776, P'', a', fun ρ k => ?_⟩
      obtain rfl | e := eq_or_ne ρ σ
      · rw [b', if_pos (Finset.mem_insert_self _ _)]
      · simp only [c' ρ fun p => e (MatrixLinearNs352 ρ k σ m (p θ h_le_hyp_7984 h_step_hyp_47404)), b ρ k, Finset.mem_insert, e, false_or]
  obtain ⟨y, core_arithmetic_le_lem_1694, P', a, b⟩ := ind T subset_rfl
  refine ⟨y, core_arithmetic_le_lem_1694, P', a, funext fun ρ => ?_⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  rcases (h_step_hyp_20378 _ _ p).IsCoreArithmeticEqPred2 cm with k | k
  · rw [polynomial_rings_eq_lem_2986 P' k, b σ m, if_pos m]
    exact neg_injective ((h σ (σ.trans val_lt_lem_128) fun _ _ => rfl).symm.trans (h ρ _ fun u v => congrArg star (k u v).symm))
  · rw [artin_galois_eq_lem_8808 P' k, b σ m, if_pos m, h σ ρ k]

end PureShimura.LT.A
