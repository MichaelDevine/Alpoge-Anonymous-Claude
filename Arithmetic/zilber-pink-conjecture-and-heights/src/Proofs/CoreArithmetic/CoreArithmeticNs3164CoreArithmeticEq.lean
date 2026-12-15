import Proofs.CoreArithmetic.CoreArithmeticNs3164NormIntegralEq
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CoreArithmeticNs3164
open Matrix NumberField Finset CoreArithmeticNs1486
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open E (AlgClosureLoc10)
variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q : ℕ} {s : CoreArithmeticNs1540 i c q}
set_option maxHeartbeats 800000 in
theorem core_arithmetic_eq_lem_16960 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] [CombinatoricsGraphNs140] (matrix_linear_eq_lem_10632 : PureShimura.CoreArithmeticNs2568.T.IsDiscrFinrankExistsPred2) (artin_galois_eq_lem_6736 : PureShimura.CoreArithmeticNs2568.T.PolynomialRingsStruct412) (artin_galois_eq_lem_1714 : PureShimura.CoreArithmeticNs2568.T.normSumDef_14) (la : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred96) (lb : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred354) (convexMeasureDef_642 : IsIdealPrimeValExistsPred) (h_step_hyp_11440 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred396) (artin_galois_exists_lem_670 : CoreArithmeticNs1770) (card_eq_lem_106 : IsCoprimeNormIffPred) : PureShimura.CoreArithmeticNs2568.T.IsFinrankExistsPred100 := by
  intro D D' c f
  by_cases h_step_hyp_36044 : W.IsPolynomialRingsNeZeroPred D
  swap
  · exact ⟨0, 0, fun _ _ => ⟨0, fun _ _ s => (h_step_hyp_36044 s.hy.1).elim⟩⟩
  obtain ⟨IsCoreArithmeticLtPred24, matrix_linear_eq_lem_10632⟩ := matrix_linear_eq_lem_10632 D h_step_hyp_36044 f
  obtain ⟨c₁, hc⟩ : ∃ x, x = IsCoreArithmeticLtPred24 + c + f + 2 := ⟨_, rfl⟩
  have h_eq_hyp_6000 := PureShimuraBounds.T.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 hc.le
  obtain ⟨IsMatrixLinearExistsPred476, artin_galois_eq_lem_6736⟩ := artin_galois_eq_lem_6736 c₁
  obtain ⟨Cb, artin_galois_eq_lem_1714⟩ := artin_galois_eq_lem_1714 c₁
  obtain ⟨a₁, la⟩ := la c₁
  obtain ⟨a₂, lb⟩ := lb c₁
  obtain ⟨a₃, h_step_hyp_11440⟩ := h_step_hyp_11440 c₁
  refine ⟨c₁, a₁ + a₂ + a₃, fun C hC => ?_⟩
  obtain ⟨x₁, la⟩ := la C (by omega)
  obtain ⟨x₂, lb⟩ := lb C (by omega)
  obtain ⟨x₃, h_step_hyp_11440⟩ := h_step_hyp_11440 C (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (2 * c₁).factorial + IsCoreArithmeticLtPred24 := ⟨_, rfl⟩
  have h_eq_hyp_7872 := PureShimuraBounds.T.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 h₁.le
  obtain ⟨C', hC'⟩ : ∃ x, x = x₁ + x₂ + 4 * C + 1 + (e₁ + (e₁ + 1 + 1) * Cb) * (IsMatrixLinearExistsPred476 + Cb + 1) := ⟨_, rfl⟩
  have h_eq_hyp_1396 := PureShimuraBounds.T.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 hC'.le
  refine ⟨C', fun i q s τ hf => ?_⟩
  obtain ⟨h_step_hyp_52440, _, polynomial_rings_eq_lem_3844⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨D₁, artin_galois_exists_lem_488, n1, hqb, ⟨b₀⟩⟩ := matrix_linear_eq_lem_10632 i.F s.ε s.fl.1 hf (fun x y => (s.fl.2.2.2.1 x y).2) s.det_le_lem_16.1.fa.1 (fun z =>
    s.det_le_lem_16.1.mu.2.2.2.1 (by rw [← s.det_le_lem_16.1.fa.2.1, z, zero_mul, zero_mulVec])) s.det_le_lem_16.1.fa.2.2.1 s.det_le_lem_16.1.fa.2.2.2
  obtain ⟨q₀, hq₀⟩ : ∃ x, x = q * (2 * c₁).factorial * artin_galois_exists_lem_488 := ⟨_, rfl⟩
  have q0 : 0 < q₀ := hq₀ ▸ mul_pos (mul_pos s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.1 (Nat.factorial_pos _)) b₀.complexAnalyticDef_134.2.1
  have qq : q ∣ q₀ := hq₀ ▸ (dvd_mul_right _ _).mul_right _
  have b := mono b₀ (hq₀ ▸ dvd_mul_left _ _) q0
  obtain ⟨δ, w, t, δ₀, m, h_step_hyp_59176, zmodZmodDef_172, h_eq_hyp_8010, co, m0, hm, abs_lt_lem_58, matrix_linear_mem_lem_514, tb⟩ := artin_galois_eq_lem_1714 D D' D₁ i c q q₀ s τ b qq (by omega) (by omega) (artin_galois_eq_lem_5126 τ)
  replace artin_galois_eq_lem_6736 := artin_galois_eq_lem_6736 D D' D₁ i c q q₀ s τ b δ w δ₀ (hq₀ ▸ mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.2 b₀.complexAnalyticDef_134.2.2.2.1)) (by omega)
    zmodZmodDef_172 h_eq_hyp_8010 co
  obtain ⟨q₁, hq₁⟩ : ∃ x, x = (q₀ * m) ^ (IsMatrixLinearExistsPred476 + Cb + 1) := ⟨_, rfl⟩
  have witt_subspace_eq_lem_336 : 0 < q₁ := by rw [hq₁]; positivity
  have dq : ∀ k, k ≤ IsMatrixLinearExistsPred476 + Cb + 1 → q₀ ^ k ∣ q₁ := fun k h =>
    hq₁ ▸ (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _).trans (pow_dvd_pow _ h)
  have d1 : q₀ ∣ q₁ := pow_one q₀ ▸ dq 1 (by omega)
  have nb : ∀ l : CoreArithmeticInjNs2, ‖((q₀ * m : ℕ) : ℚ_[l]) ^ Cb‖⁻¹ ≤ (l.1 : ℝ) ^ q₁.factorization l := fun l => by
    rw [← Nat.cast_pow, norm_integral_eq_of_measurable_lem l (by positivity), inv_inv]
    exact pow_le_pow_right₀ (sum_le_lem_8 l).le ((Nat.factorization_le_iff_dvd (by positivity) witt_subspace_eq_lem_336.ne').2
      (hq₁ ▸ pow_dvd_pow _ (by omega)) l)
  have pd : ∀ (l : CoreArithmeticInjNs2) x k, x ≤ k * q₁.factorization l → l.1 ^ x ∣ q₁ ^ k := fun l x k h => (pow_dvd_pow _ h).trans (by
    rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)
  have om : ∀ l ∈ τ.𝓛, ¬ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 → τ.a l ≤ 2 * C * q₁.factorization l :=
    fun l m h => by_contra fun k => h (by
      obtain ⟨-, -, -, abelianHeightsDef_526, r1, -⟩ := τ.pl l m
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (sum_le_lem_8 l).le (by omega : _ ≤ 2 * τ.a l - 2 + 1)) abelianHeightsDef_526.le).trans_lt ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_lt_of_lt_one_left (one_pos.trans (sum_le_lem_8 l)) r1)
  classical
  let τ' : CoreArithmeticNs1994 s := { τ with
    𝓛 := τ.𝓛.filter fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1
    pl := fun l m => τ.pl l (mem_filter.1 m).1 }
  have matrix_linear_mem_lem_432 : ∀ l : CoreArithmeticInjNs2, convexMeasureDef_662 l t ∈ G D₁.L ℚ_[l] ⊓ sum_iff_lem {(convexMeasureDef_662 l δ).1, (convexMeasureDef_662 l w).1} := fun l => ⟨((card_eq_lem_106 D₁).1 t matrix_linear_mem_lem_514.1.1).1 l, submodule_exists_lem_18.2 (by
    have k : ∀ a : MatrixLinearNs1452 D₁.n, a.1 ∈ ({δ.1, w.1} : Set _) → (convexMeasureDef_662 l a).1 * (convexMeasureDef_662 l t).1 = (convexMeasureDef_662 l t).1 * (convexMeasureDef_662 l a).1 := fun a h => by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show a * t = t * a from Units.ext (submodule_exists_lem_18.1 matrix_linear_mem_lem_514.2 _ h)]
    rintro _ (rfl | rfl)
    exacts [k δ (Or.inl rfl), k w (Or.inr rfl)])⟩
  have key : ∀ l : CoreArithmeticInjNs2, ∃ (IsMatrixLinearExistsPred212 : PolynomialRingsNs2040 D₁.n l) (K' P : _) (e : _) (x I J : ℕ), CoreArithmeticNs3500 D₁.L K' P (convexMeasureDef_662 l δ) (convexMeasureDef_662 l w) IsMatrixLinearExistsPred212 e x I J ∧
      l.1 ^ x ∣ q₁ ^ C' * τ'.N ^ 2 ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧ (¬ τ.B → IsMatrixLinearExistsPred212 = convexMeasureDef_662 l t) ∧
      (l ∈ τ'.𝓛 → ∃ d : ArtinGaloisNs1516 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (convexMeasureDef_662 l δ) (convexMeasureDef_662 l w) IsMatrixLinearExistsPred212, 0 < x ∧ K' = d.K' ∧ P = d.P C ∧
        e = d.e ∧ I * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * J ∧
        b.PolynomialRingsNs1332 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x) ∧ (l ∉ τ'.𝓛 → (τ.B → IsMatrixLinearExistsPred212 = 1) ∧ K' = PolynomialRingsNs1298 D₁.L l ∧
        P = IsMvpolyPolyTotDegEqZeroPred2 D₁.L (polynomialRingsDef_1212 l) (l.1 ^ (3 * x))⁻¹ ∧ e = 0 ∧ I = 1 ∧ J = 1) := fun l => by
    by_cases artin_galois_le_lem_818 : l ∈ τ'.𝓛
    · have m' := (mem_filter.1 artin_galois_le_lem_818).1
      have a0 := (τ.pl l m').2.1
      obtain ⟨-, t₀, d, -, abs_exists_lem_148⟩ := artin_galois_eq_lem_6736 l m' (q₁.factorization l) (by
        simpa using (Nat.factorization_le_iff_dvd (by positivity) witt_subspace_eq_lem_336.ne').2 (dq IsMatrixLinearExistsPred476 (by omega)) l)
      have val_iff_lem_160 : ∀ x, x ≤ C' → l.1 ^ (2 * τ.a l + x * q₁.factorization l) ∣ q₁ ^ C' * τ'.N ^ 2 := fun x h => by
        rw [add_comm, pow_add, pow_mul' _ 2]
        exact mul_dvd_mul (pd l _ _ (Nat.mul_le_mul_right _ h)) (pow_dvd_pow_of_dvd (dvd_prod_of_mem _ artin_galois_le_lem_818) 2)
      have up : ∀ x J, x ≤ C' → l.1 ^ (x * q₁.factorization l) * J ≤ l.1 ^ (C' * q₁.factorization l) * J := fun x J h =>
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right l.2.pos (Nat.mul_le_mul_right _ h))
      by_cases hB : τ.B
      · obtain ⟨I, J, lo, matrix_linear_le_lem_368⟩ := lb _ _ _ _ _ _ _ _ _ d hB
        exact ⟨_, _, _, _, _, I, J, lo, val_iff_lem_160 _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun h => (h hB).elim,
          fun _ => ⟨d, by omega, rfl, rfl, rfl, matrix_linear_le_lem_368.trans (up _ _ (by omega)), abs_exists_lem_148⟩, fun h => (h artin_galois_le_lem_818).elim⟩
      · let d' : ArtinGaloisNs1516 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (convexMeasureDef_662 l δ) (convexMeasureDef_662 l w) (convexMeasureDef_662 l t) := { d with
          IsMvpolyPolyCardExistsPred10 := ⟨d.IsMvpolyPolyCardExistsPred10.1, d.IsMvpolyPolyCardExistsPred10.2.1, d.IsMvpolyPolyCardExistsPred10.2.2.1, artin_galois_le_lem_50 (((tb l).2.2 m').2 _ _ d abs_exists_lem_148) (nb l)⟩
          tt := ⟨matrix_linear_mem_lem_432 l, fun h => (hB h).elim, d.tt.2.2⟩ }
        obtain ⟨J, lo, matrix_linear_le_lem_368⟩ := la _ _ _ _ _ _ _ _ _ d' hB
        exact ⟨_, _, _, _, _, 1, J, lo, val_iff_lem_160 _ (by omega), fun h => ((τ.pl l m').1 h).elim, fun _ => by omega, fun _ => rfl,
          fun _ => ⟨d', by omega, rfl, rfl, rfl, (one_mul _).trans_le (matrix_linear_le_lem_368.trans (up _ _ (by omega))), abs_exists_lem_148⟩, fun h => (h artin_galois_le_lem_818).elim⟩
    obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ : ∃ x, x ≤ C' * q₁.factorization l ∧ (l.1 ∣ i.p * i.p' → x = 0) ∧ (l.1 = 3 → 0 < x) ∧
        AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l.1 ^ x) (convexMeasureDef_662 l t) := by
      by_cases pp : l.1 ∣ i.p * i.p'
      · exact ⟨0, zero_le, fun _ => rfl, fun h => absurd (Nat.eq_one_of_dvd_coprimes s.hy.2.2.2.2.2.1 pp h.dvd) l.2.ne_one,
          (pow_zero (l.1 : ℝ)).symm ▸ (tb l).1 pp⟩
      refine ⟨_, le_rfl, fun h => (pp h).elim, fun h => mul_pos (by omega) (l.2.factorization_pos_of_dvd witt_subspace_eq_lem_336.ne' (Dvd.dvd.trans (by
        rw [h, hq₀]; exact ((Nat.dvd_factorial three_pos (by omega)).mul_left _).mul_right _) d1)), ?_⟩
      have := Nat.mul_le_mul_right (q₁.factorization l) (by omega : 4 * C + 1 ≤ C')
      by_cases m' : l ∈ τ.𝓛
      · have := om l m' fun h => artin_galois_le_lem_818 (mem_filter.2 ⟨m', h⟩)
        refine artin_galois_le_lem_50 ((tb l).2.2 m').1 ((mul_le_mul_of_nonneg_right (nb l) (by positivity)).trans ?_)
        rw [← pow_add]
        exact pow_le_pow_right₀ (sum_le_lem_8 l).le (by linarith)
      · exact artin_galois_le_lem_50 ((tb l).2.1 m') ((nb l).trans (pow_le_pow_right₀ (sum_le_lem_8 l).le (Nat.le_mul_of_pos_left _ (by omega))))
    by_cases hB : τ.B
    · exact ⟨1, _, _, 0, x, 1, 1, convexMeasureDef_642 _ _ _ _ _ _ _ _ (one_mem _) (artin_galois_le_lem_50 ⟨mvpoly_poly_matrix_le_lem_16, mvpoly_poly_matrix_le_lem_16⟩ (one_le_pow₀ (sum_le_lem_8 l).le)) core_arithmetic_le_lem_5916,
        (pd l _ _ x1).mul_right _, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, fun h => (h hB).elim, fun h => (artin_galois_le_lem_818 h).elim, fun _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, _, 0, x, 1, 1, convexMeasureDef_642 _ _ _ _ _ _ _ _ (matrix_linear_mem_lem_432 l) core_arithmetic_le_lem_306 core_arithmetic_le_lem_5916, (pd l _ _ x1).mul_right _, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, fun _ => rfl,
        fun h => (artin_galois_le_lem_818 h).elim, fun _ => ⟨fun h => (hB h).elim, rfl, rfl, rfl, rfl, rfl⟩⟩
  choose IsMatrixLinearExistsPred212 K' P e x I J linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 core_arithmetic_le_of_matrix_zmod_lem core_arithmetic_eq_lem_21820 using key
  choose d core_arithmetic_le_of_matrix_zmod_lem using core_arithmetic_le_of_matrix_zmod_lem
  have MatrixLinearNs996 : 0 < q₁ ^ C' * τ'.N ^ 2 := mul_pos (pow_pos witt_subspace_eq_lem_336 _) (pow_pos (prod_pos fun l _ => pow_pos l.2.pos _) _)
  obtain ⟨M, MatrixLinearNs328, M2⟩ := polynomial_rings_exists_lem_846 x MatrixLinearNs996 linear_recurrence_eq_lem_500
  have M0 := Nat.pos_of_dvd_of_pos MatrixLinearNs328 MatrixLinearNs996
  have MatrixLinearNs1644 : ∀ l : CoreArithmeticInjNs2, l.1 ∣ M ↔ 0 < x l := fun l => by rw [l.2.dvd_iff_one_le_factorization M0.ne', M2]; rfl
  have CoreArithmeticNs2580 : ∀ l : CoreArithmeticInjNs2, l ∈ M.primeFactors.subtype Nat.Prime ↔ l.1 ∣ M := fun l =>
    mem_subtype.trans ((Nat.mem_primeFactors_of_ne_zero M0.ne').trans (and_iff_right l.2))
  refine ⟨τ', q₁, ?_, ?_, ⟨⟨D₁, mono b d1 witt_subspace_eq_lem_336, M, δ, w, ⟨K', P, IsMatrixLinearExistsPred212, e, I, J, _, ⟨b.complexAnalyticDef_134.1, M0, (MatrixLinearNs1644 ⟨3, Nat.prime_three⟩).2 (linear_recurrence_eq_lem_844 _ rfl), CoreArithmeticNs2580⟩,
    fun l => (M2 l).symm ▸ linear_recurrence_eq_lem_486 l, ?_⟩, d, ⟨qq.trans d1, by omega, by omega, Nat.coprime_of_dvd fun k core_arithmetic_ne_zero_lem_632 a b =>
      ((MatrixLinearNs1644 ⟨k, core_arithmetic_ne_zero_lem_632⟩).1 a).ne' (linear_recurrence_eq_lem_320 _ b), MatrixLinearNs328⟩, ⟨h_step_hyp_59176, zmodZmodDef_172, fun a h => ⟨(abs_lt_lem_58 a h).1, core_arithmetic_eq_lem_25104 (abs_lt_lem_58 a h).2.1 (dq _ (by omega)) witt_subspace_eq_lem_336, (abs_lt_lem_58 a h).2.2⟩⟩,
    fun l m => let ⟨a, b, c, d, e, f⟩ := core_arithmetic_le_of_matrix_zmod_lem l m; ⟨(CoreArithmeticNs2580 l).2 ((MatrixLinearNs1644 l).2 a), b, c, d, e, (mem_filter.1 m).2, f.on, f.off⟩,
    fun l m => (M2 l).symm ▸ (core_arithmetic_eq_lem_21820 l m).2⟩⟩⟩
  · have CoreArithmeticNs3740 : 2 ≤ q + 2 := by omega
    have h0 : q₀ ≤ (q + 2) ^ e₁     := by
      rw [hq₀, h₁, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega) (core_arithmetic_le_lem_1066 CoreArithmeticNs3740 _)) (hqb.trans (Nat.pow_le_pow_left (by omega) _))
    refine hq₁ ▸ (artin_galois_le_of_nat_deg_lem (a :=     e₁ + (e₁ + 1 + 1) * Cb) ?_ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pow_add]
    exact Nat.mul_le_mul h0 (hm.trans (artin_galois_le_of_nat_deg_lem (matrix_linear_le_lem_944 CoreArithmeticNs3740 h0 (CoreArithmeticNs3740.trans_eq (pow_one _).symm)) _))
  · rw [CoreArithmeticNs1994.N, ← prod_filter_not_mul_prod_filter τ.𝓛 fun l => τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos witt_subspace_eq_lem_336 _) (ideal_prod_mem_of_prime_spectrum_lem_4 _ _ fun l m => pd l _ _
      ((om l (mem_filter.1 m).1 (mem_filter.1 m).2).trans (Nat.mul_le_mul_right _ (by omega)))))
  · by_cases hB : τ.B
    · obtain ⟨a, a1, a2⟩ := artin_galois_exists_lem_670 D₁ b.complexAnalyticDef_134.1 τ'.𝓛 IsMatrixLinearExistsPred212 M M0 (fun l m => (h_step_hyp_11440 _ _ _ _ _ _ _ _ _ (d l m) hB).1) fun l m => (core_arithmetic_eq_lem_21820 l m).1 hB
      exact ⟨a, a1, fun l => (linear_recurrence_eq_lem_486 l).core_arithmetic_eq_of_matrix_lem_476.2.2.1 (by rw [← M2, ← norm_integral_eq_of_measurable_lem l M0]; exact a2 l)⟩
    · exact ⟨t, matrix_linear_mem_lem_514.1, fun l => by rw [linear_recurrence_eq_lem_372 l hB, inv_mul_cancel]; exact one_mem _⟩
end PureShimura.CoreArithmeticNs2568.CoreArithmeticNs3164
