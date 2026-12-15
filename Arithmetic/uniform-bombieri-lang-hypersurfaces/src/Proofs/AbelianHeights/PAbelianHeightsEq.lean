import Proofs.PolynomialRings.UniformBoundsMatrixLinearNs556
import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.PolynomialRings.CoreArithmeticNs768PolynomialRings1956
import Proofs.ArtinGalois.ArtinGaloisNs2274ArtinGaloisMem
import Proofs.PolynomialRings.ArtinGaloisNs2274PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1380PrimePrime2
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.CoreArithmeticNs3516.P
open UniformBounds UniformBounds.CoreArithmeticNs768 MatrixLinearNs2160.MatrixLinearNs718.J ArtinGaloisNs3042 Set IsDedekindDomain
variable {k K N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]

theorem abelian_heights_eq_of_ideal_prime_lem (h_step_hyp_54108 : ValuationSubring K) [IsDiscreteValuationRing h_step_hyp_54108] {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B N] [IsFractionRing B N] (φ : h_step_hyp_54108 →+* B)
    (e : ∀ a, algebraMap B N (φ a) = algebraMap K N a) (P : Ideal B) (m : P.IsPrime) (h : P.comap φ = IsLocalRing.maximalIdeal h_step_hyp_54108) :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = h_step_hyp_54108 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible h_step_hyp_54108
  have p : φ π ∈ P := h.ge hπ.not_isUnit
  have p0 : algebraMap K N π ≠ 0 := (map_ne_zero _).2 fun z => hπ.ne_zero (Subtype.ext z)
  obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum B, v.asIdeal = P := ⟨⟨P, m, fun z => p0 (by rw [← e, Ideal.mem_bot.1 (z.le p), map_zero])⟩, rfl⟩
  have l : h_step_hyp_54108 ≤ (v.valuation N).valuationSubring.comap (algebraMap K N) := fun a u => (congrArg _ (e ⟨a, u⟩)).ge.trans (v.valuation_le_one (φ ⟨a, u⟩))
  refine ⟨(v.valuation N).valuationSubring, inferInstance, (h_step_hyp_54108.eq_of_le_of_ne_top l fun z => ?_).symm⟩
  have a : v.valuation N (algebraMap K N (π : K)⁻¹) ≤ 1 := z.ge (ValuationSubring.mem_top (π : K)⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0), ← e] at a
  exact a.not_gt ((v.valuation_lt_one_iff_mem _).2 p)

theorem InjSurjStruct [FiniteDimensional K N] [Algebra.IsSeparable K N] (h_step_hyp_54108 : ValuationSubring K) [IsDiscreteValuationRing h_step_hyp_54108] :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = h_step_hyp_54108 := by
  have := IsIntegralClosure.isDedekindDomain h_step_hyp_54108 K N (integralClosure h_step_hyp_54108 N)
  have := IsIntegralClosure.isFractionRing_of_finite_extension h_step_hyp_54108 K N (integralClosure h_step_hyp_54108 N)
  obtain ⟨P, m, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure h_step_hyp_54108 N) (IsLocalRing.maximalIdeal h_step_hyp_54108) (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  exact abelian_heights_eq_of_ideal_prime_lem h_step_hyp_54108 (algebraMap h_step_hyp_54108 (integralClosure h_step_hyp_54108 N)) (fun a => rfl) P m.isPrime h

theorem sum_eq_lem_44 [Algebra.IsAlgebraic K N] {O : ValuationSubring N} (h : MatrixLinearRingNs4 k O) : MatrixLinearRingNs4 k (O.comap (algebraMap K N)) := by
  refine ⟨(ArtinGaloisNs2274.artin_galois_mem_lem_396 O h.1 _).resolve_left fun q => ?_, fun c => (IsScalarTower.algebraMap_apply k K N c ▸ h.2 c : algebraMap K N (algebraMap k K c) ∈ O)⟩
  obtain ⟨π, p0, p1, -⟩ := MatrixLinearNs1384.PolynomialRingsNs1380.deriv_norm_eventually_lem h.1
  let _ := ((algebraMap K N).codRestrict O q).toAlgebra
  have : IsScalarTower K O N := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((Algebra.IsIntegral.isIntegral (R := K) π⁻¹).tower_top (A := O))
  have a := O.valuation_le_one y
  rw [show (y : N) = π⁻¹ from e, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0)] at a
  exact a.not_gt p1

theorem polynomial_rings_exists_of_coeff_lem_6 {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : MatrixLinearNs1134 O π) (x0 : x ≠ 0) (x1 : O.valuation x < 1) : ∃ e : ℕ, 0 < e ∧ O.valuation x = O.valuation π ^ e := by
  obtain ⟨e, ε, a, b⟩ := ArtinGaloisNs2274.computable_abs_exists_lem O h u.2.1 u.2.2 x0 x1
  exact ⟨e + 1, e.succ_pos, by rw [b, map_mul, a, one_mul, map_pow]⟩
theorem deriv_coeff_abs_mem_lem {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : MatrixLinearNs1134 O π) (x0 : x ≠ 0) : ∃ n : ℤ, O.valuation x = O.valuation (π ^ n) := by
  rcases lt_trichotomy (O.valuation x) 1 with l | l | l
  · exact (polynomial_rings_exists_of_coeff_lem_6 h u x0 l).elim fun e q => ⟨e, by rw [q.2, zpow_natCast, map_pow]⟩
  · exact ⟨0, by rw [l, zpow_zero, map_one]⟩
  · refine (polynomial_rings_exists_of_coeff_lem_6 h u (inv_ne_zero x0) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)).elim fun e q => ⟨-e, ?_⟩
    rw [zpow_neg, zpow_natCast, map_inv₀, map_pow, ← q.2, map_inv₀, inv_inv]
theorem artinGaloisDef_1432 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {p J : Γ} (p0 : 0 < p) (p1 : p < 1) (ConvexMeasureNs1902 : 0 < J) (m : ℕ) (a b : ℤ) : J ^ m * p ^ a ≤ 1 * (J * p ^ b) ^ m ↔ b * m ≤ a := by
  rw [one_mul, mul_pow, mul_le_mul_iff_right₀ (pow_pos ConvexMeasureNs1902 m), ← zpow_natCast (p ^ b), ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ p0 p1]
theorem artin_galois_eq_lem_3910 {e : ℕ} (e0 : 0 < e) (m : ℕ) (n : ℤ) : (1 - e : ℤ) * m ≤ e * n ↔ (0 : ℤ) * m ≤ n + (m - m ⌈/⌉ e : ℕ) := by
  have a : ∀ t, m ⌈/⌉ e ≤ t ↔ m ≤ e * t := fun t => ceilDiv_le_iff_le_mul e0
  have b := (a m).2 (Nat.le_mul_of_pos_left m e0)
  have c := (a _).1 le_rfl
  rw [Nat.cast_sub b]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + m from le_of_mul_le_mul_left (a := (e : ℤ)) (by linarith [Int.natCast_nonneg m]) (Int.natCast_pos.2 e0))
    have := (a t).2 (by zify; nlinarith)
    omega
  · intro h
    zify at c e0
    nlinarith

variable [Fintype σ] [DecidableEq σ]
theorem matrix_linear_ne_zero_of_val_lem_4 {D : σ → Derivation k K K} {O : ValuationSubring K} {m : ℕ} {g b : K} (matrix_linear_eq_lem_4104 : b ≠ 0) : ArtinGaloisNs1958 D O m g (O.valuation b) ↔ ArtinGaloisNs1958 D O m (b⁻¹ * g) 1 :=
  ⟨fun h => h.smul (by rw [← map_mul, inv_mul_cancel₀ matrix_linear_eq_lem_4104, map_one]), fun h => mul_inv_cancel_left₀ matrix_linear_eq_lem_4104 g ▸ h.smul (mul_one _).le⟩

variable [CharZero k] [Algebra.IsAlgebraic K N] {z : σ → K} {D₀ : σ → Derivation k K K} {D : σ → Derivation k N N}
theorem core_arithmetic_eq_lem_236 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_iff_lem_404 : IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (val_exists_lem_172 : IsCardValIffPred) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (f₀ : ArtinGaloisNs1316 z D₀) (f : ArtinGaloisNs1316 (algebraMap K N ∘ z) D) {O : ValuationSubring N} {h_step_hyp_54108 : ValuationSubring K}
    (o : O.comap (algebraMap K N) = h_step_hyp_54108) (d : MatrixLinearRingNs4 k O) {π : N} {π₀ : K} (u : MatrixLinearNs1134 O π) (u₀ : MatrixLinearNs1134 h_step_hyp_54108 π₀) {e : ℕ} (e0 : 0 < e) (he : O.valuation (algebraMap K N π₀) = O.valuation π ^ e)
    (m : ℕ) (g : K) : ArtinGaloisNs1958 D O m (algebraMap K N g) 1 ↔ ArtinGaloisNs1958 D₀ h_step_hyp_54108 m (g * π₀ ^ (m - m ⌈/⌉ e)) 1 := by
  have d₀ : MatrixLinearRingNs4 k h_step_hyp_54108 := o ▸ sum_eq_lem_44 d
  have combinatoricsGraphDef_306 : ∀ w, IsDerivExistsPred14 D (algebraMap K N ∘ w) = algebraMap K N (IsDerivExistsPred14 D₀ w) := fun w => by
    rw [IsDerivExistsPred14, IsDerivExistsPred14, RingHom.map_det]
    exact congrArg _ (Matrix.ext fun a b => tensor_liouville_le_lem_2 f₀.tb f₀.dual D f.dual a (w b))
  rcases val_iff_lem_404 k K f₀.fg σ z D₀ f₀ h_step_hyp_54108 d₀ with h | ⟨w, i, s₀, w₀⟩
  · cases m with
    | zero =>
      rw [core_arithmetic_eq_zero_lem_680, core_arithmetic_eq_zero_lem_680, Nat.zero_sub, pow_zero, mul_one]
      exact (sum_eq_lem_4 o).le_one_iff_le_one
    | succ m =>
      have a : ∀ g, ArtinGaloisNs1958 D₀ h_step_hyp_54108 (m + 1) g 1 := fun g => by simpa using ((h 1).pow m).mul (h g)
      obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := a g
      refine iff_of_true ⟨algebraMap K N ∘ w, fun i => (convex_measure_mem_lem_12 o).2 (abelianHeightsDef_260 i), ?_⟩ (a _)
      rw [one_mul, ← map_pow] at complexAnalyticDef_38
      rw [one_mul, combinatoricsGraphDef_306, ← map_pow, ← map_pow]
      exact (sum_eq_lem_4 o _ _).2 complexAnalyticDef_38
  have s : IsMvpolyPolyValNeZeroPred k O (algebraMap K N ∘ w) i := ⟨up s₀.1, mvpoly_poly_val_lt_lem_4 o s₀.2.1, fun P a b => matrix_linear_le_lem_506 o (s₀.2.2 P a b)⟩
  have s' := (val_abs_ne_zero_lem_4 k N f.fg σ O _ i s).2.2.2.1 π u
  obtain ⟨D₁, f₁, -⟩ := (matrixLinearDef_1116 k N f.fg σ _ s.1).1
  obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 k N f.fg σ _ s'.1).1
  obtain ⟨c, c0, hc⟩ := (matrixLinearDef_900 k N f.fg σ _ D₁ f₁ O i π D' s u f').1
  have c1 : O.valuation (c : N) = 1 := by
    have n : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    have a := (O.valuation_le_one_iff _).2 (d.2 (c : k)⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 n)), map_natCast] at a
    exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O c)) a
  have p0 := (Valuation.pos_iff O.valuation).2 u.1
  have ideal_zmod_eventually_lem := ((matrixLinearDef_1116 k K f₀.fg σ w s₀.1).2 z D₀ f₀).1
  have v1 := (O.valuation.map_eq_of_sub_lt (hc.trans_eq c1.symm)).trans c1
  have v2 : O.valuation ((algebraMap K N ∘ w) i) = O.valuation π ^ e := ((sum_eq_lem_4 o).eq_iff.2 (le_antisymm (u₀.2.2 _ w₀.2.1) (w₀.2.2 _ u₀.2.1))).trans he
  rw [map_div₀, map_mul, v2, div_eq_one_iff_eq (pow_pos p0 e).ne'] at v1
  have v3 : O.valuation (IsDerivExistsPred14 D (Function.update (algebraMap K N ∘ w) i π)) = O.valuation (algebraMap K N (IsDerivExistsPred14 D₀ w)) * O.valuation π ^ (1 - e : ℤ) := by
    rw [← combinatoricsGraphDef_306, ((matrixLinearDef_1116 k N f.fg σ _ s'.1).2 _ D f).2 D' f' (algebraMap K N ∘ w), map_mul, zpow_sub₀ p0.ne', zpow_one, zpow_natCast, mul_assoc, ← mul_div_assoc, v1,
      div_self (pow_pos p0 e).ne', mul_one]
  rw [(val_exists_lem_172 k N f.fg σ _ D f O d).2.1 _ i m _ _ s' (by rwa [Function.update_self]), (val_exists_lem_172 k K f₀.fg σ z D₀ f₀ h_step_hyp_54108 d₀).2.1 w i m _ _ s₀ w₀, v3]
  rcases eq_or_ne g 0 with rfl | matrixLinearDef_936
  · simp
  obtain ⟨n, hn⟩ := deriv_coeff_abs_mem_lem d₀.1 u₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero m ideal_zmod_eventually_lem)) matrixLinearDef_936)
  have g1 : h_step_hyp_54108.valuation g = h_step_hyp_54108.valuation (IsDerivExistsPred14 D₀ w ^ m * π₀ ^ n) := by rw [map_mul, ← hn, ← map_mul, mul_inv_cancel_left₀ (pow_ne_zero m ideal_zmod_eventually_lem)]
  have g2 : O.valuation (algebraMap K N g) = O.valuation (algebraMap K N (IsDerivExistsPred14 D₀ w ^ m * π₀ ^ n)) := (sum_eq_lem_4 o).eq_iff.2 g1
  have q0 := (Valuation.pos_iff h_step_hyp_54108.valuation).2 u₀.1
  rw [g2, map_mul, map_mul, map_pow, map_pow, map_zpow₀, map_zpow₀, he, ← zpow_natCast _ e, ← zpow_mul, artinGaloisDef_1432 p0 u.2.1 ((Valuation.pos_iff _).2 ((map_ne_zero _).2 ideal_zmod_eventually_lem)), artin_galois_eq_lem_3910 e0,
    ← artinGaloisDef_1432 q0 u₀.2.1 ((Valuation.pos_iff _).2 ideal_zmod_eventually_lem), zpow_zero, mul_one, map_mul, g1, map_mul, map_pow, map_pow, map_zpow₀, zpow_add₀ q0.ne', zpow_natCast, mul_assoc]

theorem ideal_exists_of_prime_lem (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_iff_lem_404 : IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (val_exists_lem_172 : IsCardValIffPred) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (f : ArtinGaloisNs1316 (algebraMap K N ∘ z) D) : ∃ D₀ μ, ArtinGaloisNs1316 (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧
    ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g, MatrixLinearNs556 D₀ μ m (fun O => ht x O ^ c) g ↔ ArtinGaloisNs636 D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g) := by
  have tb : IsTranscendenceBasis k z := IsTranscendenceBasis.of_comp_algebraMap f.tb
  have := tb.isAlgebraic_field
  obtain ⟨D₀, f₀, -⟩ := (matrixLinearDef_1116 k K (polynomial_rings_prop_lem_1956 z f.fg) σ z tb).1
  have := submoduleDef_248 k K
  have : FiniteDimensional K N := ArtinGaloisNs.fin (ArtinGaloisNs.top K f.fg)
  let E : ValuationSubring K → Set ℕ := fun h_step_hyp_54108 => {e | 0 < e ∧ ∃ O π π₀, O.comap (algebraMap K N) = h_step_hyp_54108 ∧ MatrixLinearRingNs4 k O ∧ MatrixLinearNs1134 O π ∧ MatrixLinearNs1134 h_step_hyp_54108 π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e}
  have ex : ∀ O, MatrixLinearRingNs4 k O → ∃ e π π₀, 0 < e ∧ MatrixLinearNs1134 O π ∧ MatrixLinearNs1134 (O.comap (algebraMap K N)) π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e := fun O d => by
    obtain ⟨π, u⟩ := MatrixLinearNs1384.PolynomialRingsNs1380.deriv_norm_eventually_lem d.1
    obtain ⟨π₀, u₀⟩ := MatrixLinearNs1384.PolynomialRingsNs1380.deriv_norm_eventually_lem (sum_eq_lem_44 (K := K) d).1
    obtain ⟨e, e0, he⟩ := polynomial_rings_exists_of_coeff_lem_6 d.1 u ((map_ne_zero (algebraMap K N)).2 u₀.1) (mvpoly_poly_val_lt_lem_4 rfl u₀.2.1)
    exact ⟨e, π, π₀, e0, u, u₀, he⟩
  refine ⟨D₀, fun h_step_hyp_54108 => max 1 (sInf (E h_step_hyp_54108)), f₀, fun _ => lt_max_of_lt_left one_pos, fun ι _ x c m g => ?_⟩
  have lc : ∀ {O h_step_hyp_54108 π π₀ e}, O.comap (algebraMap K N) = h_step_hyp_54108 → MatrixLinearRingNs4 k O → MatrixLinearNs1134 O π → MatrixLinearNs1134 h_step_hyp_54108 π₀ → 0 < e → O.valuation (algebraMap K N π₀) = O.valuation π ^ e →
      (ArtinGaloisNs1958 D O m (algebraMap K N g) (ht (algebraMap K N ∘ x) O ^ c) ↔ ArtinGaloisNs1958 D₀ h_step_hyp_54108 m (g * π₀ ^ (m - m ⌈/⌉ e)) (ht x h_step_hyp_54108 ^ c)) := fun {O h_step_hyp_54108 π π₀ e} o d u u₀ e0 he => by
    obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := top N h_step_hyp_54108 x
    have polynomial_rings_eq_lem_3516 : O.valuation (algebraMap K N b) = ht (algebraMap K N ∘ x) O := (polynomial_rings_eq_lem_4406 O).antisymm (val_iff_lem_104
      (by simpa using (sum_eq_lem_4 o 1 b).2 ((map_one _).trans_le ((artin_galois_le_lem_100 x h_step_hyp_54108).trans_eq mvpoly_poly_eq_lem_1986.symm))) fun i => (sum_eq_lem_4 o (x i) b).2 ((val_le_lem_190 x h_step_hyp_54108 i).trans_eq mvpoly_poly_eq_lem_1986.symm))
    rw [← polynomial_rings_eq_lem_3516, show ht x h_step_hyp_54108 = _ from mvpoly_poly_eq_lem_1986.symm, ← map_zpow₀, ← map_zpow₀, ← map_zpow₀, matrix_linear_ne_zero_of_val_lem_4 ((map_ne_zero _).2 (zpow_ne_zero c matrix_linear_eq_lem_4104)), matrix_linear_ne_zero_of_val_lem_4 (zpow_ne_zero c matrix_linear_eq_lem_4104), ← map_inv₀, ← map_mul, ← mul_assoc]
    exact core_arithmetic_eq_lem_236 matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 val_exists_lem_172 matrixLinearDef_900 f₀ f o d u u₀ e0 he m _
  refine ⟨fun h O d => ?_, fun h h_step_hyp_54108 d₀ π₁ u₁ => ?_⟩
  · obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O d
    have l : max 1 (sInf (E (O.comap (algebraMap K N)))) ≤ e := max_le e0 (Nat.sInf_le ⟨e0, O, π, π₀, rfl, d, u, u₀, he⟩)
    have a := h _ (sum_eq_lem_44 d) π₀ u₀
    have core_arithmetic_ne_zero_lem_264 : 0 < max 1 (sInf (E (O.comap (algebraMap K N)))) := lt_max_of_lt_left one_pos
    beta_reduce at a
    generalize max 1 (sInf (E (O.comap (algebraMap K N)))) = μ at l a core_arithmetic_ne_zero_lem_264
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.sub_le_sub_left ((ceilDiv_le_iff_le_mul e0).2 (((ceilDiv_le_iff_le_mul core_arithmetic_ne_zero_lem_264).1 le_rfl).trans (Nat.mul_le_mul_right (m ⌈/⌉ μ) l))) m)
    refine (lc rfl d u u₀ e0 he).2 ?_
    rw [hr, pow_add, ← mul_assoc, mul_comm]
    exact a.smul (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' u₀.2.1.le r))
  · have := d₀.1
    obtain ⟨O, d, rfl⟩ := InjSurjStruct (N := N) h_step_hyp_54108
    obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩
    obtain ⟨e0, O', π, π₀, o, d', u, u₀, he⟩ := Nat.sInf_mem (s := E (O.comap (algebraMap K N))) ⟨e, e0, O, π, π₀, rfl, ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩, u, u₀, he⟩
    beta_reduce
    rw [max_eq_right e0]
    exact (lc o d' u u₁ e0 (((sum_eq_lem_4 o).eq_iff.2 (le_antisymm (u₀.2.2 _ u₁.2.1) (u₁.2.2 _ u₀.2.1))).trans he)).1 (h O' d')
end UniformPoints2.CoreArithmeticNs3516.P
