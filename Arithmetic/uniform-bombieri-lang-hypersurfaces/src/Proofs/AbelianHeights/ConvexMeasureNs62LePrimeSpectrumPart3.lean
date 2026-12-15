module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40
import all Proofs.PolynomialRings.CorollariesHelpersZmodEq1120
import Proofs.CombinatoricsGraph.CorollariesMatrixLinearEq
import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart6
import Proofs.CoreArithmetic.CorollariesCoeffNormEq
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart30
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart17

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open UpperHalfPlane Matrix
open scoped NNReal MatrixGroups Manifold

private lemma val_le_of_prime_spectrum_lem_26 {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K)
    (hx : IsIntegral (v'.integer.map K.subtype) (x : ℂ)) : v' x ≤ 1 := by
  obtain ⟨q, hqm, hq⟩ := hx
  let e := Subring.equivMapOfInjective v'.integer K.subtype K.subtype_injective
  have he : ∀ s, (((e.symm s : v'.integer) : K) : ℂ) = s := fun s => by
    conv_rhs => rw [← e.apply_symm_apply s]
    rfl
  refine (Valuation.integer.integers v').mem_of_integral ⟨q.map e.symm.toRingHom, hqm.map _, ?_⟩
  apply K.subtype_injective
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, ← hq]
  congr 1
  ext s
  exact he s

private lemma artin_galois_eq_lem_7778 {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 :=
  le_antisymm ha (by
    calc 1 = a * b := h.symm
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb zero_le
      _ = a := mul_one a)

private lemma val_le_lem_128 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) (n : ℕ) :
    v' (n : K) ≤ 1 :=
  (Valuation.mem_integer_iff _ _).1 (natCast_mem _ n)

private lemma abelian_heights_eq_lem_3184 {K : Subfield ℂ} {v' : Valuation K ℝ≥0} {p : ℕ}
    (h_step_hyp_16442 : v' ((6 * p : ℕ) : K) = 1) : v' (2 : K) = 1 ∧ v' (p : K) = 1 := by
  have h2 : v' (2 : K) ≤ 1 := by simpa using val_le_lem_128 v' 2
  have h_le_hyp_6996 : v' ((3 * p : ℕ) : K) ≤ 1 := val_le_lem_128 v' _
  have core_arithmetic_eq_lem_23628 : v' (6 : K) ≤ 1 := by simpa using val_le_lem_128 v' 6
  refine ⟨artin_galois_eq_lem_7778 h2 h_le_hyp_6996 ?_,
    artin_galois_eq_lem_7778 (val_le_lem_128 v' p) core_arithmetic_eq_lem_23628 ?_⟩ <;>
  · rw [← map_mul, ← h_step_hyp_16442]
    congr 1
    push_cast
    ring

private lemma abelian_heights_mem_lem_96 {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K) (hx : v' x ≤ 1) :
    (x : ℂ) ∈ v'.integer.map K.subtype :=
  ⟨x, hx, rfl⟩

private lemma val_le_of_prime_spectrum_prime_lem_4 {p : ℕ} [Fact p.Prime] {K : Subfield ℂ}
    {v' : Valuation K ℝ≥0} (hcyc : ∀ x ∈ matrixZmodPrimeDef p, x ∈ K) :
    matrixZmodPrimeDef p ≤ v'.integer.map K.subtype := by
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hz : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := hcyc _ (Subring.subset_closure rfl)
  refine abelian_heights_mem_lem_96 ⟨_, hz⟩ ?_
  have deriv_coeff_nat_deg_le_lem_6 : (⟨_, hz⟩ : K) ^ p = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have h := congrArg v' deriv_coeff_nat_deg_le_lem_6
  rw [map_pow, v'.map_one] at h
  exact ((pow_eq_one_iff_of_nonneg (by positivity) (Fact.out : p.Prime).ne_zero).1 h).le

private lemma matrix_zmod_eq_zero_lem_14 (k : Fin 3) (p : ℕ) (τ : ℍ) : absZmodDef_24 k p 0 τ = 0 := by
  fin_cases k <;> simp [absZmodDef_24, zmodZmodDef_50, polynomialRingsDef_88, PeriodPair.weierstrassP_zero]

private lemma abelian_heights_prop_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : matrixZmodPrimeDef p ≤ S) {ι : Type} [Fintype ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ)
    (M : ℕ) (hf : ∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ matrixZmodPrimeDef p) ∧ CoreArithmeticNs3652 p M (f a) β)
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) (τ : ℍ) (hj : discrMatrixDef τ ∈ S) (a : ι) :
    IsIntegral S (f a τ) := by
  classical
  obtain ⟨H, hH⟩ := core_arithmetic_eq_lem_4080 (matrixZmodPrimeDef p) ι p M f (Fact.out : p.Prime).pos hf hinv
  let φ : MvPolynomial (Option ι) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun o => Option.elim o Polynomial.X fun b => if b = a then 1 else 0
  let Q := MvPolynomial.map (Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef τ)) H
  have hQ : φ Q = ∏ e ∈ Finset.univ.filter
      (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
      (Polynomial.X - Polynomial.C (f (e a) τ)) := by
    rw [show Q = _ from (hH τ).symm, map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [φ, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  have hcoeff : ∀ m, Q.coeff m ∈ S := by
    intro m
    rw [MvPolynomial.coeff_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    exact S.sum_mem fun i _ => S.mul_mem (hRS ((H.coeff m).coeff i).2) (S.pow_mem hj _)
  have hmem : φ Q ∈ Polynomial.lifts S.subtype := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Subsemiring.sum_mem _ fun d _ => Subsemiring.mul_mem _ ?_ ?_
    · exact ⟨Polynomial.C ⟨_, hcoeff d⟩, by simp⟩
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp only [Option.elim, hb, ite_true]; exact Subsemiring.one_mem _
        · simp only [Option.elim, hb, ite_false]; exact Subsemiring.zero_mem _
  have h_step_hyp_18768 : (φ Q).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hmem h_step_hyp_18768
  refine ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  change (q.map S.subtype).eval (f a τ) = 0
  rw [hq, hQ, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := 1) ?_ (by simp)
  simpa using ⟨1, fun b => one_smul _ b⟩

theorem abelian_heights_le_of_prime_zmod_lem {p : ℕ} [Fact p.Prime] (K : Subfield ℂ) (v' : Valuation K ℝ≥0)
    (hcyc : ∀ x ∈ matrixZmodPrimeDef p, x ∈ K) (h_step_hyp_16442 : v' ((6 * p : ℕ) : K) = 1) (τ : ℍ)
    (hj : discrMatrixDef τ ∈ K) (h_ne_hyp_74 : v' ⟨_, hj⟩ ≤ 1) (k : Fin 3) (a : Fin 2 → ZMod p)
    (ha : absZmodDef_24 k p a τ ∈ K) : v' ⟨_, ha⟩ ≤ 1 := by
  classical
  let _ := coreArithmeticDef_2562 p
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p x.1 σ
  have matrix_linear_eq_lem_5150 : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ matrixZmodPrimeDef p) ∧
      CoreArithmeticNs3652 p p (f x) β := by
    intro x
    by_cases hx : x.1 = 0
    · have e : f x = fun _ => 0 := funext fun σ => by simp [f, hx, matrix_zmod_eq_zero_lem_14]
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
    · exact core_arithmetic_prop_lem_1950.2.2.1 k p x.1 hx
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    change (abelianHeightsDef_274 k p : ℂ) *
      absZmodDef_24 k p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1) (g • σ) = _
    rw [core_arithmetic_prop_lem_1950.2.1]
  have hI := abelian_heights_prop_of_prime_lem_6 _ (val_le_of_prime_spectrum_prime_lem_4 (v' := v') hcyc) f p matrix_linear_eq_lem_5150 hinv
    τ (abelian_heights_mem_lem_96 ⟨_, hj⟩ h_ne_hyp_74) (a, a)
  have hm : v' ((abelianHeightsDef_274 k p : ℕ) : K) = 1 := by
    have e : ((abelianHeightsDef_274 k p : ℕ) : K) = (2 * ((6 * p : ℕ) : K)) ^ (k.val + 1) := by
      simp only [abelianHeightsDef_274]
      push_cast
      ring
    rw [e, map_pow, map_mul, (abelian_heights_eq_lem_3184 h_step_hyp_16442).1, h_step_hyp_16442, one_mul, one_pow]
  have hle : v' (((abelianHeightsDef_274 k p : ℕ) : K) * ⟨_, ha⟩) ≤ 1 :=
    val_le_of_prime_spectrum_lem_26 _ (by simpa [f] using hI)
  rwa [map_mul, hm, one_mul] at hle

private lemma abelian_heights_eq_of_zmod_lem_18 (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    (absZmodDef_24 0 p a τ - absZmodDef_24 0 p b τ) ^ 12 =
      discrMatrixDef τ ^ 4 * (discrMatrixDef τ - 1728) ^ 6 * zmodDef_236 p a b τ := by
  have hΔ := discr_ne_zero_lem_16 τ
  have hj : discrMatrixDef τ = abelianHeightsDef_246 τ ^ 3 / abelianHeightsDef_74 τ := (core_arithmetic_ne_zero_lem_430 τ).symm
  have h_step_hyp_61278 : abelianHeightsDef_74 τ = (abelianHeightsDef_246 τ ^ 3 - abelianHeightsDef_328 τ ^ 2) / 1728 := rfl
  have hj' : discrMatrixDef τ - 1728 = abelianHeightsDef_328 τ ^ 2 / abelianHeightsDef_74 τ := by
    rw [hj, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    rw [h_step_hyp_61278]
    ring
  rw [hj', hj]
  simp only [absZmodDef_24, zmodDef_236]
  field_simp

private lemma abelian_heights_prop_of_prime_zmod_lem_22 {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : matrixZmodPrimeDef p ≤ S) {τ : ℍ} (hj : discrMatrixDef τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    IsIntegral S ((p : ℂ) ^ 24 * zmodDef_236 p a b τ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ := coreArithmeticDef_2562 p
  let good : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → Prop :=
    fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => if good x then (p : ℂ) ^ 24 * zmodDef_236 p x.1 x.2 σ else 0
  have matrix_linear_eq_lem_5150 : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ matrixZmodPrimeDef p) ∧
      CoreArithmeticNs3652 p (2 * p) (f x) β := by
    intro x
    by_cases hx : good x
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
      obtain ⟨β, -, -, -, hβ, h_step_hyp_52186, -⟩ := coeff_exists_of_prime_zmod_lem_2 p x.1 x.2 h₁ h₂ h₃ h₄
      have e : f x = fun σ => (p : ℂ) ^ 24 * zmodDef_236 p x.1 x.2 σ :=
        funext fun σ => ite_eq_left (⟨h₁, h₂, h₃, h₄⟩)
      rw [e]
      exact ⟨fun n => PowerSeries.coeff n β, hβ, h_step_hyp_52186.complex_analytic_prop_of_matrix_zmod_lem_2 hp, h_step_hyp_52186⟩
    · have e : f x = fun _ => 0 := funext fun σ => ite_eq_right hx
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
  have h_step_hyp_58940 : ∀ (g : SL(2, ℤ)) x, good (g • x) ↔ good x := by
    intro g x
    set G := g.1.map ((↑) : ℤ → ZMod p) with hG
    have hi : Function.Injective (G *ᵥ ·) := inj_zmod_prop_lem_4 p g
    have h0 : ∀ u, G *ᵥ u = 0 ↔ u = 0 := fun u =>
      ⟨fun h => hi (h.trans (mulVec_zero _).symm), fun h => by rw [h, mulVec_zero]⟩
    have h1 : ∀ u u', G *ᵥ u = G *ᵥ u' ↔ u = u' := fun u u' => hi.eq_iff
    have h2 : ∀ u u', G *ᵥ u = -(G *ᵥ u') ↔ u = -u' := fun u u' => by
      rw [← mulVec_neg]
      exact hi.eq_iff
    change good (G *ᵥ x.1, G *ᵥ x.2) ↔ _
    simp only [good, ne_eq, h0, h1, h2]
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    by_cases hx : good x
    · simp only [f]
      rw [ite_eq_left ((h_step_hyp_58940 g x).2 hx), ite_eq_left hx]
      change (p : ℂ) ^ 24 * zmodDef_236 p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1)
        ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) (g • σ) = _
      rw [zmod_eq_of_prime_lem_84]
    · simp only [f]
      rw [ite_eq_right (mt (h_step_hyp_58940 g x).1 hx), ite_eq_right hx]
  have h := abelian_heights_prop_of_prime_lem_6 S hRS f (2 * p) matrix_linear_eq_lem_5150 hinv τ hj (a, b)
  have hfx : f (a, b) τ = (p : ℂ) ^ 24 * zmodDef_236 p a b τ :=
    ite_eq_left (⟨ha, hb, hab, hab'⟩)
  rwa [hfx] at h

private lemma abelian_heights_prop_of_prime_zmod_lem_24 {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : matrixZmodPrimeDef p ≤ S) {τ : ℍ} (hj : discrMatrixDef τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ m : ℕ, IsIntegral S ((p : ℂ) ^ m / zmodDef_236 p a b τ) := by
  classical
  obtain ⟨s, k, m, c, y, convex_measure_prop_lem_1812, hk, hs, hc0, hy, h_mem_hyp_4048, mvpoly_poly_tot_deg_le_lem_206⟩ :=
    prod_zmod_exists_of_prime_lem_2 core_arithmetic_eq_lem_4080 core_arithmetic_eq_lem_5572 p a b ha hb hab hab'
  set t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℂ :=
    fun x => (p : ℂ) ^ 24 * zmodDef_236 p x.1 x.2 τ with ht
  have hpτ : (∏ x ∈ s, t x) ^ k = c := mvpoly_poly_tot_deg_le_lem_206 τ
  have hint : ∀ x ∈ s, IsIntegral S (t x) := fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs x hx
    exact abelian_heights_prop_of_prime_zmod_lem_22 S hRS hj h₁ h₂ h₃ h₄
  have hsplit : ∏ x ∈ s, t x = t (a, b) * ∏ x ∈ s.erase (a, b), t x :=
    (Finset.mul_prod_erase s t convex_measure_prop_lem_1812).symm
  have h_exists_hyp_210 : t (a, b) ≠ 0 := by
    intro h0
    apply hc0
    rw [← hpτ, hsplit, h0, zero_mul, zero_pow hk.ne']
  have h_eq_hyp_322 : (p : ℂ) ^ m / t (a, b) ^ k = y * (∏ x ∈ s.erase (a, b), t x) ^ k := by
    rw [div_eq_iff (pow_ne_zero _ h_exists_hyp_210), ← h_mem_hyp_4048, ← hpτ, hsplit, mul_pow]
    ring
  have hyI : IsIntegral S y := isIntegral_algebraMap (x := (⟨y, hRS hy⟩ : S))
  have hpI : ∀ n : ℕ, IsIntegral S ((p : ℂ) ^ n) := fun n => by
    exact_mod_cast isIntegral_natCast (R := S) (B := ℂ) (p ^ n)
  have hI1 : IsIntegral S ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [h_eq_hyp_322]
    exact hyI.mul ((IsIntegral.prod _ fun x hx => hint x (Finset.mem_of_mem_erase hx)).pow k)
  have deriv_coeff_nat_deg_le_lem_6 : ((p : ℂ) ^ m / t (a, b)) ^ k =
      ((p : ℂ) ^ m) ^ (k - 1) * ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [div_pow, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hk]
  have hz : IsIntegral S ((p : ℂ) ^ m / t (a, b)) := by
    refine IsIntegral.of_pow hk ?_
    rw [deriv_coeff_nat_deg_le_lem_6, ← pow_mul]
    exact (hpI _).mul hI1
  have hU : zmodDef_236 p a b τ ≠ 0 := fun h => h_exists_hyp_210 (by simp [ht, h])
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨m, ?_⟩
  have e : (p : ℂ) ^ m / zmodDef_236 p a b τ = (p : ℂ) ^ 24 * ((p : ℂ) ^ m / t (a, b)) := by
    simp only [ht]
    field_simp
  rw [e]
  exact (hpI 24).mul hz

theorem abelian_heights_eq_of_prime_zmod_lem_24 {p : ℕ} [Fact p.Prime] (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ matrixZmodPrimeDef p, x ∈ K) (h_step_hyp_16442 : v' ((6 * p : ℕ) : K) = 1)
    (τ : ℍ) (hj : discrMatrixDef τ ∈ K) (h_step_hyp_53842 : v' ⟨_, hj⟩ = 1) (h_step_hyp_37030 : v' (⟨_, hj⟩ - 1728) = 1)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b)
    (hxa : absZmodDef_24 0 p a τ ∈ K) (hxb : absZmodDef_24 0 p b τ ∈ K) :
    v' (⟨_, hxa⟩ - ⟨_, hxb⟩) = 1 := by
  have hRS := val_le_of_prime_spectrum_prime_lem_4 (v' := v') hcyc
  have h_mem_hyp_3684 : discrMatrixDef τ ∈ v'.integer.map K.subtype := abelian_heights_mem_lem_96 ⟨_, hj⟩ h_step_hyp_53842.le
  have hp1 := (abelian_heights_eq_lem_3184 h_step_hyp_16442).2
  have h_lt_hyp_1466 : (⟨_, hj⟩ : K) ≠ 0 := fun h => by simp [h] at h_step_hyp_53842
  have hJ1 : (⟨_, hj⟩ : K) - 1728 ≠ 0 := fun h => by simp [h] at h_step_hyp_37030
  have h_step_hyp_2012 : discrMatrixDef τ ≠ 0 := fun h => h_lt_hyp_1466 (Subtype.ext h)
  have h_ne_zero_hyp_356 : discrMatrixDef τ - 1728 ≠ 0 := fun h => hJ1 (Subtype.ext (by push_cast; exact h))
  set u : K := (⟨_, hxa⟩ - ⟨_, hxb⟩) ^ 12 / ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6)
    with hu
  have h_eq_hyp_734 : (u : ℂ) = zmodDef_236 p a b τ := by
    rw [hu]
    push_cast
    rw [abelian_heights_eq_of_zmod_lem_18, show ((1728 : K) : ℂ) = 1728 from map_ofNat K.subtype 1728]
    field_simp
  have h_le_hyp_6554 : zmodDef_236 p a b τ ≠ 0 := by
    have hx := (core_arithmetic_prop_lem_1950.2.2.2.2.2.1 p a b ha hb hab hab').1 τ
    simp only [zmodDef_236]
    exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hx)) (pow_ne_zero _ (discr_ne_zero_lem_16 τ))
  have hu0 : u ≠ 0 := fun h => h_le_hyp_6554 (by rw [← h_eq_hyp_734, h]; rfl)
  have h_val_hyp_138 : v' ((p : K) ^ 24 * u) ≤ 1 := by
    refine val_le_of_prime_spectrum_lem_26 _ ?_
    push_cast
    rw [h_eq_hyp_734]
    exact abelian_heights_prop_of_prime_zmod_lem_22 _ hRS h_mem_hyp_3684 ha hb hab hab'
  obtain ⟨m, hI⟩ := abelian_heights_prop_of_prime_zmod_lem_24 _ hRS h_mem_hyp_3684 ha hb hab hab'
  have h_sum_hyp_116 : v' ((p : K) ^ m / u) ≤ 1 := by
    refine val_le_of_prime_spectrum_lem_26 _ ?_
    push_cast
    rw [h_eq_hyp_734]
    exact hI
  rw [map_mul, map_pow, hp1, one_pow, one_mul] at h_val_hyp_138
  have IsSumExistsPred28 : 1 ≤ v' u := by
    have e : u * ((p : K) ^ m / u) = (p : K) ^ m := by field_simp
    have h := congrArg v' e
    rw [map_mul, map_pow, hp1, one_pow] at h
    calc 1 = v' u * v' ((p : K) ^ m / u) := h.symm
      _ ≤ v' u * 1 := mul_le_mul_of_nonneg_left h_sum_hyp_116 zero_le
      _ = v' u := mul_one _
  have hD : (⟨_, hxa⟩ - ⟨_, hxb⟩ : K) ^ 12 =
      u * ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6) := by
    rw [hu]
    field_simp
  have h := congrArg v' hD
  rw [map_pow, map_mul, map_mul, map_pow, map_pow, le_antisymm h_val_hyp_138 IsSumExistsPred28, h_step_hyp_53842, h_step_hyp_37030] at h
  simp only [one_pow, mul_one] at h
  exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).1 h

end Corollaries.ConvexMeasureNs62
