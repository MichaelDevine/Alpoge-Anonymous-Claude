module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat
public import Proofs.ArtinGalois.CoreArithmeticNs3454CoreArithmeticIff

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
namespace ArtinGaloisNs2918

open Polynomial IntermediateField Module Corollaries.Curves

variable {K : Type} [Field K] [Algebra ℚ K]

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {a : K} (ha : a ∈ O)
    (g : ℚ[X]) : aeval a g ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hO _) (O.pow_mem ha _)

theorem eval₂_mem {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {a b : K} (ha : a ∈ O)
    (hb : b ∈ O) (S : ℚ[X][X]) : S.eval₂ (aeval a : ℚ[X] →ₐ[ℚ] K).toRingHom b ∈ O := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => O.mul_mem _ _ (artin_galois_mem_of_mvpoly_poly_lem_90 hO ha _) (O.pow_mem hb _)

omit [Algebra ℚ K] in
theorem val_lt_of_ideal_prime_lem_2 {O : ValuationSubring K} {z : K} (hz : z⁻¹ ∉ O) : O.valuation z < 1 := by
  by_contra h
  rw [not_lt] at h
  exact hz ((O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h))

theorem val_eq_lem_216 {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {c : ℚ}
    (hc : c ≠ 0) : O.valuation (algebraMap ℚ K c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  have coeff_ne_zero_of_val_lem : algebraMap ℚ K c ≠ 0 := (map_ne_zero (algebraMap ℚ K)).2 hc
  have hpos : 0 < O.valuation (algebraMap ℚ K c) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem
  rw [map_inv₀ (algebraMap ℚ K), map_inv₀ O.valuation] at h2
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_286 {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {a : K} {c : ℚ}
    (ha : a ∈ O) (hac : O.valuation (a - algebraMap ℚ K c) < 1) {g : ℚ[X]} (hg : g.eval c ≠ 0) :
    O.valuation (aeval a g) = 1 := by
  obtain ⟨W, hW⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := g)
  have e : aeval a g = algebraMap ℚ K (g.eval c) + (a - algebraMap ℚ K c) * aeval a W := by
    have := congrArg (aeval a) hW
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hu := val_eq_lem_216 hO hg
  have val_fld_3716 := (O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 hO ha W)
  rw [e, Valuation.map_add_eq_of_lt_left, hu]
  rw [hu, map_mul]
  calc O.valuation (a - algebraMap ℚ K c) * O.valuation (aeval a W)
      ≤ O.valuation (a - algebraMap ℚ K c) * 1 := mul_le_mul' le_rfl val_fld_3716
    _ < 1 := by rwa [mul_one]

def IsValIffPred10 (ι : K →ₐ[ℚ] LaurentSeries ℚ) : ValuationSubring K :=
  (Valued.v : Valuation (LaurentSeries ℚ) (WithZero (Multiplicative ℤ))).valuationSubring.comap ι.toRingHom

theorem artin_galois_iff_lem_326 {ι : K →ₐ[ℚ] LaurentSeries ℚ} {u : K} :
    u ∈ IsValIffPred10 ι ↔ Valued.v (ι u) ≤ 1 := by
  rw [IsValIffPred10, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
  rfl

theorem artin_galois_mem_lem_1198 (ι : K →ₐ[ℚ] LaurentSeries ℚ) (c : ℚ) : algebraMap ℚ K c ∈ IsValIffPred10 ι := by
  rw [artin_galois_iff_lem_326, ι.commutes]
  have h : algebraMap ℚ (LaurentSeries ℚ) c = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C c) := by
    rw [HahnSeries.ofPowerSeries_C]
    exact congrArg (· c) (Subsingleton.elim (algebraMap ℚ (LaurentSeries ℚ)) HahnSeries.C)
  exact (LaurentSeries.val_le_one_iff_eq_coe ℚ _).2 ⟨_, h.symm⟩

theorem matrix_linear_lt_lem_140 : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

theorem artin_galois_prop_lem_944 {ι : K →ₐ[ℚ] LaurentSeries ℚ} {z : K} (hz : z ≠ 0)
    (core_arithmetic_eq_lem_15176 : Valued.v (ι z) ≤ WithZero.exp (-1 : ℤ)) : z⁻¹ ∉ IsValIffPred10 ι := by
  intro h
  rw [artin_galois_iff_lem_326] at h
  have h1 : Valued.v (ι z⁻¹) * Valued.v (ι z) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hz, map_one, map_one]
  have h2 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) := by
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (ι z⁻¹) * Valued.v (ι z) := h1.symm
      _ ≤ 1 * WithZero.exp (-1 : ℤ) := mul_le_mul' h core_arithmetic_eq_lem_15176
      _ = WithZero.exp (-1 : ℤ) := one_mul _
  exact absurd h2 (not_le.2 matrix_linear_lt_lem_140)

theorem artin_galois_le_lem_3770 {f : LaurentSeries ℚ} (hf : 0 < f.orderTop) :
    Valued.v f ≤ WithZero.exp (-1 : ℤ) := by
  refine (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℚ (D := 1)).2 fun n hn => ?_
  refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_le_of_lt ?_ hf)
  exact_mod_cast (Int.lt_add_one_iff.mp hn : n ≤ 0)

theorem artin_galois_mem_lem_1300 {π u : K} {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (hπ : π ∈ O)
    (hu : IsIntegral (Algebra.adjoin ℚ ({π} : Set K)) u) : u ∈ O :=
  (Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs108.core_arithmetic_iff_lem_858 π u).2 hu O hO hπ

theorem separable_nat_deg_lt_lem_2 {P : ℚ[X][X]} {x y : K} (x₀ : ℚ) (hP : P.Monic) (hm : IsModel P x y) :
    IsIntegral (Algebra.adjoin ℚ ({x - algebraMap ℚ K x₀} : Set K)) y := by
  set R₀ := Algebra.adjoin ℚ ({x - algebraMap ℚ K x₀} : Set K)
  have hx : x ∈ R₀ := by
    have e : x = (x - algebraMap ℚ K x₀) + algebraMap ℚ K x₀ := by ring
    rw [e]
    exact R₀.add_mem (Algebra.subset_adjoin rfl) (R₀.algebraMap_mem x₀)
  let φ : ℚ[X] →+* R₀ := (aeval (⟨x, hx⟩ : R₀)).toRingHom
  refine ⟨P.map φ, hP.map φ, ?_⟩
  rw [eval₂_map]
  convert hm.root using 2
  exact RingHom.ext fun g => by simp [φ]

theorem submodule_eq_lem_402 (𝓑 : CombinatoricsGraphNs10 ℚ K) (l : Fin (𝓑.m + 1)) :
    IsIntegral (Algebra.adjoin ℚ ({𝓑.t} : Set K)) (𝓑.ω l) := by
  set R₀ := Algebra.adjoin ℚ ({𝓑.t} : Set K)
  let M : Submodule R₀ K := Submodule.span R₀ (Set.range fun l => (𝓑.ω l : K))
  have hgen : ∀ l l', (𝓑.ω l : K) * 𝓑.ω l' ∈ M := by
    intro l l'
    rw [𝓑.mul_eq]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hmem : aeval 𝓑.t (𝓑.table l l' a) ∈ R₀ := aeval_mem_adjoin_singleton ℚ _
    have e : aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a = (⟨_, hmem⟩ : R₀) • (𝓑.ω a : K) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hmul : ∀ u v, u ∈ M → v ∈ M → u * v ∈ M := by
    intro u v hu core_arithmetic_eq_lem_15176
    have h := Submodule.mul_mem_mul hu core_arithmetic_eq_lem_15176
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact hgen a b
  have matrix_linear_le_lem_796 : (1 : K) ∈ M := by
    rw [← 𝓑.prop_fld_1652]
    exact Submodule.subset_span ⟨0, rfl⟩
  exact IsIntegral.of_mem_of_fg (M.toSubalgebra matrix_linear_le_lem_796 hmul) (Submodule.fg_span (Set.finite_range _)) _
    (Submodule.subset_span ⟨l, rfl⟩)

def mvpolyPolyMvpolyDef_354 (P : ℚ[X][X]) (x₀ y₀ : ℚ) : ℚ[X] := P.map (evalRingHom x₀) /ₘ (X - C y₀)

theorem matrix_linear_eq_lem_8080 (P : ℚ[X][X]) (x₀ y₀ : ℚ) : (P.map (evalRingHom x₀)).eval y₀ = P.evalEval x₀ y₀ := by
  rw [evalEval, eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, eval_add, hp, hq]
  | monomial n a => simp

theorem artin_galois_eq_lem_4902 {P : ℚ[X][X]} {x₀ y₀ : ℚ} (witt_subspace_prop_of_mvpoly_poly_lem_138 : P.evalEval x₀ y₀ = 0) :
    (X - C y₀) * mvpolyPolyMvpolyDef_354 P x₀ y₀ = P.map (evalRingHom x₀) :=
  mul_divByMonic_eq_iff_isRoot.2 (by rw [IsRoot, matrix_linear_eq_lem_8080, witt_subspace_prop_of_mvpoly_poly_lem_138])

theorem artin_galois_ne_zero_of_deriv_lem_4 {P : ℚ[X][X]} {x₀ y₀ : ℚ} (witt_subspace_prop_of_mvpoly_poly_lem_138 : P.evalEval x₀ y₀ = 0)
    (diff_deriv_eq_lem_12 : (derivative P).evalEval x₀ y₀ ≠ 0) : (mvpolyPolyMvpolyDef_354 P x₀ y₀).eval y₀ ≠ 0 := by
  have h := congrArg (fun g => (derivative g).eval y₀) (artin_galois_eq_lem_4902 witt_subspace_prop_of_mvpoly_poly_lem_138)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, derivative_map, matrix_linear_eq_lem_8080] at h
  rwa [h]

theorem artin_galois_eq_lem_9334 {P : ℚ[X][X]} {x y : K} {x₀ y₀ : ℚ} (hm : IsModel P x y)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : P.evalEval x₀ y₀ = 0) : ∃ S : ℚ[X][X], (y - algebraMap ℚ K y₀) * aeval y (mvpolyPolyMvpolyDef_354 P x₀ y₀) =
      (x - algebraMap ℚ K x₀) * S.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  have hdvd : C (X - C x₀) ∣ P - P.map (C.comp (evalRingHom x₀)) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    simpa [coeff_map] using X_sub_C_dvd_sub_C_eval (a := x₀) (p := P.coeff i)
  obtain ⟨S, hS⟩ := hdvd
  refine ⟨-S, ?_⟩
  set e := (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom
  have key : e.comp (C.comp (evalRingHom x₀)) = (algebraMap ℚ K).comp (evalRingHom x₀) :=
    RingHom.ext fun g => by simp [e]
  have hr : eval₂ e y P = 0 := hm.root
  have h1 := congrArg (fun F => F.eval₂ e y) hS
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, hr, key, zero_sub] at h1
  calc (y - algebraMap ℚ K y₀) * aeval y (mvpolyPolyMvpolyDef_354 P x₀ y₀) = aeval y ((X - C y₀) * mvpolyPolyMvpolyDef_354 P x₀ y₀) := by simp
    _ = eval₂ ((algebraMap ℚ K).comp (evalRingHom x₀)) y P := by
      rw [artin_galois_eq_lem_4902 witt_subspace_prop_of_mvpoly_poly_lem_138, aeval_def, eval₂_map]
    _ = _ := by
      rw [eval₂_neg, mul_neg, ← neg_eq_iff_eq_neg.2 h1.symm]
      simp [e]

def submoduleDef_246 (π : K) : Submodule ℚ K where
  carrier := {u | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → π ∈ O → u ∈ O}
  add_mem' ha hb O hO hπ := O.add_mem _ _ (ha O hO hπ) (hb O hO hπ)
  zero_mem' O _ _ := O.zero_mem
  smul_mem' c u hu O hO hπ := by
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hO c) (hu O hO hπ)

def IsSubmoduleCoeffWittLtPred (π : K) (n : ℕ) : Submodule ℚ K where
  carrier := {f | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    (π⁻¹ ∈ O → f ∈ O) ∧ (π⁻¹ ∉ O → π ^ n * f ∈ O)}
  add_mem' ha hb O hO := ⟨fun h => O.add_mem _ _ ((ha O hO).1 h) ((hb O hO).1 h),
    fun h => by rw [mul_add]; exact O.add_mem _ _ ((ha O hO).2 h) ((hb O hO).2 h)⟩
  zero_mem' O _ := ⟨fun _ => O.zero_mem, fun _ => by rw [mul_zero]; exact O.zero_mem⟩
  smul_mem' c f hf O hO := ⟨fun h => by rw [Algebra.smul_def]; exact O.mul_mem _ _ (hO c) ((hf O hO).1 h),
    fun h => by rw [Algebra.smul_def, mul_left_comm]; exact O.mul_mem _ _ (hO c) ((hf O hO).2 h)⟩

theorem artin_galois_iff_lem_248 (π : K) (n : ℕ) (f : K) : f ∈ IsSubmoduleCoeffWittLtPred π n ↔
    ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ (π⁻¹ ∉ O ∧ f / π⁻¹ ^ n ∈ O) := by
  have e : f / π⁻¹ ^ n = π ^ n * f := by rw [inv_pow, div_inv_eq_mul, mul_comm]
  simp only [e]
  constructor
  · intro hf O hO
    by_cases h : π⁻¹ ∈ O
    · exact Or.inl ((hf O hO).1 h)
    · exact Or.inr ⟨h, (hf O hO).2 h⟩
  · intro hf O hO
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hf O hO with h' | h'
      · exact h'
      · exact absurd h h'.1
    · rcases hf O hO with h' | h'
      · have hπ : π ∈ O := by simpa using (O.mem_or_inv_mem π⁻¹).resolve_left h
        exact O.mul_mem _ _ (O.pow_mem hπ n) h'
      · exact h'.2

theorem submodule_mem_lem_148 {π f : K} {n : ℕ} (hf : f ∈ IsSubmoduleCoeffWittLtPred π n) : π ^ n * f ∈ submoduleDef_246 π := by
  intro O hO hπ
  by_cases h : π⁻¹ ∈ O
  · exact O.mul_mem _ _ (O.pow_mem hπ n) ((hf O hO).1 h)
  · exact (hf O hO).2 h

def polynomialRingsDef_204 (π : K) (𝓑 : CombinatoricsGraphNs10 ℚ K) (n : ℕ) : Submodule ℚ K :=
  Submodule.span ℚ (Set.range fun q : Fin n × Fin (𝓑.m + 1) => π ^ (q.1 : ℕ) * 𝓑.ω q.2)

theorem artin_galois_le_of_sum_lem {π : K} (𝓑 : CombinatoricsGraphNs10 ℚ K) (ht : 𝓑.t = π)
    (hint : ∀ f : K, IsIntegral (Algebra.adjoin ℚ ({π} : Set K)) f →
      ∃ c : Fin (𝓑.m + 1) → ℚ[X], f = ∑ l, aeval π (c l) * 𝓑.ω l) (n : ℕ) :
    submoduleDef_246 π ≤ polynomialRingsDef_204 π 𝓑 n ⊔ (submoduleDef_246 π).map (LinearMap.mulLeft ℚ (π ^ n)) := by
  subst ht
  intro u hu
  obtain ⟨c, rfl⟩ := hint u ((Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs108.core_arithmetic_iff_lem_858 _ _).1 hu)
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  by_cases hi : i < n
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(⟨i, hi⟩, l), rfl⟩)
  · refine Submodule.mem_sup_right ⟨𝓑.t ^ (i - n) * 𝓑.ω l, fun O hO ht => ?_, ?_⟩
    · exact O.mul_mem _ _ (O.pow_mem ht _) (artin_galois_mem_lem_1300 hO ht (submodule_eq_lem_402 𝓑 l))
    · simp only [LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hi)]

theorem finrank_le_lem_16 (π : K) (𝓑 : CombinatoricsGraphNs10 ℚ K) (n : ℕ) : finrank ℚ (polynomialRingsDef_204 π 𝓑 n) ≤ n * (𝓑.m + 1) := by
  have h := finrank_range_le_card (R := ℚ) fun q : Fin n × Fin (𝓑.m + 1) => π ^ (q.1 : ℕ) * 𝓑.ω q.2
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  exact h

theorem finrank_le_of_submodule_lem {E L : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup L] [Module ℚ L]
    [FiniteDimensional ℚ L] (S H : Submodule ℚ E) [FiniteDimensional ℚ S] (h_step_hyp_10084 : H ≤ S) (φ : L →ₗ[ℚ] E)
    (hφ : ∀ v, φ v ∈ S) :
    finrank ℚ L + finrank ℚ H ≤ finrank ℚ (LinearMap.ker (H.mkQ ∘ₗ φ)) + finrank ℚ S := by
  set χ := H.mkQ ∘ₗ S.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker χ
  have h2 := LinearMap.finrank_range_add_finrank_ker (H.mkQ ∘ₗ φ)
  have det_exists_lem_30 : finrank ℚ (LinearMap.ker χ) = finrank ℚ H := by
    have e : LinearMap.ker χ = H.comap S.subtype := by
      ext v
      simp [χ]
    rw [e]
    exact (Submodule.comapSubtypeEquivOfLe h_step_hyp_10084).finrank_eq
  have hle : LinearMap.range (H.mkQ ∘ₗ φ) ≤ LinearMap.range χ := by
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨φ v, hφ v⟩, rfl⟩
  have := Submodule.finrank_mono hle
  omega

theorem val_iff_lem_126 {P : ℚ[X][X]} {x y : K} {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic)
    (hm : IsModel P x y) (hB : IsDerivCoeffEqZeroPred ι x y x₀ y₀) (nat_deg_lt_fld_2 : x - algebraMap ℚ K x₀ ≠ 0) :
    x - algebraMap ℚ K x₀ ∈ IsValIffPred10 ι ∧ (IsValIffPred10 ι).valuation (x - algebraMap ℚ K x₀) < 1 ∧
      (IsValIffPred10 ι).valuation (y - algebraMap ℚ K y₀) < 1 ∧ y ∈ IsValIffPred10 ι := by
  have prop_fld_54 : Valued.v (ι (x - algebraMap ℚ K x₀)) = WithZero.exp (-1 : ℤ) := by
    rw [hB.1]
    exact LaurentSeries.valuation_single_zpow ℚ 1
  have hπ : x - algebraMap ℚ K x₀ ∈ IsValIffPred10 ι := artin_galois_iff_lem_326.2 (prop_fld_54.le.trans matrix_linear_lt_lem_140.le)
  refine ⟨hπ, val_lt_of_ideal_prime_lem_2 (artin_galois_prop_lem_944 nat_deg_lt_fld_2 prop_fld_54.le), ?_,
    artin_galois_mem_lem_1300 (artin_galois_mem_lem_1198 ι) hπ (separable_nat_deg_lt_lem_2 x₀ hP hm)⟩
  by_cases h0 : y - algebraMap ℚ K y₀ = 0
  · rw [h0, map_zero]
    exact zero_lt_one
  · exact val_lt_of_ideal_prime_lem_2 (artin_galois_prop_lem_944 h0 (artin_galois_le_lem_3770 hB.2.1))

theorem artin_galois_eq_zero_of_deg_val_lem {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {π h r : K} (hπ : π ∈ O)
    (h_step_hyp_15080 : O.valuation π < 1) (nat_deg_lt_fld_2 : π ≠ 0) (hh : O.valuation h = 1) (hr : r ∈ O) {j e : ℕ} {p : ℚ[X]}
    (hp : p ∈ degreeLT ℚ j) (heq : π ^ (j + e) * r = h ^ (j + e) * π ^ e * aeval π p) : p = 0 := by
  by_contra hp0
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hq hdvd
  set k := rootMultiplicity 0 p
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hp0 hq
  have h_step_hyp_14030 : q.eval 0 ≠ 0 := fun h0 => hdvd (X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero]))
  have hkj : k < j := by
    have h1 : p.natDegree = k + q.natDegree := by
      rw [hq, natDegree_mul (pow_ne_zero _ X_ne_zero) polynomial_rings_eq_lem_1442, natDegree_X_pow]
    have h2 : p.natDegree < j := (natDegree_lt_iff_degree_lt hp0).2 (mem_degreeLT.1 hp)
    omega
  obtain ⟨i, rfl⟩ : ∃ i, j = k + 1 + i := ⟨j - (k + 1), by omega⟩
  rw [hq, map_mul, map_pow, aeval_X] at heq
  have e2 : π ^ (e + k) * (π ^ (1 + i) * r) = π ^ (e + k) * (h ^ (k + 1 + i + e) * aeval π q) := by
    calc _ = π ^ (k + 1 + i + e) * r := by ring
      _ = _ := by rw [heq]; ring
  have core_arithmetic_eq_lem_15176 := congrArg O.valuation (mul_left_cancel₀ (pow_ne_zero _ nat_deg_lt_fld_2) e2)
  have hQ : O.valuation (aeval π q) = 1 :=
    polynomial_rings_prop_of_mvpoly_poly_lem_286 hO hπ (by rwa [map_zero, sub_zero]) h_step_hyp_14030
  rw [map_mul, map_mul, map_pow, map_pow, hh, hQ, one_pow, mul_one] at core_arithmetic_eq_lem_15176
  have h_card_le_hyp_374 := (O.valuation_le_one_iff _).2 hr
  have hlt : O.valuation π ^ (1 + i) * O.valuation r < 1 := by
    rw [pow_add, pow_one]
    calc O.valuation π * O.valuation π ^ i * O.valuation r ≤ O.valuation π * 1 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' h_step_hyp_15080.le i)) h_card_le_hyp_374
      _ < 1 := by rwa [mul_one, mul_one]
  exact absurd core_arithmetic_eq_lem_15176 (ne_of_lt hlt)

theorem artin_galois_prop_lem_2498 {P : ℚ[X][X]} {x y : K} {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic)
    (hm : IsModel P x y) (witt_subspace_prop_of_mvpoly_poly_lem_138 : P.evalEval x₀ y₀ = 0) (hB : IsDerivCoeffEqZeroPred ι x y x₀ y₀)
    (nat_deg_lt_fld_2 : x - algebraMap ℚ K x₀ ≠ 0) {j e : ℕ} {f r : K} {p : ℚ[X]}
    (hf : f ∈ IsSubmoduleCoeffWittLtPred (x - algebraMap ℚ K x₀) (j + e)) (hr : r ∈ submoduleDef_246 (x - algebraMap ℚ K x₀))
    (heq : (x - algebraMap ℚ K x₀) ^ (j + e) * f = aeval y (mvpolyPolyMvpolyDef_354 P x₀ y₀) ^ (j + e) *
      (x - algebraMap ℚ K x₀) ^ e * aeval (x - algebraMap ℚ K x₀) p + (x - algebraMap ℚ K x₀) ^ (j + e) * r) :
    IsAbelianHeightsIffPred2 ι j f := by
  set π := x - algebraMap ℚ K x₀ with h_step_hyp_21618
  set h := aeval y (mvpolyPolyMvpolyDef_354 P x₀ y₀)
  have e1 : π ^ j * f = h ^ (j + e) * aeval π p + π ^ j * r := by
    apply mul_left_cancel₀ (pow_ne_zero e nat_deg_lt_fld_2)
    calc π ^ e * (π ^ j * f) = π ^ (j + e) * f := by ring
      _ = _ := by rw [heq]; ring
  have IsValIffPred12 := artin_galois_mem_lem_1198 ι
  obtain ⟨h_step_hyp_33522, h_lt_hyp_1410, hylt, h_step_hyp_61502⟩ := val_iff_lem_126 hP hm hB nat_deg_lt_fld_2
  have hB' := hB.2.2 (IsValIffPred10 ι) IsValIffPred12 h_lt_hyp_1410 hylt
  refine ⟨?_, fun O hO => ?_⟩
  · have hmem : π ^ j * f ∈ IsValIffPred10 ι := by
      rw [e1]
      exact add_mem (mul_mem (pow_mem (artin_galois_mem_of_mvpoly_poly_lem_90 IsValIffPred12 h_step_hyp_61502 _) _) (artin_galois_mem_of_mvpoly_poly_lem_90 IsValIffPred12 h_step_hyp_33522 _))
        (mul_mem (pow_mem h_step_hyp_33522 _) (hr _ IsValIffPred12 h_step_hyp_33522))
    have h0 := (hB' _).1 hmem
    rw [map_mul, map_pow, hB.1, HahnSeries.single_pow, one_pow] at h0
    by_cases core_arithmetic_eq_zero_lem_46 : ι f = 0
    · rw [core_arithmetic_eq_zero_lem_46, HahnSeries.order_zero]
      omega
    · rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) core_arithmetic_eq_zero_lem_46,
        HahnSeries.order_single one_ne_zero] at h0
      simp only [nsmul_eq_mul, mul_one] at h0
      omega
  · by_cases hinv : π⁻¹ ∈ O
    · exact Or.inl ((hf O hO).1 hinv)
    have val_fld_6744 : π ∈ O := by simpa using (O.mem_or_inv_mem π⁻¹).resolve_left hinv
    have h_mem_hyp_2612 : y ∈ O := artin_galois_mem_lem_1300 hO val_fld_6744 (separable_nat_deg_lt_lem_2 x₀ hP hm)
    by_cases hy : O.valuation (y - algebraMap ℚ K y₀) < 1
    · exact Or.inr (hB.2.2 O hO (val_lt_of_ideal_prime_lem_2 hinv) hy)
    left
    have hy1 : O.valuation (y - algebraMap ℚ K y₀) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (sub_mem h_mem_hyp_2612 (hO y₀))) (not_lt.1 hy)
    have hy0 : y - algebraMap ℚ K y₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hy1
      exact zero_ne_one hy1
    have h_mem_hyp_1168 : (y - algebraMap ℚ K y₀)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hy1, inv_one])
    obtain ⟨S, hS⟩ := artin_galois_eq_lem_9334 (x₀ := x₀) (y₀ := y₀) hm witt_subspace_prop_of_mvpoly_poly_lem_138
    have h_eq_hyp_5250 : x ∈ O := by simpa [π] using O.add_mem _ _ val_fld_6744 (hO x₀)
    have h_ideal_mem_hyp_32 := O.mul_mem _ _ (eval₂_mem hO h_eq_hyp_5250 h_mem_hyp_2612 S) h_mem_hyp_1168
    have h_weighted_homog_hyp_4 : h = π * (S.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y * (y - algebraMap ℚ K y₀)⁻¹) := by
      rw [← mul_assoc, ← hS, mul_comm (y - algebraMap ℚ K y₀) h, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
    have e2 : f = π ^ e * (S.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y * (y - algebraMap ℚ K y₀)⁻¹) ^ (j + e) *
        aeval π p + r := by
      apply mul_left_cancel₀ (pow_ne_zero j nat_deg_lt_fld_2)
      rw [e1, h_weighted_homog_hyp_4]
      ring_nf
    rw [e2]
    exact add_mem (mul_mem (mul_mem (pow_mem val_fld_6744 _) (pow_mem h_ideal_mem_hyp_32 _)) (artin_galois_mem_of_mvpoly_poly_lem_90 hO val_fld_6744 _)) (hr O hO val_fld_6744)

end ArtinGaloisNs2918

open Polynomial IntermediateField Module Corollaries.Curves ArtinGaloisNs2918 in
theorem artin_galois_prop_lem_2574 (reduced : Corollaries.Curves.ArtinGaloisNs2778) (schemes_curves_prop_lem_330 : Corollaries.Curves.FinrankSubmoduleStruct4) :
    ArtinGaloisNs2918 := by
  intro K _ _ P x y x₀ y₀ ι hP hm witt_subspace_prop_of_mvpoly_poly_lem_138 diff_deriv_eq_lem_12 hK hB j
  set π := x - algebraMap ℚ K x₀ with h_step_hyp_21618
  have h_ne_zero_hyp_1270 : Transcendental ℚ π := fun h => hm.transcendental (by
    have e : x = π + algebraMap ℚ K x₀ := by simp [π]
    rw [e]
    exact h.add (isAlgebraic_algebraMap x₀))
  have nat_deg_lt_fld_2 : π ≠ 0 := h_ne_zero_hyp_1270.ne_zero
  have hπi : Transcendental ℚ π⁻¹ := fun h => h_ne_zero_hyp_1270 (IsAlgebraic.inv_iff.1 h)
  obtain ⟨n₀, hn₀⟩ := schemes_curves_prop_lem_330 ℚ K hK π⁻¹ hπi
  obtain ⟨𝓑, h_step_hyp_8702, h_step_hyp_43530, -⟩ := reduced ℚ K hK π h_ne_zero_hyp_1270
  set n := j + n₀ with hn
  have h_eq_hyp_3614 := hn₀ n (by omega) (IsSubmoduleCoeffWittLtPred π n) (artin_galois_iff_lem_248 π n)
  have hadj : ℚ⟮π⁻¹⟯ = ℚ⟮π⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self ℚ π)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self ℚ π⁻¹)))
  have hd : finrank ℚ⟮π⟯ K = 𝓑.m + 1 := by
    rw [← h_step_hyp_8702, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  rw [hadj, hd] at h_eq_hyp_3614
  have IsValIffPred12 := artin_galois_mem_lem_1198 ι
  obtain ⟨h_step_hyp_33522, h_lt_hyp_1410, hylt, h_step_hyp_61502⟩ := val_iff_lem_126 hP hm hB nat_deg_lt_fld_2
  set A := (submoduleDef_246 π).map (LinearMap.mulLeft ℚ (π ^ n))
  set h := aeval y (mvpolyPolyMvpolyDef_354 P x₀ y₀)
  let β : degreeLT ℚ j →ₗ[ℚ] K :=
    LinearMap.mulLeft ℚ (h ^ n * π ^ n₀) ∘ₗ (aeval π).toLinearMap ∘ₗ (degreeLT ℚ j).subtype
  let φ : IsSubmoduleCoeffWittLtPred π n →ₗ[ℚ] K ⧸ A := A.mkQ ∘ₗ LinearMap.mulLeft ℚ (π ^ n) ∘ₗ (IsSubmoduleCoeffWittLtPred π n).subtype
  set MatrixLinearNs1520 := (polynomialRingsDef_204 π 𝓑 n).map A.mkQ
  set CoreArithmeticNs2000 := LinearMap.range (A.mkQ ∘ₗ β)
  have h_exists_hyp_268 := artin_galois_le_of_sum_lem 𝓑 h_step_hyp_8702 h_step_hyp_43530 n
  have h_mem_hyp_1078 : ∀ u ∈ submoduleDef_246 π, A.mkQ u ∈ MatrixLinearNs1520 := by
    intro u hu
    obtain ⟨s, hs, a, ha, rfl⟩ := Submodule.mem_sup.1 (h_exists_hyp_268 hu)
    rw [map_add, Submodule.mkQ_apply A a, (Submodule.Quotient.mk_eq_zero A).2 ha, add_zero]
    exact Submodule.mem_map_of_mem hs
  have hβ : ∀ p, β p ∈ submoduleDef_246 π := by
    intro p O hO val_fld_6744
    have h_mem_hyp_2612 := artin_galois_mem_lem_1300 hO val_fld_6744 (separable_nat_deg_lt_lem_2 x₀ hP hm)
    exact O.mul_mem _ _ (O.mul_mem _ _ (O.pow_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hO h_mem_hyp_2612 _) _) (O.pow_mem val_fld_6744 _)) (artin_galois_mem_of_mvpoly_poly_lem_90 hO val_fld_6744 _)
  have h_step_hyp_10084 : CoreArithmeticNs2000 ≤ MatrixLinearNs1520 := by
    rintro _ ⟨p, rfl⟩
    exact h_mem_hyp_1078 _ (hβ p)
  have h_step_hyp_32750 : ∀ v, φ v ∈ MatrixLinearNs1520 := fun v => h_mem_hyp_1078 _ (submodule_mem_lem_148 v.2)
  have h_step_hyp_33808 : (IsValIffPred10 ι).valuation h = 1 :=
    polynomial_rings_prop_of_mvpoly_poly_lem_286 IsValIffPred12 h_step_hyp_61502 hylt (artin_galois_ne_zero_of_deriv_lem_4 witt_subspace_prop_of_mvpoly_poly_lem_138 diff_deriv_eq_lem_12)
  have hinj : Function.Injective (A.mkQ ∘ₗ β) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp
    obtain ⟨r, hr, hr'⟩ := hp
    exact Subtype.ext (artin_galois_eq_zero_of_deg_val_lem IsValIffPred12 h_step_hyp_33522 h_lt_hyp_1410 nat_deg_lt_fld_2 h_step_hyp_33808 (hr _ IsValIffPred12 h_step_hyp_33522) (e := n₀) p.2 hr')
  have h_step_hyp_60686 : finrank ℚ CoreArithmeticNs2000 = j := by
    rw [LinearMap.finrank_range_of_inj hinj, (degreeLTEquiv ℚ j).finrank_eq, Module.finrank_fin_fun]
  have : FiniteDimensional ℚ (polynomialRingsDef_204 π 𝓑 n) := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have h_nat_deg_hyp_62 : finrank ℚ MatrixLinearNs1520 ≤ n * (𝓑.m + 1) := (Submodule.finrank_map_le _ _).trans (finrank_le_lem_16 π 𝓑 n)
  refine ⟨(LinearMap.ker (CoreArithmeticNs2000.mkQ ∘ₗ φ)).map (IsSubmoduleCoeffWittLtPred π n).subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    by_cases hfin : FiniteDimensional ℚ (IsSubmoduleCoeffWittLtPred π n)
    · have hc := finrank_le_of_submodule_lem MatrixLinearNs1520 CoreArithmeticNs2000 h_step_hyp_10084 φ h_step_hyp_32750
      rw [h_step_hyp_60686] at hc
      omega
    · rw [Module.finrank_of_not_finite hfin] at h_eq_hyp_3614
      have : j ≤ n * (𝓑.m + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right n (Nat.succ_pos _))
      omega
  · rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at core_arithmetic_eq_lem_15176
    obtain ⟨p, hp⟩ := core_arithmetic_eq_lem_15176
    have hp' := (Submodule.Quotient.eq A).1 hp
    obtain ⟨r, hr, hr'⟩ := hp'
    refine artin_galois_prop_lem_2498 (p := (p : ℚ[X])) hP hm witt_subspace_prop_of_mvpoly_poly_lem_138 hB nat_deg_lt_fld_2 v.2 (neg_mem hr) ?_
    have e : π ^ n * r = h ^ n * π ^ n₀ * aeval π (p : ℚ[X]) - π ^ n * v := hr'
    show π ^ n * (v : K) = h ^ n * π ^ n₀ * aeval π (p : ℚ[X]) + π ^ n * -r
    rw [mul_neg, e]
    ring
end Corollaries.CombinatoricsGraphNs610
