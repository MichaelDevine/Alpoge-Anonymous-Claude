import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.CoreArithmeticNs6IdealNormIdeal

open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

namespace WittSubspaceNs382
variable {F : Type} [Field F] [NumberField F]

section Choice
variable {r : ℕ} (hcc : CoreArithmeticNs3694) (hr : 2 ≤ r)

def IsSubmoduleIffPred (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : WittSubspaceNs76 r :=
  (hcc r (matrixLinearDef_792 a b v) (idealPrimeSpectrumDef v) (top a b v) hr).choose

def artinGaloisDef_864 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (hcc r (matrixLinearDef_792 a b v) (idealPrimeSpectrumDef v) (top a b v) hr).choose_spec.choose

theorem convex_measure_mem_lem_332 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (IsSubmoduleIffPred hcc hr a b v).matrixDef_10 = top a b v ∧ MatrixLinearNs364 (IsSubmoduleIffPred hcc hr a b v) (matrixLinearDef_792 a b v) (idealPrimeSpectrumDef v) (artinGaloisDef_864 hcc hr a b v) ∧
      r * IsLogPrimeEqPred (IsSubmoduleIffPred hcc hr a b v) (matrixLinearDef_792 a b v) (idealPrimeSpectrumDef v) (artinGaloisDef_864 hcc hr a b v) ≤
        r * min (matrixLinearDef_792 a b v) 1 + (r + 2) * idealPrimeSpectrumDef v + matrixLinearDef_792 a b v :=
  (hcc r (matrixLinearDef_792 a b v) (idealPrimeSpectrumDef v) (top a b v) hr).choose_spec.choose_spec

def primeSpectrumPrimeSpectrumDef (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  IsLogPrimeEqPred (IsSubmoduleIffPred hcc hr a b v) (matrixLinearDef_792 a b v) (idealPrimeSpectrumDef v) (artinGaloisDef_864 hcc hr a b v)

def CoreArithmeticNs3170 (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (f : WittSubspaceNs76 r) (t : Fin 5 → 𝓞 F) : Prop :=
  ArtinGaloisNs2626 f θ a b t ∧
  (∀ v ∈ S, IsSubmoduleIffPred hcc hr a b v = f →
    f.WittSubspaceStruct284 (infPlacePrimeSpectrumDef f a b t v) (infPlacePrimeSpectrumDef f a b t v 0 + infPlacePrimeSpectrumDef f a b t v 1 - primeSpectrumPrimeSpectrumDef hcc hr a b v) ∧
    ∑ s, infPlacePrimeSpectrumDef f a b t v s ≤ 6 * nat_deg_exists_lem v (a * b * (a + b)) + 3 * primeSpectrumPrimeSpectrumDef hcc hr a b v) ∧
  ∀ v : InfinitePlace F, f = .inr (low a b v) →
    f.WittSubspaceStruct284 (logInfPlaceDef f θ a b t v)
      (logInfPlaceDef f θ a b t v 0 + logInfPlaceDef f θ a b t v 1 - (logInfPlaceDef f θ a b t v 0 / r + 6 * r)) ∧
    ∑ s, logInfPlaceDef f θ a b t v s ≤ 3 * logInfPlaceDef f θ a b t v 0 + 20 * r

theorem core_arithmetic_eventually_of_abs_lem (hfin : PrimeSpectrumStruct14) (hinf : WittSubspaceNs308) {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : CoreArithmeticValuesNs x θ a b)
    (hθ : 4 * r ≤ θ) (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal)
    (f : WittSubspaceNs76 r) : ∃ t, CoreArithmeticNs3170 hcc hr θ a b S f t := by
  rcases f with linear_recurrence_eq_lem_96 | j
  · obtain ⟨t, hF, ht⟩ := hfin F x θ a b r (.inl linear_recurrence_eq_lem_96) (S.filter fun v => IsSubmoduleIffPred hcc hr a b v = .inl linear_recurrence_eq_lem_96) (matrixLinearDef_792 a b)
      (artinGaloisDef_864 hcc hr a b) hb (by simp) (by
        intro v core_arithmetic_eq_lem_15176
        obtain ⟨core_arithmetic_eq_lem_15176, hc⟩ := Finset.mem_filter.1 core_arithmetic_eq_lem_15176
        obtain ⟨hfr, h_step_hyp_20162, -⟩ := convex_measure_mem_lem_332 hcc hr a b v
        rw [hc] at hfr h_step_hyp_20162
        refine ⟨(hS v).1 core_arithmetic_eq_lem_15176, ?_, h_step_hyp_20162⟩
        rw [hfr]
        exact witt_subspace_eq_of_prime_spectrum_lem_6 a b v)
    refine ⟨t, hF, fun v core_arithmetic_eq_lem_15176 hc => ?_, fun v h => absurd h (by simp)⟩
    unfold primeSpectrumPrimeSpectrumDef
    rw [hc]
    exact ht v (Finset.mem_filter.2 ⟨core_arithmetic_eq_lem_15176, hc⟩)
  · obtain ⟨t, hF, ht⟩ := hinf F x θ a b r j hr hθ hb
    refine ⟨t, hF, fun v _ hc => ?_, fun v h => ?_⟩
    · have := (convex_measure_mem_lem_332 hcc hr a b v).2.1.1
      rw [hc] at this
      simp at this
    · obtain rfl : j = low a b v := Sum.inr_injective h
      have := ht v (abs_le_lem_1646 a b v)
      exact ⟨this.1, this.2.2⟩

end Choice

section Cover
variable {r : ℕ} (hcc : CoreArithmeticNs3694) (hr : 2 ≤ r) (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F)))
  (t : WittSubspaceNs76 r → Fin 5 → 𝓞 F)

def core_arithmetic_nonempty_lem : CoreArithmeticNs2806 r → 𝓞 F := Sum.elim ![a, b] fun x => t x.1 x.2

theorem mvpoly_poly_ideal_eq_lem_38 (f : WittSubspaceNs76 r) {g : MvPolynomial (CoreArithmeticNs2806 r) ℤ} (hg : rename (combinatorics_graph_eq_lem_462 f) g = g) :
    aeval (core_arithmetic_nonempty_lem a b t) g = aeval (matrixDef_458 a b (t f)) g := by
  have : matrixDef_458 a b (t f) = core_arithmetic_nonempty_lem a b t ∘ combinatorics_graph_eq_lem_462 f := by
    funext l; rcases l with i | ⟨g, i⟩ <;> rfl
  rw [this, ← aeval_rename, hg]

theorem val_prod_ne_zero_lem {f : WittSubspaceNs76 r} (hF : ArtinGaloisNs2626 f θ a b (t f)) : aeval (matrixDef_458 a b (t f)) f.tensor_liouville_prop_lem_2 ≠ 0 := by
  unfold WittSubspaceNs76.tensor_liouville_prop_lem_2
  split_ifs with hs
  · intro h0
    have hn := (hF.form 5).1
    have hL := (hF.form 2).1
    have := hF.rel
    simp only [WittSubspaceNs76.mvpolyPolyAbsDef_2, WittSubspaceNs76.tensor_liouville_prop_lem_2, if_pos hs, map_sub, map_mul, map_pow] at this
    rw [h0, zero_mul, mul_zero, zero_pow (matrix_linear_ne_zero_lem f), mul_zero, sub_zero] at this
    exact pow_ne_zero _ (mul_ne_zero hn hL) this
  · simp

theorem witt_subspace_ne_zero_lem_16 {f : WittSubspaceNs76 r} (hF : ArtinGaloisNs2626 f θ a b (t f)) : aeval (core_arithmetic_nonempty_lem a b t) f.lead ≠ 0 := by
  rw [mvpoly_poly_ideal_eq_lem_38 a b t f (witt_subspace_le_lem_34 f)]
  simp only [WittSubspaceNs76.lead, map_mul, map_pow]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (val_prod_ne_zero_lem θ a b t hF)) (pow_ne_zero _ (hF.form 5).1))
    (pow_ne_zero _ (hF.form 2).1)

theorem witt_subspace_le_lem_1178 {f : WittSubspaceNs76 r} (hF : ArtinGaloisNs2626 f θ a b (t f)) (hθ : 0 ≤ θ) :
    logHeightFinrankDef_2 (aeval (core_arithmetic_nonempty_lem a b t) f.lead) ≤ f.wittSubspaceDef_44 * θ := by
  rw [mvpoly_poly_ideal_eq_lem_38 a b t f (witt_subspace_le_lem_34 f)]
  simp only [WittSubspaceNs76.lead, map_mul, map_pow]
  have hu : logHeightFinrankDef_2 (aeval (matrixDef_458 a b (t f)) f.tensor_liouville_prop_lem_2) ≤ (if f.shift then 7 else 0) * θ := by
    unfold WittSubspaceNs76.tensor_liouville_prop_lem_2
    split_ifs with hs
    · have := (hF.flat.2 3).2
      have h7 : f.mvpolyPolyIdealDef 3 = 7 := by rcases f with f | f <;> rfl
      simpa [WittSubspaceNs76.coreArithmeticDef_646, matrixDef_458, h7] using this
    · simp [witt_subspace_eq_zero_lem_246]
  have hn := (hF.form 5).2
  have hL := (hF.form 2).2
  have h1 := combinatorics_graph_le_lem_412 (aeval (matrixDef_458 a b (t f)) f.tensor_liouville_prop_lem_2 ^ 2 * aeval (matrixDef_458 a b (t f)) (f.coreArithmeticDef_646 2) ^ f.e)
    (aeval (matrixDef_458 a b (t f)) f.top ^ (f.e - 1))
  have h2 := combinatorics_graph_le_lem_412 (aeval (matrixDef_458 a b (t f)) f.tensor_liouville_prop_lem_2 ^ 2) (aeval (matrixDef_458 a b (t f)) (f.coreArithmeticDef_646 2) ^ f.e)
  have h3 := log_height_eq_lem_48 (aeval (matrixDef_458 a b (t f)) f.tensor_liouville_prop_lem_2) 2
  have h4 := log_height_eq_lem_48 (aeval (matrixDef_458 a b (t f)) (f.coreArithmeticDef_646 2)) f.e
  have h5 := log_height_eq_lem_48 (aeval (matrixDef_458 a b (t f)) f.top) (f.e - 1)
  have matrix_linear_eq_lem_8308 : f.sum_eq_lem_32 5 = f.coreArithmeticDef_646 2 := rfl
  have e2 : f.sum_eq_lem_32 2 = f.top := rfl
  have h_le_hyp_11112 : f.polynomialRingsDef_520 5 = f.mvpolyPolyIdealDef 2 := rfl
  rw [matrix_linear_eq_lem_8308, h_le_hyp_11112] at hn
  rw [e2] at hL
  have h_log_height_eq_hyp_10 : (f.wittSubspaceDef_44 : ℝ) = (if f.shift then 14 else 0) + f.e * f.mvpolyPolyIdealDef 2 + ((f.e - 1 : ℕ) : ℝ) * f.polynomialRingsDef_520 2 := by
    unfold WittSubspaceNs76.wittSubspaceDef_44; split_ifs <;> push_cast <;> ring
  rw [h_log_height_eq_hyp_10]
  have : ((if f.shift then 7 else 0 : ℝ)) * 2 = (if f.shift then 14 else 0) := by split_ifs <;> norm_num
  have hn' : (f.e : ℝ) * logHeightFinrankDef_2 (aeval (matrixDef_458 a b (t f)) (f.coreArithmeticDef_646 2)) ≤ f.e * (f.mvpolyPolyIdealDef 2 * θ) :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have hL' : ((f.e - 1 : ℕ) : ℝ) * logHeightFinrankDef_2 (aeval (matrixDef_458 a b (t f)) f.top) ≤ ((f.e - 1 : ℕ) : ℝ) * (f.polynomialRingsDef_520 2 * θ) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  push_cast at h3
  nlinarith

variable (F) in
abbrev Place : Type := HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F

def absDef_262 (f : WittSubspaceNs76 r) : Place F → Fin 6 → ℝ := Sum.elim (infPlacePrimeSpectrumDef f a b (t f)) (logInfPlaceDef f θ a b (t f))

def wittSubspaceDef_534 (f : WittSubspaceNs76 r) : Place F → ℝ
  | .inl v => absDef_262 θ a b t f (.inl v) 0 + absDef_262 θ a b t f (.inl v) 1 - primeSpectrumPrimeSpectrumDef hcc hr a b v
  | .inr v => absDef_262 θ a b t f (.inr v) 0 + absDef_262 θ a b t f (.inr v) 1 - (absDef_262 θ a b t f (.inr v) 0 / r + 6 * r)

def absDef_138 (f : WittSubspaceNs76 r) : Place F → Prop
  | .inl v => v ∈ S ∧ IsSubmoduleIffPred hcc hr a b v = f
  | .inr v => f = .inr (low a b v)

def sumDef_242 (f : WittSubspaceNs76 r) (w : Place F) : ℝ :=
  power_2 r * (f.wittSubspaceDef_810 (absDef_262 θ a b t f w) + wittSubspaceDef_534 hcc hr θ a b t f w +
    (1 / 2 - 1 / (2 * power_2 r)) * absDef_262 θ a b t f w 1) - ∑ s, absDef_262 θ a b t f w s

def use (f : WittSubspaceNs76 r) : Finset (Fin 6 → Fin (power_2 r * wittSubspaceDef_864 r + 1)) :=
  Finset.univ.filter fun ψ => ∀ w, absDef_138 hcc hr a b S f w → sumDef_242 hcc hr θ a b t f w ≤ ∑ s, (ψ s : ℕ) * absDef_262 θ a b t f w s

def up (v : HeightOneSpectrum (𝓞 F)) : ℕ := ⌈sumDef_242 hcc hr θ a b t (IsSubmoduleIffPred hcc hr a b v) (.inl v)⌉₊

def matrixLinearDef_886 (v : InfinitePlace F) : ℝ :=
  sumDef_242 hcc hr θ a b t (.inr (low a b v)) (.inr v) -
    power_2 r * WittSubspaceNs76.wittSubspaceDef_810 (Sum.inr (low a b v) : WittSubspaceNs76 r) (absDef_262 θ a b t (.inr (low a b v)) (.inr v))

theorem witt_subspace_lt_lem_188 (f : WittSubspaceNs76 r) : aeval (matrixDef_458 a b (t f)) f.computable_eq_lem_10 = ![a, b, a + b] f.matrixDef_10 := by
  unfold WittSubspaceNs76.computable_eq_lem_10; generalize f.matrixDef_10 = j; fin_cases j <;> simp [matrixDef_458]

theorem prime_spectrum_eq_zero_lem (f : WittSubspaceNs76 r) : aeval (matrixDef_458 a b (t f)) f.snd = ![b, a, a] f.matrixDef_10 := by
  unfold WittSubspaceNs76.snd; generalize f.matrixDef_10 = j; fin_cases j <;> simp [matrixDef_458]

theorem artin_galois_eq_zero_lem_626 {f : WittSubspaceNs76 r} (hF : ArtinGaloisNs2626 f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.WittSubspaceStruct284 (infPlacePrimeSpectrumDef f a b (t f) v) G) : nat_deg_exists_lem v (aeval (matrixDef_458 a b (t f)) f.tensor_liouville_prop_lem_2) = 0 := by
  have hu := val_prod_ne_zero_lem θ a b t hF
  unfold WittSubspaceNs76.tensor_liouville_prop_lem_2 at hu ⊢
  split_ifs with hs
  · rw [if_pos hs] at hu
    have coeff_ne_zero_of_val_lem : ∀ s, aeval (matrixDef_458 a b (t f)) (f.sum_eq_lem_32 s) ≠ 0 := fun s => (hF.form s).1
    have hrel := hF.rel
    simp only [WittSubspaceNs76.mvpolyPolyAbsDef_2, WittSubspaceNs76.tensor_liouville_prop_lem_2, if_pos hs, map_sub, map_mul, map_pow, sub_eq_zero] at hrel
    have h5 : aeval (matrixDef_458 a b (t f)) (f.coreArithmeticDef_646 2) ≠ 0 := coeff_ne_zero_of_val_lem 5
    have h2 : aeval (matrixDef_458 a b (t f)) f.top ≠ 0 := coeff_ne_zero_of_val_lem 2
    have h3 : aeval (matrixDef_458 a b (t f)) (f.coreArithmeticDef_646 0) ≠ 0 := coeff_ne_zero_of_val_lem 3
    have h4 : aeval (matrixDef_458 a b (t f)) (f.coreArithmeticDef_646 1) ≠ 0 := coeff_ne_zero_of_val_lem 4
    have h1 : aeval (matrixDef_458 a b (t f)) f.snd ≠ 0 := coeff_ne_zero_of_val_lem 1
    have := congrArg (nat_deg_exists_lem v) hrel
    rw [artin_galois_eq_lem_18 v (mul_ne_zero h5 h2), artin_galois_ne_zero_lem_4 v h5 h2,
      artin_galois_ne_zero_lem_4 v (pow_ne_zero _ h3) (pow_ne_zero _ (mul_ne_zero h4 (mul_ne_zero hu h1))), artin_galois_eq_lem_18 v h3,
      artin_galois_eq_lem_18 v (mul_ne_zero h4 (mul_ne_zero hu h1)), artin_galois_ne_zero_lem_4 v h4 (mul_ne_zero hu h1), artin_galois_ne_zero_lem_4 v hu h1] at this
    have hr := hG.rel
    have e : (f.e : ℝ) * nat_deg_exists_lem v (aeval (matrixDef_458 a b (t f)) (f.coreArithmeticDef_646 3)) = 0 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) this
      simp only [Nat.cast_add, Nat.cast_mul] at this
      simp only [infPlacePrimeSpectrumDef] at hr
      have matrix_linear_eq_lem_8308 : f.sum_eq_lem_32 5 = f.coreArithmeticDef_646 2 := rfl
      have e2 : f.sum_eq_lem_32 2 = f.top := rfl
      have matrix_linear_eq_lem_9940 : f.sum_eq_lem_32 3 = f.coreArithmeticDef_646 0 := rfl
      have matrix_linear_eq_lem_662 : f.sum_eq_lem_32 4 = f.coreArithmeticDef_646 1 := rfl
      have e1 : f.sum_eq_lem_32 1 = f.snd := rfl
      rw [matrix_linear_eq_lem_8308, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, e1] at hr
      linear_combination hr - this
    have he : (f.e : ℝ) ≠ 0 := by exact_mod_cast matrix_linear_ne_zero_lem f
    exact_mod_cast (mul_eq_zero.1 e).resolve_left he
  · simp [artin_galois_eq_zero_lem_10]

theorem witt_subspace_eq_of_prime_spectrum_lem_14 {f : WittSubspaceNs76 r} (hF : ArtinGaloisNs2626 f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.WittSubspaceStruct284 (infPlacePrimeSpectrumDef f a b (t f) v) G) :
    (nat_deg_exists_lem v (aeval (core_arithmetic_nonempty_lem a b t) (f.lead ^ power_2 r)) : ℝ) = power_2 r * f.wittSubspaceDef_810 (infPlacePrimeSpectrumDef f a b (t f) v) := by
  have hu := val_prod_ne_zero_lem θ a b t hF
  have h5 : aeval (matrixDef_458 a b (t f)) (f.coreArithmeticDef_646 2) ≠ 0 := (hF.form 5).1
  have h2 : aeval (matrixDef_458 a b (t f)) f.top ≠ 0 := (hF.form 2).1
  rw [map_pow, mvpoly_poly_ideal_eq_lem_38 a b t f (witt_subspace_le_lem_34 f)]
  simp only [WittSubspaceNs76.lead, map_mul, map_pow]
  rw [artin_galois_eq_lem_18 v (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2)),
    artin_galois_ne_zero_lem_4 v (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2),
    artin_galois_ne_zero_lem_4 v (pow_ne_zero _ hu) (pow_ne_zero _ h5), artin_galois_eq_lem_18 v hu, artin_galois_eq_lem_18 v h5, artin_galois_eq_lem_18 v h2,
    artin_galois_eq_zero_lem_626 θ a b t hF v hG]
  simp only [WittSubspaceNs76.wittSubspaceDef_810, infPlacePrimeSpectrumDef]
  have matrix_linear_eq_lem_8308 : f.sum_eq_lem_32 5 = f.coreArithmeticDef_646 2 := rfl
  have e2 : f.sum_eq_lem_32 2 = f.top := rfl
  rw [matrix_linear_eq_lem_8308, e2]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (matrix_linear_ne_zero_lem f))]
  ring

theorem witt_subspace_le_of_prime_spectrum_lem_8 (ht : ∀ f, CoreArithmeticNs3170 hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (core_arithmetic_eq_lem_15176 : v ∈ S) :
    power_2 r * matrixLinearDef_792 a b v + (5 * power_2 r / 2 - 1 / 2) * nat_deg_exists_lem v (![b, a, a] (top a b v)) -
      (power_2 r + 3) * primeSpectrumPrimeSpectrumDef hcc hr a b v - 6 * nat_deg_exists_lem v (a * b * (a + b)) ≤
    (up hcc hr θ a b t v : ℝ) - nat_deg_exists_lem v (aeval (core_arithmetic_nonempty_lem a b t) ((IsSubmoduleIffPred hcc hr a b v).lead ^ power_2 r)) := by
  have hfr := (convex_measure_mem_lem_332 hcc hr a b v).1
  have mvpoly_poly_ideal_exists_lem_42 : sumDef_242 hcc hr θ a b t (IsSubmoduleIffPred hcc hr a b v) (.inl v) ≤ up hcc hr θ a b t v := Nat.le_ceil _
  generalize hf : IsSubmoduleIffPred hcc hr a b v = f at hfr mvpoly_poly_ideal_exists_lem_42 ⊢
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v core_arithmetic_eq_lem_15176 hf
  rw [witt_subspace_eq_of_prime_spectrum_lem_14 θ a b t (ht f).1 v hG]
  have hT : (0 : ℝ) < power_2 r := by exact_mod_cast witt_subspace_le_lem_4 r (by omega)
  have h0 : infPlacePrimeSpectrumDef f a b (t f) v 0 = nat_deg_exists_lem v (![b, a, a] (top a b v)) + matrixLinearDef_792 a b v := by
    show (nat_deg_exists_lem v (aeval (matrixDef_458 a b (t f)) f.computable_eq_lem_10) : ℝ) = _
    rw [witt_subspace_lt_lem_188, hfr, witt_subspace_eq_of_prime_spectrum_lem_6]; push_cast; ring
  have h1 : infPlacePrimeSpectrumDef f a b (t f) v 1 = nat_deg_exists_lem v (![b, a, a] (top a b v)) := by
    show (nat_deg_exists_lem v (aeval (matrixDef_458 a b (t f)) f.snd) : ℝ) = _
    rw [prime_spectrum_eq_zero_lem, hfr]
  have hg : wittSubspaceDef_534 hcc hr θ a b t f (.inl v) = infPlacePrimeSpectrumDef f a b (t f) v 0 + infPlacePrimeSpectrumDef f a b (t f) v 1 -
      primeSpectrumPrimeSpectrumDef hcc hr a b v := rfl
  have hn : sumDef_242 hcc hr θ a b t f (.inl v) = power_2 r * (f.wittSubspaceDef_810 (infPlacePrimeSpectrumDef f a b (t f) v) +
      wittSubspaceDef_534 hcc hr θ a b t f (.inl v) + (1 / 2 - 1 / (2 * power_2 r)) * infPlacePrimeSpectrumDef f a b (t f) v 1) -
      ∑ s, infPlacePrimeSpectrumDef f a b (t f) v s := rfl
  rw [hn, hg, h0, h1] at mvpoly_poly_ideal_exists_lem_42
  have e : (power_2 r : ℝ) * (1 / (2 * power_2 r)) = 1 / 2 := by field_simp
  nlinarith [e, hsum, mvpoly_poly_ideal_exists_lem_42]

theorem prime_spectrum_ideal_abs_ne_zero_lem (hr1 : 1 ≤ r) (f : WittSubspaceNs76 r) : f.e ≤ r ^ 2 := by
  rcases f with ⟨_, _, i, _⟩ | j
  · simp only [WittSubspaceNs76.e, Sum.elim_inl]; exact i.isLt
  · simp only [WittSubspaceNs76.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)

theorem prime_spectrum_ideal_prime_le_lem_2 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (core_arithmetic_eq_lem_15176 : x ∈ v.asIdeal) : 1 ≤ nat_deg_exists_lem v x := by
  unfold nat_deg_exists_lem
  refine (FiniteMultiplicity.of_not_isUnit ?_ ?_).le_multiplicity_of_pow_dvd ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
  · rw [pow_one, Ideal.dvd_span_singleton]; exact core_arithmetic_eq_lem_15176

theorem core_arithmetic_le_lem_72 (ht : ∀ f, CoreArithmeticNs3170 hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (core_arithmetic_eq_lem_15176 : v ∈ S)
    (hN : 1 ≤ nat_deg_exists_lem v (a * b * (a + b))) (hex : matrixLinearDef_792 a b v ≤ nat_deg_exists_lem v (a * b * (a + b))) :
    (up hcc hr θ a b t v : ℝ) ≤ 16 * power_2 r * (r ^ 2 + 2) * ((nat_deg_exists_lem v (a * b * (a + b)) : ℝ) + idealPrimeSpectrumDef v) := by
  have hN1 : (1 : ℝ) ≤ nat_deg_exists_lem v (a * b * (a + b)) := by exact_mod_cast hN
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLr : (primeSpectrumPrimeSpectrumDef hcc hr a b v : ℝ) ≤ 3 * nat_deg_exists_lem v (a * b * (a + b)) + 2 * idealPrimeSpectrumDef v := by
    have h1 : (r : ℝ) * primeSpectrumPrimeSpectrumDef hcc hr a b v ≤ r * ((min (matrixLinearDef_792 a b v) 1 : ℕ) : ℝ) + (r + 2) * idealPrimeSpectrumDef v + matrixLinearDef_792 a b v := by
      exact_mod_cast (convex_measure_mem_lem_332 hcc hr a b v).2.2
    have artin_galois_exists_of_submodule_matrix_lem : ((min (matrixLinearDef_792 a b v) 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
    have hM : (matrixLinearDef_792 a b v : ℝ) ≤ nat_deg_exists_lem v (a * b * (a + b)) := by exact_mod_cast hex
    have hδ : (0 : ℝ) ≤ idealPrimeSpectrumDef v := by positivity
    have linear_recurrence_eq_lem_486 : (r : ℝ) * ((min (matrixLinearDef_792 a b v) 1 : ℕ) : ℝ) ≤ r := by nlinarith
    have linear_recurrence_eq_lem_500 : (r + 2 : ℝ) * idealPrimeSpectrumDef v ≤ 2 * r * idealPrimeSpectrumDef v := by nlinarith
    have linear_recurrence_eq_lem_320 : (matrixLinearDef_792 a b v : ℝ) ≤ r * nat_deg_exists_lem v (a * b * (a + b)) := by nlinarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < r)]
  have hfr := (convex_measure_mem_lem_332 hcc hr a b v).1
  have hc : (up hcc hr θ a b t v : ℝ) ≤ max (sumDef_242 hcc hr θ a b t (IsSubmoduleIffPred hcc hr a b v) (.inl v)) 0 + 1 := by
    unfold up
    rcases le_or_gt (sumDef_242 hcc hr θ a b t (IsSubmoduleIffPred hcc hr a b v) (.inl v)) 0 with h | h
    · have h0 := le_max_right (sumDef_242 hcc hr θ a b t (IsSubmoduleIffPred hcc hr a b v) (.inl v)) 0
      rw [Nat.ceil_eq_zero.2 h]
      push_cast
      linarith
    · have := Nat.ceil_lt_add_one h.le; rw [max_eq_left h.le]; linarith
  obtain ⟨f, hf⟩ : ∃ f, IsSubmoduleIffPred hcc hr a b v = f := ⟨_, rfl⟩
  rw [hf] at hfr hc
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v core_arithmetic_eq_lem_15176 hf
  have hn : sumDef_242 hcc hr θ a b t f (.inl v) = power_2 r * (f.wittSubspaceDef_810 (infPlacePrimeSpectrumDef f a b (t f) v) +
      (infPlacePrimeSpectrumDef f a b (t f) v 0 + infPlacePrimeSpectrumDef f a b (t f) v 1 - primeSpectrumPrimeSpectrumDef hcc hr a b v) +
      (1 / 2 - 1 / (2 * power_2 r)) * infPlacePrimeSpectrumDef f a b (t f) v 1) - ∑ s, infPlacePrimeSpectrumDef f a b (t f) v s := rfl
  rw [hn] at hc
  have ho := hG.nonneg
  have hT : (1 : ℝ) ≤ power_2 r := by
    have h1 : 1 ≤ r := by omega
    have := witt_subspace_le_lem_4 r h1
    exact_mod_cast this
  have he : (f.e : ℝ) ≤ r ^ 2 := by
    have h1 : 1 ≤ r := by omega
    exact_mod_cast prime_spectrum_ideal_abs_ne_zero_lem h1 f
  have he1 : (1 : ℝ) ≤ f.e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (matrix_linear_ne_zero_lem f)
  have h_lt_hyp_2168 := Fin.sum_univ_six (infPlacePrimeSpectrumDef f a b (t f) v)
  have h_le_hyp_4022 : (0 : ℝ) ≤ primeSpectrumPrimeSpectrumDef hcc hr a b v := by positivity
  have hlo : f.wittSubspaceDef_810 (infPlacePrimeSpectrumDef f a b (t f) v) ≤ r ^ 2 * ∑ s, infPlacePrimeSpectrumDef f a b (t f) v s := by
    unfold WittSubspaceNs76.wittSubspaceDef_810
    rw [h_lt_hyp_2168]
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hq : (0 : ℝ) ≤ 1 / (2 * power_2 r) := by positivity
  have core_arithmetic_prop_lem_2620 : f.wittSubspaceDef_810 (infPlacePrimeSpectrumDef f a b (t f) v) +
      (infPlacePrimeSpectrumDef f a b (t f) v 0 + infPlacePrimeSpectrumDef f a b (t f) v 1 - primeSpectrumPrimeSpectrumDef hcc hr a b v) +
      (1 / 2 - 1 / (2 * power_2 r)) * infPlacePrimeSpectrumDef f a b (t f) v 1 ≤ (r ^ 2 + 2) * ∑ s, infPlacePrimeSpectrumDef f a b (t f) v s := by
    rw [h_lt_hyp_2168] at hlo ⊢
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have h_le_hyp_1992 : ∑ s, infPlacePrimeSpectrumDef f a b (t f) v s ≤ 15 * nat_deg_exists_lem v (a * b * (a + b)) + 6 * idealPrimeSpectrumDef v := by
    linarith
  have h_sum_le_hyp_26 : 0 ≤ ∑ s, infPlacePrimeSpectrumDef f a b (t f) v s := Finset.sum_nonneg fun s _ => ho s
  have hA : (1 : ℝ) ≤ power_2 r * (r ^ 2 + 2) := by nlinarith
  have hδ : (0 : ℝ) ≤ idealPrimeSpectrumDef v := by positivity
  have linear_recurrence_eq_lem_486 : (power_2 r : ℝ) * (f.wittSubspaceDef_810 (infPlacePrimeSpectrumDef f a b (t f) v) +
      (infPlacePrimeSpectrumDef f a b (t f) v 0 + infPlacePrimeSpectrumDef f a b (t f) v 1 - primeSpectrumPrimeSpectrumDef hcc hr a b v) +
      (1 / 2 - 1 / (2 * power_2 r)) * infPlacePrimeSpectrumDef f a b (t f) v 1) ≤ power_2 r * ((r ^ 2 + 2) * ∑ s, infPlacePrimeSpectrumDef f a b (t f) v s) :=
    mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (by linarith)
  have linear_recurrence_eq_lem_500 : (power_2 r : ℝ) * ((r ^ 2 + 2) * ∑ s, infPlacePrimeSpectrumDef f a b (t f) v s) ≤
      power_2 r * (r ^ 2 + 2) * (15 * nat_deg_exists_lem v (a * b * (a + b)) + 6 * idealPrimeSpectrumDef v) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_hyp_1992 (by linarith)
  have linear_recurrence_eq_lem_320 : (1 : ℝ) ≤ power_2 r * (r ^ 2 + 2) * nat_deg_exists_lem v (a * b * (a + b)) := by nlinarith
  have linear_recurrence_eq_lem_844 : (0 : ℝ) ≤ power_2 r * (r ^ 2 + 2) * idealPrimeSpectrumDef v := by positivity
  have hmax : max (power_2 r * (f.wittSubspaceDef_810 (infPlacePrimeSpectrumDef f a b (t f) v) +
      (infPlacePrimeSpectrumDef f a b (t f) v 0 + infPlacePrimeSpectrumDef f a b (t f) v 1 - primeSpectrumPrimeSpectrumDef hcc hr a b v) +
      (1 / 2 - 1 / (2 * power_2 r)) * infPlacePrimeSpectrumDef f a b (t f) v 1) - ∑ s, infPlacePrimeSpectrumDef f a b (t f) v s) 0 ≤
      power_2 r * (r ^ 2 + 2) * (15 * nat_deg_exists_lem v (a * b * (a + b)) + 6 * idealPrimeSpectrumDef v) :=
    max_le (by linarith) (by positivity)
  have hfin : (up hcc hr θ a b t v : ℝ) ≤ power_2 r * (r ^ 2 + 2) * (15 * nat_deg_exists_lem v (a * b * (a + b)) + 6 * idealPrimeSpectrumDef v) + 1 := by
    linarith
  linarith

theorem log_le_of_inf_place_lem_6 (ht : ∀ f, CoreArithmeticNs3170 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    (100000 * r - 100003 : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) -
      (600000 * r ^ 2 + 20 * r) ≤ matrixLinearDef_886 hcc hr θ a b t v := by
  unfold matrixLinearDef_886
  generalize hj : low a b v = j
  have hG := (ht (.inr j)).2.2 v (by rw [hj])
  obtain ⟨hG, hsum⟩ := hG
  have hT : (power_2 r : ℝ) = 100000 * r := by unfold power_2; push_cast; ring
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : logInfPlaceDef (Sum.inr j : WittSubspaceNs76 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (matrixDef_458 a b (t (.inr j))) (WittSubspaceNs76.computable_eq_lem_10 (Sum.inr j : WittSubspaceNs76 r)) : 𝓞 F) : F)) = _
    rw [witt_subspace_lt_lem_188]; simp [WittSubspaceNs76.matrixDef_10]
  have hlo : WittSubspaceNs76.wittSubspaceDef_810 (Sum.inr j : WittSubspaceNs76 r) (absDef_262 θ a b t (.inr j) (.inr v)) = absDef_262 θ a b t (.inr j) (.inr v) 5 := by
    simp [WittSubspaceNs76.wittSubspaceDef_810, WittSubspaceNs76.e]
  unfold sumDef_242
  rw [hlo]
  show (100000 * r - 100003 : ℝ) * _ - _ ≤ power_2 r * (logInfPlaceDef _ θ a b (t (.inr j)) v 5 +
    (logInfPlaceDef _ θ a b (t (.inr j)) v 0 + logInfPlaceDef _ θ a b (t (.inr j)) v 1 -
      (logInfPlaceDef _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * power_2 r)) * logInfPlaceDef _ θ a b (t (.inr j)) v 1) -
    ∑ s, logInfPlaceDef _ θ a b (t (.inr j)) v s - power_2 r * logInfPlaceDef _ θ a b (t (.inr j)) v 5
  rw [← h0]
  have h_le_hyp_1830 := hG.nonneg 1
  have h_le_hyp_1724 := hG.nonneg 0
  have h_ne_zero_hyp_318 : (power_2 r : ℝ) ≠ 0 := ne_of_gt (by rw [hT]; linarith)
  have h_eq_hyp_4180 : (r : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e : (power_2 r : ℝ) * (1 / (2 * power_2 r)) = 1 / 2 := by field_simp
  have e2 : (power_2 r : ℝ) * (logInfPlaceDef (Sum.inr j : WittSubspaceNs76 r) θ a b (t (.inr j)) v 0 / r) =
      100000 * logInfPlaceDef (Sum.inr j : WittSubspaceNs76 r) θ a b (t (.inr j)) v 0 := by
    rw [hT]; field_simp
  have h_le_hyp_14966 : 0 ≤ (power_2 r : ℝ) * logInfPlaceDef (Sum.inr j : WittSubspaceNs76 r) θ a b (t (.inr j)) v 1 := by positivity
  rw [hT] at h_le_hyp_14966 e e2 ⊢
  nlinarith [e, e2, hsum, h_le_hyp_14966, h_le_hyp_1830, h_le_hyp_1724]

theorem log_le_of_inf_place_lem_10 (ht : ∀ f, CoreArithmeticNs3170 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    0 ≤ θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)) := by
  generalize hj : low a b v = j
  have hG := ((ht (.inr j)).2.2 v (by rw [hj])).1.nonneg 0
  have h0 : logInfPlaceDef (Sum.inr j : WittSubspaceNs76 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (matrixDef_458 a b (t (.inr j))) (WittSubspaceNs76.computable_eq_lem_10 (Sum.inr j : WittSubspaceNs76 r)) : 𝓞 F) : F)) = _
    rw [witt_subspace_lt_lem_188]; simp [WittSubspaceNs76.matrixDef_10]
  rw [h0] at hG; exact hG

theorem log_abs_le_of_inf_place_lem_2 (ht : ∀ f, CoreArithmeticNs3170 hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    |matrixLinearDef_886 hcc hr θ a b t v| ≤ (8 * power_2 r + 3) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) +
      (46 * power_2 r + 20) * r := by
  unfold matrixLinearDef_886
  generalize hj : low a b v = j
  obtain ⟨hG, hsum⟩ := (ht (.inr j)).2.2 v (by rw [hj])
  have h0 : logInfPlaceDef (Sum.inr j : WittSubspaceNs76 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (matrixDef_458 a b (t (.inr j))) (WittSubspaceNs76.computable_eq_lem_10 (Sum.inr j : WittSubspaceNs76 r)) : 𝓞 F) : F)) = _
    rw [witt_subspace_lt_lem_188]; simp [WittSubspaceNs76.matrixDef_10]
  have hlo : WittSubspaceNs76.wittSubspaceDef_810 (Sum.inr j : WittSubspaceNs76 r) (absDef_262 θ a b t (.inr j) (.inr v)) = absDef_262 θ a b t (.inr j) (.inr v) 5 := by
    simp [WittSubspaceNs76.wittSubspaceDef_810, WittSubspaceNs76.e]
  unfold sumDef_242
  rw [hlo]
  show |power_2 r * (logInfPlaceDef _ θ a b (t (.inr j)) v 5 +
    (logInfPlaceDef _ θ a b (t (.inr j)) v 0 + logInfPlaceDef _ θ a b (t (.inr j)) v 1 -
      (logInfPlaceDef _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * power_2 r)) * logInfPlaceDef _ θ a b (t (.inr j)) v 1) -
    ∑ s, logInfPlaceDef _ θ a b (t (.inr j)) v s - power_2 r * logInfPlaceDef _ θ a b (t (.inr j)) v 5| ≤ _
  rw [← h0]
  have ho := hG.nonneg
  have h_lt_hyp_2168 := Fin.sum_univ_six (logInfPlaceDef (Sum.inr j : WittSubspaceNs76 r) θ a b (t (.inr j)) v)
  have hT : (1 : ℝ) ≤ power_2 r := by
    have h1 : 1 ≤ r := by omega
    have := witt_subspace_le_lem_4 r h1
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  set o := logInfPlaceDef (Sum.inr j : WittSubspaceNs76 r) θ a b (t (.inr j)) v with h_step_hyp_18830
  have e2 : (power_2 r : ℝ) * ((1 / 2 - 1 / (2 * power_2 r)) * o 1) = power_2 r * o 1 / 2 - o 1 / 2 := by
    field_simp
  have p1 : 0 ≤ (power_2 r : ℝ) * (o 0 - o 0 / r) := mul_nonneg (by linarith) (sub_nonneg.2 (div_le_self (ho 0) hr1))
  have h_le_hyp_11570 : o 1 ≤ 3 * o 0 + 20 * r := by
    rw [h_lt_hyp_2168] at hsum; linarith [ho 0, ho 2, ho 3, ho 4, ho 5]
  have p2 : (power_2 r : ℝ) * o 1 ≤ power_2 r * (3 * o 0 + 20 * r) := mul_le_mul_of_nonneg_left h_le_hyp_11570 (by linarith)
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ (power_2 r : ℝ) * o 1 := mul_nonneg (by linarith) (ho 1)
  have matrix_linear_le_lem_512 : 0 ≤ (power_2 r : ℝ) * (o 0 / r) := mul_nonneg (by linarith) (div_nonneg (ho 0) (by linarith))
  have core_arithmetic_iff_lem_736 : 0 ≤ (power_2 r : ℝ) * o 0 := mul_nonneg (by linarith) (ho 0)
  have matrix_linear_eq_lem_10522 : 0 ≤ (power_2 r : ℝ) * r := by nlinarith
  have h_sum_le_hyp_26 : 0 ≤ ∑ s, o s := Finset.sum_nonneg fun s _ => ho s
  rw [abs_le]
  constructor <;> nlinarith [e2, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522, hsum, h_sum_le_hyp_26, ho 0, ho 1]

theorem witt_subspace_prop_lem_100 (ht : ∀ f, CoreArithmeticNs3170 hcc hr θ a b S f (t f)) (f : WittSubspaceNs76 r) (w : Place F) (hw : absDef_138 hcc hr a b S f w) :
    f.WittSubspaceStruct284 (absDef_262 θ a b t f w) (wittSubspaceDef_534 hcc hr θ a b t f w) := by
  rcases w with v | v
  · exact ((ht f).2.1 v hw.1 hw.2).1
  · exact ((ht f).2.2 v hw).1

end Cover
end WittSubspaceNs382

end Arithmetic2.Flat.CoreArithmeticNs6
