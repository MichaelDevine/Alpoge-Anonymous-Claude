import Proofs.WittSubspace.OneWittSubspaceNs76
import Proofs.WittSubspace.WittSubspaceNs654TotDegLe
import Proofs.CoreArithmetic.CoreArithmeticNs2672CoreArithmeticLe
import Proofs.WittSubspace.Data2LogLeInf
import Proofs.CoreArithmetic.AllDegreesFormLogLe1510
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLe
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic2.Flat.One
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain
open Arithmetic2.WittSubspaceNs82 Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace WittSubspaceNs382
variable {F : Type} [Field F] [NumberField F]

def ArtinGaloisNs1492 (r o δ : ℕ) : Prop := 0 < o ∧ ((r ^ 2 ≤ o ∧ r * δ ≤ o) ∨ (o < r ^ 2 ∧ δ ≤ 1))

def IsWittSubspaceLtPred16 (r o : ℕ) : ℕ := if o < r ^ 2 then o else r

def mvpolyPolyMvpolyDef_70 (r o : ℕ) : ℕ := if o < r ^ 2 then 1 else o / r

def IsWittSubspaceLePred80 (r : ℕ) (hr : 1 ≤ r) (j : Fin 3) (o : ℕ) : WittSubspaceNs76 r :=
  (j, some ⟨min (IsWittSubspaceLtPred16 r o - 1) (r ^ 2 - 1), by have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr; omega⟩)

theorem witt_subspace_le_lem_700 (r : ℕ) (hr : 2 ≤ r) (j : Fin 3) {o : ℕ} (ho : 0 < o) : (IsWittSubspaceLePred80 r (by omega) j o).e = IsWittSubspaceLtPred16 r o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  simp only [IsWittSubspaceLePred80, WittSubspaceNs76.e, Option.elim, IsWittSubspaceLtPred16]
  split_ifs with h <;> omega

theorem witt_subspace_le_lem_816 {r o δ : ℕ} (hr : 2 ≤ r) (h : ArtinGaloisNs1492 r o δ) :
    0 < mvpolyPolyMvpolyDef_70 r o ∧ δ ≤ mvpolyPolyMvpolyDef_70 r o ∧ IsWittSubspaceLtPred16 r o * mvpolyPolyMvpolyDef_70 r o ≤ o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  obtain ⟨h0, h⟩ := h
  simp only [mvpolyPolyMvpolyDef_70, IsWittSubspaceLtPred16]
  split_ifs with ho
  · refine ⟨one_pos, ?_, by omega⟩
    rcases h with h | h
    · omega
    · exact h.2
  · rcases h with h | h
    · refine ⟨Nat.div_pos (by omega) (by omega), (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [h.2]),
        Nat.mul_div_le o r⟩
    · omega

theorem witt_subspace_le_lem_14 {x : F} {t : ℕ} (hsize : (artin_galois_eq_lem_56 t : ℝ) * idealFinrankLogDef_2 (order t) F ≤ AbcStatement.ht x)
    (h_eq_hyp_5498 : 40 ≤ idealFinrankLogDef_2 (order t) F) : 8 * idealFinrankLogDef_2 (order t) F ≤ AbcStatement.ht x := by
  have : (8 : ℝ) ≤ artin_galois_eq_lem_56 t := by
    have : 8 ≤ artin_galois_eq_lem_56 t := by
      simp only [artin_galois_eq_lem_56, IsConvexMeasureLePred64, wittSubspaceDef_336]; nlinarith [Nat.zero_le (order t)]
    exact_mod_cast this
  nlinarith

theorem witt_subspace_le_lem_1036 {x : F} {t : ℕ} (hsize : (artin_galois_eq_lem_56 t : ℝ) * idealFinrankLogDef_2 (order t) F ≤ AbcStatement.ht x)
    (h_eq_hyp_5498 : 40 ≤ idealFinrankLogDef_2 (order t) F) : 4 * (IsConvexMeasureLePred64 t : ℝ) ≤ AbcStatement.ht x + idealFinrankLogDef_2 (order t) F := by
  have : (IsConvexMeasureLePred64 t : ℝ) ≤ artin_galois_eq_lem_56 t := by
    have : IsConvexMeasureLePred64 t ≤ artin_galois_eq_lem_56 t := by
      have hm1 : 1 ≤ IsConvexMeasureLePred64 t := by unfold IsConvexMeasureLePred64 wittSubspaceDef_336; omega
      have h2 : 1 ≤ IsConvexMeasureLePred64 t ^ 2 + order t := by nlinarith
      simp only [artin_galois_eq_lem_56]
      calc IsConvexMeasureLePred64 t = IsConvexMeasureLePred64 t * 1 := (mul_one _).symm
        _ ≤ IsConvexMeasureLePred64 t * (IsConvexMeasureLePred64 t ^ 2 + order t) := Nat.mul_le_mul_left _ h2
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ IsConvexMeasureLePred64 t := Nat.cast_nonneg _
  nlinarith

theorem witt_subspace_eq_of_mvpoly_poly_lem_490 {ι : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (h_lin_indep_not_hyp : ∀ k : Fin 2, primeDef_54 2 (m + 1) k = (fun _ : Fin 2 ⊕ ι => m + 1) (Sum.inl k)) (h : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) :
    rename (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372.IsPrimeEqPred54 Sum.inl h_lin_indep_not_hyp) (IsPolynomialRingsExistsPred102 p (primeDef_54 2 (m + 1)) (AlgClosureLoc6 p) h) =
      IsPolynomialRingsExistsPred102 p (fun _ : Fin 2 ⊕ ι => m + 1) (AlgClosureLoc6 p) (rename Sum.inl h) := by
  have key : (rename (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372.IsPrimeEqPred54 Sum.inl h_lin_indep_not_hyp)).comp (IsPolynomialRingsExistsPred102 p (primeDef_54 2 (m + 1)) (AlgClosureLoc6 p)) =
      (IsPolynomialRingsExistsPred102 p (fun _ : Fin 2 ⊕ ι => m + 1) (AlgClosureLoc6 p)).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow,
      ← PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372.witt_eq_lem_10 (p := p) (K := AlgClosureLoc6 p) (dep := fun _ : Fin 2 ⊕ ι => m + 1)
        (h_step_hyp_6540 := primeDef_54 2 (m + 1)) (φ := Sum.inl) h_lin_indep_not_hyp y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key h

theorem log_height_eq_lem_48 (x : 𝓞 F) (n : ℕ) : logHeightFinrankDef_2 (x ^ n) ≤ n * logHeightFinrankDef_2 x := by
  induction n with
  | zero => simp [logHeightFinrankDef_2, house_eq_sup']
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [(PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F (x ^ n) x).1]

theorem artin_galois_ne_zero_lem_4 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    nat_deg_exists_lem v (x * y) = nat_deg_exists_lem v x + nat_deg_exists_lem v y := by
  unfold nat_deg_exists_lem
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem artin_galois_eq_zero_lem_10 (v : HeightOneSpectrum (𝓞 F)) : nat_deg_exists_lem v (1 : 𝓞 F) = 0 := by
  unfold nat_deg_exists_lem; rw [Ideal.span_singleton_one]
  have h_eq_hyp_2426 : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit h_eq_hyp_2426 (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem artin_galois_eq_lem_18 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : nat_deg_exists_lem v (x ^ n) = n * nat_deg_exists_lem v x := by
  induction n with
  | zero => simp [artin_galois_eq_zero_lem_10]
  | succ n ih => rw [pow_succ, artin_galois_ne_zero_lem_4 v (pow_ne_zero _ hx) hx, ih]; ring

theorem inf_place_ideal_ne_zero_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ nat_deg_exists_lem v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem inf_place_log_ne_zero_lem {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

theorem prime_spectrum_log_le_of_inf_place_lem {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : Real.log (v (x : F)) ≤ logHeightFinrankDef_2 x :=
  (Real.log_le_iff_le_exp (inf_place_log_ne_zero_lem hx v)).2 (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.WittSubspaceNs446.inf_place_ideal_norm_ideal_le_lem_4 v x)

theorem fin_place_log_le_lem (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ mass_2 v := by
  have core_arithmetic_eq_lem_15176 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 core_arithmetic_eq_lem_15176)

theorem finrank_le_lem_222 : 2 ≤ finrankExpDef_4 F := by
  unfold finrankExpDef_4
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp (log_le_lem_1510 F)
  have has_deriv_eq_lem_62 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

theorem log_exp_le_lem {artinGaloisDef_864 matrixDef_726 lv θ R G ArtinGaloisNs842 : ℝ} (polynomial_rings_eq_of_mvpoly_poly_lem_1356 : 0 < artinGaloisDef_864) (suppCoeffSumDef_2 : 0 < matrixDef_726) (hR : 0 < R) (hG : 0 ≤ G) (h_mem_hyp_258 : 0 ≤ ArtinGaloisNs842)
    (h1 : R * Real.log artinGaloisDef_864 ≤ (R - 1) * θ + Real.log lv) (h2 : (R + 1) * θ - 2 * R ≤ Real.log matrixDef_726) (n k : ℕ)
    (hn : (n : ℝ) = G) (hk : (k : ℝ) = ArtinGaloisNs842) :
    artinGaloisDef_864 ^ n * Real.exp (G * (θ - Real.log lv) / R - 2 * R * ArtinGaloisNs842 + ArtinGaloisNs842 * (R + 1) * θ) ≤ matrixDef_726 ^ k * Real.exp (G * θ) := by
  have artin_galois_eq_lem_6348 : G * Real.log artinGaloisDef_864 ≤ G * (((R - 1) * θ + Real.log lv) / R) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).2 (by linarith)) hG
  have core_arithmetic_eq_of_matrix_lem_356 : G * (((R - 1) * θ + Real.log lv) / R) + G * (θ - Real.log lv) / R = G * θ := by
    field_simp; ring
  have h_le_hyp_918 : ArtinGaloisNs842 * ((R + 1) * θ - 2 * R) ≤ ArtinGaloisNs842 * Real.log matrixDef_726 := mul_le_mul_of_nonneg_left h2 h_mem_hyp_258
  have e1 : artinGaloisDef_864 ^ n = Real.exp (n * Real.log artinGaloisDef_864) := by rw [Real.exp_nat_mul, Real.exp_log polynomial_rings_eq_of_mvpoly_poly_lem_1356]
  have e2 : matrixDef_726 ^ k = Real.exp (k * Real.log matrixDef_726) := by rw [Real.exp_nat_mul, Real.exp_log suppCoeffSumDef_2]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add, hn, hk]
  exact Real.exp_le_exp.2 (by linarith)

theorem convex_measure_le_lem_2116 {t : ℕ} (hCE : WittSubspaceNs228) (h_step_hyp_21358 : IsPrimeEqPred40 3 (wittSubspaceDef_768 3) (wittSubspaceDef_748 3) (mvpolyPolyDef_960 3))
    (c : CombinatoricsGraphNs30 F (order t) (degree_2 t) (CoreArithmeticNs2806 (IsConvexMeasureLePred64 t)) (WittSubspaceNs76 (IsConvexMeasureLePred64 t)) (WittSubspaceNs76 (IsConvexMeasureLePred64 t)) Unit)
    (hρ : c.ρ = WittSubspaceNs76.mvpolyPolyAbsDef_2) (hw : c.w = mvpolyPolyIdealDef (IsConvexMeasureLePred64 t))
    (hΛ : ∀ f, c.Λ f = X (.inr (f, 2)) ^ wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)))
    (val_fld_4140 : ∀ f, c.lam f = wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) * f.mvpolyPolyIdealDef 2)
    (hμ : ∀ f, c.μ f = fun _ => X (.inr (f, 0)) ^ f.wittSubspaceDef_534 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)))
    (h_eq_hyp_9392 : ∀ f, c.mu f = fun _ => f.wittSubspaceDef_534 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) * f.mvpolyPolyIdealDef 0)
    (h_step_hyp_24126 : ∀ f, c.use f = Finset.univ) (hE : c.E = IsCoeffNatDegTotDegLePred (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t))) :
    ∀ (p : ℕ) [Fact p.Prime], degree_2 t < p →
      ∃ (h : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ degree_2 t ∧
        IsPolynomialRingsExistsPred102 p (fun _ : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t) => order t) (AlgClosureLoc6 p) (rename .inl h) ∈
          Submodule.span (AlgClosureLoc6 p) {P | c.IsArtinGaloisMemPred54 p P} * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (degree_2 t) := by
  intro p _ hp
  have hr1 : 1 ≤ (IsConvexMeasureLePred64 t) := by unfold IsConvexMeasureLePred64 wittSubspaceDef_336; omega
  obtain ⟨hn1, -, hn3, h_le_hyp_8176, h_le_hyp_11738⟩ := WittSubspaceNs654.matrix_linear_le_lem_2140 t
  have hcd : mvpolyPolyDef_960 3 (computable_eq_lem_26 t) ≤ degree_2 t := Nat.le_add_left _ _
  have hsq := WittSubspaceNs654.witt_subspace_le_lem_316 t
  have h_lt_hyp_1594 : (IsConvexMeasureLePred64 t) ^ 2 < p := by omega
  have h_step_hyp_31548 : mvpolyPolyDef_960 3 (computable_eq_lem_26 t) < p := by omega
  have h_step_hyp_40508 : ((IsCoeffNatDegTotDegLePred (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) : ℕ) : ℝ) ≤ degree_2 t := by
    exact_mod_cast hn3.trans (WittSubspaceNs654.witt_subspace_le_lem_544 t)
  have hk : 4 * ((IsConvexMeasureLePred64 t) ^ 2 + 2) * wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1 ≤ degree_2 t := by
    generalize wittSubspaceDef_902 (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) = C at h_le_hyp_8176 h_le_hyp_11738 ⊢
    generalize IsConvexMeasureLePred64 t ^ 2 = ArtinGaloisNs2232 at hn1 h_le_hyp_11738 ⊢
    generalize degree_2 t = k at h_le_hyp_11738 ⊢
    nlinarith
  have hinj : Function.Injective (fun v : Fin 3 => ((matrix_linear_exists_of_poly_lem v : WittSubspaceNs46 p)).coeff 0) := by
    have hp3 : 3 ≤ p := by omega
    have hc : ∀ z : ℤ, ((z : WittSubspaceNs46 p)).coeff 0 = (z : AlgClosureLoc6 p) := fun z =>
      map_intCast (WittVector.constantCoeff (p := p) (R := AlgClosureLoc6 p)) z
    have h2 : (2 : AlgClosureLoc6 p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : AlgClosureLoc6 p) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff (AlgClosureLoc6 p) p] at h'
      have := Nat.le_of_dvd two_pos h'; omega
    intro i j hij
    simp only [hc] at hij
    fin_cases i <;> fin_cases j <;> simp [matrix_linear_exists_of_poly_lem] at hij ⊢ <;>
      first | (apply h2; linear_combination hij) | (apply h2; linear_combination -hij)
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hhom, hδ, hmem⟩ := h_step_hyp_21358 (computable_eq_lem_26 t) p (AlgClosureLoc6 p) (fun j => (matrix_linear_exists_of_poly_lem j : WittSubspaceNs46 p)) ((IsConvexMeasureLePred64 t) ^ 2) hinj h_lt_hyp_1594 h_step_hyp_31548
  refine ⟨h, δ, infPlaceFinPlaceDiscrDef, hhom, hδ.trans hcd, ?_⟩
  have h_lin_indep_not_hyp : ∀ k : Fin 2, primeDef_54 2 ((wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1) k = (fun _ : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t) => (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1) (Sum.inl k) := fun _ => rfl
  have h_step_hyp_18436 : ev (AlgClosureLoc6 p) (primeDef_54 2 ((wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1)) (fun i => threeSiteGhzOrWittVar p (fun _ : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t) => (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1) (AlgClosureLoc6 p) (.inl i)) =
      rename (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372.IsPrimeEqPred54 Sum.inl h_lin_indep_not_hyp) :=
    PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372.witt_subspace_eq_lem_720 (p := p) (K := AlgClosureLoc6 p) (dep := fun _ : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t) => (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1)
      (h_step_hyp_6540 := primeDef_54 2 ((wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1)) (φ := Sum.inl) h_lin_indep_not_hyp
  have ho : order t = wittSubspaceDef_748 3 (computable_eq_lem_26 t) + 1 := rfl
  have h_step_hyp_40868 : IsPolynomialRingsExistsPred102 p (fun _ : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t) => order t) (AlgClosureLoc6 p) (rename .inl h) =
      rename (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372.IsPrimeEqPred54 Sum.inl h_lin_indep_not_hyp) (IsPolynomialRingsExistsPred102 p (primeDef_54 2 ((wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1)) (AlgClosureLoc6 p) h) :=
    (witt_subspace_eq_of_mvpoly_poly_lem_490 (ι := WittSubspaceNs76 (IsConvexMeasureLePred64 t) × Fin 3) p (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) h_lin_indep_not_hyp h).symm
  rw [h_step_hyp_40868]
  refine Submodule.span_induction (p := fun x _ => rename (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372.IsPrimeEqPred54 Sum.inl h_lin_indep_not_hyp) x ∈ _)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [map_mul]
    refine Submodule.mul_mem_mul (Submodule.subset_span ?_) ?_
    · have hP1 : P ∈ IsSubmoduleAbsLePred p (primeDef_54 2 ((wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1)) (AlgClosureLoc6 p) 1 (2 * ((MatrixLinearNs1090 (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) : ℝ) * ((computable_eq_lem_26 t) + (wittSubspaceDef_768 3)))) := (Submodule.mem_inf.1 hP).1
      refine ⟨?_, fun f => ?_⟩
      · refine PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372.witt_subspace_mem_lem_462 (p := p) (K := AlgClosureLoc6 p)
          (dep := fun _ : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t) => (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1) (h_step_hyp_6540 := primeDef_54 2 ((wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1)) (φ := Sum.inl) (ω := 1) h_lin_indep_not_hyp fun a ha => ?_
        have h1 := hP1 ha
        have h2 : (2 * ((MatrixLinearNs1090 (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) : ℝ) * ((computable_eq_lem_26 t : ℝ) + (wittSubspaceDef_768 3 : ℝ)))) =
            ((IsCoeffNatDegTotDegLePred (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) : ℕ) : ℝ) := by
          push_cast [IsCoeffNatDegTotDegLePred]; ring
        exact h1.trans (h2.le.trans h_step_hyp_40508)
      · have := hCE p (IsConvexMeasureLePred64 t) (wittSubspaceDef_768 3) (computable_eq_lem_26 t) (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) (degree_2 t) f P hr1 hk hP
        rw [h_step_hyp_18436] at this
        rw [hρ, hw, hΛ, val_fld_4140, hμ, h_eq_hyp_9392, h_step_hyp_24126, hE]
        exact this
    · refine PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372.witt_subspace_mem_lem_462 (p := p) (K := AlgClosureLoc6 p)
          (dep := fun _ : CoreArithmeticNs2806 (IsConvexMeasureLePred64 t) => (wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1) (h_step_hyp_6540 := primeDef_54 2 ((wittSubspaceDef_748 3 (computable_eq_lem_26 t)) + 1)) (φ := Sum.inl) (ω := 1) h_lin_indep_not_hyp fun a ha => ?_
      have h1 := hA ha
      have h2 : (δ : ℝ) ≤ degree_2 t := by exact_mod_cast hδ.trans hcd
      exact h1.trans h2
  · simp only [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

end WittSubspaceNs382

theorem witt_subspace_eq_lem_1886 : WittSubspaceNs382 := by
  intro hFE h_exists_hyp_322 cardDef_78 convexMeasureDef_844 h_step_hyp_34482 hCE h_step_hyp_21358 F _ _ x t hx0 hx1 hsize h_integral_hyp_2
  set r := IsConvexMeasureLePred64 t with h_step_hyp_7974
  set l := computable_eq_lem_26 t with h_step_hyp_6946
  set m := wittSubspaceDef_748 3 (computable_eq_lem_26 t) with h_eq_hyp_2040
  set s := wittSubspaceDef_768 3 with h_step_hyp_21154
  set C := wittSubspaceDef_902 s l m with h_step_hyp_20810
  have norm_le_lem_480 : 2 ≤ r := by simp only [h_step_hyp_7974, IsConvexMeasureLePred64, wittSubspaceDef_336]; omega
  obtain ⟨Δ, h_le_hyp_10234, h_step_hyp_21900, h_step_hyp_6508, h_eq_hyp_5498⟩ := hFE F (order t) (by simp [order])
  set ν := idealFinrankLogDef_2 (order t) F with h_step_hyp_31554
  have h_dvd_hyp_98 : 8 * ν ≤ AbcStatement.ht x := WittSubspaceNs382.witt_subspace_le_lem_14 hsize h_eq_hyp_5498
  obtain ⟨a, b, hB, hN⟩ := h_exists_hyp_322 F x Δ ν hx0 hx1 h_le_hyp_10234 h_step_hyp_6508 h_dvd_hyp_98
  set θ := AbcStatement.ht x + ν with h_step_hyp_25090
  have h_step_hyp_35472 : 4 * (r : ℝ) ≤ θ := WittSubspaceNs382.witt_subspace_le_lem_1036 hsize h_eq_hyp_5498
  obtain ⟨S0, j, j', val_fld_2938, val_fld_4718, h_step_hyp_39780, h_step_hyp_54132⟩ := h_step_hyp_34482 F x Δ θ a b hB
  set o : HeightOneSpectrum (𝓞 F) → ℕ := fun v => nat_deg_exists_lem v (poly_eq_lem_2 (j v) a b) with h_step_hyp_53020
  set S := S0.filter (fun v => WittSubspaceNs382.ArtinGaloisNs1492 r (o v) (nat_deg_exists_lem v Δ)) with h_step_hyp_29150
  set cls : HeightOneSpectrum (𝓞 F) → WittSubspaceNs76 r := fun v => WittSubspaceNs382.IsWittSubspaceLePred80 r (by omega) (j v) (o v) with h_step_hyp_45332
  set y : HeightOneSpectrum (𝓞 F) → ℕ := fun v => WittSubspaceNs382.mvpolyPolyMvpolyDef_70 r (o v) with h_step_hyp_61354
  have h_step_hyp_9142 : ∀ f : WittSubspaceNs76 r, ∃ matrix_linear_eq_zero_of_norm_lem_2 : Fin 3 → 𝓞 F, ArtinGaloisNs2626 f Δ θ a b matrix_linear_eq_zero_of_norm_lem_2 ∧
      (∀ v ∈ S, cls v = f → nat_deg_exists_lem v (matrix_linear_eq_zero_of_norm_lem_2 0) = y v ∧ nat_deg_exists_lem v (matrix_linear_eq_zero_of_norm_lem_2 2) = nat_deg_exists_lem v Δ) ∧
      (f.2 = none → ∀ v : InfinitePlace F, r * Real.log (v (matrix_linear_eq_zero_of_norm_lem_2 0)) ≤ (r - 1) * θ +
        Real.log (v ((poly_eq_lem_2 f.1 a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (matrix_linear_eq_zero_of_norm_lem_2 2))) := by
    intro f
    obtain ⟨ideal_zmod_eventually_lem, i⟩ := f
    cases i with
    | none =>
      obtain ⟨matrix_linear_eq_zero_of_norm_lem_2, hF, core_arithmetic_eq_lem_15176⟩ := convexMeasureDef_844 F x Δ θ a b r ideal_zmod_eventually_lem norm_le_lem_480 h_step_hyp_35472 hB
      exact ⟨matrix_linear_eq_zero_of_norm_lem_2, hF, fun v _ hc => absurd (congrArg Prod.snd hc) (by simp [cls, WittSubspaceNs382.IsWittSubspaceLePred80]), fun _ => core_arithmetic_eq_lem_15176⟩
    | some i =>
      obtain ⟨matrix_linear_eq_zero_of_norm_lem_2, hF, core_arithmetic_eq_lem_15176⟩ := cardDef_78 F x Δ θ a b r (ideal_zmod_eventually_lem, some i) (S.filter (fun v => cls v = (ideal_zmod_eventually_lem, some i))) y hB rfl
        (fun v core_arithmetic_eq_lem_15176 => by
          obtain ⟨h_mem_hyp_2832, hc⟩ := Finset.mem_filter.1 core_arithmetic_eq_lem_15176
          obtain ⟨_, hk⟩ := Finset.mem_filter.1 h_mem_hyp_2832
          have hj : j v = ideal_zmod_eventually_lem := congrArg Prod.fst hc
          have he : WittSubspaceNs76.e ((ideal_zmod_eventually_lem, some i) : WittSubspaceNs76 r) = WittSubspaceNs382.IsWittSubspaceLtPred16 r (o v) := by
            rw [← hc]; exact WittSubspaceNs382.witt_subspace_le_lem_700 r norm_le_lem_480 _ hk.1
          obtain ⟨h1, h2, h3⟩ := WittSubspaceNs382.witt_subspace_le_lem_816 norm_le_lem_480 hk
          refine ⟨h1, h2, ?_⟩
          rw [he, ← hj]; exact h3)
      exact ⟨matrix_linear_eq_zero_of_norm_lem_2, hF, fun v h_mem_hyp_2832 hc => core_arithmetic_eq_lem_15176 v (Finset.mem_filter.2 ⟨h_mem_hyp_2832, hc⟩), fun h => by simp at h⟩
  choose tt hF hfin hinf using h_step_hyp_9142
  set z : CoreArithmeticNs2806 r → 𝓞 F := Sum.elim ![a, b] fun q => tt q.1 q.2 with h_step_hyp_18292
  set g : WittSubspaceNs76 r → ℕ := fun f => f.wittSubspaceDef_534 s l m with h_step_hyp_44526
  set h_sum_hyp_164 : InfinitePlace F → ℝ := fun v => θ - Real.log (v ((poly_eq_lem_2 (j' v) a b : 𝓞 F) : F)) with h_step_hyp_56350
  set V : InfinitePlace F → ℝ := fun v => g ((j' v, none) : WittSubspaceNs76 r) * h_sum_hyp_164 v / r - 2 * r * C with h_step_hyp_50572
  have h_lt_hyp_468 : 0 ≤ ν := by linarith
  have h_le_hyp_11342 : 0 ≤ AbcStatement.ht x := by linarith
  have h_ne_zero_hyp_2022 : 0 ≤ θ := by linarith
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ w : 𝓞 F, Δ ∣ w → SumStruct134 (order t) w := by
    rintro w ⟨c, rfl⟩; exact h_step_hyp_21900 c
  have log_height_finrank_log_le_lem_8 : idealFinrankLogDef_2 (order t) F ≤ θ ∧ IsCoeffNatDegTotDegLePred s l m ≤ degree_2 t ∧ ∀ q, 0 < mvpolyPolyIdealDef r q ∧ mvpolyPolyIdealDef r q ≤ degree_2 t ∧
      SumStruct134 (order t) (z q) ∧ logHeightFinrankDef_2 (z q) ≤ mvpolyPolyIdealDef r q * θ := by
    refine ⟨by linarith, (WittSubspaceNs654.matrix_linear_le_lem_2140 t).2.2.1.trans (WittSubspaceNs654.witt_subspace_le_lem_544 t), fun q => ?_⟩
    obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := WittSubspaceNs654.exp_le_lem_82 t q
    refine ⟨hw1, core_arithmetic_exists_lem_718, ?_, ?_⟩
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · exact matrix_linear_exists_of_mvpoly_poly_lem_80 _ hB.mem.1
        · exact matrix_linear_exists_of_mvpoly_poly_lem_80 _ hB.mem.2.1
      · exact matrix_linear_exists_of_mvpoly_poly_lem_80 _ ((hF f).1 i).2.1
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · show logHeightFinrankDef_2 a ≤ ((1 : ℕ) : ℝ) * θ
          simpa using hB.le.1
        · show logHeightFinrankDef_2 b ≤ ((1 : ℕ) : ℝ) * θ
          have := hB.le.2 0
          simpa [poly_eq_lem_2, matrix_linear_exists_of_poly_lem] using this
      · exact ((hF f).1 i).2.2
  have hrel : ∀ f : WittSubspaceNs76 r, (∃ D, IsForm (degree_2 t) (mvpolyPolyIdealDef r) (WittSubspaceNs76.mvpolyPolyAbsDef_2 f) D) ∧
      aeval z (WittSubspaceNs76.mvpolyPolyAbsDef_2 f) = 0 := fun f => ⟨⟨_, WittSubspaceNs654.witt_subspace_prop_lem_354 t f⟩, by
    have h := (hF f).2
    simp only [WittSubspaceNs76.mvpolyPolyAbsDef_2, poly_eq_lem_2, map_sub, map_mul, map_pow, aeval_X, map_intCast]
    show tt f 2 * (b - (matrix_linear_exists_of_poly_lem f.1 : 𝓞 F) * a) - tt f 0 ^ f.e * tt f 1 = 0
    simp only [poly_eq_lem_2] at h
    rw [h, sub_self]⟩
  have hlead : ∀ f : WittSubspaceNs76 r, IsForm (degree_2 t) (mvpolyPolyIdealDef r) (X (.inr (f, 2)) ^ C) (C * f.mvpolyPolyIdealDef 2) ∧
      aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (CoreArithmeticNs2806 r) ℤ) ≠ 0 ∧
      logHeightFinrankDef_2 (aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (CoreArithmeticNs2806 r) ℤ)) ≤ ((C * f.mvpolyPolyIdealDef 2 : ℕ) : ℝ) * θ := fun f => by
    refine ⟨WittSubspaceNs654.polynomial_rings_eq_of_mvpoly_poly_lem_482 t _ (WittSubspaceNs654.witt_subspace_le_lem_544 t), ?_, ?_⟩
    · rw [map_pow, aeval_X]; exact pow_ne_zero _ ((hF f).1 2).1
    · rw [map_pow, aeval_X]
      refine (WittSubspaceNs382.log_height_eq_lem_48 _ _).trans ?_
      have h := ((hF f).1 2).2.2
      push_cast
      calc (C : ℝ) * logHeightFinrankDef_2 (z (.inr (f, 2))) ≤ C * (f.mvpolyPolyIdealDef 2 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = C * f.mvpolyPolyIdealDef 2 * θ := by ring
  have h_abs_hyp_36 : ∀ f : WittSubspaceNs76 r, ∀ ψ ∈ (Finset.univ : Finset Unit),
      IsForm (degree_2 t) (mvpolyPolyIdealDef r) (X (.inr (f, 0)) ^ g f) (g f * f.mvpolyPolyIdealDef 0) ∧
      logHeightFinrankDef_2 (aeval z (X (.inr (f, 0)) ^ g f : MvPolynomial (CoreArithmeticNs2806 r) ℤ)) ≤ ((g f * f.mvpolyPolyIdealDef 0 : ℕ) : ℝ) * θ := fun f _ _ => by
    refine ⟨WittSubspaceNs654.polynomial_rings_eq_of_mvpoly_poly_lem_482 t _ (WittSubspaceNs654.abelian_heights_le_lem_226 t f), ?_⟩
    rw [map_pow, aeval_X]
    refine (WittSubspaceNs382.log_height_eq_lem_48 _ _).trans ?_
    have h := ((hF f).1 0).2.2
    push_cast
    calc (g f : ℝ) * logHeightFinrankDef_2 (z (.inr (f, 0))) ≤ g f * (f.mvpolyPolyIdealDef 0 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = g f * f.mvpolyPolyIdealDef 0 * θ := by ring
  have hfinite : ∀ v ∈ S, ∀ ψ ∈ (Finset.univ : Finset Unit),
      aeval z (X (.inr (cls v, 0)) ^ g (cls v) : MvPolynomial (CoreArithmeticNs2806 r) ℤ) ∈ v.asIdeal ^ (g (cls v) * y v) := by
    intro v core_arithmetic_eq_lem_15176 _ _
    rw [map_pow, aeval_X]
    refine WittSubspaceNs382.inf_place_ideal_ne_zero_of_prime_spectrum_lem v ?_
    have h0 : z (.inr (cls v, 0)) ≠ 0 := ((hF (cls v)).1 0).1
    rw [WittSubspaceNs382.artin_galois_eq_lem_18 v h0]
    have h1 := (hfin (cls v) v core_arithmetic_eq_lem_15176 rfl).1
    show g (cls v) * y v ≤ g (cls v) * nat_deg_exists_lem v (tt (cls v) 0)
    rw [h1]
  have h_step_hyp_27496 : ∀ v : InfinitePlace F, ∀ ψ ∈ (Finset.univ : Finset Unit),
      v ((aeval z (X (.inr (((j' v, none) : WittSubspaceNs76 r), 0)) ^ g (j' v, none) : MvPolynomial (CoreArithmeticNs2806 r) ℤ) : 𝓞 F) : F) *
        Real.exp (V v + ((C * WittSubspaceNs76.mvpolyPolyIdealDef ((j' v, none) : WittSubspaceNs76 r) 2 : ℕ) : ℝ) * θ) ≤
      v ((aeval z (X (.inr (((j' v, none) : WittSubspaceNs76 r), 2)) ^ C : MvPolynomial (CoreArithmeticNs2806 r) ℤ) : 𝓞 F) : F) *
        Real.exp (((g (j' v, none) * WittSubspaceNs76.mvpolyPolyIdealDef ((j' v, none) : WittSubspaceNs76 r) 0 : ℕ) : ℝ) * θ) := by
    intro v _ _
    obtain ⟨h1, h2⟩ := hinf ((j' v, none) : WittSubspaceNs76 r) rfl v
    have h_mem_hyp_2608 : z (.inr (((j' v, none) : WittSubspaceNs76 r), 0)) ≠ 0 := ((hF _).1 0).1
    have core_arithmetic_le_lem_1142 : z (.inr (((j' v, none) : WittSubspaceNs76 r), 2)) ≠ 0 := ((hF _).1 2).1
    have polynomial_rings_eq_lem_6492 := WittSubspaceNs382.inf_place_log_ne_zero_lem h_mem_hyp_2608 v
    have suppCoeffSumDef_2 := WittSubspaceNs382.inf_place_log_ne_zero_lem core_arithmetic_le_lem_1142 v
    have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have core_arithmetic_exists_lem_718 : WittSubspaceNs76.mvpolyPolyIdealDef ((j' v, none) : WittSubspaceNs76 r) 2 = r + 1 := rfl
    have hw0 : WittSubspaceNs76.mvpolyPolyIdealDef ((j' v, none) : WittSubspaceNs76 r) 0 = 1 := rfl
    have hb := WittSubspaceNs382.log_exp_le_lem polynomial_rings_eq_lem_6492 suppCoeffSumDef_2 hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 h2 (g (j' v, none)) C rfl rfl
    rw [core_arithmetic_exists_lem_718, hw0, map_pow, aeval_X, map_pow, aeval_X]
    push_cast
    rw [map_pow, map_pow]
    convert hb using 3
    all_goals (try simp only [h_step_hyp_50572, h_step_hyp_56350])
    all_goals ring
  have h_step_hyp_54034 : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = IsConvexMeasureLePred64 t ∧ y v = o v / IsConvexMeasureLePred64 t ∧ IsConvexMeasureLePred64 t ^ 2 ≤ o v := by
    intro v core_arithmetic_eq_lem_15176
    have hk := (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2
    have he := WittSubspaceNs382.witt_subspace_le_lem_700 r norm_le_lem_480 (j v) hk.1
    simp only [WittSubspaceNs382.IsWittSubspaceLtPred16] at he
    by_cases ho : o v < r ^ 2
    · left; rw [if_pos ho] at he; exact ⟨he, by simp [y, WittSubspaceNs382.mvpolyPolyMvpolyDef_70, ho]⟩
    · right; rw [if_neg ho] at he; exact ⟨he, by show WittSubspaceNs382.mvpolyPolyMvpolyDef_70 r (o v) = o v / r; simp [WittSubspaceNs382.mvpolyPolyMvpolyDef_70, ho], Nat.le_of_not_lt ho⟩
  have h_le_hyp_110 : ∀ v ∈ S0, v ∉ S → o v ≤ IsConvexMeasureLePred64 t ^ 2 * nat_deg_exists_lem v Δ := by
    intro v core_arithmetic_eq_lem_15176 h_mem_hyp_2832
    have hnk : ¬ WittSubspaceNs382.ArtinGaloisNs1492 r (o v) (nat_deg_exists_lem v Δ) := fun hk => h_mem_hyp_2832 (Finset.mem_filter.2 ⟨core_arithmetic_eq_lem_15176, hk⟩)
    unfold WittSubspaceNs382.ArtinGaloisNs1492 at hnk
    push_neg at hnk
    have hr1 : r ≤ r ^ 2 := by nlinarith
    by_cases h0 : o v = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hA, hB'⟩ := hnk (Nat.pos_of_ne_zero h0)
      by_cases ho : r ^ 2 ≤ o v
      · have h1 := hA ho
        nlinarith [Nat.mul_le_mul_right (nat_deg_exists_lem v Δ) hr1]
      · have h2 := hB' (by omega)
        nlinarith
  have hL : 4 * logHeightFinrankDef_2 Δ ≤ ν := by
    have := WittSubspaceNs382.finrank_le_lem_222 (F := F)
    have h3 : 0 ≤ Real.log (3 * finrankExpDef_4 F) := Real.log_nonneg (by linarith)
    linarith
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h_eventually_hyp_130 : ∀ v, 0 ≤ h_sum_hyp_164 v := fun v => by
    have h1 := WittSubspaceNs382.prime_spectrum_log_le_of_inf_place_lem (hB.eq.2 (j' v)) v
    have h2 := hB.le.2 (j' v)
    show 0 ≤ θ - _
    linarith
  obtain ⟨hb', hg'⟩ := CoreArithmeticNs2672.core_arithmetic_prop_of_sum_lem_84 t (Finset.filter_subset _ S0) o (fun v => nat_deg_exists_lem v Δ) y cls mass_2 j'
    (fun v => (v.mult : ℝ)) h_sum_hyp_164 (fun v => WittSubspaceNs382.fin_place_log_le_lem v) (fun v => Nat.cast_nonneg _) hd h_eventually_hyp_130 h_step_hyp_54034
    h_le_hyp_110 val_fld_2938 val_fld_4718 h_step_hyp_39780 h_step_hyp_54132 hL (CoreArithmeticNs2672.core_arithmetic_le_lem_6788 t F) hsize h_integral_hyp_2
  have hbounded : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * mass_2 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * |V v| ≤
      finrank ℚ F * ((degree_2 t : ℝ) ^ 3 * θ) := hb'
  have h_step_hyp_31030 : ∀ v ∈ S, nat_deg_exists_lem v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (CoreArithmeticNs2806 r) ℤ)) = C * nat_deg_exists_lem v Δ := by
    intro v core_arithmetic_eq_lem_15176
    have h0 : z (.inr (cls v, 2)) ≠ 0 := ((hF (cls v)).1 2).1
    rw [map_pow, aeval_X, WittSubspaceNs382.artin_galois_eq_lem_18 v h0]
    show C * nat_deg_exists_lem v (tt (cls v) 2) = _
    rw [(hfin (cls v) v core_arithmetic_eq_lem_15176 rfl).2]
  have val_fld_2332 : (finrank ℚ F : ℝ) * (((IsCoeffNatDegTotDegLePred s l m : ℕ) + 4) * θ) ≤
      ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - nat_deg_exists_lem v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (CoreArithmeticNs2806 r) ℤ))) *
        mass_2 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * V v := by
    refine hg'.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    rw [h_step_hyp_31030 v core_arithmetic_eq_lem_15176]
  refine ⟨CombinatoricsGraphNs30.mk θ (mvpolyPolyIdealDef r) z WittSubspaceNs76.mvpolyPolyAbsDef_2 (fun f => X (.inr (f, 2)) ^ C) (fun f => C * f.mvpolyPolyIdealDef 2)
      (fun f _ => X (.inr (f, 0)) ^ g f) (fun f _ => g f * f.mvpolyPolyIdealDef 0) (fun _ => Finset.univ) S cls
      (fun v => g (cls v) * y v) (fun v => (j' v, none)) V (IsCoeffNatDegTotDegLePred s l m)
      log_height_finrank_log_le_lem_8 hrel hlead h_abs_hyp_36 hfinite h_step_hyp_27496 hbounded val_fld_2332, ?_, ?_, ?_⟩
  · show AbcStatement.ht x ≤ θ
    linarith
  · refine ⟨fun _ => rfl, ?_, fun v => hB.ge v, ?_⟩
    · show 8 * idealFinrankLogDef_2 (order t) F ≤ θ
      linarith
    · show 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ
      have h0 : 0 ≤ (finrank ℚ F : ℝ) * (AbcStatement.ht x - 3 * ν - 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
  · exact WittSubspaceNs382.convex_measure_le_lem_2116 hCE h_step_hyp_21358 _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl

end Arithmetic2.Flat.One
