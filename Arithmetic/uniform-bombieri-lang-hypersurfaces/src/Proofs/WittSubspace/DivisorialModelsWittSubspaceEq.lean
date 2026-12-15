module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticEqPart2
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.PolynomialRings.WittSubspaceNormsNsArtinGalois278

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (artin_galois_prop_lem_3028 polynomial_rings_eq_lem_4206 artin_galois_mem_lem_24 abelian_heights_prop_lem_648)

namespace WittSubspaceNs1068

theorem witt_subspace_eq_lem_3286 {F : Type} [Field F] [NumberField F] (w : Place F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (factorial_2 c) = 1) : w.bound (factorial_2 a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial_2 c = factorial_2 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (core_arithmetic_eq_lem_14218 F).2.1 w
  rw [he, (hl (factorial_2 a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (factorial_2 a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem artin_galois_eq_zero_lem_8 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∈ z.A) (k : ℕ) :
    z.val (a ^ k) = z.val a ^ k := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z (z.A.pow_mem ha k), ← map_pow]
  exact congrArg z.φ (Subtype.ext (by simp))

theorem ideal_norm_ideal_le_of_fin_place_lem_20 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {x : F} (h : v x < 1) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hN : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  have zmodDef_48 : v.maximalIdeal.valuation F x ≠ 0 := by simpa using hx
  have key : v x = (((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ^ (WithZero.unzero zmodDef_48).toAdd : NNReal) : ℝ) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ zmodDef_48]
  set k := (WithZero.unzero zmodDef_48).toAdd
  set N : NNReal := (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) with h_step_hyp_57466
  have hN' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) = (N : ℝ) := by simp [h_step_hyp_57466]
  rw [key, hN']
  rw [key] at h
  have h' : N ^ k < 1 := by exact_mod_cast h
  have hk : k < 0 := by
    by_contra hk
    push_neg at hk
    exact absurd h' (not_lt.mpr (one_le_zpow₀ hN.le hk))
  have hle : N * N ^ k ≤ 1 := by
    rw [← zpow_one_add₀ (ne_of_gt (zero_lt_one.trans hN))]
    exact zpow_le_one_of_nonpos₀ hN.le (by omega)
  exact_mod_cast hle

theorem witt_subspace_prop_lem_740 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : IsFrame g P T u) : IsFrame g' P T u :=
  ⟨fun l => artin_galois_prop_lem_3028 h (hu.1 l), hu.2⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_108 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : Bounded2 g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end WittSubspaceNs1068

open WittSubspaceNs1068 in
theorem witt_subspace_eq_lem_974 : WittSubspaceNs1068 := by
  intro G G' h_step_hyp_58680 hL h_eq_hyp_9522 h_ideal_hyp_70 g L P T e s t b u hQ _ hreg hu F _ _ z w hz hw h_step_hyp_57022 hu1
  subst hQ
  have hG := h_step_hyp_58680.1
  have hP : IsWittSubspaceLePred70 g P T := hreg.1
  have hT : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T := hreg.2.1
  have he : e ≤ g := hreg.2.2.2.1
  have ht : ∀ j, AlgOfSize g (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have hb : AlgOfSize g (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have hn : P.n ≤ g := WittSubspaceNormsNs.polynomial_rings_le_lem_598 hP
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  set g₂ := G^[6] g
  have mvpoly_poly_ideal_exists_lem_42 : ∀ i, i ≤ 6 → G^[i] g ≤ g₂ := fun i hi => hG.core_arithmetic_le_lem_2330 hi le_rfl
  have log_height_finrank_log_le_lem_8 : ∀ i, i ≤ 6 → ∀ x, AlgOfSize (G^[i] g) (P.x ∘ T) x → AlgOfSize g₂ E.y x :=
    fun i hi x hx => artin_galois_prop_lem_3028 (mvpoly_poly_ideal_exists_lem_42 i hi) hx
  have h_le_hyp_10748 : G g₂ ≤ G' g := h_step_hyp_58680.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hA : ∀ i, i ≤ 6 → ∀ x, AlgOfSize (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (artin_galois_prop_lem_3028 (h_step_hyp_58680.le (i := i) le_rfl (by omega)) hx)
  have matrix_eq_zero_lem_168 : AlgOfSize (G^[3] g) (P.x ∘ T) (P.matrixDetDef_90 u) :=
    (WittSubspaceNormsNs.witt_subspace_prop_lem_544 hG hL hP hT hb hu.1).1
  have hc : AlgOfSize (G^[4] g) (P.x ∘ T) (b * P.matrixDetDef_90 u ^ e) := by
    have hw' : ∀ l, AlgOfSize (G^[3] g) E.y (![b, P.matrixDetDef_90 u] l) := by
      intro l
      fin_cases l
      · exact artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 3 g) hb
      · exact matrix_eq_zero_lem_168
    have h_step_hyp_18768 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, P.matrixDetDef_90 u] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.matrixDetDef_90 u ^ e) =
        aeval ![b, P.matrixDetDef_90 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hL.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw' ⟨X 0 * X 1 ^ e, 1, witt_subspace_prop_of_mvpoly_poly_lem_108 _ h_step_hyp_18768 ?_,
      witt_subspace_prop_of_mvpoly_poly_lem_108 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hG.artin_galois_le_lem_3310 3 g
    omega
  obtain ⟨O, h_step_hyp_34222, hO⟩ := h_eq_hyp_9522 E g₂ F z w (show Fintype.card (Fin P.n) ≤ g₂ by simpa using hn.trans (mvpoly_poly_ideal_exists_lem_42 0 (by norm_num)))
    (fun f hf => hz f (artin_galois_prop_lem_3028 h_le_hyp_10748 hf)) (witt_subspace_eq_lem_3286 _ h_le_hyp_10748 hw)
  have hunit : ∀ x, AlgOfSize g₂ E.y x → w (z.val x) = 1 → O.valuation x = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)
  have h_eq_hyp_4464 : ∀ x, AlgOfSize g₂ E.y x → O.valuation x = 1 → w (z.val x) = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  have h_step_hyp_50426 : SchemesCurvesSchemeNs O t := ⟨h_step_hyp_34222, fun j => (hO (t j) (log_height_finrank_log_le_lem_8 0 (by norm_num) _ (ht j))).1.mpr (h_step_hyp_57022 j)⟩
  rcases h_ideal_hyp_70 g P T e s t b O u hreg h_step_hyp_50426 hu fun l => hunit _ (log_height_finrank_log_le_lem_8 0 (by norm_num) _ (hu.1 l)) (hu1 l) with
    h_eq_hyp_6070 | ⟨u', hu', h_step_hyp_16400, hlt⟩
  ·
    refine ⟨u, witt_subspace_prop_lem_740 (h_step_hyp_58680.le (i := 0) le_rfl (by norm_num)) hu, hu1, Or.inl ?_⟩
    have h1 : 1 ≤ w (z.val (b * P.matrixDetDef_90 u ^ e)) :=
      not_lt.mp fun h => not_lt.mpr h_eq_hyp_6070 ((hO _ (log_height_finrank_log_le_lem_8 4 (by norm_num) _ hc)).2.mpr h)
    have h_mvpoly_poly_mem_hyp_4 := hA 0 (by norm_num) b hb
    have h_mem_hyp_3576 := hA 3 (by norm_num) _ matrix_eq_zero_lem_168
    rwa [artin_galois_mem_lem_24 z h_mvpoly_poly_mem_hyp_4 (z.A.pow_mem h_mem_hyp_3576 e), artin_galois_eq_zero_lem_8 z h_mem_hyp_3576, map_mul, map_pow] at h1
  ·
    have hJ' : AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDetDef_90 u') :=
      (WittSubspaceNormsNs.witt_subspace_prop_lem_544 hG hL (abelian_heights_prop_lem_648 (hG.core_arithmetic_le_lem_262 1 g) hP) hT
        (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 1 g) hb) hu'.1).1
    have h_ne_zero_hyp_1926 : P.matrixDetDef_90 u' ≠ 0 := hu'.2
    set q := P.matrixDetDef_90 u / P.matrixDetDef_90 u' with hq
    have h_step_hyp_56280 : AlgOfSize (G^[6] g) (P.x ∘ T) q := by
      have hinv : AlgOfSize (G^[5] g) E.y (P.matrixDetDef_90 u')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (hL.1 E (G^[4] g) _ _ hJ' hJ').2.2.2.1
      have h_step_hyp_44514 : AlgOfSize (G^[5] g) E.y (P.matrixDetDef_90 u) := artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) matrix_eq_zero_lem_168
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (hL.1 E (G^[5] g) _ _ h_step_hyp_44514 hinv).2.1
    have h_le_hyp_120 : O.valuation q < 1 := by
      by_contra h
      push_neg at h
      have h2 : O.valuation (P.matrixDetDef_90 u') ≤ O.valuation q * O.valuation (P.matrixDetDef_90 u') :=
        le_mul_of_one_le_left' h
      rw [← map_mul, hq, div_mul_cancel₀ _ h_ne_zero_hyp_1926] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hO q (log_height_finrank_log_le_lem_8 6 le_rfl _ h_step_hyp_56280)).2).mp h_le_hyp_120
    have zmodDef_48 : z.val (P.matrixDetDef_90 u) = z.val q * z.val (P.matrixDetDef_90 u') := by
      rw [← artin_galois_mem_lem_24 z (hA 6 le_rfl _ h_step_hyp_56280) (hA 4 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ h_ne_zero_hyp_1926]
    refine ⟨u', witt_subspace_prop_lem_740 (h_step_hyp_58680.le (i := 1) le_rfl (by norm_num)) hu',
      fun l => h_eq_hyp_4464 _ (log_height_finrank_log_le_lem_8 1 (by norm_num) _ (hu'.1 l)) (h_step_hyp_16400 l), Or.inr ?_⟩
    have hN := ideal_norm_ideal_le_of_fin_place_lem_20 w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show Place.logNorm (Sum.inr w : Place F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Nat.cast_one, one_mul, Real.exp_log hpos, zmodDef_48, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end Arithmetic2.DivisorialModels
