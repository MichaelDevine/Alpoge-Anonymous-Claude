module
public import Proofs.MatrixLinear.GeneratedCotangentDerivSumEq
public import Proofs.WittSubspace.GeneratedCotangentAbsLe2018
public import Proofs.WittSubspace.GeneratedCotangentIdealNormIdeal
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma witt_subspace_ne_zero_of_mvpoly_poly_lem_14 {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀) :
    z o ≠ 0 := by
  intro h0
  have submodule_le_lem_172 : (PolynomialRingsNs1086.artinGaloisDef_50 o : PolynomialRingsNs1086 r B) ∉ absDef_38 o := by
    simp [absDef_38, PolynomialRingsNs1086.artinGaloisDef_50]
  have h := CoreArithmeticNs2082.etale.1 _ fun h => submodule_le_lem_172 (CoreArithmeticNs2082.val_fld_696 h)
  rw [CoreArithmeticNs2082.keep _ submodule_le_lem_172] at h
  simp [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.artinGaloisDef_50, mvpolyPolyDef_98, wittSubspaceDef_616, h0] at h

private lemma witt_subspace_ne_zero_lem_100 {k : Type} [Field k] [NumberField k] {Z : PolynomialRingsNs116 k r}
    {w : PolynomialRingsNs1086 r B → Z.K} {F : Type} [Field F] {φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F}
    {I : Fin Z.n → PolynomialRingsNs1086 r B} (h : wittSubspaceDef_178 Z w φ I ≠ 0) (t : Fin Z.n) :
    φ.val (w (I t)) ≠ 0 := by
  intro h0
  apply h
  unfold wittSubspaceDef_178
  exact Matrix.det_eq_zero_of_column_eq_zero t fun j => by simp [h0]

private lemma witt_subspace_le_lem_414 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (m d : ℕ) :
    d * G^[2] m + (G^[2] m + 1) * d * G^[2] m +
        G^[2] m * (d * (G^[2] m + 1) + (G^[2] m + 1) * d * G^[2] m) ≤ G (G^[12] m + d) := by
  set K := G^[2] m
  set b := G^[12] m + d
  have h_le_hyp_9416 : K ≤ G^[12] m := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have hK : 1000 ≤ K := hG.core_arithmetic_le_lem_2840 m
  have hd : d ≤ b + 2 := by omega
  have hK1 : K + 1 ≤ b + 2 := by omega
  have hK2 : K ≤ b + 2 := by omega
  have h5 : 5 ≤ b + 2 := by omega
  calc d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K)
        ≤ (b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2) +
          (b + 2) * ((b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2)) := by gcongr
    _ = (b + 2) ^ 2 + 2 * (b + 2) ^ 3 + (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) ^ 4 + 2 * (b + 2) ^ 4 + (b + 2) ^ 4 :=
        Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by norm_num)))) le_rfl
    _ = 4 * (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) * (b + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = (b + 2) ^ 5 := by ring
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) h5
    _ ≤ G b := hG.2 b

open Classical in
theorem witt_subspace_prop_of_mvpoly_poly_lem_56 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : ArtinGaloisHelpersNs4 ρ) (h_step_hyp_17138 : PolynomialRingsNs1504 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    (hq : Bounded2 g qs) {e : ℕ} (hs : (specialise θ qs).IsHomogeneous e) {F : Type} [Field F]
    [NumberField F] [Algebra k F] {z : Fin (r + 1) → F} (log_height_finrank_log_le_lem_8 : aeval z (specialise θ qs) ≠ 0)
    {o : Fin (r + 1)} (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀)
    (h_step_hyp_24588 : IsMvpolyPolyInfPlaceNeZeroPred4 G (wittSubspaceDef_390 G)) (φ : Arithmetic2.V.CoreArithmeticNs62 CoreArithmeticNs2082.Z.K F)
    (hφ : ∀ i, CoreArithmeticNs2082.w i ∈ φ.A ∧ φ.val (CoreArithmeticNs2082.w i) = mvpolyPolyDef_98 θ qs e z o i)
    (hD : ∀ j i, CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w i) ∈ φ.A) (bv : AbsoluteValue F ℝ → Fin (r + 1))
    (hpos : ∀ v : AbsoluteValue F ℝ,
      0 < mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ v (bv v))
    (h_step_hyp_43294 : AbsoluteValue F ℝ → Fin CoreArithmeticNs2082.Z.n → PolynomialRingsNs1086 r B)
    (hI : ∀ v, wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ (h_step_hyp_43294 v) ≠ 0 ∧
      mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ v (bv v) ≤
        (if IsNonarchimedean v then 1 else (G^[2] CoreArithmeticNs2082.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] CoreArithmeticNs2082.m) * v (wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ (h_step_hyp_43294 v)) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = bv v ∧
          (h_step_hyp_43294 v t = PolynomialRingsNs1086.coreArithmeticDef_68 l b' ∨ h_step_hyp_43294 v t = PolynomialRingsNs1086.shift l b')) ∨
        ∃ b' : B, b'.1 = bv v ∧ h_step_hyp_43294 v t = PolynomialRingsNs1086.mvpolyPolyDef_38 b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (CoreArithmeticNs2082.w (h_step_hyp_43294 v t))) = 1 ∨
        ∃ b' : B, h_step_hyp_43294 v t = PolynomialRingsNs1086.mvpolyPolyDef_38 b' ∧ v (φ.val (CoreArithmeticNs2082.w (h_step_hyp_43294 v t))) ≤ 1)) :
    ∑ v : InfinitePlace F,
        v.mult * Real.log (mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ v.1 (bv v.1)) +
        ∑ᶠ w : FinitePlace F,
          Real.log (mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1)) ≤
      abelianHeightsDef_184 z (aeval z (specialise θ qs)) e +
        ((Fintype.card (PolynomialRingsNs1086 r B) * (e + 2) : ℕ) : ℝ) / (polynomialRingsDef_392 G CoreArithmeticNs2082.m + 1) * logHeight z +
        polynomialRingsDef_172 G CoreArithmeticNs2082.m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  set d := finrank ℚ F
  set K := G^[2] CoreArithmeticNs2082.m
  set t := algebraMap k F θ
  set g' := polynomialRingsDef_392 G CoreArithmeticNs2082.m
  have ho : z o ≠ 0 := witt_subspace_ne_zero_of_mvpoly_poly_lem_14 CoreArithmeticNs2082
  obtain ⟨μ', h_ne_zero_hyp_484, h_step_hyp_17520, h_step_hyp_53242⟩ := h_step_hyp_17138.poly_nat_deg_ne_zero_of_mvpoly_lem
  have hH : logHeight₁ t ≤ d * g := log_height_finrank_le_of_mvpoly_poly_lem_14 h_ne_zero_hyp_484 h_step_hyp_17520 h_step_hyp_53242 F
  have hgm : g ≤ CoreArithmeticNs2082.m := ((hG.core_arithmetic_le_lem_36 g).le.trans hm₀).trans CoreArithmeticNs2082.artin_galois_le_lem_1488
  have h_nat_deg_hyp_70 : CoreArithmeticNs2082.m ≤ K := hG.core_arithmetic_le_lem_262 2 CoreArithmeticNs2082.m
  have hK1 : (1 : ℝ) ≤ K := by have := hG.core_arithmetic_le_lem_2840 CoreArithmeticNs2082.m; exact_mod_cast (by omega : 1 ≤ K)
  have h_step_hyp_51514 : CoreArithmeticNs2082.m ≤ g' := hG.core_arithmetic_le_lem_262 10 CoreArithmeticNs2082.m
  obtain ⟨σ, ν, _, _, _, _, ρ', x', v', eqv, τ, hcard, hbdd, htan, hx', h_not_hyp_74, h_step_hyp_5298⟩ :=
    MvpolyPolyStruct184 hG ω h_step_hyp_17138 hm₀ CoreArithmeticNs2082
  rcases h_step_hyp_24588 g' σ ν ρ' (hcard.trans h_step_hyp_51514) (fun i => Bounded2.mono h_step_hyp_51514 (hbdd i)) F x' v' htan
    with hex | hfr
  · refine absurd (Exceptional.mono ?_ hex) h_not_hyp_74
    change G (G^[10] CoreArithmeticNs2082.m) ≤ G^[16] CoreArithmeticNs2082.m
    rw [← Function.iterate_succ_apply' G 10 CoreArithmeticNs2082.m]
    exact hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  set J : AbsoluteValue F ℝ → F := fun v => wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ (h_step_hyp_43294 v)
  set Q : AbsoluteValue F ℝ → ℝ :=
    fun v => mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ v (bv v)
  have matrix_eq_zero_lem_168 : ∀ v, matrixDetDef_4 x' v' (fun s => eqv (h_step_hyp_43294 v (τ.symm s))) = J v :=
    fun v => (h_step_hyp_5298 φ hφ hD (h_step_hyp_43294 v)).symm
  have hf := hfr (fun v s => eqv (h_step_hyp_43294 v.1 (τ.symm s))) (fun w s => eqv (h_step_hyp_43294 w.1 (τ.symm s)))
    (fun v => by rw [matrix_eq_zero_lem_168]; exact (hI v.1).1) (fun w => by rw [matrix_eq_zero_lem_168]; exact (hI w.1).1)
  unfold Arithmetic2.V.infPlaceFinPlaceDef_4 wittSubspaceDef_390 at hf
  simp only [matrix_eq_zero_lem_168] at hf
  set h_fin_place_finite_hyp_16 : FinitePlace F → Prop := fun w => ∃ i : σ, w (x' (eqv (h_step_hyp_43294 w.1 (τ.symm i)))) ≠ 1
  set h_fin_place_finite_hyp_8 : FinitePlace F → ℝ :=
    fun w => if h_fin_place_finite_hyp_16 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
  have h_step_hyp_46328 : ∀ v : InfinitePlace F,
      Real.log (Q v.1) ≤ Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t)) := by
    intro v
    have h_lt_hyp_1466 : 0 < v.1 (J v.1) := v.1.pos (hI v.1).1
    have hK' : (if IsNonarchimedean v.1 then 1 else (K : ℝ)) ≤ K := by
      split_ifs
      · exact hK1
      · exact le_rfl
    have h2 : Q v.1 ≤ K * max 1 (v.1 t) ^ K * v.1 (J v.1) :=
      (hI v.1).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK'
        (by positivity)) (v.1.nonneg _))
    have hl := Real.log_le_log (hpos v.1) h2
    rw [Real.log_mul (by positivity) h_lt_hyp_1466.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, ← Real.posLog_eq_log_max_one (v.1.nonneg t)] at hl
    linarith
  have h_step_hyp_22526 : ∀ w : FinitePlace F,
      Real.log (Q w.1) ≤ Real.log (w.1 (J w.1)) + K * Real.posLog (w.1 t) := by
    intro w
    have h_lt_hyp_1466 : 0 < w.1 (J w.1) := w.1.pos (hI w.1).1
    have h2 : Q w.1 ≤ max 1 (w.1 t) ^ K * w.1 (J w.1) := by
      have := (hI w.1).2.1
      have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
      rwa [ite_eq_left hna, one_mul] at this
    have hl := Real.log_le_log (hpos w.1) h2
    rw [Real.log_mul (by positivity) h_lt_hyp_1466.ne', Real.log_pow,
      ← Real.posLog_eq_log_max_one (w.1.nonneg t)] at hl
    linarith
  have h_fin_place_log_eq_hyp_26 : (Function.support fun w : FinitePlace F => Real.log (Q w.1)).Finite := by
    refine supp_eq_of_fin_place_lem (fun w : FinitePlace F => bv w.1) (fun b w => Real.log
      (⨆ f : CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b,
        w (φ.val f))) fun w₀ => ?_
    refine prime_supp_eq_lem _ _ ?_
    by_contra core_arithmetic_eq_lem_7230
    simp only [not_exists, not_and, not_not] at core_arithmetic_eq_lem_7230
    have h0 : Q w₀.1 ≤ 0 := Real.iSup_le (fun f => by simp [core_arithmetic_eq_lem_7230 f f.2]) le_rfl
    exact absurd (hpos w₀.1) (not_lt.mpr h0)
  have h_fin_place_log_eq_hyp_20 : (Function.support fun w : FinitePlace F => Real.log (w (J w.1))).Finite :=
    supp_eq_of_fin_place_lem (fun w : FinitePlace F => h_step_hyp_43294 w.1)
      (fun I w => Real.log (w (wittSubspaceDef_178 CoreArithmeticNs2082.Z CoreArithmeticNs2082.w φ I)))
      fun w₀ => WittSubspaceNs62.fin_place_log_supp_eq_lem_8 _
  have h_supp_eq_hyp_66 : (Function.support h_fin_place_finite_hyp_8).Finite := by
    refine supp_eq_of_fin_place_lem (fun w : FinitePlace F => h_step_hyp_43294 w.1) (fun I w => if ∃ i : σ,
      w (x' (eqv (I (τ.symm i)))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      fun w₀ => ?_
    have coeff_ne_zero_of_val_lem : ∀ i : σ, x' (eqv (h_step_hyp_43294 w₀.1 (τ.symm i))) ≠ 0 := fun i => by
      rw [hx', ← (hφ _).2]
      exact witt_subspace_ne_zero_lem_100 (hI w₀.1).1 _
    refine (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (coeff_ne_zero_of_val_lem i)).subset
      fun w hw => ?_
    by_contra hout
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
    exact hw (by simp [hout])
  have h_eq_hyp_390 := WittSubspaceNs62.fin_place_supp_eq_lem_2 (F := F) t
  have h_step_hyp_37290 :
      (Function.support fun w : FinitePlace F => Real.log (w (J w.1)) - h_fin_place_finite_hyp_8 w).Finite :=
    (h_fin_place_log_eq_hyp_20.union h_supp_eq_hyp_66).subset (Function.support_sub _ _)
  have h_fin_place_supp_eq_hyp_8 : (Function.support fun w : FinitePlace F => (K : ℝ) * Real.posLog (w t)).Finite :=
    h_eq_hyp_390.subset fun w hw => right_ne_zero_of_mul hw
  have h_sum_hyp_158 : ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - h_fin_place_finite_hyp_8 w) +
        ∑ᶠ w : FinitePlace F, h_fin_place_finite_hyp_8 w + K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    have h_supp_eq_hyp_42 := (h_step_hyp_37290.union h_supp_eq_hyp_66).subset (Function.support_add _ _)
    rw [mul_finsum, ← finsum_add_distrib h_step_hyp_37290 h_supp_eq_hyp_66, ← finsum_add_distrib h_supp_eq_hyp_42 h_fin_place_supp_eq_hyp_8]
    refine finsum_le_finsum h_fin_place_log_eq_hyp_26 ((h_supp_eq_hyp_42.union h_fin_place_supp_eq_hyp_8).subset (Function.support_add _ _))
      fun w => ?_
    have := h_step_hyp_22526 w
    change Real.log (Q w.1) ≤
      Real.log (w.1 (J w.1)) - h_fin_place_finite_hyp_8 w + h_fin_place_finite_hyp_8 w + K * Real.posLog (w.1 t)
    linarith
  have hT : ∀ w : FinitePlace F, h_fin_place_finite_hyp_16 w → w t ≤ 1 →
      ∃ b, w (aeval z (specialise θ qs)) < w (z b) ^ e := by
    rintro w ⟨i, hi⟩ hwt
    have zmodDef_48 : x' (eqv (h_step_hyp_43294 w.1 (τ.symm i))) = φ.val (CoreArithmeticNs2082.w (h_step_hyp_43294 w.1 (τ.symm i))) := by
      rw [hx', (hφ _).2]
    rw [zmodDef_48] at hi
    rcases (hI w.1).2.2.2 (FinitePlace.add_le w) hwt (τ.symm i) with h1 | ⟨b', hb', hle⟩
    · exact absurd h1 hi
    · have hlt : w.1 (φ.val (CoreArithmeticNs2082.w (h_step_hyp_43294 w.1 (τ.symm i)))) < 1 := lt_of_le_of_ne hle hi
      have hzb : z b'.1 ≠ 0 := (hB b'.1).mp b'.2
      rw [(hφ _).2, hb', witt_subspace_eq_of_mvpoly_poly_lem_216 θ hs ho b' hzb] at hlt
      refine ⟨b'.1, ?_⟩
      have h_mem_hyp_976 : 0 < w (z b'.1) ^ e := pow_pos (FinitePlace.pos_iff.mpr hzb) e
      change w (aeval z (specialise θ qs) / z b'.1 ^ e) < 1 at hlt
      rwa [map_div₀, map_pow, div_lt_one h_mem_hyp_976] at hlt
  have h_eq_hyp_2426 : ∑ᶠ w : FinitePlace F, h_fin_place_finite_hyp_8 w ≤ abelianHeightsDef_184 z (aeval z (specialise θ qs)) e +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    convert fin_place_finite_of_ideal_norm_lem z log_height_finrank_log_le_lem_8 e t h_fin_place_finite_hyp_16 hT
  have h_sum_hyp_260 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
        (d * Real.log K + K * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t)) := by
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1)
        ≤ ∑ v : InfinitePlace F, ((v.mult : ℝ) * Real.log (v (J v.1)) +
            ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v t)))) :=
          Finset.sum_le_sum fun v _ => by
            have := mul_le_mul_of_nonneg_left (h_step_hyp_46328 v) (Nat.cast_nonneg (α := ℝ) v.mult)
            change _ ≤ (v.mult : ℝ) *
              (Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t))) at this
            change (v.mult : ℝ) * Real.log (Q v.1) ≤ (v.mult : ℝ) * Real.log (v.1 (J v.1)) +
              ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v.1 t)))
            linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, polynomial_rings_eq_of_mvpoly_poly_lem_560,
            ← Finset.mul_sum]
  have hhx : ∑ l, logHeight₁ (x' l) ≤ (Fintype.card (PolynomialRingsNs1086 r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) := by
    rw [← Fintype.sum_equiv eqv (fun i => logHeight₁ (x' (eqv i))) _ (fun i => rfl)]
    calc ∑ i, logHeight₁ (x' (eqv i)) ≤ ∑ _i : PolynomialRingsNs1086 r B,
          ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) :=
          Finset.sum_le_sum fun i _ => by rw [hx']; exact log_height_finrank_le_of_mvpoly_poly_lem_30 hq hs ho hB i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hf' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - h_fin_place_finite_hyp_8 w) ≤
        1 / (g' + 1) * ∑ l, logHeight₁ (x' l) +
          (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    convert hf using 4
    simp only [h_fin_place_finite_hyp_8, h_fin_place_finite_hyp_16]
    split_ifs <;> rfl
  have h_eq_hyp_7448 : logHeight₁ t = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := NumberField.logHeight₁_eq t
  have h_sum_le_hyp_18 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h_fin_place_prod_eq_hyp : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w t) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hL := discr_abs_le_lem_22 F
  have h_log_hyp_524 : Real.log K ≤ K := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < K); linarith
  have hN : (Fintype.card (PolynomialRingsNs1086 r B) : ℝ) ≤ K := by
    have : Fintype.card (PolynomialRingsNs1086 r B) = Fintype.card (σ ⊕ ν) := Fintype.card_congr eqv
    exact_mod_cast (this ▸ hcard).trans h_nat_deg_hyp_70
  have h_step_hyp_21130 : (g : ℝ) ≤ K := by exact_mod_cast hgm.trans h_nat_deg_hyp_70
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have infPlaceFinPlaceDiscrDef := logHeight_nonneg z
  have h_ne_zero_hyp_280 := zero_le_logHeight₁ t
  have h_measurable_hyp_90 : (G (g' + d) : ℝ) ≤ G (G^[12] CoreArithmeticNs2082.m + d) := by
    exact_mod_cast hG.1 (Nat.add_le_add_right (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) d)
  have hconst : (d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K) : ℝ) ≤
      G (G^[12] CoreArithmeticNs2082.m + d) := by exact_mod_cast witt_subspace_le_lem_414 hG CoreArithmeticNs2082.m d
  have h_eq_hyp_696 : (0 : ℝ) ≤ G (G^[12] CoreArithmeticNs2082.m + d) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 1 / (g' + 1) := by positivity
  have hc1 : 1 / ((g' : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hX : (0 : ℝ) ≤ d * (g + 1) + (g + 1) * logHeight₁ t := by positivity
  have hsplit : 1 / ((g' : ℝ) + 1) * ((Fintype.card (PolynomialRingsNs1086 r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t)) =
      (Fintype.card (PolynomialRingsNs1086 r B) * (e + 1)) / (g' + 1) * logHeight z +
        1 / ((g' : ℝ) + 1) *
          ((Fintype.card (PolynomialRingsNs1086 r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) := by
    ring
  have h_step_hyp_40776 : (Fintype.card (PolynomialRingsNs1086 r B) * (e + 1) : ℝ) / (g' + 1) * logHeight z ≤
      ((Fintype.card (PolynomialRingsNs1086 r B) * (e + 2) : ℕ) : ℝ) / (g' + 1) * logHeight z := by
    push_cast
    gcongr
    linarith
  have h_prod_mem_hyp_4 : 1 / ((g' : ℝ) + 1) *
      ((Fintype.card (PolynomialRingsNs1086 r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) ≤
      K * (d * (K + 1) + (K + 1) * d * K) := by
    calc _ ≤ 1 * ((Fintype.card (PolynomialRingsNs1086 r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ K * (d * (K + 1) + (K + 1) * (d * K)) := by
          rw [one_mul]
          gcongr
          nlinarith
      _ = _ := by ring
  have h_card_le_hyp_380 : (0 : ℝ) ≤ Fintype.card (PolynomialRingsNs1086 r B) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hhx hc0
  have h_step_hyp_35992 : (K : ℝ) * logHeight₁ t ≤ (K : ℝ) * (d * K) :=
    mul_le_mul_of_nonneg_left (hH.trans (by gcongr)) (by linarith)
  have h_det_mem_hyp : (d : ℝ) * Real.log K ≤ d * K := mul_le_mul_of_nonneg_left h_log_hyp_524 core_arithmetic_exists_lem_828
  have hHK : logHeight₁ t ≤ d * K := hH.trans (by gcongr)
  have h_eq_hyp_9156 : (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (G^[12] CoreArithmeticNs2082.m + d) * (1 + Real.log |(discr F : ℝ)|) := by gcongr
  have h_eq_hyp_818 : (G (G^[12] CoreArithmeticNs2082.m + d) : ℝ) ≤ G (G^[12] CoreArithmeticNs2082.m + d) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right h_eq_hyp_696 (by linarith)
  have h_step_hyp_51402 : (polynomialRingsDef_172 G CoreArithmeticNs2082.m d : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
      G (G^[12] CoreArithmeticNs2082.m + d) * (1 + Real.log |(discr F : ℝ)|) +
        G (G^[12] CoreArithmeticNs2082.m + d) * (1 + Real.log |(discr F : ℝ)|) := by
    unfold polynomialRingsDef_172; push_cast; ring
  have h_step_hyp_15468 : (K : ℝ) * (d * K) + d * K = (K + 1) * d * K := by ring
  have hKP : (K : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) = K * logHeight₁ t := by rw [h_eq_hyp_7448]; ring
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) +
    ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤ _
  linarith [h_sum_hyp_260, h_sum_hyp_158, h_eq_hyp_2426, hf', h_eq_hyp_7448, hsplit, hmul, h_step_hyp_40776, h_prod_mem_hyp_4, h_eq_hyp_9156, h_eq_hyp_818, h_det_mem_hyp, h_step_hyp_35992, hHK,
    hconst, h_step_hyp_51402, h_step_hyp_15468, hKP]

end EffectiveForm

end Corollaries.GeneratedCotangent
