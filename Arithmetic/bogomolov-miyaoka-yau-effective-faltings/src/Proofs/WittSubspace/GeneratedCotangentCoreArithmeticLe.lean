module
public import Proofs.ArtinGalois.GeneratedCotangentValuesPolynomialRingsMem
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsMvpolyPart2
public import Proofs.MatrixLinear.GeneratedCotangentMatrixLinearLe
public import Proofs.WittSubspace.GeneratedCotangentWittSubspaceNe
public import Proofs.WittSubspace.GeneratedCotangentWittSubspaceLt
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.GeneratedCotangentCoeffNatDeg
import Proofs.PolynomialRings.IsHomogeneousArtinGaloisEq
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm

private theorem core_arithmetic_le_lem_4698 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (y b : ℕ) :
    coreArithmeticDef_2284 (polynomialRingsDef_576 G) y + b ≤ G^[99] (y + b) := by
  have h1 : 1 ≤ G^[16] (y + b) := le_trans (by omega) (hG.artin_galois_le_lem_3310 16 (y + b))
  have ha : polynomialRingsDef_576 G y + 1 ≤ G^[17] (y + b) :=
    hG.log_le_lem_14 (hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right y b)) h1
  have hp : (polynomialRingsDef_576 G y + 1) ^ (polynomialRingsDef_576 G y + 1) ≤ G^[18] (y + b) := hG.artin_galois_le_of_nat_deg_lem ha ha
  have hy : y ≤ G^[18] (y + b) := (Nat.le_add_right y b).trans (hG.core_arithmetic_le_lem_262 18 _)
  have hb : b ≤ G^[18] (y + b) := (Nat.le_add_left b y).trans (hG.core_arithmetic_le_lem_262 18 _)
  exact hG.up (hG.log_le_lem_14 (max_le hy hp) hb) (by norm_num)

private theorem witt_subspace_le_lem_870 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 4 G G') {g b c m x : ℕ} (hgb : g ≤ b)
    (hc : c ≤ G g) (hm : m ≤ (coreArithmeticDef_2284 (polynomialRingsDef_576 G))^[c] (G g)) (hx : x ≤ G^[99] (m + b)) :
    x ≤ G' b := by
  have hG := matrix_eq_zero_lem_168.1
  refine hx.trans ((hG.1.iterate 99 (Nat.add_le_add_right hm b)).trans ?_)
  refine (hG.core_arithmetic_le_lem_1724 (b := b) (n := c)
    (x := fun j => (coreArithmeticDef_2284 (polynomialRingsDef_576 G))^[j] (G g) + b) ?_ ?_ ?_).trans ?_
  · exact hc.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) hgb)
  · have h1 : G g ≤ G^[1] b := hG.1 hgb
    exact hG.up (hG.log_le_lem_14 h1 (hG.core_arithmetic_le_lem_262 1 b)) (by norm_num)
  · intro j _
    simp only [Function.iterate_succ_apply']
    exact core_arithmetic_le_lem_4698 hG _ _
  · have h := hG.core_arithmetic_le_lem_2706 1 3 b
    simp only [Function.iterate_one] at h
    exact h.trans (matrix_eq_zero_lem_168.2 b)

private lemma log_le_lem_500 {a a' M U : ℝ} (ha : 0 ≤ a) (prop_fld_1970 : a ≤ a') (ha' : 1 ≤ a') (hM : 1 ≤ M)
    (hMU : M ≤ U) :
    Real.log (a * M) ≤ Real.log a' + Real.log U := by
  rw [← Real.log_mul (by positivity) (by linarith)]
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, Real.log_zero]
    exact Real.log_nonneg (by nlinarith)
  · exact Real.log_le_log (by positivity) (mul_le_mul prop_fld_1970 hMU (by linarith) (by linarith))

end EffectiveForm

open EffectiveForm Arithmetic2.V.EffectiveForm in
theorem witt_subspace_eq_lem_3028 : IsArtinGaloisEqPred1544 := by
  classical
  intro G G' matrix_eq_zero_lem_168 h_eq_hyp_9320 hlift hgen htan h_step_hyp_18460 witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_24588 g k _ _ θ r ι _ ρ deg hρ ω h_step_hyp_17138 qs e hq
    he matrix_linear_eq_zero_lem_1192 hs F _ _ _ z hz log_height_finrank_log_le_lem_8
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hL : PolynomialRingsNs10.CoreArithmeticNs134 G := h_eq_hyp_9320 G fun _ => le_rfl
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    apply log_height_finrank_log_le_lem_8
    have h := hs.artin_galois_eq_of_mvpoly_poly_lem (0 : F) (0 : Fin (r + 1) → F)
    simp only [zero_mul, zero_pow he.ne'] at h
    exact h
  obtain ⟨o, ho⟩ := Function.ne_iff.mp h_step_hyp_21172
  set B : Finset (Fin (r + 1)) := Finset.univ.filter fun b => z b ≠ 0 with h_step_hyp_21066
  have hB : ∀ b, b ∈ B ↔ z b ≠ 0 := fun b => by simp [h_step_hyp_21066]
  obtain ⟨_, -, -, ⟨CoreArithmeticNs2082⟩⟩ := artin_galois_prop_of_mvpoly_poly_lem_250 hG hL hlift hgen htan (h_step_hyp_18460 G fun _ => le_rfl)
    h_step_hyp_17138.artin_galois_eq_lem_5068 h_step_hyp_17138.poly_nat_deg_ne_zero_of_mvpoly_lem h_step_hyp_17138.artin_galois_le_lem_3206 ρ deg hρ h_step_hyp_17138.polynomial_rings_prop_of_mvpoly_poly_lem_424 qs hq matrix_linear_eq_zero_lem_1192
    z hz o ho B hB
  obtain ⟨N, h_step_hyp_5130, S, R, val_fld_4070, hN, hR, h_card_le_hyp_104, h_step_hyp_2756, val_fld_1424, h_eq_hyp_1620⟩ :=
    polynomial_rings_prop_of_mvpoly_poly_lem_950 hG hL hρ ω h_step_hyp_17138 hs log_height_finrank_log_le_lem_8 hB le_rfl CoreArithmeticNs2082 (witt_subspace_prop_of_mvpoly_poly_lem_138 G fun _ => le_rfl)
  obtain ⟨h_step_hyp_4820, val_fld_2760, val_fld_5152, hframes⟩ :=
    matrix_linear_prop_of_mvpoly_poly_lem_232 hG hL hρ ω h_step_hyp_17138 hq hs log_height_finrank_log_le_lem_8 hB le_rfl CoreArithmeticNs2082
  have h_lt_hyp_1852 : Field.FewOptimal (G^[12] CoreArithmeticNs2082.m) (fun t : CoreArithmeticNs2082.T => CoreArithmeticNs2082.w t) (h_step_hyp_5130 ∪ h_step_hyp_4820) := by
    have h_step_hyp_54100 : G^[11] CoreArithmeticNs2082.m ≤ G^[12] CoreArithmeticNs2082.m := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    refine ⟨(Finset.card_union_le _ _).trans (hG.log_le_lem_14 val_fld_1424.1 val_fld_2760.1), fun x hx => ?_⟩
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := (Finset.mem_union.mp hx).elim (val_fld_1424.2 x) (val_fld_2760.2 x)
    exact ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686.mono h_step_hyp_54100, h_step_hyp_45232⟩
  obtain ⟨φ, h_le_hyp_8720, hφ⟩ := CoreArithmeticNs2082.points _ h_lt_hyp_1852
  have h_step_hyp_12314 : CoreArithmeticNs2082.Z.ArtinGaloisNs2558 h_step_hyp_5130 z φ := PolynomialRingsNs116.ArtinGaloisNs2558.mono CoreArithmeticNs2082.Z Finset.subset_union_left h_le_hyp_8720
  have h_step_hyp_33814 : CoreArithmeticNs2082.Z.ArtinGaloisNs2558 h_step_hyp_4820 z φ := PolynomialRingsNs116.ArtinGaloisNs2558.mono CoreArithmeticNs2082.Z Finset.subset_union_right h_le_hyp_8720
  obtain ⟨hγ, hloc⟩ := h_eq_hyp_1620 φ h_step_hyp_12314 hφ
  have hD : ∀ j i, CoreArithmeticNs2082.Z.D j (CoreArithmeticNs2082.w i) ∈ φ.A := fun j i =>
    h_le_hyp_8720.2.1 _ (Finset.mem_union_right _ (val_fld_5152 j i))
  choose bv hbv using fun v : AbsoluteValue F ℝ =>
    Finset.exists_max_image Finset.univ (fun b => v (z b)) Finset.univ_nonempty
  have h_submodule_mem_hyp_68 : ∀ (v : AbsoluteValue F ℝ) b', v (z b') ≤ v (z (bv v)) := fun v b' =>
    (hbv v).2 b' (Finset.mem_univ _)
  choose h_step_hyp_43294 hI using fun v => hframes φ h_step_hyp_33814 hφ v (bv v) (h_submodule_mem_hyp_68 v)
  have hpos : ∀ v : AbsoluteValue F ℝ,
      0 < mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ v (bv v) := by
    intro v
    obtain ⟨I, hI0⟩ := Function.ne_iff.mp hγ
    have hmem : CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I ∈
        CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e (bv v) :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
    exact (v.pos hI0).trans_le (le_ciSup (f := fun f : CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω)
      (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e (bv v) => v (φ.val f))
        (Set.finite_range _).bddAbove ⟨_, hmem⟩)
  have hsum := witt_subspace_prop_of_mvpoly_poly_lem_56 hG ω h_step_hyp_17138 hq hs log_height_finrank_log_le_lem_8 hB le_rfl CoreArithmeticNs2082 h_step_hyp_24588 φ hφ hD bv hpos h_step_hyp_43294 hI
  have hxz : (fun l => z l / z o) = (z o)⁻¹ • z := funext fun l => by simp [div_eq_inv_mul]
  have hx0 : (fun l => z l / z o) ≠ 0 := by rw [hxz]; exact smul_ne_zero (inv_ne_zero ho) h_step_hyp_21172
  have ht : aeval (fun l => z l / z o) (specialise θ qs) ≠ 0 := by
    have h := hs.artin_galois_eq_of_mvpoly_poly_lem (z o)⁻¹ z
    rw [show (fun l => z l / z o) = fun i => (z o)⁻¹ * z i from hxz, h]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ho)) log_height_finrank_log_le_lem_8
  let y : Option S → F := fun c => c.elim 1 fun c => algebraMap k F c.1
  have hy1 : ∀ v : AbsoluteValue F ℝ, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove none (by simp [y])
  have hnA : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w => FinitePlace.add_le w
  have h_step_hyp_32146 : ∀ v : AbsoluteValue F ℝ, (e : ℝ) * Real.log (⨆ i, v ((fun l => z l / z o) i)) +
      (N : ℝ) * Real.log (⨆ I, v ((fun I => φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I)) I)) +
        (-1) * Real.log (v (aeval (fun l => z l / z o) (specialise θ qs))) ≤
      (N : ℝ) * Real.log (mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ v (bv v)) +
        (Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) + Real.log (⨆ i, v (y i))) := by
    intro v
    have h := hloc v (bv v) (h_submodule_mem_hyp_68 v)
    have hM : max 1 (⨆ c : S, v (algebraMap k F c)) ≤ ⨆ i, v (y i) := by
      refine max_le (hy1 v) ?_
      rcases isEmpty_or_nonempty S with hS | hS
      · rw [Real.iSup_of_isEmpty]
        linarith [hy1 v]
      · exact ciSup_le fun c => le_ciSup_of_le (Set.finite_range _).bddAbove (some c) le_rfl
    have hc := log_le_lem_500 (a := if IsNonarchimedean v then 1 else (R : ℝ))
      (a' := if IsNonarchimedean v then 1 else max 1 (R : ℝ)) (by split_ifs <;> positivity)
      (by split_ifs <;> simp) (by split_ifs <;> simp) (le_max_left _ _) hM
    simp only at h ⊢
    linarith
  have h_sum_mem_hyp_58 : (Function.support fun w : FinitePlace F =>
      (N : ℝ) *
        Real.log (mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1))).Finite :=
    (Set.finite_iUnion fun b => fin_place_log_eq_lem_8 (fun f : CoreArithmeticNs2082.Z.coreArithmeticDef_1128 (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω)
      (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e b => φ.val f.1)).subset fun w hw =>
        Set.mem_iUnion.mpr ⟨bv w.1, right_ne_zero_of_mul hw⟩
  have h_fin_place_supp_eq_hyp_10 : (Function.support fun w : FinitePlace F =>
      Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
        Real.log (⨆ i, w.1 (y i))).Finite := by
    refine (fin_place_log_eq_lem_8 y).subset fun w hw => ?_
    simpa [hnA w] using hw
  have key := witt_subspace_prop_of_fin_place_log_lem_2 (fun l => z l / z o)
    (fun I => φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I))
    (aeval (fun l => z l / z o) (specialise θ qs)) hx0 hγ ht (e : ℝ) (N : ℝ) (-1) _ _ h_step_hyp_32146 h_sum_mem_hyp_58
    h_fin_place_supp_eq_hyp_10
  have h_step_hyp_51532 : ∀ v : AbsoluteValue F ℝ, Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) ≤
      Real.log (max 1 (R : ℝ)) := fun v => by
    split_ifs
    · rw [Real.log_one]
      exact Real.log_nonneg (le_max_left _ _)
    · exact le_rfl
  have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((N : ℝ) * Real.log (mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) ≤
      N * ∑ w : InfinitePlace F, (w.mult : ℝ) *
          Real.log (mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1)) +
        finrank ℚ F * Real.log (max 1 (R : ℝ)) +
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (⨆ i, w.1 (y i)) := by
    have hd : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [← hd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h0 : (0 : ℝ) ≤ w.mult := by positivity
    have := mul_le_mul_of_nonneg_left (h_step_hyp_51532 w.1) h0
    linarith
  have hfin : ∑ᶠ w : FinitePlace F,
      ((N : ℝ) * Real.log (mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) =
      N * ∑ᶠ w : FinitePlace F,
          Real.log (mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1)) +
        ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w.1 (y i)) := by
    simp only [hnA, ite_true, Real.log_one, zero_add]
    rw [finsum_add_distrib h_sum_mem_hyp_58 (fin_place_log_eq_lem_8 y), mul_finsum]
  have hy := fin_place_log_finite_of_inf_place_log_height_lem_2 (x := y) fun h => one_ne_zero (congrFun h none)
  have h_step_hyp_49926 : 1 ≤ G^[11] CoreArithmeticNs2082.m := le_trans (by omega) (hG.artin_galois_le_lem_3310 11 CoreArithmeticNs2082.m)
  have hyh : logHeight y ≤ ((S.card + 1) * G^[11] CoreArithmeticNs2082.m : ℕ) * finrank ℚ F := by
    have h := log_height_finrank_le_of_poly_coeff_lem (x := y) (g := G^[11] CoreArithmeticNs2082.m) fun c => by
      rcases c with _ | c
      · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.X_sub_C_ne_zero 1, by simp [y], ?_⟩
        have h2 : 2 ≤ 2 ^ G^[11] CoreArithmeticNs2082.m := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos h_step_hyp_49926)
        have h2' : ∑ k ∈ Finset.range (1 + 1),
            ((Polynomial.X - Polynomial.C 1 : Polynomial ℤ).coeff k).natAbs = 2 := by
          simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
        rw [Polynomial.natDegree_X_sub_C, h2']
        exact h2
      · obtain ⟨p, hp0, hpb, hpc⟩ := h_step_hyp_2756 c c.2
        refine poly_coeff_ne_zero_of_mvpoly_lem_4 hp0 hpb ?_
        have h := congrArg (algebraMap k F) hpc
        rw [map_zero, ← MvPolynomial.aeval_algebraMap_apply] at h
        exact h
    simpa [Fintype.card_option] using h
  have hgm : G g ≤ CoreArithmeticNs2082.m := CoreArithmeticNs2082.artin_galois_le_lem_1488
  have matrix_linear_eq_zero_lem_508 : g + 2 ≤ CoreArithmeticNs2082.m := (hG.witt_subspace_le_lem_236 g).trans hgm
  have hcard : Fintype.card (PolynomialRingsNs1086 r B) ≤ G g := card_le_lem_1000 hG h_step_hyp_17138.artin_galois_le_lem_3206
  have abs_eq_lem_1044 : Fintype.card (PolynomialRingsNs1086 r B) ≤ CoreArithmeticNs2082.m := hcard.trans hgm
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have h_step_hyp_20612 :
      (N : ℝ) * (((Fintype.card (PolynomialRingsNs1086 r B) * (e + 2) : ℕ) : ℝ) / (polynomialRingsDef_392 G CoreArithmeticNs2082.m + 1)) ≤
        e / 2 := by
    have log_height_abs_le_lem : 2 * N * (Fintype.card (PolynomialRingsNs1086 r B) * (e + 2)) ≤ polynomialRingsDef_392 G CoreArithmeticNs2082.m := by
      have hmm : CoreArithmeticNs2082.m * CoreArithmeticNs2082.m ≤ G^[1] CoreArithmeticNs2082.m := hG.tensor_liouville_le_lem_8 (i := 0) le_rfl le_rfl
      have h_step_hyp_308 : CoreArithmeticNs2082.m * (CoreArithmeticNs2082.m * CoreArithmeticNs2082.m) ≤ G^[2] CoreArithmeticNs2082.m := hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 1 _) hmm
      have hQ : 2 * (Fintype.card (PolynomialRingsNs1086 r B) * (e + 2)) ≤ G^[8] CoreArithmeticNs2082.m :=
        hG.up ((Nat.mul_le_mul (by omega) (Nat.mul_le_mul abs_eq_lem_1044 (by omega))).trans h_step_hyp_308) (by norm_num)
      calc 2 * N * (Fintype.card (PolynomialRingsNs1086 r B) * (e + 2))
          = N * (2 * (Fintype.card (PolynomialRingsNs1086 r B) * (e + 2))) := by ring
        _ ≤ G^[9] CoreArithmeticNs2082.m := hG.tensor_liouville_le_lem_8 hN hQ
        _ ≤ polynomialRingsDef_392 G CoreArithmeticNs2082.m := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    have hden : (0 : ℝ) < polynomialRingsDef_392 G CoreArithmeticNs2082.m + 1 := by positivity
    have h_card_le_hyp_370 : ((2 * N * (Fintype.card (PolynomialRingsNs1086 r B) * (e + 2)) : ℕ) : ℝ) ≤
        polynomialRingsDef_392 G CoreArithmeticNs2082.m := by
      exact_mod_cast log_height_abs_le_lem
    rw [← mul_div_assoc, div_le_iff₀ hden]
    push_cast at h_card_le_hyp_370 ⊢
    nlinarith
  have hA : 2 * N ≤ G' g := by
    refine witt_subspace_le_lem_870 matrix_eq_zero_lem_168 le_rfl hcard CoreArithmeticNs2082.combinatorics_graph_le_lem_680 (hG.up (hG.tensor_liouville_le_lem_8 (i := 8) ?_ ?_) (by norm_num))
    · exact (by omega : 2 ≤ CoreArithmeticNs2082.m + g).trans (hG.core_arithmetic_le_lem_262 8 _)
    · exact hN.trans (hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _))
  set d := finrank ℚ F with hd
  have hK : 2 * N * polynomialRingsDef_172 G CoreArithmeticNs2082.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] CoreArithmeticNs2082.m * d) ≤
      wittSubspaceDef_390 G' g d := by
    refine witt_subspace_le_lem_870 matrix_eq_zero_lem_168 (Nat.le_add_right g d) hcard CoreArithmeticNs2082.combinatorics_graph_le_lem_680 ?_
    set T := CoreArithmeticNs2082.m + (g + d) with hT
    have h_le_hyp_10060 : ∀ i x, x ≤ T → x ≤ G^[i] T := fun i x hx => hx.trans (hG.core_arithmetic_le_lem_262 i T)
    have h_le_hyp_7224 : ∀ i, G^[i] CoreArithmeticNs2082.m ≤ G^[i] T := fun i => hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _)
    have h_step_hyp_50432 : 2 ≤ T := by omega
    have hfc : polynomialRingsDef_172 G CoreArithmeticNs2082.m d ≤ G^[15] T :=
      hG.tensor_liouville_le_lem_8 (h_le_hyp_10060 14 2 h_step_hyp_50432) (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 (h_le_hyp_7224 12) (h_le_hyp_10060 12 d (by omega))))
    have h₁ : 2 * N * polynomialRingsDef_172 G CoreArithmeticNs2082.m d ≤ G^[17] T :=
      hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (h_le_hyp_10060 15 2 h_step_hyp_50432) (hG.up (hN.trans (h_le_hyp_7224 8)) (by norm_num)))
        (hG.up hfc (by norm_num))
    have h₂ : 2 * (d * R) ≤ G^[17] T :=
      hG.up (hG.tensor_liouville_le_lem_8 (h_le_hyp_10060 12 2 h_step_hyp_50432) (hG.tensor_liouville_le_lem_8 (h_le_hyp_10060 11 d (by omega)) (hR.trans (h_le_hyp_7224 11))))
        (by norm_num)
    have h₃ : 2 * ((S.card + 1) * G^[11] CoreArithmeticNs2082.m * d) ≤ G^[17] T := by
      have hS1 : S.card + 1 ≤ G^[12] T := hG.log_le_lem_14 (h_card_le_hyp_104.trans (h_le_hyp_7224 11)) (h_le_hyp_10060 11 1 (by omega))
      have h_step_hyp_57186 : (S.card + 1) * G^[11] CoreArithmeticNs2082.m ≤ G^[13] T :=
        hG.tensor_liouville_le_lem_8 hS1 (hG.up (h_le_hyp_7224 11) (by norm_num))
      exact hG.up (hG.tensor_liouville_le_lem_8 (h_le_hyp_10060 14 2 h_step_hyp_50432) (hG.tensor_liouville_le_lem_8 h_step_hyp_57186 (h_le_hyp_10060 13 d (by omega)))) (by norm_num)
    exact hG.up (hG.log_le_lem_14 (hG.log_le_lem_14 h₁ (hG.up h₂ (by norm_num))) (hG.up h₃ (by norm_num)))
      (by norm_num)
  have h_step_hyp_45232 : logHeight (fun l => z l / z o) = logHeight z := by
    rw [hxz, logHeight_smul_eq_logHeight z (inv_ne_zero ho)]
  have h_le_hyp_8336 := logHeight_nonneg (fun I => φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I))
  have h_ne_zero_hyp_280 := logHeight_nonneg z
  have hZC := witt_subspace_le_lem_772 z (aeval z (specialise θ qs)) e
  have h_le_hyp_4022 := discr_abs_le_lem_22 F
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := by positivity
  have hmax : max 1 (R : ℝ) ≤ 1 + R := max_le (by linarith) (by linarith)
  have h_step_hyp_37910 : Real.log (max 1 (R : ℝ)) ≤ R :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < max 1 (R : ℝ))).trans (by linarith)
  have core_arithmetic_eq_of_matrix_lem_356 := key.trans (add_le_add hinf hfin.le)
  rw [h_step_hyp_45232] at core_arithmetic_eq_of_matrix_lem_356
  have mvpoly_poly_tot_deg_le_lem_206 := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h_eq_hyp_2138 := mul_le_mul_of_nonneg_right h_step_hyp_20612 h_ne_zero_hyp_280
  have h_le_hyp_838 := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) h_le_hyp_8336
  have hdR := mul_le_mul_of_nonneg_left h_step_hyp_37910 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hA' : ((2 * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hA
  have hK' : ((2 * N * polynomialRingsDef_172 G CoreArithmeticNs2082.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] CoreArithmeticNs2082.m * d) :
      ℕ) : ℝ) ≤ wittSubspaceDef_390 G' g d := by
    exact_mod_cast hK
  have hH : logHeight z ≤ e * logHeight z := le_mul_of_one_le_left h_ne_zero_hyp_280 he1
  push_cast at hyh hA' hK' ⊢
  have h₁ := mul_le_mul_of_nonneg_right hA' hZC
  have h₂ := mul_le_mul_of_nonneg_right hK' (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h₃ := mul_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * (d * R) + 2 * ((S.card + 1) * G^[11] CoreArithmeticNs2082.m * d)) h_le_hyp_4022
  linarith

end Corollaries.GeneratedCotangent
