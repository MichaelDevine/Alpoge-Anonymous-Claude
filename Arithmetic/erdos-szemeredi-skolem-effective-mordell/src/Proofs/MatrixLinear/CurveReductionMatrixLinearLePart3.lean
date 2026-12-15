module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmetic2734
public import Proofs.MatrixLinear.CurveReductionSubmoduleSumIff
public import Proofs.MatrixLinear.CurveReductionMatrixLinearNs230

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

private theorem matrix_linear_le_lem_1248 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g k i b : ℕ} (hgb : g ≤ G^[i] b) (hk : k ≤ G^[i] b) :
    8 * g - 8 ≤ G^[i + 5] b ∧ k * (8 * g - 8) ≤ G^[i + 5] b ∧ k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b ∧
      (k * (8 * g - 8) ^ 2 + 1) * (8 * g - 8) ≤ G^[i + 7] b := by
  have h_dvd_hyp_98 : 8 * g ≤ G^[i + 3] b := hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (by norm_num)) (hG.up hgb (by omega))
  have h_eq_hyp_8048 : 8 * g - 8 ≤ G^[i + 3] b := hG.combinatorics_graph_le_lem_32 h_dvd_hyp_98
  have h_le_hyp_916 : k * (8 * g - 8) ≤ G^[i + 4] b := hG.tensor_liouville_le_lem_8 (hG.up hk (by omega)) h_eq_hyp_8048
  have hsq : (8 * g - 8) ^ 2 ≤ G^[i + 4] b := hG.artin_galois_le_of_nat_deg_lem h_eq_hyp_8048 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num))
  have matrix_linear_eq_lem_14132 : k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b := hG.tensor_liouville_le_lem_8 (hG.up hk (by omega)) hsq
  have h1 : k * (8 * g - 8) ^ 2 + 1 ≤ G^[i + 6] b := hG.combinatorics_graph_le_lem_26 matrix_linear_eq_lem_14132
  exact ⟨hG.up h_eq_hyp_8048 (by omega), hG.up h_le_hyp_916 (by omega), matrix_linear_eq_lem_14132, hG.tensor_liouville_le_lem_8 h1 (hG.up h_eq_hyp_8048 (by omega))⟩

private theorem matrix_linear_prop_lem_1242 {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K]
    {J : ℝ} {x y u v : K} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {m b D n : ℕ}
    (hu : CombinatoricsGraphNs782 F J x y (G^[m] b) u) (core_arithmetic_eq_lem_15176 : CombinatoricsGraphNs782 F J x y (G^[m] b) v)
    (hD : D ≤ G^[m] b) (hn : n ≤ G^[m] b) (t : Fin (D + 1) × Fin n) :
    CombinatoricsGraphNs782 F J x y (G^[m + 2] b) (IsMatrixLinearLePred4 D n u v t) := by
  unfold IsMatrixLinearLePred4
  split_ifs
  · exact CombinatoricsGraphNs782.mul hG (CombinatoricsGraphNs782.pow hG hu ((Nat.lt_succ_iff.1 t.1.isLt).trans hD))
      (CombinatoricsGraphNs782.pow hG core_arithmetic_eq_lem_15176 (t.2.isLt.le.trans hn))
  · exact CombinatoricsGraphNs782.mvpoly_poly_eq_lem_20

namespace SchemesCurvesNs262

variable {g d c : ℕ} {X : SchemesCurvesNs262 g d} {J : ℝ} {e : Fin (abelianHeightsDef_646 g d) → X.K}
  {la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

theorem MatrixLinearNs2534.card_sum_eq_lem (hG : CoreArithmeticNs3170 G) {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → X.F} {f : ι → X.K}
    (hι : Nat.card ι ≤ G^[i] b) (ht : ∀ a, (coreArithmeticDef_1356 X.F J).size (t a) ≤ G^[i] b)
    (hf : ∀ a, X.MatrixLinearNs2534 J e la k (G^[i] b) (f a)) :
    X.MatrixLinearNs2534 J e la k (G^[i + 2] b) (∑ a, t a • f a) := by
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a).mem, ?_⟩
  rw [Finset.sum_div]
  simp only [smul_div_assoc]
  exact CombinatoricsGraphNs782.card_sum_eq_lem hG hι ht fun a => (hf a).small

variable (hG : CoreArithmeticNs3170 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.CoreArithmeticNs10 J e)
  (hE : X.PolynomialRingsNs2092 e la E)
include hG hg hgb hd hc he hE

theorem PolynomialRingsNs2092.matrix_linear_prop_lem_2490 {la' : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (h_exp_le_hyp_114 : X.PolynomialRingsNs2092 e la' E') {k : ℕ} (hk : k ≤ G^[i] b) (t : MatrixLinearStruct348 g k) :
    CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 106] b)
      (derivDef_40 e la la' E E' k t) := by
  obtain ⟨h_dvd_hyp_98, h_le_hyp_916, matrix_linear_eq_lem_14132, -⟩ := matrix_linear_le_lem_1248 hG hgb hk
  rcases t with t | t
  · have hx : CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 5] b)
        (artinGaloisDef_278 (artinGaloisDef_1340 e la)) := CombinatoricsGraphNs782.left hG (i := i + 4)
    have hy : CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 5] b)
        (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) := CombinatoricsGraphNs782.right hG (i := i + 4)
    have hm := matrix_linear_prop_lem_1242 hG hx hy matrix_linear_eq_lem_14132 h_dvd_hyp_98 t
    have hP : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (derivative E) ≤ G^[i + 34] b :=
      (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG (PolynomialRingsNs2092.matrix_linear_le_lem_862 hG hg hgb hd hc he hE)
    have hq : CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 34] b)
        (aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (derivative E)) := CombinatoricsGraphNs782.eval hP
    have hq' := CombinatoricsGraphNs782.pow hG hq (hG.up h_le_hyp_916 (by omega))
    have hm' : CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 34 + 1] b)
        (IsMatrixLinearLePred4 _ _ (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) t) :=
      hm.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)
    have log_height_le_lem_26 := CombinatoricsGraphNs782.core_arithmetic_eq_lem_300 hG hm' hq'
    simp only [derivDef_40, Sum.elim_inl]
    exact log_height_le_lem_26.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)
  · have hx := PolynomialRingsNs2092.matrix_linear_prop_lem_1938 hG hg hgb hd hc he hE hc la'
    have hy := PolynomialRingsNs2092.matrix_linear_prop_lem_406 hG hg hgb hd hc he hE hc la'
    have hm := matrix_linear_prop_lem_1242 hG hx hy (hG.up matrix_linear_eq_lem_14132 (by omega)) (hG.up h_dvd_hyp_98 (by omega)) t
    have hr := PolynomialRingsNs2092.core_arithmetic_prop_lem_2734 hG hg hgb hd hc he hE hc la'
    have hr' := CombinatoricsGraphNs782.pow hG hr (hG.up hk (by omega))
    have hP : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (derivative E') ≤ G^[i + 74] b :=
      hG.up ((coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG (PolynomialRingsNs2092.matrix_linear_le_lem_862 hG hg hgb hd hc he h_exp_le_hyp_114)) (by omega)
    have hq := CombinatoricsGraphNs782.poly_prop_lem hG hx hy hP
    have hq' := CombinatoricsGraphNs782.pow hG hq (hG.up h_le_hyp_916 (by omega))
    have hm' : CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 100 + 1] b)
        (IsMatrixLinearLePred4 _ _ (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) t) :=
      hm.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)
    have h_le_hyp_10594 := CombinatoricsGraphNs782.mul hG hm' hr'
    have hq'' : CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 101 + 1] b)
        ((Polynomial.aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 e la')) (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) (derivative E')) ^
          (k * (8 * g - 8))) := hq'.mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)
    have log_height_le_lem_26 := CombinatoricsGraphNs782.core_arithmetic_eq_lem_300 hG h_le_hyp_10594 hq''
    simp only [derivDef_40, Sum.elim_inr]
    exact (CombinatoricsGraphNs782.mvpoly_poly_eq_lem_14 log_height_le_lem_26).mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)

theorem PolynomialRingsNs2092.lin_indep_submodule_eq_lem {la' : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (h_exp_le_hyp_114 : X.PolynomialRingsNs2092 e la' E') (hcov : X.CoreArithmeticNs150 e la la' E E') {k : ℕ} (hk₂ : 2 ≤ k) (hk : k ≤ G^[i] b) :
    ∃ f : Fin ((2 * k - 1) * (g - 1)) → X.K, (∀ a, X.MatrixLinearNs2534 J e la k (G^[i + 140] b) (f a)) ∧
      LinearIndependent X.F f ∧ Submodule.span X.F (Set.range f) = X.SchemesCurvesStruct118 k := by
  obtain ⟨-, -, -, hcard⟩ := matrix_linear_le_lem_1248 hG hgb hk
  have hf := fun t => PolynomialRingsNs2092.matrix_linear_prop_lem_2490 hG hg hgb hd hc he hE h_exp_le_hyp_114 hk t
  have h_step_hyp_53932 : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size E ≤ G^[i + 106] b :=
    hG.up (PolynomialRingsNs2092.matrix_linear_le_lem_862 hG hg hgb hd hc he hE) (by omega)
  have h_card_le_hyp_198 : Nat.card (MatrixLinearStruct348 g k) ≤ G^[i + 106] b := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.log_le_lem_14 hcard hcard) (by omega)
  obtain ⟨z, hz, hrel⟩ := ArtinGaloisNs1122.submodule_sum_iff_of_card_lem hG hE.artin_galois_eq_lem_3658 h_step_hyp_53932
    (u := derivDef_40 e la la' E E' k) h_card_le_hyp_198 hf
  have hα : Nat.card (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ≤ G^[i + 106 + 22] b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.up hcard (by omega)
  have hw : ∀ a, CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 106 + 22 + 2] b)
      (∑ t, z a (Sum.inl t) • derivDef_40 e la la' E E' k (Sum.inl t)) := fun a =>
    CombinatoricsGraphNs782.card_sum_eq_lem hG hα (fun t => hz a (Sum.inl t))
      fun t => (hf (Sum.inl t)).mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)
  set u : MatrixLinearStruct348 g k → X.K := fun a => (∑ t, z a (Sum.inl t) • derivDef_40 e la la' E E' k (Sum.inl t)) *
    matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la)) ^ k with hu
  have h_norm_lt_hyp_26 : Submodule.span X.F (Set.range u) = X.SchemesCurvesStruct118 k := submodule_sum_eq_lem_6 hg hE h_exp_le_hyp_114 hcov (by omega) z hrel
  obtain ⟨matrixLinearDef_602, hli, mvpoly_poly_submodule_exists_lem_6⟩ := lin_indep_submodule_eq_of_finrank_lem_2 u (r := (2 * k - 1) * (g - 1)) (by
    rw [h_norm_lt_hyp_26, finrank_eq_lem_310 (hx := X.transcendental) (hn := hk₂) (hg := by rw [X.finrank_mem_lem_8]; exact hg),
      X.finrank_mem_lem_8])
  have hD : matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la)) ^ k ≠ 0 := pow_ne_zero _ hE.matrix_linear_ne_zero_lem_18.2.2
  refine ⟨u ∘ matrixLinearDef_602, fun a => ⟨?_, ?_⟩, hli, mvpoly_poly_submodule_exists_lem_6.trans h_norm_lt_hyp_26⟩
  · rw [← h_norm_lt_hyp_26, ← mvpoly_poly_submodule_exists_lem_6]
    exact Submodule.subset_span ⟨a, rfl⟩
  · simp only [Function.comp_apply, hu, mul_div_cancel_right₀ _ hD]
    exact (hw (matrixLinearDef_602 a)).mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)

end SchemesCurvesNs262

end Arithmetic2.CurveReduction
