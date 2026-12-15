module
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.ArtinGalois.CurveReductionArtinGalois1046
public import Proofs.ArtinGalois.CurveReductionSizeConvexMeasureLe
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLe
import Proofs.CoreArithmetic.CurveReductionMatrixLinearLe

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private theorem artin_galois_le_lem_114 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b x : ℕ} (hx : x ≤ jump^[2] G (G^[35] b)) :
    x ≤ jump^[6] G b := by
  have h₁ : G^[35] b ≤ (jump^[2] G)^[1] b :=
    hG.core_arithmetic_le_lem_5392 (k := 1) (hG.core_arithmetic_le_lem_386 (n := 35) (by norm_num) le_rfl) (by norm_num)
  have h₂ : x ≤ (jump^[2] G)^[2] b := hG.core_arithmetic_le_lem_6656 (k := 2) le_rfl (hx.trans ((hG.abs_le_lem_2052 2).1 h₁))
  exact hG.core_arithmetic_le_lem_5392 (hG.core_arithmetic_le_lem_1664 (n := 2) (by norm_num) h₂) (by norm_num)

private theorem artin_galois_mem_lem_1234 {F : Type} [Field F] [NumberField F] (J : ℝ) (x : Unit → F) :
    x ∈ PolynomialRingsNs822 (fun _ : Unit => F) (fun _ => J) :=
  PolynomialRingsNs822.mvpoly_poly_weighted_homog_iff_lem.2 ⟨|ht (x ())|, fun ⟨⟩ =>
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _))⟩

theorem SchemesCurvesNs262.artin_galois_prop_lem_1806 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b)
    (hd : d ≤ b) {X : SchemesCurvesNs262 g d} {J B : ℝ} {e : Fin (abelianHeightsDef_646 g d) → X.K} (hX : X.IsIdealLePred8 (wittSubspaceDef_332 g))
    (matrix_eq_zero_lem_168 : X.size ≤ J) (he : X.CoreArithmeticNs26 J e)
    (h : ∀ s : ArtinGaloisNs502, s.MatrixLinearNs220 → s.CoreArithmeticNs3446 (jump^[6] G b) → ∀ V : ArtinGaloisNs2982 s d Unit,
      V.CoreArithmeticNs3446 (jump^[6] G b) → V.J () = J → (V.X ()).size = X.size → (V.X ()).CoreArithmeticNs76 B) :
    X.CoreArithmeticNs76 B := by
  classical
  have hcov : ∃ (la la' : CoreArithmeticNs2422 g d) (E₀ E₁ : X.F[X][Y]), X.PolynomialRingsNs2092 e la E₀ ∧ X.PolynomialRingsNs2092 e la' E₁ ∧
      X.CoreArithmeticNs150 e la la' E₀ E₁ ∧
      ∀ P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L, P.nat_deg_exists_lem (algebraMap X.K X.L (artinGaloisDef_1340 e la 0)) + X.abelian_heights_exists_lem_138 P ≤ 1 :=
    SchemesCurvesNs262.artin_galois_exists_lem_578 hg le_rfl he.span_eq
  obtain ⟨la, la', E₀, E₁, h_step_hyp_40588, h_step_hyp_23638, hC, hS⟩ := hcov
  let γ : Fin 2 ⊕ CoreArithmeticNs2422 g d → CoreArithmeticNs2422 g d := Sum.elim ![la, la']
    fun ga => if ∃ E, X.PolynomialRingsNs2092 e ga E then ga else la
  have hγ : ∀ c, ∃ E, X.PolynomialRingsNs2092 e (γ c) E := by
    intro c
    rcases c with k | ga
    · fin_cases k
      · exact ⟨_, h_step_hyp_40588⟩
      · exact ⟨_, h_step_hyp_23638⟩
    · by_cases hga : ∃ E, X.PolynomialRingsNs2092 e ga E
      · simp [γ, hga]
      · simpa [γ, hga] using (⟨_, h_step_hyp_40588⟩ : ∃ E, X.PolynomialRingsNs2092 e la E)
  let val_prod_le_lem : Fin (2 * (8 * g - 8) ^ 2 + 2) → X.F :=
    Fin.append (absDef_94 (2 * (8 * g - 8) ^ 2)
      (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) E₀))) ![0, 1]
  obtain ⟨r, first, h_eq_hyp_6100⟩ := inj_iff_lem_30 fun i j => val_prod_le_lem i = val_prod_le_lem j
  obtain ⟨hinj, core_arithmetic_eq_lem_7230⟩ := h_eq_hyp_6100 X.F val_prod_le_lem fun _ _ => Iff.rfl
  have norm_le_lem_480 : 2 ≤ r := by
    obtain ⟨k₀, hk₀⟩ := core_arithmetic_eq_lem_7230 (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := core_arithmetic_eq_lem_7230 (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun h_le_hyp_916 => by
      rw [h_le_hyp_916, hk₁] at hk₀
      simp [val_prod_le_lem] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  have hrN : r ≤ 2 * (8 * g - 8) ^ 2 + 2 := by
    simpa using Fintype.card_le_of_injective first hinj.of_comp
  have hg₀ : g ≤ G^[0] b := hgb
  have hd₀ : d ≤ G^[0] b := hd
  have hn : 8 * g - 8 ≤ G^[3] b := core_arithmetic_le_lem_3288 hG hg₀
  have hsq : 2 * (8 * g - 8) ^ 2 ≤ G^[5] b :=
    hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (x := 2) (i := 2) (by norm_num))
      (hG.artin_galois_le_of_nat_deg_lem hn (hG.combinatorics_graph_le_lem_30 (x := 2) (i := 1) (by norm_num)))
  have hN : 2 * (8 * g - 8) ^ 2 + 2 ≤ G^[6] b := hG.log_le_lem_14 hsq (hG.combinatorics_graph_le_lem_30 (x := 2) (i := 3) (by norm_num))
  have hΓ : Nat.card (Fin 2 ⊕ CoreArithmeticNs2422 g d) ≤ G^[9] b :=
    hG.card_le_lem_396 (hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_30 (x := 2) (i := 6) (by norm_num))) (card_le_lem_246 hG hg₀ hd₀)
  obtain ⟨CoreArithmeticStepNs2, _, wt, matrix_linear_lt_lem_62, sec, prop_fld_1860, inf, prop_fld_1358, β, basis, prop_fld_62, h_step_hyp_50636, h_eq_hyp_6626, h_supp_mem_hyp_54, hsize⟩ :=
    CardStruct140 hG (i := 9) hg (Fin 2 ⊕ CoreArithmeticNs2422 g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial
      (Nat.factorial_pos _) (hG.up hg₀ (by omega)) hΓ (hG.up (hrN.trans hN) (by omega))
      (hG.up (hG.core_arithmetic_le_lem_62 hsq) (by omega))
  let s : ArtinGaloisNs502 := ⟨⟨g, hg, Fin 2 ⊕ CoreArithmeticNs2422 g d, Sum.inl, CoreArithmeticStepNs2, wt, matrix_linear_lt_lem_62, sec, prop_fld_1860, inf, prop_fld_1358⟩, β, basis,
    prop_fld_62⟩
  have hsize' : s.CoreArithmeticNs3446 (jump^[6] G b) :=
    hsize.mono (hG.core_arithmetic_le_lem_5392 (k := 1) (hG.core_arithmetic_le_lem_386 (n := 39) (by norm_num) le_rfl) (by norm_num))
  obtain ⟨C, h_step_hyp_1884, h_mem_hyp_3354⟩ : ∃ C : ArtinGaloisNs1470 (s := s) γ X e,
      C.π = absDef_494 (2 * (8 * g - 8) ^ 2) (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) E₀)) ∧
        C.a = fun k => val_prod_le_lem (first (Fin.cast h_step_hyp_50636 k)) := by
    refine SchemesCurvesNs262.polynomial_rings_prop_lem_694 (s := s) γ hγ h_step_hyp_40588 h_step_hyp_23638 hC hS h_eq_hyp_6626 (h_step_hyp_50636 ▸ norm_le_lem_480)
      (hinj.comp (Fin.cast_injective h_step_hyp_50636)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := core_arithmetic_eq_lem_7230 (Fin.castAdd 2 i)
      refine ⟨Fin.cast h_step_hyp_50636.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := SchemesCurvesNs262.artin_galois_exists_of_prime_spectrum_lem hg hX he hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  have h_step_hyp_52800 : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size E₀ ≤ G^[5 + 30] b :=
    SchemesCurvesNs262.PolynomialRingsNs2092.matrix_linear_le_lem_862 hG hg (hG.up hg₀ (by omega)) (hG.up hd₀ (by omega)) (core_arithmetic_le_lem_6068 hG hg₀)
      he.toCoreArithmeticNs10 h_step_hyp_40588
  obtain ⟨hπ, zmodDef_48⟩ := core_arithmetic_le_lem_2956 (F := X.F) (J := J) hG (hG.up hn (by omega))
    (hG.up hsq (by omega)) h_step_hyp_52800
  let V : ArtinGaloisNs2982 s d Unit :=
    { measurableDef_6 := γ
      X := fun _ => X
      J := fun _ => J
      e := fun _ => e
      C := fun _ => C
      size_le := fun _ => matrix_eq_zero_lem_168
      admissible := fun _ => he
      matrix_linear_mem_of_mvpoly_poly_lem_218 := fun _ => artin_galois_mem_lem_1234 J _
      core_arithmetic_mem_lem_138 := fun _ => artin_galois_mem_lem_1234 J _ }
  have hV : V.CoreArithmeticNs3446 (jump^[6] G b) := by
    refine ⟨fun _ => ?_, fun _ k => ?_⟩
    · show (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size C.π ≤ _
      rw [h_step_hyp_1884]
      exact artin_galois_le_lem_114 hG hπ
    · show (coreArithmeticDef_1356 X.F J).size (C.a k) ≤ _
      rw [h_mem_hyp_3354]
      show (coreArithmeticDef_1356 X.F J).size (val_prod_le_lem (first (Fin.cast h_step_hyp_50636 k))) ≤ _
      generalize first (Fin.cast h_step_hyp_50636 k) = j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [val_prod_le_lem, Fin.append_left]
        exact artin_galois_le_lem_114 hG (zmodDef_48 i)
      · have h0 : (coreArithmeticDef_1356 X.F J).size (val_prod_le_lem (Fin.natAdd _ i)) ≤ G^[0] b := by
          fin_cases i
          · simp [val_prod_le_lem]
          · simp [val_prod_le_lem]
        exact hG.computable_le_lem_6 6 h0
  exact h s h_supp_mem_hyp_54 hsize' V hV rfl rfl

end Arithmetic2.CurveReduction
