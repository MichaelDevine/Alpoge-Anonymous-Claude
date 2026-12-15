import Proofs.PolynomialRings.OverWittSubspaceGen
import Proofs.MatrixLinear.ConstantTupleChainMatrixLinearEq
import Proofs.CoreArithmetic.ConstantTupleAbsLe1012

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
variable [PolynomialRingsNs10]

namespace MatrixLinearNs2186
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem matrix_linear_prop_of_mvpoly_poly_lem_284 [Fintype ι] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (i : Fin s)
    (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s) (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n F) = ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) z F := by
  unfold IsCoreArithmeticEqPred10 ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [mvpolyPolyDef_328, ArtinGaloisNs1088.convexMeasureDef_12, IsAbsMvpolyPolyLePred4, primeDef_138, absDef_140]

theorem matrix_linear_mem_of_mvpoly_poly_lem_18 [Fintype ι] [Fintype κ] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ IsAbsLePred118 κ i, mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | detDef_26 | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [IsAbsLePred118, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [IsAbsMvpolyPolyLePred4, hl, le_trans hl hij]
    · rfl
  simp only [mvpolyPolyDef_328, ArtinGaloisNs1088.convexMeasureDef_12, key]

theorem mvpoly_poly_le_lem_124 (k : ℕ) : (0 : ℝ) < PolynomialRingsNs10.sz k := by exact_mod_cast (show 0 < PolynomialRingsNs10.sz k by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)

end MatrixLinearNs2186

open MatrixLinearNs2186 in
theorem matrix_linear_eq_lem_11556 : MatrixLinearNs2186 := by
  intro h1 h_step_hyp_19634 hloc h2 h_eq_hyp_32 h_step_hyp_48100 ι κ _ _ n s k hι hκ core_arithmetic_le_lem_1142 hnk h_step_hyp_54720 p _ z ρ pl g τ γ x N dp dq hρ hp hN prop_fld_854
    core_arithmetic_prop_of_abs_lem_6 val_fld_2332 h_mem_hyp_1694 h_eq_hyp_5914 F hF
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨i, hi, G, hG, h_ne_zero_hyp_1506⟩ := matrix_linear_eq_of_prime_abs_lem p _ τ γ _ z s F hF coeff_ne_zero_of_val_lem
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := h_step_hyp_54720.le
  have hθ := h_step_hyp_54720.pos
  have h_eq_hyp_5494 := h_step_hyp_54720.count
  have h_eq_hyp_4828 := core_arithmetic_le_lem_1822 k s hk hsk
  have h_le_hyp_6952 : (4 * k ^ 2 + 2 * k + 1) * k ≤ PolynomialRingsNs10.sz k := by
    have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have h_le_hyp_1950 : 0 < N := lt_of_lt_of_le (mvpoly_poly_le_lem_124 k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have h_le_hyp_14560 : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set artinGaloisDef_864 := mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl with hyv
  have h_eq_hyp_8068 := h_eq_hyp_32 ι κ n s k hι hκ core_arithmetic_le_lem_1142 hnk h_step_hyp_54720 p z ρ pl g τ γ x N h_eq_hyp_5914 (fun c => (hρ c).1) hp hN prop_fld_854
    i' (fun _ => G) (fun _ => hG)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s) (artinGaloisDef_864 (.inr (.inl L)))
      (∏ _a : Fin (polynomialRingsDef_1172 k s (i' + 1) N), IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, matrix_linear_prop_of_mvpoly_poly_lem_284 z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_ne_zero_hyp_1506
  have hE := h_step_hyp_19634 p (absDef_140 ι κ Unit n s) N artinGaloisDef_864 (.inr (.inl L)) (artinGaloisDef_1422 k s) (polynomialRingsDef_194 κ n x i')
    (∏ _a : Fin (polynomialRingsDef_1172 k s (i' + 1) N), IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n G) matrix_linear_eq_of_mvpoly_poly_lem_12 hθ
    (fun R hR => h_eq_hyp_8068 R
      (matrix_linear_mem_of_prime_lem_30 p _ (IsAbsLePred118 (ι := ι) (φ := Unit) κ i') h_le_hyp_1950.le (matrix_linear_le_lem_734 hθ _) hR).1
      (matrix_linear_mem_of_prime_lem_30 p _ (IsAbsLePred118 (ι := ι) (φ := Unit) κ i') h_le_hyp_1950.le (matrix_linear_le_lem_152 k s _) hR).2)
  have hL : (ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t (.inr (.inl L)) Finset.univ (artinGaloisDef_1422 k s)) :
      ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ Unit s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)))) = MatrixLinearNs2734 κ n L := by
    simp only [MatrixLinearNs2734, L, abs_eq_lem_234 hs]
  rw [hL] at hE
  have h_eq_hyp_2366 := h_step_hyp_48100 h1 hloc h2 ι κ n s k hι hκ core_arithmetic_le_lem_1142 hnk h_step_hyp_54720 p z ρ pl x N dp dq hρ hp hN prop_fld_854
    core_arithmetic_prop_of_abs_lem_6 val_fld_2332 h_mem_hyp_1694 i'
  have h_eq_hyp_822 : submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N artinGaloisDef_864 (MatrixLinearNs2734 κ n i') ≤ submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N artinGaloisDef_864 (MatrixLinearNs2734 κ n L) := by
    have hsub : IsAbsLePred118 (ι := ι) (φ := Unit) κ i' ⊆ IsAbsLePred118 (ι := ι) (φ := Unit) κ L := by
      rw [show IsAbsLePred118 (ι := ι) (φ := Unit) κ L = Finset.univ from abs_eq_lem_234 hs]; exact Finset.subset_univ _
    have hc := hloc p (absDef_140 ι κ Unit n s) (artinGaloisDef_864 (.inr (.inl i'))) (artinGaloisDef_864 (.inr (.inl L)))
      (IsAbsLePred118 (ι := ι) (φ := Unit) κ i') (IsAbsLePred118 (ι := ι) (φ := Unit) κ L) (artinGaloisDef_1422 k s * N)
      (fun l hl j _ => by rw [hyv, matrix_linear_mem_of_mvpoly_poly_lem_18 z ρ pl i' L h_le_hyp_14560 l hl]) hsub
    exact Submodule.comap_mono hc
  have val_fld_5610 := h1 p (absDef_140 ι κ Unit n s) N artinGaloisDef_864 (MatrixLinearNs2734 κ n L) (MatrixLinearNs2734 κ n i') (polynomialRingsDef_194 κ n x i')
  have witt_subspace_eq_zero_lem_174 := val_fld_5610.2.2.2.2.1 h_eq_hyp_822
  have h_eq_hyp_6180 := val_fld_5610.2.2.2.2.2.1
  have hcard := card_le_lem_1220 (ι := ι) (κ := κ) (φ := Unit) hι hκ (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (ConvexMeasureNs106 (absDef_140 ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h_le_hyp_6952)).trans hN
  have hR := finrank_card_le_lem_20 (p := p) (dep := absDef_140 ι κ Unit n s) (K := MatrixLinearNs370.AlgClosureLoc6 p) hθ h_le_hyp_1950 hb
  have hD := finrank_lt_of_prime_lem p (absDef_140 ι κ Unit n s) h_le_hyp_1950
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (artinGaloisDef_1422 k s / 2) ^ Fintype.card (ConvexMeasureNs106 (absDef_140 ι κ Unit n s)) ≤
      (Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (IsSubmoduleAbsLtPred2 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (artinGaloisDef_1422 k s * N)) : ℝ) /
        Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have h_step_hyp_18696 : polynomialRingsDef_984 k s (i' : ℕ) / (PolynomialRingsNs10.sz k : ℝ) ≤ polynomialRingsDef_984 k s s / (PolynomialRingsNs10.sz k : ℝ) :=
    div_le_div_of_nonneg_right (matrix_linear_le_lem_96 (by simp only [i']; omega)) (mvpoly_poly_le_lem_124 k).le
  linarith

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
