import Proofs.ConvexMeasure.ConstantFamilyPrimeZmodLe

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConstantFamily
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.G
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs WittSubspaceNs304 CoreArithmeticNs3364 finrankSubmoduleDef_6)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (ArtinGaloisNs2300 ConvexMeasureNs860 ConvexMeasureNs1122 TensorLiouvilleNs16 PrimeStruct artinGaloisDef_1574 InjSurjStruct polynomial_rings_prop_of_mvpoly_poly_lem_412 convex_measure_eventually_lem_60 convex_measure_nonempty_of_prime_lem absDef_456)

theorem convex_measure_le_of_abs_lem_10 {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ}
  {E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)} (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) {P : ConvexMeasureNs1122}

theorem convex_measure_exists_lem_540 (ok : P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) κ) (h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D), Nonempty (PrimeStruct p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.convex_measure_eventually_lem_110 hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (convex_measure_eventually_lem_60 d.polynomial_rings_eq_lem_2166 ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.matrix_linear_mem_of_mvpoly_poly_lem_134)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.abelian_heights_eq_lem_1160 ▸ hΔ)
  exact ⟨D, m, convex_measure_nonempty_of_prime_lem (dep := dep) m.a.rep (fun I β => m.core_arithmetic_prop_lem_2 h_eq_hyp_4572 I β) (by linarith [ok.prop_fld_1190])⟩

variable (ok : P.ConvexMeasureSitesNs2 (artinGaloisDef_1574 dep) κ) (h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : TensorLiouvilleNs16 d.polynomial_rings_eq_lem_2166 P D}
  (h : PrimeStruct p (dep := dep) m.a.T D P.N)

theorem zmod_eq_lem_646 (hB : PrimeZmodStruct) (h_lin_indep_not_hyp : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : CoreArithmeticNs3364} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : CoreArithmeticNs2806 ι V) (ha : a.ConvexMeasureSitesNs2 k) :
    (Arithmetic2.G.IsZmodLePred14 d ok h_eq_hyp_4572 h).Pair ((CoreArithmeticNs3364.S dep s (absDef_576 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (primeZmodDef_38 ζ E σ))
      (Arithmetic2.submoduleAbsDef_8 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (h_lin_indep_not_hyp l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.card_eq_of_zmod_lem_24 d ⟨⟨(l, 0), (h_lin_indep_not_hyp l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change MatrixLinearNs1650.WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem p dep _ P.N _ = MatrixLinearNs1650.WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem p dep _ P.N _
    rw [hB.zmod_eq_lem_72 (n := n) (fun l => (h_lin_indep_not_hyp l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (h_lin_indep_not_hyp l).1⟩, hl⟩, hB.convex_measure_prop_lem_432 d ⟨⟨(l, 0), (h_lin_indep_not_hyp l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime

theorem convex_measure_eq_lem_5806 : IsConvexMeasureExistsPred92 := by
  intro hB ι _ _ dep n k coeff_ne_zero_of_val_lem h_lin_indep_not_hyp h_step_hyp_41638 C ε hε hC h_step_hyp_26392 prop_fld_734 h_step_hyp_20680 h_step_hyp_53510 A ρ v₀ σ₀ hA core_arithmetic_eq_lem_15176 par
  have hne' : Nonempty (WittSubspaceNs122 dep) := ⟨⟨(coeff_ne_zero_of_val_lem.some, 0), (h_lin_indep_not_hyp coeff_ne_zero_of_val_lem.some).1⟩⟩
  set b : ℝ := (Fintype.card (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) with hb
  have h_step_hyp_43146 : 100 * (b + 1) * ε ≤ 1 := h_step_hyp_20680
  intro p _ _ W ζ σ E V y ex deriv_norm_eventually_lem hσ hp
  obtain ⟨P, MatrixLinearNs922, CoreArithmeticStruct18, MatrixLinearNs816, h_step_hyp_53124, ok, convex_measure_eq_lem_7024⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := convex_measure_le_of_abs_lem_10 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have h_step_hyp_23924 : P.Δ = ε * P.N := h_step_hyp_53124 ▸ ok.abelian_heights_eq_lem_1160
  have h_eq_hyp_4572 : P.R + P.Δ + 3 ≤ p := by
    rw [MatrixLinearNs816, h_step_hyp_23924, CoreArithmeticStruct18, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) := ex
  have lt : ∀ β : MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep, artinGaloisDef_1574 dep β < n := fun β => lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2
  obtain ⟨matrixLinearDef_486⟩ := ex'.blocks (artinGaloisDef_1574 dep) E lt deriv_norm_eventually_lem
  let d : ArtinGaloisNs2300 ζ (σ ^ 2) (artinGaloisDef_1574 dep) E := ⟨ex', lt, deriv_norm_eventually_lem, matrixLinearDef_486⟩
  obtain ⟨D, m, ⟨h⟩⟩ := convex_measure_exists_lem_540 d ok h_eq_hyp_4572 hp2
  let S := Arithmetic2.G.IsZmodLePred14 d ok h_eq_hyp_4572 h
  have convexMeasureDef_642 : zmodDef_352 ⟨A, ε, hA, hε⟩ ζ E σ = S.X.convexMeasureDef_642 S.P :=
    congrArg₂ ConvexMeasureNs2062.rel (hB.zmod_eq_lem_286 d hne' MatrixLinearNs922) (hB.measurable_abs_zmod_exists_lem d hne' MatrixLinearNs922 CoreArithmeticStruct18 h_step_hyp_23924)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have sum_ne_zero_of_abs_lem := (abs_le.1 S.card_abs_le_lem_52).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_step_hyp_53124]; nlinarith
    have pos : 0 ≤ P.r * volume.real (MatrixLinearNs1650.ConvexMeasureNs1770.primeDef_218 (MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep) P.N) := core_arithmetic_eq_lem_15176.le.trans convex_measure_eq_lem_7024
    rw [convexMeasureDef_642]
    change -(10 * b * P.ε * (P.r * volume.real (MatrixLinearNs1650.ConvexMeasureNs1770.primeDef_218 _ P.N))) ≤
      S.X.convexMeasureDef_642 S.P - P.r * volume.real (MatrixLinearNs1650.ConvexMeasureNs1770.primeDef_218 _ P.N) at sum_ne_zero_of_abs_lem
    nlinarith
  · have pr := zmod_eq_lem_646 d ok h_eq_hyp_4572 h hB h_lin_indep_not_hyp (s := ⟨A, ε, hA, hε⟩) MatrixLinearNs922 CoreArithmeticStruct18 h_step_hyp_23924 (k := k) y
    have key := h_step_hyp_26392 S ((le_of_eq h_step_hyp_53124).trans prop_fld_734) (CoreArithmeticNs2806 ι V)
      (fun a => (CoreArithmeticNs3364.S dep ⟨A, ε, hA, hε⟩ (absDef_576 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (primeZmodDef_38 ζ E σ))
      (Arithmetic2.submoduleAbsDef_8 p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have h_step_hyp_4388 : CoreArithmeticNs3364.N ⟨A, ε, hA, hε⟩ * σ = P.N := CoreArithmeticStruct18.symm
    simp only [zmodDef_250, MatrixLinearNs1650.ArtinGaloisJoinNs.matrix_linear_eq_lem_13820]
    rw [h_step_hyp_4388, convexMeasureDef_642]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.convex_measure_lt_lem_122.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [h_step_hyp_53124]
    have hw' : ((absDef_456 x : ℝ) + absDef_456 x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans h_step_hyp_53510

end Arithmetic2.E.ConstantFamily
