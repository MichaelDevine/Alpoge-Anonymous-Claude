import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq
import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.MatrixLinear.MatrixLinearNs2618SuppCoeffEq
import Proofs.PolynomialRings.PolynomialRingsNs1078Sum536

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsNs2196
open Arithmetic2.MilnorWood.Genus

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_eq_zero_lem_260 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [MatrixLinearNs2618.coeff_eq_lem_162 hC (MatrixLinearNs2618.coeff_eq_lem_112 hC (by omega))]
  split_ifs with h
  · omega
  · rfl

private theorem polynomial_rings_prop_of_coeff_lem_2 {k : ℕ} {x y : R⸨X⸩} (hx : CoreArithmeticEchelonNs2 k x) (hy : ∀ n ≤ -(k : ℤ), y.coeff n = 0) :
    CoreArithmeticEchelonNs2 k (x + y) :=
  ⟨by rw [HahnSeries.coeff_add, hx.1, hy _ le_rfl, add_zero],
   fun n hn => by rw [HahnSeries.coeff_add, hx.2 n hn, hy n hn.le, add_zero]⟩

private theorem polynomial_rings_prop_lem_1792 {R' : Type} [CommRing R'] (ρ : R →+* R') {k : ℕ} {x : R⸨X⸩} (hx : CoreArithmeticEchelonNs2 k x) :
    CoreArithmeticEchelonNs2 k (x.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hx.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hx.2 n hn, map_zero]⟩

private theorem coprime_eq_lem_18 (g : ℕ) : (2 * g).Coprime (2 * g + 1) := by
  have := (Nat.coprime_mul_right_add_right (2 * g) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul] at this

private theorem coprime_eq_lem_42 (g : ℕ) : (4 * g + 2).Coprime (4 * g + 3) := by
  have := (Nat.coprime_mul_right_add_right (4 * g + 2) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul, show 4 * g + 2 + 1 = 4 * g + 3 by omega] at this

private theorem coprime_lt_lem_10 (k : ℕ) : k.Coprime (13 * k + 1) :=
  (Nat.coprime_mul_right_add_right k 1 13).2 (Nat.coprime_one_right _)

private theorem polynomial_rings_le_lem_324 (hg : 0 < g) : (2 * g - 1) * (2 * g + 1) = 4 * g ^ 2 - 1 := by
  have h1 : 1 ≤ 2 * g := by omega
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  zify [h1, h2]
  ring

private theorem polynomial_rings_le_lem_458 (hg : 0 < g) : 0 < 4 * g ^ 2 - 1 := by
  have : 4 ≤ 4 * g ^ 2 := by nlinarith
  omega

private theorem polynomial_rings_le_lem_1300 (hg : 0 < g) : (4 * g + 2 - 1) * (4 * g + 3) < 13 * (4 * g ^ 2 - 1) + 1 := by
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  have h3 : 4 * g + 2 - 1 = 4 * g + 1 := by omega
  rw [h3]
  zify [h2]
  nlinarith

private theorem polynomial_rings_dvd_lem_50 (hu : IsUnit (small g : R)) : IsUnit (((4 * g + 2 : ℕ)) : R) := by
  have hd : 4 * g + 2 ∣ small g := Nat.dvd_factorial (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hu

theorem polynomial_rings_prop_lem_1166 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {a : ℕ} (ha : 2 * g ≤ a) (b : Fin a → R) : CoreArithmeticEchelonNs2 a (C.polynomial_rings_eq_lem_74 b) := by
  unfold CoreArithmeticNs2430.polynomial_rings_eq_lem_74
  refine polynomial_rings_prop_of_coeff_lem_2 (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC ha) fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun h _ => by rw [HahnSeries.coeff_smul, coeff_eq_zero_lem_260 hC ha h.2 n hn, smul_zero]

theorem deriv_prop_of_mvpoly_poly_lem_8 (val_fld_3016 : WittMvpolyPolyStruct18) {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hg : 0 < g) {t : R}
    (ht : ((2 * g : ℕ) : R) * t = 1) (F₁ : MvPolynomial (Fin 2) R)
    (hF₁ : IsCoeffMvpolyPolyEqZeroPred (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁) :
    CoreArithmeticEchelonNs2 (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) := by
  obtain ⟨-, core_arithmetic_eq_lem_7230⟩ := val_fld_3016 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_eq_lem_18 g) (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC le_rfl) (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (by omega))
  have := (core_arithmetic_eq_lem_7230 F₁ hF₁).2.1 t ht
  rwa [polynomial_rings_le_lem_324 hg] at this

theorem deriv_eq_of_mvpoly_poly_lem_128 (val_fld_3016 : WittMvpolyPolyStruct18) {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hg : 0 < g)
    (hu : IsUnit (small g : R)) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (F₂ : MvPolynomial (Fin 2) R)
    (hF₂ : IsCoeffMvpolyPolyEqZeroPred (4 * g + 2) (4 * g + 3) (C.polynomial_rings_eq_lem_74 fun h => (b h : R)) (C.polynomial_rings_eq_lem_74 fun h => (b' h : R)) F₂)
    {y : R⸨X⸩} (hy : CoreArithmeticEchelonNs2 (4 * g ^ 2 - 1) y) :
    CoreArithmeticEchelonNs2 (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.polynomial_rings_eq_lem_74 fun h => (b h : R), C.polynomial_rings_eq_lem_74 fun h => (b' h : R)] (pderiv 1 F₂) +
      y * C.f (12 * (4 * g ^ 2 - 1) + 1)) := by
  obtain ⟨-, core_arithmetic_eq_lem_7230⟩ := val_fld_3016 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_eq_lem_42 g)
    (polynomial_rings_prop_lem_1166 hC (by omega) fun h => (b h : R)) (polynomial_rings_prop_lem_1166 hC (by omega) fun h => (b' h : R))
  have h4 := polynomial_rings_dvd_lem_50 hu
  have hm := (core_arithmetic_eq_lem_7230 F₂ hF₂).2.1 (↑h4.unit⁻¹ : R) h4.mul_val_inv
  set A := aeval ![C.polynomial_rings_eq_lem_74 fun h => (b h : R), C.polynomial_rings_eq_lem_74 fun h => (b' h : R)] (pderiv 1 F₂)
  have hlt := polynomial_rings_le_lem_1300 hg
  have hA : ∀ n ≤ -((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ), A.coeff n = 0 := by
    intro n hn
    have hA' : A = ((4 * g + 2 : ℕ) : R) • ((↑h4.unit⁻¹ : R) • A) := by rw [smul_smul, h4.mul_val_inv, one_smul]
    have hc : (((4 * g + 2 - 1) * (4 * g + 3) : ℕ) : ℤ) < ((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ) := by exact_mod_cast hlt
    rw [hA', HahnSeries.coeff_smul, hm.2 n (by omega), smul_zero]
  have hM : 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 := by
    have : 4 ≤ 4 * g ^ 2 := by nlinarith
    have : g ≤ g ^ 2 := by nlinarith
    omega
  have mvpoly_poly_tot_deg_le_lem_206 := MatrixLinearNs2618.core_arithmetic_prop_lem_2280 hy (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC hM)
  rw [show 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 by ring] at mvpoly_poly_tot_deg_le_lem_206
  rw [add_comm A]
  exact polynomial_rings_prop_of_coeff_lem_2 mvpoly_poly_tot_deg_le_lem_206 hA

theorem polynomial_rings_exists_lem_652 (val_fld_3016 : WittMvpolyPolyStruct18) {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) :
    ∃ d, C.IsMvpolyPolyDerivExistsPred28 t b b' d := by
  obtain ⟨⟨F₁, hF₁, -⟩, -⟩ := val_fld_3016 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_eq_lem_18 g) (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC le_rfl) (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (by omega))
  have hy := deriv_prop_of_mvpoly_poly_lem_8 val_fld_3016 hC hg ht F₁ hF₁
  obtain ⟨⟨F₂, hF₂, -⟩, -⟩ := val_fld_3016 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_eq_lem_42 g)
    (polynomial_rings_prop_lem_1166 hC (by omega) fun h => (b h : R)) (polynomial_rings_prop_lem_1166 hC (by omega) fun h => (b' h : R))
  have hw := deriv_eq_of_mvpoly_poly_lem_128 val_fld_3016 hC hg hu b b' F₂ hF₂ hy
  obtain ⟨⟨F₃, h_step_hyp_11274, -⟩, -⟩ := val_fld_3016 R _ _ _ _ (polynomial_rings_le_lem_458 hg) (by omega) (coprime_lt_lem_10 _) hy hw
  exact ⟨F₃.coeff 0, F₁, F₂, F₃, _, hF₁, hF₂, rfl, h_step_hyp_11274, rfl⟩

theorem polynomial_rings_eq_lem_2552 (val_fld_3016 : WittMvpolyPolyStruct18) {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d d' : R}
    (hd : C.IsMvpolyPolyDerivExistsPred28 t b b' d) (hd' : C.IsMvpolyPolyDerivExistsPred28 t b b' d') : d = d' := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  obtain ⟨F₁', F₂', F₃', y', h₁', h₂', rfl, h₃', rfl⟩ := hd'
  obtain ⟨h_step_hyp_4846, -⟩ := val_fld_3016 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_eq_lem_18 g) (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC le_rfl) (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (by omega))
  obtain rfl := h_step_hyp_4846.unique h₁' h₁
  obtain ⟨h_step_hyp_55144, -⟩ := val_fld_3016 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_eq_lem_42 g)
    (polynomial_rings_prop_lem_1166 hC (by omega) fun h => (b h : R)) (polynomial_rings_prop_lem_1166 hC (by omega) fun h => (b' h : R))
  obtain rfl := h_step_hyp_55144.unique h₂' h₂
  have hy := deriv_prop_of_mvpoly_poly_lem_8 val_fld_3016 hC hg ht F₁' h₁
  obtain ⟨h_step_hyp_44622, -⟩ := val_fld_3016 R _ _ _ _ (polynomial_rings_le_lem_458 hg) (by omega) (coprime_lt_lem_10 _) hy
    (deriv_eq_of_mvpoly_poly_lem_128 val_fld_3016 hC hg hu b b' F₂' h₂ hy)
  rw [h_step_hyp_44622.unique h₃ h₃']

theorem polynomial_rings_prop_lem_494 (val_fld_3016 : WittMvpolyPolyStruct18) {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R}
    (hd : C.IsMvpolyPolyDerivExistsPred28 t b b' d) {R' : Type} [CommRing R'] (ρ : R →+* R') : (C.map ρ).IsMvpolyPolyDerivExistsPred28 (ρ t) b b' (ρ d) := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  have hm₁ := MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (j := 2 * g) le_rfl
  have hm₂ := MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (j := 2 * g + 1) (by omega)
  have hb := polynomial_rings_prop_lem_1166 hC (show 2 * g ≤ 4 * g + 2 by omega) fun h => (b h : R)
  have hb' := polynomial_rings_prop_lem_1166 hC (show 2 * g ≤ 4 * g + 3 by omega) fun h => (b' h : R)
  obtain ⟨-, h_step_hyp_19728⟩ := val_fld_3016 R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) (coprime_eq_lem_18 g) hm₁ hm₂
  obtain ⟨-, h_step_hyp_38924⟩ := val_fld_3016 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_eq_lem_42 g) hb hb'
  have hy := deriv_prop_of_mvpoly_poly_lem_8 val_fld_3016 hC hg ht F₁ h₁
  have hw := deriv_eq_of_mvpoly_poly_lem_128 val_fld_3016 hC hg hu b b' F₂ h₂ hy
  obtain ⟨-, h_step_hyp_57116⟩ := val_fld_3016 R _ _ _ _ (polynomial_rings_le_lem_458 hg) (by omega) (coprime_lt_lem_10 _) hy hw
  have matrix_eq_lem_224 : ∀ {a : ℕ} (c : Fin a → ℕ), (C.map ρ).polynomial_rings_eq_lem_74 (fun h => (c h : R')) = (C.polynomial_rings_eq_lem_74 fun h => (c h : R)).map ρ := by
    intro a c
    rw [← BaseChange.matrix_linear_eq_lem_210]
    simp only [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, map_add, map_sum, BaseChange.matrix_linear_eq_lem_210, BaseChange.matrix_linear_eq_lem_216, map_natCast]
    rfl
  have hf : ∀ j, (C.map ρ).f j = (C.f j).map ρ := fun _ => rfl
  have h_step_hyp_48096 : ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) =
      (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)).map ρ := by
    rw [BaseChange.matrix_linear_eq_lem_216, PolynomialRingsNs1078.mvpoly_poly_eq_lem_1952, pderiv_map]
    rfl
  have h_eq_hyp_9176 : aeval ![(C.map ρ).polynomial_rings_eq_lem_74 fun h => (b h : R'), (C.map ρ).polynomial_rings_eq_lem_74 fun h => (b' h : R')] (pderiv 1 (map ρ F₂)) +
      ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) *
        (C.map ρ).f (12 * (4 * g ^ 2 - 1) + 1) =
      (aeval ![C.polynomial_rings_eq_lem_74 fun h => (b h : R), C.polynomial_rings_eq_lem_74 fun h => (b' h : R)] (pderiv 1 F₂) +
        t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)).map ρ := by
    rw [h_step_hyp_48096, matrix_eq_lem_224, matrix_eq_lem_224, hf]
    simp only [← BaseChange.matrix_linear_eq_lem_210, map_add, map_mul]
    congr 1
    rw [show ∀ (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩), BaseChange.matrixLinearDef_54 ρ (aeval ![y, z] P) =
      aeval ![y.map ρ, z.map ρ] (map ρ P) from fun P y z => PolynomialRingsNs1078.mvpoly_poly_eq_lem_1952 ρ P y z, pderiv_map]
    rfl
  refine ⟨map ρ F₁, map ρ F₂, map ρ F₃, _, ?_, ?_, rfl, ?_, (coeff_map ρ F₃ 0).symm⟩
  · exact (h_step_hyp_19728 F₁ h₁).1 R' ρ _ _ (polynomial_rings_prop_lem_1792 ρ hm₁) (polynomial_rings_prop_lem_1792 ρ hm₂) fun _ _ => ⟨rfl, rfl⟩
  · rw [matrix_eq_lem_224, matrix_eq_lem_224]
    exact (h_step_hyp_38924 F₂ h₂).1 R' ρ _ _ (polynomial_rings_prop_lem_1792 ρ hb) (polynomial_rings_prop_lem_1792 ρ hb') fun _ _ => ⟨rfl, rfl⟩
  · rw [h_eq_hyp_9176, h_step_hyp_48096]
    exact (h_step_hyp_57116 F₃ h₃).1 R' ρ _ _ (polynomial_rings_prop_lem_1792 ρ hy) (polynomial_rings_prop_lem_1792 ρ hw) fun _ _ => ⟨rfl, rfl⟩

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsNs2196
