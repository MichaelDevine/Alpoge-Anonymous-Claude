import Proofs.CoreArithmetic.SmoothCurvePolyFinrankProd
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct470

noncomputable section
namespace Arithmetic2.SmoothCurve
open Module NumberField

theorem CoreArithmeticStruct82 {N : ℕ} (c : Fin N → ℝ) : ∃ b, ∀ i, c i ≤ b :=
  (Set.finite_range c).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

theorem core_arithmetic_eq_lem_25440 (all : CompleteVarieties) (cmp : IsCoreArithmeticExistsPred12) (split : SchemesCurvesStruct204) : IsAbsIffPred36 := by
  classical
  intro γ n hn hyp
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose! i w hw using hΦ
  have deg : ∀ (Ψ : CoreArithmeticStruct470) (F : Type) [Field F] [NumberField F] (P : Pair F) v,
      Ψ.IsAbelianHeightsPropPred18 Ψ.s Ψ.r Ψ.k (n - 1) P v → P.degree_2 = n - 1 := by
    rintro Ψ F _ _ P v ⟨E, _, _, _, σ, -⟩
    exact ((split F P E).1 _ σ).symm
  have main : IsAbsExistsPred194 γ n (fun F _ _ P => w F P) := fun Ψ => by
    choose c hc using fun j => cmp (Φ j) Ψ γ (n - 1) (by omega)
    choose c' hc' using fun j => cmp Ψ (Φ j) γ (n - 1) (by omega)
    obtain ⟨b, hb⟩ := CoreArithmeticStruct82 c
    obtain ⟨b', hb'⟩ := CoreArithmeticStruct82 c'
    refine ⟨max b b', fun F _ _ P v gen core_arithmetic_eq_lem_15176 => ?_⟩
    have e := deg Ψ F P v core_arithmetic_eq_lem_15176
    have h₁ := hc _ F P _ v gen (hw F P gen e) core_arithmetic_eq_lem_15176
    have h₂ := hc' _ F P v _ gen core_arithmetic_eq_lem_15176 (hw F P gen e)
    exact abs_le.2 ⟨by linarith [hb' (i F P gen e), le_max_right b b'],
      by linarith [hb (i F P gen e), le_max_left b b']⟩
  refine ⟨_, main, fun h' => ⟨fun H => ?_, fun ⟨c, hc⟩ Ψ => ?_⟩⟩
  · choose c hc using fun j => H (Φ j)
    obtain ⟨b, hb⟩ := CoreArithmeticStruct82 c
    exact ⟨b, fun F _ _ P gen e => (hc _ F P _ gen (hw F P gen e)).trans (hb _)⟩
  · obtain ⟨c', hc'⟩ := main Ψ
    exact ⟨c + c', fun F _ _ P v gen core_arithmetic_eq_lem_15176 => (abs_sub_le _ _ _).trans
      (add_le_add (hc F P gen (deg Ψ F P v core_arithmetic_eq_lem_15176)) (hc' F P v gen core_arithmetic_eq_lem_15176))⟩

theorem core_arithmetic_prop_lem_3378 {G : ℕ → ℕ} (all : CompleteVarieties) (abelian_heights_prop_of_ideal_prime_lem_4 : IsCoreArithmeticLePred448) (matrix_linear_eq_lem_10600 : DiscMordell G) :
    SharpMordellAllWith G := by
  intro γ n hn hyp h H
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose c hc using fun j => H (Φ j)
  choose c' hc' using fun j => abelian_heights_prop_of_ideal_prime_lem_4 γ (n - 1) (by omega) (Φ j).toAbelianHeightsNs544 _ _ _ _ _ (Φ j).core_arithmetic_eq_lem_17060 (Φ j).pos
    (Φ j).presentation
  obtain ⟨b, hb⟩ := CoreArithmeticStruct82 c
  obtain ⟨b', hb'⟩ := CoreArithmeticStruct82 c'
  refine ⟨b + b', fun s F _ _ deg le P gen e => ?_⟩
  obtain ⟨j, w, hw⟩ := hΦ F P gen e
  have h₁ := (abs_le.1 (hc j F P w gen hw)).2
  have h₂ := hc' j F P w gen hw _ (matrix_linear_eq_lem_10600 s F P deg (by omega))
  linarith [hb j, hb' j]

theorem Pair.log_le_lem_288 {F : Type} [Field F] [NumberField F] (P : Pair F) : 0 ≤ P.conductor_2 := by
  refine div_nonneg (add_nonneg (finsum_nonneg fun l => finsum_nonneg fun _ => Real.log_natCast_nonneg _) ?_)
    (Nat.cast_nonneg _)
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem core_arithmetic_eq_lem_20188 {G : ℕ → ℕ} (H : SharpMordellAllWith G) : IsFinrankExistsPred12 := by
  intro γ n r hn _ hyp ε hε h hh
  obtain ⟨c, hc⟩ := H γ n hn hyp h hh
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨G (t + r + γ + n) + c, fun F _ _ deg P gen e => ?_⟩
  have h₁ := hc (t + r + γ + n) F (by omega) (by omega) P gen e
  have h₂ : 1 / (((t + r + γ + n : ℕ) : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
    gcongr
    omega
  nlinarith [P.log_le_lem_288]

theorem core_arithmetic_eq_lem_21346 (cmp : IsCoreArithmeticExistsPred12) (split : SchemesCurvesStruct204) : IsCoreArithmeticLePred256 := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, core_arithmetic_eq_lem_17060, -, pos, val_exists_of_deriv_coeff_lem, all⟩ Ψ
  obtain ⟨c₁, h₁⟩ := cmp ⟨Φ, ν, ν', s, r, k, core_arithmetic_eq_lem_17060, pos, val_exists_of_deriv_coeff_lem⟩ Ψ γ (n - 1) (by omega)
  obtain ⟨c₂, h₂⟩ := cmp Ψ ⟨Φ, ν, ν', s, r, k, core_arithmetic_eq_lem_17060, pos, val_exists_of_deriv_coeff_lem⟩ γ (n - 1) (by omega)
  refine ⟨c + max c₁ c₂, fun F _ _ P v gen core_arithmetic_eq_lem_15176 => ?_⟩
  have e : P.degree_2 = n - 1 := by
    obtain ⟨E, _, _, _, σ, -⟩ := core_arithmetic_eq_lem_15176
    exact ((split F P E).1 _ σ).symm
  obtain ⟨w, hw, sum_ne_zero_of_abs_lem⟩ := all F P gen e
  have := abs_le.1 sum_ne_zero_of_abs_lem
  exact abs_le.2 ⟨by linarith [h₂ F P v w gen core_arithmetic_eq_lem_15176 hw, le_max_right c₁ c₂],
    by linarith [h₁ F P w v gen hw core_arithmetic_eq_lem_15176, le_max_left c₁ c₂]⟩

end Arithmetic2.SmoothCurve
