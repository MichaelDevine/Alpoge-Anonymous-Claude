module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.MatrixLinear.AnalyticZeroFreeArtinGaloisMatrix
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumLe692

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem artin_galois_le_lem_270 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono fun o ho => h o ho

theorem convex_measure_le_lem_3920 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_union_le (μ := CoreArithmeticInjNs2) {o | A o} {o | B o}

theorem convex_measure_eq_lem_7358 {M N : ℕ} [NeZero M] [NeZero N] {E₁ : towerBound → ZMod M} {E₂ : towerBound → ZMod N}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) : MatrixLinearNs1134 E₂ :=
  PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hE

theorem sum_zmod_eq_lem_24 {M : ℕ} [NeZero M] {E₁ E₂ : towerBound → ZMod M} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {c₁ : ZMod M} (c₂ : ZMod M)
    (hc : IsUnit c₁) : MatrixLinearNs1134 fun o => c₁ * E₁ o + c₂ * E₂ o := by
  let f : ZMod M × ZMod M →+ ZMod M :=
    { toFun := fun p => c₁ * p.1 + c₂ * p.2
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨u, hu⟩ := hc
    refine ⟨(↑u⁻¹ * y, 0), ?_⟩
    show c₁ * (↑u⁻¹ * y) + c₂ * 0 = y
    rw [mul_zero, add_zero, ← hu, Units.mul_inv_cancel_left]
  exact hE.comp (convex_measure_prop_of_surj_lem_8 f hf)

theorem zmod_ne_lem_66 {M : ℕ} [NeZero M] {E₁ E₂ : towerBound → ZMod M} {V₁ V₂ W : towerBound → ℤ} (c₁ c₂ : ℤ) :
    card_abs_prod_le_lem (fun o => (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ matrixLinearDef_666 M W o) ≤
      card_abs_prod_le_lem (fun o => E₁ o ≠ matrixLinearDef_666 M V₁ o) + card_abs_prod_le_lem (fun o => E₂ o ≠ matrixLinearDef_666 M V₂ o) +
        card_abs_prod_le_lem (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) := by
  have h1 : ∀ o, (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ matrixLinearDef_666 M W o →
      (E₁ o ≠ matrixLinearDef_666 M V₁ o ∨ E₂ o ≠ matrixLinearDef_666 M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o := by
    intro o h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    apply h
    rw [h₁, h₂]
    simp only [matrixLinearDef_666, h₃]
    push_cast
    ring
  calc _ ≤ card_abs_prod_le_lem (fun o => (E₁ o ≠ matrixLinearDef_666 M V₁ o ∨ E₂ o ≠ matrixLinearDef_666 M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        artin_galois_le_lem_270 h1
    _ ≤ card_abs_prod_le_lem (fun o => E₁ o ≠ matrixLinearDef_666 M V₁ o ∨ E₂ o ≠ matrixLinearDef_666 M V₂ o) + card_abs_prod_le_lem (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        convex_measure_le_lem_3920 _ _
    _ ≤ _ := by linarith [convex_measure_le_lem_3920 (fun o => E₁ o ≠ matrixLinearDef_666 M V₁ o) (fun o => E₂ o ≠ matrixLinearDef_666 M V₂ o)]

theorem log_inj_ne_of_abs_lem (ω : ConvexMeasureNs10) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (h_le_hyp_1782 : 1 ≤ Hn)
    (h_step_hyp_12624 : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) {a : ℕ} (polynomial_rings_lt_lem_106 : 1 ≤ a) (matrix_linear_eq_lem_2406 : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hoff : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) :
    ω.ConvexMeasureNs2124 (((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / ω.Λ) fun P =>
      (Function.Injective fun v => ((ν v : ℤ) : PrimeZmodPrimeStruct P)) ∧ ((a : ℕ) : PrimeZmodPrimeStruct P) ≠ 0 ∧
        ∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : PrimeZmodPrimeStruct P) ≠ 0 := by
  classical
  set N : Finset ℤ := Finset.univ.image fun v => (a : ℤ) * ν v with hN
  have ha0 : (0 : ℤ) < a := by exact_mod_cast polynomial_rings_lt_lem_106
  have hinj : Function.Injective fun v => (a : ℤ) * ν v := fun v v' h => hν (mul_left_cancel₀ ha0.ne' h)
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h_mem_hyp_1580 : (a : ℝ) ≤ 2 := by exact_mod_cast matrix_linear_eq_lem_2406
  have h_le_hyp_3648 : (1 : ℝ) ≤ a := by exact_mod_cast polynomial_rings_lt_lem_106
  have h_le_hyp_5718 : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have h_le_hyp_4398 : ∀ x ∈ N, |(x : ℝ)| ≤ 3 * Hn := by
    intro x hx
    rw [hN, Finset.mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (h_step_hyp_12624 v).1
    have h2 := (h_step_hyp_12624 v).2
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsN : (a : ℤ) * wi + 1 ∉ N := by
    intro hs
    rw [hN, Finset.mem_image] at hs
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := hs
    apply hoff v
    linear_combination -core_arithmetic_eq_lem_15176
  have finrank_le_lem_260 : |(((a : ℤ) * wi + 1 : ℤ) : ℝ)| ≤ 3 * Hn := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hM := log_card_eq_of_abs_lem ω (N := N) (s := (a : ℤ) * wi + 1) (Hn := 3 * Hn) (by linarith) h_le_hyp_4398 hsN finrank_le_lem_260
  rw [hcard] at hM
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hM (by rw [show (2 : ℝ) * (3 * Hn) = 6 * Hn by ring]) ?_
  intro P hP hI
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 := ω.prop_fld_2172 P hP
  have hc : ∀ x y : ℤ, ((x : PrimeZmodPrimeStruct P) = (y : PrimeZmodPrimeStruct P)) ↔ ((x : ZMod (P : ℕ)) = (y : ZMod (P : ℕ))) := by
    intro x y
    rw [← map_intCast (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)) x,
      ← map_intCast (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)) y]
    exact (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective.eq_iff
  have hmem : ∀ v, (a : ℤ) * ν v ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    intro v
    rw [Finset.coe_insert]
    exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)))
  have h_mem_hyp_3808 : (a : ℤ) * wi + 1 ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    rw [Finset.coe_insert]
    exact Set.mem_insert _ _
  refine ⟨fun v v' h => ?_, fun h0 => ?_, fun v h0 => ?_⟩
  · have h1 := (hc _ _).1 h
    apply hinj
    apply hI (hmem v) (hmem v')
    show (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v' : ℤ) : ZMod (P : ℕ))
    push_cast
    rw [h1]
  · have h1 : ((a : ℕ) : ZMod (P : ℕ)) = 0 := by
      apply (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective
      rw [map_natCast, h0, map_zero]
    have h2 := (CharP.cast_eq_zero_iff (ZMod (P : ℕ)) (P : ℕ) a).1 h1
    have := Nat.le_of_dvd (by omega) h2
    omega
  · have h1 := (hc _ 0).1 (by rw [h0]; simp)
    apply hsN
    have h2 := hI h_mem_hyp_3808 (hmem v) (by
      show (((a : ℤ) * wi + 1 : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ))
      push_cast at h1 ⊢
      linear_combination h1)
    rw [h2]
    exact Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508
