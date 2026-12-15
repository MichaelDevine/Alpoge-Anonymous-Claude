module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

namespace ConvexMeasureNs2204

open Classical in
theorem convex_measure_le_of_card_lem_10 {Ω : Type} [Fintype Ω] {E : towerBound → Ω} (hE : MatrixLinearNs1134 E) (P : Ω → Prop) {τ : ℝ} (h_step_hyp_15398 : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Ω) : card_abs_prod_le_lem (fun o => P (E o)) ≤ τ := by
  classical
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hE P, ComplexAnalyticNs196.card_abs_prod_le_lem]
  by_cases hc : (Fintype.card Ω : ℝ) = 0
  · rw [hc, div_zero]
    exact h_step_hyp_15398
  · rw [div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc))]
    convert h using 3

theorem core_arithmetic_eq_of_surj_lem_8 {Ω T : Type} [Fintype Ω] [Fintype T] {E : towerBound → Ω} (hE : MatrixLinearNs1134 E) {f : Ω → T}
    (hf : Function.Bijective f) : MatrixLinearNs1134 fun o => f (E o) :=
  MatrixLinearNs1134.comp hE (convex_measure_eq_lem_4216 (Equiv.ofBijective f hf))

theorem convex_measure_eq_lem_178 {Ω : Type} {Z : towerBound → Ω} {x y : w.A.M.F} (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) : ConvexMeasureConeNs2 Z (x ⊞₂ y) := by
  intro g hg
  rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]

theorem convex_measure_eq_lem_1594 {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {Z : towerBound → Ω} {Z' : towerBound → Ω'} (h_step_hyp_33202 : Indep Z Z') {x y y' : w.A.M.F}
    (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y') :
    x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  have hN := convex_measure_mem_lem_406 w.A.prod hx0
  have h0 : ConvexMeasureConeNs14 (0 : w.A.M.F) := convex_measure_mem_lem_406 w.A.prod FilteredRingGrading.convex_measure_eq_zero_lem_854
  have hN' : ConvexMeasureConeNs14 (x ⊞₂ 0) := by rw [convex_measure_eq_lem_2852]; exact hN
  have h := (convex_measure_eq_lem_7626 h_step_hyp_33202 hN h0 hN' hx (convex_measure_eq_lem_4236 Z) hy hy').2.2
  rw [convex_measure_eq_lem_2438, convex_measure_eq_lem_2852] at h
  exact h.symm

theorem bij_prop_of_inj_card_lem {Ω T : Type} [Fintype Ω] [Fintype T] {f : Ω → T} (hf : Function.Injective f)
    (hc : Fintype.card Ω = Fintype.card T) : Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩

theorem convex_measure_eq_lem_6298 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : towerBound → Γ} {X : towerBound → Δ}
    (h : MatrixLinearNs1134 fun o => (A o, X o)) : MatrixLinearNs1134 A :=
  (convex_measure_iff_lem_102.1 h).1

theorem convex_measure_eq_of_bij_lem_10 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : towerBound → Γ} {X : towerBound → Δ}
    (h : MatrixLinearNs1134 fun o => (A o, X o)) : MatrixLinearNs1134 fun o => act (A o) (X o) := by
  have hu := core_arithmetic_eq_of_surj_lem_8 (f := fun p : Γ × Δ => (act p.1 p.2, p.2)) h (bij_prop_of_inj_card_lem (by
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩) rfl)
  exact convex_measure_eq_lem_6298 hu

end ConvexMeasureNs2204

variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]

open Classical in
theorem convex_measure_prop_of_bij_card_lem_4 {act act' : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ S Λ e τ : ℝ} (h : Le act ξ y δ)
    (h_step_hyp_40870 : ∀ d, Function.Bijective fun a => act' a d) (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hM : TensorLiouvilleNs16 ξ S Λ e) : Le act' ξ y (δ + e + Λ * artinGaloisDef_72 τ S) := by
  refine ⟨h_step_hyp_40870, fun A X h_log_hyp_334 => ?_⟩
  have hU := ConvexMeasureNs2204.convex_measure_eq_of_bij_lem_10 h.1 h_log_hyp_334
  have hU' := ConvexMeasureNs2204.convex_measure_eq_of_bij_lem_10 h_step_hyp_40870 h_log_hyp_334
  have hpr : card_abs_prod_le_lem (fun o => act (A o) (X o) ≠ act' (A o) (X o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      exact hτ
    have hp : card_abs_prod_le_lem (fun o => act' (A o) (X o) ≠ act (A o) (X o)) ≤ τ :=
      ConvexMeasureNs2204.convex_measure_le_of_card_lem_10 h_log_hyp_334 (fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2) h_step_hyp_15398 (by convert hc)
    exact le_trans (le_of_eq (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => ne_comm)) hp
  have hm := hM _ _ hU hU' τ h_step_hyp_15398 hτ₁ hpr
  have h1 := h.2 A X h_log_hyp_334
  have h2 := convex_measure_eq_lem_7224 (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act' (A o) (X o)) (y.Y X)
  rw [dist_self, add_zero] at h2
  calc _ ≤ dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (ξ.Y (fun o => act' (A o) (X o)) ⊞₂ y.Y X) :=
        dist_triangle _ _ _
    _ ≤ δ + e + Λ * artinGaloisDef_72 τ S := by linarith

open Classical in
theorem convex_measure_prop_of_bij_card_lem_2 [Nonempty Δ] {act : Γ → Δ → Γ} {combinatoricsGraphDef_586 : Δ → Θ → Δ} {h_step_hyp_41292 : Γ → Θ → Γ} {ξ : ConvexMeasureNs1988 w Γ}
    {η : ConvexMeasureNs1988 w Δ} {y : ConvexMeasureNs1988 w Θ} {α β S Λ e τ : ℝ} (h₁ : Le act ξ η α) (h₂ : Le combinatoricsGraphDef_586 η y β)
    (h_step_hyp_18700 : ∀ c, Function.Bijective fun a => h_step_hyp_41292 a c) (h_step_hyp_15398 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (h_step_hyp_41292 p.1 p.2.2) p.2.1 ≠ act p.1 (combinatoricsGraphDef_586 p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ * Fintype.card Θ))
    (hM : TensorLiouvilleNs16 ξ S Λ e) : Le h_step_hyp_41292 ξ y (2 * α + 2 * β + e + Λ * artinGaloisDef_72 τ S) := by
  refine ⟨h_step_hyp_18700, fun A X h_log_hyp_334 => ?_⟩
  obtain ⟨D, hD, h_le_hyp_12454⟩ := sum_eq_zero_of_submodule_card_lem Δ h_log_hyp_334.1
  have hB0 : MatrixLinearNs1134 fun o => (D o, (A o, X o)) := convex_measure_iff_lem_102.2 ⟨hD, h_log_hyp_334, h_le_hyp_12454⟩
  have hcard : Fintype.card (Δ × Γ × Θ) = Fintype.card (Γ × Δ × Θ) := by
    simp only [Fintype.card_prod]; ring
  have h_card_le_hyp_198 : Fintype.card (Δ × Γ × Θ) = Fintype.card ((Γ × Δ) × Θ) := by
    simp only [Fintype.card_prod]; ring
  have i₁ := fun d => (h₁.1 d).1
  have i₂ := fun c => (h₂.1 c).1
  have i₃ := fun c => (h_step_hyp_18700 c).1
  have u₀ : MatrixLinearNs1134 fun o => (A o, (D o, X o)) :=
    ConvexMeasureNs2204.core_arithmetic_eq_of_surj_lem_8 (f := fun p : Δ × Γ × Θ => (p.2.1, (p.1, p.2.2))) hB0
      (ConvexMeasureNs2204.bij_prop_of_inj_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        exact ⟨hh.2.1, hh.1, hh.2.2⟩) hcard)
  have u₁ : MatrixLinearNs1134 fun o => ((A o, combinatoricsGraphDef_586 (D o) (X o)), X o) :=
    ConvexMeasureNs2204.core_arithmetic_eq_of_surj_lem_8 (f := fun p : Δ × Γ × Θ => ((p.2.1, combinatoricsGraphDef_586 p.1 p.2.2), p.2.2)) hB0
      (ConvexMeasureNs2204.bij_prop_of_inj_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨ha, hd⟩, hc⟩ := hh
        subst hc
        exact ⟨i₂ c hd, ha, rfl⟩) h_card_le_hyp_198)
  have tensorLiouvilleDef_56 : MatrixLinearNs1134 fun o => (act (A o) (combinatoricsGraphDef_586 (D o) (X o)), (combinatoricsGraphDef_586 (D o) (X o), X o)) :=
    ConvexMeasureNs2204.core_arithmetic_eq_of_surj_lem_8 (f := fun p : Δ × Γ × Θ => (act p.2.1 (combinatoricsGraphDef_586 p.1 p.2.2), (combinatoricsGraphDef_586 p.1 p.2.2, p.2.2))) hB0
      (ConvexMeasureNs2204.bij_prop_of_inj_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc
        rw [hd] at hb
        exact ⟨i₂ c hd, i₁ _ hb, rfl⟩) hcard)
  have u₃ : MatrixLinearNs1134 fun o => (act (h_step_hyp_41292 (A o) (X o)) (D o), (D o, X o)) :=
    ConvexMeasureNs2204.core_arithmetic_eq_of_surj_lem_8 (f := fun p : Δ × Γ × Θ => (act (h_step_hyp_41292 p.2.1 p.2.2) p.1, (p.1, p.2.2))) hB0
      (ConvexMeasureNs2204.bij_prop_of_inj_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c (i₁ d hb), rfl⟩) hcard)
  have u₄ : MatrixLinearNs1134 fun o => (h_step_hyp_41292 (A o) (X o), (D o, X o)) :=
    ConvexMeasureNs2204.core_arithmetic_eq_of_surj_lem_8 (f := fun p : Δ × Γ × Θ => (h_step_hyp_41292 p.2.1 p.2.2, (p.1, p.2.2))) hB0
      (ConvexMeasureNs2204.bij_prop_of_inj_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) hcard)
  have u₅ : MatrixLinearNs1134 fun o => ((h_step_hyp_41292 (A o) (X o), D o), X o) :=
    ConvexMeasureNs2204.core_arithmetic_eq_of_surj_lem_8 (f := fun p : Δ × Γ × Θ => ((h_step_hyp_41292 p.2.1 p.2.2, p.1), p.2.2)) hB0
      (ConvexMeasureNs2204.bij_prop_of_inj_card_lem (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨hb, hd⟩, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) h_card_le_hyp_198)
  obtain ⟨hA, hX, -⟩ := convex_measure_iff_lem_102.1 h_log_hyp_334
  obtain ⟨-, hDX, iA⟩ := convex_measure_iff_lem_102.1 u₀
  have h_step_hyp_60850 := (convex_measure_iff_lem_102.1 u₁).1
  obtain ⟨h_ne_zero_hyp_2002, h_step_hyp_18394, abs_mem_lem_250⟩ := convex_measure_iff_lem_102.1 tensorLiouvilleDef_56
  have h_step_hyp_58212 := (convex_measure_iff_lem_102.1 h_step_hyp_18394).1
  obtain ⟨h_eq_hyp_7768, -, iC⟩ := convex_measure_iff_lem_102.1 u₃
  obtain ⟨h_exists_hyp_70, -, h_step_hyp_54402⟩ := convex_measure_iff_lem_102.1 u₄
  have h_eq_hyp_6206 := (convex_measure_iff_lem_102.1 u₅).1
  have coreArithmeticDef_1330 := ξ.fix A hA
  have schemesCurvesDef_832 := ξ.fix _ h_ne_zero_hyp_2002
  have polynomial_rings_eq_lem_3538 := ξ.fix _ h_eq_hyp_7768
  have h_eq_hyp_8922 := ξ.fix _ h_exists_hyp_70
  have h_step_hyp_59908 : ConvexMeasureConeNs2 (fun o => (D o, X o)) (η.Y D) := (η.fix D hD).mono fun ω ω' h => congrArg Prod.fst h
  have h_step_hyp_51598 : ConvexMeasureConeNs2 (fun o => (D o, X o)) (y.Y X) := (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have h_step_hyp_61190 : ConvexMeasureConeNs2 (fun o => (D o, X o)) (η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) :=
    (η.fix _ h_step_hyp_58212).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have h_step_hyp_14608 : ConvexMeasureConeNs2 (fun o => (combinatoricsGraphDef_586 (D o) (X o), X o)) (η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) :=
    (η.fix _ h_step_hyp_58212).mono fun ω ω' h => congrArg Prod.fst h
  have h_step_hyp_29512 : ConvexMeasureConeNs2 (fun o => (combinatoricsGraphDef_586 (D o) (X o), X o)) (y.Y X) :=
    (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have e0 : (ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D = ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X) := by
    rw [← ConvexMeasureNs2204.convex_measure_eq_lem_1594 iA (ξ.mean A hA) coreArithmeticDef_1330 h_step_hyp_51598 h_step_hyp_59908, convex_measure_eq_lem_5090 (y.Y X)]
  have e1 : ξ.Y A ⊞₂ ((η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X :=
    ConvexMeasureNs2204.convex_measure_eq_lem_1594 iA (ξ.mean A hA) coreArithmeticDef_1330 h_step_hyp_61190 h_step_hyp_51598
  have e2 := ConvexMeasureNs2204.convex_measure_eq_lem_1594 abs_mem_lem_250 (ξ.mean _ h_ne_zero_hyp_2002) schemesCurvesDef_832 h_step_hyp_14608 h_step_hyp_29512
  have matrix_linear_eq_lem_662 := ConvexMeasureNs2204.convex_measure_eq_lem_1594 iC (ξ.mean _ h_eq_hyp_7768) polynomial_rings_eq_lem_3538 h_step_hyp_59908 h_step_hyp_51598
  have matrix_linear_eq_lem_8308 : (ξ.Y (fun o => h_step_hyp_41292 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X =
      (ξ.Y (fun o => h_step_hyp_41292 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D := by
    rw [← ConvexMeasureNs2204.convex_measure_eq_lem_1594 h_step_hyp_54402 (ξ.mean _ h_exists_hyp_70) h_eq_hyp_8922 h_step_hyp_59908 h_step_hyp_51598, convex_measure_eq_lem_5090 (η.Y D),
      ConvexMeasureNs2204.convex_measure_eq_lem_1594 h_step_hyp_54402 (ξ.mean _ h_exists_hyp_70) h_eq_hyp_8922 h_step_hyp_51598 h_step_hyp_59908]
  have h_step_hyp_31182 := h₂.2 D X hDX
  have dα := h₁.2 A _ h_step_hyp_60850
  have dα' := h₁.2 _ D h_eq_hyp_6206
  have hpr : card_abs_prod_le_lem (fun o => act (A o) (combinatoricsGraphDef_586 (D o) (X o)) ≠ act (h_step_hyp_41292 (A o) (X o)) (D o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (h_step_hyp_41292 p.1 p.2.2) p.2.1 ≠ act p.1 (combinatoricsGraphDef_586 p.2.1 p.2.2)).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
      exact hτ.trans_eq (by ring)
    have hp : card_abs_prod_le_lem (fun o => act (h_step_hyp_41292 (A o) (X o)) (D o) ≠ act (A o) (combinatoricsGraphDef_586 (D o) (X o))) ≤ τ :=
      ConvexMeasureNs2204.convex_measure_le_of_card_lem_10 u₀ (fun p : Γ × Δ × Θ => act (h_step_hyp_41292 p.1 p.2.2) p.2.1 ≠ act p.1 (combinatoricsGraphDef_586 p.2.1 p.2.2))
        h_step_hyp_15398 (by convert hc)
    exact le_trans (le_of_eq (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => ne_comm)) hp
  have convexMeasureDef_96 := hM _ _ h_ne_zero_hyp_2002 h_eq_hyp_7768 τ h_step_hyp_15398 hτ₁ hpr
  have m1 := convex_measure_eq_lem_7224 (ξ.Y A) (η.Y D ⊞₂ y.Y X) (ξ.Y A) ((η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X)
  have log_sum_prod_exists_lem := convex_measure_eq_lem_7224 (ξ.Y A ⊞₂ η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) (y.Y X)
    (ξ.Y (fun o => act (A o) (combinatoricsGraphDef_586 (D o) (X o))) ⊞₂ η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) (y.Y X)
  have abelian_heights_eq_lem_2914 := convex_measure_eq_lem_7224 (ξ.Y fun o => act (A o) (combinatoricsGraphDef_586 (D o) (X o))) ((η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (h_step_hyp_41292 (A o) (X o)) (D o)) ((η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X)
  have val_fld_1812 := convex_measure_eq_lem_7224 (ξ.Y fun o => act (h_step_hyp_41292 (A o) (X o)) (D o)) ((η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (h_step_hyp_41292 (A o) (X o)) (D o)) (η.Y D ⊞₂ y.Y X)
  have val_fld_5106 := convex_measure_eq_lem_7224 (ξ.Y (fun o => act (h_step_hyp_41292 (A o) (X o)) (D o)) ⊞₂ η.Y D) (y.Y X)
    (ξ.Y (fun o => h_step_hyp_41292 (A o) (X o)) ⊞₂ η.Y D) (y.Y X)
  rw [dist_self, zero_add] at m1 val_fld_1812
  rw [dist_self, add_zero] at log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_5106
  rw [dist_comm] at dα'
  have h_step_hyp_16962 : dist ((η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X) (η.Y D ⊞₂ y.Y X) ≤ β := by
    rw [dist_comm]; exact h_step_hyp_31182
  have hcan : dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => h_step_hyp_41292 (A o) (X o)) ⊞₂ y.Y X) =
      dist ((ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D) ((ξ.Y (fun o => h_step_hyp_41292 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D) := by
    refine (convex_measure_eq_lem_4378 h_log_hyp_334.1 hD.1 h_le_hyp_12454.symm ?_ ?_ (η.fix D hD) ?_ ?_ (η.mean D hD)).symm
    · exact ConvexMeasureNs2204.convex_measure_eq_lem_178 (coreArithmeticDef_1330.mono fun ω ω' h => congrArg Prod.fst h)
        ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
    · refine ConvexMeasureNs2204.convex_measure_eq_lem_178 (h_eq_hyp_8922.mono fun ω ω' h => ?_) ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · rw [FilteredRingGrading.convex_measure_eq_lem_1062, ξ.mean A hA, y.mean X hX, add_zero]
    · rw [FilteredRingGrading.convex_measure_eq_lem_1062, ξ.mean _ h_exists_hyp_70, y.mean X hX, add_zero]
  rw [hcan, e0, ← matrix_linear_eq_lem_8308]
  calc _ ≤ dist (ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X)) (ξ.Y A ⊞₂ ((η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X)) +
        dist (ξ.Y A ⊞₂ ((η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => h_step_hyp_41292 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ β + (dist ((ξ.Y A ⊞₂ η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X)
          ((ξ.Y (fun o => act (A o) (combinatoricsGraphDef_586 (D o) (X o))) ⊞₂ η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (combinatoricsGraphDef_586 (D o) (X o))) ⊞₂ ((η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => h_step_hyp_41292 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X)) := by
        refine add_le_add (by linarith) ?_
        rw [e1, ← e2]
        exact dist_triangle _ _ _
    _ ≤ β + (α + (e + Λ * artinGaloisDef_72 τ S + (β + α))) := by
        refine add_le_add le_rfl (add_le_add (by linarith) ?_)
        refine (dist_triangle _
          (ξ.Y (fun o => act (h_step_hyp_41292 (A o) (X o)) (D o)) ⊞₂ ((η.Y fun o => combinatoricsGraphDef_586 (D o) (X o)) ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        refine (dist_triangle _ (ξ.Y (fun o => act (h_step_hyp_41292 (A o) (X o)) (D o)) ⊞₂ (η.Y D ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        rw [matrix_linear_eq_lem_662]
        linarith
    _ = 2 * α + 2 * β + e + Λ * artinGaloisDef_72 τ S := by ring

end PolynomialRingsNs52

end ArtinDedekindLSeries
