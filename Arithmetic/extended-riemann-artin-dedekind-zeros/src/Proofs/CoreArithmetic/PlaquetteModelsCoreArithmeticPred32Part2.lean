module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearNs1520Part2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3062CoreArithmeticEqPart5

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open CoreArithmeticNs214

def IsCoreArithmeticPropPred32 {MatrixLinearNs1324 coreArithmeticDef_830 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 : Type} [Fintype coreArithmeticDef_830] [Fintype coreArithmeticDef_770] {l : ℕ}
    (E : (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l → F) → ConvexMeasureNs1494)
    (artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F) (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (v : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Prop :=
  (∀ o, ∃! s : coreArithmeticDef_770 × PolynomialRingsNs1906, tg s.1 s.2 = some (.inl o)) ∧
  (∀ t, (∀ b, ∃! s : coreArithmeticDef_770 × PolynomialRingsNs1906, tg s.1 s.2 = some (.inr (t, b))) ∨ ∀ b j s, tg j s ≠ some
      (.inr (t, b))) ∧
  ∀ x, v x = ∑ y : coreArithmeticDef_830 → ArtinGaloisJoinNs l, propIndicator (∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) → y t = 0) *
    ∏ j, E (Sum.elim (artin_galois_le_lem_820 j) fun p => (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)

def coreArithmeticDef_614 {MatrixLinearNs1324 coreArithmeticDef_830 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 sumDef_210 CombinatoricsGraphNs618 : Type} (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (mvpolyPolyDef_574 : Option coreArithmeticDef_830 → CombinatoricsGraphNs618 → F)
    (artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F)
    (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) (y : coreArithmeticDef_770 × (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × (sumDef_210 ⊕ CombinatoricsGraphNs618 ⊕ Unit))) : F :=
  y.2.elim (artin_galois_le_lem_820 y.1) fun z => z.2.elim (artinGaloisDef_1328 ((tg y.1 z.1).bind Sum.getLeft?)) (Sum.elim
    (mvpolyPolyDef_574 (((tg y.1 z.1).bind Sum.getRight?).map Prod.fst)) fun _ =>
      propIndicator (((tg y.1 z.1).bind Sum.getRight?).map Prod.snd = some true))

def CombinatoricsGraphNs2 (P : CoreArithmeticStruct58) (k σ₁ nR matrix_linear_mem_lem_2576 G q₀ u : ℕ) (convexMeasureDef_660 : Bool → ℕ) {MatrixLinearNs1324 CoreArithmeticNs428 PolynomialRingsNs1906 : Type} [Fintype MatrixLinearNs1324]
    [Fintype PolynomialRingsNs1906] {l : ℕ}
    (E : (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l → F) → ConvexMeasureNs1494) (f : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Prop :=
  ∃ (R coreArithmeticDef_830 : Type) (_ : Fintype R) (_ : Fintype coreArithmeticDef_830) (convexMeasureDef_462 : R → Option (ℕ × Bool))
      (V : (R → F) → (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494),
    CoreArithmeticLawsNs P k f convexMeasureDef_462 V ∧ card R ≤ nR ∧ card coreArithmeticDef_830 ≤ nR ∧
    ∀ (matrix_linear_mem_of_mvpoly_poly_lem_134 : Bool) (coreArithmeticDef_770 sumDef_210 CombinatoricsGraphNs618 : Type) [Fintype coreArithmeticDef_770] [Fintype sumDef_210] [Fintype CombinatoricsGraphNs618]
        (artinGaloisDef_1328 : Option MatrixLinearNs1324 ↪ (sumDef_210 → F))
      (mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (CombinatoricsGraphNs618 → F)) (N q σ : ℕ), artinGaloisDef_1328 none = 0 → mvpolyPolyDef_574 none = 0 → convexMeasureDef_660 matrix_linear_mem_of_mvpoly_poly_lem_134 ≤ card coreArithmeticDef_770
               → card coreArithmeticDef_770 * u ≤ N →
      q₀ + card sumDef_210 + card CombinatoricsGraphNs618 + σ ≤ q → 2 * N ≤ 2 ^ σ → q₀ ≤ 2 ^ σ →
      ∃ (artin_galois_le_lem_820 : (R → F) → coreArithmeticDef_770 → CoreArithmeticNs428 → F) (tg : (R → F) → coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)),
        CoreArithmeticNs2252 (N * q ^ 1020) (fun κ => coreArithmeticDef_614 artinGaloisDef_1328 mvpolyPolyDef_574 (artin_galois_le_lem_820 κ) (tg κ)) ∧
        (∀ κ, CoreArithmeticNs3170 σ₁ convexMeasureDef_462 κ → G * #{s : coreArithmeticDef_770 × PolynomialRingsNs1906 | ∃ t, tg κ s.1 s.2 = some (.inr t)} ≤ matrix_linear_mem_lem_2576) ∧
        ∀ κ, matrix_linear_mem_of_mvpoly_poly_lem_134 = true ∨ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 κ → IsCoreArithmeticPropPred32 E (artin_galois_le_lem_820 κ) (tg κ) (V κ)

private def coreArithmeticDef_2136 {MatrixLinearNs1324 coreArithmeticDef_830 sumDef_210 CombinatoricsGraphNs618 : Type} (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F) (mvpolyPolyDef_574 : Option coreArithmeticDef_830 → CombinatoricsGraphNs618 → F)
    (o : Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) : sumDef_210 ⊕ CombinatoricsGraphNs618 ⊕ Unit → F :=
  Sum.elim (artinGaloisDef_1328 (o.bind Sum.getLeft?)) (Sum.elim (mvpolyPolyDef_574 ((o.bind Sum.getRight?).map Prod.fst)) fun _ =>
    propIndicator ((o.bind Sum.getRight?).map Prod.snd = some true))

private lemma core_arithmetic_eq_zero_lem_34 {MatrixLinearNs1324 coreArithmeticDef_830 sumDef_210 CombinatoricsGraphNs618 : Type} {artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 → CombinatoricsGraphNs618 → F}
    (hL : artinGaloisDef_1328 none = 0) (hw : mvpolyPolyDef_574 none = 0) : coreArithmeticDef_2136 artinGaloisDef_1328 mvpolyPolyDef_574 none = 0 := by
  funext z; rcases z with z | z | z <;> simp [coreArithmeticDef_2136, hL, hw, core_arithmetic_eq_zero_lem_742]

private lemma core_arithmetic_eq_lem_18400 {MatrixLinearNs1324 coreArithmeticDef_830 coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 sumDef_210 CombinatoricsGraphNs618 : Type} (artinGaloisDef_1328 : Option MatrixLinearNs1324 → sumDef_210 → F)
    (mvpolyPolyDef_574 : Option coreArithmeticDef_830 → CombinatoricsGraphNs618 → F)
    (artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F) (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)) :
    coreArithmeticDef_614 artinGaloisDef_1328 mvpolyPolyDef_574 artin_galois_le_lem_820 tg = fun y => y.2.elim (artin_galois_le_lem_820 y.1) fun z => coreArithmeticDef_2136 artinGaloisDef_1328 mvpolyPolyDef_574 (tg y.1 z.1) z.2 := rfl

private lemma core_arithmetic_prop_of_inj_lem_30 {l a coreArithmeticDef_352 J M γ : ℕ} {𝓜 : MatrixLinearNs2886 l} (e : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin (a + 1))
    {cd : 𝓜.combinatoricsGraphDef_198 → Fin coreArithmeticDef_352 → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) (hγ : 1 ≤ γ)
    {X Λ C MatrixLinearNs1324 coreArithmeticDef_830 coreArithmeticDef_770 : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype coreArithmeticDef_830] [Fintype coreArithmeticDef_770]
    {st : X → Λ → Option (Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool))} {op : X → C → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}
        {v : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}
    (h : CoreArithmeticNs3062.IsCoreArithmeticExistsPred488 γ st op coreArithmeticDef_770 J M) {cl : Option Λ ↪ (Fin J → F)} (hl : cl none = 0)
    (complex_analytic_eq_lem_858 : ∀ v c, op v c = 1 ∨ 𝓜.ArtinGaloisNs1958 Λ (op v c))
        (core_arithmetic_prop_lem_2620 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (core_arithmetic_eq_lem_3266 : ∀ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i ≠ some (some (.inr (t, b))))
    (core_arithmetic_eq_lem_15176 : ∀ x, v x = ∑ y : coreArithmeticDef_830 → ArtinGaloisJoinNs l, propIndicator
             (∀ t, (∀ b v i, st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, CoreArithmeticNs3062.IsInjSumProdNeZeroPred st op (Sum.elim x fun t => y t.1) v) :
    IsCoreArithmeticPropPred32 (IsSumProdLePred2 e cd J M γ) (CoreArithmeticNs3062.coreArithmeticDef_742 (coreArithmeticDef_770 := coreArithmeticDef_770) e cd γ st op cl) (CoreArithmeticNs3062.coreArithmeticDef_1426 γ st op) v := by
  refine ⟨fun o => CoreArithmeticNs3062.core_arithmetic_eq_lem_12824 h (core_arithmetic_prop_lem_2620 o), fun t => (core_arithmetic_eq_lem_3266 t).imp
    (fun h' b => CoreArithmeticNs3062.core_arithmetic_eq_lem_12824 h (h' b)) fun h' b => (CoreArithmeticNs3062.core_arithmetic_iff_lem_112 h _).2 (h' b),
    fun x => ?_⟩
  simp_rw [core_arithmetic_eq_lem_15176, CoreArithmeticNs3062.core_arithmetic_iff_lem_112 h, CoreArithmeticNs3062.prod_eq_of_inj_lem e cd h hl hc h0 hγ complex_analytic_eq_lem_858]

private lemma sum_prop_of_abs_lem_2 {l a I n γ : ℕ} (hG : γ ≤ 2 ^ I) {X Λ C MatrixLinearNs1324 coreArithmeticDef_830 : Type} [Fintype X]
    [Fintype Λ] [Fintype C]
    [Fintype MatrixLinearNs1324] {st : X → Λ → Option (Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830))} {op : X → C → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}
    (hX : 2 ^ I * card X ≤ a * n) (core_arithmetic_prop_lem_2620 : ∀ o, ∃! p : X × Λ, st p.1 p.2 = some (some (.inl o)))
    (h1 : #{p : X × Λ | st p.1 p.2 ≠ none} + #{p : X × C | op p.1 p.2 ≠ 1} ≤ a * I * n)
    (h2 : 2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 = some (some (.inr t))} ≤ a * n) :
    ∑ v, (γ * (1 + combinatoricsGraphDef_36 (CoreArithmeticNs3062.IsCoreArithmeticEqPred1092 st op v true)) + combinatoricsGraphDef_36 (CoreArithmeticNs3062.IsCoreArithmeticEqPred1092 st op v false)) ≤
      a * (I + 2) * n + γ * card MatrixLinearNs1324 := by
  have := CoreArithmeticNs3062.abs_exists_lem_340 core_arithmetic_prop_lem_2620
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, CoreArithmeticNs3062.abs_sum_ne_lem_8, CoreArithmeticNs3062.abs_sum_exists_lem_6, sum_const,
    card_univ, smul_eq_mul, mul_one]
  nlinarith [Nat.mul_le_mul_left γ this, (Nat.mul_le_mul_right _ hG).trans hX,
      (Nat.mul_le_mul_right _ hG).trans h2]

theorem core_arithmetic_prop_of_inj_lem_46 {l a a' coreArithmeticDef_352 I n₀ k σ₁ J M γ : ℕ} {𝓜 : MatrixLinearNs2886 l} {P : CoreArithmeticStruct58}
    (e : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin (a' + 1))
    {cd : 𝓜.combinatoricsGraphDef_198 → Fin coreArithmeticDef_352 → F} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0) {MatrixLinearNs1324 : Type} [Fintype MatrixLinearNs1324]
    {f : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : IsCombinatoricsGraphExistsPred40 𝓜 P k σ₁ a I n₀ f) (matrix_eq_zero_lem_168 : J = a * I + 1) (hγ : 1 ≤ γ)
        (hG : γ ≤ 2 ^ I)
    (h1 : J ≤ M) (convexMeasureDef_660 : Bool → ℕ)
        (h2 : 2 * (a * (I + 2) * n₀ + γ * card MatrixLinearNs1324) ≤ convexMeasureDef_660 false * (2 ^ M * γ))
    (h3 : 16 * a * 2 ^ (a * I) * n₀ ≤ convexMeasureDef_660 true * 2 ^ M) :
    CombinatoricsGraphNs2 P k σ₁ (2 ^ (a * I) * n₀) (a * n₀) (2 ^ I)
        (10 ^ 5 + 4 * 2 ^ J * γ + coreArithmeticDef_352 + (a' + 1) * (l + J)) (2 ^ M) convexMeasureDef_660
      (IsSumProdLePred2 e cd J M γ) f := by
  obtain ⟨R, X, Λ, C, coreArithmeticDef_830, _, _, _, _, _, st, op, convexMeasureDef_462, V, hR, hcR, h_step_hyp_8726, hX, hΛ, hC, hst, complex_analytic_eq_lem_858, h_step_hyp_55864,
    hgd, core_arithmetic_prop_lem_2620, core_arithmetic_eq_lem_3266, hV⟩ := h
  refine ⟨R, coreArithmeticDef_830, inferInstance, inferInstance, convexMeasureDef_462, V, hR, hcR, h_step_hyp_8726,
    fun matrix_linear_mem_of_mvpoly_poly_lem_134 coreArithmeticDef_770 sumDef_210 CombinatoricsGraphNs618 _ _ _ artinGaloisDef_1328 mvpolyPolyDef_574 N q σ hL hw hcap hN hq hσ hq₀ => ?_⟩
  have h_step_hyp_5936 : card X ≤ a * n₀ := le_trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow) hX
  have IsConvexMeasureExistsPred82 : 0 < 2 ^ (a * I) := by positivity
  have h_step_hyp_6342 : card (C ⊕ Λ) ≤ 2 ^ J := by rw [Fintype.card_sum, matrix_eq_zero_lem_168, pow_succ]; omega
  obtain ⟨cl, polynomial_rings_eq_lem_148⟩ := core_arithmetic_eq_zero_lem_402 (A := Λ) (K := Fin J) (by rw [Fintype.card_fin, matrix_eq_zero_lem_168, pow_succ]; omega)
  have h_step_hyp_39138 : card X ≤ card coreArithmeticDef_770 * 2 ^ M := by
    cases matrix_linear_mem_of_mvpoly_poly_lem_134
    · refine Nat.le_of_mul_le_mul_right (c := γ) ?_ hγ
      linarith [Nat.mul_le_mul_right (card X) hG, Nat.mul_le_mul_right (2 ^ M * γ) hcap,
        Nat.zero_le (a * I * n₀), Nat.zero_le (γ * card MatrixLinearNs1324)]
    · linarith [Nat.mul_le_mul_left (a * n₀) (Nat.one_le_two_pow (n := a * I)),
        Nat.mul_le_mul_right (2 ^ M) hcap]
  have hpk : ∀ κ, matrix_linear_mem_of_mvpoly_poly_lem_134 = true ∨ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 κ → CoreArithmeticNs3062.IsCoreArithmeticExistsPred488 γ (st · · κ) (op · · κ) coreArithmeticDef_770 J M := by
    refine fun κ hκ => CoreArithmeticNs3062.core_arithmetic_prop_of_sum_lem_76 hγ h1 h_step_hyp_6342 ?_
    cases matrix_linear_mem_of_mvpoly_poly_lem_134
    · obtain ⟨g1, g2⟩ := hgd κ (by simpa using hκ)
      have := sum_prop_of_abs_lem_2 (st := (st · · κ)) (op := (op · · κ)) hG hX (core_arithmetic_prop_lem_2620 κ) g1 (by convert g2)
      linarith [Nat.mul_le_mul_right (2 ^ M * γ) hcap]
    · have := CoreArithmeticNs3062.sum_le_lem_426 (st := (st · · κ)) (op := (op · · κ)) hγ (Z := 2 ^ (a * I)) IsConvexMeasureExistsPred82
        (by rw [Fintype.card_sum]; omega)
      linarith [Nat.mul_le_mul_right (5 * 2 ^ (a * I) * γ) h_step_hyp_5936, Nat.mul_le_mul_right γ h3,
        Nat.mul_le_mul_right (2 ^ M * γ) hcap, Nat.zero_le (a * n₀ * 2 ^ (a * I) * γ)]
  refine ⟨fun κ => CoreArithmeticNs3062.coreArithmeticDef_742 e cd γ (st · · κ) (op · · κ) cl,
    fun κ => CoreArithmeticNs3062.coreArithmeticDef_1426 γ (st · · κ) (op · · κ), ?_, fun κ hg => ?_,
    fun κ hκ => core_arithmetic_prop_of_inj_lem_30 e hc h0 hγ (hpk κ hκ) polynomial_rings_eq_lem_148 (h_step_hyp_55864 · · κ) (core_arithmetic_prop_lem_2620 κ) (core_arithmetic_eq_lem_3266 κ) (hV κ)⟩
  · rw [mul_assoc 4] at hq hq₀
    rw [mul_add] at hq
    have core_arithmetic_eq_lem_23628 : card (MatrixLinearNs1520 coreArithmeticDef_352 l (a' + 1) J) + card (sumDef_210 ⊕ CombinatoricsGraphNs618 ⊕ Unit) ≤ q := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega
    exact CoreArithmeticNs3062.core_arithmetic_prop_lem_3364 (q := q) e cd hst complex_analytic_eq_lem_858 matrix_eq_zero_lem_168 hΛ hC cl (core_arithmetic_eq_zero_lem_34 hL hw) hγ h1 hN
      (h_step_hyp_39138.trans hN) (by omega) core_arithmetic_eq_lem_23628 (by omega) (by omega) hσ (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (hgd κ hg).2
    convert CoreArithmeticNs3062.abs_exists_lem_478 (st := (st · · κ)) (op := (op · · κ)) (hpk κ (.inr hg))
        (Sum.inr (α := MatrixLinearNs1324))

end
end PlacedTensorLiouville.PlaquetteModels
