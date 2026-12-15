import Proofs.CombinatoricsGraph.CoreArithmeticNs3958CombinatoricsGraphLe
import Proofs.ConvexMeasure.LiftDataInj48
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIff
import Proofs.CombinatoricsGraph.ExplicitBoundsPrimeLePred32
import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasureStruct20
import Proofs.ConvexMeasure.ExplicitBoundsExpSumStruct2

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs3958

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

def IsCoreArithmeticLePred496 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ),
      CombinatoricsGraphNs180 S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → CombinatoricsGraphNs180 S Z w y e' p' m'

theorem core_arithmetic_eq_lem_7142 : IsCoreArithmeticLePred496 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP h_le_hyp_15198 E hE => (h P hP h_le_hyp_15198 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

def IsCoreArithmeticEqPred736 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ), CombinatoricsGraphNs180 S Z w y e p m →
      CombinatoricsGraphNs180 S Z (fun P E => (w P E).matrix_linear_eq_lem_3254) y.matrix_linear_eq_lem_3254 e p m

theorem core_arithmetic_eq_lem_25494 : IsCoreArithmeticEqPred736 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  rw [MatrixLinearNs370.Lift.core_arithmetic_eq_zero_lem_838]
  exact (FilteredRingGrading.abs_le_lem_1176 (show PlacedTensorLiouville.mass_2 ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
    (h P hP h_le_hyp_15198 E hE)

def IsCoreArithmeticEqPred1002 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → convexMeasureDef_228) (π :
          ℝ),
      CombinatoricsGraphNs180 S Z w y e p m → IsConvexMeasureExistsPred96 Z Z' π → CombinatoricsGraphNs180 S Z' w y e (p - π) m

theorem core_arithmetic_eq_lem_9916 : IsCoreArithmeticEqPred1002 := by
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => h P hP h_le_hyp_15198 E ?_⟩
  simpa using convex_measure_eq_lem_6560 _ Z' Z E (p - π) π hE (convex_measure_eq_lem_7264 Z Z' π hoff)

def IsCoreArithmeticLePred174 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
      CombinatoricsGraphNs180 S Z w y e p m → dist y' y ≤ e' → CombinatoricsGraphNs180 S Z w y' (e + e') p m

theorem core_arithmetic_eq_lem_1966 : IsCoreArithmeticLePred174 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  have h_step_hyp_26672 : dist (A.primeDef_126 P y') (A.primeDef_126 P y) ≤ dist y' y := by
    simpa using (MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul y' y
  linarith [dist_triangle (A.primeDef_126 P y') (A.primeDef_126 P y) (w P E), h P hP h_le_hyp_15198 E hE]

def IsCoreArithmeticLePred470 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ) (w' : primeZmodDef_42 A n σ) (e' :
          ℝ),
      CombinatoricsGraphNs180 S Z w y e p m →
    (∀ P ∈ S.IsDisjointAbsPrimeEventuallyPred, ∀ E, MatrixLinearNs1134 (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        CombinatoricsGraphNs180 S Z w' y (e + e') p m

theorem core_arithmetic_eq_lem_22980 : IsCoreArithmeticLePred470 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  linarith [dist_triangle (A.primeDef_126 P y) (w P E) (w' P E), h P hP h_le_hyp_15198 E hE, hw P hP E hE.1]

def IsCoreArithmeticLePred96 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ), CombinatoricsGraphNs180 S Z w y e p m →
      IsCoreArithmeticMemPred36 S w → (∀ α, Loc (Z α)) →
    S.CoreArithmeticNs3990 m fun P => ∀ (g : SchemesCurvesNs400) E, ConvexMeasureNs634 ((P : ℕ) ^ n) (convexMeasureDef_894 g Z) E p →
        dist (A.primeDef_126 P (g • y)) (w P E) ≤ e

theorem core_arithmetic_eq_lem_12526 : IsCoreArithmeticLePred96 := by
  intro A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 g E hE => ?_⟩
  have IsConvexMeasureExistsPred82 : convexMeasureDef_894 g⁻¹ (convexMeasureDef_894 g Z) = Z := funext
      fun α => MatrixLinearNs370.ConvexMeasureNs182.core_arithmetic_eq_lem_12090 g (Z α)
  have h_exp_le_hyp_114 : ConvexMeasureNs634 ((P : ℕ) ^ n) Z (fun α => convex_measure_eq_lem_1760 g⁻¹ (E α)) p := by
    simpa [IsConvexMeasureExistsPred82] using zmod_exists_lem_62 _ (convexMeasureDef_894 g Z) E p hE (fun α => (hL α).convex_measure_eq_lem_1760 g) g⁻¹
  have h_step_hyp_336 : (fun α => convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ (E α))) = E := funext fun α => by
    simpa using MatrixLinearNs370.ConvexMeasureNs182.core_arithmetic_eq_lem_12090 g⁻¹ (E α)
  have key := hw P hP (fun α => convex_measure_eq_lem_1760 g⁻¹ (E α)) g h_exp_le_hyp_114.1
  rw [h_step_hyp_336] at key
  have h_step_hyp_26672 : A.primeDef_126 P (g • y) = g • A.primeDef_126 P y := MatrixLinearNs110.convex_measure_eq_lem_7158 P g y
  rw [← key, h_step_hyp_26672, _root_.dist_smul]
  exact h P hP h_le_hyp_15198 _ h_exp_le_hyp_114

def IsCoreArithmeticEqPred1420 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ) (g : SchemesCurvesNs400), CombinatoricsGraphNs180 S Z w y e
          p m →
      IsCoreArithmeticMemPred36 S w → (∀ α, Loc (Z α)) → CombinatoricsGraphNs180 S (convexMeasureDef_894 g Z) w (g • y) e p m

theorem core_arithmetic_eq_lem_1686 : IsCoreArithmeticEqPred1420 := by
  intro A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h⟩ := core_arithmetic_eq_lem_12526 S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP h_le_hyp_15198 E hE => h P hP h_le_hyp_15198 g E hE⟩

def IsPrimeSurjZmodEqPred2 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → convexMeasureDef_228) (Y : τ → convexMeasureDef_228) (v :
          primeZmodDef_42 A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    CombinatoricsGraphNs180 S Y v y e p m →
    S.CoreArithmeticNs3990 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    CombinatoricsGraphNs180 S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

theorem core_arithmetic_eq_lem_832 : IsPrimeSurjZmodEqPred2 := by
  intro A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ h hΦ
  refine combinatorics_graph_eq_lem_5418 S _ _ _ _ (card_le_lem_216 S _ _ _ _ h hΦ) le_rfl fun P _ hP E hE => ?_
  exact hP.1 _ (convex_measure_eq_lem_1502 _ Z E p Y (Φ P) hE hP.2.1 hP.2.2)

def IsPrimeMemPred2 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (IsCombinatoricsGraphLePred42 : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.IsDisjointAbsPrimeEventuallyPred, LipschitzWith 1 (IsCombinatoricsGraphLePred42 P)) → (∀ P ∈ S.IsDisjointAbsPrimeEventuallyPred, ∀ x, A.primeDef_126 P (f x) = IsCombinatoricsGraphLePred42 P (A.primeDef_126 P
        x)) →
    CombinatoricsGraphNs180 S Z w y e p m → CombinatoricsGraphNs180 S Z (fun P E => IsCombinatoricsGraphLePred42 P (w P E)) (f y) e p m

theorem core_arithmetic_eq_lem_1148 : IsPrimeMemPred2 := by
  intro A d n S σ _ _ Z w y e p m f IsCombinatoricsGraphLePred42 hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP h_le_hyp_15198 E hE)

def IsCoreArithmeticEqPred1876 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ) (w' : primeZmodDef_42 A n σ) (y' :
          A.M.F)
      (e' m' : ℝ),
    CombinatoricsGraphNs180 S Z w y e p m → CombinatoricsGraphNs180 S Z w' y' e' p m' → S.ArtinGaloisNs2078 y → S.ArtinGaloisNs2078 y' →
    CombinatoricsGraphNs180 S Z
        (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.coreArithmeticDef_2036) p (m + m' + S.coreArithmeticDef_304)

theorem core_arithmetic_eq_lem_10030 : IsCoreArithmeticEqPred1876 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  refine combinatorics_graph_eq_lem_5418 S _ _ _ _ (card_le_lem_216 S _ _ _ _ (card_le_lem_216 S _ _ _ _ h h')
    (combinatorics_graph_eq_lem_4054 S y y' hy hy')) le_rfl fun P _ ⟨⟨hw, hw'⟩, ht⟩ E hE => ?_
  linarith [hw E hE, hw' E hE, ht.2.1, convex_measure_eq_lem_7224 (A.primeDef_126 P y) (A.primeDef_126 P y') (w P E) (w' P E),
    dist_triangle (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') (w P E ⊞₂ w' P E)]

def IsCardExistsPred72 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (w : primeZmodDef_42 A n σ) (y : A.M.F) (e p m : ℝ) (w' : primeZmodDef_42 A n σ) (y' :
          A.M.F)
      (e' m' m'' : ℝ),
    CombinatoricsGraphNs180 S Z w y e p m → CombinatoricsGraphNs180 S Z w' y' e' p m' → S.ArtinGaloisNs2078 y → S.ArtinGaloisNs2078 y' → ComplexAnalyticStruct8 S Z p m'' →
    m + m' + m'' + S.coreArithmeticDef_304 < S.IsDisjointAbsPrimeEventuallyPred.card →
    ∃ P ∈ S.IsDisjointAbsPrimeEventuallyPred, ∃ E, MatrixLinearNs1134
        (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.coreArithmeticDef_2036

theorem core_arithmetic_eq_lem_14502 : IsCardExistsPred72 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' IsConvexMeasureExistsPred82 hlt
  obtain ⟨P, hP, ⟨⟨hw, hw'⟩, ⟨E, hE⟩⟩, ht⟩ := card_lt_lem_40 S _ _
    (card_le_lem_216 S _ _ _ _ (card_le_lem_216 S _ _ _ _ (card_le_lem_216 S _ _ _ _ h h') IsConvexMeasureExistsPred82)
      (combinatorics_graph_eq_lem_4054 S y y' hy hy')) hlt
  have h_step_hyp_26672 : dist (A.primeDef_126 P y) (A.primeDef_126 P y') ≤ dist y y' := by
    simpa using (MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul y y'
  refine ⟨P, hP, E, hE.1, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  linarith [hw E hE, hw' E hE, ht.2.2.1,
    dist_triangle4 (w P E) (A.primeDef_126 P y) (A.primeDef_126 P y') (w' P E),
    dist_triangle4 (A.primeDef_126 P y) (w P E) (w' P E) (A.primeDef_126 P y'), dist_comm (w P E) (A.primeDef_126 P y),
    dist_comm (w' P E) (A.primeDef_126 P y')]

end ExplicitBounds.CoreArithmeticNs3958
