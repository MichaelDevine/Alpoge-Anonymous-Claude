module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsSumLePart2
import Proofs.CoreArithmetic.PlaquetteModelsSumAbsSumPart2
import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticIffPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (MatrixLinearNs718 : Frame) (h i : ℕ) : ℝ := 2 * (2 * (MatrixLinearNs718.D * h) + 1) ^ i

section
variable {Z T prop_fld_274 IsArtinGaloisExistsPred466 : Type} [Fintype Z] [Fintype T]
structure CoreArithmeticNs2664 (D i c : ℕ) (n : ℝ) (L : prop_fld_274 → IsArtinGaloisExistsPred466 → Z → T → T → ConvexMeasureNs1494) : Prop where
  tensor_liouville_eq_lem : ∀ xl matrixLinearDef_1328 z IsMatrixLinearExistsPred212 tr, WittSubspaceNs1200 0 i (L xl matrixLinearDef_1328 z IsMatrixLinearExistsPred212 tr)
  norm : ∀ xl matrixLinearDef_1328, ∑ z, ∑ IsMatrixLinearExistsPred212, ∑ tr, norm_integral_eq_of_measurable_lem D (L xl matrixLinearDef_1328 z IsMatrixLinearExistsPred212 tr) ≤ 2 ^ c
  left : CoreArithmeticNs2044 n fun (p : prop_fld_274 × T) (q : IsArtinGaloisExistsPred466 × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : CoreArithmeticNs2044 n fun (p : prop_fld_274 × Z × T) (q : IsArtinGaloisExistsPred466 × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def sumDef_570 (L : prop_fld_274 → IsArtinGaloisExistsPred466 → Z → T → T → ConvexMeasureNs1494) (Φ : Z → T → T → ConvexMeasureNs1494) (xl : prop_fld_274) (matrixLinearDef_1328 : IsArtinGaloisExistsPred466) : ConvexMeasureNs1494 :=
  ∑ z, ∑ IsMatrixLinearExistsPred212, ∑ tr, L xl matrixLinearDef_1328 z IsMatrixLinearExistsPred212 tr * Φ z IsMatrixLinearExistsPred212 tr
end

def MatrixLinearExpansionNs {prop_fld_274 IsArtinGaloisExistsPred466 : Type} [Fintype IsArtinGaloisExistsPred466] (s h k : ℕ) (r : ℝ) (A B : prop_fld_274 → IsArtinGaloisExistsPred466 → ℚ) : Prop :=
  ∃ AbelianHeightsNs490 : Matrix prop_fld_274 IsArtinGaloisExistsPred466 ℚ, (AbelianHeightsNs490.rank : ℝ) ≤ r ∧ (∀ x y, |AbelianHeightsNs490 x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, TensorLiouvilleNs68 (2 * k / 2 ^ s) (A x y) (B x y + AbelianHeightsNs490 x y)

namespace MatrixLinearExpansionNs
variable {prop_fld_274 IsArtinGaloisExistsPred466 : Type} [Fintype IsArtinGaloisExistsPred466] {s h k k' : ℕ} {r r' : ℝ} {A B C : prop_fld_274 → IsArtinGaloisExistsPred466 → ℚ}
lemma mono (H : MatrixLinearExpansionNs s h k r A B) (e : r ≤ r') : MatrixLinearExpansionNs s h k r' A B := by
  obtain ⟨AbelianHeightsNs490, h1, h2, h3⟩ := H
  exact ⟨AbelianHeightsNs490, h1.trans e, h2, h3⟩
lemma matrix_le_lem_214 (hr : 0 ≤ r) (H : ∀ x y, TensorLiouvilleNs68 (2 * k / 2 ^ s) (A x y) (B x y)) : MatrixLinearExpansionNs s h k r A B :=
    by
  exact ⟨0, by simpa using hr, fun _ _ => by rw [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma core_arithmetic_eq_lem_216 (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : MatrixLinearExpansionNs s h k r A B := by
  exact matrix_le_lem_214 hr fun x y => by rw [H]; exact TensorLiouvilleNs68.core_arithmetic_eq_lem_114 (by positivity) _
lemma congr {A' B' : prop_fld_274 → IsArtinGaloisExistsPred466 → ℚ} (H : MatrixLinearExpansionNs s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B'
    x y = B x y) :
    MatrixLinearExpansionNs s h k r A' B' := by
  obtain ⟨AbelianHeightsNs490, h1, h2, h3⟩ := H
  exact ⟨AbelianHeightsNs490, h1, h2, fun x y => by rw [e, e']; exact h3 x y⟩
lemma trans (H : MatrixLinearExpansionNs s h k r A B) (H' : MatrixLinearExpansionNs s h k' r' B C) : MatrixLinearExpansionNs s h (k + k') (r + r') A C := by
  obtain ⟨D1, r1, mvpoly_poly_eq_lem_1986, c1⟩ := H
  obtain ⟨D2, r2, polynomial_rings_eq_lem_4406, c2⟩ := H'
  refine ⟨D1 + D2, ?_, fun x y => ?_, fun x y => ?_⟩
  · exact (Nat.cast_le.2 (finrank_submodule_matrix_le_lem D1 D2)).trans (by push_cast; exact add_le_add r1 r2)
  · rw [Matrix.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := mvpoly_poly_eq_lem_1986 x y
    have := polynomial_rings_eq_lem_4406 x y
    push_cast
    linarith
  · convert (c1 x y).trans ((c2 x y).core_arithmetic_eq_lem_238 (D1 x y)) using 1
    all_goals first | (rw [Matrix.add_apply]; ring) | (push_cast; ring)
end MatrixLinearExpansionNs

lemma Frame.core_arithmetic_le_lem_5680 (MatrixLinearNs718 : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : MatrixLinearNs718.ρ h i ≤ MatrixLinearNs718.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

section
variable {Z T prop_fld_274 IsArtinGaloisExistsPred466 : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : prop_fld_274 → IsArtinGaloisExistsPred466 → Z → T
    → T → ConvexMeasureNs1494}
  {Φ : Z → T → T → ConvexMeasureNs1494}
lemma CoreArithmeticNs2664.mono (H : CoreArithmeticNs2664 D i c n L) (e : i ≤ i') (e' : c ≤ c') : CoreArithmeticNs2664 D i' c' n L := by
  exact ⟨fun _ _ _ _ _ => (H.tensor_liouville_eq_lem _ _ _ _ _).mono le_rfl e,
    fun xl matrixLinearDef_1328 => (H.norm xl matrixLinearDef_1328).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma CoreArithmeticNs2664.tensor_liouville_le_lem_6 (H : CoreArithmeticNs2664 D i c n L) : 0 ≤ n := by
  exact H.left.tensor_liouville_le_lem_6
private lemma CoreArithmeticNs2664.core_arithmetic_le_lem_1876 (H : CoreArithmeticNs2664 D i c n L) (MatrixLinearNs718 : Frame) (h j k : ℕ) :
    0 ≤ k * MatrixLinearNs718.ρ h j * n * card T / 2 ^ MatrixLinearNs718.Δ := by
  have := H.tensor_liouville_le_lem_6
  unfold Frame.ρ
  positivity
lemma CoreArithmeticNs2664.core_arithmetic_prop_lem_3188 (H : CoreArithmeticNs2664 D i c n L) (e : i ≤ i') (he : ∀ z a b, WittSubspaceNs1200 0 i' (Φ z a b)) (xl matrixLinearDef_1328) :
    WittSubspaceNs1200 0 i' (sumDef_570 L Φ xl matrixLinearDef_1328) := by
  unfold sumDef_570
  exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun z _ => WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun a _ => WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun b _ => ((H.tensor_liouville_eq_lem _ _ _ _ _).mono le_rfl e).mul
      (he z a b)
lemma CoreArithmeticNs2664.core_arithmetic_le_lem_2796 (H : CoreArithmeticNs2664 D i c n L) (hn : ∀ z a b, norm_integral_eq_of_measurable_lem D (Φ z a b) ≤ 2 ^ m) (xl matrixLinearDef_1328) :
    norm_integral_eq_of_measurable_lem D (sumDef_570 L Φ xl matrixLinearDef_1328) ≤ 2 ^ (c + m) := by
  unfold sumDef_570
  refine ((sum_prod_le_lem_34 _ _).trans (sum_le_sum fun z _ => (sum_prod_le_lem_34 _ _).trans
    (sum_le_sum fun a _ => sum_prod_le_lem_34 _ _))).trans ?_
  have := sum_le_lem_392 (D := D) (L := fun a : Z × T × T => L xl matrixLinearDef_1328 a.1 a.2.1 a.2.2)
    (M := fun a (_ : Unit) => Φ a.1 a.2.1 a.2.2)
    (by simpa only [Fintype.sum_prod_type] using H.norm xl matrixLinearDef_1328) fun a => by simpa using hn _ _ _
  simpa [Fintype.sum_prod_type] using this
private lemma core_arithmetic_prop_of_sum_lem_124 {Y : Type} [Fintype Y] (M G : Z → T → T → Y → ConvexMeasureNs1494) (xl matrixLinearDef_1328) :
    sumDef_570 L (fun z a b => ∑ y, M z a b y * G z a b y) xl matrixLinearDef_1328 = ∑ q : (Z × T × T) × Y,
      L xl matrixLinearDef_1328 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 :=
          by
  simp only [sumDef_570, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma CoreArithmeticNs2664.core_arithmetic_le_of_sum_lem_2 {Y : Type} [Fintype Y] (H : CoreArithmeticNs2664 D i c n L) {M : Z → T → T → Y → ConvexMeasureNs1494}
    (hn : ∀ z a b, ∑ y, norm_integral_eq_of_measurable_lem D (M z a b y) ≤ 2 ^ m) (xl matrixLinearDef_1328) : ∑ q : (Z × T × T) × Y,
      norm_integral_eq_of_measurable_lem D (L xl matrixLinearDef_1328 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact sum_le_lem_392 (L := fun a : Z × T × T => L xl matrixLinearDef_1328 a.1 a.2.1 a.2.2)
    (M := fun a y => M a.1 a.2.1 a.2.2 y) (by simpa only [Fintype.sum_prod_type] using H.norm xl matrixLinearDef_1328)
    fun a => hn _ _ _
private lemma CoreArithmeticNs2664.core_arithmetic_prop_lem_3340 {n' : ℝ} (H : CoreArithmeticNs2664 D i c n L) (hl : CoreArithmeticNs2044 n' fun a (q : Z × T) => Φ q.1 a q.2)
    :
    CoreArithmeticNs2044 (n * n') (sumDef_570 L Φ) := by
  refine ((H.left.mul (hl.comp Prod.snd Prod.snd)).core_arithmetic_prop_lem_8).congr fun x y => ?_
  simp only [sumDef_570, Fintype.sum_prod_type]
  exact sum_comm
private lemma CoreArithmeticNs2664.core_arithmetic_prop_lem_3054 {n' : ℝ} (H : CoreArithmeticNs2664 D i c n L) (hr : CoreArithmeticNs2044 n' fun (q : Z × T) b => Φ q.1 q.2
    b) :
    CoreArithmeticNs2044 (n * n') (sumDef_570 L Φ) := by
  refine ((H.right.mul (hr.comp Prod.snd Prod.snd)).core_arithmetic_prop_lem_8).congr fun x y => ?_
  simp only [sumDef_570, Fintype.sum_prod_type]
private lemma CoreArithmeticNs2664.matrix_abs_le_lem_10 [Fintype prop_fld_274] [Fintype IsArtinGaloisExistsPred466] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : CoreArithmeticNs2664 D i c n L) (hD
    : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, WittSubspaceNs1200 0 i (Φ z a b)) (hn : ∀ z a b, norm_integral_eq_of_measurable_lem D (Φ z a b) ≤ 2 ^ m) (hc : c +
        m ≤ h)
    (hw : CoreArithmeticNs2044 n' (sumDef_570 L Φ)) :
    ((Matrix.of fun x y => abs_le_lem_984 H i (sumDef_570 L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |abs_le_lem_984 H i (sumDef_570 L Φ x y)| ≤ 2 ^ h := by
  have tensor_liouville_eq_lem := fun x y => hL.core_arithmetic_prop_lem_3188 le_rfl he x y
  have nb : ∀ x y, norm_integral_eq_of_measurable_lem D (sumDef_570 L Φ x y) ≤ 2 ^ h := fun x y =>
    (hL.core_arithmetic_le_lem_2796 hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => by exact_mod_cast (abs_le_lem_2210 hi (tensor_liouville_eq_lem x y)).trans (nb x y)⟩
  have := matrix_le_of_supp_coeff_lem (IsSumLePred60 H i) _ hw tensor_liouville_eq_lem fun x y e he => witt_subspace_le_lem_564 hD (nb x y) he
  push_cast at this
  exact this
end

section
variable {Z Z' T T' A prop_fld_274 IsArtinGaloisExistsPred466 : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D
    i c m : ℕ}
  {n : ℝ} {L : prop_fld_274 → IsArtinGaloisExistsPred466 → Z' → T' × T → T' × T → ConvexMeasureNs1494} {M : Z' → T' → T' → A → ConvexMeasureNs1494}
private def coreArithmeticDef_900 (L : prop_fld_274 → IsArtinGaloisExistsPred466 → Z' → T' × T → T' × T → ConvexMeasureNs1494) (M : Z' → T' → T' → A → ConvexMeasureNs1494)
    (r : Z' → T' → T' → A → Z) (xl : prop_fld_274) (matrixLinearDef_1328 : IsArtinGaloisExistsPred466) (z : Z) (a b : T) : ConvexMeasureNs1494 :=
  IsSumEqPred38 (fun q : (Z' × T' × T') × A => L xl matrixLinearDef_1328 q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1
      q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma sum_eq_lem_820 (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → ConvexMeasureNs1494) (xl matrixLinearDef_1328) :
    sumDef_570 L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl matrixLinearDef_1328 = sumDef_570 (coreArithmeticDef_900 L M
        r) Φ xl matrixLinearDef_1328 := by
  refine (core_arithmetic_prop_of_sum_lem_124 (L := L) (fun z a b y => M z a.1 b.1 y) (fun z a b y => Φ (r z a.1 b.1 y) a.2
      b.2)
    xl matrixLinearDef_1328).trans ?_
  rw [matrix_linear_prop_of_sum_lem_10]
  conv_rhs => rw [sumDef_570, sum_eq_lem_2180]
  simp only [coreArithmeticDef_900, sum_le_lem_772]

private lemma CoreArithmeticNs2664.sum_eq_lem_44 (H : CoreArithmeticNs2664 D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, WittSubspaceNs1200 0 i (M z a
    b y))
    (hn : ∀ z a b, ∑ y, norm_integral_eq_of_measurable_lem D (M z a b y) ≤ 2 ^ m) : CoreArithmeticNs2664 D i (c + m) (card T' * n) (coreArithmeticDef_900 L M r) :=
        by
  refine ⟨fun xl matrixLinearDef_1328 z a b => sum_eq_lem_1510 (fun q => (H.tensor_liouville_eq_lem _ _ _ _ _).mul (he _ _ _ _)) _ _, fun xl matrixLinearDef_1328 =>
      ?_, ?_, ?_⟩
  · unfold coreArithmeticDef_900
    rw [sum_eq_lem_2180]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_lem_750 _ _).trans ?_
    have := H.core_arithmetic_le_of_sum_lem_2 (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl matrixLinearDef_1328
    rw [matrix_linear_prop_of_sum_lem_10] at this
    exact this
  · refine (CoreArithmeticNs2044.sum_eq_lem_2612 fun t : T' => ((H.left.comp (fun x : prop_fld_274 × T => (x.1, (t, x.2)))
      fun y : (IsArtinGaloisExistsPred466 × Z × T) × (Z' × T' × A) => (y.1.1, y.2.1, (y.2.2.1, y.1.2.2))).core_arithmetic_eq_lem_72
      fun y => M y.2.1 t y.2.2.1 y.2.2.2 * propIndicator (y.1.2.1 = r y.2.1 t y.2.2.1
          y.2.2.2)).sum_eq_lem_36).congr
      fun x y => ?_
    simp only [coreArithmeticDef_900, IsSumEqPred38, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  · refine (CoreArithmeticNs2044.sum_eq_lem_2612 fun t : T' => ((H.right.swap.comp (fun y : IsArtinGaloisExistsPred466 × T => (y.1, (t, y.2)))
      fun x : (prop_fld_274 × Z × T) × (Z' × T' × A) => (x.1.1, x.2.1, (x.2.2.1, x.1.2.2))).core_arithmetic_eq_lem_72
      fun x => M x.2.1 x.2.2.1 t x.2.2.2 * propIndicator (x.1.2.1 = r x.2.1 x.2.2.1 t
          x.2.2.2)).sum_eq_lem_36.swap).congr
      fun x y => ?_
    simp only [coreArithmeticDef_900, IsSumEqPred38, Fintype.sum_prod_type]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end

def CoreArithmeticNs1732 (MatrixLinearNs718 : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → ConvexMeasureNs1494) :
    Prop :=
  ∀ (prop_fld_274 IsArtinGaloisExistsPred466 : Type) [Fintype prop_fld_274] [Fintype IsArtinGaloisExistsPred466] (n : ℝ) (L : prop_fld_274 → IsArtinGaloisExistsPred466 → Z → T → T → ConvexMeasureNs1494), CoreArithmeticNs2664 MatrixLinearNs718.D i c n L
      →
    MatrixLinearExpansionNs MatrixLinearNs718.s h k (k * MatrixLinearNs718.ρ h (i + k) * n * card T / 2 ^ MatrixLinearNs718.Δ)
      (fun xl matrixLinearDef_1328 => abs_le_lem_984 MatrixLinearNs718.H i (sumDef_570 L Φ xl matrixLinearDef_1328)) fun xl matrixLinearDef_1328 => abs_le_lem_984 MatrixLinearNs718.H (i + k) (sumDef_570 L Φ' xl matrixLinearDef_1328)

namespace CoreArithmeticNs1732
variable {MatrixLinearNs718 : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T]
    [Fintype T']
  {Φ Φ' h_step_hyp_3940 : Z → T → T → ConvexMeasureNs1494}
lemma core_arithmetic_eq_lem_114 (Φ : Z → T → T → ConvexMeasureNs1494) : CoreArithmeticNs1732 MatrixLinearNs718 h i 0 c Φ Φ := by
  intro _ _ _ _ _ _ _
  exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_216 (by simp) fun _ _ => rfl
lemma mono (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k c Φ Φ') (e : c' ≤ c) : CoreArithmeticNs1732 MatrixLinearNs718 h i k c' Φ Φ' := by
  intro _ _ _ _ n L hL
  exact H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ h_step_hyp_19362} (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, h_step_hyp_19362 z a b
    = Φ' z a b) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i k c Ψ h_step_hyp_19362 := by
  rwa [funext₃ e, funext₃ e']
lemma trans (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k c Φ Φ') (H' : CoreArithmeticNs1732 MatrixLinearNs718 h (i + k) k' c Φ' h_step_hyp_3940) : CoreArithmeticNs1732 MatrixLinearNs718 h i (k + k') c Φ h_step_hyp_3940
    := by
  intro prop_fld_274 IsArtinGaloisExistsPred466 _ _ n L hL
  have h1 := H prop_fld_274 IsArtinGaloisExistsPred466 n L hL
  have h2 := H' prop_fld_274 IsArtinGaloisExistsPred466 n L (hL.mono (Nat.le_add_right _ _) le_rfl)
  rw [← add_assoc]
  refine (h1.trans h2).mono ?_
  have := hL.tensor_liouville_le_lem_6
  have := MatrixLinearNs718.core_arithmetic_le_lem_5680 h (Nat.le_add_right (i + k) k')
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
lemma core_arithmetic_eq_lem_36 {h'} (hF : MatrixLinearNs718.Flat i (i + k) h') (he : ∀ z a b, WittSubspaceNs1200 0 i (Φ z a b)) : CoreArithmeticNs1732 MatrixLinearNs718 h i k c Φ Φ :=
    by
  intro _ _ _ _ n L hL
  exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_216 (hL.core_arithmetic_le_lem_1876 MatrixLinearNs718 h _ k) fun x y => (matrix_linear_eq_lem_4994 hF (hL.core_arithmetic_prop_lem_3188 le_rfl he x
      y)).symm
lemma poly_eq_of_mvpoly_lem_20 {m h'} (hF : MatrixLinearNs718.Flat i (i + 1) h') (hE : ∀ z a b, TensorLiouvilleNs192 i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, WittSubspaceNs1200 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m
        + MatrixLinearNs718.s ≤ h') :
    CoreArithmeticNs1732 MatrixLinearNs718 h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  refine MatrixLinearExpansionNs.matrix_le_lem_214 (hL.core_arithmetic_le_lem_1876 MatrixLinearNs718 h _ 1) fun x y => ?_
  have e : TensorLiouvilleNs192 i (sumDef_570 L Φ' x y) (sumDef_570 L Φ x y) := by
    unfold sumDef_570
    exact TensorLiouvilleNs192.core_arithmetic_prop_lem_8 fun z _ => TensorLiouvilleNs192.core_arithmetic_prop_lem_8 fun a _ => TensorLiouvilleNs192.core_arithmetic_prop_lem_8 fun b _ => (TensorLiouvilleNs192.core_arithmetic_eq_lem_114 _).mul (hE z a b)
  have := e.abs_le_lem_984 (H := MatrixLinearNs718.H) 1
  rw [one_mul, one_mul] at this
  rw [← this]
  refine (trunc (s := MatrixLinearNs718.s) (hL.core_arithmetic_prop_lem_3188 (Nat.le_succ i) he x y) (hL.core_arithmetic_le_lem_2796 hn x y) ?_).mono ?_
  · rw [hF.2.2 i le_rfl (Nat.lt_succ_self i)]; omega
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    norm_num
lemma sum_exists_lem_8 {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : TensorLiouvilleNs32} (hF : MatrixLinearNs718.Flat i (i + 1)
    h')
    (L : Z → T → T → Y → ConvexMeasureNs1494) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → tensorLiouvilleDef_140 → ConvexMeasureNs1494)
    (hL : ∀ z a b y, WittSubspaceNs1200 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, CoreArithmeticNs1322 MatrixLinearNs718.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + MatrixLinearNs718.s ≤ h') (hp : p.MatrixLinearNs364 h' u σ) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, propIndicator (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ u, g z a b y u (st u) := by
  intro _ _ _ _ n PolynomialRingsNs2010 hC
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := hF.contNormDef le_rfl (Nat.lt_succ_self i)
  refine MatrixLinearExpansionNs.matrix_le_lem_214 (hC.core_arithmetic_le_lem_1876 MatrixLinearNs718 h _ 1) fun x y => ?_
  rw [core_arithmetic_prop_of_sum_lem_124, core_arithmetic_prop_of_sum_lem_124]
  exact (sum_prod_prop_lem_6 (fun q : (Z × T × T) × Y => PolynomialRingsNs2010 x y q.1.1 q.1.2.1 q.1.2.2 * L q.1.1 q.1.2.1 q.1.2.2
      q.2)
    (fun q => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2) abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128
    (fun q => (hC.tensor_liouville_eq_lem _ _ _ _ _).mul (hL _ _ _ _)) (hC.core_arithmetic_le_of_sum_lem_2 hn x y) (fun q => hg _ _ _ _) hU
        (by omega) hp).mono
    (by simp)
lemma drop {m : ℕ} {abelianHeightsDef_396 MatrixLinearRingNs4 : Z → T → T → ConvexMeasureNs1494} (hF : MatrixLinearNs718.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + abelianHeightsDef_396 z a b + MatrixLinearRingNs4 z a b)
    (he : ∀ z a b, WittSubspaceNs1200 0 i (Φ' z a b) ∧ WittSubspaceNs1200 0 i (abelianHeightsDef_396 z a b) ∧ WittSubspaceNs1200 0 i (MatrixLinearRingNs4 z a b))
    (hn : ∀ z a b, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (abelianHeightsDef_396 z a b) ≤ 2 ^ m ∧ norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (MatrixLinearRingNs4 z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : CoreArithmeticNs2044 (card T / 2 ^ MatrixLinearNs718.Δ) fun a (q : Z × T) => abelianHeightsDef_396 q.1 a q.2)
    (hr : CoreArithmeticNs2044 (card T / 2 ^ MatrixLinearNs718.Δ) fun (q : Z × T) b => MatrixLinearRingNs4 q.1 q.2 b) : CoreArithmeticNs1732 MatrixLinearNs718 h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  obtain ⟨l1, sqrtNormIntegralDef⟩ := hL.matrix_abs_le_lem_10 MatrixLinearNs718.matrix_linear_le_lem_2436 hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1)
      hc
    (hL.core_arithmetic_prop_lem_3340 hl)
  obtain ⟨r1, r2⟩ := hL.matrix_abs_le_lem_10 MatrixLinearNs718.matrix_linear_le_lem_2436 hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2)
      hc
    (hL.core_arithmetic_prop_lem_3054 hr)
  refine ⟨Matrix.of (fun x y => abs_le_lem_984 MatrixLinearNs718.H i (sumDef_570 L abelianHeightsDef_396 x y)) + Matrix.of fun x y => abs_le_lem_984 MatrixLinearNs718.H i
      (sumDef_570 L MatrixLinearRingNs4 x y),
    ?_, fun x y => ?_, fun x y => ?_⟩
  · have h3 : 0 ≤ n * (card T / 2 ^ MatrixLinearNs718.Δ) := mul_nonneg hL.tensor_liouville_le_lem_6 (by positivity)
    calc _ ≤ ((Matrix.of fun x y => abs_le_lem_984 MatrixLinearNs718.H i (sumDef_570 L abelianHeightsDef_396 x y)).rank : ℝ) +
          (Matrix.of fun x y => abs_le_lem_984 MatrixLinearNs718.H i (sumDef_570 L MatrixLinearRingNs4 x y)).rank := by
          exact_mod_cast finrank_submodule_matrix_le_lem _ _
      _ ≤ _ := add_le_add l1 r1
      _ = MatrixLinearNs718.ρ h i * (n * (card T / 2 ^ MatrixLinearNs718.Δ)) := by unfold Frame.ρ; ring
      _ ≤ MatrixLinearNs718.ρ h (i + 1) * (n * (card T / 2 ^ MatrixLinearNs718.Δ)) :=
          mul_le_mul_of_nonneg_right (MatrixLinearNs718.core_arithmetic_le_lem_5680 h (Nat.le_succ i)) h3
      _ = _ := by ring
  · rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (2 : ℚ) ^ h + 2 ^ h := add_le_add (sqrtNormIntegralDef x y) (r2 x y)
      _ = _ := by push_cast; ring
  · have : sumDef_570 L Φ x y = sumDef_570 L Φ' x y + sumDef_570 L abelianHeightsDef_396 x y + sumDef_570 L MatrixLinearRingNs4 x y := by
      simp only [sumDef_570, e, mul_add, sum_add_distrib]
    dsimp only
    rw [matrix_linear_eq_lem_4994 hF (hL.core_arithmetic_prop_lem_3188 le_rfl (fun z a b => (he z a b).1) x y), this]
    simp only [abs_le_lem_984, coeff_sum_lt_lem_6, Matrix.add_apply, Matrix.of_apply, add_assoc]
    exact TensorLiouvilleNs68.core_arithmetic_eq_lem_114 (by positivity) _
lemma sum_eq_lem_44 {A : Type} [Fintype A] {m : ℕ} (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k (c + m) Φ Φ') (M : Z' → T' → T' → A →
    ConvexMeasureNs1494)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, WittSubspaceNs1200 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (M z a b y) ≤ 2 ^ m) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro _ _ _ _ n L hL
  have e : (k : ℝ) * MatrixLinearNs718.ρ h (i + k) * n * card (T' × T) / 2 ^ MatrixLinearNs718.Δ =
      k * MatrixLinearNs718.ρ h (i + k) * (card T' * n) * card T / 2 ^ MatrixLinearNs718.Δ := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [e]
  exact (H _ _ _ _ (hL.sum_eq_lem_44 r he hn)).congr (fun x y => by rw [sum_eq_lem_820 r Φ])
    fun x y => by rw [sum_eq_lem_820 r Φ']
lemma core_arithmetic_eq_lem_242 (H : CoreArithmeticNs1732 MatrixLinearNs718 h i k c Φ Φ') (e : T' ≃ T) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro prop_fld_274 IsArtinGaloisExistsPred466 _ _ n L hL
  have hL' : CoreArithmeticNs2664 MatrixLinearNs718.D i c n fun xl matrixLinearDef_1328 z a b => L xl matrixLinearDef_1328 z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.tensor_liouville_eq_lem _ _ _ _ _, fun xl matrixLinearDef_1328 => Eq.trans_le (sum_congr rfl fun z _ => (sum_congr
        rfl fun a _ =>
      e.symm.sum_comp fun b => norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L xl matrixLinearDef_1328 z (e.symm a) b)).trans
      (e.symm.sum_comp fun a => ∑ b, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (L xl matrixLinearDef_1328 z a b))) (hL.norm xl matrixLinearDef_1328),
      hL.left.comp (fun p : prop_fld_274 × T => (p.1, e.symm p.2)) fun q : IsArtinGaloisExistsPred466 × Z × T => (q.1, q.2.1, e.symm
          q.2.2),
      hL.right.comp (fun p : prop_fld_274 × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : IsArtinGaloisExistsPred466 × T => (q.1,
          e.symm q.2)⟩
  rw [Fintype.card_congr e]
  refine (H _ _ n _ hL').congr (fun x y => ?_) fun x y => ?_ <;> simp only [sumDef_570] <;> congr 1 <;>
    exact sum_congr rfl fun z _ => Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
        by simp
end CoreArithmeticNs1732

def poly_eq_lem_2 {Γ MatrixLinearNs1282 O T prop_fld_274 IsArtinGaloisExistsPred466 : Type} [Fintype Γ] [Fintype MatrixLinearNs1282] {B : ℕ} (e : Fin B → (MatrixLinearNs1282 ≃ O × T))
    (Ll : Γ → prop_fld_274 → MatrixLinearNs1282 → ConvexMeasureNs1494) (Lr : Γ → IsArtinGaloisExistsPred466 → MatrixLinearNs1282 → ConvexMeasureNs1494) (LinearRecurrenceNs142 : Fin B → Γ × O × O → T → T → ConvexMeasureNs1494) (xl : prop_fld_274)
        (matrixLinearDef_1328 : IsArtinGaloisExistsPred466) : ConvexMeasureNs1494 :=
  ∑ γ, ∑ sg : Fin (B + 1) → MatrixLinearNs1282, Ll γ xl (sg 0) * Lr γ matrixLinearDef_1328 (sg (.last B)) *
    ∏ c, LinearRecurrenceNs142 c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg
        c.succ)).2

section
variable {Γ MatrixLinearNs1282 O T prop_fld_274 IsArtinGaloisExistsPred466 : Type} [Fintype Γ] [Fintype MatrixLinearNs1282] [Fintype O] [Fintype T]
private def abelianHeightsDef_4 (e : MatrixLinearNs1282 ≃ O × T) (C : Γ × O × O → T → T → ConvexMeasureNs1494) (γ : Γ) (s s' : MatrixLinearNs1282) : ConvexMeasureNs1494 :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def coreArithmeticDef_1860 (e : MatrixLinearNs1282 ≃ O × T) (Ll : Γ → prop_fld_274 → MatrixLinearNs1282 → ConvexMeasureNs1494) (R : Γ → IsArtinGaloisExistsPred466 → MatrixLinearNs1282 → ConvexMeasureNs1494) (xl : prop_fld_274) (matrixLinearDef_1328 :
    IsArtinGaloisExistsPred466)
    (z : Γ × O × O) (a b : T) : ConvexMeasureNs1494 := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 matrixLinearDef_1328 (e.symm (z.2.2, b))

private lemma sum_eq_lem_1732 {K : Type} [AddCommMonoid K] (e : MatrixLinearNs1282 ≃ O × T) (G : Γ → MatrixLinearNs1282 → MatrixLinearNs1282 → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s
        s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

private lemma sum_eq_lem_1544 (e : MatrixLinearNs1282 ≃ O × T) (Ll : Γ → prop_fld_274 → MatrixLinearNs1282 → ConvexMeasureNs1494) (R : Γ → IsArtinGaloisExistsPred466 → MatrixLinearNs1282 → ConvexMeasureNs1494)
    (C : Γ × O × O → T → T → ConvexMeasureNs1494) (xl matrixLinearDef_1328) :
    sumDef_570 (coreArithmeticDef_1860 e Ll R) C xl matrixLinearDef_1328 = ∑ γ, ∑ s', (∑ s, Ll γ xl s * abelianHeightsDef_4 e C γ s s') * R γ matrixLinearDef_1328 s' := by
  have := sum_eq_lem_1732 e fun γ s s' => Ll γ xl s * R γ matrixLinearDef_1328 s' * abelianHeightsDef_4 e C γ s s'
  simp only [abelianHeightsDef_4, Equiv.apply_symm_apply, Prod.mk.eta] at this
  simp only [sumDef_570, coreArithmeticDef_1860, abelianHeightsDef_4, sum_mul]
  rw [this]
  exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      by ring)

private lemma core_arithmetic_prop_lem_1218 {D i g a b : ℕ} (e : MatrixLinearNs1282 ≃ O × T) {Ll : Γ → prop_fld_274 → MatrixLinearNs1282 → ConvexMeasureNs1494} {R : Γ → IsArtinGaloisExistsPred466 → MatrixLinearNs1282 →
    ConvexMeasureNs1494}
    (e1 : ∀ γ x s, WittSubspaceNs1200 0 i (Ll γ x s)) (e2 : ∀ γ x s, WittSubspaceNs1200 0 i (R γ x s)) (n1 : ∀ γ x s, norm_integral_eq_of_measurable_lem D (Ll γ x
        s) ≤ 2 ^ a)
    (polynomial_rings_not_lem_24 : ∀ γ x s, norm_integral_eq_of_measurable_lem D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card MatrixLinearNs1282 ≤ 2 ^ g) :
    CoreArithmeticNs2664 D i (g + g + g + (a + b)) (card (Γ × O)) (coreArithmeticDef_1860 e Ll R) := by
  refine ⟨fun _ _ z _ _ => (e1 _ _ _).mul (e2 _ _ _), fun xl matrixLinearDef_1328 => ?_,
    CoreArithmeticNs2044.index (fun (j : Γ × O) (p : prop_fld_274 × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
      (fun q : IsArtinGaloisExistsPred466 × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1,
          q.2.1.2.1),
    (CoreArithmeticNs2044.index (fun (j : Γ × O) (q : IsArtinGaloisExistsPred466 × T) => R j.1 q.1 (e.symm (j.2, q.2)))
      (fun p : prop_fld_274 × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
      fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _⟩
  refine (sum_eq_lem_1732 e fun γ s s' => norm_integral_eq_of_measurable_lem D (Ll γ xl s * R γ matrixLinearDef_1328 s')).trans_le ?_
  have := sum_le_lem_386 (D := D) (f := fun p : Γ × MatrixLinearNs1282 × MatrixLinearNs1282 => Ll p.1 xl p.2.1 * R p.1 matrixLinearDef_1328 p.2.2)
    (g := g + g + g) (m := a + b) (by
      rw [Fintype.card_prod, Fintype.card_prod]
      exact (Nat.mul_le_mul hΓ (Nat.mul_le_mul hS hS)).trans_eq (by ring))
    fun p => matrix_linear_le_lem_518 (n1 _ _ _) (polynomial_rings_not_lem_24 _ _ _)
  simpa only [Fintype.sum_prod_type] using this

private lemma core_arithmetic_prop_lem_2942 {MatrixLinearNs718 : Frame} [Fintype prop_fld_274] [Fintype IsArtinGaloisExistsPred466] {B h i k c l m g : ℕ} (e : Fin B →
    (MatrixLinearNs1282 ≃ O × T))
    (Ll : Γ → prop_fld_274 → MatrixLinearNs1282 → ConvexMeasureNs1494) (Lr : Γ → IsArtinGaloisExistsPred466 → MatrixLinearNs1282 → ConvexMeasureNs1494) (LinearRecurrenceNs142 h_step_hyp_12562 : Fin B → Γ × O × O → T → T → ConvexMeasureNs1494)
    (H : ∀ j, CoreArithmeticNs1732 MatrixLinearNs718 h (i + j.1 * k) k c (LinearRecurrenceNs142 j) (h_step_hyp_12562 j))
    (e1 : ∀ γ x s, WittSubspaceNs1200 0 i (Ll γ x s)) (e2 : ∀ γ x s, WittSubspaceNs1200 0 i (Lr γ x s)) (matrix_linear_eq_lem_9940 : ∀ j z a b, WittSubspaceNs1200 0 i (LinearRecurrenceNs142
        j z a b))
    (matrix_linear_eq_lem_662 : ∀ j z a b, WittSubspaceNs1200 0 (i + (j.1 + 1) * k) (h_step_hyp_12562 j z a b))
    (n1 : ∀ γ x s, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (Ll γ x s) ≤ 2 ^ l) (polynomial_rings_not_lem_24 : ∀ γ x s, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (Lr γ x s) ≤ 2 ^ m)
    (convexMeasureDef_106 : ∀ j z a b, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (LinearRecurrenceNs142 j z a b) ≤ 2 ^ m) (polynomial_rings_le_lem_1608 : ∀ j z a b, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (h_step_hyp_12562 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card MatrixLinearNs1282 ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    MatrixLinearExpansionNs MatrixLinearNs718.s h (B * k) (B * k * MatrixLinearNs718.ρ h (i + B * k) * card Γ * card MatrixLinearNs1282 / 2 ^ MatrixLinearNs718.Δ)
      (fun xl matrixLinearDef_1328 => abs_le_lem_984 MatrixLinearNs718.H i (∑ γ, ∑ s, Ll γ xl s * sumAbsSumDef (fun j => abelianHeightsDef_4 (e j) (LinearRecurrenceNs142 j) γ) (Lr γ
          matrixLinearDef_1328) s))
      fun xl matrixLinearDef_1328 => abs_le_lem_984 MatrixLinearNs718.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * sumAbsSumDef (fun j => abelianHeightsDef_4 (e j) (h_step_hyp_12562 j) γ) (Lr γ matrixLinearDef_1328) s) := by
  induction B generalizing i l Ll with
  | zero => exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_216 (by simp) fun _ _ => by simp [sumAbsSumDef]
  | succ B ih =>
    have hsg : card MatrixLinearNs1282 = card O * card T := by rw [Fintype.card_congr (e 0), Fintype.card_prod]
    have h_eq_hyp_4658 : ∀ z a b, WittSubspaceNs1200 0 (i + k) (h_step_hyp_12562 0 z a b) := by simpa using matrix_linear_eq_lem_662 0
    have h0 := H 0 _ _ _ _ ((core_arithmetic_prop_lem_1218 (e 0) (R := fun γ x => sumAbsSumDef (fun j => abelianHeightsDef_4 (e j.succ) (LinearRecurrenceNs142
        j.succ) γ) (Lr γ x))
      e1 (fun γ x s => core_arithmetic_prop_lem_3884 (fun j _ _ => matrix_linear_eq_lem_9940 _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => core_arithmetic_le_lem_4076 hS (fun j _ _ => convexMeasureDef_106 _ _ _ _) (polynomial_rings_not_lem_24 γ x) s) hΓ hS).mono (Nat.le_add_right
          _ _)
      (by rw [add_one_mul] at hc; linarith))
    simp only [Fin.val_zero, zero_mul, add_zero] at h0
    have h1 := h0.congr (fun x y => by simp only [sum_eq_lem_1544, sum_eq_lem_1442])
      (A' := fun xl matrixLinearDef_1328 => abs_le_lem_984 MatrixLinearNs718.H i (∑ γ, ∑ s, Ll γ xl s * sumAbsSumDef (fun j => abelianHeightsDef_4 (e j) (LinearRecurrenceNs142 j) γ)
          (Lr γ matrixLinearDef_1328) s))
      (B' := fun xl matrixLinearDef_1328 => abs_le_lem_984 MatrixLinearNs718.H (i + k) (∑ γ, ∑ s', (∑ s, Ll γ xl s * abelianHeightsDef_4 (e 0) (h_step_hyp_12562 0) γ s s')
          *
        sumAbsSumDef (fun j => abelianHeightsDef_4 (e j.succ) (LinearRecurrenceNs142 j.succ) γ) (Lr γ matrixLinearDef_1328) s')) fun x y =>
            by simp only [sum_eq_lem_1544]
    have ih' := ih (i := i + k) (l := g + l + m) (e := fun j => e j.succ) (LinearRecurrenceNs142 := fun j => LinearRecurrenceNs142 j.succ)
      (h_step_hyp_12562 := fun j => h_step_hyp_12562 j.succ) (Ll := fun γ x s' => ∑ s, Ll γ x s * abelianHeightsDef_4 (e 0) (h_step_hyp_12562 0) γ s s')
      (fun j => by
        have := H j.succ
        rwa [Fin.val_succ, show i + (j.1 + 1) * k = i + k + j.1 * k by ring] at this)
      (fun γ x s' => WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun s _ => ((e1 γ x s).mono le_rfl (Nat.le_add_right i k)).mul (h_eq_hyp_4658 _ _
          _))
      (fun γ x s => (e2 γ x s).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => (matrix_linear_eq_lem_9940 j.succ z a b).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => by
        have := matrix_linear_eq_lem_662 j.succ z a b
        rwa [Fin.val_succ, show i + (j.1 + 1 + 1) * k = i + k + (j.1 + 1) * k by ring] at this)
      (fun γ x s' => (sum_prod_le_lem_34 _ _).trans ((sum_le_lem_386 hS fun s =>
        matrix_linear_le_lem_518 (n1 γ x s) (polynomial_rings_le_lem_1608 0 _ _ _)).trans_eq (by rw [add_assoc])))
      (fun j => convexMeasureDef_106 j.succ) (fun j => polynomial_rings_le_lem_1608 j.succ) (by rw [add_one_mul] at hc; linarith)
    rw [show i + (B + 1) * k = i + k + B * k by ring, show (B + 1) * k = k + B * k by ring]
    have hρ := MatrixLinearNs718.core_arithmetic_le_lem_5680 h (Nat.le_add_right (i + k) (B * k))
    have hY : (k : ℝ) * MatrixLinearNs718.ρ h (i + k) * ↑(card (Γ × O)) * card T / 2 ^ MatrixLinearNs718.Δ ≤
        k * MatrixLinearNs718.ρ h (i + k + B * k) * card Γ * card MatrixLinearNs1282 / 2 ^ MatrixLinearNs718.Δ :=
      calc _ = (k * (card Γ * card MatrixLinearNs1282) / 2 ^ MatrixLinearNs718.Δ : ℝ) * MatrixLinearNs718.ρ h (i + k) := by
            rw [Fintype.card_prod, hsg]; push_cast; ring
        _ ≤ (k * (card Γ * card MatrixLinearNs1282) / 2 ^ MatrixLinearNs718.Δ : ℝ) * MatrixLinearNs718.ρ h (i + k + B * k) := by gcongr
        _ = _ := by ring
    refine ((h1.trans ih').congr (fun _ _ => rfl) fun x y => by simp only [sum_eq_lem_1442]).mono
      ((add_le_add hY le_rfl).trans_eq ?_)
    push_cast
    ring
end

theorem core_arithmetic_prop_lem_2636 {MatrixLinearNs718 : Frame} {Γ MatrixLinearNs1282 O T prop_fld_274 IsArtinGaloisExistsPred466 : Type} [Fintype Γ] [Fintype MatrixLinearNs1282] [Fintype O] [Fintype
    T] [Fintype prop_fld_274]
    [Fintype IsArtinGaloisExistsPred466] {B h i k c m g : ℕ} (e : Fin B → (MatrixLinearNs1282 ≃ O × T)) (Ll : Γ → prop_fld_274 → MatrixLinearNs1282 → ConvexMeasureNs1494) (Lr : Γ → IsArtinGaloisExistsPred466
        → MatrixLinearNs1282 → ConvexMeasureNs1494)
    (LinearRecurrenceNs142 h_step_hyp_12562 : Fin B → Γ × O × O → T → T → ConvexMeasureNs1494) (H : ∀ j, CoreArithmeticNs1732 MatrixLinearNs718 h (i + j.1 * k) k c (LinearRecurrenceNs142 j) (h_step_hyp_12562 j))
    (e1 : ∀ γ x s, WittSubspaceNs1200 0 i (Ll γ x s)) (e2 : ∀ γ x s, WittSubspaceNs1200 0 i (Lr γ x s)) (matrix_linear_eq_lem_9940 : ∀ j z a b, WittSubspaceNs1200 0 i (LinearRecurrenceNs142
        j z a b))
    (matrix_linear_eq_lem_662 : ∀ j z a b, WittSubspaceNs1200 0 (i + (j.1 + 1) * k) (h_step_hyp_12562 j z a b))
    (n1 : ∀ γ x s, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (Ll γ x s) ≤ 2 ^ m) (polynomial_rings_not_lem_24 : ∀ γ x s, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (Lr γ x s) ≤ 2 ^ m)
    (convexMeasureDef_106 : ∀ j z a b, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (LinearRecurrenceNs142 j z a b) ≤ 2 ^ m) (polynomial_rings_le_lem_1608 : ∀ j z a b, norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (h_step_hyp_12562 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card MatrixLinearNs1282 ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    MatrixLinearExpansionNs MatrixLinearNs718.s h (B * k) (B * k * MatrixLinearNs718.ρ h (i + B * k) * card Γ * card MatrixLinearNs1282 / 2 ^ MatrixLinearNs718.Δ)
      (fun xl matrixLinearDef_1328 => abs_le_lem_984 MatrixLinearNs718.H i (poly_eq_lem_2 e Ll Lr LinearRecurrenceNs142 xl matrixLinearDef_1328))
      fun xl matrixLinearDef_1328 => abs_le_lem_984 MatrixLinearNs718.H (i + B * k) (poly_eq_lem_2 e Ll Lr h_step_hyp_12562 xl matrixLinearDef_1328) := by
  refine (core_arithmetic_prop_lem_2942 e Ll Lr LinearRecurrenceNs142 h_step_hyp_12562 H e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 n1 polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 hΓ hS
    (le_trans (by rw [add_mul]; omega) hc)).congr (fun x y => ?_) fun x y => ?_ <;>
    simp only [poly_eq_lem_2, ← sum_prod_eq_lem_52, abelianHeightsDef_4]

def card_le_of_mvpoly_poly_lem_20 {R : Type} [Fintype R] (convexMeasureDef_462 : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | convexMeasureDef_462 r = some j ∧ κ r = 1}

structure CoreArithmeticStruct58 where
  MatrixLinearNs718 : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def CoreArithmeticLawsNs (p : CoreArithmeticStruct58) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → ConvexMeasureNs1494) (convexMeasureDef_462 : R → Option (ℕ ×
    Bool))
    (V : (R → F) → X → ConvexMeasureNs1494) : Prop :=
  (∀ r j, convexMeasureDef_462 r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → ConvexMeasureNs1494, (∀ x, WittSubspaceNs1200 0 p.i₀ (L x)) →
    ∑ x, norm_integral_eq_of_measurable_lem p.MatrixLinearNs718.D (L x) ≤ 2 ^ p.c →
    TensorLiouvilleNs68 (2 * k / 2 ^ p.MatrixLinearNs718.s) (abs_le_lem_984 p.MatrixLinearNs718.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (abs_le_lem_984 p.MatrixLinearNs718.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace CoreArithmeticLawsNs
variable {p : CoreArithmeticStruct58} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → ConvexMeasureNs1494}
  {convexMeasureDef_462 : R → Option (ℕ × Bool)} {V : (R → F) → X → ConvexMeasureNs1494}
lemma core_arithmetic_eq_lem_114 (f : X → ConvexMeasureNs1494) : CoreArithmeticLawsNs p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  simpa [card_le_of_mvpoly_poly_lem_20, propIndicator] using TensorLiouvilleNs68.core_arithmetic_eq_lem_114 le_rfl (abs_le_lem_984 p.MatrixLinearNs718.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
lemma core_arithmetic_eq_lem_36 (H : CoreArithmeticLawsNs p k f convexMeasureDef_462 V) (hF : p.MatrixLinearNs718.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, WittSubspaceNs1200 0 (p.i₀ +
    k) (V κ x)) :
    CoreArithmeticLawsNs p (k + 1) f convexMeasureDef_462 V := by
  refine ⟨fun r j hr => (H.1 r j hr).imp_right Nat.lt_succ_of_lt, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := hF.contNormDef (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, tensor_liouville_eq_lem_582 abelianHeightsDef_260 ?_ (complexAnalyticDef_38.trans complexAnalyticDef_128)]
  · exact (H.2 Q hQ L hL hn).mono (by gcongr; omega)
  · exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun x _ => ((hL x).mono le_rfl (Nat.le_add_right _ _)).mul
      (WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun κ _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun q _ => he _ _))
private lemma abs_eq_lem_60 {U B : Type} [Fintype U] [Fintype B] (convexMeasureDef_462 : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    card_le_of_mvpoly_poly_lem_20 (Sum.elim convexMeasureDef_462 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 :=
              by
  rcases j with ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩
  simp only [card_le_of_mvpoly_poly_lem_20, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr]
  congr 1
  by_cases h : mvpolyPolyDef_950 = n
  · subst h; simp [ite_and, -sum_boole]
  · simp [h, Ne.symm h]
private lemma abs_sum_iff_lem_4 {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, convexMeasureDef_462 r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 (Sum.elim convexMeasureDef_462 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤
        σ) ↔
      (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have h0 : ∀ q c, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (fun r => ω q (.inl r)) (n, c) = 0 := fun q c =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have hc : ∀ c, ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} = #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) =
      1} :=
    fun c => by simp only [card_filter, Fintype.sum_prod_type]
  simp only [abs_eq_lem_60, sum_add_distrib]
  constructor
  · intro H'
    refine ⟨fun j => le_self_add.trans (H' j), fun c => ?_⟩
    simpa [h0, hc] using H' (n, c)
  · rintro ⟨h1, h2⟩ ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩
    by_cases hj : mvpolyPolyDef_950 = n
    · subst hj; simpa [h0, hc] using h2 core_arithmetic_eq_lem_9840
    · simpa [hj] using h1 (mvpolyPolyDef_950, core_arithmetic_eq_lem_9840)
theorem matrix_linear_eq_lem_192 (H : CoreArithmeticLawsNs p k f convexMeasureDef_462 V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t :
    TensorLiouvilleNs32}
    (hF : p.MatrixLinearNs718.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → ConvexMeasureNs1494) (I : (R → F) → X → A → U →
        Prop)
    (g : (R → F) → X → A → U → tensorLiouvilleDef_140 → ConvexMeasureNs1494) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → ConvexMeasureNs1494)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, propIndicator (I κ x a u))
    (hM : ∀ κ x a, WittSubspaceNs1200 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, norm_integral_eq_of_measurable_lem p.MatrixLinearNs718.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, CoreArithmeticNs1322 p.MatrixLinearNs718.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, propIndicator (∀ c, b (.inl c) = propIndicator (s = some c)) *
        g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.MatrixLinearNs718.s ≤ p.h) (ht : t.MatrixLinearNs364 p.h
        (p.Q * u) p.σ) :
    CoreArithmeticLawsNs p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim convexMeasureDef_462 fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω
          (.inr (u, b)) := by
  refine ⟨fun r j hr => ?_, fun Q _ hQ L hL h_le_hyp_7124 => ?_⟩
  · rcases r with r | ⟨u, c | b⟩ <;> simp at hr
    · exact (H.1 r j hr).imp_right Nat.lt_succ_of_lt
    · subst hr; simp
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := hF.contNormDef (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  have hl : ∀ r j, convexMeasureDef_462 r = some j → j.1 < p.i₀ + k := fun r j h => (H.1 r j h).2
  have hS : ∀ (x : Q → X) (κ : Q → R → F) (α : Q → A),
      ∑ st : Q × U → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 p.σ st) * ∏ v, g (κ v.1) (x v.1) (α v.1) v.2 (st v) =
        ∑ β : Q × U → Bool ⊕ B → F, propIndicator (∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
          ∏ v, g' (κ v.1) (x v.1) (α v.1) v.2 (β v) := fun x κ α =>
    abs_prod_le_of_sum_lem_2 p.σ _ _ (fun v s => hg' _ _ _ _ s) fun v b => hz _ _ _ _ b
  have hO : ∀ x : Q → X, ∑ ω : Q → R ⊕ U × (Bool ⊕ B) → F,
      propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 (Sum.elim convexMeasureDef_462 fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ =>
              none) (ω q) j
        ≤ p.σ) * ∏ q, ∑ a, M (fun r => ω q (.inl r)) (x q) a *
          ∏ u, g' (fun r => ω q (.inl r)) (x q) a u (fun b => ω q (.inr (u, b))) =
      ∑ κ : Q → R → F, ∑ β : Q × U → Bool ⊕ B → F, propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ p.σ) * propIndicator (∀ c,
          #{v : Q × U | β v (.inl c) = 1} ≤ p.σ) *
        ∑ α : Q → A, ∏ q, (M (κ q) (x q) (α q) * ∏ u, g' (κ q) (x q) (α q) u (β (q, u))) := fun x =>
            by
    rw [← sum_eq_lem_398]
    refine sum_congr rfl fun ω _ => ?_
    rw [abs_sum_iff_lem_4 hl, ← tensor_liouville_eq_zero_lem_10, ← sum_prod_eq_lem_138]
  refine (TensorLiouvilleNs68.trans (ε' := 2 / 2 ^ p.MatrixLinearNs718.s) (H.2 Q hQ L hL h_le_hyp_7124) ?_).mono (le_of_eq
      (by push_cast; ring))
  convert sum_prod_prop_lem_6 (D := p.MatrixLinearNs718.D) (H := p.MatrixLinearNs718.H) (s := p.MatrixLinearNs718.s) (σ := p.σ) (u := p.Q * u) (c := p.c + p.Q
      * m)
      (p := t) (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * (propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (y.2.1 q)
          j ≤ p.σ) *
        ∏ q, M (y.2.1 q) (y.1 q) (y.2.2 q)))
      (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
      (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128
      (fun y => ((hL y.1).mono le_rfl (Nat.le_add_right _ _)).mul
        ((TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun q _ => hM _ _ _)))
      (by
        rw [Fintype.sum_prod_type]
        dsimp only
        refine sum_le_lem_392 (L := L) (M := fun x (z : (Q → R → F) × (Q → A)) =>
          propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (z.1 q) j ≤ p.σ) * ∏ q, M (z.1 q) (x q) (z.2 q)) h_le_hyp_7124 fun x => ?_
        refine (sum_le_sum fun z _ => ?_).trans (prod_le_of_sum_lem_4 (M := fun q κ a => M κ (x q) a) hQ
            fun q => hn (x q))
        exact card_le_of_matrix_lem_6.trans ((mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 _ _) (convex_measure_le_lem_1518 _)).trans
            (abs_prod_le_lem_24 _ _)))
      (fun y v => hg _ _ _ _) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht using 2
  · simp only [hV, ← sum_prod_eq_lem_138, prod_mul_distrib, mul_sum, Fintype.sum_prod_type,
      Fintype.prod_prod_type,
      mul_assoc]
  · simp only [Fintype.sum_prod_type, hS, hO, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun κ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_prod_type]
    ring
theorem rw (H : CoreArithmeticLawsNs p k f convexMeasureDef_462 V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h
    c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → ConvexMeasureNs1494) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, WittSubspaceNs1200 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, norm_integral_eq_of_measurable_lem p.MatrixLinearNs718.D (M z a b y) ≤ 2 ^ m) (hc
        : c + m ≤ p.c) :
    CoreArithmeticNs1732 p.MatrixLinearNs718 h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  intro _ _ _ _ n PolynomialRingsNs2010 hC
  refine MatrixLinearExpansionNs.matrix_le_lem_214 (hC.core_arithmetic_le_lem_1876 p.MatrixLinearNs718 h _ k) fun x y => ?_
  have := H.2 Q hQ (IsSumEqPred38 (fun q : (Z × T × T) × Y => PolynomialRingsNs2010 x y q.1.1 q.1.2.1 q.1.2.2 * M q.1.1
      q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (sum_eq_lem_1510 (fun q => (hC.tensor_liouville_eq_lem _ _ _ _ _).mul (he _ _ _ _)) _)
    ((sum_le_lem_750 _ _).trans ((hC.core_arithmetic_le_of_sum_lem_2 hn x y).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [sum_le_lem_772, sum_le_lem_772] at this
  rwa [core_arithmetic_prop_of_sum_lem_124, core_arithmetic_prop_of_sum_lem_124]
end CoreArithmeticLawsNs

end
end PlacedTensorLiouville.PlaquetteModels
