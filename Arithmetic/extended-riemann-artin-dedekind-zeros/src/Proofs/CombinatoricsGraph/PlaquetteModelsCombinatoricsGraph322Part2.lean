module

public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExistsPart2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic166Part2
public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasureNs88Part2
import Proofs.CombinatoricsGraph.HeightTransferCombinatoricsGraph618Part2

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
variable [Val]

abbrev combinatoricsGraphDef_322 (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def absDef_510 {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F)
    (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def ArtinGaloisNs3102 (D i : ℕ) (p : TensorLiouvilleNs32) (x x' w s q C : ℕ) : Prop :=
  ∀ (J WittSubspaceNs754 : Type) [Fintype J] [Fintype WittSubspaceNs754] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card WittSubspaceNs754 ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ PolynomialRingsNs2010 : ((J × (Bool ⊕ WittSubspaceNs754) ⊕ J × CoreArithmeticNs1946 x' w) ⊕ (J × combinatoricsGraphDef_322 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → ConvexMeasureNs1494,
  TensorLiouvilleNs122 (C * N * (s + w)) PolynomialRingsNs2010 ∧ (∀ z, WittSubspaceNs1200 i (i + 1) (PolynomialRingsNs2010 z) ∧ norm_integral_eq_of_measurable_lem D (PolynomialRingsNs2010 z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ WittSubspaceNs754) → F, convexMeasureDef_100 (fun j k => c (j, k)) →
    ConvexMeasureNs88 D i p (2 * N) (N * (x * w))
      (fun z : J × CoreArithmeticNs1946 x' w → F => propIndicator (∀ a b, IsCoreArithmeticEqPred4 (fun j k => c (j, k)) a b →
        ∀ k, z (a, k) = z (b, k)))
      (fun z y => PolynomialRingsNs2010 (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y) (fun _ y => absDef_510 y) ∧
    (∀ z y, PolynomialRingsNs2010 (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * absDef_510 y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, PolynomialRingsNs2010 (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × combinatoricsGraphDef_322 x → F, CutOutInWeight (fun r : J × CoreArithmeticNs1946 x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, propIndicator (∀ j, y (j, .inl (.inl true)) = α j) *
        (PolynomialRingsNs2010 (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y)

private def polynomialRingsDef_884 (R : Type) : HeightTransfer.PolynomialRingsNs1906 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ HeightTransfer.PolynomialRingsNs1906 R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma combinatorics_graph_nonempty_lem_4 {WittSubspaceNs754 : Type} [Fintype WittSubspaceNs754] {x k τ C w : ℕ} (h1 : card WittSubspaceNs754 ≤ τ)
    (h2 : 2 * k ≤ τ) (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (HeightTransfer.CoreArithmeticNs1872 WittSubspaceNs754 (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1)
      w) := by
  have e {α β : Type} [Fintype α] [Fintype β] (h : card α ≤ card β) : α ↪ β :=
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨e (by simp <;> omega), e (by simp <;> omega), e (by simp <;> omega),
    e (by simp <;> omega), e (by simp <;> omega), (polynomialRingsDef_884 _).trans ((Equiv.refl _).sumCongr
      (Fintype.equivFinOfCardEq (by simp <;> omega))), e (by simp <;> omega), fun _ _ => rfl⟩

private lemma combinatorics_graph_le_lem_222 {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w)
    (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a) (hC : C = 10 ^ 5 * (x + 1) * a) (abelianHeightsDef_260 : C + 99 * τ ≤ w) :
    card (combinatoricsGraphDef_322 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) +
      50 * a * (k + 1 + card (HeightTransfer.MatrixLinearNs1324 (τ + 1 + 1) L) + 1) +
      1000 * (s + card (HeightTransfer.PolynomialRingsNs1906 (Bool ⊕ Fin (2 * x + 1)) ×
        HeightTransfer.coreArithmeticDef_2398 (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (HeightTransfer.CombinatoricsGraphNs720 (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (HeightTransfer.CombinatoricsGraphNs720 (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have h_le_hyp_11112 : 10 ^ 5 * (x + 1) ≤ C := by rw [hC]; exact Nat.le_mul_of_pos_right _ a1
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_option]
  have h_step_hyp_48100 : 4 * x + 10 ≤ 10 * (x + 1) := by omega
  have WittSubspaceNs1172 := Nat.mul_le_mul h_step_hyp_48100 (show τ + C + 2 + w ≤ 3 * w by omega)
  have CoreArithmeticNs626 := Nat.mul_le_mul h_step_hyp_48100 (show 4 * x + 13 + τ + w ≤ 3 * w by omega)
  have hxw : x ≤ x * w := Nat.le_mul_of_pos_right x (by omega)
  have SchemesCurvesNs650 := Nat.mul_le_mul_left a (show k + 2 * τ + 7 + 2 * card L ≤ 2 * ((x + 1) * w) by linarith)
  have h_le_hyp_8244 : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  have hCs : 1000 * s ≤ C * s := Nat.mul_le_mul_right s (by omega)
  have hay : (x + 1) * w ≤ a * ((x + 1) * w) := Nat.le_mul_of_pos_left _ a1
  have hy : 1000 ≤ (x + 1) * w := by linarith [Nat.zero_le (x * w)]
  constructor <;> linarith

private lemma combinatorics_graph_le_lem_538 {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) :
    (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at hq h1 h2 hx
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : (f * (x + 3) * w : ℝ) ≤ N * w / q := by rw [le_div_iff₀ hq]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w),
    (by positivity : (0 : ℝ) ≤ n * w),
    mul_nonneg (by positivity : (0 : ℝ) ≤ f * w) (sub_nonneg.2 hx)]

theorem transfer (x q : ℕ) (hq : 0 < q) :
    ∃ C, ∀ (V : Val) (D i : ℕ) (p : TensorLiouvilleNs32) (x' w s : ℕ), x' ≤ x →
    IsCoreArithmeticExistsPred20 D i p x x' w s → ArtinGaloisNs3102 D i p x x' w s q C := by
  obtain ⟨C, hC⟩ : ∃ C,
      C = 10 ^ 5 * (x + 1) * 2 ^ HeightTransfer.combinatoricsGraphDef_22 (2 * (q * (x + 3)) * (q * (x + 3))) := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, hA1, hA2, val_fld_2980, val_fld_5760, val_fld_918⟩ J WittSubspaceNs754 _ _ N k τ matrix_eq_zero_lem_168 hN hK hk hw => ?_⟩
  have a1 : 1 ≤ 2 ^ HeightTransfer.combinatoricsGraphDef_22 (2 * (q * (x + 3)) * (q * (x + 3))) := Nat.one_le_two_pow
  have val_fld_5610 : 100 * (x + 1) ≤ C := by rw [hC]; nlinarith
  have abelianHeightsDef_260 : C + 99 * τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 99 ≤ C by omega)]
  obtain ⟨E⟩ := combinatorics_graph_nonempty_lem_4 (x := x) hK hk val_fld_5610 abelianHeightsDef_260
  obtain ⟨g, hg⟩ := combinatorics_graph_exists_lem_392 (J := J) (q * (x + 3))
  let g' : ℕ → Equiv.Perm J := fun r =>
    if h : r < 2 * (q * (x + 3)) * (q * (x + 3)) then g ⟨r, h⟩ else 1
  have hg' : ∀ A B : Finset J, card J < q * (x + 3) * #A → card J < q * (x + 3) * #B →
      ∃ r < 2 * (q * (x + 3)) * (q * (x + 3)), ∃ a ∈ A, g' r a ∈ B := fun A B h1 h2 => by
    obtain ⟨r, a, ha, hb⟩ := hg A B h1 h2
    exact ⟨r, r.2, a, ha, by simpa [g', r.2] using hb⟩
  have hk' : card J ≤ 2 ^ k := matrix_eq_zero_lem_168.trans hN
  have hn : card J < 2 ^ (k + 1) := hk'.trans_lt (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self)
  have eL : (card (CoreArithmeticNs1946 x' w) : ℝ) = x' * w := by simp [CoreArithmeticNs1946]
  have hL : card (CoreArithmeticNs1946 x' w) ≤ x * w := by simpa [CoreArithmeticNs1946] using Nat.mul_le_mul_right w hx
  have hH : HeightTransfer.ConvexMeasureReductionNs D i p ((x + 1) * w : ℝ) A := ⟨fun b a θ y h => (val_fld_2980 b a θ y h).1,
    fun b a θ y h => (val_fld_2980 b a θ y h).2, val_fld_5760, fun a => (val_fld_918 a).mono (by rw [eL]; linarith)⟩
  obtain ⟨hs1, det_eq_lem_132⟩ := combinatorics_graph_le_lem_222 (s := s) hL hk a1 hC abelianHeightsDef_260
  refine ⟨E.PolynomialRingsNs2010 g' _ A, (HeightTransfer.combinatorics_graph_prop_lem_860 E g' _ hA1 hk' hn).mono
    ((Nat.mul_le_mul matrix_eq_zero_lem_168 hs1).trans_eq (by ring)) fun _ => rfl, fun z => ?_, fun c hc => ?_⟩
  · exact (HeightTransfer.combinatorics_graph_le_lem_3022 E g' _ hA2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul matrix_eq_zero_lem_168 det_eq_lem_132).trans_eq (by ring)))
  obtain ⟨μ, hμ⟩ := HeightTransfer.combinatorics_graph_exists_lem_270 hc
  refine ⟨(HeightTransfer.combinatorics_graph_eq_lem_4908 E g' _ hk' hn hH hμ).mono (by omega) (Nat.mul_le_mul matrix_eq_zero_lem_168 hL),
    HeightTransfer.combinatorics_graph_le_lem_1094 E g' _ hk' hn hH hμ, HeightTransfer.combinatorics_graph_eq_lem_6336 E g' _ hk' hn hH hμ, fun α => ?_⟩
  refine (HeightTransfer.sum_eq_lem_2454 E g' _ hk' hn hH hμ (by positivity) α).mono ?_
  have := combinatorics_graph_le_lem_538 (w := w) hq hx
    (hμ.abs_le_lem_628 E.e₄ E.e₅ (HeightTransfer.combinatoricsGraphDef_88 g' (2 * (q * (x + 3)) * (q * (x + 3))) c (k + 1)))
    ((hμ.abs_sum_le_of_matrix_det_lem (g := g') hg').trans matrix_eq_zero_lem_168)
  rw [eL]; linarith

end
end PlacedTensorLiouville.PlaquetteModels
