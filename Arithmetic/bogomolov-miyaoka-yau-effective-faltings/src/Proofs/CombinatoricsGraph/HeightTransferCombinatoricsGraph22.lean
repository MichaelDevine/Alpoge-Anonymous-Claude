module

public import Proofs.CombinatoricsGraph.HeightTransferCombinatoricsGraphEq

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.HeightTransfer
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J WittSubspaceNs754 L : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype L] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ)
  (e₄ : WittSubspaceNs754 ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def combinatoricsGraphDef_22 (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev CombinatoricsGraphNs436 (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma combinatorics_graph_eq_lem_4930 {κ : Type} (ρ : J × (Bool ⊕ WittSubspaceNs754) → κ) (o : κ) (y : J) {v : (κ → F) → J → F} {u : (κ → F) → F}
    (core_arithmetic_eq_lem_15176 : ∀ j, LinearRecurrenceNs152 (v · j)) (hu : LinearRecurrenceNs152 u) (ψ : CombinatoricsGraphNs436 D → F) : TensorLiouvilleNs122 (8 * 2 ^ combinatoricsGraphDef_22 D) fun z => propIndicator (z o =
      ψ ((IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 fun p => z (ρ p)) D y, fun s => v z ((matrix_linear_eq_lem_120 g D s)⁻¹ y)), polynomial_rings_eq_lem_72 (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, LinearRecurrenceNs152 f → CoreArithmeticNs818 1 f := fun ⟨i, φ, h⟩ => funext h ▸ CoreArithmeticNs818.mvpoly_poly_eq_lem i φ
  have t : ∀ j, CoreArithmeticNs818 2 fun z : κ → F => polynomial_rings_eq_lem_72 (fun p => z (ρ p)) j := fun j => (CoreArithmeticNs818.polynomialRingsDef_42 _).IsCoreArithmeticEqPred2 (.polynomialRingsDef_42 _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (combinatorics_graph_eq_lem_2992 g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have tensorLiouvilleDef_128 := combinatorics_graph_eq_lem_1354 fun s => (f s ((matrix_linear_eq_lem_120 g D s)⁻¹ y)).IsCoreArithmeticEqPred2 (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (tensorLiouvilleDef_128.IsCoreArithmeticEqPred2 (combinatorics_graph_eq_lem_1354 fun s => l (core_arithmetic_eq_lem_15176 ((matrix_linear_eq_lem_120 g D s)⁻¹ y))) Prod.mk).IsCoreArithmeticEqPred2
    ((t y).IsCoreArithmeticEqPred2 ((l (core_arithmetic_eq_lem_15176 y)).IsCoreArithmeticEqPred2 (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact core_arithmetic_prop_lem_3440 (((CoreArithmeticNs818.polynomialRingsDef_42 o).IsCoreArithmeticEqPred2 view fun a b => propIndicator (a = b)).mono (by simp [combinatoricsGraphDef_22]; omega))

def CombinatoricsGraphNs436.norm_ne_zero_of_deriv_inj_lem {D : ℕ} (b : Bool) (p : CombinatoricsGraphNs436 D) : Prop := cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def CombinatoricsGraphNs436.IsSumLtPred {D : ℕ} (b : Bool) (p : CombinatoricsGraphNs436 D) : F := cond b (propIndicator (p.2.1 true) * p.2.2.1) (IsCoreArithmeticExistsPred526 p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ WittSubspaceNs754) → ι) (ρ' : J × L → ι)

lemma combinatorics_graph_eq_lem_3348 : CoreArithmeticNs2252 (card (Bool × J) * (8 * 2 ^ combinatoricsGraphDef_22 D))
    fun (z : ι → F) (p : Bool × J) => propIndicator (norm_ne_zero_of_deriv_inj_lem g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.witt_subspace_exists_lem_2
  exact tensor_liouville_eq_lem_960 (card_eq_lem_458 fun p : Bool × J => combinatorics_graph_eq_lem_4930 g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => propIndicator (u.norm_ne_zero_of_deriv_inj_lem p.1)) fun z => core_arithmetic_eq_lem_7614 funext_iff

lemma combinatorics_graph_eq_lem_2186 (hk : card J < 2 ^ n) (r : Bool × J → ι) : CoreArithmeticNs2252 (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => normDef_18 n (matrix_linear_le_lem_368 (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.witt_subspace_exists_lem_2
  refine tensor_liouville_eq_lem_960 (card_eq_lem_458 fun b => tensor_liouville_eq_lem_648 (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .polynomialRingsDef_42 _) fun _ _ => .polynomialRingsDef_42 _) fun z => core_arithmetic_eq_lem_7614 ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact abs_le_lem_134 ((card_le_univ _).trans_lt hk),
    fun h => congrFun (core_arithmetic_eq_lem_9354 h)⟩

def matrix_linear_mem_lem_2650 (c : J × (Bool ⊕ WittSubspaceNs754) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : MatrixLinearNs1324 (t + 1) L → F :=
  Sum.elim (mvpoly_poly_eq_lem_10 g D e₄ e₅ c ν j) fun p => IsSumLtPred g D c (fun y => z (y, p.2)) p.1 j

lemma combinatorics_graph_eq_lem_2288 (r : Bool → J → Fin n → ι) : CoreArithmeticNs2252 (card (J × MatrixLinearNs1324 (t + 1) L) * (8 * 2 ^ combinatoricsGraphDef_22 D))
    fun (z : ι → F) (p : J × MatrixLinearNs1324 (t + 1) L) =>
      matrix_linear_mem_lem_2650 g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.witt_subspace_exists_lem_2
  let κ := ι ⊕ J × MatrixLinearNs1324 (t + 1) L
  refine tensor_liouville_eq_lem_960 (card_eq_lem_458 ?_) fun z => core_arithmetic_eq_lem_7614 funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact combinatorics_graph_eq_lem_4930 g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => propIndicator (u.2.1 true ∨ u.norm_ne_zero_of_deriv_inj_lem true)
  · refine i.cases (combinatorics_graph_eq_lem_4930 g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => propIndicator (u.norm_ne_zero_of_deriv_inj_lem b)) fun j => ?_
    exact combinatorics_graph_eq_lem_4930 g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => core_arithmetic_eq_lem_1482 e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (core_arithmetic_eq_lem_1482 e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.norm_ne_zero_of_deriv_inj_lem b then u.2.2.2 else u.IsSumLtPred b
  · exact combinatorics_graph_eq_lem_4930 g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .polynomialRingsDef_42 (.inl (ρ' (y, i.2)))) (.const 0)
      (CombinatoricsGraphNs436.IsSumLtPred i.1)

lemma combinatorics_graph_eq_lem_2328 [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × MatrixLinearNs1324 (t + 1) L → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) :
    TensorLiouvilleNs122 (card J * (50 * 2 ^ combinatoricsGraphDef_22 D * (n + card (MatrixLinearNs1324 (t + 1) L) + 1)) + s) fun z : ι → F => Φ (Sum.elim z fun p =>
      matrix_linear_mem_lem_2650 g D e₄ e₅ (fun p => z (ρ p)) (combinatoricsGraphDef_88 g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  have f := (combinatorics_graph_eq_lem_3348 g D ρ).use ((combinatorics_graph_eq_lem_2186 hk Sum.inr).use
    ((combinatorics_graph_eq_lem_2288 g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use
      (tensor_liouville_eq_lem_614 h (Sum.map (fun i => .inl (.inl i)) id))))
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, core_arithmetic_iff_lem_890]; congr!
  · have n0 : 1 ≤ card J := Fintype.card_pos
    have sqrtNormIntegralDef : 1 ≤ 2 ^ combinatoricsGraphDef_22 D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ combinatoricsGraphDef_22 D = a, card (MatrixLinearNs1324 (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le sqrtNormIntegralDef
    ring_nf
    omega

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
