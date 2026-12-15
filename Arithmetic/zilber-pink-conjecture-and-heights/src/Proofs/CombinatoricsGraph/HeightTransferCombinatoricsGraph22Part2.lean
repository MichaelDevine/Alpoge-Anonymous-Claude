module

public import Proofs.CombinatoricsGraph.HeightTransferCombinatoricsGraphEqPart2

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
variable {J WittSubspaceNs754 L : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype L] {t n : ℕ}
  (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : WittSubspaceNs754 ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def combinatoricsGraphDef_22 (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev CombinatoricsGraphNs436 (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma combinatorics_graph_eq_lem_4930 {κ : Type} (ρ : J × (Bool ⊕ WittSubspaceNs754) → κ) (o : κ) (y : J) {v : (κ → F) → J → F}
    {u : (κ → F) → F} (core_arithmetic_eq_lem_15176 : ∀ j, LinearRecurrenceNs152 (v · j)) (hu : LinearRecurrenceNs152 u) (ψ : CombinatoricsGraphNs436 D → F) :
    TensorLiouvilleNs122 (8 * 2 ^ combinatoricsGraphDef_22 D) fun z => propIndicator (z o = ψ ((IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 fun p => z (ρ p)) D y,
      fun s => v z ((matrix_linear_eq_lem_120 g D s)⁻¹ y)), polynomial_rings_eq_lem_72 (fun p => z (ρ p)) y, v z y, u z)) := by
  have lit : ∀ f : (κ → F) → F, LinearRecurrenceNs152 f → CoreArithmeticNs818 1 f := by
    rintro f ⟨i, φ, h⟩
    rw [funext h]
    exact CoreArithmeticNs818.mvpoly_poly_eq_lem i φ
  have h_step_hyp_46168 (j : J) : CoreArithmeticNs818 2 fun z : κ → F => polynomial_rings_eq_lem_72 (fun p => z (ρ p)) j :=
    (CoreArithmeticNs818.polynomialRingsDef_42 (ρ (j, .inl true))).IsCoreArithmeticEqPred2 (CoreArithmeticNs818.polynomialRingsDef_42 (ρ (j, .inl false)))
      fun a b c => a = 1 ∧ (b = 1 ↔ c = true)
  have hfr (r : Fin (D + 1)) (j : J) := (combinatorics_graph_eq_lem_2992 g h_step_hyp_46168 r j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) r.is_le))
  have h_step_hyp_60428 := combinatorics_graph_eq_lem_1354 fun r => (hfr r ((matrix_linear_eq_lem_120 g D r)⁻¹ y)).IsCoreArithmeticEqPred2 (hfr r y)
    fun a b => a.1 false ∧ a.2 ∧ b.2 ∧ (r.1 ≠ D → b.1 true)
  have hvs := combinatorics_graph_eq_lem_1354 fun s : Fin (D + 1) => lit _ (core_arithmetic_eq_lem_15176 ((matrix_linear_eq_lem_120 g D s)⁻¹ y))
  refine core_arithmetic_prop_lem_3440 (((CoreArithmeticNs818.polynomialRingsDef_42 o).IsCoreArithmeticEqPred2 ((h_step_hyp_60428.IsCoreArithmeticEqPred2 hvs Prod.mk).IsCoreArithmeticEqPred2 ((h_step_hyp_46168 y).IsCoreArithmeticEqPred2
    ((lit _ (core_arithmetic_eq_lem_15176 y)).IsCoreArithmeticEqPred2 (lit _ hu) Prod.mk) Prod.mk) Prod.mk) fun a w => propIndicator (a = ψ w)).mono ?_)
  exact le_of_eq (by simp [combinatoricsGraphDef_22]; ring)

def CombinatoricsGraphNs436.norm_ne_zero_of_deriv_inj_lem {D : ℕ} (b : Bool) (p : CombinatoricsGraphNs436 D) : Prop :=
  cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def CombinatoricsGraphNs436.IsSumLtPred {D : ℕ} (b : Bool) (p : CombinatoricsGraphNs436 D) : F :=
  cond b (propIndicator (p.2.1 true) * p.2.2.1) (IsCoreArithmeticExistsPred526 p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ WittSubspaceNs754) → ι) (ρ' : J × L → ι)

lemma combinatorics_graph_eq_lem_3348 : CoreArithmeticNs2252 (card (Bool × J) * (8 * 2 ^ combinatoricsGraphDef_22 D))
    fun (z : ι → F) (p : Bool × J) => propIndicator (norm_ne_zero_of_deriv_inj_lem g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.witt_subspace_exists_lem_2
  exact tensor_liouville_eq_lem_960 (card_eq_lem_458 fun p : Bool × J => combinatorics_graph_eq_lem_4930 g D (fun q => .inl (ρ q)) (.inr p) p.2
    (fun _ => .const 0) (.const 0) fun w => propIndicator (CombinatoricsGraphNs436.norm_ne_zero_of_deriv_inj_lem p.1 w))
    fun x => core_arithmetic_eq_lem_7614 funext_iff

lemma combinatorics_graph_eq_lem_2186 (hk : card J < 2 ^ n) (r : Bool × J → ι) :
    CoreArithmeticNs2252 (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) =>
      normDef_18 n (matrix_linear_le_lem_368 (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.witt_subspace_exists_lem_2
  refine tensor_liouville_eq_lem_960 (card_eq_lem_458 fun b => tensor_liouville_eq_lem_648 (act := fun x j => x (.inl (r (b, j))))
    (r := fun x t k => x (.inr (b, t, k))) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    fun x => core_arithmetic_eq_lem_7614 ?_
  simp only [funext_iff, Prod.forall]
  exact ⟨fun h b t => (congrArg matrixDef_726 (funext (h b t))).trans
      (abs_le_lem_134 ((card_le_univ _).trans_lt hk)),
    fun h b t k => congrFun (core_arithmetic_eq_lem_9354 (h b t)) k⟩

def matrix_linear_mem_lem_2650 (c : J × (Bool ⊕ WittSubspaceNs754) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) :
    MatrixLinearNs1324 (t + 1) L → F :=
  Sum.elim (mvpoly_poly_eq_lem_10 g D e₄ e₅ c ν j) fun p => IsSumLtPred g D c (fun y => z (y, p.2)) p.1 j

lemma combinatorics_graph_eq_lem_2288 (r : Bool → J → Fin n → ι) : CoreArithmeticNs2252 (card (J × MatrixLinearNs1324 (t + 1) L) * (8 * 2 ^ combinatoricsGraphDef_22 D))
    fun (z : ι → F) (p : J × MatrixLinearNs1324 (t + 1) L) =>
      matrix_linear_mem_lem_2650 g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.witt_subspace_exists_lem_2
  refine tensor_liouville_eq_lem_960 (card_eq_lem_458 fun p => ?_) fun x => core_arithmetic_eq_lem_7614 funext_iff
  have coreArithmeticDef_584 := combinatorics_graph_eq_lem_4930 g D (κ := ι ⊕ J × MatrixLinearNs1324 (t + 1) L) fun q => .inl (ρ q)
  obtain ⟨j, (_ | ⟨b, i⟩) | ⟨b, l⟩⟩ := p
  · exact coreArithmeticDef_584 _ j (fun _ => .const 0) (.const 0)
      fun w => propIndicator (w.2.1 true ∨ CombinatoricsGraphNs436.norm_ne_zero_of_deriv_inj_lem true w)
  · cases i using Fin.cases with
    | zero =>
      exact coreArithmeticDef_584 _ j (fun _ => .const 0) (.const 0)
        fun w => propIndicator (CombinatoricsGraphNs436.norm_ne_zero_of_deriv_inj_lem b w)
    | succ i =>
      exact coreArithmeticDef_584 _ j (fun y => core_arithmetic_eq_lem_1482 e₄ (fun k => .inl (ρ (y, .inr k))) i)
        (core_arithmetic_eq_lem_1482 e₅ (fun k => .inl (r b j k)) i)
        fun w => if CombinatoricsGraphNs436.norm_ne_zero_of_deriv_inj_lem b w then w.2.2.2 else CombinatoricsGraphNs436.IsSumLtPred b w
  · exact coreArithmeticDef_584 _ j (fun y => LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (ρ' (y, l)))) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (j, .inr (b, l))))
      (CombinatoricsGraphNs436.IsSumLtPred b)

lemma combinatorics_graph_eq_lem_2328 [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × MatrixLinearNs1324 (t + 1) L → F) → ConvexMeasureNs1494}
    (h : TensorLiouvilleNs122 s Φ) : TensorLiouvilleNs122 (card J * (50 * 2 ^ combinatoricsGraphDef_22 D * (n + card (MatrixLinearNs1324 (t + 1) L) + 1)) + s)
      fun z : ι → F => Φ (Sum.elim z fun p => matrix_linear_mem_lem_2650 g D e₄ e₅ (fun p => z (ρ p))
        (combinatoricsGraphDef_88 g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  refine ((combinatorics_graph_eq_lem_3348 g D ρ).use <| (combinatorics_graph_eq_lem_2186 hk fun q => .inr q).use <|
    (combinatorics_graph_eq_lem_2288 g D e₄ e₅ (fun q => .inl (.inl (ρ q))) (fun q => .inl (.inl (ρ' q)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use <|
    tensor_liouville_eq_lem_614 h (Sum.elim (fun i => .inl (.inl (.inl i))) .inr)).mono ?_
    fun z => congrArg Φ <| funext fun i => by
      cases i <;> simp [combinatoricsGraphDef_88, matrix_linear_le_lem_368, artinGaloisDef_56, core_arithmetic_iff_lem_890]
      congr 1
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := J))
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := combinatoricsGraphDef_22 D))
    rw [hc, hm]
    ring_nf
    omega

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
