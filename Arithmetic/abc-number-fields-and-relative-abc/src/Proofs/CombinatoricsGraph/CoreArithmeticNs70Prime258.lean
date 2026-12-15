module

public import Proofs.CoreArithmetic.CoreArithmeticNs70CoreArithmeticNs170
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExists

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {ι X WittSubspaceNs754 coreArithmeticDef_2592 : Type} [Fintype X]

def primeDef_258 (z : X) : ℕ := Fintype.equivFin X z
lemma inj_lt_lem_36 : (primeDef_258 : X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
lemma combinatorics_graph_lt_lem_472 (z : X) : primeDef_258 z < card X := Fin.is_lt _

def IsCombinatoricsGraphIffPred18 (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, MatrixLinearNs1560 (primeDef_258 y) (a (ρ y)) (a y)

lemma combinatorics_graph_iff_lem_422 (ρ : Equiv.Perm X) : (∀ y i, IsCombinatoricsGraphIffPred18 ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, MatrixLinearNs1560 (primeDef_258 y) (b (ρ y)) (b y)) ↔ b = IsCombinatoricsGraphIffPred18 ρ) ∧
    ∀ y z, IsCombinatoricsGraphIffPred18 ρ y 0 = IsCombinatoricsGraphIffPred18 ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := combinatorics_graph_eq_lem_26 ρ⁻¹ primeDef_258 inj_lt_lem_36 combinatorics_graph_lt_lem_472
  have polynomial_rings_le_lem_1128 : ∀ b : X → Fin 3 → ℕ, (∀ y, MatrixLinearNs1560 (primeDef_258 y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => MatrixLinearNs1560 (primeDef_258 (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (polynomial_rings_le_lem_1128 a).2 rfl
  obtain rfl : IsCombinatoricsGraphIffPred18 ρ = a := (polynomial_rings_le_lem_1128 _).1
    (Classical.epsilon_spec (p := fun a : X → Fin 3 → ℕ => ∀ y, MatrixLinearNs1560 (primeDef_258 y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start : ∀ n y, IsCombinatoricsGraphIffPred18 ρ y 1 = n → ∃ u, IsCombinatoricsGraphIffPred18 ρ u 1 = 0 ∧ IsCombinatoricsGraphIffPred18 ρ u 0 = IsCombinatoricsGraphIffPred18 ρ y 0 ∧ ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold MatrixLinearNs1560 at this
      obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, wittMvpolyPolyDef_84.of_apply_right⟩
  refine ⟨a1, polynomial_rings_le_lem_1128, fun y z h => ?_⟩
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact wittMvpolyPolyDef_84.symm.trans v3

omit [Fintype X] in
lemma combinatorics_graph_ne_lem_36 {μ σ : X → X} (hμ : μ.Involutive) (h_ne_hyp_436 : ∀ z, μ z ≠ z) (h_ne_hyp_80 : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => h_ne_hyp_436 z h.symm
  | one => exact fun z h => h_ne_hyp_80 z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]

def fourCycleEndpoints (μ σ : X → X) (z : X) : F := propIndicator (IsCombinatoricsGraphIffPred18 (μ ∘ σ) z 0 < IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ z) 0)

lemma combinatorics_graph_eq_lem_5464 {μ σ : X → X} (hμ : μ.Involutive) (h_ne_hyp_436 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (h_ne_hyp_80 : ∀ z, σ z ≠ z)
    (z : X) : fourCycleEndpoints μ σ (μ z) = fourCycleEndpoints μ σ z + 1 ∧ fourCycleEndpoints μ σ (σ z) = fourCycleEndpoints μ σ z + 1 := by
  obtain ⟨-, a2, a3⟩ := combinatorics_graph_iff_lem_422 (hμ.toPerm * hσ.toPerm)
  have pre : ∀ y, IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ (σ y)) 0 = IsCombinatoricsGraphIffPred18 (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne : IsCombinatoricsGraphIffPred18 (μ ∘ σ) z 0 ≠ IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact combinatorics_graph_ne_lem_36 hμ h_ne_hyp_436 h_ne_hyp_80 hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [fourCycleEndpoints, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]

lemma core_arithmetic_lt_lem_158 [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i))
    (hb : ∀ i, LinearRecurrenceNs152 (b · i)) : IsTensorLiouvilleEqPred58 (400 * (w + 1)) fun x =>
      propIndicator (MatrixLinearNs1560 e (fun i => matrixDef_726 fun t => b x (i, t)) fun i => matrixDef_726 fun t => a x (i, t)) := by
  have v : LinearRecurrenceNs152 fun z : ι ⊕ Unit → F => z (.inr ()) := .polynomialRingsDef_42 _
  have z : ∀ i : Fin w, LinearRecurrenceNs152 fun _ : ι ⊕ Unit → F => (0 : Fin w → F) i := fun _ => .const _
  have c : ∀ i : Fin w, LinearRecurrenceNs152 fun _ : ι ⊕ Unit → F => normDef_18 w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).core_arithmetic_eq_lem_22754 (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).core_arithmetic_eq_lem_22754 (κ := ι ⊕ Unit) Sum.inl
  have test := core_arithmetic_eq_lem_6644 v (tensor_liouville_eq_lem_780 (TensorLiouvilleStruct14 w (B 1) z (A 1) (.const 1)) (TensorLiouvilleStruct14 w (A 2) z (B 2) (.const 1)))
    (tensor_liouville_eq_lem_780 (TensorLiouvilleStruct14 w c z (A 0) (.const 0)) (tensor_liouville_eq_lem_780 (TensorLiouvilleStruct14 w z z (A 1) (.const 0)) (TensorLiouvilleStruct14 w z z (B 2) (.const 0))))
  simp only [core_arithmetic_eq_lem_15616] at test
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780 (TensorLiouvilleStruct14 w (B 0) z (A 0) (.const 0)) (PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 w (A 0) c (.const 0) v)) test)
    (fun x _ => propIndicator (matrixDef_726 (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0 : matrixDef_726 (0 : Fin w → F) = 0 := by simp [inj_sum_eq_lem_4]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, abs_le_lem_134 he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, core_arithmetic_iff_lem_458, MatrixLinearNs1560]
  eta_reduce
  generalize (matrixDef_726 fun t => a x (0, t)) = a0, (matrixDef_726 fun t => a x (1, t)) = a1, (matrixDef_726 fun t => a x (2, t)) = a2,
    (matrixDef_726 fun t => b x (0, t)) = matrix_linear_eq_lem_4104, (matrixDef_726 fun t => b x (1, t)) = mvpoly_poly_eq_lem_1986, (matrixDef_726 fun t => b x (2, t)) = polynomial_rings_eq_lem_4406, (u () = 1) = g
  clear test
  grind

lemma combinatorics_graph_eq_lem_752 [Fintype WittSubspaceNs754] [Fintype coreArithmeticDef_2592] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → WittSubspaceNs754 → F}
    {S : (ι → F) → X → coreArithmeticDef_2592 → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, LinearRecurrenceNs152 (T · z k)) (hS : ∀ z k, LinearRecurrenceNs152 (S · z k))
    (hr : ∀ z, LinearRecurrenceNs152 (r · z)) (hr' : ∀ z, LinearRecurrenceNs152 (r' · z)) (ho : ∀ z, LinearRecurrenceNs152 (o · z)) (μ σ : (ι → F) → X → X) :
    CoreArithmeticNs170 (fun x => CoreArithmeticNs1920 (T x) (r x) (μ x) ∧ CoreArithmeticNs1920 (S x) (r' x) (σ x))
      (20000 * card X * (card WittSubspaceNs754 + card coreArithmeticDef_2592 + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = fourCycleEndpoints (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, tensor_liouville_eq_lem_76, fun x _ => by simp⟩
  have : Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n : Fin 3) (x : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u : ∀ n z i, LinearRecurrenceNs152 (U n · z i) := fun _ _ _ => .polynomialRingsDef_42 _
  have f1 := core_arithmetic_eq_lem_11720 hX.le (fun z k => (hT z k).core_arithmetic_eq_lem_22754 Sum.inl) (fun z => (hr z).core_arithmetic_eq_lem_22754 Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := core_arithmetic_eq_lem_11720 hX.le (fun z k => (hS z k).core_arithmetic_eq_lem_22754 Sum.inl) (fun z => (hr' z).core_arithmetic_eq_lem_22754 Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have linear_recurrence_eq_lem_228 := card_eq_lem_458 fun z => tensor_liouville_eq_lem_780 (core_arithmetic_lt_lem_158 ((combinatorics_graph_lt_lem_472 z).trans hX) (u 0 z) (u 2 z))
    (PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).core_arithmetic_eq_lem_22754 Sum.inl))
  refine (CoreArithmeticNs170.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).core_arithmetic_eq_lem_264 ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).core_arithmetic_eq_lem_264 (CoreArithmeticNs170.convexMeasureDef_16 linear_recurrence_eq_lem_228 fun _ _ => .rfl))) (fun x t => normDef_18 w (IsCombinatoricsGraphIffPred18 (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card WittSubspaceNs754 = k, card coreArithmeticDef_2592 = k'
    have a : n * (w + 1) * 1 ≤ n * (w + 1) * (w + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * k * (w + 2) ^ 2), Nat.zero_le (n * k' * (w + 2) ^ 2),
      Nat.zero_le (n * w * (w + 2) ^ 2), Nat.zero_le (n * (w + 2) ^ 2)]
  obtain ⟨a1, a2, -⟩ := combinatorics_graph_iff_lem_422 (Function.Involutive.toPerm _ h.1.core_arithmetic_eq_lem_6448 * Function.Involutive.toPerm _ h.2.core_arithmetic_eq_lem_6448)
  have h_step_hyp_30586 : ∀ y i, matrixDef_726 (normDef_18 w (IsCombinatoricsGraphIffPred18 (μ x ∘ σ x) y i)) = IsCombinatoricsGraphIffPred18 (μ x ∘ σ x) y i := fun y i => abs_le_lem_134 ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, fourCycleEndpoints, core_arithmetic_iff_lem_458]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1 : ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2 : ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0 : ∀ z i, matrixDef_726 (fun t => b (0, z, i, t)) = IsCombinatoricsGraphIffPred18 (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => matrixDef_726 fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (core_arithmetic_eq_lem_9354 (e0 z i)) t, (e1 ..).trans (congrFun (core_arithmetic_eq_lem_9354 (e0 _ i)) t),
      (e2 ..).trans (congrFun (core_arithmetic_eq_lem_9354 (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, h_step_hyp_30586]
    exact ⟨(a2 _).2 rfl z, h2 z⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
