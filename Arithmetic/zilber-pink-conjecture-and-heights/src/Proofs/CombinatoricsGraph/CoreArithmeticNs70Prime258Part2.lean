module
public import Proofs.CoreArithmetic.CoreArithmeticNs70CoreArithmeticNs170Part2
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExistsPart2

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
lemma inj_lt_lem_36 : (primeDef_258 : X → ℕ).Injective :=
  Fin.val_injective.comp (Fintype.equivFin X).injective
lemma combinatorics_graph_lt_lem_472 (z : X) : primeDef_258 z < card X :=
  (Fintype.equivFin X z).isLt

def IsCombinatoricsGraphIffPred18 (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, MatrixLinearNs1560 (primeDef_258 y) (a (ρ y)) (a y)

lemma combinatorics_graph_iff_lem_422 (ρ : Equiv.Perm X) : (∀ y i, IsCombinatoricsGraphIffPred18 ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, MatrixLinearNs1560 (primeDef_258 y) (b (ρ y)) (b y)) ↔ b = IsCombinatoricsGraphIffPred18 ρ) ∧
    ∀ y z, IsCombinatoricsGraphIffPred18 ρ y 0 = IsCombinatoricsGraphIffPred18 ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, hlt, hiff, huniq, -, -⟩ := combinatorics_graph_eq_lem_26 ρ⁻¹ primeDef_258 inj_lt_lem_36 combinatorics_graph_lt_lem_472
  have key : ∀ b : X → Fin 3 → ℕ, (∀ y, MatrixLinearNs1560 (primeDef_258 y) (b (ρ y)) (b y)) ↔ b = a := by
    intro b
    rw [← hiff b]
    constructor
    · intro h y; simpa using h (ρ⁻¹ y)
    · intro h y; simpa using h (ρ y)
  have hl : IsCombinatoricsGraphIffPred18 ρ = a := (key _).1 (Classical.epsilon_spec (p := fun a => ∀ y, MatrixLinearNs1560 (primeDef_258 y) (a (ρ y)) (a y))
    ⟨a, (key a).2 rfl⟩)
  subst hl
  have hL := (key (IsCombinatoricsGraphIffPred18 ρ)).2 rfl
  have sum_eq_lem_1714 : ∀ n y, IsCombinatoricsGraphIffPred18 ρ y 1 = n → ∃ s, ρ.SameCycle y s ∧ IsCombinatoricsGraphIffPred18 ρ s 1 = 0 ∧ IsCombinatoricsGraphIffPred18 ρ s 0 = IsCombinatoricsGraphIffPred18 ρ y 0 := by
    intro n
    induction n with
    | zero => exact fun y h => ⟨y, .refl _ _, h, rfl⟩
    | succ n ih =>
      intro y hy
      obtain ⟨h0, -, h2, h3⟩ := hL y
      by_cases e : IsCombinatoricsGraphIffPred18 ρ y 0 = primeDef_258 y
      · have := (h2 e).1; omega
      obtain ⟨s, hs, hs1, hs0⟩ := ih (ρ y) (by have := (h3 e).1; omega)
      exact ⟨s, (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).trans hs, hs1, hs0.trans h0.symm⟩
  refine ⟨hlt, key, fun y z h => ?_⟩
  obtain ⟨s, hs, hs1, hs0⟩ := sum_eq_lem_1714 _ y rfl
  obtain ⟨t, ht, core_arithmetic_eq_lem_1284, matrix_linear_exists_lem_1318⟩ := sum_eq_lem_1714 _ z rfl
  obtain rfl : s = t := huniq s t (by rw [hs0, matrix_linear_exists_lem_1318, h]) (by rw [hs1, core_arithmetic_eq_lem_1284])
  exact hs.trans ht.symm

omit [Fintype X] in
lemma combinatorics_graph_ne_lem_36 {μ σ : X → X} (hμ : μ.Involutive) (h_ne_hyp_436 : ∀ z, μ z ≠ z) (h_ne_hyp_80 : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => h_ne_hyp_436 z h.symm
  | one => exact fun z h => h_ne_hyp_80 z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ', Function.iterate_succ] at h
    simp only [Function.comp_apply] at h
    have h' := congrArg σ (hμ.injective h)
    rw [hσ] at h'
    exact ih (μ (σ z)) (by rw [h', hμ])

def fourCycleEndpoints (μ σ : X → X) (z : X) : F := propIndicator (IsCombinatoricsGraphIffPred18 (μ ∘ σ) z 0 < IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ z) 0)

lemma combinatorics_graph_eq_lem_5464 {μ σ : X → X} (hμ : μ.Involutive) (h_ne_hyp_436 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (h_ne_hyp_80 : ∀ z, σ z ≠ z)
    (z : X) : fourCycleEndpoints μ σ (μ z) = fourCycleEndpoints μ σ z + 1 ∧ fourCycleEndpoints μ σ (σ z) = fourCycleEndpoints μ σ z + 1 := by
  let ρ : Equiv.Perm X := (hσ.toPerm σ).trans (hμ.toPerm μ)
  obtain ⟨-, hiff, mvpoly_poly_supp_mem_lem_114⟩ := combinatorics_graph_iff_lem_422 ρ
  have hL := (hiff (IsCombinatoricsGraphIffPred18 ρ)).2 rfl
  change (∀ y, MatrixLinearNs1560 (primeDef_258 y) (IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ (σ y))) (IsCombinatoricsGraphIffPred18 (μ ∘ σ) y)) at hL
  have inv : ∀ y, IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ (σ y)) 0 = IsCombinatoricsGraphIffPred18 (μ ∘ σ) y 0 := fun y => (hL y).1.symm
  have abelian_heights_lt_lem_46 : IsCombinatoricsGraphIffPred18 (μ ∘ σ) z 0 ≠ IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨k, -, hk⟩ := (mvpoly_poly_supp_mem_lem_114 z (μ z) h).exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hk
    exact combinatorics_graph_ne_lem_36 hμ h_ne_hyp_436 h_ne_hyp_80 hσ k z hk
  have e1 : IsCombinatoricsGraphIffPred18 (μ ∘ σ) (σ z) 0 = IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ z) 0 := by rw [← inv (σ z), hσ]
  have e2 := inv z
  simp only [fourCycleEndpoints, hμ z, e1, e2]
  rcases lt_or_gt_of_ne abelian_heights_lt_lem_46 with h | h
  · rw [core_arithmetic_eq_zero_lem_194 h, core_arithmetic_eq_zero_lem_742 (lt_asymm h)]; exact ⟨by decide, by decide⟩
  · rw [core_arithmetic_eq_zero_lem_742 (lt_asymm h), core_arithmetic_eq_zero_lem_194 h]; exact ⟨by decide, by decide⟩

private lemma combinatorics_graph_iff_lem_240 {κ : Type} [Nonempty κ] {w e : ℕ} (he : e < 2 ^ w) {a b : (κ → F) → Fin 3 → Fin w → F}
    {c : (κ → F) → F} (ha : ∀ j t, LinearRecurrenceNs152 (a · j t)) (hb : ∀ j t, LinearRecurrenceNs152 (b · j t)) (hc : LinearRecurrenceNs152 c) :
    IsTensorLiouvilleEqPred58 (311 * w + 52) fun y => propIndicator ((c y = 1 ↔ matrixDef_726 (a y 0) < e) ∧ matrixDef_726 (a y 0) = matrixDef_726 (b y 0) ∧
      ((c y = 1 → matrixDef_726 (a y 1) = matrixDef_726 (b y 1) + 1 ∧ matrixDef_726 (b y 2) = matrixDef_726 (a y 2) + 1) ∧
        (¬ c y = 1 → matrixDef_726 (a y 0) = e ∧ matrixDef_726 (a y 1) = 0 ∧ matrixDef_726 (b y 2) = 0))) := by
  have lc : ∀ r : F, LinearRecurrenceNs152 fun _ : κ → F => r := fun r => ⟨Classical.arbitrary κ, fun _ => r, fun _ => rfl⟩
  have IsConvexMeasureExistsPred82 : matrixDef_726 (normDef_18 w 0) = 0 := abs_le_lem_134 (by positivity)
  have abs_sum_le_lem_246 : (0 : F).val = 0 := rfl
  have hv1 : (1 : F).val = 1 := rfl
  have coeff_ne_zero_of_val_lem : ¬ (0 : F) = 1 := by decide
  have add : ∀ (p q : (κ → F) → Fin w → F) (k : ℕ) (r : F), k < 2 ^ w → (∀ t, LinearRecurrenceNs152 (p · t)) → (∀ t, LinearRecurrenceNs152 (q · t)) →
      IsTensorLiouvilleEqPred58 (6 * w + 1) fun y => propIndicator (matrixDef_726 (p y) = matrixDef_726 (q y) + k + r.val) := fun p q k r hk hp hq =>
    tensor_liouville_eq_lem_960 (TensorLiouvilleStruct14 w (a := q) (b := fun _ => normDef_18 w k) (c := p) (ci := fun _ => r) hq (fun t => lc _) hp (lc r))
      fun y => by rw [abs_le_lem_134 hk]
  have cmp := TensorLiouvilleNs80.TensorLiouvilleStruct24 w (a := (a · 0)) (b := fun _ => normDef_18 w e) (ci := fun _ => 0) (co := c) (ha 0)
    (fun t => lc _) (lc 0) hc
  have z := fun t => lc (normDef_18 w 0 t)
  have h3 := tensor_liouville_eq_lem_780 (add (a · 1) (b · 1) 0 1 (by positivity) (ha 1) (hb 1))
    (add (b · 2) (a · 2) 0 1 (by positivity) (hb 2) (ha 2))
  have h4 := tensor_liouville_eq_lem_780 (add (a · 0) (fun _ => normDef_18 w 0) e 0 he (ha 0) z)
    (tensor_liouville_eq_lem_780 (add (a · 1) (fun _ => normDef_18 w 0) 0 0 (by positivity) (ha 1) z)
      (add (b · 2) (fun _ => normDef_18 w 0) 0 0 (by positivity) (hb 2) z))
  have hif := core_arithmetic_eq_lem_6644 hc h3 h4
  simp only [core_arithmetic_eq_lem_15616] at hif
  have h0 := add (a · 0) (b · 0) 0 0 (by positivity) (ha 0) (hb 0)
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_780 cmp (tensor_liouville_eq_lem_780 h0 hif)) fun y => core_arithmetic_eq_lem_7614 ?_) (by omega)
  simp only [abs_le_lem_134 he, IsConvexMeasureExistsPred82, abs_sum_le_lem_246, hv1, coeff_ne_zero_of_val_lem, and_false, or_false, Nat.add_zero, Nat.zero_add]

lemma core_arithmetic_lt_lem_158 [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, LinearRecurrenceNs152 (a · i))
    (hb : ∀ i, LinearRecurrenceNs152 (b · i)) : IsTensorLiouvilleEqPred58 (400 * (w + 1)) fun x =>
      propIndicator (MatrixLinearNs1560 e (fun i => matrixDef_726 fun t => b x (i, t)) fun i => matrixDef_726 fun t => a x (i, t)) := by
  have lit : ∀ {g : (ι → F) → F}, LinearRecurrenceNs152 g → LinearRecurrenceNs152 fun y : ι ⊕ Unit → F => g fun i => y (.inl i) := fun {g} hg => by
    obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have hc : LinearRecurrenceNs152 fun y : ι ⊕ Unit → F => y (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (combinatorics_graph_iff_lem_240 he (a := fun y j t => a (fun i => y (.inl i)) (j, t))
    (b := fun y j t => b (fun i => y (.inl i)) (j, t)) (fun j t => lit (ha (j, t))) (fun j t => lit (hb (j, t))) hc)
    (fun x _ => propIndicator (matrixDef_726 (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp only [Fintype.card_unit]; omega)
  have hu : ∀ v : F, u = (fun _ => v) ↔ u () = v := fun v => ⟨fun h => h ▸ rfl, fun h => funext fun _ => h⟩
  simp only [Sum.elim_inl, Sum.elim_inr, MatrixLinearNs1560, hu]
  generalize matrixDef_726 (fun t => a x (0, t)) = PolynomialRingsNs498
  generalize matrixDef_726 (fun t => a x (1, t)) = A1
  generalize matrixDef_726 (fun t => a x (2, t)) = A2
  generalize matrixDef_726 (fun t => b x (0, t)) = constantZero
  generalize matrixDef_726 (fun t => b x (1, t)) = WittSubspaceNs1172
  generalize matrixDef_726 (fun t => b x (2, t)) = SchemesCurvesNs650
  rcases core_arithmetic_eq_zero_lem_560 (u ()) with h | h <;> by_cases hlt : PolynomialRingsNs498 < e <;> simp [h, hlt, propIndicator] <;> omega

private lemma combinatorics_graph_iff_lem_368 {w : ℕ} (hX : card X < 2 ^ w) {μ σ : X → X} (hμ : μ.Involutive) (hσ : σ.Involutive)
    (o : X → F) (b : Fin 3 × X × Fin 3 × Fin w → F) :
    (((∀ z, (fun q : Fin 3 × Fin w => b (1, z, q.1, q.2)) = fun q => b (0, μ z, q.1, q.2)) ∧
        ∀ z, (fun q : Fin 3 × Fin w => b (2, z, q.1, q.2)) = fun q => b (1, σ z, q.1, q.2)) ∧
      ∀ j, MatrixLinearNs1560 (primeDef_258 j) (fun i => matrixDef_726 fun t => b (2, j, i, t)) (fun i => matrixDef_726 fun t => b (0, j, i, t)) ∧
        (o j = 1 ↔ (matrixDef_726 fun t => b (0, j, 0, t)) < (matrixDef_726 fun t => b (1, j, 0, t)) ∨
          (matrixDef_726 fun t => b (0, j, 0, t)) = (matrixDef_726 fun t => b (1, j, 0, t)) ∧ (0 : F) = 1)) ↔
      (b = fun q => normDef_18 w (IsCombinatoricsGraphIffPred18 (μ ∘ σ) (![q.2.1, μ q.2.1, μ (σ q.2.1)] q.1) q.2.2.1) q.2.2.2) ∧
        ∀ z, o z = fourCycleEndpoints μ σ z := by
  obtain ⟨hlt, hiff, -⟩ := combinatorics_graph_iff_lem_422 ((hσ.toPerm σ).trans (hμ.toPerm μ))
  change ∀ y i, IsCombinatoricsGraphIffPred18 (μ ∘ σ) y i < card X at hlt
  change ∀ c : X → Fin 3 → ℕ, (∀ y, MatrixLinearNs1560 (primeDef_258 y) (c (μ (σ y))) (c y)) ↔ c = IsCombinatoricsGraphIffPred18 (μ ∘ σ) at hiff
  have coeff_ne_zero_of_val_lem : ¬ (0 : F) = 1 := by decide
  have hne' : ¬ (1 : F) = 0 := by decide
  have core_arithmetic_eq_lem_15176 : ∀ y i, (matrixDef_726 fun t => normDef_18 w (IsCombinatoricsGraphIffPred18 (μ ∘ σ) y i) t) = IsCombinatoricsGraphIffPred18 (μ ∘ σ) y i :=
    fun y i => abs_le_lem_134 ((hlt y i).trans hX)
  have ho : ∀ z, (o z = 1 ↔ IsCombinatoricsGraphIffPred18 (μ ∘ σ) z 0 < IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ z) 0) ↔ o z = fourCycleEndpoints μ σ z := by
    intro z
    unfold fourCycleEndpoints
    rcases core_arithmetic_eq_zero_lem_560 (o z) with h | h <;> by_cases c : IsCombinatoricsGraphIffPred18 (μ ∘ σ) z 0 < IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ z) 0 <;> simp [h, c, propIndicator, coeff_ne_zero_of_val_lem, hne']
  constructor
  · rintro ⟨⟨f1, f2⟩, core_arithmetic_dvd_lem_44⟩
    have e1 : ∀ z i t, b (1, z, i, t) = b (0, μ z, i, t) := fun z i t => congrFun (f1 z) (i, t)
    have e2 : ∀ z i t, b (2, z, i, t) = b (0, μ (σ z), i, t) :=
      fun z i t => (congrFun (f2 z) (i, t)).trans (e1 _ _ _)
    have hN : (fun z i => matrixDef_726 fun t => b (0, z, i, t)) = IsCombinatoricsGraphIffPred18 (μ ∘ σ) :=
      (hiff _).1 fun y => by simpa only [e2] using (core_arithmetic_dvd_lem_44 y).1
    have h0 : ∀ z i, (fun t => b (0, z, i, t)) = normDef_18 w (IsCombinatoricsGraphIffPred18 (μ ∘ σ) z i) :=
      fun z i => core_arithmetic_eq_lem_9354 (congrFun (congrFun hN z) i)
    refine ⟨funext fun ⟨k, z, i, t⟩ => ?_, fun z => (ho z).1 ?_⟩
    · fin_cases k
      · exact congrFun (h0 z i) t
      · exact (e1 z i t).trans (congrFun (h0 _ i) t)
      · exact (e2 z i t).trans (congrFun (h0 _ i) t)
    · have := (core_arithmetic_dvd_lem_44 z).2
      simp only [e1, congrFun (congrFun hN z) 0, congrFun (congrFun hN (μ z)) 0, coeff_ne_zero_of_val_lem, and_false, or_false] at this
      exact this
  · rintro ⟨rfl, ho'⟩
    refine ⟨⟨fun z => rfl, fun z => rfl⟩, fun j => ⟨?_, ?_⟩⟩
    · show MatrixLinearNs1560 (primeDef_258 j) (fun i => matrixDef_726 fun t => normDef_18 w (IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ (σ j)) i) t)
        (fun i => matrixDef_726 fun t => normDef_18 w (IsCombinatoricsGraphIffPred18 (μ ∘ σ) j i) t)
      simp only [core_arithmetic_eq_lem_15176]
      exact (hiff _).2 rfl j
    · show o j = 1 ↔ (matrixDef_726 fun t => normDef_18 w (IsCombinatoricsGraphIffPred18 (μ ∘ σ) j 0) t) < (matrixDef_726 fun t => normDef_18 w (IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ j) 0) t) ∨
        (matrixDef_726 fun t => normDef_18 w (IsCombinatoricsGraphIffPred18 (μ ∘ σ) j 0) t) = (matrixDef_726 fun t => normDef_18 w (IsCombinatoricsGraphIffPred18 (μ ∘ σ) (μ j) 0) t) ∧ (0 : F) = 1
      simp only [core_arithmetic_eq_lem_15176, coeff_ne_zero_of_val_lem, and_false, or_false]
      exact (ho j).2 (ho' j)

lemma combinatorics_graph_eq_lem_752 [Fintype WittSubspaceNs754] [Fintype coreArithmeticDef_2592] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → WittSubspaceNs754 → F}
    {S : (ι → F) → X → coreArithmeticDef_2592 → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, LinearRecurrenceNs152 (T · z k)) (hS : ∀ z k, LinearRecurrenceNs152 (S · z k))
    (hr : ∀ z, LinearRecurrenceNs152 (r · z)) (hr' : ∀ z, LinearRecurrenceNs152 (r' · z)) (ho : ∀ z, LinearRecurrenceNs152 (o · z)) (μ σ : (ι → F) → X → X) :
    CoreArithmeticNs170 (fun x => CoreArithmeticNs1920 (T x) (r x) (μ x) ∧ CoreArithmeticNs1920 (S x) (r' x) (σ x))
      (20000 * card X * (card WittSubspaceNs754 + card coreArithmeticDef_2592 + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = fourCycleEndpoints (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with hXe | h_le_hyp_13642
  · exact CoreArithmeticNs170.mono (CoreArithmeticNs170.convexMeasureDef_16 (card_eq_lem_458 (s := 0) (p := fun z x => o x z = fourCycleEndpoints (μ x) (σ x) z) fun z => isEmptyElim z)
      fun _ _ => Iff.rfl) (by simp) (fun _ _ => trivial) fun _ _ => Iff.rfl
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · have := Fintype.card_pos (α := X); rw [pow_zero] at hX; omega
    · exact h
  have hB : Nonempty (ι ⊕ Fin 3 × X × Fin 3 × Fin w) := ⟨.inr (0, Classical.arbitrary X, 0, ⟨0, hw⟩)⟩
  have lit : ∀ {g : (ι → F) → F}, LinearRecurrenceNs152 g → LinearRecurrenceNs152 fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => g fun i => y (.inl i) :=
    fun {g} hg => by obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have lb : ∀ q, LinearRecurrenceNs152 fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => y (.inr q) := fun q => ⟨.inr q, id, fun _ => rfl⟩
  have lc : ∀ c : F, LinearRecurrenceNs152 fun _ : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => c :=
    fun c => ⟨Classical.arbitrary _, fun _ => c, fun _ => rfl⟩
  have H1 := core_arithmetic_eq_lem_11720 hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => T fun i => y (.inl i)) (r := fun y => r fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (0, z, q.1, q.2))) (o := fun y z q => y (.inr (1, z, q.1, q.2)))
    (fun z k => lit (hT z k)) (fun z => lit (hr z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => μ fun i => y (.inl i)
  have H2 := core_arithmetic_eq_lem_11720 hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => S fun i => y (.inl i)) (r := fun y => r' fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (1, z, q.1, q.2))) (o := fun y z q => y (.inr (2, z, q.1, q.2)))
    (fun z k => lit (hS z k)) (fun z => lit (hr' z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => σ fun i => y (.inl i)
  have MatrixLinearNs1458 := card_eq_lem_458 fun z => tensor_liouville_eq_lem_780 (core_arithmetic_lt_lem_158 ((combinatorics_graph_lt_lem_472 z).trans hX) (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) q => y (.inr (0, z, q.1, q.2)))
    (b := fun y q => y (.inr (2, z, q.1, q.2))) (fun _ => lb _) (fun _ => lb _))
    (TensorLiouvilleNs80.TensorLiouvilleStruct24 w (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) t => y (.inr (0, z, 0, t))) (b := fun y t => y (.inr (1, z, 0, t)))
      (ci := fun _ => 0) (co := fun y => o (fun i => y (.inl i)) z) (fun _ => lb _) (fun _ => lb _) (lc 0) (lit (ho z)))
  have H := CoreArithmeticNs170.core_arithmetic_eq_lem_264 (P := fun y => CoreArithmeticNs1920 (T fun i => y (.inl i)) (r fun i => y (.inl i)) (μ fun i => y (.inl i)) ∧
      CoreArithmeticNs1920 (S fun i => y (.inl i)) (r' fun i => y (.inl i)) (σ fun i => y (.inl i)))
    (CoreArithmeticNs170.core_arithmetic_eq_lem_264 (CoreArithmeticNs170.mono H1 le_rfl (fun _ h => h.1) fun _ _ => Iff.rfl) (CoreArithmeticNs170.mono H2 le_rfl (fun _ h => h.1.2) fun _ _ => Iff.rfl))
    (CoreArithmeticNs170.convexMeasureDef_16 MatrixLinearNs1458 fun _ _ => Iff.rfl)
  refine CoreArithmeticNs170.mono (CoreArithmeticNs170.elim H (fun x q => normDef_18 w (IsCombinatoricsGraphIffPred18 (μ x ∘ σ x) (![q.2.1, μ x q.2.1, μ x (σ x q.2.1)] q.1) q.2.2.1) q.2.2.2)
    ?_) ?_ (fun _ h => h) fun _ _ => Iff.rfl
  · intro x b hP
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact combinatorics_graph_iff_lem_368 hX (fun z => hP.1.core_arithmetic_eq_lem_6448 z) (fun z => hP.2.core_arithmetic_eq_lem_6448 z) (o x) b
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have h1 : 1 ≤ (w + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have key : card X * (414 * w + 401) ≤ card X * (w + 2) ^ 2 * (8000 * w + 12000) := by
      calc card X * (414 * w + 401) ≤ card X * 1 * (8000 * w + 12000) := by rw [mul_one]; gcongr <;> omega
        _ ≤ _ := by gcongr
    nlinarith [key, Nat.zero_le (card X * (w + 2) ^ 2 * card WittSubspaceNs754), Nat.zero_le (card X * (w + 2) ^ 2 * card coreArithmeticDef_2592)]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
