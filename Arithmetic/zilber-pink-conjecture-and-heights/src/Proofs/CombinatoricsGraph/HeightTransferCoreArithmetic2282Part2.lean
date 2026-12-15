module

public import Proofs.CombinatoricsGraph.HeightTransferCombinatoricsGraphNs194Part2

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
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace CombinatoricsGraphNs194
variable (C : CombinatoricsGraphNs194 π)
def coreArithmeticDef_2282 (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev CoreArithmeticNs42 := {p : J × Bool // ¬ C.convexMeasureDef_652 p.2 p.1}
lemma combinatorics_graph_iff_lem_442 (p : J × Bool) : C.coreArithmeticDef_2282 p = p ↔ C.σ p.2 p.1 = p.1 := by
  simp [coreArithmeticDef_2282, Prod.ext_iff]
lemma combinatorics_graph_iff_lem_420 (p : J × Bool) : C.coreArithmeticDef_2282 (C.coreArithmeticDef_2282 p) = p := by
  simp [coreArithmeticDef_2282, C.inv]
lemma derivDef_2 (p : J × Bool) : C.coreArithmeticDef_2282 (C.coreArithmeticDef_2282 p) = p ∧ (C.coreArithmeticDef_2282 p = p → ¬ C.convexMeasureDef_652 p.2 p.1) ∧
    (C.coreArithmeticDef_2282 p ≠ p → (¬ C.convexMeasureDef_652 (C.coreArithmeticDef_2282 p).2 (C.coreArithmeticDef_2282 p).1 ↔ ¬ ¬ C.convexMeasureDef_652 p.2 p.1)) := by
  exact ⟨C.combinatorics_graph_iff_lem_420 p, fun e r => C.combinatorics_graph_iff_lem_166 r ((C.combinatorics_graph_iff_lem_442 p).1 e),
    fun n => not_congr (C.combinatorics_graph_iff_lem_338 (mt (C.combinatorics_graph_iff_lem_442 p).2 n))⟩
def rep (p : J × Bool) : C.CoreArithmeticNs42 :=
  if h : C.convexMeasureDef_652 p.2 p.1 then ⟨C.coreArithmeticDef_2282 p, fun t => (C.combinatorics_graph_iff_lem_338 (C.combinatorics_graph_iff_lem_166 h)).1 t h⟩ else ⟨p, h⟩
lemma combinatorics_graph_eq_lem_5870 (r : C.CoreArithmeticNs42) : C.rep r.1 = r := by
  simp [rep, r.2]
lemma combinatorics_graph_eq_lem_3770 (p : J × Bool) : C.rep (C.coreArithmeticDef_2282 p) = C.rep p := by
  by_cases e : C.coreArithmeticDef_2282 p = p
  · rw [e]
  have t := C.combinatorics_graph_iff_lem_338 (mt (C.combinatorics_graph_iff_lem_442 p).2 e)
  unfold rep
  by_cases r : C.convexMeasureDef_652 p.2 p.1 <;> simp_all [CombinatoricsGraphNs194.coreArithmeticDef_2282, C.inv]
lemma sum_lt_lem_92 (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.coreArithmeticDef_2282 p := by
  unfold rep; split_ifs <;> simp

lemma combinatorics_graph_eq_of_sum_lem_26 {V : Type} [Fintype V] (G : (J × Bool → V) → ConvexMeasureNs1494) :
    ∑ m : J × Bool → V, propIndicator (∀ p, m p = m (C.coreArithmeticDef_2282 p)) * G m =
      ∑ μ : C.CoreArithmeticNs42 → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun μ p => μ (C.rep p)) (fun μ ν e => funext fun r => by
    simpa [C.combinatorics_graph_eq_lem_5870] using congrFun e r.1) _ _ (fun m hm => ?_) fun μ => by simp [C.combinatorics_graph_eq_lem_3770]).symm
  rw [core_arithmetic_eq_zero_lem_742 fun hs => hm ⟨fun r => m r.1, funext fun p => ?_⟩, zero_mul]
  rcases C.sum_lt_lem_92 p with e | e <;> simp [e, ← hs]
end CombinatoricsGraphNs194

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
  (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (ConvexMeasureNs1100 R w ⊕ Bool × L → F) → ConvexMeasureNs1494) (c : J → Option (Bool × Fin τ) → F)

def core_arithmetic_eq_lem_23790 (x : J × Bool × L → F) (y : (J × PolynomialRingsNs1906 R) × coreArithmeticDef_2398 R τ w → F) : ConvexMeasureNs1494 :=
  ∏ j, CombinatoricsGraphNs1088 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def matrixLinearDef_28 (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def CombinatoricsGraphNs194.idealIdealDef (C : CombinatoricsGraphNs194 π) (m : J × Bool → ConvexMeasureNs1100 R w → F) : (J × PolynomialRingsNs1906 R) × coreArithmeticDef_2398 R τ w → F :=
  core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def CombinatoricsGraphNs194.IsConvexMeasureExistsPred2 (C : CombinatoricsGraphNs194 π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : ConvexMeasureNs1100 R w → F) : ConvexMeasureNs1494 :=
  if C.coreArithmeticDef_2282 r = r then propIndicator (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.coreArithmeticDef_2282 r) r)))

def IsCombinatoricsGraphNeZeroPred10 : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma combinatorics_graph_eq_zero_lem_402 (h2 : IsCombinatoricsGraphNeZeroPred10 A) {g g' m x} (h : coreArithmeticDef_1732 A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  have t0 := (core_arithmetic_eq_zero_lem_560 _).resolve_right t
  unfold coreArithmeticDef_1732 at h
  split_ifs at h
  iterate 2 exact h2 _ (m ∘ Sum.inl) (m ∘ Sum.inr) x (by rwa [Sum.elim_comp_inl_inr]) j i t0
  rw [(prod_eq_lem_388 h).1]; rfl

lemma combinatorics_graph_iff_lem_38 (hk : card J ≤ 2 ^ k) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (y : (J × PolynomialRingsNs1906 R) × coreArithmeticDef_2398 R τ w → F)
    (m : J → Bool × ConvexMeasureNs1100 R w → F) :
    (∀ j, IsCoreArithmeticPropPred34 e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun H => funext fun p => (H p.1.1).1 (p.1.2, p.2), ?_⟩
  rintro rfl j
  refine ⟨fun _ => rfl, ?_, fun t p => ?_⟩
  · simpa [funext (C.combinatorics_graph_le_lem_302 hk j _)] using (C.convexMeasureDef_462 C.a).2 rfl (π⁻¹ j)
  · have : π⁻¹ j = j := Equiv.Perm.inv_eq_iff_eq.2 (h.idle j t).symm
    simp [CombinatoricsGraphNs194.u, this]

theorem sum_eq_lem_20 (hk : card J ≤ 2 ^ k) (h2 : IsCombinatoricsGraphNeZeroPred10 A) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (x y) :
    core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y = ∑ v, ∑ m : J × Bool → ConvexMeasureNs1100 R w → F, propIndicator (∀ p, m p = m (C.coreArithmeticDef_2282 p)) *
      (propIndicator (y = C.idealIdealDef e₁ e₂ e₃ c m) *
        ∏ p, coreArithmeticDef_1732 A (propIndicator (C.convexMeasureDef_652 p.2 p.1)) (propIndicator (C.convexMeasureDef_652 p.2 (C.σ p.2 p.1))) (m p) (matrixLinearDef_28 x v p)) := by
  simp only [core_arithmetic_eq_lem_23790, CombinatoricsGraphNs1088, Fintype.prod_sum, Finset.sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_eq_lem_208]
  · refine Fintype.sum_congr _ _ fun v => ?_
    rw [tensor_liouville_eq_of_sum_lem_14]
    refine Fintype.sum_congr _ _ fun m => ?_
    simp only [coreArithmeticDef_22, prod_mul_distrib, prod_eq_lem_438, Sum.elim_inl, Sum.elim_inr, C.combinatorics_graph_eq_lem_4164 hk,
      Bool.cond_true, Bool.cond_false, Fintype.prod_prod_type, matrixLinearDef_28, CombinatoricsGraphNs194.idealIdealDef]
    rw [core_arithmetic_eq_lem_7614 (combinatorics_graph_iff_lem_38 e₁ e₂ e₃ hk h C y _),
      mul_comm (propIndicator (∀ p : J × Bool, m p = m (C.coreArithmeticDef_2282 p)))]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
    rw [prod_eq_lem_388 (left_ne_zero_of_mul z), combinatorics_graph_eq_lem_1276 e₁ e₂ e₃ hk h C _ fun s j i l t => combinatorics_graph_eq_zero_lem_402 h2
      (prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul z) j (mem_univ _)) s
        (mem_univ _)) i l t]
    exact core_arithmetic_eq_lem_7614 ⟨fun H p => funext fun q => H p.2 p.1 q, fun H s j q => congrFun (H (j, s)) q⟩
  · intro U hU
    refine Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun M _ => ?_
    by_contra n
    have ok := fun j => prod_eq_lem_388 (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul n) j (mem_univ j)))
    have hy : y = core_arithmetic_le_lem_12 e₁ e₂ e₃ c U M := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact hU (combinatorics_graph_eq_lem_1044 e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2)
      (hy ▸ right_ne_zero_of_mul n))

lemma combinatorics_graph_prop_of_prod_lem_8 (C : CombinatoricsGraphNs194 π) (μ : C.CoreArithmeticNs42 → ConvexMeasureNs1100 R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, coreArithmeticDef_1732 A (propIndicator (C.convexMeasureDef_652 p.2 p.1)) (propIndicator (C.convexMeasureDef_652 p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.CoreArithmeticNs42, C.IsConvexMeasureExistsPred2 A X r (μ r) := by
  rw [prod_pair C.derivDef_2]
  refine Finset.prod_congr (by ext; simp) fun r _ => ?_
  rw [C.combinatorics_graph_eq_lem_3770, C.combinatorics_graph_eq_lem_5870]
  have z : (0 : F) ≠ 1 := by decide
  by_cases e : C.coreArithmeticDef_2282 r.1 = r.1
  · simp [coreArithmeticDef_1732, CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, e, (C.combinatorics_graph_iff_lem_442 _).1 e, r.2, z, funext_iff]
  · have e' : C.σ r.1.2 r.1.1 ≠ r.1.1 := mt (C.combinatorics_graph_iff_lem_442 _).2 e
    simp [coreArithmeticDef_1732, CombinatoricsGraphNs194.IsConvexMeasureExistsPred2, CombinatoricsGraphNs194.coreArithmeticDef_2282, e', r.2, z, C.combinatorics_graph_iff_lem_338 e', C.inv, Prod.ext_iff, mul_comm]

theorem combinatorics_graph_prop_of_sum_prod_lem_8 (hk : card J ≤ 2 ^ k) (h2 : IsCombinatoricsGraphNeZeroPred10 A) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (x)
    (G : ((J × PolynomialRingsNs1906 R) × coreArithmeticDef_2398 R τ w → F) → ConvexMeasureNs1494) : ∑ y, G y * (core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y) =
      ∑ v, ∑ μ : C.CoreArithmeticNs42 → ConvexMeasureNs1100 R w → F, G (C.idealIdealDef e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.CoreArithmeticNs42, C.IsConvexMeasureExistsPred2 A (matrixLinearDef_28 x v) r (μ r) := by
  simp only [sum_eq_lem_20 e₁ e₂ e₃ hk h2 h C, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun v => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (propIndicator (_ = _)), sum_exists_lem_338]
  simp only [mul_left_comm (G _), C.combinatorics_graph_eq_of_sum_lem_26, combinatorics_graph_prop_of_prod_lem_8]

lemma combinatorics_graph_eq_lem_2732 (hk : card J ≤ 2 ^ k) (h2 : IsCombinatoricsGraphNeZeroPred10 A) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) {x y}
    (n : core_arithmetic_eq_lem_23790 e₁ e₂ e₃ A c x y * CoreArithmeticInjNs2 y ≠ 0) :
    ∃ m : J × Bool → ConvexMeasureNs1100 R w → F, (∀ p, m p = m (C.coreArithmeticDef_2282 p)) ∧ y = C.idealIdealDef e₁ e₂ e₃ c m := by
  rw [sum_eq_lem_20 e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, prod_eq_lem_388 (left_ne_zero_of_mul n), prod_eq_lem_388 (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma sum_eq_lem_1820 (C : CombinatoricsGraphNs194 π) (x : J × Bool × L → F) :
    (propIndicator (∀ y i, x (y, false, i) = x (π y, true, i)) : ConvexMeasureNs1494) =
      ∑ v, propIndicator (∀ p i, matrixLinearDef_28 x v p (false, i) = matrixLinearDef_28 x v (C.coreArithmeticDef_2282 p) (true, i)) := by
  refine (sum_eq_lem_2162 (fun v H y i => ?_) fun H => ⟨fun q => x (C.σ false q.1, false, q.2),
    ?_, fun v H' => funext fun q => ?_⟩).symm
  · simpa [matrixLinearDef_28, CombinatoricsGraphNs194.coreArithmeticDef_2282, C.comp] using (H (y, false) i).trans (H (C.σ false y, true) i)
  · rintro ⟨y, _ | _⟩ i <;> simp [matrixLinearDef_28, CombinatoricsGraphNs194.coreArithmeticDef_2282, C.inv, H, ← C.comp]
  · simpa [matrixLinearDef_28, CombinatoricsGraphNs194.coreArithmeticDef_2282, C.inv] using (H' (C.σ false q.1, false) q.2).symm

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
