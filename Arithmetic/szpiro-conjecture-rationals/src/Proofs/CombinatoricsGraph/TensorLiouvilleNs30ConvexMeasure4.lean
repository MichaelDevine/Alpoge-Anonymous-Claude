module

public import Proofs.TensorLiouville.TensorLiouvilleNs30CoreArithmeticNs2402

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G IsCoreArithmeticEqPred2670 MatrixLinearNs1586 L Y P : Type} [Fintype H] [Fintype G] [Fintype IsCoreArithmeticEqPred2670] [Fintype MatrixLinearNs1586] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def convexMeasureDef_4 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure CombinatoricsGraphNs932 (H G MatrixLinearNs1586 L Y : Type) where
  MatrixLinearNs2504 : ((CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) ⊕ H × L → F) → ConvexMeasureNs1494
  zmodDef_386 : H → ((CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) ⊕ L ⊕ (Bool × G) × Y → F) → ConvexMeasureNs1494
  good : ∀ c y, c fail ≠ 1 → MatrixLinearNs2504 (Sum.elim c y) = 1

variable (T : CombinatoricsGraphNs932 H G MatrixLinearNs1586 L Y) (fl : G → Equiv.Perm H)

def CombinatoricsGraphNs932.core_arithmetic_eq_lem_17920 (c : CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F) (x : H × L → F) (u : (H × G) × Y → F) : ConvexMeasureNs1494 :=
  T.MatrixLinearNs2504 (Sum.elim c x) * ∏ v, T.zmodDef_386 v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (convexMeasureDef_4 fl v p.1, p.2)))
def CombinatoricsGraphNs932.core_arithmetic_eq_lem_23790 (κ : ℕ) (s : tensorLiouvilleDef_140) (X : IsCoreArithmeticEqPred2670 → H × L → F) : ConvexMeasureNs1494 :=
  ∑ c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F, propIndicator (TensorLiouvilleNs76 κ s c) * ∏ b, ∑ u, T.core_arithmetic_eq_lem_17920 fl (c b) (X b) u

def CombinatoricsGraphNs932.zmodZmodDef_58 (c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F) (sl : Fin (2 * κ) → H × L → F) : ConvexMeasureNs1494 :=
  ∑ y : IsCoreArithmeticEqPred2670 × H × L → F, propIndicator ((∀ q : IsCoreArithmeticEqPred2670 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = convexMeasureDef_48 (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.MatrixLinearNs2504 (Sum.elim (c b) fun p => y (b, p))

lemma CombinatoricsGraphNs932.combinatorics_graph_prop_lem_834 {c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F} (h : TensorLiouvilleNs76 κ none c) (X : IsCoreArithmeticEqPred2670 → H × L → F) :
    T.zmodZmodDef_58 (κ := κ) c (fun i => convexMeasureDef_48 (fun b => c b fail = 1) X i) = ∏ b, T.MatrixLinearNs2504 (Sum.elim (c b) (X b)) := by
  let := Val.witt_subspace_exists_lem_2
  let y₀ : IsCoreArithmeticEqPred2670 × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key : ∀ y : IsCoreArithmeticEqPred2670 × H × L → F, ((∀ q : IsCoreArithmeticEqPred2670 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i : Fin (2 * κ),
      convexMeasureDef_48 (fun b => c b fail = 1) X i = convexMeasureDef_48 (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq : c q.1 fail = 1
      · have hlt : artinGaloisDef_56 (fun b => c b fail = 1) q.1 < 2 * κ :=
          (abs_lt_lem_484 (S := fun b => c b fail = 1) hq).trans_le (by convert h.abs_le_lem_312)
        have := h2 ⟨_, hlt⟩
        rw [tensor_liouville_exists_lem_44 (S := fun b => c b fail = 1) hq, tensor_liouville_exists_lem_44 (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold convexMeasureDef_48
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [CombinatoricsGraphNs932.zmodZmodDef_58, key, sum_exists_lem_338]
  refine prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev CoreArithmeticNs1872 (κ : ℕ) (H IsCoreArithmeticEqPred2670 MatrixLinearNs1586 L P : Type) := IsCoreArithmeticEqPred2670 × (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : CoreArithmeticNs1872 κ H IsCoreArithmeticEqPred2670 MatrixLinearNs1586 L P)
def CombinatoricsGraphNs932.matrix_linear_exists_of_poly_lem (Θ : P → F) : ConvexMeasureNs1494 :=
  propIndicator (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (propIndicator (TensorLiouvilleNs76 κ none fun b k => Θ (e (.inl (b, k)))) *
    T.zmodZmodDef_58 (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def CombinatoricsGraphNs932.coreArithmeticDef_22 (v : H) (Θ : P → F) (x : IsCoreArithmeticEqPred2670 → L → F) (w : IsCoreArithmeticEqPred2670 → (Bool × G) × Y → F) : ConvexMeasureNs1494 :=
  propIndicator (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = convexMeasureDef_48 (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.zmodDef_386 v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma CombinatoricsGraphNs932.ring (X : IsCoreArithmeticEqPred2670 → H × L → F) :
    ∑ u : IsCoreArithmeticEqPred2670 → (H × G) × Y → F, ∑ Θ : P → F, T.matrix_linear_exists_of_poly_lem e Θ *
      ∏ v, T.coreArithmeticDef_22 e v Θ (fun b l => X b (v, l)) (fun b p => u b (convexMeasureDef_4 fl v p.1, p.2)) = T.core_arithmetic_eq_lem_23790 fl κ none X := by
  rw [sum_comm]
  let Φ : (IsCoreArithmeticEqPred2670 × (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) ⊕ Fin (2 * κ) × H × L → F) → ConvexMeasureNs1494 := fun a =>
    propIndicator (∀ i : Fin (2 * κ), (fun p => a (.inr (i, p))) = convexMeasureDef_48 (fun b => a (.inl (b, fail)) = 1) X i) *
      (propIndicator (TensorLiouvilleNs76 κ none fun b k => a (.inl (b, k))) * T.zmodZmodDef_58 (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u : IsCoreArithmeticEqPred2670 → (H × G) × Y → F, ∏ b, ∏ v, T.zmodDef_386 v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (convexMeasureDef_4 fl v p.1, p.2))))
  have h1 : ∀ Θ : P → F, ∑ u : IsCoreArithmeticEqPred2670 → (H × G) × Y → F, T.matrix_linear_exists_of_poly_lem e Θ *
      ∏ v, T.coreArithmeticDef_22 e v Θ (fun b l => X b (v, l)) (fun b p => u b (convexMeasureDef_4 fl v p.1, p.2)) =
      propIndicator (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * Φ fun a => Θ (e a) := fun Θ => by
    simp only [CombinatoricsGraphNs932.matrix_linear_exists_of_poly_lem, CombinatoricsGraphNs932.coreArithmeticDef_22, Φ, prod_mul_distrib, prod_eq_lem_438, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, core_arithmetic_eq_lem_7614 (p := ∀ (v : H) (i : Fin (2 * κ)), _) (q := ∀ i : Fin (2 * κ),
      (fun p => Θ (e (.inr (i, p)))) = convexMeasureDef_48 (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa : ∀ (S : IsCoreArithmeticEqPred2670 → Prop) i v l, convexMeasureDef_48 S (fun b l => X b (v, l)) i l = convexMeasureDef_48 S X i (v, l) := fun S i v l => by
        unfold convexMeasureDef_48; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [sum_exists_of_inj_lem_2 0 e e.injective Φ, sum_eq_lem_2580, CombinatoricsGraphNs932.core_arithmetic_eq_lem_23790, ← sum_eq_lem_208]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [sum_eq_lem_208 fun sl : Fin (2 * κ) → H × L → F => propIndicator (∀ i : Fin (2 * κ), sl i =
    convexMeasureDef_48 (fun b => c (b, fail) = 1) X i) * (propIndicator (TensorLiouvilleNs76 κ none fun b k => c (b, k)) * T.zmodZmodDef_58 (fun b k => c (b, k)) sl * _)]
  simp only [← funext_iff (g := fun i : Fin (2 * κ) => convexMeasureDef_48 (fun b => c (b, fail) = 1) X i), sum_exists_lem_338]
  by_cases hc : TensorLiouvilleNs76 κ none fun b k => c (b, k)
  · rw [T.combinatorics_graph_prop_lem_834 hc, mul_assoc, sum_prod_eq_lem_138 fun b (u : (H × G) × Y → F) => ∏ v, T.zmodDef_386 v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (convexMeasureDef_4 fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [CombinatoricsGraphNs932.core_arithmetic_eq_lem_17920, mul_sum]
  · simp only [core_arithmetic_eq_zero_lem_742 hc, zero_mul]

def ComplexAnalyticNs122 (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma sum_prod_eq_lem_176 {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : ComplexAnalyticNs122 fl) (i₀ : G) (f : H → Z → ConvexMeasureNs1494) :
    ∑ θ : H × G → Z, ∏ v, (propIndicator (∀ p, θ (convexMeasureDef_4 fl v p) = θ (convexMeasureDef_4 fl v (false, i₀))) * f v (θ (convexMeasureDef_4 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y : Z) (_ : H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra coeff_ne_zero_of_val_lem
  have h1 : ∀ v p, θ (convexMeasureDef_4 fl v p) = θ (v, i₀) := fun v =>
    prod_eq_lem_388 (left_ne_zero_of_mul fun h0 => coeff_ne_zero_of_val_lem (prod_eq_zero (mem_univ v) h0))
  have h2 : ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [convexMeasureDef_4, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
