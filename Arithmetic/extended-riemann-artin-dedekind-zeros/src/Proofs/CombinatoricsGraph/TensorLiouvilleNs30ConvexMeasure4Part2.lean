module
public import Proofs.TensorLiouville.TensorLiouvilleNs30CoreArithmeticNs2402Part2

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
  classical
  let _ : Val := Val.witt_subspace_exists_lem_2
  have key : ∀ y : IsCoreArithmeticEqPred2670 × H × L → F, ((∀ q : IsCoreArithmeticEqPred2670 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
      ∀ i : Fin (2 * κ), convexMeasureDef_48 (fun b => c b fail = 1) X i = convexMeasureDef_48 (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔
      y = fun q => if c q.1 fail = 1 then X q.1 q.2 else 0 := by
    intro y
    constructor
    · rintro ⟨h0, hp⟩
      funext q
      obtain ⟨b, p⟩ := q
      by_cases hb : c b fail = 1
      · have hi := hp ⟨artinGaloisDef_56 (fun b => c b fail = 1) b, (abs_lt_lem_484 (S := fun b => c b fail = 1) hb).trans_le (by convert h.abs_le_lem_312)⟩
        simp only [tensor_liouville_exists_lem_44 (S := fun b => c b fail = 1) hb] at hi
        simp [hb, hi]
      · simp [hb, h0 (b, p) hb]
    · rintro rfl
      refine ⟨fun q hq => by simp [hq], fun i => funext fun p => ?_⟩
      rw [core_arithmetic_iff_lem_356, core_arithmetic_iff_lem_356]
      exact congrFun (core_arithmetic_eq_lem_14994 fun j hj => by simp [hj]) _
  simp only [CombinatoricsGraphNs932.zmodZmodDef_58, key, sum_exists_lem_338]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp [hb]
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
  classical
  let _ : Val := Val.witt_subspace_exists_lem_2
  let Ψ : (IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F) → (Fin (2 * κ) → H × L → F) → ConvexMeasureNs1494 := fun c sl =>
    propIndicator (sl = fun i : Fin (2 * κ) => convexMeasureDef_48 (fun b => c b fail = 1) X i) * (propIndicator (TensorLiouvilleNs76 κ none c) * (T.zmodZmodDef_58 c sl *
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.zmodDef_386 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (convexMeasureDef_4 fl v p.1, p.2)))))
  have hS : ∀ (S : IsCoreArithmeticEqPred2670 → Prop) (sl : Fin (2 * κ) → H × L → F),
      (∀ v : H, ∀ i : Fin (2 * κ), (fun l => sl i (v, l)) = convexMeasureDef_48 S (fun b l => X b (v, l)) i) ↔
        sl = fun i : Fin (2 * κ) => convexMeasureDef_48 S X i := by
    intro S sl
    simp only [funext_iff, core_arithmetic_iff_lem_356, Prod.forall]
    exact ⟨fun h i v l => h v i l, fun h v i l => h i v l⟩
  have hU : ∀ c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F, (∑ u : IsCoreArithmeticEqPred2670 → (H × G) × Y → F, ∏ v, ∏ b,
      T.zmodDef_386 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => u b (convexMeasureDef_4 fl v p.1, p.2)))) =
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.zmodDef_386 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (convexMeasureDef_4 fl v p.1, p.2))) := fun c =>
    (Finset.sum_congr rfl fun u _ => Finset.prod_comm).trans
      (sum_prod_eq_lem_138 (X := fun _ : IsCoreArithmeticEqPred2670 => (H × G) × Y → F) fun b w => ∏ v,
        T.zmodDef_386 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (convexMeasureDef_4 fl v p.1, p.2))))
  have hA : ∀ Θ : P → F, ∑ u : IsCoreArithmeticEqPred2670 → (H × G) × Y → F, T.matrix_linear_exists_of_poly_lem e Θ *
      ∏ v, T.coreArithmeticDef_22 e v Θ (fun b l => X b (v, l)) (fun b p => u b (convexMeasureDef_4 fl v p.1, p.2)) =
      propIndicator (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))) := by
    intro Θ
    rw [← Finset.mul_sum]
    simp only [CombinatoricsGraphNs932.coreArithmeticDef_22, Finset.prod_mul_distrib, prod_eq_lem_438]
    rw [← Finset.mul_sum, hU (fun b k => Θ (e (.inl (b, k)))),
      core_arithmetic_eq_lem_7614 (hS (fun b => Θ (e (.inl (b, fail))) = 1) fun i p => Θ (e (.inr (i, p))))]
    simp only [Ψ, CombinatoricsGraphNs932.matrix_linear_exists_of_poly_lem]
    ring
  have hD : ∀ c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F, ∑ sl, Ψ c sl = propIndicator (TensorLiouvilleNs76 κ none c) * ∏ b, ∑ u, T.core_arithmetic_eq_lem_17920 fl (c b) (X b) u := by
    intro c
    simp only [Ψ, sum_exists_lem_338]
    by_cases h : TensorLiouvilleNs76 κ none c
    · rw [T.combinatorics_graph_prop_lem_834 h X]
      congr 1
      simp only [CombinatoricsGraphNs932.core_arithmetic_eq_lem_17920, ← Finset.mul_sum, Finset.prod_mul_distrib]
    · rw [core_arithmetic_eq_zero_lem_742 h, zero_mul, zero_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ Θ : P → F, propIndicator (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) (fun i p => Θ (e (.inr (i, p)))) :=
        Finset.sum_congr rfl fun Θ _ => hA Θ
    _ = ∑ a : IsCoreArithmeticEqPred2670 × (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) ⊕ Fin (2 * κ) × H × L → F,
        Ψ (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) :=
        sum_exists_of_inj_lem_2 (0 : F) e e.injective fun a => Ψ (fun b k => a (.inl (b, k))) fun i p => a (.inr (i, p))
    _ = ∑ c' : IsCoreArithmeticEqPred2670 × (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) → F, ∑ sl' : Fin (2 * κ) × H × L → F,
        Ψ (fun b k => c' (b, k)) (fun i p => sl' (i, p)) := sum_eq_lem_2580 _
    _ = ∑ c' : IsCoreArithmeticEqPred2670 × (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586) → F, ∑ sl, Ψ (fun b k => c' (b, k)) sl :=
        Finset.sum_congr rfl fun c' _ => sum_eq_lem_208 fun sl => Ψ (fun b k => c' (b, k)) sl
    _ = ∑ c, ∑ sl, Ψ c sl := sum_eq_lem_208 fun c => ∑ sl, Ψ c sl
    _ = T.core_arithmetic_eq_lem_23790 fl κ none X := Finset.sum_congr rfl fun c _ => hD c

def ComplexAnalyticNs122 (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma sum_prod_eq_lem_176 {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : ComplexAnalyticNs122 fl) (i₀ : G) (f : H → Z → ConvexMeasureNs1494) :
    ∑ θ : H × G → Z, ∏ v, (propIndicator (∀ p, θ (convexMeasureDef_4 fl v p) = θ (convexMeasureDef_4 fl v (false, i₀))) * f v (θ (convexMeasureDef_4 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty H›
  symm
  refine Fintype.sum_of_injective (fun y _ => y) (fun a b h => congrFun h (v₀, i₀)) _ _ ?_ ?_
  · intro θ hθ
    by_contra coeff_ne_zero_of_val_lem
    apply hθ
    have core_arithmetic_eq_lem_15176 : ∀ v p, θ (convexMeasureDef_4 fl v p) = θ (convexMeasureDef_4 fl v (false, i₀)) := fun v =>
      prod_eq_lem_388 (left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 coeff_ne_zero_of_val_lem v (Finset.mem_univ _)))
    have he : ∀ v i, θ (v, i) = θ (v, i₀) := fun v i => core_arithmetic_eq_lem_15176 v (false, i)
    have hq : ∀ v, θ (v, i₀) = θ (v₀, i₀) := by
      refine fun v => h (fun w => θ (w, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
      have h1 := core_arithmetic_eq_lem_15176 (fl i v) (true, i)
      simp only [convexMeasureDef_4, Bool.cond_true, Bool.cond_false, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
      rw [← h1, he v i]
    refine ⟨θ (v₀, i₀), funext fun q => ?_⟩
    obtain ⟨v, i⟩ := q
    rw [he v i, hq v]
  · intro y
    simp [core_arithmetic_eq_zero_lem_194]

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
