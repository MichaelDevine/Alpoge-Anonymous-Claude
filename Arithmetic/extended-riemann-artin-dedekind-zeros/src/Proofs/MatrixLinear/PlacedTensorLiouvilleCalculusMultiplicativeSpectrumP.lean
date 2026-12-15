module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleConvexMeasureNs1342Part2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs328
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix

structure IsMultiplicativeSpectrumPoint (A : MatrixLinearNs110) (σ : ConvexMeasureNs1342) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.ConvexMeasureNs104 (S J)
  card_eq_lem_318 : TensorLiouvilleNs118 σ fun J => Fintype.card (ι J)
attribute [instance] IsMultiplicativeSpectrumPoint.fin

variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace IsMultiplicativeSpectrumPoint
abbrev AbelianHeightsNs14 (X : IsMultiplicativeSpectrumPoint A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem card_eq_lem_392 (X Y : IsMultiplicativeSpectrumPoint A σ) : TensorLiouvilleNs118 σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.card_eq_lem_318.add Y.card_eq_lem_318
theorem card_eq_lem_446 (X : κ → IsMultiplicativeSpectrumPoint A σ) : TensorLiouvilleNs118 σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using TensorLiouvilleNs118.core_arithmetic_prop_lem_8 Finset.univ fun i => (X i).card_eq_lem_318
@[reducible] def top (A : MatrixLinearNs110) (σ : ConvexMeasureNs1342) (ρ : Type) [Fintype ρ] : IsMultiplicativeSpectrumPoint A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => convex_measure_eq_lem_3958, tensor_liouville_eq_lem_348 σ _⟩
@[reducible] def sum_eq_lem_52 (X Y : IsMultiplicativeSpectrumPoint A σ) : IsMultiplicativeSpectrumPoint A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => matrix_linear_prop_lem_1388 (X.S J) (Y.S J),
    fun J => convex_measure_eq_lem_7706 (X.word J) (Y.word J), card_eq_lem_392 X Y⟩
@[reducible] def matrixDetDef (X : κ → IsMultiplicativeSpectrumPoint A σ) : IsMultiplicativeSpectrumPoint A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℚ (Sigma.mk i)),
    fun J => matrix_linear_eq_lem_3860 fun i => matrix_eq_lem_860 _ ((X i).word J), card_eq_lem_446 X⟩

theorem convex_measure_iff_lem_2 {X : κ → IsMultiplicativeSpectrumPoint A σ} {J : ℕ} {x} :
    x ∈ ((matrixDetDef X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  let S i : A.M.Sub (Σ i, (X i).ι J) := ((X i).S J).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℚ (Sigma.mk i))
  suffices x ∈ (⨅ i, S i).1 ↔ ∀ i, x ∈ (S i).1 by simpa [S, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_7196]
  exact ⟨fun h i => CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (iInf_le S i) h, fun h => CoreArithmeticNs170.Sub.convex_measure_iff_lem.1
    (le_iInf fun i => iInf_le (fun i => (S i).1) i :
      (show A.M.Sub _ from ⟨_, A.M.toCoreArithmeticNs170.convex_measure_mem_lem_20 fun i => (S i).2⟩) ≤ _)
      ((Submodule.mem_iInf _).2 h)⟩
end IsMultiplicativeSpectrumPoint

def det_ne_zero_of_lin_indep_lem {X : κ → IsMultiplicativeSpectrumPoint A σ} (t : ∀ i, (X i).AbelianHeightsNs14 ρ) : (IsMultiplicativeSpectrumPoint.matrixDetDef X).AbelianHeightsNs14 ρ :=
  fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem sum_eq_of_matrix_lem_44 {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ)
    (x : (Σ i, ι i) → A.M.W) :
    arithmeticAction A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x =
      ∑ i, arithmeticAction A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext k; simp [matrix_sum_iff_lem_12, Fintype.sum_sigma]
omit [Fintype ρ] in
theorem sum_eq_lem_2132 {X : κ → IsMultiplicativeSpectrumPoint A σ} (t : ∀ i, (X i).AbelianHeightsNs14 ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    arithmeticAction A.M.W (det_ne_zero_of_lin_indep_lem t J) x = ∑ i, arithmeticAction A.M.W (t i J) fun a => x ⟨i, a⟩ :=
  sum_eq_of_matrix_lem_44 (fun i => t i J) x
open Classical in
def matrixDef_846 (σ : ConvexMeasureNs1342) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := IsExpLePred34 (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem convex_measure_eq_lem_6826 (φ : ℝ) (J : ℕ) (k j : ρ) :
    matrixDef_846 σ ρ φ J k j = if k = j then IsExpLePred34 (σ.u J) (-φ) else 0 := by
  simp [matrixDef_846, one_apply]
theorem convex_measure_eq_lem_6260 (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) :
    arithmeticAction A.M.W (matrixDef_846 σ ρ φ J) x = IsExpLePred34 (σ.u J) (-φ) • x := by
  classical
  rw [matrixDef_846, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
def ConvexMeasureCalculusNs2 (a : ℝ) (X' : IsMultiplicativeSpectrumPoint A σ) (t' : X'.AbelianHeightsNs14 ρ) (X : IsMultiplicativeSpectrumPoint A σ) (t : X.AbelianHeightsNs14 ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, TensorLiouvilleNs168 σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    arithmeticAction A.M.W (g J) x ∈ (X.S J).1 ∧ arithmeticAction A.M.W (t' J) x = arithmeticAction A.M.W (t J) (arithmeticAction A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : IsMultiplicativeSpectrumPoint A σ} {t : X.AbelianHeightsNs14 ρ} {t' : X'.AbelianHeightsNs14 ρ} {t'' : X''.AbelianHeightsNs14 ρ}
  {s : Y.AbelianHeightsNs14 ρ}

theorem ConvexMeasureCalculusNs2.convex_measure_prop_lem_50 (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ arithmeticAction A.M.W (t' J) x = arithmeticAction A.M.W (t J) (x ∘ f J)) :
    ConvexMeasureCalculusNs2 0 X' t' X t :=
  ⟨fun J => IsCoreArithmeticExistsPred526 ℚ (f J), tensor_liouville_eq_lem_616 f, .of_forall fun J x hx => by
    simpa only [matrix_linear_eq_lem_7196] using h J x hx⟩
theorem ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_216 {t t' : X.AbelianHeightsNs14 ρ} (h : ∀ J, t' J = t J) : ConvexMeasureCalculusNs2 0 X t' X t :=
  ConvexMeasureCalculusNs2.convex_measure_prop_lem_50 (fun _ => id) fun J x hx => ⟨hx, by rw [h]; rfl⟩
theorem ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_114 (X : IsMultiplicativeSpectrumPoint A σ) (t : X.AbelianHeightsNs14 ρ) : ConvexMeasureCalculusNs2 0 X t X t := ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_216 fun _ => rfl
theorem ConvexMeasureCalculusNs2.mono (h : ConvexMeasureCalculusNs2 a X' t' X t) (le : a ≤ b) : ConvexMeasureCalculusNs2 b X' t' X t :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg.mono le, e⟩
theorem ConvexMeasureCalculusNs2.trans' (h' : ConvexMeasureCalculusNs2 a X'' t'' X' t') (h : ConvexMeasureCalculusNs2 b X' t' X t) : ConvexMeasureCalculusNs2 (a + b) X'' t'' X t := by
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, (TensorLiouvilleNs168.mul X'.card_eq_lem_318 hg hg').mono (add_comm b a).le, ?_⟩
  filter_upwards [e', e] with J h₁ h₂ x hx
  simp only [core_arithmetic_eq_lem_24950]
  exact ⟨(h₂ _ (h₁ x hx).1).1, (h₁ x hx).2.trans (h₂ _ (h₁ x hx).1).2⟩
theorem ConvexMeasureCalculusNs2.trans (h' : ConvexMeasureCalculusNs2 a X'' t'' X' t') (h : ConvexMeasureCalculusNs2 0 X' t' X t) : ConvexMeasureCalculusNs2 a X'' t'' X t := by
  simpa using h'.trans' h
theorem ConvexMeasureCalculusNs2.mvpoly_poly_eq_lem_20 : ConvexMeasureCalculusNs2 a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrix_exp_eq_lem_2, .of_forall fun J x _ => by
    simp only [matrix_eq_zero_lem_84, map_zero, and_true]; exact zero_mem _⟩
theorem ConvexMeasureCalculusNs2.add {t₁ t₂ : X'.AbelianHeightsNs14 ρ} (h₁ : ConvexMeasureCalculusNs2 a X' t₁ X t) (h₂ : ConvexMeasureCalculusNs2 a X' t₂ X t) :
    ConvexMeasureCalculusNs2 a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨_, hg₁.add hg₂, ?_⟩
  filter_upwards [e₁, e₂] with J h₁ h₂ x hx
  simp only [matrix_eq_zero_lem_80, map_add, (h₁ x hx).2, (h₂ x hx).2, and_true]
  exact add_mem (h₁ x hx).1 (h₂ x hx).1
theorem ConvexMeasureCalculusNs2.core_arithmetic_prop_lem_8 {I : Type} (s : Finset I) {t' : I → X'.AbelianHeightsNs14 ρ} (h : ∀ i, ConvexMeasureCalculusNs2 a X' (t' i) X t) :
    ConvexMeasureCalculusNs2 a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ConvexMeasureCalculusNs2.mvpoly_poly_eq_lem_20
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
theorem ConvexMeasureCalculusNs2.matrix_linear_prop_of_matrix_det_lem_2 {t t' : X.AbelianHeightsNs14 ρ} {c : ℕ → ℚ} (hc : TensorLiouvilleNs188 σ a c) (h : ∀ J, t' J = c J • t J) :
    ConvexMeasureCalculusNs2 a X t' X t := by
  refine ⟨_, (TensorLiouvilleNs168.smul hc (tensor_liouville_eq_lem_616 fun J => @id (X.ι J))).mono (add_zero a).le,
    .of_forall fun J x hx => ?_⟩
  simp only [convex_measure_eq_lem_5700, matrix_linear_eq_lem_7196, h J, map_smul, Function.comp_id, and_true]
  exact Submodule.smul_mem _ _ hx
theorem ConvexMeasureCalculusNs2.mul [Fintype ρ] (h : ConvexMeasureCalculusNs2 a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    ConvexMeasureCalculusNs2 a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg, e.mono fun J h x hx =>
    ⟨(h x hx).1, by simp only [core_arithmetic_eq_lem_24950, (h x hx).2]⟩⟩
theorem ConvexMeasureCalculusNs2.smul (h : ConvexMeasureCalculusNs2 a X' t' X t) (c : ℕ → ℚ) :
    ConvexMeasureCalculusNs2 a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg, e.mono fun J h x hx =>
    ⟨(h x hx).1, by simp only [convex_measure_eq_lem_5700, (h x hx).2]⟩⟩
theorem ConvexMeasureCalculusNs2.sum_eq_lem_52 (h' : ConvexMeasureCalculusNs2 a X' t' X t) (h'' : ConvexMeasureCalculusNs2 a X'' t'' X t) :
    ConvexMeasureCalculusNs2 a (X'.sum_eq_lem_52 X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨g'', h_step_hyp_62804, e''⟩ := h''
  refine ⟨_, hg'.matrix_eq_lem_52 h_step_hyp_62804, ?_⟩
  filter_upwards [e', e''] with J h₁ h₂ x hx
  obtain ⟨m₁, q₁⟩ := h₁ _ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.1 hx).1
  obtain ⟨m₂, q₂⟩ := h₂ _ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.1 hx).2
  simp only [matrix_eq_lem_122, q₁, q₂, map_add, and_true]
  exact add_mem m₁ m₂
theorem ConvexMeasureCalculusNs2.matrixDetDef {X' : κ → IsMultiplicativeSpectrumPoint A σ} {t' : ∀ i, (X' i).AbelianHeightsNs14 ρ} (h : ∀ i, ConvexMeasureCalculusNs2 a (X' i) (t' i) X t) :
    ConvexMeasureCalculusNs2 a (IsMultiplicativeSpectrumPoint.matrixDetDef X') (det_ne_zero_of_lin_indep_lem t') X t := by
  choose g hg e using h
  refine ⟨_, TensorLiouvilleNs168.matrixDetDef hg, ?_⟩
  filter_upwards [eventually_all.2 e] with J matrix_eq_zero_lem_168 x hx
  have hx := IsMultiplicativeSpectrumPoint.convex_measure_iff_lem_2.1 hx
  rw [sum_eq_of_matrix_lem_44 (fun i => g i J), sum_eq_lem_2132, map_sum]
  exact ⟨Submodule.sum_mem _ fun i _ => (matrix_eq_zero_lem_168 i _ (hx i)).1,
    Finset.sum_congr rfl fun i _ => (matrix_eq_zero_lem_168 i _ (hx i)).2⟩
theorem ConvexMeasureCalculusNs2.convex_measure_eq_lem_22 (X Y : IsMultiplicativeSpectrumPoint A σ) (t : X.AbelianHeightsNs14 ρ) (s : Y.AbelianHeightsNs14 ρ) :
    ConvexMeasureCalculusNs2 0 X t (X.sum_eq_lem_52 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (tensor_liouville_eq_lem_616 fun J => @Sum.inl (X.ι J) (Y.ι J)).tensor_liouville_eq_lem_18, .of_forall fun J x hx =>
    ⟨CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.2 ⟨?_, ?_⟩, ?_⟩⟩ <;> simp [matrix_eq_lem_122, matrix_sum_iff_lem_12, IsCoreArithmeticExistsPred526, hx, ← Pi.zero_def]
theorem ConvexMeasureCalculusNs2.convex_measure_eq_lem_138 (X Y : IsMultiplicativeSpectrumPoint A σ) (t : X.AbelianHeightsNs14 ρ) (s : Y.AbelianHeightsNs14 ρ) :
    ConvexMeasureCalculusNs2 0 Y s (X.sum_eq_lem_52 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (tensor_liouville_eq_lem_616 fun J => @Sum.inr (X.ι J) (Y.ι J)).tensor_liouville_eq_lem_18, .of_forall fun J x hx =>
    ⟨CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.2 ⟨?_, ?_⟩, ?_⟩⟩ <;> simp [matrix_eq_lem_122, matrix_sum_iff_lem_12, IsCoreArithmeticExistsPred526, hx, ← Pi.zero_def]
theorem ConvexMeasureCalculusNs2.IsTensorLiouvilleEqPred10 (X : κ → IsMultiplicativeSpectrumPoint A σ) (t : ∀ i, (X i).AbelianHeightsNs14 ρ) (i : κ) :
    ConvexMeasureCalculusNs2 0 (X i) (t i) (IsMultiplicativeSpectrumPoint.matrixDetDef X) (det_ne_zero_of_lin_indep_lem t) := by
  classical
  refine ⟨_, (tensor_liouville_eq_lem_616 fun J => @Sigma.mk κ (fun j => (X j).ι J) i).tensor_liouville_eq_lem_18,
    .of_forall fun J x hx => ⟨IsMultiplicativeSpectrumPoint.convex_measure_iff_lem_2.2 fun j => ?_, ?_⟩⟩
  · by_cases hj : j = i
    · subst hj; simpa [matrix_sum_iff_lem_12, IsCoreArithmeticExistsPred526] using hx
    · simp [matrix_sum_iff_lem_12, IsCoreArithmeticExistsPred526, hj, ← Pi.zero_def]
  · rw [sum_eq_lem_2132, Finset.sum_eq_single i (fun j _ hj => by simp [matrix_sum_iff_lem_12, IsCoreArithmeticExistsPred526, hj, ← Pi.zero_def])
      (by simp)]
    simp [matrix_sum_iff_lem_12, IsCoreArithmeticExistsPred526]
end Calculus

end ConvexMeasureNs328
end PlacedTensorLiouville
