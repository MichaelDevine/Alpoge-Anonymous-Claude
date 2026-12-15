module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleConvexMeasureNs1342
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
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => matrix_linear_prop_lem_1388 (X.S J) (Y.S J), fun J => convex_measure_eq_lem_7706 (X.word J) (Y.word J), card_eq_lem_392 X Y⟩
@[reducible] def matrixDetDef (X : κ → IsMultiplicativeSpectrumPoint A σ) : IsMultiplicativeSpectrumPoint A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℚ (Sigma.mk i)),
    fun J => matrix_linear_eq_lem_3860 fun i => matrix_eq_lem_860 _ ((X i).word J), card_eq_lem_446 X⟩

theorem convex_measure_iff_lem_2 {X : κ → IsMultiplicativeSpectrumPoint A σ} {J : ℕ} {x} :
    x ∈ ((matrixDetDef X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (core_arithmetic_iff_lem_1006 (M := A.M.toCoreArithmeticNs170)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact matrix_linear_iff_lem_450
end IsMultiplicativeSpectrumPoint

def det_ne_zero_of_lin_indep_lem {X : κ → IsMultiplicativeSpectrumPoint A σ} (t : ∀ i, (X i).AbelianHeightsNs14 ρ) : (IsMultiplicativeSpectrumPoint.matrixDetDef X).AbelianHeightsNs14 ρ := fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem sum_eq_of_matrix_lem_44 {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    arithmeticAction A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, arithmeticAction A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [matrix_sum_iff_lem_12, Finset.sum_apply, Fintype.sum_sigma, of_apply]

omit [Fintype ρ] in
theorem sum_eq_lem_2132 {X : κ → IsMultiplicativeSpectrumPoint A σ} (t : ∀ i, (X i).AbelianHeightsNs14 ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    arithmeticAction A.M.W (det_ne_zero_of_lin_indep_lem t J) x = ∑ i, arithmeticAction A.M.W (t i J) fun a => x ⟨i, a⟩ := sum_eq_of_matrix_lem_44 (fun i => t i J) x

open Classical in
def matrixDef_846 (σ : ConvexMeasureNs1342) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := IsExpLePred34 (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem convex_measure_eq_lem_6826 (φ : ℝ) (J : ℕ) (k j : ρ) : matrixDef_846 σ ρ φ J k j = if k = j then IsExpLePred34 (σ.u J) (-φ) else 0 := by
  simp [matrixDef_846, one_apply]

theorem convex_measure_eq_lem_6260 (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : arithmeticAction A.M.W (matrixDef_846 σ ρ φ J) x = IsExpLePred34 (σ.u J) (-φ) • x := by
  classical
  rw [matrixDef_846, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]

def ConvexMeasureCalculusNs2 (a : ℝ) (X' : IsMultiplicativeSpectrumPoint A σ) (t' : X'.AbelianHeightsNs14 ρ) (X : IsMultiplicativeSpectrumPoint A σ) (t : X.AbelianHeightsNs14 ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, TensorLiouvilleNs168 σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    arithmeticAction A.M.W (g J) x ∈ (X.S J).1 ∧ arithmeticAction A.M.W (t' J) x = arithmeticAction A.M.W (t J) (arithmeticAction A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : IsMultiplicativeSpectrumPoint A σ} {t : X.AbelianHeightsNs14 ρ} {t' : X'.AbelianHeightsNs14 ρ} {t'' : X''.AbelianHeightsNs14 ρ} {s : Y.AbelianHeightsNs14 ρ}

theorem ConvexMeasureCalculusNs2.convex_measure_prop_lem_50 (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ arithmeticAction A.M.W (t' J) x = arithmeticAction A.M.W (t J) (x ∘ f J)) : ConvexMeasureCalculusNs2 0 X' t' X t :=
  ⟨_, tensor_liouville_eq_lem_616 f, .of_forall fun J x hx => by simpa only [matrix_linear_eq_lem_7196] using h J x hx⟩

theorem ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_216 {t t' : X.AbelianHeightsNs14 ρ} (h : ∀ J, t' J = t J) : ConvexMeasureCalculusNs2 0 X t' X t :=
  .convex_measure_prop_lem_50 (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩

theorem ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_114 (X : IsMultiplicativeSpectrumPoint A σ) (t : X.AbelianHeightsNs14 ρ) : ConvexMeasureCalculusNs2 0 X t X t := .core_arithmetic_eq_lem_216 fun _ => rfl

theorem ConvexMeasureCalculusNs2.mono (h : ConvexMeasureCalculusNs2 a X' t' X t) (le : a ≤ b) : ConvexMeasureCalculusNs2 b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩

theorem ConvexMeasureCalculusNs2.trans' (h' : ConvexMeasureCalculusNs2 a X'' t'' X' t') (h : ConvexMeasureCalculusNs2 b X' t' X t) : ConvexMeasureCalculusNs2 (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.card_eq_lem_318 n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [core_arithmetic_eq_lem_24950, e']
  exact h _ m'

theorem ConvexMeasureCalculusNs2.trans (h' : ConvexMeasureCalculusNs2 a X'' t'' X' t') (h : ConvexMeasureCalculusNs2 0 X' t' X t) : ConvexMeasureCalculusNs2 a X'' t'' X t :=
  add_zero a ▸ h'.trans' h

theorem ConvexMeasureCalculusNs2.mvpoly_poly_eq_lem_20 : ConvexMeasureCalculusNs2 a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrix_exp_eq_lem_2, .of_forall fun J x _ => by simp⟩

theorem ConvexMeasureCalculusNs2.add {t₁ t₂ : X'.AbelianHeightsNs14 ρ} (h₁ : ConvexMeasureCalculusNs2 a X' t₁ X t) (h₂ : ConvexMeasureCalculusNs2 a X' t₂ X t) :
    ConvexMeasureCalculusNs2 a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [matrix_eq_zero_lem_80, matrix_eq_zero_lem_80, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩

theorem ConvexMeasureCalculusNs2.core_arithmetic_prop_lem_8 {I : Type} (s : Finset I) {t' : I → X'.AbelianHeightsNs14 ρ} (h : ∀ i, ConvexMeasureCalculusNs2 a X' (t' i) X t) :
    ConvexMeasureCalculusNs2 a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ConvexMeasureCalculusNs2.mvpoly_poly_eq_lem_20
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem ConvexMeasureCalculusNs2.matrix_linear_prop_of_matrix_det_lem_2 {t t' : X.AbelianHeightsNs14 ρ} {c : ℕ → ℚ} (hc : TensorLiouvilleNs188 σ a c) (h : ∀ J, t' J = c J • t J) :
    ConvexMeasureCalculusNs2 a X t' X t := by
  refine ⟨_, add_zero a ▸ (tensor_liouville_eq_lem_616 fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, convex_measure_eq_lem_5700, convex_measure_eq_lem_5700, matrix_linear_eq_lem_7196, _root_.map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩

theorem ConvexMeasureCalculusNs2.mul [Fintype ρ] (h : ConvexMeasureCalculusNs2 a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    ConvexMeasureCalculusNs2 a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J matrix_eq_zero_lem_168 x hx => ⟨(matrix_eq_zero_lem_168 x hx).1, by rw [core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, (matrix_eq_zero_lem_168 x hx).2]⟩⟩

theorem ConvexMeasureCalculusNs2.smul (h : ConvexMeasureCalculusNs2 a X' t' X t) (c : ℕ → ℚ) : ConvexMeasureCalculusNs2 a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J matrix_eq_zero_lem_168 x hx => ⟨(matrix_eq_zero_lem_168 x hx).1, by rw [convex_measure_eq_lem_5700, convex_measure_eq_lem_5700, (matrix_eq_zero_lem_168 x hx).2]⟩⟩

theorem ConvexMeasureCalculusNs2.sum_eq_lem_52 (h' : ConvexMeasureCalculusNs2 a X' t' X t) (h'' : ConvexMeasureCalculusNs2 a X'' t'' X t) :
    ConvexMeasureCalculusNs2 a (X'.sum_eq_lem_52 X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.matrix_eq_lem_52 n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := matrix_linear_iff_lem_678.1 hx
  rw [matrix_eq_lem_122, matrix_eq_lem_122, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩

theorem ConvexMeasureCalculusNs2.matrixDetDef {X' : κ → IsMultiplicativeSpectrumPoint A σ} {t' : ∀ i, (X' i).AbelianHeightsNs14 ρ} (h : ∀ i, ConvexMeasureCalculusNs2 a (X' i) (t' i) X t) :
    ConvexMeasureCalculusNs2 a (IsMultiplicativeSpectrumPoint.matrixDetDef X') (det_ne_zero_of_lin_indep_lem t') X t := by
  choose g n h using h
  refine ⟨_, TensorLiouvilleNs168.matrixDetDef n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [sum_eq_lem_2132, sum_eq_of_matrix_lem_44 fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (IsMultiplicativeSpectrumPoint.convex_measure_iff_lem_2.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (IsMultiplicativeSpectrumPoint.convex_measure_iff_lem_2.1 hx i)).2⟩

theorem ConvexMeasureCalculusNs2.convex_measure_eq_lem_22 (X Y : IsMultiplicativeSpectrumPoint A σ) (t : X.AbelianHeightsNs14 ρ) (s : Y.AbelianHeightsNs14 ρ) :
    ConvexMeasureCalculusNs2 0 X t (X.sum_eq_lem_52 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (tensor_liouville_eq_lem_616 fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).tensor_liouville_eq_lem_18, .of_forall fun J x hx => ?_⟩
  have e : arithmeticAction A.M.W (IsCoreArithmeticExistsPred526 ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [matrix_sum_iff_lem_12, IsCoreArithmeticExistsPred526]
  rw [e, matrix_eq_lem_122]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩

theorem ConvexMeasureCalculusNs2.convex_measure_eq_lem_138 (X Y : IsMultiplicativeSpectrumPoint A σ) (t : X.AbelianHeightsNs14 ρ) (s : Y.AbelianHeightsNs14 ρ) :
    ConvexMeasureCalculusNs2 0 Y s (X.sum_eq_lem_52 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (tensor_liouville_eq_lem_616 fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).tensor_liouville_eq_lem_18, .of_forall fun J x hx => ?_⟩
  have e : arithmeticAction A.M.W (IsCoreArithmeticExistsPred526 ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [matrix_sum_iff_lem_12, IsCoreArithmeticExistsPred526]
  rw [e, matrix_eq_lem_122]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩

theorem ConvexMeasureCalculusNs2.IsTensorLiouvilleEqPred10 (X : κ → IsMultiplicativeSpectrumPoint A σ) (t : ∀ i, (X i).AbelianHeightsNs14 ρ) (i : κ) : ConvexMeasureCalculusNs2 0 (X i) (t i) (IsMultiplicativeSpectrumPoint.matrixDetDef X) (det_ne_zero_of_lin_indep_lem t) := by
  classical
  refine ⟨_, (tensor_liouville_eq_lem_616 fun J => Sigma.mk (β := fun i => (X i).ι J) i).tensor_liouville_eq_lem_18, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => arithmeticAction A.M.W (IsCoreArithmeticExistsPred526 ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [matrix_sum_iff_lem_12, IsCoreArithmeticExistsPred526]
    · simp [matrix_sum_iff_lem_12, IsCoreArithmeticExistsPred526, h]
  rw [sum_eq_lem_2132, IsMultiplicativeSpectrumPoint.convex_measure_iff_lem_2]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus

end ConvexMeasureNs328
end PlacedTensorLiouville
