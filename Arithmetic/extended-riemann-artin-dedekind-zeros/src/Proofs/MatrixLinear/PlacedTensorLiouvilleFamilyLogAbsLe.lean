module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNonemptyPart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleConvexMeasureNs1342Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624Part3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem log_abs_le_lem_204 (u ϑ : ℝ) : 0 < IsExpLePred34 u ϑ :=
  ConvexMeasureNs328.log_exp_abs_le_lem_12 u ϑ
theorem log_abs_le_lem_88 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (IsExpLePred34 u ϑ) - ϑ * u| ≤ Real.log 2 :=
  ConvexMeasureNs328.log_abs_le_lem_22 hu ϑ
structure ConvexMeasureNs644 (A : MatrixLinearNs110) (σ : ConvexMeasureNs1342) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.ConvexMeasureNs104 (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (t J) (Real.exp (c * σ.u J))

namespace ConvexMeasureNs644
open MatrixLinearNs110 ConvexMeasureNs328
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342}

def Le (l' l : ConvexMeasureNs644 A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (l'.t J - l.t J * g J) ⊥

private theorem card_eq_lem_318 (l : ConvexMeasureNs644 A σ) : ConvexMeasureNs328.TensorLiouvilleNs118 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa [ConvexMeasureNs328.TensorLiouvilleNs118] using l.rank
private abbrev coreArithmeticDef_62 (l : ConvexMeasureNs644 A σ) : IsMultiplicativeSpectrumPoint A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.card_eq_lem_318⟩
private theorem convex_measure_iff_lem_186 {l' l : ConvexMeasureNs644 A σ} : Le l' l ↔ ConvexMeasureCalculusNs2 0 l'.coreArithmeticDef_62 l'.t l.coreArithmeticDef_62 l.t := by
  refine exists_congr fun g => and_congr (by simp [TensorLiouvilleNs168]) (eventually_congr (.of_forall
      fun J => ?_))
  rw [CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4]
  exact ⟨fun h x hx => ⟨h.1 hx,
    sub_eq_zero.1 (by simpa [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, matrix_eq_lem_788, core_arithmetic_eq_lem_24950] using h.2 hx)⟩,
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => by
      simp [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, matrix_eq_lem_788, core_arithmetic_eq_lem_24950, (h x hx).2]⟩⟩
private theorem convex_measure_exists_lem_424 (l : ConvexMeasureNs644 A σ) : ∃ c, TensorLiouvilleNs168 σ c l.t :=
  let ⟨c, h⟩ := l.norm; ⟨c, abs_le_of_exp_lem_2 h⟩
theorem Le.core_arithmetic_eq_lem_114 (l : ConvexMeasureNs644 A σ) : Le l l :=
  convex_measure_iff_lem_186.2 (.core_arithmetic_eq_lem_114 _ _)
theorem Le.trans {l₁ l₂ l₃ : ConvexMeasureNs644 A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  convex_measure_iff_lem_186.2 ((convex_measure_iff_lem_186.1 h).trans (convex_measure_iff_lem_186.1 h'))
instance : Preorder (ConvexMeasureNs644 A σ) where
  le := Le
  le_refl := Le.core_arithmetic_eq_lem_114
  le_trans _ _ _ := Le.trans

theorem exp_eventually_of_matrix_lem {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      IsAbsMatrixLePred ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := h; ⟨c, h.mono fun _ matrix_eq_zero_lem_168 _ _ => matrix_eq_zero_lem_168 _ _⟩
def convexMeasureDef_16 {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.ConvexMeasureNs104 (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (t J) (Real.exp (c * σ.u J))) : ConvexMeasureNs644 A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => combinatoricsGraphDef_24 (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => matrix_eq_lem_2464 _ (word J), rank,
        exp_eventually_of_matrix_lem norm⟩

theorem card_eventually_lem (σ : ConvexMeasureNs1342) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J :=
  ⟨1, tensor_liouville_eventually_lem_6 σ _ one_pos⟩
theorem matrix_exp_eventually_lem_4 (σ : ConvexMeasureNs1342) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    IsAbsMatrixLePred (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) :=
  ⟨0, .of_forall fun _ ⟨⟩ ⟨⟩ => by simp⟩
def core_arithmetic_prop_lem_12 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.ConvexMeasureNs104 (S J)) : ConvexMeasureNs644 A σ :=
  convexMeasureDef_16 (ι := fun _ => Unit) S (fun _ => 1) h (card_eventually_lem σ) (matrix_exp_eventually_lem_4 σ)
def o : ConvexMeasureNs644 A σ := core_arithmetic_prop_lem_12 (fun _ => ⊤) fun _ => convex_measure_eq_lem_3958

theorem exp_eventually_lem_16 (ϑ : ℝ) (l : ConvexMeasureNs644 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    IsAbsMatrixLePred (IsExpLePred34 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := l.norm; ⟨ϑ + c + 1, TensorLiouvilleNs168.smul (abs_lt_lem_396 σ ϑ) (abs_le_of_exp_lem_2 h) 1 one_pos⟩
def mvpolyPolyDef_12 (ϑ : ℝ) (l : ConvexMeasureNs644 A σ) : ConvexMeasureNs644 A σ :=
  ⟨l.m, l.S, fun J => IsExpLePred34 (σ.u J) ϑ • l.t J, l.word, l.rank, exp_eventually_lem_16 ϑ l⟩
def matrix_linear_eq_lem_120 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) (l : ConvexMeasureNs644 A σ) : ConvexMeasureNs644 A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => convex_measure_mem_lem_258 _ (l.word J),
      l.rank, l.norm⟩
def ConvexMeasureFamilyNs (l : ConvexMeasureNs644 A σ) : Prop := ∃ φ, mvpolyPolyDef_12 (-φ) o ≤ l

private theorem convex_measure_prop_lem_1190 (φ : ℝ) :
    ConvexMeasureCalculusNs2 0 (mvpolyPolyDef_12 (-φ) (o : ConvexMeasureNs644 A σ)).coreArithmeticDef_62 (mvpolyPolyDef_12 (-φ) o).t (IsMultiplicativeSpectrumPoint.top A σ Unit) (matrixDef_846 σ Unit φ) :=
  .convex_measure_prop_lem_50 (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨CoreArithmeticNs170.Sub.submodule_iff_lem_4 _, by
    simp only [mvpolyPolyDef_12, o, core_arithmetic_prop_lem_12, convexMeasureDef_16]; erw [convex_measure_eq_lem_5700, matrix_linear_eq_of_matrix_lem_92, core_arithmetic_eq_lem_248, convex_measure_eq_lem_6260]; rfl⟩
private theorem convex_measure_prop_lem_1826 (φ : ℝ) :
    ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ Unit) (matrixDef_846 σ Unit φ) (mvpolyPolyDef_12 (-φ) (o : ConvexMeasureNs644 A σ)).coreArithmeticDef_62 (mvpolyPolyDef_12 (-φ) o).t :=
  .convex_measure_prop_lem_50 (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, CoreArithmeticNs170.Sub.submodule_iff_lem_4 _, matrix_linear_eq_of_matrix_lem_370 _ (matrixDef_274 ℚ (Fintype.equivFin Unit)) (fun _ => if_pos
        (Equiv.apply_symm_apply _ _))
      (fun _ _ h => if_neg fun h' => h ((Equiv.eq_symm_apply _).2 h')) x⟩, by
      simp only [mvpolyPolyDef_12, o, core_arithmetic_prop_lem_12, convexMeasureDef_16]; erw [convex_measure_eq_lem_6260, convex_measure_eq_lem_5700, matrix_linear_eq_of_matrix_lem_92, core_arithmetic_eq_lem_248]; simp
          [Function.comp_def]⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def matrixDef_70 (ρ : Type) [Fintype ρ] (l : κ → ConvexMeasureNs644 A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m
    J)) ⊕ ρ) :=
  matrix_linear_prop_lem_1388 (⨅ i, ((l i).S J).tensorLiouvilleDef_10 fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def matrixMatrixDef_296 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (IsExpLePred34 (σ.u J) (-φ) • 1)
variable (d : ConvexMeasureNs62 A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) : ℝ :=
  Fintype.card ρ * φ + tendstoDef_26 σ.𝒰 fun J => d.matrixDef_868 (matrixDef_70 ρ l J) (matrixMatrixDef_296 φ v l J) / σ.u J
theorem matrix_eq_lem_2344 (l : κ → ConvexMeasureNs644 A σ) (J : ℕ) : A.ConvexMeasureNs104 (matrixDef_70 ρ l J) :=
  convex_measure_eq_lem_7706 (matrix_linear_eq_lem_3860 fun i => matrix_eq_lem_860 _ ((l i).word J)) convex_measure_eq_lem_3958
private abbrev matrixMatrixDef_294 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) : ℕ → ℝ :=
  convex_measure_eq_lem_7024 d (IsMatrixEqPred18 ρ fun i => (l i).coreArithmeticDef_62) (coreArithmeticDef_804 φ v fun i => (l i).t)
private theorem convex_measure_eq_of_matrix_lem_32 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) (J : ℕ) :
    d.matrixDef_868 (matrixDef_70 ρ l J) (matrixMatrixDef_296 φ v l J) = matrixMatrixDef_294 d φ v l J := by
  unfold matrixMatrixDef_294 convex_measure_eq_lem_7024 matrixDef_70 matrixMatrixDef_296 coreArithmeticDef_804 lin_indep_exists_lem det_ne_zero_of_lin_indep_lem convexMeasureDef_624
  congr!
  congr 1; ext a p; simp [IsCoreArithmeticExistsPred526]
private theorem tendsto_card_eq_of_matrix_lem (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) :
    Tendsto (fun J => matrixMatrixDef_294 d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => (convex_measure_exists_lem_424 (l i)).choose
  unfold r; rw [add_sub_cancel_left]; simp only [convex_measure_eq_of_matrix_lem_32]
  exact tendsto_eq_lem_628 d (matrix_eq_lem_890 φ v) (convex_measure_prop_of_matrix_lem_6 v (fun i => (convex_measure_exists_lem_424 (l i)).choose_spec.mono
    ((hC i).trans (le_max_left _ (-φ)))) (neg_le.2 (le_max_right _ _)))
private theorem card_le_of_matrix_lem {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → ConvexMeasureNs644 A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → ConvexMeasureNs644 A σ} (h : ConvexMeasureCalculusNs2 a (IsMatrixEqPred18 ρ fun i => (l' i).coreArithmeticDef_62) (coreArithmeticDef_804 φ' v' fun
        i => (l' i).t)
      (IsMatrixEqPred18 ρ fun i => (l i).coreArithmeticDef_62) (coreArithmeticDef_804 φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  have := h.core_arithmetic_prop_of_tendsto_lem d (matrix_eq_lem_2688 φ' v') (tendsto_card_eq_of_matrix_lem d φ' v' l') (tendsto_card_eq_of_matrix_lem d φ v l)
  linarith
theorem tendsto_card_eq_of_matrix_lem_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) :
    Tendsto (fun J => d.matrixDef_868 (matrixDef_70 ρ l J) (matrixMatrixDef_296 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [convex_measure_eq_of_matrix_lem_32] using tendsto_card_eq_of_matrix_lem d φ v l
theorem convex_measure_eq_of_matrix_lem_126 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) :
    r d φ v (fun i => matrix_linear_eq_lem_120 g (l i)) = r d φ v l := by
  unfold r; congr 2; funext J; congr 1
  rw [← d.matrix_linear_eq_of_matrix_lem_866 (g J) (matrix_eq_lem_2344 l J)]
  congr 1
  simp only [matrixDef_70, matrix_linear_eq_lem_120, matrix_linear_prop_lem_1388, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1308, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016]
  rw [← Finset.inf_univ_eq_iInf, CoreArithmeticNs170.Hom.matrix_linear_le_lem_2032]
  simp only [Function.comp_def, Finset.inf_univ_eq_iInf]
  exact congrArg (CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 · ⊤) (iInf_congr fun i => ((A.act.hom (g J)).matrix_fld_26 _ _).symm)
end Family

theorem tendsto_eq_lem_224 {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * coreArithmeticDef_2634 (m J) / σ.u J) σ.𝒰 (𝓝 0) :=
  tendsto_eq_lem_518 (f := fun _ => 0) (fun ε hε => (convex_measure_le_lem_2518 σ).mono fun J matrix_eq_zero_lem_168 =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (combinatorics_graph_le_lem_294 _)) (mul_pos hε matrix_eq_zero_lem_168).le) (TensorLiouvilleNs118.tensor_liouville_eq_lem_370
        h) (by simp)
private theorem convex_measure_eq_lem_2070 (ϑ : ℝ) (l : ConvexMeasureNs644 A σ) : ConvexMeasureCalculusNs2 ϑ (mvpolyPolyDef_12 ϑ l).coreArithmeticDef_62 (mvpolyPolyDef_12 ϑ l).t l.coreArithmeticDef_62 l.t :=
  .matrix_linear_prop_of_matrix_det_lem_2 (abs_lt_lem_396 σ ϑ) fun _ => rfl
private theorem convex_measure_eq_lem_7138 (ϑ : ℝ) (l : ConvexMeasureNs644 A σ) : ConvexMeasureCalculusNs2 (-ϑ) l.coreArithmeticDef_62 l.t (mvpolyPolyDef_12 ϑ l).coreArithmeticDef_62 (mvpolyPolyDef_12 ϑ l).t :=
  .matrix_linear_prop_of_matrix_det_lem_2 (log_abs_le_lem_34 σ ϑ) fun _ => (inv_smul_smul₀ (log_exp_abs_le_lem_12 _ _).ne' _).symm
variable (d : ConvexMeasureNs62 A)
theorem mono_le_lem_8 (ϑ : ℝ) : Monotone (mvpolyPolyDef_12 ϑ : ConvexMeasureNs644 A σ → ConvexMeasureNs644 A σ) :=
  fun _ _ h => convex_measure_iff_lem_186.2 ((convex_measure_iff_lem_186.1 h).smul fun J => IsExpLePred34 (σ.u J) ϑ)
theorem convex_measure_le_lem_3572 (ϑ h_step_hyp_49074 : ℝ) (l : ConvexMeasureNs644 A σ) : mvpolyPolyDef_12 h_step_hyp_49074 (mvpolyPolyDef_12 ϑ l) ≤ mvpolyPolyDef_12 (ϑ + h_step_hyp_49074) l ∧ mvpolyPolyDef_12 (ϑ + h_step_hyp_49074) l ≤ mvpolyPolyDef_12 h_step_hyp_49074
    (mvpolyPolyDef_12 ϑ l) :=
  ⟨convex_measure_iff_lem_186.2 ((((convex_measure_eq_lem_2070 h_step_hyp_49074 _).trans' (convex_measure_eq_lem_2070 ϑ l)).trans' (convex_measure_eq_lem_7138 _ l)).mono (by linarith)),
    convex_measure_iff_lem_186.2 ((((convex_measure_eq_lem_2070 _ l).trans' (convex_measure_eq_lem_7138 ϑ l)).trans' (convex_measure_eq_lem_7138 h_step_hyp_49074 _)).mono (by linarith))⟩
theorem convex_measure_le_lem_3750 (l : ConvexMeasureNs644 A σ) : mvpolyPolyDef_12 0 l ≤ l :=
  convex_measure_iff_lem_186.2 (convex_measure_eq_lem_2070 0 l)
theorem matrix_eq_zero_lem_258 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : ConvexMeasureNs644 A σ) : l ≤ mvpolyPolyDef_12 ϑ l :=
  convex_measure_iff_lem_186.2 ((convex_measure_eq_lem_7138 ϑ l).mono (by linarith))
private theorem convex_measure_eq_zero_of_matrix_lem_2 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ
    → ConvexMeasureNs644 A σ}
    (h : ∀ i, TensorLiouvilleNs168 σ (-φ) (l i).t) : r d φ v l = 0 := by
  have h1 := (matrix_eq_lem_890 φ v).core_arithmetic_prop_of_tendsto_lem d (tendsto_card_eq_lem_8 φ) (tendsto_card_eq_lem_4 d φ)
      (tendsto_card_eq_of_matrix_lem d φ v l)
  have h2 := (convex_measure_prop_of_matrix_lem_6 v h (neg_neg φ).le).core_arithmetic_prop_of_tendsto_lem d (matrix_eq_lem_2688 φ v) (tendsto_card_eq_of_matrix_lem d φ v l)
    (tendsto_card_eq_lem_4 d _)
  linarith
theorem convex_measure_eq_zero_of_matrix_lem_6 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ →
    ConvexMeasureNs644 A σ) :
    r d φ v l = 0 :=
  convex_measure_eq_zero_of_matrix_lem_2 d v isEmptyElim
theorem matrix_card_eq_lem_6 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v :
    Matrix ρ κ ℤ)
    (l : κ → ConvexMeasureNs644 A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ =>
        mvpolyPolyDef_12 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h1, h2⟩ := convex_measure_eq_of_matrix_lem_18 (X := fun i => (Sum.elim l (fun _ => mvpolyPolyDef_12 (-φ) o) i).coreArithmeticDef_62)
    (t := fun i => (Sum.elim l (fun _ => mvpolyPolyDef_12 (-φ) o) i).t) h v (fun _ => convex_measure_prop_lem_1190 φ) fun _ =>
        convex_measure_prop_lem_1826 φ
  linarith [card_le_of_matrix_lem d (l := l) h1, card_le_of_matrix_lem d (l' := l) h2]
theorem convex_measure_eq_of_matrix_lem_54 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ →
    ConvexMeasureNs644 A σ) :
    r d (φ - ϑ) v (fun i => mvpolyPolyDef_12 ϑ (l i)) = r d φ v l := by
  linarith [card_le_of_matrix_lem d (l := l)
    (convex_measure_prop_of_matrix_lem_32 (fun i => ((convex_measure_eq_lem_2070 ϑ (l i)).convexMeasureDef_624 (v · i)).trans
      (convex_measure_prop_of_matrix_lem_2 (X := fun i => (l i).coreArithmeticDef_62) (t := fun i => (l i).t) φ v i))
      (((convex_measure_eq_lem_836 φ (φ - ϑ)).mono (by linarith)).trans (matrix_eq_lem_890 φ v))),
    card_le_of_matrix_lem d (l' := l)
    (convex_measure_prop_of_matrix_lem_32 (fun i => ((convex_measure_eq_lem_7138 ϑ (l i)).convexMeasureDef_624 (v · i)).trans
      (convex_measure_prop_of_matrix_lem_2 (X := fun i => (mvpolyPolyDef_12 ϑ (l i)).coreArithmeticDef_62) (t := fun i => (mvpolyPolyDef_12 ϑ (l i)).t) (φ - ϑ) v i))
      (((convex_measure_eq_lem_836 (φ - ϑ) φ).mono (by linarith)).trans (matrix_eq_lem_890 (φ - ϑ) v)))]
theorem matrix_eq_lem_1958 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → ConvexMeasureNs644 A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → ConvexMeasureNs644 A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have z : ∀ (Y : κ' → IsMultiplicativeSpectrumPoint A σ) s J, Matrix.fromCols (lin_indep_exists_lem (X := Y) (0 : Matrix ρ κ' ℤ) s J) (0 :
      Matrix ρ ρ' ℚ) = 0 := fun _ _ _ => by
    ext _ (_ | _) <;> simp [lin_indep_exists_lem, det_ne_zero_of_lin_indep_lem, convexMeasureDef_624]
  have e : ∀ J, matrixMatrixDef_294 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J =
      matrixMatrixDef_294 d φ v l J + matrixMatrixDef_294 d φ v' l' J := fun J => by
    unfold matrixMatrixDef_294; rw [convex_measure_eq_of_matrix_lem_66]; simp only [z]
    exact d.matrix_eq_lem_2146 (IsMultiplicativeSpectrumPoint.word _ J) (IsMultiplicativeSpectrumPoint.word _ J) _ _
  have := tendsto_nhds_unique (tendsto_card_eq_of_matrix_lem d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l'))
    (((tendsto_card_eq_of_matrix_lem d φ v l).add (tendsto_card_eq_of_matrix_lem d φ v' l')).congr fun J => by rw [e, add_div])
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
theorem convex_measure_le_of_matrix_lem_16 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → ConvexMeasureNs644 A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → ConvexMeasureNs644 A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using card_le_of_matrix_lem d (convex_measure_prop_of_matrix_lem_22 v q (fun i i' hq => convex_measure_iff_lem_186.1 (h i i' hq)) (sub_self φ).le)
theorem matrix_le_lem_154 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → ConvexMeasureNs644 A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → ConvexMeasureNs644 A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have := (convex_measure_eq_lem_3280 d (X := IsMatrixEqPred18 ρ fun i => (l i).coreArithmeticDef_62) (X' := IsMatrixEqPred18 ρ' fun i => (l' i).coreArithmeticDef_62)
    (fun J => Matrix.fromCols (lin_indep_exists_lem w (fun i => (l' i).t) J) 0) (matrix_eq_lem_2688 φ v) (matrix_eq_lem_2688 φ
        v')).core_arithmetic_prop_of_tendsto_lem
    (((tendsto_card_eq_of_matrix_lem d φ v l).add (tendsto_card_eq_of_matrix_lem d φ v' l')).congr fun J => by rw [add_div])
    ((tendsto_card_eq_of_matrix_lem d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')).congr fun J => by
      unfold matrixMatrixDef_294; rw [convex_measure_eq_of_matrix_lem_66]; rfl)
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
private theorem matrix_linear_le_of_matrix_det_lem_36 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {p p' : Matrix ρ ρ ℤ}
    (hp : p * p' = 1) (det : p.det = 1) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) :
    r d φ (p * v) l ≤ r d φ v l := by
  have := (convex_measure_prop_of_matrix_det_lem_6 d φ hp det v).core_arithmetic_prop_of_tendsto_lem (tendsto_card_eq_of_matrix_lem d φ (p * v) l)
      (tendsto_card_eq_of_matrix_lem d φ v l)
  linarith
theorem convex_measure_le_of_matrix_lem_12 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ)
    (v : Matrix ρ κ ℤ)
    (l : κ → ConvexMeasureNs644 A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  have t := matrix_le_lem_154 d φ (0 : Matrix ρ Empty ℤ) Empty.elim v (p * v) l
  have m := convex_measure_le_of_matrix_lem_16 d φ (Matrix.fromBlocks v 0 (p * v) (0 : Matrix ρ' Empty ℤ)) (Sum.elim l
      Empty.elim)
    (Matrix.fromBlocks 0 1 0 0) (Sum.elim Empty.elim l) (by rintro (a | a) (b | b) h <;> simp_all
        [Matrix.one_apply])
  have e := matrix_linear_le_of_matrix_det_lem_36 d (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp [Matrix.det_fromBlocks_zero₁₂]) φ
    (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l Empty.elim)
  simp [Matrix.fromBlocks_multiply, matrix_eq_lem_1958, convex_measure_eq_zero_of_matrix_lem_6] at t m e
  linarith
theorem tendsto_eq_lem_422 (l : ConvexMeasureNs644 A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) :=
  let ⟨c, hc⟩ := convex_measure_exists_lem_424 l
  tendsto_const_nhds.congr' ((eventually_le_atBot (-c)).mono fun φ h =>
    (convex_measure_eq_zero_of_matrix_lem_2 d _ fun _ => hc.mono (by linarith)).symm)
def matrix_linear_ne_zero_lem_22 (σ : ConvexMeasureNs1342) : ConvexMeasureNs1812 (ConvexMeasureNs644 A σ) where
  o := o
  sh := mvpolyPolyDef_12
  mono_le_lem_8 := mono_le_lem_8
  convex_measure_le_lem_3572 := convex_measure_le_lem_3572
  convex_measure_le_lem_3750 := convex_measure_le_lem_3750
  matrix_eq_zero_lem_258 := matrix_eq_zero_lem_258
  r φ := fun v l => r d φ v l
  convex_measure_eq_zero_of_matrix_lem_6 := convex_measure_eq_zero_of_matrix_lem_6 d
  matrix_card_eq_lem_6 := matrix_card_eq_lem_6 d
  convex_measure_eq_of_matrix_lem_54 := convex_measure_eq_of_matrix_lem_54 d
  matrix_eq_lem_1958 := matrix_eq_lem_1958 d
  convex_measure_le_of_matrix_lem_16 := convex_measure_le_of_matrix_lem_16 d
  convex_measure_le_of_matrix_lem_12 := convex_measure_le_of_matrix_lem_12 d
  matrix_le_lem_154 := matrix_le_lem_154 d
  tendsto_eq_lem_422 := tendsto_eq_lem_422 d

variable {d} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)
theorem convex_measure_eq_lem_5202 : ∃ a : R.C.ConvexMeasureNs1594 (ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16), ∀ g l, a.app g (R.U l) = R.U (matrix_linear_eq_lem_120 g l) := by
  exact R.convex_measure_eq_lem_5202 matrix_linear_eq_lem_120 (fun l => .of_eq (by cases l; simp [matrix_linear_eq_lem_120, A.act.one]))
    (fun g h l => .of_eq (by cases l; simp [matrix_linear_eq_lem_120, A.act.mul] <;> rfl)) (fun g => .of_eq (by
      simp only [matrix_linear_eq_lem_120, o, core_arithmetic_prop_lem_12, convexMeasureDef_16]; congr 1; funext J
      exact ((A.act.hom (g J)).core_arithmetic_eq_lem_4674 _ _).trans (congrArg _ (A.act.hom (g J)).matrix_linear_eq_lem_13016)))
    (fun _ _ _ => .rfl) fun g φ _ _ _ _ => convex_measure_eq_of_matrix_lem_126 d g φ
private theorem ConvexMeasureFamilyNs.convex_measure_exists_lem_420 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) :
    ∃ φ, mvpolyPolyDef_12 (-φ) o ≤ l ∧ ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ Unit) (matrixDef_846 σ Unit φ) l.coreArithmeticDef_62 l.t :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ, (convex_measure_prop_lem_1826 φ).trans (convex_measure_iff_lem_186.1 hφ)⟩
theorem ConvexMeasureFamilyNs.convex_measure_eventually_lem_134 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨_, _, h⟩ := h.convex_measure_exists_lem_420; h.coreArithmeticDef_8 (tendsto_card_eq_lem_8 _)
theorem ConvexMeasureFamilyNs.U {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.tensorPower φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.tensorPower (-φ) R.C.o) ∧
    Tendsto (fun J => d.matrixDef_868 (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l))) := by
  obtain ⟨φ, hφ, hb⟩ := h.convex_measure_exists_lem_420
  obtain ⟨c, hc⟩ := convex_measure_exists_lem_424 l
  have h_step_hyp_32682 : ∀ ϑ l, R.U (mvpolyPolyDef_12 ϑ l) = R.C.tensorPower (-ϑ) (R.U l) := R.prop_fld_1348
  have uo : R.U o = R.C.o := R.prop_fld_522
  have om : R.C.o ∈ R.C.L Unit := CoreArithmeticNs170.Sub.matrix_mem_lem_262 R.C.o ▸ R.C.matrix_mem_lem_52 Unit
  have lo : R.C.tensorPower φ R.C.o ≤ R.U l := by simpa [h_step_hyp_32682, uo] using R.mono hφ
  have hi : R.U l ≤ R.C.tensorPower (-c) R.C.o := by
    simpa [h_step_hyp_32682, uo] using R.mono (convex_measure_iff_lem_186.2 ((TensorLiouvilleNs168.tendsto_eq_lem_446 (X := l.coreArithmeticDef_62) hc).trans
        (convex_measure_prop_lem_1826 (-c))))
  have sp : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (fun _ _ : Unit => (1 : ℤ)) (fun _ => R.U l) = R.U l := by
    simp [CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem, CoreArithmeticNs170.Sub.suppSumDef]
    convert CoreArithmeticNs170.Sub.matrix_eq_lem (R.U l); ext ⟨⟩ ⟨⟩; simp
  have zmodDef_48 : _ = r d φ _ (fun _ => l) - _ := R.value φ (fun _ _ : Unit => (1 : ℤ)) _
  simp only [sp] at zmodDef_48
  rw [show R.C.coreArithmeticDef_804 φ (R.U l) = R.U l from sup_eq_left.2 (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262])] at zmodDef_48
  refine ⟨(Closed2.convex_measure_iff_lem_172 (R.mem l)).2 (ne_top_of_le_ne_top
    (R.C.fin _ (Closed2.tendsto_mem_lem_8 φ om)).2 (R.C.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ lo)),
    ⟨max φ c, (Closed2.convex_measure_le_lem_3892 (le_max_left _ _) (R.C.prop_fld_1106 _ om)).trans lo,
    hi.trans (Closed2.convex_measure_le_lem_3892 (neg_le_neg (le_max_right _ _)) (R.C.prop_fld_1106 _ om))⟩, ?_⟩
  rw [zmodDef_48]
  exact tendsto_eq_lem_518 ((convex_measure_prop_of_matrix_lem_32 (fun _ => ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_216 fun J => by ext ⟨⟩; simp [convexMeasureDef_624])
      hb).convex_measure_eq_lem_5796 d
    (matrix_eq_lem_2688 φ (fun _ _ : Unit => (1 : ℤ)))) (((ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_216 fun J => by ext ⟨⟩; simp [convexMeasureDef_624]).trans
      (convex_measure_prop_of_matrix_lem_2 (X := fun _ : Unit => l.coreArithmeticDef_62) (t := fun _ => l.t) φ (fun _ _ => 1) ())).convex_measure_eq_lem_5796 d
        (hb.coreArithmeticDef_8 (tendsto_card_eq_lem_8 φ))) (tendsto_card_eq_of_matrix_lem d φ _ fun _ => l)
end ConvexMeasureNs644
end PlacedTensorLiouville
