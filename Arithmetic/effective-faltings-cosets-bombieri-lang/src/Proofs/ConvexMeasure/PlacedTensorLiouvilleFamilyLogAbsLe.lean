module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNonempty
public import Proofs.TensorLiouville.PlacedTensorLiouvilleConvexMeasureNs1342
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem log_abs_le_lem_204 (u ϑ : ℝ) : 0 < IsExpLePred34 u ϑ := ConvexMeasureNs328.log_exp_abs_le_lem_12 u ϑ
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
  simpa only [Fintype.card_fin, ConvexMeasureNs328.TensorLiouvilleNs118] using l.rank
private abbrev coreArithmeticDef_62 (l : ConvexMeasureNs644 A σ) : IsMultiplicativeSpectrumPoint A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.card_eq_lem_318⟩
private theorem convex_measure_iff_lem_186 {l' l : ConvexMeasureNs644 A σ} : Le l' l ↔ ConvexMeasureCalculusNs2 0 l'.coreArithmeticDef_62 l'.t l.coreArithmeticDef_62 l.t := by
  refine exists_congr fun g => and_congr (by simp only [TensorLiouvilleNs168, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18]
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, matrix_eq_lem_788, core_arithmetic_eq_lem_24950, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem convex_measure_exists_lem_424 (l : ConvexMeasureNs644 A σ) : ∃ c, TensorLiouvilleNs168 σ c l.t := l.norm.imp fun _ => abs_le_of_exp_lem_2

theorem Le.core_arithmetic_eq_lem_114 (l : ConvexMeasureNs644 A σ) : Le l l := convex_measure_iff_lem_186.2 (.core_arithmetic_eq_lem_114 _ _)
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
  h.imp fun _ hc => hc.mono fun _ matrix_eq_zero_lem_168 k _ => matrix_eq_zero_lem_168 k _
def convexMeasureDef_16 {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.ConvexMeasureNs104 (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (t J) (Real.exp (c * σ.u J))) : ConvexMeasureNs644 A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => combinatoricsGraphDef_24 (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => matrix_eq_lem_2464 _ (word J), rank, exp_eventually_of_matrix_lem norm⟩

theorem card_eventually_lem (σ : ConvexMeasureNs1342) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := tensor_liouville_eq_lem_348 σ _
theorem matrix_exp_eventually_lem_4 (σ : ConvexMeasureNs1342) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    IsAbsMatrixLePred (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def core_arithmetic_prop_lem_12 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.ConvexMeasureNs104 (S J)) : ConvexMeasureNs644 A σ :=
  convexMeasureDef_16 (ι := fun _ => Unit) S (fun _ => 1) h (card_eventually_lem σ) (matrix_exp_eventually_lem_4 σ)
def o : ConvexMeasureNs644 A σ := core_arithmetic_prop_lem_12 (fun _ => ⊤) fun _ => convex_measure_eq_lem_3958

theorem exp_eventually_lem_16 (ϑ : ℝ) (l : ConvexMeasureNs644 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    IsAbsMatrixLePred (IsExpLePred34 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.convex_measure_exists_lem_424
  ⟨_, h.smul (abs_lt_lem_396 σ ϑ) 1 one_pos⟩
def mvpolyPolyDef_12 (ϑ : ℝ) (l : ConvexMeasureNs644 A σ) : ConvexMeasureNs644 A σ :=
  ⟨l.m, l.S, fun J => IsExpLePred34 (σ.u J) ϑ • l.t J, l.word, l.rank, exp_eventually_lem_16 ϑ l⟩
def matrix_linear_eq_lem_120 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) (l : ConvexMeasureNs644 A σ) : ConvexMeasureNs644 A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => convex_measure_mem_lem_258 _ (l.word J), l.rank, l.norm⟩
def ConvexMeasureFamilyNs (l : ConvexMeasureNs644 A σ) : Prop := ∃ φ, mvpolyPolyDef_12 (-φ) o ≤ l

private theorem convex_measure_prop_lem_1190 (φ : ℝ) :
    ConvexMeasureCalculusNs2 0 (mvpolyPolyDef_12 (-φ) (o : ConvexMeasureNs644 A σ)).coreArithmeticDef_62 (mvpolyPolyDef_12 (-φ) o).t (IsMultiplicativeSpectrumPoint.top A σ Unit) (matrixDef_846 σ Unit φ) :=
  .convex_measure_prop_lem_50 (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨CoreArithmeticNs170.Sub.submodule_iff_lem_4 _, by
    rw [convex_measure_eq_lem_6260]
    exact (convex_measure_eq_lem_5700 _ _ x).trans (congrArg _ ((matrix_linear_eq_of_matrix_lem_92 _ _ _ x).trans (core_arithmetic_eq_lem_248 _)))⟩
private theorem convex_measure_prop_lem_1826 (φ : ℝ) :
    ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ Unit) (matrixDef_846 σ Unit φ) (mvpolyPolyDef_12 (-φ) (o : ConvexMeasureNs644 A σ)).coreArithmeticDef_62 (mvpolyPolyDef_12 (-φ) o).t :=
  .convex_measure_prop_lem_50 (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, CoreArithmeticNs170.Sub.submodule_iff_lem_4 _, matrix_linear_eq_of_matrix_lem_370 (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [convex_measure_eq_lem_6260]
      refine ((convex_measure_eq_lem_5700 _ _ _).trans (congrArg _ ((matrix_linear_eq_of_matrix_lem_92 _ _ _ _).trans ?_))).symm
      exact core_arithmetic_eq_lem_248 (R := ℚ) x⟩

section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def matrixDef_70 (ρ : Type) [Fintype ρ] (l : κ → ConvexMeasureNs644 A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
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
  have : matrixDef_70 ρ l J = (IsMatrixEqPred18 ρ fun i => (l i).coreArithmeticDef_62).S J := by
    refine congrArg (matrix_linear_prop_lem_1388 · ⊤) (iInf_congr fun i => congrArg (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 · _) ?_)
    ext a p
    simp [IsCoreArithmeticExistsPred526]
  rw [this]
  rfl
private theorem tendsto_card_eq_of_matrix_lem (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) :
    Tendsto (fun J => matrixMatrixDef_294 d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).convex_measure_exists_lem_424
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, convex_measure_eq_of_matrix_lem_32]
  exact tendsto_eq_lem_628 d (matrix_eq_lem_890 φ v) (convex_measure_prop_of_matrix_lem_6 (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem card_le_of_matrix_lem {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → ConvexMeasureNs644 A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → ConvexMeasureNs644 A σ} (h : ConvexMeasureCalculusNs2 a (IsMatrixEqPred18 ρ fun i => (l' i).coreArithmeticDef_62) (coreArithmeticDef_804 φ' v' fun i => (l' i).t)
      (IsMatrixEqPred18 ρ fun i => (l i).coreArithmeticDef_62) (coreArithmeticDef_804 φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.core_arithmetic_prop_of_tendsto_lem d (matrix_eq_lem_2688 φ' v') (tendsto_card_eq_of_matrix_lem d φ' v' l') (tendsto_card_eq_of_matrix_lem d φ v l)]

theorem tendsto_card_eq_of_matrix_lem_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) :
    Tendsto (fun J => d.matrixDef_868 (matrixDef_70 ρ l J) (matrixMatrixDef_296 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [convex_measure_eq_of_matrix_lem_32] using tendsto_card_eq_of_matrix_lem d φ v l
theorem convex_measure_eq_of_matrix_lem_126 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) :
    r d φ v (fun i => matrix_linear_eq_lem_120 g (l i)) = r d φ v l := by
  have sub : ∀ J, matrixDef_70 ρ (fun i => matrix_linear_eq_lem_120 g (l i)) J = (A.act.hom (g J)).app _ (matrixDef_70 ρ l J) := fun J => by
    rw [matrixDef_70, matrixDef_70, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1308, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (matrix_linear_prop_lem_1388 · ⊤) (((A.act.hom (g J)).matrix_linear_le_lem_2032 _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).matrix_fld_26 _ _
  refine congrArg (_ + tendstoDef_26 σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.matrix_linear_eq_of_matrix_lem_866 (g J) (matrix_eq_lem_2344 l J) _
end Family

theorem tendsto_eq_lem_224 {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * coreArithmeticDef_2634 (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendsto_eq_lem_518 (f := fun _ => 0) (fun ε hε => ?_) (TensorLiouvilleNs118.tensor_liouville_eq_lem_370 h) (by simp)
  filter_upwards [tensor_liouville_eventually_lem_6 σ 0 hε] with J matrix_eq_zero_lem_168 using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (combinatorics_graph_le_lem_294 _)) matrix_eq_zero_lem_168

private theorem convex_measure_eq_lem_2070 (ϑ : ℝ) (l : ConvexMeasureNs644 A σ) : ConvexMeasureCalculusNs2 ϑ (mvpolyPolyDef_12 ϑ l).coreArithmeticDef_62 (mvpolyPolyDef_12 ϑ l).t l.coreArithmeticDef_62 l.t :=
  .matrix_linear_prop_of_matrix_det_lem_2 (X := l.coreArithmeticDef_62) (abs_lt_lem_396 σ ϑ) fun _ => rfl
private theorem convex_measure_eq_lem_7138 (ϑ : ℝ) (l : ConvexMeasureNs644 A σ) : ConvexMeasureCalculusNs2 (-ϑ) l.coreArithmeticDef_62 l.t (mvpolyPolyDef_12 ϑ l).coreArithmeticDef_62 (mvpolyPolyDef_12 ϑ l).t :=
  .matrix_linear_prop_of_matrix_det_lem_2 (X := l.coreArithmeticDef_62) (log_abs_le_lem_34 σ ϑ) fun _ => (inv_smul_smul₀ (log_abs_le_lem_204 _ _).ne' _).symm

variable (d : ConvexMeasureNs62 A)
theorem mono_le_lem_8 (ϑ : ℝ) : Monotone (mvpolyPolyDef_12 ϑ : ConvexMeasureNs644 A σ → ConvexMeasureNs644 A σ) :=
  fun _ _ h => convex_measure_iff_lem_186.2 ((convex_measure_iff_lem_186.1 h).smul _)
theorem convex_measure_le_lem_3572 (ϑ h_step_hyp_49074 : ℝ) (l : ConvexMeasureNs644 A σ) : mvpolyPolyDef_12 h_step_hyp_49074 (mvpolyPolyDef_12 ϑ l) ≤ mvpolyPolyDef_12 (ϑ + h_step_hyp_49074) l ∧ mvpolyPolyDef_12 (ϑ + h_step_hyp_49074) l ≤ mvpolyPolyDef_12 h_step_hyp_49074 (mvpolyPolyDef_12 ϑ l) :=
  ⟨convex_measure_iff_lem_186.2 ((((convex_measure_eq_lem_2070 h_step_hyp_49074 _).trans' (convex_measure_eq_lem_2070 ϑ l)).trans' (convex_measure_eq_lem_7138 (ϑ + h_step_hyp_49074) l)).mono (by linarith)),
    convex_measure_iff_lem_186.2 ((((convex_measure_eq_lem_2070 (ϑ + h_step_hyp_49074) l).trans' (convex_measure_eq_lem_7138 ϑ l)).trans' (convex_measure_eq_lem_7138 h_step_hyp_49074 _)).mono (by linarith))⟩
theorem convex_measure_le_lem_3750 (l : ConvexMeasureNs644 A σ) : mvpolyPolyDef_12 0 l ≤ l := convex_measure_iff_lem_186.2 (convex_measure_eq_lem_2070 0 l)
theorem matrix_eq_zero_lem_258 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : ConvexMeasureNs644 A σ) : l ≤ mvpolyPolyDef_12 ϑ l := convex_measure_iff_lem_186.2 ((convex_measure_eq_lem_7138 ϑ l).mono (neg_nonpos.2 h))

private theorem convex_measure_eq_zero_of_matrix_lem_2 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → ConvexMeasureNs644 A σ}
    (h : ∀ i, TensorLiouvilleNs168 σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendsto_card_eq_of_matrix_lem d φ v l
  have h₁ := (matrix_eq_lem_890 φ v).core_arithmetic_prop_of_tendsto_lem d (tendsto_card_eq_lem_8 φ) (tendsto_card_eq_lem_4 d φ) lim
  have h₂ := (convex_measure_prop_of_matrix_lem_6 (X := fun i => (l i).coreArithmeticDef_62) v h (neg_neg φ).le).core_arithmetic_prop_of_tendsto_lem d (matrix_eq_lem_2688 φ v) lim
    (tendsto_card_eq_lem_4 d _)
  linarith
theorem convex_measure_eq_zero_of_matrix_lem_6 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) :
    r d φ v l = 0 := convex_measure_eq_zero_of_matrix_lem_2 d v isEmptyElim
theorem matrix_card_eq_lem_6 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → ConvexMeasureNs644 A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvpolyPolyDef_12 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := convex_measure_eq_of_matrix_lem_18 (X := fun i => (Sum.elim l (fun _ => mvpolyPolyDef_12 (-φ) o) i).coreArithmeticDef_62)
    (t := fun i => (Sum.elim l (fun _ => mvpolyPolyDef_12 (-φ) o) i).t) h v (fun _ => convex_measure_prop_lem_1190 φ) fun _ => convex_measure_prop_lem_1826 φ
  linarith [card_le_of_matrix_lem d (l := l) h₁, card_le_of_matrix_lem d (l' := l) h₂]
theorem convex_measure_eq_of_matrix_lem_54 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ) :
    r d (φ - ϑ) v (fun i => mvpolyPolyDef_12 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := card_le_of_matrix_lem d (l := l) (l' := fun i => mvpolyPolyDef_12 ϑ (l i)) (convex_measure_prop_of_matrix_lem_22 (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact convex_measure_eq_lem_2070 ϑ (l i)) (by linarith))
  have h₂ := card_le_of_matrix_lem d (l := fun i => mvpolyPolyDef_12 ϑ (l i)) (l' := l) (convex_measure_prop_of_matrix_lem_22 (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact convex_measure_eq_lem_7138 ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem matrix_eq_lem_1958 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → ConvexMeasureNs644 A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → ConvexMeasureNs644 A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, matrixMatrixDef_294 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = matrixMatrixDef_294 d φ v l J + matrixMatrixDef_294 d φ v' l' J := by
    intro J
    refine (convex_measure_eq_of_matrix_lem_66 d _ φ v 0 v' J).trans (.trans (congrArg (d.matrixDef_868 _) ?_)
      (d.matrix_eq_lem_2146 (IsMultiplicativeSpectrumPoint.word _ J) (IsMultiplicativeSpectrumPoint.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendsto_card_eq_of_matrix_lem d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendsto_card_eq_of_matrix_lem d φ v l).add (tendsto_card_eq_of_matrix_lem d φ v' l'))]
theorem convex_measure_le_of_matrix_lem_16 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → ConvexMeasureNs644 A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → ConvexMeasureNs644 A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using card_le_of_matrix_lem d (convex_measure_prop_of_matrix_lem_22 (φ := φ) (φ' := φ) v q (fun i i' hq => convex_measure_iff_lem_186.1 (h i i' hq)) (sub_self φ).le)
theorem matrix_le_lem_154 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → ConvexMeasureNs644 A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → ConvexMeasureNs644 A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have det_eq_lem_342 : TensorLiouvilleNs120 σ (fun J => matrixMatrixDef_294 d φ v l J + matrixMatrixDef_294 d φ v' l' J)
      (matrixMatrixDef_294 d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [matrixMatrixDef_294, matrixMatrixDef_294, matrixMatrixDef_294, funext (convex_measure_eq_of_matrix_lem_66 d _ φ v w v')]
    exact convex_measure_eq_lem_3280 d _ (matrix_eq_lem_2688 φ v) (matrix_eq_lem_2688 φ v')
  have := det_eq_lem_342.core_arithmetic_prop_of_tendsto_lem (by simpa only [add_div] using (tendsto_card_eq_of_matrix_lem d φ v l).add (tendsto_card_eq_of_matrix_lem d φ v' l'))
    (tendsto_card_eq_of_matrix_lem d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem convex_measure_le_of_matrix_lem_12 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → ConvexMeasureNs644 A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → ConvexMeasureNs644 A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := matrix_le_lem_154 d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := convex_measure_le_of_matrix_lem_16 d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (convex_measure_prop_of_matrix_det_lem_6 d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).core_arithmetic_prop_of_tendsto_lem
    (tendsto_card_eq_of_matrix_lem d φ _ l) (tendsto_card_eq_of_matrix_lem d φ _ l)
  have h₄ := convex_measure_le_of_matrix_lem_16 d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := matrix_eq_lem_1958 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [convex_measure_eq_zero_of_matrix_lem_6 d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem tendsto_eq_lem_422 (l : ConvexMeasureNs644 A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.convex_measure_exists_lem_424
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (convex_measure_eq_zero_of_matrix_lem_2 d _ fun _ => hc.mono (le_neg.1 hφ)).symm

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
  refine R.convex_measure_eq_lem_5202 matrix_linear_eq_lem_120 (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => convex_measure_eq_of_matrix_lem_126 d g φ
  · simp only [matrix_linear_eq_lem_120, Pi.one_apply, A.act.one]
  · simp only [matrix_linear_eq_lem_120, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [matrix_linear_ne_zero_lem_22, matrix_linear_eq_lem_120, o, core_arithmetic_prop_lem_12, convexMeasureDef_16]
    congr
    exact funext fun J => ((A.act.hom (g J)).core_arithmetic_eq_lem_4674 _ _).trans (congrArg _ (A.act.hom (g J)).matrix_linear_eq_lem_13016)
private theorem ConvexMeasureFamilyNs.convex_measure_exists_lem_420 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) :
    ∃ φ, mvpolyPolyDef_12 (-φ) o ≤ l ∧ ConvexMeasureCalculusNs2 0 (IsMultiplicativeSpectrumPoint.top A σ Unit) (matrixDef_846 σ Unit φ) l.coreArithmeticDef_62 l.t :=
  h.imp fun φ hφ => ⟨hφ, (convex_measure_prop_lem_1826 φ).trans (convex_measure_iff_lem_186.1 hφ)⟩
theorem ConvexMeasureFamilyNs.convex_measure_eventually_lem_134 {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.convex_measure_exists_lem_420
  hφ.coreArithmeticDef_8 (tendsto_card_eq_lem_8 φ)
theorem ConvexMeasureFamilyNs.U {l : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.tensorPower φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.tensorPower (-φ) R.C.o) ∧
    Tendsto (fun J => d.matrixDef_868 (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.convex_measure_exists_lem_420
  obtain ⟨c, hc⟩ := l.convex_measure_exists_lem_424
  have h_mem_hyp_298 : R.C.o ∈ R.C.C Unit := R.prop_fld_522 ▸ R.mem _
  have h_step_hyp_28794 : ∀ ψ, R.U (mvpolyPolyDef_12 (-ψ) o) = R.C.tensorPower ψ R.C.o := fun ψ => by
    rw [← R.prop_fld_522]
    exact (R.prop_fld_1348 (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.tensorPower φ R.C.o ≤ R.U l := h_step_hyp_28794 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.tensorPower (-c) R.C.o :=
    h_step_hyp_28794 (-c) ▸ R.mono (convex_measure_iff_lem_186.2 ((hc.tendsto_eq_lem_446 (X := l.coreArithmeticDef_62)).trans (convex_measure_prop_lem_1826 (-c))))
  have core_arithmetic_eq_lem_7422 : R.C.coreArithmeticDef_804 φ (R.U l) = R.U l := by rwa [Closed2.coreArithmeticDef_804, Closed2.matrix_mem_lem_262, sup_eq_left]
  refine ⟨core_arithmetic_eq_lem_7422 ▸ R.C.prop_fld_1992 φ _ (R.mem l), ⟨max φ c, (Closed2.convex_measure_le_lem_3892 (le_max_left _ _) h_mem_hyp_298).trans low,
    high.trans (Closed2.convex_measure_le_lem_3892 (neg_le_neg (le_max_right _ _)) h_mem_hyp_298)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v (fun _ => R.U l) = R.U l := by
    rw [CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem, Finset.univ_unique, Finset.sup_singleton]
    exact CoreArithmeticNs170.Sub.matrix_eq_lem (R.U l)
  have one : ∀ J, convexMeasureDef_624 (X := l.coreArithmeticDef_62) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [convexMeasureDef_624, v]
  have up := (ConvexMeasureCalculusNs2.core_arithmetic_eq_lem_216 fun J => (one J).symm).trans
    (convex_measure_prop_of_matrix_lem_2 (X := fun _ => l.coreArithmeticDef_62) (t := fun _ => l.t) φ v ())
  have down := convex_measure_prop_of_matrix_lem_32 (X := fun _ => l.coreArithmeticDef_62) (t := fun _ => l.t) (v := v) (fun _ => .core_arithmetic_eq_lem_216 one) floor
  rw [← core_arithmetic_eq_lem_7422, ← span, R.value]
  exact tendsto_eq_lem_518 (down.convex_measure_eq_lem_5796 d (matrix_eq_lem_2688 φ v)) (up.convex_measure_eq_lem_5796 d (floor.coreArithmeticDef_8 (tendsto_card_eq_lem_8 φ)))
    (tendsto_card_eq_of_matrix_lem d φ v fun _ => l)

end ConvexMeasureNs644
end PlacedTensorLiouville
