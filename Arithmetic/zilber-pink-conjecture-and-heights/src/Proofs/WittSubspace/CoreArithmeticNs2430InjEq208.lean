import Proofs.CoreArithmetic.CoreArithmeticNs2430CombinatoricsGraphNs272
import Proofs.WittSubspace.CoreArithmeticNs2854WittSubspaceMatrix

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs462

theorem inj_eq_lem_208 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section CoreArithmeticNs502

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_eq_of_inj_lem_26 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot)) (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ coeff_ne_zero_of_val_lem
    have h : top β' ≠ top β := fun h => coeff_ne_zero_of_val_lem (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem witt_subspace_eq_of_matrix_inj_lem_4 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : WittSubspaceNs46 p)
    (w : Matrix σ A (WittSubspaceNs46 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixMatrixDef_234 top bot t w α = matrixZmodMatrixDef_14 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixMatrixDef_234, matrixZmodMatrixDef_14, sum_eq_of_inj_lem_26 hinj β]
    simp
  · simp [matrixMatrixDef_234, matrixZmodMatrixDef_14, hsep]

theorem witt_subspace_eq_of_matrix_inj_lem (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : WittSubspaceNs46 p)
    (w : Matrix σ A (WittSubspaceNs46 p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixZmodMatrixDef_14 (top β) (bot β) (t' - u) (matrixMatrixDef_234 top bot u w) α = matrixZmodMatrixDef_14 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixMatrixDef_234, matrixZmodMatrixDef_14, sum_eq_of_inj_lem_26 hinj β]
    simp [hsep]
    ring
  · simp [matrixMatrixDef_234, matrixZmodMatrixDef_14, hsep]

theorem witt_subspace_eq_of_matrix_lem_52 (β : B) (t' u : WittSubspaceNs46 p) (w : Matrix σ A (WittSubspaceNs46 p)) (α : σ) (hα : ¬(α = top β ∨ α = bot β)) :
    matrixZmodMatrixDef_14 (top β) (bot β) (t' - u) (matrixMatrixDef_234 top bot u w) α = matrixMatrixDef_234 top bot u w α := by
  have h : top β ≠ α := fun h => hα (Or.inl h.symm)
  funext l
  simp [matrixZmodMatrixDef_14, matrixMatrixDef_234, h]

end CoreArithmeticNs502

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → towerBound → ZMod (p ^ n)}

theorem witt_subspace_eq_of_matrix_lem_86 (hr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (S : σ → Prop) [DecidablePred S]
    {M M' : Matrix σ A (WittSubspaceNs46 p)} (hM : IsFrame M) (hM' : IsFrame M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a IsConvexMeasureExistsPred82 hM hs, hr.sub Z M' (Function.Embedding.subtype S) a IsConvexMeasureExistsPred82 hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

theorem witt_subspace_eq_zero_of_matrix_lem_6 [DecidableEq σ] (hr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (S : σ → Prop)
    {M : Matrix σ A (WittSubspaceNs46 p)} (hM : IsFrame M) {a b : σ × Fin n → ℝ≥0} (ha : ∀ x, S x.1 → a x = 0)
    (hb : ∀ y, ¬ S y.1 → b y = 0) : tensorLiouvilleDef_126 (ξ Z M a) (ξ Z M b) = 0 := by
  rw [hr.gram Z M a b IsConvexMeasureExistsPred82 hM]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [ha x (hxy ▸ hy)]
      simp
    · simp [Heights.matrixMatrixDef_4, hxy]
  · simp [hb y hy]

theorem witt_subspace_eq_of_matrix_lem_56 [DecidableEq σ] (hr : MatrixSumZmodStruct8 ζ ξ κ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (S : σ → Prop)
    {M M' : Matrix σ A (WittSubspaceNs46 p)} (hM : IsFrame M) (hM' : IsFrame M') {a e : σ × Fin n → ℝ≥0}
    (h_dvd_hyp_70 : ∀ y, S y.1 → e y = a y) (he : ∀ y, ¬ S y.1 → e y = 0) :
    tensorLiouvilleDef_126 (ξ Z M a) (ξ Z M e) = norm_integral_eq_of_measurable_lem (ξ Z M' e) ^ 2 := by
  have hsq : norm_integral_eq_of_measurable_lem (ξ Z M' e) ^ 2 = tensorLiouvilleDef_126 (ξ Z M' e) (ξ Z M' e) := by simp [CoreArithmeticNs3666.tensorLiouvilleDef_126]
  rw [hsq, hr.gram Z M a e IsConvexMeasureExistsPred82 hM, hr.gram Z M' e e IsConvexMeasureExistsPred82 hM']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [h_dvd_hyp_70 x (hxy ▸ hy)]
    · simp [Heights.matrixMatrixDef_4, hxy]
  · simp [he y hy]

end WittSubspaceNs462

open Classical in
theorem witt_subspace_eq_lem_1594 : WittSubspaceNs462 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β c IsConvexMeasureExistsPred82 hw hinj hP
  obtain ⟨B₀, core_arithmetic_eq_lem_21894, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hframe : ∀ t, IsFrame (matrixMatrixDef_234 top bot t w) := fun t => CoreArithmeticNs2854.WittSubspaceNs660.witt_subspace_prop_of_matrix_inj_lem_6 hinj t hw
  have h_step_hyp_40852 : ∀ (t : WittSubspaceNs46 p) {M : Matrix σ A (WittSubspaceNs46 p)}, IsFrame M → IsFrame (matrixZmodMatrixDef_14 (top β) (bot β) t M) :=
    fun t _ hM => CoreArithmeticNs2854.WittSubspaceNs660.witt_subspace_prop_of_matrix_inj_lem_6 (WittSubspaceNs462.inj_eq_lem_208 (hsep β β)) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := wittSubspaceDef_908 (top β) (bot β) a with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => ite_eq_right hx
  have h_dvd_hyp_70 : ∀ x : σ × Fin n, S x.1 → e x = a x := fun x hx => ite_eq_left hx
  have h_step_hyp_52800 : ∀ t, ξ Z (matrixMatrixDef_234 top bot t w) e = ξ Z (matrixZmodMatrixDef_14 (top β) (bot β) t w) e := fun t =>
    WittSubspaceNs462.witt_subspace_eq_of_matrix_lem_86 hr IsConvexMeasureExistsPred82 S (hframe t) (h_step_hyp_40852 t hw) (WittSubspaceNs462.witt_subspace_eq_of_matrix_inj_lem_4 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 core_arithmetic_eq_lem_21894 h (Finset.mem_insert_self _ _)
  refine ⟨hP.fin, (hB _ hsB s rfl).1.trans (h_step_hyp_52800 s).symm, ?_, ?_⟩
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra h_step_hyp_23630
    exact ht ((hB t h_step_hyp_23630 _ (WittVector.teichmuller_coeff_zero p t)).1.trans (h_step_hyp_52800 _).symm)
  have matrix_linear_eq_lem_5466 : c.matrix_linear_le_lem_12 ≤ sumDef_164 κ top bot e := by
    refine hP.dg.trans (le_of_eq ?_)
    unfold sumDef_164
    rw [Finset.sum_eq_single β]
    · intro β' _ coeff_ne_zero_of_val_lem
      have h1 : ∀ j, e (top β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact coeff_ne_zero_of_val_lem (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ j, e (bot β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact coeff_ne_zero_of_val_lem (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Heights.mass_2, h1, h2]
    · simp
  have core_arithmetic_eq_lem_15176 : ∀ v, tensorLiouvilleDef_126 (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) e) ≤
      c.convex_measure_le_lem_46 (zmodZmodDef_250 (N v : ZMod p)) (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) := by
    intro v
    set u : WittSubspaceNs46 p := (N v : WittSubspaceNs46 p) with hu
    set r : σ × Fin n → ℝ≥0 := fun x => if S x.1 then 0 else a x with hr'
    have hsplit : a = e + r := by
      funext x
      by_cases hx : S x.1
      · simp [h_dvd_hyp_70 x hx, hr', hx]
      · simp [he0 x hx, hr', hx]
    have hr0 : ∀ x, ¬¬S x.1 → r x = 0 := fun x hx => ite_eq_left (not_not.1 hx)
    have matrix_linear_exists_lem_288 : zmodZmodDef_250 (N v : ZMod p) = ((u.coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p) : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) := by
      simp only [zmodZmodDef_250, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 core_arithmetic_eq_lem_21894 h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hcon : norm_integral_eq_of_measurable_lem (ξ Z w e) ^ 2 ≤ c.convex_measure_le_lem_46 (zmodZmodDef_250 (N v : ZMod p)) (ξ Z (matrixMatrixDef_234 top bot u w) e) := by
      rw [matrix_linear_exists_lem_288, h_step_hyp_52800]
      exact (hB _ huB u rfl).2
    have hcst : tensorLiouvilleDef_126 (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) (ξ Z (matrixMatrixDef_234 top bot u w) r)) c = 0 := by
      refine tendsto_nhds_unique (ConvexMeasureNs2026.ConvexMeasureNs1422.tendsto_eq_lem_522 _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
        ((Set.Finite.insert OnePoint.infty (B₀.finite_toSet.image fun t : MatrixLinearNs370.AlgClosureLoc6 p => (t : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra h_step_hyp_23630
        apply hx
        set t' := WittVector.teichmuller p t
        have hw' : IsFrame (matrixZmodMatrixDef_14 (top β) (bot β) (t' - u) (matrixMatrixDef_234 top bot u w)) := h_step_hyp_40852 _ (hframe u)
        have h1 := WittSubspaceNs462.witt_subspace_eq_of_matrix_lem_86 hr IsConvexMeasureExistsPred82 (fun α => ¬ S α) hw' (hframe u)
          (WittSubspaceNs462.witt_subspace_eq_of_matrix_lem_52 β t' u w) hr0
        have h2 := WittSubspaceNs462.witt_subspace_eq_of_matrix_lem_86 hr IsConvexMeasureExistsPred82 S hw' (h_step_hyp_40852 t' hw)
          (WittSubspaceNs462.witt_subspace_eq_of_matrix_inj_lem hinj β t' u w) he0
        beta_reduce
        rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, (hB t h_step_hyp_23630 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h1, ← h2]
        exact (WittSubspaceNs462.witt_subspace_eq_zero_of_matrix_lem_6 hr IsConvexMeasureExistsPred82 S hw' (fun x hx => ite_eq_left hx) he0).symm
    have hza : ξ Z (matrixMatrixDef_234 top bot u w) a = ξ Z (matrixMatrixDef_234 top bot u w) e ⊞₂ ξ Z (matrixMatrixDef_234 top bot u w) r := by
      conv_lhs => rw [hsplit]
      exact hr.add Z _ e r IsConvexMeasureExistsPred82 (hframe u)
    have prod_prop_lem := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 c (zmodZmodDef_250 (N v : ZMod p)) (ξ Z (matrixMatrixDef_234 top bot u w) e) (ξ Z (matrixMatrixDef_234 top bot u w) r)
    rw [hcst, ← hza] at prod_prop_lem
    rw [WittSubspaceNs462.witt_subspace_eq_of_matrix_lem_56 hr IsConvexMeasureExistsPred82 S (hframe u) hw h_dvd_hyp_70 he0]
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => core_arithmetic_eq_lem_15176 v
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
