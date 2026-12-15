module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleLe
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticNs3316

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_eq_lem_1992 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (Matrix.fromCols v v') (Sum.elim U U') = submodule_abs_le_of_matrix_lem v U ⊔ submodule_abs_le_of_matrix_lem v' U' := by
  rw [submodule_abs_le_of_matrix_lem, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem core_arithmetic_eq_of_matrix_lem_82 (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem v (fun i => U i ⊔ U' i) = submodule_abs_le_of_matrix_lem v U ⊔ submodule_abs_le_of_matrix_lem v U' := by
  rw [convex_measure_eq_of_matrix_lem_92, convex_measure_eq_of_matrix_lem_92, convex_measure_eq_of_matrix_lem_92, submodule_eq_lem_424]
  exact Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _

theorem core_arithmetic_eq_of_matrix_lem_560 {v : Matrix ρ κ R} (h : CoreArithmeticEvalNs v) (V : M.Sub Unit) : submodule_abs_le_of_matrix_lem v (fun _ => V) = V.pow ρ := by
  have hpi : coreArithmeticDef_34 (fun _ : κ => V) = V.pow (Unit × κ) :=
    submodule_iff_lem_212 fun x => by simp only [matrix_linear_iff_lem_6, submodule_iff_lem_6, Prod.forall, Unique.forall_iff]
  obtain ⟨s, hs⟩ := h
  rw [convex_measure_eq_of_matrix_lem_92, hpi]
  refine core_arithmetic_eq_of_matrix_lem_594 ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩ V
  exact (Fintype.sum_prod_type _).trans (Fintype.sum_unique _)
end CoreArithmeticNs170.Sub

namespace ConvexMeasureNs1812
variable {T : Type} [Preorder T] {τ : ConvexMeasureNs1812 T}

def coreArithmeticDef_1418 (τ : ConvexMeasureNs1812 T) (ϑ : ℝ) (p : T × ℝ) : T × ℝ := (τ.sh ϑ p.1, p.2 - ϑ)

namespace CoreArithmeticNs866
variable (R : τ.CoreArithmeticNs866) {ρ κ : Type} [Fintype ρ] [Fintype κ]

def CoreArithmeticNs16 (φ : ℝ) : R.N.toCoreArithmeticNs170.Sub Unit := R.U (τ.sh (-φ) τ.o)
def coreArithmeticDef_56 (p : T × ℝ) : R.N.toCoreArithmeticNs170.Sub Unit := R.U p.1 ⊔ R.CoreArithmeticNs16 p.2

theorem core_arithmetic_eq_lem_19812 (ϑ h_step_hyp_49074 : ℝ) (l : T) : R.U (τ.sh h_step_hyp_49074 (τ.sh ϑ l)) = R.U (τ.sh (ϑ + h_step_hyp_49074) l) :=
  le_antisymm (R.mono (τ.convex_measure_le_lem_3572 ϑ h_step_hyp_49074 l).1) (R.mono (τ.convex_measure_le_lem_3572 ϑ h_step_hyp_49074 l).2)

theorem core_arithmetic_eq_lem_20608 (l : T) : R.U (τ.sh 0 l) = R.U l :=
  le_antisymm (R.mono (τ.convex_measure_le_lem_3750 l)) (R.mono (τ.matrix_eq_zero_lem_258 0 le_rfl l))

theorem core_arithmetic_eq_lem_3158 (φ ϑ : ℝ) : R.CoreArithmeticNs16 (φ - ϑ) = R.U (τ.sh ϑ (τ.sh (-φ) τ.o)) := by
  rw [core_arithmetic_eq_lem_19812, CoreArithmeticNs16, neg_sub, sub_eq_neg_add]

theorem core_arithmetic_eq_lem_8560 : Antitone R.CoreArithmeticNs16 := fun φ φ' h => by
  have := R.mono (τ.matrix_eq_zero_lem_258 (φ' - φ) (sub_nonneg.2 h) (τ.sh (-φ') τ.o))
  rwa [← core_arithmetic_eq_lem_3158, sub_sub_cancel] at this

theorem core_arithmetic_eq_lem_944 (ϑ : ℝ) (p : T × ℝ) : R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ p) = R.U (τ.sh ϑ p.1) ⊔ R.CoreArithmeticNs16 (p.2 - ϑ) := rfl

theorem core_arithmetic_eq_lem_3264 (ϑ : ℝ) : R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ (τ.o, 0)) = R.CoreArithmeticNs16 (-ϑ) := by
  rw [core_arithmetic_eq_lem_944, zero_sub, CoreArithmeticNs16, neg_neg, sup_idem]

theorem matrix_card_le_lem_6 : R.coreArithmeticDef_56 (τ.o, 0) = R.CoreArithmeticNs16 0 := by
  rw [coreArithmeticDef_56, CoreArithmeticNs16, neg_zero, core_arithmetic_eq_lem_20608, sup_idem]

theorem card_eq_of_matrix_lem_10 {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (submodule_abs_le_of_matrix_lem v (fun i => R.U (l i)) ⊔ (R.CoreArithmeticNs16 φ).pow ρ) ((R.CoreArithmeticNs16 φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  rw [← τ.matrix_card_eq_lem_6 φ φ' h, ← R.value, ← core_arithmetic_eq_of_matrix_lem_560 (v := 1) (matrix_inj_eq_lem_28.2 ⟨1, one_mul _⟩),
    ← matrix_eq_lem_1992]
  congr 2
  funext i
  cases i <;> rfl

theorem card_eq_lem_156 {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.CoreArithmeticNs16 φ).pow ρ) ((R.CoreArithmeticNs16 φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  simpa [submodule_abs_le_of_matrix_lem, τ.convex_measure_eq_zero_of_matrix_lem_6] using R.card_eq_of_matrix_lem_10 h (0 : Matrix ρ Empty ℤ) Empty.elim

theorem core_arithmetic_eq_lem_8906 {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.CoreArithmeticNs16 φ) (R.CoreArithmeticNs16 φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [matrix_mem_lem_262] using R.card_eq_lem_156 (ρ := Unit) h

theorem abs_ne_lem_32 (φ φ' : ℝ) : R.N.rel (R.CoreArithmeticNs16 φ) (R.CoreArithmeticNs16 φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · rw [R.core_arithmetic_eq_lem_8906 h]; exact ENNReal.ofReal_ne_top
  · rw [R.N.convex_measure_eq_zero_lem_766 (R.core_arithmetic_eq_lem_8560 h)]; exact ENNReal.zero_ne_top

theorem core_arithmetic_eq_lem_324 (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.CoreArithmeticNs16 φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h : CoreArithmeticEvalNs (Matrix.of fun _ _ : Unit => (1 : ℤ)) := ⟨Matrix.of fun _ _ => 1, by simp [Matrix.mul_apply]⟩
  have core_arithmetic_eq_lem_15176 := R.value φ (Matrix.of fun _ _ : Unit => (1 : ℤ)) fun _ => l
  rwa [core_arithmetic_eq_of_matrix_lem_560 h, matrix_mem_lem_262, matrix_mem_lem_262] at core_arithmetic_eq_lem_15176

theorem matrix_eq_lem_2232 (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (submodule_abs_le_of_matrix_lem v fun i => R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ (a i))) ((R.CoreArithmeticNs16 (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v) (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  rw [← τ.convex_measure_eq_of_matrix_lem_54 φ ϑ, ← R.value]
  simp only [core_arithmetic_eq_lem_944, core_arithmetic_eq_of_matrix_lem_82, ← matrix_eq_lem_1992]
  congr 2
  funext i
  cases i
  exacts [rfl, R.core_arithmetic_eq_lem_3158 _ _]

theorem core_arithmetic_eventually_lem_108 (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.CoreArithmeticNs16 (φ - ϑ) ≤ R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => (R.core_arithmetic_eq_lem_8560 (sub_le_sub_right h ϑ)).trans le_sup_right

theorem core_arithmetic_eventually_lem_24 (e : CoreArithmeticNs3316 ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 ϑ)) ((R.CoreArithmeticNs16 (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, h_eq_hyp_158, he⟩ := e.mvpoly_poly_abs_eq_lem.{0}
  have h_mem_hyp_2074 : ∀ {μ : Type} [Fintype μ] (v : Matrix μ (Unit × Fin n) ℤ), ∃ c : ℝ → ℝ, ∀ ϑ φ,
      R.N.rel ((coreArithmeticDef_34 fun j => R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ (a j))).map v) ((R.CoreArithmeticNs16 (φ - ϑ)).pow μ) = ENNReal.ofReal (c φ) :=
    fun v => ⟨_, fun ϑ φ => (congrArg (R.N.rel · _) (convex_measure_eq_of_matrix_lem_92 (fun j i => v j ((), i)) _).symm).trans
      (R.matrix_eq_lem_2232 ϑ φ _ a)⟩
  obtain ⟨c, hc⟩ := h_mem_hyp_2074 (Matrix.fromRows k p)
  obtain ⟨c', hc'⟩ := h_mem_hyp_2074 k
  refine ⟨fun φ => ENNReal.ofReal (c φ) - ENNReal.ofReal (c' φ), fun ϑ => ?_⟩
  refine (eventually_all.2 fun j => R.core_arithmetic_eventually_lem_108 ϑ (a j)).mono fun φ hφ =>
    ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hle : (R.CoreArithmeticNs16 (φ - ϑ)).pow (Unit × Fin n) ≤ coreArithmeticDef_34 fun j => R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ (a j)) :=
    fun x hx => matrix_linear_iff_lem_6.2 fun j => hφ j (submodule_iff_lem_6.1 hx ((), j))
  have h := R.N.matrix_eq_lem_188 h_eq_hyp_158 hle
  rw [hc, hc'] at h
  rw [he]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans h.symm)

theorem core_arithmetic_eq_lem_25398 (ϑ h_step_hyp_49074 : ℝ) (e e' : CoreArithmeticNs3316 ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 ϑ)) (e'.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 ϑ)) =
      R.N.rel (e.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 h_step_hyp_49074)) (e'.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 h_step_hyp_49074)) := by
  classical
  obtain ⟨c, hc⟩ := R.core_arithmetic_eventually_lem_24 e
  obtain ⟨c', hc'⟩ := R.core_arithmetic_eventually_lem_24 (.IsMatrixIffPred12 1 e e')
  have key : ∀ ϑ, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 ϑ)) (e'.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 ϑ)) = c φ - c' φ := fun ϑ => by
    filter_upwards [hc ϑ, hc' ϑ, (CoreArithmeticNs3316.IsMatrixIffPred12 1 e e').core_arithmetic_eventually_lem_40 (U := fun _ => R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 ϑ)
      (R.core_arithmetic_eventually_lem_108 ϑ)] with φ h h' hle
    rw [eval, Sub.matrix_eq_lem_2506] at h' hle
    rw [← h.2, R.N.rel_add hle inf_le_left, h'.2, ENNReal.add_sub_cancel_right h'.1, R.N.prop_fld_2318]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key h_step_hyp_49074)).exists
  rw [h, h']

theorem core_arithmetic_eq_lem_18538 (p : T × ℝ) : R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 0 p) = R.coreArithmeticDef_56 p := by
  rw [core_arithmetic_eq_lem_944, core_arithmetic_eq_lem_20608, sub_zero, coreArithmeticDef_56]

def coreArithmeticDef_6 : CoreArithmeticNs R.N (T × ℝ) where
  U := R.coreArithmeticDef_56
  o := (τ.o, 0)
  σ := τ.coreArithmeticDef_1418
  isom s _ _ e e' := by
    rw [R.core_arithmetic_eq_lem_25398 s 0, show R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 0 = R.coreArithmeticDef_56 from funext R.core_arithmetic_eq_lem_18538]
  prop_fld_10 s t p := by
    simp only [coreArithmeticDef_56, coreArithmeticDef_1418, core_arithmetic_eq_lem_19812, sub_sub, add_comm s t]
  prop_fld_2094 := R.core_arithmetic_eq_lem_18538
  fin p := by
    rw [matrix_card_le_lem_6]
    refine ⟨ne_top_of_le_ne_top ?_ (by simpa [coreArithmeticDef_56] using R.N.core_arithmetic_le_lem_1324 (R.U p.1) (R.CoreArithmeticNs16 0) (R.CoreArithmeticNs16 p.2) (R.CoreArithmeticNs16 0)),
      ne_top_of_le_ne_top (R.abs_ne_lem_32 0 p.2) (R.N.convex_measure_le_lem_3936 _ le_sup_right)⟩
    exact ENNReal.add_ne_top.2 ⟨R.core_arithmetic_eq_lem_324 0 p.1 ▸ ENNReal.ofReal_ne_top, R.abs_ne_lem_32 _ _⟩
  chain s hs p := sup_le_sup (R.mono (τ.matrix_eq_zero_lem_258 s hs _)) (R.core_arithmetic_eq_lem_8560 (sub_le_self _ hs))
  prop_fld_1616 s hs := by rw [core_arithmetic_eq_lem_3264, matrix_card_le_lem_6, R.core_arithmetic_eq_lem_8906 (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem core_arithmetic_eq_lem_7606 (p : T × ℝ) : R.N.MatrixLinearExpansionNs atTop (fun _ => R.coreArithmeticDef_56 p) fun φ : ℝ => R.CoreArithmeticNs16 (-φ) := by
  refine CoreArithmeticNs3730.MatrixLinearExpansionNs.matrix_card_le_lem_2 ?_ (.core_arithmetic_le_lem_78 ((eventually_ge_atTop (-p.2)).mono fun φ h => R.core_arithmetic_eq_lem_8560 (neg_le.1 h)))
  simpa only [CoreArithmeticNs3730.MatrixLinearExpansionNs, core_arithmetic_eq_lem_324, ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.tendsto_ofReal ((τ.tendsto_eq_lem_422 p.1).comp tendsto_neg_atTop_atBot)

theorem core_arithmetic_prop_of_prime_lem_8 : R.coreArithmeticDef_6.coreArithmeticDef_1058.ArtinGaloisNs2378 := by
  refine R.coreArithmeticDef_6.core_arithmetic_prop_of_prime_lem_8 (fun p => ?_) fun p => .core_arithmetic_le_lem_78 ((eventually_ge_atTop p.2).mono fun φ h => ?_)
  · simpa only [coreArithmeticDef_6, core_arithmetic_eq_lem_3264] using R.core_arithmetic_eq_lem_7606 p
  · simp only [coreArithmeticDef_6, core_arithmetic_eq_lem_3264, neg_neg]
    exact (R.core_arithmetic_eq_lem_8560 h).trans le_sup_right

theorem matrix_card_eq_lem (φ : ℝ) (ρ : Type) [Fintype ρ] : R.coreArithmeticDef_6.coreArithmeticDef_1058.convexMeasureDef_204 φ ρ = (R.CoreArithmeticNs16 φ).pow ρ := by
  refine (R.coreArithmeticDef_6.matrix_card_eq_lem φ ρ).trans (congrArg (pow ρ) ?_)
  simp only [coreArithmeticDef_6, core_arithmetic_eq_lem_3264, neg_neg]

theorem card_eq_of_matrix_lem_16 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.coreArithmeticDef_6.coreArithmeticDef_1058.convex_measure_eq_lem_7024 (submodule_abs_le_of_matrix_lem v (fun i => R.U (l i)) ⊔ (R.CoreArithmeticNs16 φ).pow ρ) = τ.r φ v l - Fintype.card ρ * φ := by
  set S := submodule_abs_le_of_matrix_lem v (fun i => R.U (l i)) ⊔ (R.CoreArithmeticNs16 φ).pow ρ
  set ψ := max φ 0
  have hφ : φ ≤ ψ := le_max_left _ _
  have h₀ : 0 ≤ ψ := le_max_right _ _
  have hle : (R.CoreArithmeticNs16 ψ).pow ρ ≤ S ⊓ (R.CoreArithmeticNs16 0).pow ρ :=
    le_inf ((matrix_linear_le_lem_1692 (R.core_arithmetic_eq_lem_8560 hφ)).trans le_sup_right) (matrix_linear_le_lem_1692 (R.core_arithmetic_eq_lem_8560 h₀))
  have h₁ := (R.card_eq_of_matrix_lem_10 hφ v l).symm.trans (R.N.rel_add hle inf_le_left)
  have h₂ := (R.card_eq_lem_156 h₀).symm.trans (R.N.rel_add hle inf_le_right)
  rw [R.N.prop_fld_2318] at h₁
  rw [inf_comm S, R.N.prop_fld_2318, inf_comm] at h₂
  obtain ⟨f₁, f⟩ := ENNReal.add_ne_top.1 (h₁ ▸ ENNReal.ofReal_ne_top)
  obtain ⟨f₂, -⟩ := ENNReal.add_ne_top.1 (h₂ ▸ ENNReal.ofReal_ne_top)
  have e₁ := congrArg ENNReal.toReal h₁
  have e₂ := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add f₁ f, ENNReal.toReal_ofReal
    (add_nonneg (τ.tensor_liouville_le_of_matrix_lem_6 φ v l) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hφ)))] at e₁
  rw [ENNReal.toReal_add f₂ f, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h₀))] at e₂
  change (R.N.rel S ((R.coreArithmeticDef_56 (τ.o, 0)).pow ρ)).toReal - (R.N.rel ((R.coreArithmeticDef_56 (τ.o, 0)).pow ρ) S).toReal = _
  rw [matrix_card_le_lem_6]
  linarith
end CoreArithmeticNs866
end ConvexMeasureNs1812

end PlacedTensorLiouville
