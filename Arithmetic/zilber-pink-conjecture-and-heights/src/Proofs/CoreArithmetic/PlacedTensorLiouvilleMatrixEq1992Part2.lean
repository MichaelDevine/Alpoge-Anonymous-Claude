module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleLePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNsPart2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticNs3316

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem matrix_eq_lem_1992 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit)
    (U' : κ' → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (Matrix.fromCols v v') (Sum.elim U U') = submodule_abs_le_of_matrix_lem v U ⊔ submodule_abs_le_of_matrix_lem v' U' := by
  simp only [submodule_abs_le_of_matrix_lem, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem core_arithmetic_eq_of_matrix_lem_82 (v : Matrix ρ κ R) (U U' : κ → M.Sub Unit) :
    submodule_abs_le_of_matrix_lem v (fun i => U i ⊔ U' i) = submodule_abs_le_of_matrix_lem v U ⊔ submodule_abs_le_of_matrix_lem v U' := by
  simp only [submodule_abs_le_of_matrix_lem, suppSumDef, core_arithmetic_prop_of_matrix_lem_2]
  rw [← Finset.sup_sup]
  rfl

theorem core_arithmetic_eq_of_matrix_lem_560 {v : Matrix ρ κ R} (h : CoreArithmeticEvalNs v) (V : M.Sub Unit) : submodule_abs_le_of_matrix_lem v (fun _ => V) =
    V.pow ρ := by
  have e : Sub.coreArithmeticDef_34 (fun _ : κ => V) = V.pow (Unit × κ) := submodule_iff_lem_212 fun x => by
    rw [matrix_linear_iff_lem_6, submodule_iff_lem_6, Prod.forall]
    exact ⟨fun hx _ j => hx j, fun hx j => hx () j⟩
  obtain ⟨s, hs⟩ := h
  rw [convex_measure_eq_of_matrix_lem_92, e]
  refine core_arithmetic_eq_of_matrix_lem_594 ⟨fun q j => s q.2 j, fun j j' => ?_⟩ V
  simp [← hs j j', Fintype.sum_prod_type, HMul.hMul, dotProduct]

private theorem core_arithmetic_le_of_matrix_lem_42 (v : Matrix ρ κ R) (V : M.Sub Unit) : submodule_abs_le_of_matrix_lem v (fun _ => V) ≤ V.pow ρ :=
  Finset.sup_le fun i _ => by
    have h := sum_le_of_matrix_lem_28 (M := M) (Matrix.of fun j (_ : Unit) => v j i) V
    rwa [matrix_mem_lem_262] at h

private theorem core_arithmetic_eq_lem_11642 {α β γ δ : Type} (f : γ → δ) (g : α → γ) (h : β → γ) :
    (fun i => f (Sum.elim g h i)) = Sum.elim (fun i => f (g i)) fun i => f (h i) := by
  funext i
  cases i <;> rfl

private theorem matrix_lt_lem_154 [DecidableEq ρ] : CoreArithmeticEvalNs (1 : Matrix ρ ρ R) :=
  ⟨1, fun j j' => by by_cases h : j = j' <;> simp [h]⟩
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
  rw [R.core_arithmetic_eq_lem_19812, neg_add_eq_sub, ← neg_sub φ ϑ]; rfl

theorem core_arithmetic_eq_lem_8560 : Antitone R.CoreArithmeticNs16 := fun φ φ' h => by
  rw [← sub_sub_cancel φ' φ, R.core_arithmetic_eq_lem_3158]
  exact R.mono (τ.matrix_eq_zero_lem_258 _ (sub_nonneg.2 h) _)

theorem core_arithmetic_eq_lem_944 (ϑ : ℝ) (p : T × ℝ) : R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ p) =
    R.U (τ.sh ϑ p.1) ⊔ R.CoreArithmeticNs16 (p.2 - ϑ) := rfl

theorem core_arithmetic_eq_lem_3264 (ϑ : ℝ) : R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ (τ.o, 0)) = R.CoreArithmeticNs16 (-ϑ) := by
  simp [coreArithmeticDef_56, coreArithmeticDef_1418, CoreArithmeticNs16]

theorem matrix_card_le_lem_6 : R.coreArithmeticDef_56 (τ.o, 0) = R.CoreArithmeticNs16 0 := by
  simp [coreArithmeticDef_56, CoreArithmeticNs16, core_arithmetic_eq_lem_20608]

theorem card_eq_of_matrix_lem_10 {φ φ' : ℝ} (h : φ ≤ φ') (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.N.rel (submodule_abs_le_of_matrix_lem v (fun i => R.U (l i)) ⊔ (R.CoreArithmeticNs16 φ).pow ρ) ((R.CoreArithmeticNs16 φ').pow ρ) =
      ENNReal.ofReal (τ.r φ v l + Fintype.card ρ * (φ' - φ)) := by
  classical
  have core_arithmetic_eq_lem_15176 := R.value φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => τ.sh (-φ) τ.o)
  rwa [τ.matrix_card_eq_lem_6 φ φ' h v l, core_arithmetic_eq_lem_11642, matrix_eq_lem_1992, core_arithmetic_eq_of_matrix_lem_560 matrix_lt_lem_154] at core_arithmetic_eq_lem_15176

theorem card_eq_lem_156 {φ φ' : ℝ} (h : φ ≤ φ') :
    R.N.rel ((R.CoreArithmeticNs16 φ).pow ρ) ((R.CoreArithmeticNs16 φ').pow ρ) = ENNReal.ofReal (Fintype.card ρ * (φ' - φ)) := by
  have h' := R.card_eq_of_matrix_lem_10 h (0 : Matrix ρ Empty ℤ) Empty.elim
  rwa [τ.convex_measure_eq_zero_of_matrix_lem_6, zero_add, submodule_abs_le_of_matrix_lem, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq] at h'

theorem core_arithmetic_eq_lem_8906 {φ φ' : ℝ} (h : φ ≤ φ') : R.N.rel (R.CoreArithmeticNs16 φ) (R.CoreArithmeticNs16 φ') = ENNReal.ofReal (φ' - φ) := by
  simpa [matrix_mem_lem_262] using R.card_eq_lem_156 (ρ := Unit) h

theorem abs_ne_lem_32 (φ φ' : ℝ) : R.N.rel (R.CoreArithmeticNs16 φ) (R.CoreArithmeticNs16 φ') ≠ ∞ := by
  rcases le_total φ φ' with h | h
  · simp [R.core_arithmetic_eq_lem_8906 h]
  · simp [R.N.convex_measure_eq_zero_lem_766 (R.core_arithmetic_eq_lem_8560 h)]

theorem core_arithmetic_eq_lem_324 (φ : ℝ) (l : T) :
    R.N.rel (R.U l) (R.CoreArithmeticNs16 φ) = ENNReal.ofReal (τ.r φ (fun _ _ : Unit => 1) fun _ => l) := by
  have h := R.value φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l
  have ho : CoreArithmeticEvalNs (fun _ _ : Unit => (1 : ℤ)) := ⟨1, fun _ _ => by
    simp [HMul.hMul, dotProduct]
    rfl⟩
  rwa [core_arithmetic_eq_of_matrix_lem_560 ho, matrix_mem_lem_262, matrix_mem_lem_262] at h

theorem matrix_eq_lem_2232 (ϑ φ : ℝ) (v : Matrix ρ κ ℤ) (a : κ → T × ℝ) :
    R.N.rel (submodule_abs_le_of_matrix_lem v fun i => R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ (a i))) ((R.CoreArithmeticNs16 (φ - ϑ)).pow ρ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols v v)
          (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) := by
  have core_arithmetic_eq_lem_15176 := R.value (φ - ϑ) (Matrix.fromCols v v)
    fun i => τ.sh ϑ (Sum.elim (fun i => (a i).1) (fun i => τ.sh (-(a i).2) τ.o) i)
  rw [τ.convex_measure_eq_of_matrix_lem_54, core_arithmetic_eq_lem_11642 (fun x => R.U (τ.sh ϑ x)), matrix_eq_lem_1992, ← core_arithmetic_eq_of_matrix_lem_82] at core_arithmetic_eq_lem_15176
  simp only [← R.core_arithmetic_eq_lem_3158] at core_arithmetic_eq_lem_15176
  exact core_arithmetic_eq_lem_15176

theorem core_arithmetic_eventually_lem_108 (ϑ : ℝ) (p : T × ℝ) : ∀ᶠ φ in atTop, R.CoreArithmeticNs16 (φ - ϑ) ≤ R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ p) :=
  (eventually_ge_atTop p.2).mono fun _ h => le_sup_of_le_right
      (R.core_arithmetic_eq_lem_8560 (sub_le_sub_right h ϑ))

private theorem matrix_eq_lem_476 (ϑ φ : ℝ) {μ ν : Type} [Fintype μ] [Fintype ν]
    (t : Matrix μ (Unit × ν) ℤ)
    (a : ν → T × ℝ) :
        R.N.rel ((Sub.coreArithmeticDef_34 fun j => R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ (a j))).map t) ((R.CoreArithmeticNs16 (φ - ϑ)).pow μ) =
      ENNReal.ofReal (τ.r φ (Matrix.fromCols (fun j i => t j ((), i)) fun j i => t j ((), i))
        (Sum.elim (fun i => (a i).1) fun i => τ.sh (-(a i).2) τ.o)) :=
  convex_measure_eq_of_matrix_lem_92 (M := R.N.toCoreArithmeticNs170) (fun j i => t j ((), i)) _ ▸ R.matrix_eq_lem_2232 ϑ φ _ a

theorem core_arithmetic_eventually_lem_24 (e : CoreArithmeticNs3316 ℤ (T × ℝ) ρ) : ∃ c : ℝ → ℝ≥0∞, ∀ ϑ, ∀ᶠ φ in atTop, c φ ≠ ∞ ∧
    R.N.rel (e.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 ϑ)) ((R.CoreArithmeticNs16 (φ - ϑ)).pow ρ) = c φ := by
  obtain ⟨n, m, a, k, p, hkp, he⟩ := e.mvpoly_poly_abs_eq_lem
  constructor
  intro ϑ
  filter_upwards [eventually_all.2 fun j => R.core_arithmetic_eventually_lem_108 ϑ (a j)] with φ hφ
  have hV : (R.CoreArithmeticNs16 (φ - ϑ)).pow (Unit × Fin n) ≤ Sub.coreArithmeticDef_34 fun j => R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 ϑ (a j)) :=
    fun x hx => matrix_linear_iff_lem_6.2 fun j => hφ j (submodule_iff_lem_6.1 hx ((), j))
  have h := R.N.matrix_eq_lem_188 hkp hV
  rw [matrix_eq_lem_476 R, matrix_eq_lem_476 R] at h
  rw [he]
  exact ⟨ENNReal.sub_ne_top ENNReal.ofReal_ne_top,
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (h.trans (add_comm _ _)).symm⟩

theorem core_arithmetic_eq_lem_25398 (ϑ h_step_hyp_49074 : ℝ) (e e' : CoreArithmeticNs3316 ℤ (T × ℝ) ρ) :
    R.N.rel (e.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 ϑ)) (e'.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 ϑ)) =
      R.N.rel (e.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 h_step_hyp_49074)) (e'.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 h_step_hyp_49074)) := by
  classical
  obtain ⟨c, hc⟩ := R.core_arithmetic_eventually_lem_24 e
  obtain ⟨d, hd⟩ := R.core_arithmetic_eventually_lem_24 (.IsMatrixIffPred12 1 e e')
  have key : ∀ s, ∀ᶠ φ in atTop,
      R.N.rel (e.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 s)) (e'.eval (R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 s)) = c φ - d φ :=
          fun s => by
    filter_upwards [hc s, hd s, CoreArithmeticNs3316.core_arithmetic_eventually_lem_40 (V := fun φ => R.CoreArithmeticNs16 (φ - s))
      (U := fun _ => R.coreArithmeticDef_56 ∘ τ.coreArithmeticDef_1418 s) (fun p => R.core_arithmetic_eventually_lem_108 s p) (.IsMatrixIffPred12 1 e e')]
      with φ hc' hd' hle
    simp only [CoreArithmeticNs3316.eval, matrix_eq_lem_2506] at hd' hle
    have h := R.N.rel_add hle inf_le_left
    rw [hc'.2, hd'.2] at h
    rw [← R.N.prop_fld_2318, ENNReal.eq_sub_of_add_eq hd'.1 h.symm]
  obtain ⟨φ, h, h'⟩ := ((key ϑ).and (key h_step_hyp_49074)).exists
  rw [h, h']

theorem core_arithmetic_eq_lem_18538 (p : T × ℝ) : R.coreArithmeticDef_56 (τ.coreArithmeticDef_1418 0 p) = R.coreArithmeticDef_56 p := by
  rw [R.core_arithmetic_eq_lem_944, R.core_arithmetic_eq_lem_20608, sub_zero]
  rfl

def coreArithmeticDef_6 : CoreArithmeticNs R.N (T × ℝ) where
  U := R.coreArithmeticDef_56
  o := (τ.o, 0)
  σ := τ.coreArithmeticDef_1418
  isom s _ _ e e' := by
    simpa only [Function.comp_def, R.core_arithmetic_eq_lem_18538] using R.core_arithmetic_eq_lem_25398 s 0 e e'
  prop_fld_10 s t p := by
    simp only [coreArithmeticDef_56, coreArithmeticDef_1418, R.core_arithmetic_eq_lem_19812, sub_sub, add_comm t s]
  prop_fld_2094 := R.core_arithmetic_eq_lem_18538
  fin p := by
    rw [R.matrix_card_le_lem_6, coreArithmeticDef_56]
    refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, R.abs_ne_lem_32 p.2 0⟩)
      (by simpa only [sup_idem] using R.N.core_arithmetic_le_lem_1324 (R.U p.1) (R.CoreArithmeticNs16 0) (R.CoreArithmeticNs16 p.2) (R.CoreArithmeticNs16 0)),
      ne_top_of_le_ne_top (R.abs_ne_lem_32 0 p.2) (R.N.convex_measure_le_lem_3936 _ le_sup_right)⟩
    rw [R.core_arithmetic_eq_lem_324]; exact ENNReal.ofReal_ne_top
  chain s hs p := sup_le_sup (R.mono (τ.matrix_eq_zero_lem_258 s hs p.1)) (R.core_arithmetic_eq_lem_8560 (sub_le_self _ hs))
  prop_fld_1616 s hs := by
    rw [R.core_arithmetic_eq_lem_3264, R.matrix_card_le_lem_6, R.core_arithmetic_eq_lem_8906 (neg_nonpos.2 hs), zero_sub, neg_neg]

theorem core_arithmetic_eq_lem_7606 (p : T × ℝ) : R.N.MatrixLinearExpansionNs atTop (fun _ => R.coreArithmeticDef_56 p) fun φ : ℝ => R.CoreArithmeticNs16 (-φ) := by
  refine CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_prop_of_tendsto_lem_26
      (f := fun φ => ENNReal.ofReal (τ.r (-φ) (fun _ _ : Unit => 1) fun _ => p.1)) ?_ ?_
  · simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (τ.tendsto_eq_lem_422 p.1)).comp
      tendsto_neg_atTop_atBot
  · filter_upwards [eventually_ge_atTop (-p.2)] with φ h
    have h' := R.N.core_arithmetic_le_lem_1324 (R.U p.1) (R.CoreArithmeticNs16 (-φ)) (R.CoreArithmeticNs16 p.2) (R.CoreArithmeticNs16 (-φ))
    rwa [sup_idem, R.N.convex_measure_eq_zero_lem_766 (R.core_arithmetic_eq_lem_8560 (show -φ ≤ p.2 by linarith)), add_zero, R.core_arithmetic_eq_lem_324] at h'

theorem core_arithmetic_prop_of_prime_lem_8 : R.coreArithmeticDef_6.coreArithmeticDef_1058.ArtinGaloisNs2378 := by
  refine R.coreArithmeticDef_6.core_arithmetic_prop_of_prime_lem_8 (fun p => (R.core_arithmetic_eq_lem_7606 p).mono (.of_forall fun _ => le_rfl)
    (.of_forall fun φ => (R.core_arithmetic_eq_lem_3264 φ).ge)) fun p => CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 ?_
  filter_upwards [eventually_ge_atTop p.2] with φ h
  exact (R.core_arithmetic_eq_lem_3264 _).trans_le (le_sup_of_le_right ((neg_neg φ).symm ▸ R.core_arithmetic_eq_lem_8560 h))

theorem matrix_card_eq_lem (φ : ℝ) (ρ : Type) [Fintype ρ] : R.coreArithmeticDef_6.coreArithmeticDef_1058.convexMeasureDef_204 φ ρ = (R.CoreArithmeticNs16 φ).pow ρ := by
  rw [CoreArithmeticNs.matrix_card_eq_lem]
  exact congrArg _ ((R.core_arithmetic_eq_lem_3264 _).trans (by rw [neg_neg]))

theorem card_eq_of_matrix_lem_16 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) :
    R.coreArithmeticDef_6.coreArithmeticDef_1058.convex_measure_eq_lem_7024 (submodule_abs_le_of_matrix_lem v (fun i => R.U (l i)) ⊔ (R.CoreArithmeticNs16 φ).pow ρ) =
        τ.r φ v l - Fintype.card ρ * φ := by
  classical
  have hO : R.coreArithmeticDef_56 (τ.sh (-φ) τ.o, φ) = R.CoreArithmeticNs16 φ := sup_idem _
  have hA : submodule_abs_le_of_matrix_lem v (fun i => R.U (l i)) ⊔ (R.CoreArithmeticNs16 φ).pow ρ ∈ R.coreArithmeticDef_6.coreArithmeticDef_1058.L ρ := by
    have e := matrix_eq_lem_1992 (M := R.N.toCoreArithmeticNs170) v (1 : Matrix ρ ρ ℤ) (fun i => R.U (l i) ⊔ R.CoreArithmeticNs16 φ)
        fun _ => R.CoreArithmeticNs16 φ
    rw [core_arithmetic_eq_of_matrix_lem_560 matrix_lt_lem_154, core_arithmetic_eq_of_matrix_lem_82, sup_assoc, sup_eq_right.2 (core_arithmetic_le_of_matrix_lem_42 v _)]
        at e
    rw [← e]
    exact R.coreArithmeticDef_6.coreArithmeticDef_1058.abs_le_lem_318 (matrix_eq_lem_1922 v)
      (Sum.rec (fun i => R.coreArithmeticDef_6.gen.1 (l i, φ)) fun _ => hO ▸ R.coreArithmeticDef_6.gen.1 _)
  have hB : (R.CoreArithmeticNs16 φ).pow ρ ∈ R.coreArithmeticDef_6.coreArithmeticDef_1058.L ρ := by
    rw [← R.matrix_card_eq_lem]; exact (R.coreArithmeticDef_6.coreArithmeticDef_1058.shift (-φ) ρ ⟨_, R.coreArithmeticDef_6.coreArithmeticDef_1058.matrix_mem_lem_52 ρ⟩).2
  have h_step_hyp_54058 : R.coreArithmeticDef_6.coreArithmeticDef_1058.convex_measure_eq_lem_7024 ((R.CoreArithmeticNs16 φ).pow ρ) = -φ * Fintype.card ρ := by
    rw [← R.matrix_card_eq_lem, ConvexMeasureNs1682.convexMeasureDef_204, ConvexMeasureNs1682.card_abs_eq_lem_18, ConvexMeasureNs1682.convex_measure_eq_zero_lem_570, zero_add]
  have h := ConvexMeasureNs1682.matrix_eq_zero_lem_186 ⟨_, hA⟩ ⟨_, hB⟩
  dsimp only at h
  erw [R.card_eq_of_matrix_lem_10 le_rfl, R.N.convex_measure_eq_zero_lem_766 le_sup_right, sub_self, mul_zero, add_zero,
    ENNReal.toReal_ofReal (τ.tensor_liouville_le_of_matrix_lem_6 φ v l), ENNReal.toReal_zero, h_step_hyp_54058] at h
  linear_combination (norm := ring1!) h
end CoreArithmeticNs866
end ConvexMeasureNs1812

end PlacedTensorLiouville
