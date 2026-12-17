module
public import Proofs.Matrix.MatrixSubmoduleEnnrealLe4
public import Proofs.Measure.MeasurableMeasureIntegrableLe64

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs1060
universe u

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem aux_lem_26730 (aux_sym_6589 : matrixDef_298 v) (y : κ → M.F) (β : κ → ℝ) :
    AuxNs639 fun b => matrixISupDef_2 v fun i => (y i).step (b - β i) := by
  simpa only [aux_sym_6440.aux_sym_3903] using
    aux_sym_6440.of_sum_lem_3 (mono_of_matrix_lem_2 (M := M) v) (eq_of_matrix_lem_551 aux_sym_6589) (eq_of_matrix_lem_176 v)
    (fun U V h => sum_le_of_matrix_lem_8 v U V h) fun i => (y i).aux_sym_366 (β i)

def auxDef_11958 (aux_sym_6589 : matrixDef_298 v) (y : κ → M.F) (β : κ → ℝ) : aux_sym_6440 (M.Sub ρ) :=
  aux_sym_6440.aux_decl_157 (fun b => matrixISupDef_2 v fun i => (y i).step (b - β i)) (aux_lem_26730 aux_sym_6589 y β)

theorem aux_eq_lem_1152 (aux_sym_6589 : matrixDef_298 v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (auxDef_11958 aux_sym_6589 y β).step b = matrixISupDef_2 v fun i => (y i).step (b - β i) := rfl

theorem aux_iff_lem_562 (aux_sym_6589 : matrixDef_298 v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (auxDef_11958 aux_sym_6589 y β).step b ≤ S ↔ ∀ i, AuxStruct26.Sub.aux_sym_139 (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S := by
  rw [aux_eq_lem_1152]
  exact ⟨fun h i => (le_of_matrix_lem_167 v _ i).trans h, le_of_matrix_lem_25⟩

omit [DecidableEq ρ] in
theorem aux_eq_lem_7075 (hm : M.aux_sym_127 = 1) : aux_sym_127 (M.Sub ρ) = Fintype.card ρ := by
  classical
  have top : matrixISupDef_2 (1 : Matrix ρ ρ ℤ) (fun _ => (⊤ : M.Sub Unit)) = ⊤ :=
    eq_of_matrix_lem_742 fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩
  change aux_sym_3844.aux_sym_6360 (⊤ : M.Sub ρ) = _
  rw [← top, matrix_sum_eq_lem_20, show aux_sym_3844.aux_sym_6360 (⊤ : M.Sub Unit) = 1 from hm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem aux_lt_lem_835 (hm : M.aux_sym_127 = 1) (aux_sym_6589 : matrixDef_298 v) (y : κ → M.F) (β : κ → ℝ) :
    matrixCardDef_6 v y β = fun b => val ((auxDef_11958 aux_sym_6589 y β).step b) - if b < 0 then aux_sym_127 (M.Sub ρ) else 0 := by
  funext b
  rw [matrixCardDef_6, aux_eq_lem_1152, aux_eq_lem_7075 hm]
  rfl

theorem aux_eq_lem_1602 (hm : M.aux_sym_127 = 1) (aux_sym_6589 : matrixDef_298 v) (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v y β = (auxDef_11958 aux_sym_6589 y β).aux_sym_181 := by
  rw [aux_sym_1282, aux_sym_6440.integral_lt_lem_2, aux_lt_lem_835 hm aux_sym_6589]

theorem aux_eq_lem_7387 (aux_sym_6589 : matrixDef_298 v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    auxDef_11958 aux_sym_6589 y (fun i => β i + c) = (auxDef_11958 aux_sym_6589 y β).aux_sym_366 c := by
  refine aux_sym_6440.ext (funext fun b => ?_)
  rw [aux_sym_6440.aux_sym_3903, aux_eq_lem_1152, aux_eq_lem_1152]
  congr 1
  funext i
  rw [sub_add_eq_sub_sub, sub_right_comm]

theorem eq_of_nnreal_lem_278 (aux_sym_6589 : matrixDef_298 v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    auxDef_11958 aux_sym_6589 (fun i => ξ • y i) (fun i => ξ * β i) = ξ • auxDef_11958 aux_sym_6589 y β := by
  refine aux_sym_6440.ext (funext fun b => ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [aux_sym_10020.nnreal_eq_zero_lem_2, aux_eq_lem_1152, aux_sym_6440.aux_sym_8603, NNReal.coe_zero, zero_mul, sub_zero]
    split_ifs
    · exact eq_of_matrix_lem_551 (M := M) aux_sym_6589
    · exact eq_of_matrix_lem_176 (M := M) v
  · rw [aux_sym_6440.aux_sym_10291 hξ, aux_eq_lem_1152, aux_eq_lem_1152]
    congr 1
    funext i
    rw [aux_sym_6440.aux_sym_10291 hξ]
    congr 1
    field_simp

theorem le_of_nnreal_lem_66 (aux_sym_6589 : matrixDef_298 v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (auxDef_11958 aux_sym_6589 y fun i => s * β i + t * β' i).step c ≤
      (s • auxDef_11958 aux_sym_6589 y β ⊞₂ t • auxDef_11958 aux_sym_6589 y β').step c := by
  rw [aux_sym_6440.aux_lem_27740]
  refine le_iInf₂ fun c' hc' =>
    ((auxDef_11958 aux_sym_6589 y _).anti (le_of_lt hc')).trans ((aux_iff_lem_562 aux_sym_6589).2 fun i => ?_)
  set w := c' - (s * β i + t * β' i) with hw
  have col : ∀ (γ : κ → ℝ) (b : ℝ), b - γ i = w →
      AuxStruct26.Sub.aux_sym_139 (fun j => (v j i : K)) ((y i).step w) ≤ (auxDef_11958 aux_sym_6589 y γ).step b :=
    fun γ b e => e ▸ (aux_iff_lem_562 aux_sym_6589).1 le_rfl i
  have e : c' - s * (w + β i) = t * (w + β' i) := by linear_combination -hw - w * hst
  refine le_iSup_of_le (s * (w + β i)) (le_inf ?_ ?_)
  · rw [aux_sym_6440.aux_sym_10291 hs, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hs)]
    exact col β _ (add_sub_cancel_right w _)
  · rw [aux_sym_6440.aux_sym_10291 ht, e, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]
    exact col β' _ (add_sub_cancel_right w _)

end aux_sym_4249
