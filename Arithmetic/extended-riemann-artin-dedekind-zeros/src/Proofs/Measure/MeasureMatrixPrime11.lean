module

public import Proofs.WittVector.WittMatrixDet22
public import Proofs.Measure.MeasurableMeasureIntegrableLe66
public import Proofs.Submodule.SubmoduleZmodPrimeEq7
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureFilterDistDefs2
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureFilterEnnrealEq11

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs4754

private theorem tendsto_nhds_of_measure_lem (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun k : ℕ => μ.real (Ici (a - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Ici a))) := by
  have anti : Antitone fun k : ℕ => Ici (a - 1 / ((k : ℝ) + 1)) := by
    intro k k' hk
    refine Ici_subset_Ici.2 (sub_le_sub_left ?_ a)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have inter : (⋂ k : ℕ, Ici (a - 1 / ((k : ℝ) + 1))) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_not_gt fun lt => ?_, fun h k => (sub_le_self a (by positivity)).trans h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    linarith [h k]
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

private theorem eq_of_measure_lem_5 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {G : Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : aux_sym_6440 L, x.aux_decl_3 = G ∧ aux_sym_7087 x y δ) : y.aux_decl_3 = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine aux_sym_6440.aux_eq_lem_9475 y fun a => le_antisymm ?_ ?_
  · rw [← aux_sym_6440.aux_eq_lem_3850]
    refine ge_of_tendsto' (tendsto_nhds_of_measure_lem y.aux_decl_3 a) fun k => ?_
    obtain ⟨x, hx, aux_sym_3679⟩ := h _ (pos k)
    rw [← hx, aux_sym_6440.aux_eq_lem_3850, aux_sym_6440.aux_eq_lem_3850]
    exact aux_sym_6440.aux_sym_5520 (aux_sym_3679.1 a)
  · refine ge_of_tendsto' (tendsto_nhds_of_measure_lem G a) fun k => ?_
    obtain ⟨x, hx, aux_sym_3679⟩ := h _ (pos k)
    rw [← hx, aux_sym_6440.aux_eq_lem_3850]
    exact aux_sym_6440.aux_sym_5520 (aux_sym_3679.2 a)

private theorem aux_eq_lem_13865 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : aux_sym_6440 L, aux_sym_2804 x = s ∧ aux_sym_7087 x y δ) : aux_sym_2804 y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(aux_sym_127 L) + 1 := by positivity
  obtain ⟨x, hx, aux_sym_3679⟩ := h (ε / (√(aux_sym_127 L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(aux_sym_127 L) + 1) * √(aux_sym_127 L) :=
    aux_sym_6440.dist_le_lem_143 (div_pos hε root).le (fun a => aux_sym_3679.1 a) fun a => aux_sym_3679.2 a
  have small : ε / (√(aux_sym_127 L) + 1) * √(aux_sym_127 L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (aux_sym_127 L)]
  rw [Real.dist_eq, ← hx, aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)

private theorem matrix_lem_148 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    AuxNs564 (1 : Matrix σ σ (AuxNs265 p)) := by
  have aux_sym_6674 : (fun α l => ((1 : Matrix σ σ (AuxNs265 p)) α l).coeff 0) = fun α => Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold AuxNs564
  rw [aux_sym_6674]
  exact (Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ).linearIndependent

end AuxNs4754

open AuxNs4754 in
theorem aux_lem_26300 : AuxNs4754 := by
  intro _ p _ _ W n ζ ξ κ _ _ hex h_step_39066 aux_sym_6778 A σ _ _ _ Z w a aux_sym_5944 hw
  classical
  obtain ⟨E, hE, h_step_42453⟩ := aux_sym_6778 (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) aux_sym_5944 hw
    fun _ => matrix_lem_148
  have base := h_step_39066.base E a hE
  have aux_sym_3679 : ∀ δ > 0, ∃ x : W.M.F, (x.aux_decl_3 = (ζ E a).aux_decl_3 ∧ aux_sym_2804 x = aux_sym_2804 (ζ E a)) ∧ aux_sym_7087 x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := h_step_42453 δ hδ
    refine ⟨aux_sym_2222 hΦ (ζ E a), ⟨aux_sym_3844.aux_eq_lem_3425 _ _ _, AuxNs4096.aux_eq_lem_2615 _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold AuxNs4096.AuxNs285 at hn ⊢
  rw [eq_of_measure_lem_5 fun δ hδ => (aux_sym_3679 δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩,
    aux_eq_lem_13865 fun δ hδ => (aux_sym_3679 δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
