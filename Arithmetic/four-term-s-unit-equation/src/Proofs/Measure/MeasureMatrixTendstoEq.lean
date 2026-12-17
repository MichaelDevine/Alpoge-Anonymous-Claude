module

public import Proofs.Measure.MeasureTendstoNhds4
import Proofs.Measure.MeasurableMeasureIntegral15
import Proofs.Matrix.MatrixSubmoduleFinsetLe3
import Proofs.Measure.MeasureFilterEnnrealEq3
import Proofs.Measure.MeasureIntegralTendstoLe2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs640
open aux_sym_10020 aux_sym_1917 AuxStruct315

variable {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}

theorem aux_eq_lem_6220 (k : ℕ) : (aux_sym_256 : aux_sym_1917 aux_sym_247).pull k = aux_sym_256 := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [pull, aux_sym_256, F, ht, ite_true]
  · simp only [pull, aux_sym_256, F, ht, ite_false, ite_self]
    rfl

theorem aux_lem_9943 (hx : x.AuxNs423) (k : ℕ) : (x.pull k).AuxNs423 := let ⟨_, h⟩ := hx.1; (aux_lem_27637 k hx h).1

theorem aux_lem_15274 (h : x.AuxNs6217 I) : AuxNs6159 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩

theorem tendsto_nhds_lem_166 (hx : x.AuxNs423) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (tendsto_nhds_lem_35 hx hx (aux_lem_15274 h)).sqrt
  simpa only [← h.norm_eq_lem_3, fun k => (aux_lem_27637 k hx h).2.norm_eq_lem_3.symm, Real.sqrt_sq (aux_sym_1917.norm_le_lem_4 _)] using lim

theorem sum_le_of_matrix_lem_26 {M : aux_sym_3844.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v U) - aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v V)| ≤ ∑ i, aux_decl_247 (U i) (V i) := by
  have aux_sym_8482 : ∀ U V : κ → M.Sub Unit, aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v U) - aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v V) ≤ ∑ i, aux_decl_247 (U i) (V i) :=
    fun U V => (AuxNs1060.sum_le_of_matrix_lem_20 v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [aux_eq_lem_3486]; exact le_add_of_nonneg_right (aux_le_lem_9282 _ _))
  exact abs_sub_le_iff.2 ⟨aux_sym_8482 U V, by simpa only [aux_eq_lem_10867] using aux_sym_8482 V U⟩

variable (m : AuxNs6375 auxDef_9505)

def filterDef_5 (x : aux_sym_1917 aux_sym_247) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_nhds_lem_97 (hx : x.AuxNs423) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (filterDef_5 m x)) :=
  haveI := aux_sym_6440.aux_lem_277 (L := m.M.Sub Unit)
  (m.aux_lem_16156 hx).tendsto_limUnder

theorem aux_eq_lem_16520 : filterDef_5 m aux_sym_256 = m.F aux_sym_256 :=
  tendsto_nhds_unique (tendsto_nhds_lem_97 m aux_lem_12115.zero) (by simpa only [aux_eq_lem_6220] using tendsto_const_nhds)

theorem norm_lem_21 (hx : x.AuxNs423) (ne : x ≠ aux_sym_256) (b : ℝ) : val ((filterDef_5 m x).step b) = auxDef_3573 x.norm b := by
  have pos : x.norm ≠ 0 := fun e => ne (hx.1.norm_iff_lem.1 e)
  refine aux_sym_6440.eq_of_tendsto_nhds_lem_4 (L := m.M.Sub Unit) m.mass (tendsto_nhds_lem_97 m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (continuous_lem_63 pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((continuous_lem_63 pos c).tendsto.comp
    ((tendsto_nhds_lem_166 hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.aux_eq_lem_13720 aux_lem_12115 m.aux_lem_7770 (aux_lem_9943 hx k) c).symm

structure aux_sym_49 (y : ℕ → aux_sym_1917 auxDef_9505) (x : aux_sym_1917 aux_sym_247) : Prop where
  chain : x.AuxNs423
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (filterDef_5 m x))
  zero : x = aux_sym_256 → ∀ k, y k = aux_sym_256

theorem aux_lem_10967 (hx : x.AuxNs423) : aux_sym_49 m (fun k => x.pull k) x :=
  ⟨hx, tendsto_nhds_lem_97 m hx, fun e k => e ▸ aux_eq_lem_6220 k⟩

variable {m} in
theorem aux_sym_49.tendsto_nhds_lem_300 {y : ℕ → aux_sym_1917 auxDef_9505} (h : aux_sym_49 m y x) (b : ℝ) :
    Tendsto (fun k => aux_decl_247 ((m.F (y k)).step b) ((filterDef_5 m x).step b)) atTop (𝓝 0) := by
  by_cases e : x = aux_sym_1917.aux_sym_256
  · simpa only [h.zero e, e, aux_eq_lem_16520, aux_sym_5233] using tendsto_const_nhds
  refine aux_sym_6440.tendsto_nhds_of_continuous_lem_2 (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [norm_lem_21 m h.chain e]
  exact (continuous_lem_63 (fun n => e (h.chain.1.norm_iff_lem.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem aux_exists_lem_32 {κ : Type} [Finite κ] {x : κ → aux_sym_1917 aux_sym_247} (hx : ∀ i, (x i).AuxNs423)
    {g : Equiv.Perm (auxDef_77 aux_sym_247)} (hg : AuxNs4763 g) : ∃ h : ℕ → Equiv.Perm (auxDef_77 auxDef_9505),
      (∀ k, AuxNs4763 (h k)) ∧ ∀ i, aux_sym_49 m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := aux_lem_6477 x fun i => (hx i).1
  obtain ⟨h, aux_sym_9758, lim⟩ := m.tendsto_nhds_exists_of_finset_lem (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => aux_lem_12115.move (hx i) ⟨I, hI⟩
  refine ⟨h, aux_sym_9758, fun i => ⟨chain i, (tendsto_nhds_lem_97 m (chain i)).congr_dist
    (lim _ (hx i) ((on i).aux_lem_256 Finset.subset_union_right)), fun e k => ?_⟩⟩
  have : x i = aux_sym_1917.aux_sym_256 := by
    rw [← (hx i).1.norm_iff_lem, ← (hx i).1.norm_eq_lem_67 ⟨I, hI⟩, (chain i).1.norm_iff_lem, e]
  rw [this, aux_eq_lem_6220, aux_sym_10017]

theorem tendsto_nhds_of_matrix_lem_17 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → aux_sym_1917 aux_sym_247}
    {y : κ → ℕ → aux_sym_1917 auxDef_9505} (h : ∀ i, aux_sym_49 m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (filterDef_5 m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => sum_le_of_matrix_lem_26 v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_nhds_lem_300 (a i)

theorem of_matrix_lem_345 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → aux_sym_1917 aux_sym_247) (a : κ → ℝ)
    (g : Equiv.Perm (auxDef_77 aux_sym_247)) (hx : ∀ i, (x i).AuxNs423) (hg : AuxNs4763 g) :
    aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (filterDef_5 m ((x i).move g)).step (a i)) =
      aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (filterDef_5 m (x i)).step (a i)) := by
  obtain ⟨h, aux_sym_9758, approx⟩ := aux_exists_lem_32 m hx hg
  exact tendsto_nhds_unique ((tendsto_nhds_of_matrix_lem_17 m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => aux_lem_9943 (hx i) k) (aux_sym_9758 k))
    (tendsto_nhds_of_matrix_lem_17 m v (fun i => aux_lem_10967 m (hx i)) a)

theorem tendsto_nhds_lem_47 {ι : Type} [Fintype ι] (w : AuxNs5377 ℚ ({x : aux_sym_1917 aux_sym_247 // x.AuxNs423} × ℝ) ι) :
    Tendsto (fun k => aux_sym_3844.aux_sym_6360 (M := m.M) (w.eval (auxDef_9356 aux_sym_1917.AuxNs423 fun x => m.F (x.pull k)))) atTop
      (𝓝 (aux_sym_3844.aux_sym_6360 (M := m.M) (w.eval (auxDef_9356 aux_sym_1917.AuxNs423 (filterDef_5 m))))) := by
  obtain ⟨l, aux_sym_10973⟩ := w.list_eval_le_lem.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (aux_le_lem_3476 (L := m.M.Sub ι) _ _).trans (aux_sym_10973 _ _ _)) ?_)
  simpa [auxDef_9356] using tendsto_list_sum l fun a _ => (aux_lem_10967 m a.1.2).tendsto_nhds_lem_300 a.2

theorem norm_eq_of_finset_lem_2 {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N} {x x' : aux_sym_1917 N}
    (hc : AuxNs6159 I x x') : x.norm ^ 2 = aux_sym_4755 I x x ∧ x.norm * (aux_sym_4755 I x x' / x.norm) = aux_sym_4755 I x x' ∧
      (aux_sym_4755 I x x' / x.norm) ^ 2 + √(aux_sym_4755 I x' x' - (aux_sym_4755 I x x' / x.norm) ^ 2) ^ 2 = aux_sym_4755 I x' x' := by
  have root : √(aux_sym_4755 I x x) = x.norm := by rw [← hc.1.norm_eq_lem_3, Real.sqrt_sq x.norm_le_lem_4]
  exact root ▸ aux_eq_lem_8572 (hc.1.norm_eq_lem_3 ▸ sq_nonneg _) (hc.2.1.norm_eq_lem_3 ▸ sq_nonneg _) (aux_le_lem_9773 hc.1 hc.2.1)

theorem tendsto_nhds_lem_42 (hx : x.AuxNs423) (hx' : x'.AuxNs423) (hc : AuxNs6159 I x x') :
    Tendsto (fun k => aux_sym_4755 (aux_sym_247.aux_decl_424 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (aux_sym_4755 I x x' / x.norm)) := by
  by_cases e : x.norm = 0
  · have zero : ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(aux_lem_9943 hx k).1.norm_iff_lem, hx.1.norm_iff_lem.1 e, aux_eq_lem_6220]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (tendsto_nhds_lem_35 hx hx' hc).div (tendsto_nhds_lem_166 hx) e

theorem aux_lem_12817 : AuxNs1559 aux_sym_1917.AuxNs423 (filterDef_5 m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law : ∀ k, aux_sym_6440.aux_decl_825 (m.F (x.pull k)) (m.F (x'.pull k)) = measureProdDef _ _ _ := fun k =>
    have h := norm_eq_of_finset_lem_2 (aux_lem_27550 k hx hx' hc)
    aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => (aux_eq_lem_11806 _ _ _ a b).trans (m.normal _ _ _ (aux_lem_9943 hx k)
      (aux_lem_9943 hx' k) (aux_lem_27550 k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := norm_eq_of_finset_lem_2 hc
  rw [← aux_eq_lem_11806, aux_eq_lem_11467 (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_6440.aux_eq_lem_1601]
  congr 1
  refine eq_of_measure_integral_lem (l := atTop) (fun k => aux_sym_6440.aux_decl_825 (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := tendsto_nhds_lem_47 m ((AuxNs5377.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [AuxNs5377.eval, auxDef_9356] at word
    simp only [aux_sym_6440.aux_eq_lem_1601]
    exact word
  · have h_step_50750 := tendsto_nhds_lem_42 hx hx' hc
    simp only [law]
    exact integral_tendsto_of_continuous_lem_3 (tendsto_nhds_lem_166 hx) h_step_50750
      ((tendsto_nhds_lem_35 hx' hx' (aux_lem_15274 hc.2.1)).sub (h_step_50750.pow 2)).sqrt hf bound

theorem eq_of_finset_lem_53 (I I' : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs423) (hx' : x'.AuxNs423) (on : x.AuxNs6217 I)
    (aux_sym_10396 : x'.AuxNs6217 I') (hd : Disjoint I I') : filterDef_5 m (x.add x') = filterDef_5 m x ⊞₂ filterDef_5 m x' := by
  refine tendsto_nhds_unique (tendsto_nhds_lem_97 m (aux_lem_12115.add hx hx' on aux_sym_10396 hd))
    (((continuous_lem_69.tendsto _).comp ((tendsto_nhds_lem_97 m hx).prodMk_nhds (tendsto_nhds_lem_97 m hx'))).congr fun k => ?_)
  rw [aux_eq_lem_4721]
  exact (m.add _ _ _ _ (aux_lem_9943 hx k) (aux_lem_9943 hx' k) (aux_lem_27637 k hx on).2 (aux_lem_27637 k hx' aux_sym_10396).2
    (aux_lem_10696 k hd k)).symm

theorem aux_lem_26551 : AuxNs2568 aux_sym_1917.AuxNs423 (filterDef_5 m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := eval_eq_of_finset_lem_5 hS
  obtain ⟨w', rfl, aux_sym_10396⟩ := eval_eq_of_finset_lem_5 hT
  obtain ⟨v, aux_sym_6589⟩ := w.aux_eq_lem_6824 w'
  have step : ∀ k {A : Finset aux_sym_247} (x : aux_sym_1917 aux_sym_247) (a : ℝ), x.AuxNs423 → x.AuxNs6217 A →
      (m.F (x.pull k)).step a ∈ finsetDef_67 aux_sym_1917.AuxNs423 m.F (aux_sym_247.aux_decl_424 k A) :=
    fun k _ x a hx hA => ⟨_, a, aux_lem_9943 hx k, (aux_lem_27637 k hx hA).2, rfl⟩
  have lim := tendsto_nhds_lem_47 m v
  rw [aux_sym_6589 m.M.toAuxStruct26] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((tendsto_nhds_lem_47 m w).mul (tendsto_nhds_lem_47 m w'))
  rw [aux_sym_6589 m.M.toAuxStruct26]
  exact m.prod _ _ (aux_lem_10696 k hd k) _ _ (on _ _ _ (step k)) (aux_sym_10396 _ _ _ (step k))

end aux_sym_4249.AuxNs640
