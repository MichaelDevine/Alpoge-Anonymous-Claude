module
public import Proofs.Measure.MeasureZmodPrime72
import all Proofs.Measure.MeasureZmodPrime72
import Proofs.Measure.MeasureZmodPrime131
import Proofs.Measure.MeasurableMeasureIntegrable166

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_5838
open aux_sym_10020 AuxNs355 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

open AuxNs4037 in
theorem aux_lem_6461 [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l)
    (T : AuxNs896 D η l) (n : ℕ) :
    ∃ T' : AuxNs218 D n η l, ∀ j, T'.G j = (T.G j).up n := by
  have hG := T.good
  choose O hG' hq aux_sym_10648 using fun j => id (T.step j)
  have aux_sym_5652 := fun {j} (hj : j ≤ n) => (hG j).zmod_lt_lem_8 h hj
  refine ⟨⟨fun j => (T.G j).up n, fun j => (auxDef_6216 (T.G j)).up n, fun j => (T.q j).up n,
    fun _ => congrFun T.zero _, fun _ hj => (aux_sym_5652 hj).1, fun _ hj _ _ => eq_of_zmod_lem_344 hj _,
    fun _ hj => (aux_sym_5652 hj).2.2.2.1, fun _ _ => T.aux_lem_32471 h, fun _ hj => (aux_sym_5652 hj).2.2.1,
    fun j hj _ hE => ⟨(aux_sym_5652 hj).2.2.2.2.1 _ hE, (hG j).aux_sym_9005 h (aux_lem_6633 hj hE)⟩,
    fun _ hj => (aux_sym_5652 hj).2.2.2.2.2, fun j hj _ _ hL => by
      simpa only [one_smul] using aux_lem_8059 h (hG j) hj (hG' j) hL,
    fun j hj => aux_lem_33210 hj ((hG j).aux_sym_7143 h),
    fun j hj => aux_lem_895 hj ((hG j).aux_sym_7143 h).eqv ((hG j).aux_sym_3726 h),
    fun j hj _ hE => ((hG j).log_eq_lem_108 h (aux_lem_6633 hj hE)).2, fun _ hj _ _ => eq_of_zmod_lem_344 hj _,
    fun j hj => aux_lem_32471 hj ((hG j).aux_sym_8879 h), fun j hj _ _ hL => by
      rw [← aux_lem_7278 j.le_succ hj (T.G j)]; exact aux_eq_lem_6288 hj (fun _ _ => (hG j).aux_sym_2203 h) hL,
    fun j hj => aux_lem_32471 hj ((hG' j).mono h (hG j) ((O j).aux_lem_468 h (hG j)) le_rfl fun μ _ => by
      by_cases hμ : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, hμ]),
    fun j hj => aux_lem_33210 hj (hq j).aux_sym_2841, fun _ hj _ _ => eq_of_zmod_lem_344 hj _,
    fun j hj β _ => eq_of_zmod_lem_99 hj (fun β _ => (hq j).aux_sym_303 h (hG j) β) β,
    fun j hj => aux_lem_32471 hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl),
    fun j hj => of_nnreal_lem_50 hj (hq j).aux_sym_2841.eqv (hq j).le,
    fun j hj _ hE => aux_le_lem_5166 h (hG j) (hq j) hj.le (aux_lem_6633 hj hE),
    fun j hj _ _ => aux_lem_8059 h (hG j) hj (hq j),
    fun j hj _ => aux_sym_2680 h (hG j) hj (hG' j),
    fun j hj _ hα _ hα' _ => aux_sym_8949 h (hG j) hj (hG' j) hα hα',
    fun j hj _ hα _ _ => aux_sym_8709 h (hG j) hj (hG' j) hα,
    fun j hj _ hα _ _ => aux_sym_11003 h (hG j) hj (hG' j) (hq j) hα,
    fun j hj _ hx _ _ => aux_sym_9155 h (hG j) hj (hG' j) (hq j) hx,
    fun j hj ρ hρ => aux_sym_9367 h (hG j) hj (hq j) hρ (aux_sym_10648 j ρ hρ),
    fun j hj _ _ h_step_2350 _ _ => eq_of_nnreal_lem_336 h (hG j) hj h_step_2350,
    fun j hj _ hα C _ _ s => aux_sym_4599 h (hG j) hj (hG' j) hα C s,
    fun j hj C _ _ s => aux_sym_2384 h (hG j) hj (hq j) C s⟩, fun _ => rfl⟩

end aux_sym_4249.AuxNs4096.aux_sym_5838
