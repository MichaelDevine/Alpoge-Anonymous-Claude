module

public import Proofs.Matrix.MatrixZmodNnreal3
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096

namespace AuxNs3888

variable {p : ℕ} [Fact p.Prime]

theorem sum_eq_lem_167 {A : Type} [Fintype A] (r : A → AuxNs265 p) (l : ℕ) :
    finsuppSumDef_2 r l = ∑ k, if aux_sym_6703 A k = l then r k else 0 := by
  unfold finsuppSumDef_2
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem aux_eq_zero_lem_237 {A : Type} [Fintype A] (r : A → AuxNs265 p) : finsuppSumDef_2 r 0 = 0 := by
  rw [sum_eq_lem_167]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : aux_sym_6703 A k ≠ 0 := by simp [aux_sym_6703]
  simp [this]

theorem aux_lem_24868 {A : Type} [Fintype A] (r : A → AuxNs265 p) (k : A) : finsuppSumDef_2 r (aux_sym_6703 A k) = r k := by
  rw [sum_eq_lem_167, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(aux_sym_6703 A).injective.ne hb]
  · simp

theorem aux_lem_18227 {A : Type} [Fintype A] (n : ℕ) (r r' : A → AuxNs265 p)
    (h : ∀ k, (p : AuxNs265 p) ^ n ∣ r k - r' k) : (finsuppSumDef_2 r).aux_decl_141 n (finsuppSumDef_2 r') := by
  intro l
  rw [sum_eq_lem_167, sum_eq_lem_167, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem of_matrix_lem_322 {A σ : Type} [Fintype A] {w : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w) (α : σ) :
    (finsuppSumDef_2 (w α)).auxDef_149 := by
  have aux_sym_8036 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp aux_sym_8036
  exact ⟨aux_sym_6703 A l, by rw [aux_lem_24868]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end AuxNs3888

open AuxNs3888 in
theorem aux_lem_18114 : AuxNs3888 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have h_step_39849 : ∀ α (j : Fin (m + 1)), R.Λ.line (finsuppSumDef_2 (w α)) ((j : ℕ) + 1) =
      R.Λ.line (finsuppSumDef_2 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (aux_eq_zero_lem_237 _) (aux_eq_zero_lem_237 _) (of_matrix_lem_322 hw α) (by omega)
      (aux_lem_18227 _ _ _ (hc α))
  unfold nnrealFinsetDef_5
  simp only [h_step_39849]

end aux_sym_10207.AuxNs2450.AuxNs4129
