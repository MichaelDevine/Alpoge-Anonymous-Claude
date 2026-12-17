module

public import Proofs.Matrix.MatrixZmodNnreal3
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Submodule.SubmoduleZmodPrime5
public import Proofs.Measure.MeasureSubgroupTendstoDefs2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs1119

variable {p : ℕ} [Fact p.Prime]

theorem aux_eq_lem_8772 {Γ : Type} (a b : aux_sym_4202) (Z : aux_sym_1797 → Γ) : aux_decl_574 (a * b) Z = aux_decl_574 a (aux_decl_574 b Z) :=
  rfl

theorem aux_eq_lem_12552 {m : ℕ} (v : AuxNs5926 p) : sumDef_236 (1 : aux_sym_2902 p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : AuxNs265 p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold sumDef_236
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [auxDef_546, aux_sym_253, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem aux_eq_zero_lem_237 {A : Type} [Fintype A] (r : A → AuxNs265 p) : finsuppSumDef_2 r 0 = 0 := by
  simp [finsuppSumDef_2, Finsupp.finsetSum_apply, aux_sym_6703]

theorem aux_lem_24868 {A : Type} [Fintype A] (r : A → AuxNs265 p) (k : A) : finsuppSumDef_2 r (aux_sym_6703 A k) = r k := by
  simp only [finsuppSumDef_2, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((aux_sym_6703 A).injective.ne hb)) (by simp), ite_eq_left rfl]

theorem aux_eq_lem_4238 {A : Type} [Fintype A] (r : A → AuxNs265 p) (l : ℕ) (h : finsuppSumDef_2 r l ≠ 0) :
    ∃ k, aux_sym_6703 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [finsuppSumDef_2, Finsupp.finsetSum_apply, hl]

theorem of_matrix_lem_322 {A σ : Type} [Fintype A] {w : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w) (α : σ) :
    (finsuppSumDef_2 (w α)).auxDef_149 := by
  have aux_sym_8036 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_8036 (funext h)
  exact ⟨aux_sym_6703 A l, by rw [aux_lem_24868]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end AuxNs1119

open AuxNs1119 in
theorem aux_lem_28766 : AuxNs1119 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI h_step_6258 R A σ _ _ _ Z w a g aux_sym_5944 hw
  have hZ' : AuxNs2909 (fun ω α => aux_decl_574 g (fun ω α => Z α ω) ω α) := aux_sym_5944.aux_decl_574 g
  have line : ∀ α (j : Fin (m + 1)), (g * aux_decl_333 m Z) • aux_sym_2222 R.hφ (R.Λ.line (finsuppSumDef_2 (w α)) ((j : ℕ) + 1)) =
      aux_decl_333 m (fun α => aux_decl_574 g (Z α)) • aux_sym_2222 R.hφ (R.Λ.line (finsuppSumDef_2 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI h_step_6258 R (aux_decl_333 m fun α => aux_decl_574 g (Z α)) (g * aux_decl_333 m Z) 1 (finsuppSumDef_2 (w α))
      ((j : ℕ) + 1) (aux_eq_zero_lem_237 _) (of_matrix_lem_322 hw α) (by omega) rfl (aux_sym_1759 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := aux_eq_lem_4238 _ l hl
        rw [aux_eq_lem_8772, hC p m Z aux_sym_5944 k]
        exact (hC p m (fun α => aux_decl_574 g (Z α)) hZ' k).symm)
    rwa [aux_eq_lem_12552] at key
  unfold nnrealFinsetDef_5
  rw [smul_smul, aux_sym_1256.eq_of_finset_lem_52, aux_sym_1256.eq_of_finset_lem_52]
  congr 1
  funext α
  rw [aux_sym_1256.eq_of_finset_lem_52, aux_sym_1256.eq_of_finset_lem_52]
  congr 1
  funext j
  rw [smul_comm (g * aux_decl_333 m Z), smul_comm (aux_decl_333 m _), line α j]

end aux_sym_10207.AuxNs2450.AuxNs4129
