module

public import Proofs.Matrix.MatrixZmodNnreal3
public import Proofs.ZMod.ZmodPrimeFinset4
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Submodule.SubmoduleLinearMapZmod19
public import Proofs.Measure.MeasureMatrixZmod16
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

private theorem matrix_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    finsuppSumDef_2 ((1 : Matrix σ σ (AuxNs265 p)) α) = auxDef_546 (aux_sym_253 (aux_sym_6703 σ α) : aux_sym_7019 p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold finsuppSumDef_2 auxDef_546
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, aux_sym_253, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem eq_zero_of_prime_lem_5 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (aux_sym_253 (aux_sym_6703 σ α) : aux_sym_7019 p m) 0 = 0 := by
  simp [aux_sym_6703]

private theorem of_prime_lem_12 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    auxDef_11798 (aux_sym_253 (aux_sym_6703 σ α) : aux_sym_7019 p m) :=
  aux_lem_21015 (l := aux_sym_6703 σ α) (by simp)

private theorem aux_lem_17748 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : AuxNs149 p (aux_sym_9676 U) lam) {m : ℕ} (g : aux_sym_4202) {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.aux_sym_10683 (aux_sym_9676 U) lam (Function.Embedding.refl ℕ) (aux_decl_292 a i) =
      S.G (aux_sym_9676 U) (m + 1) i (aux_decl_574 g (aux_sym_4243 (Function.Embedding.refl ℕ) a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 a i), S.aux_eq_lem_15536 ok.pf ha hi, (S.aux_sym_10068 ok.pf hi).eqv g _ (aux_lem_10788 ha)]

theorem aux_lem_868 : zmodDef_255 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold nnrealFinsetDef_5 aux_sym_10109.aux_sym_113
  rw [aux_sym_1256.eq_of_finset_lem_52]
  refine aux_sym_1256.aux_eq_lem_11186 fun α _ => ?_
  rw [aux_sym_1256.eq_of_finset_lem_52]
  refine aux_sym_1256.aux_eq_lem_11186 fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, matrix_eq_of_prime_lem m, R.Λ.int _ _ (eq_zero_of_prime_lem_5 m α) (of_prime_lem_12 m α) hj,
    R.val _ (.inl (aux_lem_21026 _ _)), aux_lem_17748 S ok _ (of_prime_lem_12 m α) hj, hC p m E hE α]

end aux_sym_10207.AuxNs2450.AuxNs4129
