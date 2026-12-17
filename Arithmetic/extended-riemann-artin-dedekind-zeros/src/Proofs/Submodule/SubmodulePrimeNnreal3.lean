module

public import Proofs.Matrix.MatrixZmodPrime40
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Submodule.SubmoduleLinearMapZmod19
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Submodule.SubmoduleZmodPrime5
public import Proofs.Measure.MeasureFilterNnrealDefs2
public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs3798

theorem of_finset_lem_50 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (N : AuxNs5727 M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.AuxNs5301 (u α)) : N.AuxNs5301 (aux_sym_1256.aux_sym_4518 s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.AuxNs5301 (u α)) → N.AuxNs5301 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.aux_sym_2786.aux_sym_5039 N.aux_sym_2786.aux_sym_5519 0
    | cons a l ih =>
      intro hl
      exact N.aux_sym_2786.aux_lem_29127 (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem finsupp_lem_66 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    AuxNs5223 (Finsupp.single a 1) (aux_decl_292 (aux_sym_253 c : aux_sym_7019 p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => aux_decl_292 (aux_sym_253 c : aux_sym_7019 p m) i ⊓ finsuppDef_46 p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Dg : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : AuxNs149 p (aux_sym_9676 U) lam)
include ok

private theorem aux_lem_17748 {m : ℕ} (ι : ℕ ↪ ℕ) (g : aux_sym_1256.auxDef_4947) {a : aux_sym_7019 p m} (ha : auxDef_11798 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 a i) = S.G (aux_sym_9676 U) (m + 1) i (aux_decl_574 g (aux_sym_4243 ι a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 a i), S.aux_eq_lem_15536 ok.pf ha hi, (S.aux_sym_10068 ok.pf hi).eqv g _ (aux_lem_10788 ha)]

end AuxNs3798

open AuxNs3798 in
theorem aux_lem_1867 : AuxNs3798 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ h_step_55918 a
  refine of_finset_lem_50 _ _ _ fun k _ => of_finset_lem_50 _ _ _ fun j _ => (auxDef_1091 R h g (aux_sym_6703 A l)).aux_sym_2786.aux_sym_5039 ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (aux_sym_9676 U) (m + 1) ((j : ℕ) + 1) (Z k) = aux_sym_3844.aux_decl_926 _ ((R.hφ.comp (W.fld_1840 h)) Unit)
      (R.X.act.aux_sym_4638 g (R.X.ζ (aux_decl_292 (aux_sym_253 (aux_sym_6703 A k)) ((j : ℕ) + 1)))) := by
    rw [← h_step_55918 k, ← aux_lem_17748 S ok _ h (aux_lem_20529 g _) hj, ← R.val _ (.inl (aux_lem_21026 _ _)),
      R.X.aux_sym_2144 g _ (.inl (aux_lem_21026 _ _)), aux_eq_lem_5195]
    rfl
  rw [e]
  refine (aux_sym_1256.aux_lem_13510 _ _).2 ((aux_sym_1256.aux_lem_13510 _ _).2 ?_)
  exact R.X.aux_lem_28082 (.inl (aux_lem_21026 _ _)) (finsupp_lem_66 _ _ _)

end aux_sym_10207.AuxNs2450.AuxNs4129
