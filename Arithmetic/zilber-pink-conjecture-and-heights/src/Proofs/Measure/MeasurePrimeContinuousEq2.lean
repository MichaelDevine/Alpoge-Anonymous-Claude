module
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Topology.SubgroupFilterDistLe
public import Proofs.Measure.MeasureLinIndepZmodEq3
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist28

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (η : aux_sym_3096 p W.M) (s : OnePoint (aux_sym_7932 p))

theorem aux_eq_lem_8056 {g : auxDef_4947} (hg : ∀ s', g • η.aux_sym_347 s' = η.aux_sym_347 s') (z : W.M.F) :
    AuxNs4528.aux_sym_281 s (g • z) η = AuxNs4528.aux_sym_281 s z η := by
  have hη : η.hom (W.act.hom g) (W.fld_1840 g Unit) = η :=
    AuxNs4528.aux_eq_lem_763 _ _ fun s' => by rw [AuxNs4528.aux_eq_lem_14799]; exact hg s'
  conv_lhs => rw [← hη]
  exact AuxNs4528.aux_eq_lem_3652 η s z (W.act.hom g) (W.fld_1840 g Unit)

theorem continuous_lem_132 : Continuous fun z : W.M.F => AuxNs4528.aux_sym_281 s z η := by
  refine LipschitzWith.continuous (K := (aux_sym_2804 η).toNNReal) (LipschitzWith.of_dist_le_mul fun z z' => ?_)
  have h1 := AuxNs4528.dist_le_lem_345 η s z z'
  have h2 := AuxNs4528.dist_le_lem_345 η s z' z
  rw [dist_comm z' z] at h2
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (show (0 : ℝ) ≤ aux_sym_2804 η from dist_nonneg)]
  constructor <;> linarith

theorem le_of_finset_lem_53 {Δ : Type} {T : aux_sym_1797 → Δ} {I : Finset aux_sym_247} (hT : DependsOn T (I : Set aux_sym_247)) {u : W.M.F}
    (hu : AuxNs6681 I u) (hinv : ∀ g : auxDef_4947, aux_decl_574 g T = T → AuxNs4528.aux_sym_281 s (g • u) η = AuxNs4528.aux_sym_281 s u η) :
    AuxNs4528.aux_sym_281 s u η ≤ AuxNs4528.aux_sym_281 s (aux_decl_921 T u) η := by
  refine AuxNs6234.mem_of_finset_lem_66 (I₀ := ∅) (Finset.disjoint_empty_right _) hT hu
    (A := {w | AuxNs4528.aux_sym_281 s u η ≤ AuxNs4528.aux_sym_281 s w η}) ⟨isClosed_le continuous_const (continuous_lem_132 η s), ?_, ⟨u, show AuxNs4528.aux_sym_281 s u η ≤ AuxNs4528.aux_sym_281 s u η from le_rfl⟩⟩ ?_
  · intro x hx y hy t ht
    have hx' : AuxNs4528.aux_sym_281 s u η ≤ AuxNs4528.aux_sym_281 s x η := hx
    have hy' : AuxNs4528.aux_sym_281 s u η ≤ AuxNs4528.aux_sym_281 s y η := hy
    refine le_trans ?_ (AuxNs4528.aux_lem_17396 η s x y t ht)
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hx'), mul_nonneg ht.1 (sub_nonneg.2 hy')]
  · intro g J hg _ _
    exact le_of_eq (hinv g hg).symm

end aux_sym_9833.Cone
