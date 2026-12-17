import Proofs.Topology.ZmodPrimeFilter
import Proofs.Metric.ZmodPrimeDistEq

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_1256

private def aux_sym_8097 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    {n : ℕ} {η l : ℝ}
    (T : AuxNs218 D n η l) (h : aux_sym_1256.aux_sym_5591 p η l) : AuxStruct14 W n l η where
  G := T.G
  q := T.q
  f := T.f
  aux_sym_478 E _ := T.aux_sym_478 E
  aux_sym_10068 := T.aux_sym_10068
  fld_1174 j hj := T.aux_sym_5971 j j le_rfl hj
  fld_879 j hj E hE := by simpa using T.aux_sym_2542 j hj (-1) E hE
  zmod_fld_2 j hj E E' _ _ := T.zmod_fld_2 j hj E E'
  aux_sym_5971 := T.aux_sym_9613
  fld_2418 j hj E hE := ⟨(T.aux_sym_3703 j hj E hE).2, aux_sym_5838.of_zmod_lem_108 T (by linarith [h.aux_sym_9678]) hj hE⟩
  aux_sym_2680 j hj α hα := by
    simpa only [aux_sym_5838.eq_of_zmod_lem_228 _ _ hα.1] using (T.aux_sym_2680 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  aux_sym_1350 j hj α hα := by
    simpa only [aux_sym_5838.eq_of_zmod_lem_228 _ _ hα.1] using (T.aux_sym_2680 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  aux_sym_8891 _ hj _ hα _ hE := aux_sym_5838.aux_sym_8891 T hj h hα hE
  fld_474 := T.fld_474
  aux_sym_2672 := T.aux_sym_2672
  fld_686 := T.fld_686
  aux_sym_7143 := T.aux_sym_7143
  aux_sym_1246 := T.aux_sym_3726
  log_fld_37 := T.log_fld_37
  fld_1160 j hj E₁ E₂ hE := (T.aux_sym_11003 j hj 1 le_rfl E₁ E₂ hE).2.2.2
  fld_430 j hj _ _ _ _ hE hs := aux_sym_5838.AuxNs2008.eq_of_zmod_lem_257 (y := aux_sym_6687.mul (aux_sym_5292 η l) (T.G j))
      (T.fld_2596 j hj) hE hs
  aux_sym_10704 _ hj _ hr _ _ hE := aux_sym_5838.aux_sym_10704 T hj hE h.aux_sym_9678 hr
  nnreal_fld_2 j hj ρ hρ E hE := ⟨(T.aux_sym_9367 j hj ρ hρ).1.aux_sym_3123 E hE,
      (T.aux_sym_9367 j hj ρ hρ).2 E hE⟩
  nnreal_fld_7 j hj ϱ h_step_2350 E E' hE := by
    have line : aux_sym_1256.aux_decl_292 E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [aux_sym_1256.aux_decl_292, Int.cast_natCast]
    exact line ▸ T.zmod_nnreal_fld j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_step_2350) E E' hE
  aux_sym_10021 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := aux_sym_5838.aux_sym_10021 T hj hE hk hc h hα hα₁ s
  aux_sym_10245 _ hj _ _ s _ _ hk hc hE := aux_sym_5838.aux_sym_10245 T hj hE hk hc s

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def auxDef_12567 {l : ℝ} (S : AuxNs2966 W n l η) : Prop :=
  ∃ (D : AuxNs413 S.W) (L : AuxNs896 D η l), ∀ j, S.T.G j = (L.G j).up n

end aux_sym_5167.E.AuxNs6906
