module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureIntegralMatrix9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def auxDef_12679 (ν : h.AuxNs3) (t : aux_sym_360 L → h.W.M.F) (γ : auxDef_4947) : h.AuxNs3 where
  supp := ν.supp
  n p := (h.aux_sym_195 p).aux_sym_344 (γ • t p)
  aux_sym_10069 p := ((h.aux_sym_195 p).dist_nnreal_eq_zero_lem (γ • t p) (γ • t p)).2.1

theorem aux_eq_lem_9723 (p : aux_sym_360 L) (γ : auxDef_4947) (u t : h.W.M.F) :
    (h.aux_sym_195 p).b (γ • u) ((h.aux_sym_195 p).aux_sym_344 (γ • t)) = (h.aux_sym_195 p).b u ((h.aux_sym_195 p).aux_sym_344 t) := by
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22, h.aux_sym_3378 p γ t, h.aux_sym_1591 p γ u]

theorem aux_eq_lem_5710 (ν : h.AuxNs3) (t : aux_sym_360 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.aux_sym_195 p).aux_sym_344 (t p))
    (γ : auxDef_4947) {y : h.W.M.F} (hy : h.AuxNs1526 y) : h.aux_sym_7532 (auxDef_12679 h ν t γ) (γ • y) = h.aux_sym_7532 ν y := by
  have hH : h.aux_decl_136 (γ • y) = h.aux_decl_136 y := by
    rw [AuxStruct53.aux_eq_lem_22]
    exact h.aux_eq_lem_13898 γ hy
  have hs : ∑ p ∈ (auxDef_12679 h ν t γ).supp, h.logCardDef_9 p * (h.aux_sym_195 p).b (γ • y) ((auxDef_12679 h ν t γ).n p) =
      ∑ p ∈ ν.supp, h.logCardDef_9 p * (h.aux_sym_195 p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [show (auxDef_12679 h ν t γ).n p = (h.aux_sym_195 p).aux_sym_344 (γ • t p) from rfl, ht p hp, aux_eq_lem_9723 h p γ y (t p)]
  rw [AuxStruct6.aux_sym_7532, AuxStruct6.aux_sym_7532, hH, hs]

theorem aux_eq_lem_3347 (ν : h.AuxNs3) (t : aux_sym_360 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.aux_sym_195 p).aux_sym_344 (t p))
    (γ : auxDef_4947) : h.distSumDef (auxDef_12679 h ν t γ) = h.distSumDef ν := by
  rw [AuxStruct6.distSumDef, AuxStruct6.distSumDef]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : dist ((h.aux_sym_2198 p).aux_decl_812 γ ((h.aux_sym_195 p).aux_sym_344 (t p))) AuxNs423.o = dist ((h.aux_sym_195 p).aux_sym_344 (t p)) AuxNs423.o := by
    conv_lhs => rw [← (h.aux_sym_2198 p).aux_eq_lem_13819 γ]
    exact ((h.aux_sym_2198 p).aux_lem_24831 γ).dist_eq _ _
  rw [show (auxDef_12679 h ν t γ).n p = (h.aux_sym_195 p).aux_sym_344 (γ • t p) from rfl, ht p hp, AuxStruct53.aux_eq_lem_22,
    h.aux_sym_3378 p γ (t p)]
  exact congrArg (fun r => h.logCardDef_9 p * r) e

end aux_sym_9833.Field.AuxNs305.AuxNs3481
