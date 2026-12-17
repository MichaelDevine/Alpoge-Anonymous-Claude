module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Submodule.SubmoduleZmodPrime5
public import Proofs.Measure.MeasureZmodPrime104
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs1429

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem aux_lem_31192 (g : aux_sym_2902 p m) (c : AuxNs265 p) (v : AuxNs5926 p) : sumDef_236 g (c • v) = c • sumDef_236 g v := by
  unfold sumDef_236
  rw [Finsupp.sum_smul_index (h := fun l x => x • auxDef_546 (g.1 (aux_sym_253 l))) fun _ => zero_smul _ _, Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem aux_lem_4424 (g : aux_sym_2902 p m) (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (k : ℕ) : aux_sym_192 g (aux_decl_292 (aux_sym_253 0) k) = aux_decl_292 (aux_sym_253 0) k := by
  rw [aux_eq_lem_5195, hg]

theorem aux_eq_lem_6706 (g : aux_sym_2902 p m) (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) : aux_sym_192 g (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p m)) = aux_sym_251 (aux_sym_253 0) := by
  rw [aux_sym_251, aux_eq_lem_332, Set.image_singleton, hg]

theorem aux_lem_17912 {g : aux_sym_2902 p m} (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (hh : aux_sym_192 g (hyp 1 0) = hyp 1 0) {N : aux_sym_10453 p m}
    (h : AuxNs6004 1 0 N) : AuxNs6004 1 0 (aux_sym_192 g N) := by
  have aux_sym_864 := h.aux_sym_192 g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← aux_eq_lem_875, hh]
  unfold AuxNs6004 at aux_sym_864 ⊢
  rw [hyp_eq] at aux_sym_864
  simp only [aux_sym_1256.aux_sym_53, mul_one, hg] at aux_sym_864
  exact aux_sym_864

variable {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

theorem aux_eq_lem_3574 (g : aux_sym_2902 p m) {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (x : Ω.F) :
    aux_sym_2222 h (X.a g • x) = aux_sym_2222 ((X.act.aux_lem_29522 g).comp h) x :=
  aux_sym_6440.ext (funext fun _ => rfl)

theorem aux_lem_6533 {g : aux_sym_2902 p m} (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (hh : aux_sym_192 g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | AuxNs6004 1 0 N} y) : X.Over {N | AuxNs6004 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [aux_eq_lem_3574]
  refine hy M _ _ n fun N hN => ?_
  rw [← aux_eq_lem_3574, X.aux_eq_lem_3935 g (AuxNs6004.aux_sym_2611 hN)]
  exact hn _ (aux_lem_17912 hg hh hN)

end AuxNs1429

open AuxNs1429 in
theorem aux_lem_23251 : AuxNs1429 := by
  intro p _ m Ω κ X O g v j y aux_sym_6589 hg hh hy
  obtain ⟨aux_sym_1635, law⟩ := hy
  refine ⟨aux_lem_6533 hg hh aux_sym_1635, ?_⟩
  have off : ((p : AuxNs265 p) ^ (m + 1 - j) • v) 0 = 0 := by rw [Finsupp.smul_apply, aux_sym_6589, _root_.smul_zero]
  have aux_sym_10578 := X.aux_eq_lem_3935 g (.inl (aux_lem_21026 (aux_sym_253 0) (m + 1 - j)))
  have aux_sym_9445 := X.aux_eq_lem_3935 g (.inl (Submodule.fg_span_singleton (aux_sym_253 0 : aux_sym_7019 p m)))
  rw [aux_lem_4424 g hg] at aux_sym_10578
  rw [aux_eq_lem_6706 g hg] at aux_sym_9445
  rw [← aux_lem_31192, ← O.move g _ off hg hh, ← aux_sym_10578, ← aux_sym_9445, ← AuxNs723.aux_sym_7451, ← AuxNs723.aux_sym_7451, ← AuxNs723.aux_sym_7451, law]

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
