module

public import Proofs.Measure.MeasurePolySubmodule3
import Proofs.Submodule.SubmodulePrimeFilter3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

namespace AuxNs2134
def aux_sym_10449 (D : ℕ) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) : AuxNs723 (Ω.Sub Unit) :=
  (𝔴.map fun l => X.aux_sym_9676 0 l.1 D l.2).prod
def aux_sym_9569 (D : ℕ) (𝔴 : List (aux_sym_7019 p m × aux_sym_7932 p)) : Ω.F := X.aux_sym_10449 D 𝔴 • X.ζ (aux_sym_251 (aux_sym_253 0))
abbrev _root_.aux_sym_4249.AuxNs4096.AuxNs2790 (p m : ℕ) [Fact p.Prime] (ι : Type) :=
  List (aux_sym_7019 p m × (ι → aux_sym_7932 p))
def _root_.aux_sym_4249.AuxNs4096.AuxNs2790.at (𝔴 : AuxNs2790 p m ι) (i : ι) : List (aux_sym_7019 p m × aux_sym_7932 p) :=
  𝔴.map fun l => (l.1, l.2 i)
def aux_sym_4045 (𝔴 : AuxNs2790 p m ι) (D : ℕ) (i : ι) : AuxNs723 (Ω.Sub Unit) := X.aux_sym_10449 D (𝔴.at i)
def aux_decl_298 (𝔴 : AuxNs2790 p m ι) (D : ℕ) (i : ι) : Ω.F := X.aux_sym_9569 D (𝔴.at i)
theorem aux_eq_lem_12853 (𝔴 h_step_54797 : AuxNs2790 p m ι) (D : ℕ) (i : ι) :
    X.aux_sym_4045 (𝔴 ++ h_step_54797) D i = X.aux_sym_4045 𝔴 D i * X.aux_sym_4045 h_step_54797 D i := by
  simp [aux_sym_4045, aux_sym_10449, AuxNs2790.at]
theorem aux_eq_lem_9883 (𝔴 h_step_54797 : AuxNs2790 p m ι) (D : ℕ) (i : ι) :
    X.aux_decl_298 (𝔴 ++ h_step_54797) D i = X.aux_sym_4045 𝔴 D i • X.aux_decl_298 h_step_54797 D i := by
  simp [aux_decl_298, aux_sym_9569, aux_sym_4045, aux_sym_10449, AuxNs2790.at, mul_smul]
theorem aux_eq_lem_10802 (D : ℕ) (i : ι) : X.aux_decl_298 ([] : AuxNs2790 p m ι) D i = X.ζ (aux_sym_251 (aux_sym_253 0)) := by
  simp [aux_decl_298, aux_sym_9569, aux_sym_10449, AuxNs2790.at]

def _root_.aux_sym_4249.AuxNs4096.primeListDef_4 (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → aux_sym_7932 p))) : AuxNs2790 p m ι :=
  𝔞.map fun l => (aux_sym_253 l.1, l.2)
section
variable {𝔞 h_step_20713 : List (ℕ × (ι → aux_sym_7932 p))} (nd : (𝔞.map Prod.fst).Nodup)
  (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem sum_prod_eq_zero_lem_3 : AuxNs2139 p (X.aux_decl_298 (primeListDef_4 p m 𝔞)) fun D i =>
    auxDef_4375 (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.aux_sym_1545 l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (aux_sym_251 (aux_sym_253 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else aux_sym_253 l.1).sum)) := by
  change AuxNs2139 p _ (SubmodulePrimeNs.rhs X 𝔞)
  induction 𝔞 with
  | nil =>
    refine AuxNs2139.aux_lem_439 fun D i => ?_
    simp [aux_decl_298, aux_sym_9569, aux_sym_10449, primeListDef_4, AuxNs2790.at, SubmodulePrimeNs.rhs, SubmodulePrimeNs.aux_sym_6437, SubmodulePrimeNs.aux_sym_317]
  | cons l 𝔞 ih =>
    obtain ⟨n1, aux_sym_6544⟩ := List.nodup_cons.1 nd
    refine (AuxNs2139.aux_lem_439 fun D i => ?_).trans
      (((ih aux_sym_6544 fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul _).trans
        (SubmodulePrimeNs.aux_lem_2997 X h0 fun l' hl' e => n1 (e ▸ List.mem_map_of_mem hl')))
    simp [aux_decl_298, aux_sym_9569, aux_sym_10449, primeListDef_4, AuxNs2790.at, mul_smul]
theorem aux_lem_3188 (h : 𝔞.Perm h_step_20713) : AuxNs2139 p (X.aux_decl_298 (primeListDef_4 p m 𝔞)) (X.aux_decl_298 (primeListDef_4 p m h_step_20713)) :=
  (X.sum_prod_eq_zero_lem_3 nd h0).trans (.trans (.aux_lem_439 fun D i => SubmodulePrimeNs.aux_eq_lem_3640 X h D i)
    (X.sum_prod_eq_zero_lem_3 ((h.map Prod.fst).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem aux_lem_28669 : AuxNs3780 (X.aux_sym_1545 0) p (X.aux_decl_298 (primeListDef_4 p m 𝔞)) :=
  (SubmodulePrimeNs.aux_lem_16180 X h0).aux_sym_947 (X.sum_prod_eq_zero_lem_3 nd h0).symm
end
end AuxNs2134

end aux_sym_4249.AuxNs4096
