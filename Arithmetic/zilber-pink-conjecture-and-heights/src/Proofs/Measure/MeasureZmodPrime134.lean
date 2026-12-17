module

public import Proofs.Measure.MeasureSubmodulePrime2
public import Proofs.Measure.MeasurePrimeFilter18
import Proofs.Submodule.SubmoduleZmodPrime6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

namespace AuxNs2134
def auxDef_12523 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ) (t : (aux_sym_7932 p)ˣ) : Ω.F :=
  auxDef_4375 ((X.aux_sym_1545 a).tor p D t)⁻¹ • X.ζ (aux_sym_4184 i a b s)
def auxDef_1318 (i a b : ℕ) : Prop :=
  AuxNs2139 p (ι := {q : (aux_sym_7932 p)ˣ × (aux_sym_7932 p)ˣ // (q.1 : aux_sym_7932 p) + q.2 = 1})
    (fun D q => X.a (aux_sym_6009 a (aux_sym_253 b)) • X.auxDef_12523 i a b (-1) D q.1.1) fun D q => X.auxDef_12523 i a b 1 D q.1.2

theorem finsupp_of_zmod_lem {a b : ℕ} (h : a ≠ b) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.AuxNs4544 (Finsupp.single a 1) (aux_sym_4184 0 a b s) := by
  have one : X.AuxNs4544 (Finsupp.single a 1) (aux_sym_4184 0 a b 1) :=
    ⟨1, .of_forall fun D _ => AuxNs6353.aux_lem_11595 X h D⟩
  have aux_sym_864 := one.map (aux_lem_10357 hs.unit b _) (.inl (AuxNs6353.of_zmod_lem_187 0 1))
  rwa [AuxNs6353.eq_of_zmod_lem_318 h, one_mul, IsUnit.unit_spec] at aux_sym_864
theorem aux_lem_6295 {a b : ℕ} (h : a ≠ b) : X.auxDef_1318 0 a b :=
  ⟨6, .of_forall fun D q => AuxNs6353.aux_lem_12820 X h D q.2⟩
end AuxNs2134

end aux_sym_4249.AuxNs4096
