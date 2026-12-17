module

public import Proofs.Measure.MeasurableMeasureIntegral5
import Proofs.Measure.MeasureZmodPrime32

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Γ : Type} [Group Γ]

theorem zmod_finset_le_lem_24 (a : AuxStruct247 Γ M) (V : M.F) (h : ∀ g, a.aux_sym_4638 g V = V) :
    ∃ (N : aux_sym_3844.{0} (aux_sym_7932 p)) (d : aux_sym_3844.AuxStruct334 M N) (V' : N.F) (b : AuxStruct247 Γ N), aux_sym_3844.AuxNs2751 d V V' ∧
      (∀ g, b.aux_sym_4638 g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (d.aux_sym_8744 ι S) = d.aux_sym_8744 ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        aux_sym_6129 V (aux_sym_312 p C z s) ≤ ∑ v ∈ C, aux_sym_6129 V (z v) → d.aux_sym_4638 (aux_sym_312 p C z s) = aux_sym_312 p C (fun v => d.aux_sym_4638 (z v)) s := by
  obtain ⟨D, 𝒰, N, U, V', b, hD, -, aux_sym_8744, aux_sym_2144, fix, -⟩ := M.filter_le_lem_3 V (AuxNs1425.toF a) h
  exact ⟨N, _, V', AuxNs1425.auxDef_7734 b, aux_sym_8744, fix, fun g ι _ S => (aux_sym_2144 g ι S).symm, fun C z s hz =>
    AuxNs1425.of_sum_lem_18 C z s D U hD hz⟩
theorem zmod_finset_le_lem_14 (V : M.F) :
    ∃ (N : aux_sym_3844.{0} (aux_sym_7932 p)) (d : aux_sym_3844.AuxStruct334 M N) (V' : N.F), aux_sym_3844.AuxNs2751 d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        aux_sym_6129 V (aux_sym_312 p C z s) ≤ ∑ v ∈ C, aux_sym_6129 V (z v) → d.aux_sym_4638 (aux_sym_312 p C z s) = aux_sym_312 p C (fun v => d.aux_sym_4638 (z v)) s := by
  obtain ⟨N, d, V', -, aux_sym_8744, -, -, bot⟩ := zmod_finset_le_lem_24 (AuxNs1425.auxDef_7734 (aux_sym_3844.AuxStruct247.triv Unit M)) V fun _ => rfl
  exact ⟨N, d, V', aux_sym_8744, bot⟩

end aux_sym_4249.aux_sym_1256
