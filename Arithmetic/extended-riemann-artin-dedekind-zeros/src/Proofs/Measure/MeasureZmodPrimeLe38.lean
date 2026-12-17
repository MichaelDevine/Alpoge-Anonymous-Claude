module

public import Proofs.Measure.MeasurableMeasureIntegral75

import Proofs.Measure.MeasureZmodPrime108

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
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
        (b.hom g).app ι (d.aux_sym_8744 ι S) = d.aux_sym_8744 ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        aux_sym_6129 V (aux_sym_312 p C z s) ≤ ∑ v ∈ C, aux_sym_6129 V (z v) →
          d.aux_sym_4638 (aux_sym_312 p C z s) = aux_sym_312 p C (fun v => d.aux_sym_4638 (z v)) s :=
  let ⟨D, _, N, U, V', b, hD, H⟩ := aux_sym_3844.filter_le_lem_3 M V (AuxNs1425.toF a) h
  ⟨N, _, V', AuxNs1425.auxDef_7734 b, H.2.1, H.2.2.2.1, fun g ι _ S => (H.2.2.1 g ι S).symm,
    fun C z s hs =>
    of_sum_lem_30 p _ _ _ D U hD (AuxNs1425.sum_eq_lem_235 C z (aux_sym_6129 V) ▸ hs)⟩

theorem zmod_finset_le_lem_14 (V : M.F) :
    ∃ (N : aux_sym_3844.{0} (aux_sym_7932 p)) (d : aux_sym_3844.AuxStruct334 M N) (V' : N.F), aux_sym_3844.AuxNs2751 d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        aux_sym_6129 V (aux_sym_312 p C z s) ≤ ∑ v ∈ C, aux_sym_6129 V (z v) →
          d.aux_sym_4638 (aux_sym_312 p C z s) = aux_sym_312 p C (fun v => d.aux_sym_4638 (z v)) s :=
  let ⟨N, d, V', _, h⟩ :=
    zmod_finset_le_lem_24 (AuxNs1425.auxDef_7734 (aux_sym_3844.AuxStruct247.triv Unit _)) V fun _ => rfl
  ⟨N, d, V', h.1, h.2.2.2⟩

end aux_sym_4249.aux_sym_1256
