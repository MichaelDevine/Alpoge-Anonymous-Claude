module
public import Proofs.Measure.MeasureMatrixFilter18
public import Proofs.Measure.MeasureMatrixPrimeEq4
public import Proofs.Measure.MeasureMatrixSubmoduleDefs3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace aux_sym_142
variable (Z : aux_sym_142)

structure aux_sym_141 (ℓ : ℕ) where
  R : AuxNs5217 aux_sym_1917.AuxNs392 (Z.Δ ℓ)
  act : R.T.AuxStruct247 (aux_sym_4202 aux_sym_247)
  fld_692 : ∀ (g : aux_sym_4202 aux_sym_247) x, x.AuxNs392 → act.app g (R.U x) = R.U (x.move g.1)
  aux_sym_6286 : AuxNs3899 Z.M R.T
  fld_2462 : ∀ x b, x.AuxNs392 → aux_sym_6286.aux_sym_2528 ((Z.F x).step b) = R.aux_sym_7026 x b

theorem aux_eq_lem_3585 : Set.range (auxDef_9356 aux_sym_1917.AuxNs392 Z.F) = aux_decl_694 aux_sym_1917.AuxNs392 Z.F := by
  ext U
  constructor
  · rintro ⟨⟨⟨x, hx⟩, a⟩, rfl⟩
    exact ⟨x, a, hx, rfl⟩
  · rintro ⟨x, a, hx, rfl⟩
    exact ⟨(⟨x, hx⟩, a), rfl⟩

theorem aux_sym_4632 {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.aux_sym_141 ℓ) := by
  have hu : AuxNs144 aux_sym_1917.AuxNs392 Z.J (Z.Δ ℓ) := ⟨Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ, Z.model.aux_sym_1155.le ℓ hℓ⟩
  obtain ⟨R⟩ := aux_nonempty_lem_80 aux_sym_10855 Z.model hu
  obtain ⟨act, hact⟩ := R.aux_lem_23046 aux_sym_10855 hu.aux_sym_8186
  have hp := Z.of_prime_lem_61 hℓ R
  obtain ⟨b, hb⟩ := eq_of_matrix_lem_204 Z.M Z.rep.mass R.T (auxDef_9356 aux_sym_1917.AuxNs392 Z.F)
    (fun p => R.aux_sym_7026 p.1.1 p.2) (by rw [aux_eq_lem_3585]; exact Z.gen)
    (fun p => (R.aux_lem_23654 aux_sym_10855 hu.aux_sym_8186 hp p.1.2 p.2).1)
    ⟨(⟨aux_sym_1917.aux_sym_256, aux_sym_10855.zero⟩, 0), by simp [auxDef_9356, Z.rep.zero, aux_sym_6440.aux_sym_8603],
      by simp [R.aux_lem_24775 aux_sym_10855 hu.aux_sym_8186 hp]⟩
    (fun v a => Z.of_matrix_prime_lem_4 hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) (fun i => (a i).1.2))
  exact ⟨{ R := R, act := act, fld_692 := hact, aux_sym_6286 := b, fld_2462 := fun x c hx => hb (⟨x, hx⟩, c) }⟩

namespace aux_sym_141
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.aux_sym_141 ℓ)
include hℓ
theorem aux_lem_13515 : D.R.T.AuxNs4 ℓ := D.R.aux_lem_13515 hℓ aux_sym_10855 Z.model
theorem aux_sym_8677 (g : aux_sym_4202 aux_sym_247) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.aux_sym_6286.aux_sym_2528 S) = D.aux_sym_6286.aux_sym_2528 ((Z.auxDef_8100.act.hom g).app ι S) := by
  refine D.aux_sym_6286.aux_sym_8677 Z.rep.mass Z.auxDef_8100.act Z.auxDef_8100.fld_1840 D.act Z.gen ?_ g S
  rintro g U ⟨x, c, hx, rfl⟩
  have hu : AuxNs144 aux_sym_1917.AuxNs392 Z.J (Z.Δ ℓ) := ⟨Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ, Z.model.aux_sym_1155.le ℓ hℓ⟩
  rw [D.fld_2462 x c hx]
  erw [Z.auxDef_8100.aux_sym_9433 g x c hx]
  exact (D.R.aux_eq_lem_8881 aux_sym_10855 hu.aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R) D.act D.fld_692 g hx c).trans
    (D.fld_2462 _ c (aux_sym_10855.move hx g.2)).symm
end aux_sym_141
end aux_sym_142

end aux_sym_4249
