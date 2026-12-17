module

public import Proofs.Measure.MeasureMatrixFilter7
public import Proofs.Measure.MeasureMatrixPrimeEq2
public import Proofs.Measure.MeasureMatrixFilterDefs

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
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.2, p.1.2, h.symm⟩, fun ⟨x, a, hx, h⟩ => ⟨(⟨x, hx⟩, a), h.symm⟩⟩

theorem aux_sym_4632 {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.aux_sym_141 ℓ) := by
  have hf := Z.model.of_prime_lem_7 hℓ
  obtain ⟨R⟩ := aux_nonempty_lem_80 aux_sym_10855 Z.model hf
  obtain ⟨a, ha⟩ := R.aux_lem_23046 aux_sym_10855 hf.aux_sym_8186
  have hp := Z.of_prime_lem_61 hℓ R
  obtain ⟨b, hb⟩ := eq_of_matrix_lem_204 Z.M Z.rep.mass R.T (auxDef_9356 aux_sym_1917.AuxNs392 Z.F) (fun p => R.aux_sym_7026 p.1.1 p.2)
    (fun ι _ => by rw [Z.aux_eq_lem_3585]; exact Z.gen ι)
    (fun p => (R.aux_lem_23654 aux_sym_10855 hf.aux_sym_8186 hp p.1.2 p.2).1)
    ⟨(⟨_, aux_sym_10855.zero⟩, 0), by
      change (Z.F aux_sym_1917.aux_sym_256).step 0 = ⊤
      rw [Z.rep.zero]
      exact if_pos le_rfl, (R.aux_lem_24775 aux_sym_10855 hf.aux_sym_8186 hp 0).trans (if_pos le_rfl)⟩
    fun v a => Z.of_matrix_prime_lem_4 hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) fun i => (a i).1.2
  exact ⟨⟨R, a, ha, b, fun x β hx => hb (⟨x, hx⟩, β)⟩⟩

namespace aux_sym_141
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.aux_sym_141 ℓ)
include hℓ
theorem aux_lem_13515 : D.R.T.AuxNs4 ℓ := D.R.aux_lem_13515 hℓ aux_sym_10855 Z.model
theorem aux_sym_8677 (g : aux_sym_4202 aux_sym_247) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.aux_sym_6286.aux_sym_2528 S) = D.aux_sym_6286.aux_sym_2528 ((Z.auxDef_8100.act.hom g).app ι S) := by
  refine D.aux_sym_6286.aux_sym_8677 Z.rep.mass Z.auxDef_8100.act Z.auxDef_8100.fld_1840 D.act Z.gen ?_ g S
  rintro g _ ⟨x, b, hx, rfl⟩
  have e : (Z.auxDef_8100.act.hom g).app Unit ((Z.F x).step b) = (Z.F (x.move g.1)).step b :=
    Z.auxDef_8100.aux_sym_9433 g x b hx
  refine Eq.trans ?_ (congrArg D.aux_sym_6286.aux_sym_2528 e).symm
  rw [D.fld_2462 x b hx, D.fld_2462 _ b (hx.move g.2)]
  exact D.R.aux_eq_lem_8881 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R) D.act D.fld_692 g hx b
end aux_sym_141
end aux_sym_142

end aux_sym_4249
