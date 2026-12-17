module
public import Proofs.WittVector.WittMvpolyRingHom16
public import Proofs.WittVector.WittMvpolySubmoduleEq17

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3318

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def auxDef_5967 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep) where
  F γ := (submoduleDef_45 p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := aux_mem_lem_1507 (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0) (zero_mem (submoduleDef_45 p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := aux_sym_3570 (p := p) ha hb
    show a * b ∈ submoduleDef_45 p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def finsetDef_443 (u : aux_sym_384 dep) : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end AuxNs3318

theorem aux_lem_674 : AuxNs3318 := by
  intro p _ K _ _ ι dep m y
  refine ⟨aux_sym_5167.aux_sym_10678.AuxNs2322.wittPrimeFinsetDef_7 (m + 1) y, ?_, ?_, ?_⟩
  · rw [aux_sym_5167.aux_sym_10678.AuxNs2322.witt_coeff_lem_14]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : aux_sym_6310.aux_sym_3264 (AuxNs3318.auxDef_5967 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ submoduleDef_45 p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := aux_sym_5167.aux_sym_10678.AuxNs2322.of_witt_lem_42 (m + 1) hI j hj
    change _ ∈ submoduleDef_45 p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact aux_sym_5167.aux_sym_10678.AuxNs2322.of_witt_lem_42 (Φ := AuxNs3318.finsetDef_443 K dep u) (m + 1) (D := y) (fun i hi => hu i hi) j hj

end aux_sym_5167.AuxNs477.aux_sym_9507
