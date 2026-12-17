import Proofs.MvPolynomial.MvpolySubmodulePrimeLe20
import Proofs.MvPolynomial.MvpolySubmodulePrime20

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open AuxNs4199

namespace aux_sym_9762
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def aux_sym_1010 (l : L) (h : 0 < dep l) : aux_sym_384 dep := ⟨(l, 0), h⟩

theorem coeff_lem_32 (l : L) (h : 0 < dep l) : (aux_sym_3790 p dep K l).coeff 0 = X (aux_sym_1010 l h) := by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  exact dif_pos h

theorem aux_mem_lem_1106 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (aux_sym_1010 l h) ^ p ^ m) ^ j : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := AuxNs2270.aux_mem_lem_684 (p := p) (K := K) (ω := ω) (aux_sym_1010 l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * aux_sym_3308 p (aux_sym_1010 l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact aux_mem_lem_1686 (e ▸ h1) j

theorem aux_mem_lem_760 [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : aux_sym_3628 p L K} {Q : AuxStruct4 K dep}
    (h : aux_sym_79 dep K y Q ∈ submoduleDef_52 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : AuxStruct4 K dep) : R * Q ^ a * R' ∈ submoduleComapDef dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine aux_mem_lem_796 hω ?_ _
  rw [submoduleComapDef, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact AuxNs2270.aux_mem_lem_2193 (aux_mem_lem_123 h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

end aux_sym_9762
open aux_sym_9762

end aux_sym_5167.aux_sym_10514
