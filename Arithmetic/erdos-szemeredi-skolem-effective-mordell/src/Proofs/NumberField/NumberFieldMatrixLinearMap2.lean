import Proofs.General.AuxModule55
import Proofs.Matrix.MatrixComplex10
import Proofs.NumberField.NumberFieldMatrixLinearMap8
import Proofs.Matrix.MatrixLinearMapRingHom
import Proofs.NumberField.NumberFieldMatrixComplex2
import Proofs.NumberField.NumberFieldMatrixDetNeZero

namespace aux_sym_9917

open AuxNs1944 aux_sym_2950 aux_sym_1701 AuxNs2092.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : AuxStruct297} [NumberField M]
  {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 n → aux_sym_4014} {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ aux_sym_1701.AuxStruct291 n)} {θ' : aux_sym_9092 n' → aux_sym_4014}
  {Φ' : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n' ⧸ aux_sym_1701.AuxStruct291 n')} {e : aux_sym_4014 →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

def matrixLinearMapComplexDef_14 (Ω : Matrix n n ℂ) (y : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n) : Prop :=
  ∀ φ : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n, aux_sym_9993 Ω φ → Commute φ y

section
omit [DecidableEq n] [DecidableEq n']

end

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → aux_sym_9092 n' →ₗ[ℚ] aux_sym_9092 n'}

theorem AuxNs5037.aux_sym_2537 (h : AuxNs5037 Ω P J j) (l) : matrixLinearMapComplexDef_14 Ω (j l) := fun _ k =>
  LinearMap.ext ((h.aux_sym_378 h).1 k l)

theorem aux_lem_29426 (y : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n') : ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ aux_sym_1701.AuxStruct291 n, N • y a ∈ aux_sym_1701.AuxStruct291 n' := by
  obtain ⟨-, b, -, hb⟩ := aux_eq_lem_6265 (n := n)
  choose m m0 hm using fun i => AuxNs4764.aux_lem_29426 (y (b i))
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ => m0 i, fun a ha => ?_⟩
  rw [← b.sum_repr a, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := hb a ha i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hz, map_smul, Int.cast_smul_eq_zsmul, smul_comm, hc, mul_comm, mul_smul]
  exact zsmul_mem (nsmul_mem (hm i) _) _

theorem of_linear_map_lem_11 (h : aux_sym_4990 Ω) {φ : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n} (k : ∀ y, matrixLinearMapComplexDef_14 Ω y → Commute φ y) : aux_sym_9993 Ω φ := by
  obtain ⟨P, J, j, t⟩ := aux_sym_1873 h
  exact (t.aux_sym_378 t).2 fun l => LinearMap.congr_fun (k _ (t.aux_sym_2537 l)).eq

end aux_sym_9917
