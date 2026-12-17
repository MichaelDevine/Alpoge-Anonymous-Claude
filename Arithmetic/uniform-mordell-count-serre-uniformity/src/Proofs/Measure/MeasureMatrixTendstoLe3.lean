module

public import Proofs.Measure.MeasurePrimeFilterDefs2
public import Proofs.General.AuxModule56
import Proofs.Measure.MeasureMatrixPrime3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem aux_sym_142.matrix_log_le_lem_5 (Z : aux_sym_142) (D : ∀ ℓ : Nat.Primes, Z.aux_sym_141 ℓ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.auxDef_8100.aux_decl_72) (h0 : S 0 = aux_sym_10033.aux_sym_3244 U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ AuxStruct26.Sub.aux_sym_139 (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, MatrixSumStruct2 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => aux_sym_3844.aux_sym_6360 (U j)) fun i : Fin n => aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (D ℓ).R.T.rel ((D ℓ).aux_sym_6286.aux_sym_2528 (S (i + 1)))
        ((D ℓ).aux_sym_6286.aux_sym_2528 (S i) ⊔ AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (matrixLogSumDef (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx e using hU
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext e
  have h : AuxNs2512.AuxNs3880 (fun j => Z.F (x j)) b v S := ⟨h0.trans (AuxNs2512.matrix_eq_lem_41 _), hS, hn⟩
  obtain ⟨w, hw, le⟩ := AuxNs2512.aux_lem_21516 (A := Finset Nat.Primes × Set.Ioi (0 : ℝ))
    (h.sum_lem_109 Z.rep.mass).le
    (fun a => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) * AuxNs2512.matrixEnnrealNnrealDef (D ℓ) v S a.2)
    fun a ε hε => AuxNs2512.matrix_log_le_of_finset_lem hx h a.2.2 D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun P => le_of_tendsto (tendsto_finsetSum P fun ℓ _ =>
    ENNReal.Tendsto.const_mul (AuxNs2512.tendsto_nhds_lem_118 (D ℓ)) (.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_gt_atTop 0] with ϑ aux_sym_4395 using le (P, ⟨ϑ, aux_sym_4395⟩)

end aux_sym_4249
