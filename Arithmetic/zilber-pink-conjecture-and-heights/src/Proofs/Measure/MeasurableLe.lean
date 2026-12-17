module
public import Proofs.General.AuxLemmas1433
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Proofs.General.AuxEqLemmas46

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs5789

theorem aux_le_lem_5804 (γ e : ℝ) (N i : ℕ) : 0 ≤ aux_sym_338 γ e N i :=
  AuxNs1675.aux_le_lem_5804 γ e N i

theorem aux_lem_11652 {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (aux_sym_338 γ e N) :=
  AuxNs1675.aux_lem_11652 he N

theorem aux_le_lem_9108 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : aux_sym_338 γ e N i ≤ aux_sym_338 γ e N (i + 1) + max γ 0 :=
  AuxNs1675.aux_le_lem_9108 he N i

theorem aux_le_lem_10187 {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : aux_sym_338 γ e N i ≤ N / 4 :=
  AuxNs1675.aux_le_lem_10187 hγ he N i

theorem aux_eq_zero_lem_902 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : aux_sym_338 γ e N = 0 :=
  AuxNs1675.aux_eq_zero_lem_902 hγ he N

theorem measurable_lem_155 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => aux_sym_338 (γ μ) e N i :=
  AuxNs1675.measurable_lem_155 hγ e N i

theorem aux_le_lem_3959 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * aux_sym_338 1 0 N i - e * N ≤ aux_sym_338 γ e N i ∧ aux_sym_338 γ e N i ≤ γ * aux_sym_338 1 0 N i :=
  AuxNs1675.aux_le_lem_3959 hγ he N i

theorem aux_le_lem_2236 (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ aux_sym_338 1 0 ((4 * j + 2) ^ 3) i - aux_sym_338 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
  AuxNs1675.aux_le_lem_2236 j hi

theorem aux_le_lem_1796 {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |aux_sym_338 γ e N i - aux_sym_338 γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| :=
  AuxNs1675.aux_le_lem_1796 he N i

end aux_sym_9833.AuxNs5789
