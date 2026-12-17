import Proofs.Valuation.ValuationFinrankSubmodule3
import Proofs.Valuation.ValuationAlgHomExp
import Proofs.IntermediateField.IntermediateFieldFinrankAlgHomLt

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2651
open aux_sym_6463.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [aux_sym_6047 k F]

def aux_sym_214 (E : aux_sym_4569 k F) (S : Finset (aux_sym_360 k F)) (τ : aux_sym_360 k F → F) (α β : k) (z₀ z₁ : F) : Prop :=
  z₀ ∈ aux_sym_2217 E ∧ z₁ ∈ aux_sym_2217 E ∧ z₀ ≠ 0 ∧ (∀ P, P.1 z₀ = WithZero.exp (E P) ∨ P.1 z₁ = WithZero.exp (E P)) ∧
  (∀ P ∈ S, P.ev (z₀ / τ P) = 1 - α ∧ P.ev (z₁ / τ P) = 1 - β ∧
    P.aux_sym_61 (z₁ / z₀ - algebraMap k F ((1 - β) / (1 - α))) = 1) ∧
  (∀ P : aux_sym_360 k F, |P.aux_sym_61 (z₁ / z₀)| ≤ 1) ∧ (aux_sym_3308 k (z₁ / z₀))⁻.degree = E.degree ∧ Transcendental k (z₁ / z₀)

theorem aux_decl_831 (aux_sym_5952 : AuxNs99.AuxNs1114) (hH : AuxNs99.auxDef_13867) {E : aux_sym_4569 k F} {S : Finset (aux_sym_360 k F)} {τ : aux_sym_360 k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (aux_sym_2928 k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ T : Finset k, ∀ α β, α ∉ T → β ∉ T → α ≠ β → α ≠ 1 → β ≠ 1 → ∃ z₀ z₁, aux_sym_214 E S τ α β z₀ z₁ := by
  obtain ⟨y₀, hy₀, y₁, hy₁, aux_sym_3129, aux_sym_7924, aux_sym_5969⟩ := aux_sym_357 aux_sym_5952 hτ hE
  have hpos : 0 < E.degree := by omega
  have hg := of_exp_lem_17 aux_sym_3129 aux_sym_7924 hpos
  obtain ⟨T, hT⟩ := alg_hom_finset_lt_lem_2 hH hg
  refine ⟨T, fun α β hα hβ hαβ hα1 h_step_10953 => ⟨y₁ - α • y₀, y₁ - β • y₀, ?_⟩⟩
  have mem : ∀ a : k, y₁ - a • y₀ ∈ aux_sym_2217 E := fun a => sub_mem hy₁ (Submodule.smul_mem _ _ hy₀)
  have ne : ∀ a : k, y₁ - a • y₀ ≠ 0 := fun a => by
    rw [alg_hom_eq_lem_52 aux_sym_3129]
    exact mul_ne_zero aux_sym_3129 fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  have aux_sym_490 := exp_eq_lem_21 hy₀ hy₁ aux_sym_3129 aux_sym_7924 hαβ
  have aux_sym_3795 := of_exp_lem_17 (ne α) aux_sym_490 hpos
  have aux_sym_7014 : y₁ - β • y₀ ≠ 0 := fun h => aux_sym_3795 (by rw [h, zero_div]; exact isAlgebraic_zero)
  refine ⟨mem α, mem β, ne α, aux_sym_490, fun P hP => ⟨aux_eq_lem_6223 (hτ P hP) (aux_sym_5969 P hP).1 (aux_sym_5969 P hP).2 α,
    aux_eq_lem_6223 (hτ P hP) (aux_sym_5969 P hP).1 (aux_sym_5969 P hP).2 β, alg_hom_eq_lem_365 (hτ P hP) (aux_sym_5969 P hP).1 (aux_sym_5969 P hP).2 hα1 hαβ⟩,
    fun P => ?_, ?_, aux_sym_3795⟩
  · have aux_sym_7933 := aux_sym_7790 hy₀ aux_sym_3129 aux_sym_7924 hg (hT α hα) P
    have l1 := aux_sym_7790 hy₀ aux_sym_3129 aux_sym_7924 hg (hT β hβ) P
    have m0 := (aux_iff_lem_1910 (ne α)).1 (mem α) P
    have m1 := (aux_iff_lem_1910 aux_sym_7014).1 (mem β) P
    rw [aux_eq_lem_10546 (ne α) aux_sym_7014, abs_le]
    constructor <;> omega
  · rw [eq_of_exp_lem_3 (mem α) (mem β) (ne α) aux_sym_7014 aux_sym_490, map_add, aux_lem_19154, zero_add]

end aux_sym_5167.AuxNs99.AuxNs2651
