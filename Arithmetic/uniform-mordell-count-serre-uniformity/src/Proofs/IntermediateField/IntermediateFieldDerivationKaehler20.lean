module
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Polynomial IntermediateField

namespace AuxNs3696

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem of_kaehler_submodule_lem {t s : K} (ht : t ≠ 0)
    (h₀ : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t ∈ O →
      s • KaehlerDifferential.D k K t ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u})
    (h₁ : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t⁻¹ ∈ O →
      (-(t ^ 2 * s)) • KaehlerDifferential.D k K t⁻¹ ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) :
    AuxNs19 k t s := by
  have hD : (-(t ^ 2 * s)) • KaehlerDifferential.D k K t⁻¹ = s • KaehlerDifferential.D k K t := by
    rw [Derivation.leibniz_inv, smul_smul]
    congr 1
    field_simp
  unfold AuxNs19 aux_decl_512
  simp only [Submodule.mem_iInf]
  intro O hO
  rcases O.mem_or_inv_mem t with h | h
  · exact h₀ O hO h
  · rw [← hD]
    exact h₁ O hO h

theorem trace_alg_hom_eq_lem_4 (𝓑 : AuxNs143 k K) (c : Fin (𝓑.m + 1) → k⟮𝓑.t⟯) (l₀ : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K ((∑ l, algebraMap k⟮𝓑.t⟯ K (c l) * 𝓑.ω l) * 𝓑.dual l₀) = c l₀ := by
  simp only [Finset.sum_mul, map_sum, ← Algebra.smul_def, smul_mul_assoc, map_smul, 𝓑.aux_sym_1202, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem aux_eq_lem_1203 (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self k t)
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem aux_sym_8037 (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

theorem aux_eq_lem_739 {t : K} (ht : t ≠ 0) (x : K) (i n : ℕ) :
    -(t ^ 2 * t ^ i * x / t ^ (i + 2 + n)) = -(x * t⁻¹ ^ n) := by
  rw [pow_add, pow_add, inv_pow]
  field_simp

end AuxNs3696

open AuxNs3696

theorem aux_lem_27956 : AuxNs3696 := by
  intro h_step_23599 h_step_35907 k K _ _ _ _ hK t ht
  obtain ⟨𝓑, rfl, hfin, hinf⟩ := h_step_23599 k K hK t ht
  refine ⟨𝓑, rfl, fun a => ?_⟩
  obtain ⟨l₀, j⟩ := a
  have aux_sym_9449 : 𝓑.t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have h_step_10328 : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l₀ := by omega
  simp only [AuxNs143.s]
  apply of_kaehler_submodule_lem aux_sym_9449
  · refine (h_step_35907 k K 𝓑.t _ ht h_step_10328).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hfin f hf
    have h := trace_alg_hom_eq_lem_4 𝓑 (fun l => ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
      mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aux_sym_8037 _ _)⟩) l₀
    have he : 𝓑.t ^ (j : ℕ) * 𝓑.dual l₀ * ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
          mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aux_sym_8037 _ _)⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [he, h]
    show 𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l₀) ∈ Algebra.adjoin k {𝓑.t}
    exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k 𝓑.t) _) (aeval_mem_adjoin_singleton k _)
  · have h_step_47880 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [aux_eq_lem_1203]; exact h_step_10328
    have hti : Transcendental k 𝓑.t⁻¹ := fun h => ht   (IsAlgebraic.inv_iff.1 h)
    refine (h_step_35907 k K 𝓑.t⁻¹ _ hti h_step_47880).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hinf f hf
    have hmem : ∀ l, -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l) ∈ k⟮𝓑.t⟯ := fun l =>
      have ht' : 𝓑.t ∈ k⟮𝓑.t⟯ := mem_adjoin_simple_self k _
      neg_mem (div_mem (mul_mem (mul_mem (pow_mem ht' _) (pow_mem ht' _))
        (aux_eq_lem_1203 (k := k) 𝓑.t ▸ aux_sym_8037 _ _)) (pow_mem ht' _))
    have h := trace_alg_hom_eq_lem_4 𝓑 (fun l => ⟨_, hmem l⟩) l₀
    have he : -(𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l₀)) * ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨_, hmem l⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [aux_eq_lem_1203, he, h]
    show -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l₀) / 𝓑.t ^ 𝓑.d l₀) ∈ Algebra.adjoin k {𝓑.t⁻¹}
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
    have hx := aux_eq_lem_739 aux_sym_9449 (aeval 𝓑.t⁻¹ (c l₀)) (j : ℕ) n
    rw [← hn] at hx
    rw [hx]
    exact neg_mem (mul_mem (aeval_mem_adjoin_singleton k _)
      (pow_mem (Algebra.self_mem_adjoin_singleton k _) _))

end AuxNs3019.AuxNs6255
