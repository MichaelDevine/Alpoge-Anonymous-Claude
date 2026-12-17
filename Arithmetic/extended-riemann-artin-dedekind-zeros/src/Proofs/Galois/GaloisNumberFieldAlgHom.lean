module

public import Proofs.Galois.GaloisNumberFieldAlgHom29
import Proofs.Measure.MeasureGaloisNumberFieldEqZero45

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316.GaloisNumberFieldNs59
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private theorem of_alg_hom_nnreal_lem_21 {w : AuxNs1686 L} {sc : AuxStruct286} {ν ν' : Type} [Fintype ν] [Fintype ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, AuxNs5949 sc.n (a' p))
    {V : ν → aux_sym_1797 → 𝓞 L} {V' : ν' → aux_sym_1797 → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.AuxNs6522 sc a V x) : w.AuxNs6522 sc a' V' x := by
  obtain ⟨hm, hA, h_step_455⟩ := h
  refine ⟨hm, hA, AuxNs26.AuxNs6603.mono (ω := sc.ω) h_step_455 le_rfl fun P _ hP E' h_step_42058 => ?_⟩
  let e₀ : ν × (L ≃ₐ[ℚ] L) → ν' × (L ≃ₐ[ℚ] L) := fun p => (e p.1, p.2)
  have he₀ : Function.Injective e₀ := he.prodMap Function.injective_id
  have hU : AuxNs2909 fun o p => E' (e₀ p) o := by
    let f : (ν' × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) →+ (ν × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x β => x (e₀ β), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y =>
      ⟨Function.extend e₀ y 0, funext fun β => he₀.extend_apply y 0 β⟩
    exact h_step_42058.1.comp (aux_lem_30302 f hf)
  have hE : w.algHomZmodDef_5 P sc.n sc.τ (fun p => E' (e₀ p)) V := by
    refine ⟨hU, fun α τ' => ?_⟩
    have h1 := h_step_42058.2 (e α) τ'
    rw [hV α] at h1
    exact h1
  have h_step_27332 : ∀ β, (∀ p ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), e₀ p ≠ β) → a' β = 0 := by
    rintro ⟨j, τ⟩ hβ
    refine ha0 j (fun i hi => hβ (i, τ) (Finset.mem_univ _) ?_) τ
    simp only [e₀, hi]
  have hsum : (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a' i) (E' i)) =
      aux_sym_4518 Finset.univ fun p => w.aux_sym_345.aux_decl_194 P sc.n (a p) (E' (e₀ p)) := by
    rw [← w.finset_of_zmod_nnreal_lem_9 P sc.n a' hs E' h_step_42058.1 Finset.univ e₀ (fun i _ j _ hij => he₀ hij) h_step_27332]
    refine congrArg (aux_sym_4518 Finset.univ) (funext fun p => ?_)
    obtain ⟨i, τ⟩ := p
    simp only [e₀, hae]
  exact (le_of_eq (congrArg (dist (w.aux_sym_27 P x)) hsum)).trans (hP _ hE)

theorem of_alg_hom_nnreal_lem_8 {w : AuxNs1686 L} {sc : AuxStruct286} {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν']
    [DecidableEq ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, AuxNs5949 sc.n (a' p))
    {V : ν → aux_sym_1797 → 𝓞 L} {V' : ν' → aux_sym_1797 → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.AuxNs6522 sc a V x) : w.AuxNs6522 sc a' V' x :=
  of_alg_hom_nnreal_lem_21 e he hae ha0 hs hV h

end aux_sym_10207.AuxNs316.GaloisNumberFieldNs59
