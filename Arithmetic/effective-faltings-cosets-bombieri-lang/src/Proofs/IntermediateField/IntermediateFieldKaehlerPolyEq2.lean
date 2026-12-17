module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly9
public import Proofs.Kaehler.KaehlerPolyLocalization

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
namespace AuxNs6054

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_eq_lem_12114 (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    refine ((algebraicIndependent_singleton_iff ()).2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem aux_lem_15054 {O : ValuationSubring K} {π : K} (hO : algHomDef_96 k K O)
    (hπ : auxDef_7 K O π) : Transcendental k π := by
  intro halg
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have hinv : π⁻¹ ∈ O := Subalgebra.inv_mem_of_algebraic (A := A) (x := ⟨π, hπ.1⟩) halg
  have hlt : O.valuation 1 < 1 :=
    (hπ.2.2 1 O.one_mem).2 ⟨π⁻¹, hinv, (mul_inv_cancel₀ hπ.2.1).symm⟩
  rw [map_one] at hlt
  exact lt_irrefl _ hlt

theorem kaehler_eq_lem_7 {t u : K}
    (h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t) :
    KaehlerDifferential.D k K u = auxDef_3016 k K t u • KaehlerDifferential.D k K t := by
  simp only [auxDef_3016, h, ↓reduceDIte]
  exact h.choose_spec

theorem aux_eq_lem_11410 (b : Module.Basis Unit K Ω[K⁄k]) (w : Ω[K⁄k]) : w = b.repr w () • b () := by
  conv_lhs => rw [← b.sum_repr w]
  simp

end AuxNs6054

open AuxNs6054 in
theorem aux_lem_21908 : AuxNs6054 := by
  intro hderiv k K _ _ _ _ t ht hfin O π hO hπ s
  have aux_sym_6778 := aux_eq_lem_12114 t ht hfin
  obtain ⟨aux_sym_3823, hbt⟩ := AuxNs2665.aux_lem_44 aux_sym_6778 t ht
  obtain ⟨h_step_50153, h_step_22468⟩ := AuxNs2665.aux_lem_44 aux_sym_6778 π (aux_lem_15054 hO hπ)
  have hdt : KaehlerDifferential.D k K t ≠ 0 := hbt ▸ aux_sym_3823.ne_zero ()
  have h_step_9263 : KaehlerDifferential.D k K π ≠ 0 := h_step_22468 ▸ h_step_50153.ne_zero ()
  have hq : KaehlerDifferential.D k K π = auxDef_3016 k K t π • KaehlerDifferential.D k K t :=
    kaehler_eq_lem_7 ⟨aux_sym_3823.repr _ (), hbt ▸ aux_eq_lem_11410 aux_sym_3823 _⟩
  have aux_sym_2439 : auxDef_3016 k K t π ≠ 0 := by
    intro h
    rw [h, zero_smul] at hq
    exact h_step_9263 hq
  have hu : ∀ u : K, KaehlerDifferential.D k K u = auxDef_3016 k K π u • KaehlerDifferential.D k K π :=
    fun u => kaehler_eq_lem_7 ⟨h_step_50153.repr _ (), h_step_22468 ▸ aux_eq_lem_11410 h_step_50153 _⟩
  have key : ∀ w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u},
      ∃ r ∈ O, w = r • KaehlerDifferential.D k K π := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c, hc, u, hu', rfl⟩ := hw
      exact ⟨c * auxDef_3016 k K π u, mul_mem hc (hderiv k K t ht hfin O π hO hπ u hu'),
        by rw [hu u, smul_smul]⟩
    | zero => exact ⟨0, O.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨algebraMap k K a * b, mul_mem (hO a) hb, by rw [algebra_compatible_smul K a, smul_smul]⟩
  constructor
  · intro hreg
    obtain ⟨r, hr, hsr⟩ := key _ hreg
    rw [hq, smul_smul] at hsr
    rw [smul_left_injective K hdt hsr, mul_div_cancel_right₀ _ aux_sym_2439]
    exact hr
  · intro h
    refine Submodule.subset_span ⟨s / auxDef_3016 k K t π, h, π, hπ.1, ?_⟩
    rw [hq, smul_smul, div_mul_cancel₀ _ aux_sym_2439]

end aux_sym_5167.aux_sym_9420
