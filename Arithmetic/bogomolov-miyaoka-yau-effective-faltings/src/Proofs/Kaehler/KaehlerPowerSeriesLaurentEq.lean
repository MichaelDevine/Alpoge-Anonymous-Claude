import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



open scoped LaurentSeries

namespace AuxNs1364

lemma laurent_coeff_eq_lem_3 {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    Nat.cast_one]

lemma laurent_le_lem {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  by_cases h : LaurentSeries.derivative F f = 0
  · simp [h]
  rw [HahnSeries.le_order_iff_forall h]
  intro n hn
  rw [laurent_coeff_eq_lem_3]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h1 | h1
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h1 hf), smul_zero]
  · rw [h1, zero_smul]

lemma laurent_ne_zero_lem_3 {F : Type} [Field F] (f : F⸨X⸩) (hf : f.order = 1) :
    LaurentSeries.derivative F f ≠ 0 ∧ (LaurentSeries.derivative F f).order = 0 := by
  have aux_sym_8036 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [laurent_coeff_eq_lem_3, zero_add, one_smul, ← hf]
    exact fun h => aux_sym_8036 (HahnSeries.coeff_order_eq_zero.1 h)
  have h0 : LaurentSeries.derivative F f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  exact ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
    (laurent_le_lem f (by rw [hf]; norm_num))⟩

end AuxNs1364

theorem AuxNs1364 : auxDef_10228 := by
  intro g F _ _ C x τ hτ
  obtain ⟨j, hj⟩ := (g.aux_sym_6148 F C).1 x
  have h_step_26621 : (j τ).order = 1 := ((g.fld_2176 F C x j hj).1 τ).1 hτ
  have hff := (g.words' F C).1
  have hmem : ∀ f, f ∈ aux_sym_5398 x.aux_decl_415 ↔ 0 ≤ (j f).order := fun f => (hj.2 f).symm
  have aux_sym_6778 : Transcendental F τ := by
    intro halg
    obtain ⟨c, hc⟩ := hff.2 τ halg
    have h0 : (j τ).order = 0 := by
      rw [← hc, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      exact HahnSeries.order_C
    omega
  refine ⟨aux_sym_6778, (hmem τ).2 (by rw [h_step_26621]; norm_num), fun f hf => ?_⟩
  obtain ⟨s, hs⟩ :=
    ((g.aux_sym_5158 F C 1).2 τ aux_sym_6778).1.2 (aux_decl_196 F 1 (KaehlerDifferential.D F C.field f))
  have hD :
      KaehlerDifferential.D F C.field f = s • KaehlerDifferential.D F C.field τ := by
    have h := congrArg
      (PiTensorProduct.subsingletonEquiv (R := C.field) (s := fun _ : Fin 1 => Ω[C.field⁄F]) 0) hs
    simpa [aux_decl_196] using h.symm
  refine ⟨s, ?_, hD⟩
  have hch := g.chain F C.field hff j τ 1 ⟨τ, h_step_26621⟩ aux_sym_6778 one_pos
  have hds := (hch.2 f s).1 hD
  obtain ⟨aux_sym_6653, h_step_12727⟩ := AuxNs1364.laurent_ne_zero_lem_3 (j τ) h_step_26621
  rw [hmem]
  by_cases hjs : j s = 0
  · rw [hjs]
    simp
  have hfd := AuxNs1364.laurent_le_lem (j f) ((hmem f).1 hf)
  rw [hds, HahnSeries.order_mul hjs aux_sym_6653, h_step_12727, add_zero] at hfd
  exact hfd

end aux_sym_5167.AuxNs2369.AuxNs409
