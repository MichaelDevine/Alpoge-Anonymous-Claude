import Proofs.General.AuxDefs35

noncomputable section

namespace aux_sym_5167.AuxNs2369



namespace AuxNs2035

open scoped LaurentSeries

theorem coeff_iff_of_laurent_lem_7 {F : Type} [Field F] (f : F⸨X⸩) :
    (∀ n : ℤ, n < 0 → f.coeff n = 0) ↔ 0 ≤ f.order := by
  constructor
  · intro h
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have h0 := h _ hlt
    rw [HahnSeries.coeff_order_eq_zero] at h0
    subst h0
    simp at hlt
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)

theorem coeff_eq_of_laurent_lem {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

theorem laurent_le_lem_2 {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  rw [← coeff_iff_of_laurent_lem_7] at hf ⊢
  intro n hn
  rw [coeff_eq_of_laurent_lem]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, smul_zero]
  · rw [h, zero_smul]

theorem laurent_ne_zero_lem_4 {F : Type} [Field F] [CharZero F] (f : F⸨X⸩)
    (hf : f.order = 1) : LaurentSeries.derivative F f ≠ 0 ∧
      (LaurentSeries.derivative F f).order = 0 := by
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [coeff_eq_of_laurent_lem]
    have h1 : f.coeff 1 ≠ 0 := by
      rw [← hf]
      exact mt HahnSeries.coeff_order_eq_zero.mp aux_sym_706
    simpa using h1
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero hc) (laurent_le_lem_2 f (by rw [hf]; norm_num))⟩

theorem iff_of_laurent_lem_6 {F : Type} [Field F] (a b : F⸨X⸩) (hb : b ≠ 0)
    (aux_sym_989 : b.order = 0) : 0 ≤ (a * b).order ↔ 0 ≤ a.order := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [HahnSeries.order_mul ha hb, aux_sym_989, add_zero]

end AuxNs2035

theorem AuxNs2035 : auxDef_2271 := by
  intro G aux_sym_4191 AuxStruct76 aux_sym_7822 F K _ _ _ _ h_step_36822 j t m hz ht hm s
  have h_step_28077 : auxDef_145 F K := h_step_36822.1
  obtain ⟨P, h_step_165, hP⟩ := (G.aux_sym_1918 F K).2 j
  have h_step_54029 : Over F P := h_step_165.1
  obtain ⟨A, hA, h_step_14678⟩ : ∃ A : Subalgebra F K, SubalgebraStruct2 A ∧ (A : Set K) ⊆ P := by
    have aux_sym_5928 := (G.aux_sym_2939 F K h_step_28077 t ht).1
    rcases aux_sym_5928.2.2 P h_step_54029 with h | h
    · exact ⟨_, aux_sym_5928.1, h⟩
    · exact ⟨_, aux_sym_5928.2.1, h⟩
  obtain ⟨z, h_step_19002, h_step_33707, h_step_52143⟩ := aux_sym_7822 F K h_step_28077 A P hA h_step_14678
  have hbij := (G.aux_sym_6575 F K h_step_28077).2.2 z h_step_33707
  obtain ⟨π, hπ⟩ := hz
  obtain ⟨e, he⟩ := hbij.2 (KaehlerDifferential.D F K π)
  obtain ⟨d, hd⟩ := hbij.2 (KaehlerDifferential.D F K t)
  have aux_sym_5406 : ∀ c : K, aux_decl_196 F m (c • KaehlerDifferential.D F K z) =
      c ^ m • aux_decl_196 F m (KaehlerDifferential.D F K z) := by
    intro c
    have := (aux_sym_4191 F K h_step_28077 z m h_step_33707).2 (fun _ => c)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hch := AuxStruct76 F K h_step_36822 j z m ⟨π, hπ⟩ h_step_33707.1 hm
  have h_step_18831 : π ∈ P := (hP π).1 (by rw [hπ]; norm_num)
  have h_step_39866 : e ∈ P := by
    have hmem : aux_decl_196 F m (KaehlerDifferential.D F K π) ∈ pluriformsOn_2 F m (P : Set K) := by
      refine Submodule.subset_span ⟨1, P.one_mem, fun _ => π, fun _ => h_step_18831, ?_⟩
      rw [one_smul]
      rfl
    rw [← he, aux_sym_5406, h_step_52143] at hmem
    have h1 := (hP _).2 hmem
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul] at h1
    rw [← hP]
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  obtain ⟨aux_sym_5293, h_step_29668⟩ := AuxNs2035.laurent_ne_zero_lem_4 (j π) hπ
  have h_step_25499 := (hch.2 π e).1 he.symm
  have h_step_18726 : (LaurentSeries.derivative F (j z)).order = 0 := by
    have h_step_45960 : 0 ≤ (LaurentSeries.derivative F (j z)).order :=
      AuxNs2035.laurent_le_lem_2 _ ((hP z).2 (h_step_14678 h_step_19002))
    have aux_sym_9403 : 0 ≤ (j e).order := (hP e).2 h_step_39866
    have h_step_48618 : j e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h_step_25499
      exact aux_sym_5293 h_step_25499
    rw [h_step_25499, HahnSeries.order_mul h_step_48618 hch.1] at h_step_29668
    omega
  have h_step_16013 := (hch.2 t d).1 hd.symm
  have h_step_10179 : {f : K | 0 ≤ (j f).order} = (P : Set K) := Set.ext hP
  have aux_sym_4336 : s • aux_decl_196 F m (KaehlerDifferential.D F K t) =
      (s * d ^ m) • aux_decl_196 F m (KaehlerDifferential.D F K z) := by
    rw [← hd, aux_sym_5406, smul_smul]
  have h_step_46198 : j s * LaurentSeries.derivative F (j t) ^ m =
      j (s * d ^ m) * LaurentSeries.derivative F (j z) ^ m := by
    rw [h_step_16013, map_mul, map_pow, mul_pow]
    ring
  rw [h_step_10179, aux_sym_4336, h_step_52143, AuxNs2035.coeff_iff_of_laurent_lem_7, h_step_46198,
    AuxNs2035.iff_of_laurent_lem_6 _ _ (pow_ne_zero _ hch.1)
      (by rw [HahnSeries.order_pow, h_step_18726, smul_zero]), hP]

end aux_sym_5167.AuxNs2369
