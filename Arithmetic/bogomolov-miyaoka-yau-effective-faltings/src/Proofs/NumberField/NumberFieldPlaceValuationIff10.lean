import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs3044
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain

theorem aux_iff_lem_47 {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem of_number_field_finset_lem_7 (G : AuxStruct43) {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F)
    (x : C.AuxStruct13) {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.finsetDef_191 S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).finsetDef_191 S := fun l hl => by
  have := ((G.aux_sym_10733 F C x (FinitePlace.mk l) _ (aux_iff_lem_47 l)).1).mp (hS l hl)
  simpa [Pair.auxDef_2097] using this

theorem ideal_log_le_of_number_field_lem_5 {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) ∧ 0 ≤ Real.log |(discr F : ℝ)| := by
  refine ⟨Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _, ?_⟩
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem le_of_number_field_mvpoly_lem_6 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) :
    0 ≤ numberFieldMvpolyCoeffDef G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem aux_lem_358 {D X Y AuxNs4042 q e f d A aux_sym_9577 c c' δ m k ε : ℝ} (hm : 0 < m) (hk : 1 ≤ k) (hε : 0 < ε)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 ≤ e) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (aux_sym_706 : 0 ≤ f)
    (hfd : f ≤ d) (hq : q = e * f) (hPG : AuxNs4042 ≤ A * X + A * Y + A)
    (h_step_53108 : δ * c * max A 0 ≤ ε * m / 2)
    (key : m * D ≤ k * (m * e * ((1 + ε / 2) * X + (1 + ε / 2) * Y + aux_sym_9577)) +
      δ * (c * (e * AuxNs4042 + q)) + c' * q) :
    D ≤ k * e * ((1 + ε) * X + (1 + ε) * Y +
      (|aux_sym_9577| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m)) := by
  set A' := max A 0 with hA'
  set R := δ * c * A' + δ * c * d + |c'| * d with hR
  have h_step_37854 : 0 ≤ A' := le_max_right _ _
  have h_step_41257 : A ≤ A' := le_max_left _ _
  have aux_sym_6653 : 0 ≤ d := aux_sym_706.trans hfd
  have h_step_12408 : 0 ≤ R := by positivity
  have h_step_53201 : m * (R / m) = R := mul_div_cancel₀ R hm.ne'
  have h_step_5385 : AuxNs4042 ≤ A' * X + A' * Y + A' := by
    have h1 : A * X ≤ A' * X := mul_le_mul_of_nonneg_right h_step_41257 hX
    have h2 : A * Y ≤ A' * Y := mul_le_mul_of_nonneg_right h_step_41257 hY
    linarith
  have h_step_54607 : 0 ≤ δ * c * e := by positivity
  have aux_sym_5369 : δ * c * e * AuxNs4042 ≤ δ * c * e * (A' * X + A' * Y + A') :=
    mul_le_mul_of_nonneg_left h_step_5385 h_step_54607
  have h_step_8192 : q ≤ e * d := hq ▸ mul_le_mul_of_nonneg_left hfd he
  have aux_sym_2439 : 0 ≤ q := hq ▸ mul_nonneg he aux_sym_706
  have aux_sym_4354 : δ * c * q ≤ δ * c * (e * d) := mul_le_mul_of_nonneg_left h_step_8192 (by positivity)
  have aux_sym_10335 : c' * q ≤ |c'| * (e * d) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c') aux_sym_2439).trans
      (mul_le_mul_of_nonneg_left h_step_8192 (abs_nonneg _))
  have aux_sym_4995 : k * m * e * aux_sym_9577 ≤ k * m * e * |aux_sym_9577| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hexy : 0 ≤ e * (X + Y) := by positivity
  have aux_sym_3149 : δ * c * A' * (e * (X + Y)) ≤ ε * m / 2 * (e * (X + Y)) :=
    mul_le_mul_of_nonneg_right h_step_53108 hexy
  have h_step_32829 : 0 ≤ ε * m / 2 * (e * (X + Y)) := by positivity
  have aux_sym_6763 : ε * m / 2 * (e * (X + Y)) ≤ k * (ε * m / 2 * (e * (X + Y))) :=
    le_mul_of_one_le_left h_step_32829 hk
  have aux_sym_8298 : e * R ≤ k * (e * R) := le_mul_of_one_le_left (by positivity) hk
  refine le_of_mul_le_mul_left ?_ hm
  have hgoal : m * (k * e * ((1 + ε) * X + (1 + ε) * Y + (|aux_sym_9577| + R / m))) =
      k * m * e * ((1 + ε) * X + (1 + ε) * Y) + k * m * e * |aux_sym_9577| + k * e * (m * (R / m)) := by
    ring
  rw [hgoal, h_step_53201]
  nlinarith [key, aux_sym_5369, aux_sym_4354, aux_sym_10335, aux_sym_4995, aux_sym_3149, aux_sym_6763, aux_sym_8298]

end AuxNs3044

theorem AuxNs3044 : auxDef_6046 := by
  intro hG h_step_5293 hCB h_step_45528 g h_step_34840 hSP Φ ν ν' s r k hgen hfin hk hpres d ε hε
  obtain ⟨n, A, hA⟩ := hSP d
  obtain ⟨m, hm, M, c, N, h_step_29410⟩ := h_step_45528 Φ ν ν' s r k n hgen hfin hpres
  set δ : ℝ := ε * m / (2 * (c * max A 0 + 1)) with h_step_52427
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hden : 0 < 2 * ((c : ℝ) * max A 0 + 1) := by positivity
  have h_step_53201 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos (mul_pos hε h_step_53201) hden
  have h_step_53108 : δ * c * max A 0 ≤ ε * m / 2 := by
    have h1 : δ * (2 * ((c : ℝ) * max A 0 + 1)) = ε * m := div_mul_cancel₀ _ hden.ne'
    nlinarith [h1, hδ.le]
  obtain ⟨c', hc'⟩ := hCB m k M N δ hm hδ
  obtain ⟨aux_sym_9577, hB0⟩ := h_step_34840 d (ε / 2) (by positivity)
  refine ⟨|aux_sym_9577| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m, ?_⟩
  intro F E _ _ _ _ _ C x C' p x' S t i a b hd hg hS hbc hx hpb ha hb
  obtain ⟨z, G, h_step_21571, hPG⟩ := hA F C S hd hg hS
  obtain ⟨z', G', h_step_27858, h_step_5385⟩ := h_step_5293 F E C C' p n z G hbc h_step_21571
  let φ : Φ.aux_sym_2892 E := ⟨C', t, i, hpb⟩
  have hcell := h_step_29410 E φ x' z' G' a b h_step_27858 ha hb
  have hcan := hB0 F E ⟨C, x, ∅, by simp, by simp⟩ C' p x' S hd hg rfl
    (by simp [Pair.aux_sym_327]) hbc hx (AuxNs3044.of_number_field_finset_lem_7 hG C x hS) m hm
  have hT : p ⁻¹' (((∅ : Finset C.X)) : Set C.X) = ∅ := by simp
  rw [hT] at hcan
  have hH : 0 ≤ (c : ℝ) * (numberFieldMvpolyCoeffDef G' + Module.finrank ℚ E) :=
    mul_nonneg hc0 (add_nonneg (AuxNs3044.le_of_number_field_mvpoly_lem_6 G') (Nat.cast_nonneg _))
  have key := hc' E C' x' ν ν' a b _ _ ha.1 hb.1 hH hcell hcan
  obtain ⟨hX, hY⟩ := AuxNs3044.ideal_log_le_of_number_field_lem_5 S
  have h_step_7012 : (Module.finrank ℚ E : ℝ) = Module.finrank F E * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  rw [h_step_5385, h_step_7012] at key
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold bound at hPG key ⊢
  exact AuxNs3044.aux_lem_358 (q := Module.finrank F E * Module.finrank ℚ F) h_step_53201 aux_sym_6640 hε hX hY
    (Nat.cast_nonneg _) hc0 hδ.le (Nat.cast_nonneg _) (by exact_mod_cast hd) rfl hPG h_step_53108
    key

end aux_sym_5167.AuxNs2369.AuxNs409
