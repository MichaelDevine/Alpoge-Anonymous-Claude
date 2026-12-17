import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs3144
open NumberField Module Height

theorem place_log_le_of_number_field_lem_4 {E : Type} [Field E] [NumberField E] (g : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v g)⁻¹) ≤ logHeight₁ g := by
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    (finsum_nonneg fun _ => Real.posLog_nonneg)
  rw [map_inv₀, Real.posLog_eq_log_max_one (x := (v g)⁻¹) (inv_nonneg.2 (v.1.nonneg g))]

theorem aux_sym_1909 {ι : Type} (Z : Finset ι) (x : ι → ℝ) (c δ : ℝ) (hc : 1 ≤ c) :
    Real.log (2 * (c * ∏ z ∈ Z, (max 1 (x z)⁻¹) ^ δ)) =
      Real.log 2 + Real.log c + δ * ∑ z ∈ Z, Real.log (max 1 (x z)⁻¹) := by
  have hp : ∀ z ∈ Z, (max 1 (x z)⁻¹) ^ δ ≠ 0 := fun z _ =>
    (Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) δ).ne'
  rw [Real.log_mul two_ne_zero (mul_ne_zero (by linarith) (Finset.prod_ne_zero_iff.2 hp)),
    Real.log_mul (by linarith) (Finset.prod_ne_zero_iff.2 hp), Real.log_prod hp, Finset.mul_sum]
  simp only [Real.log_rpow (lt_max_of_lt_left one_pos)]
  ring

theorem aux_decl_21 : auxDef_6848 := by
  intro G gauge mass aux_sym_6468 compare param scale m k M N δ hm hδ
  obtain ⟨δ', h_step_54848⟩ : ∃ δ' : ℝ, δ' = δ / (k * m * M + 1) := ⟨_, rfl⟩
  have aux_sym_9143 : (0 : ℝ) ≤ k * m * M := by positivity
  have aux_sym_5513 : 0 < δ' := h_step_54848 ▸ div_pos hδ (by linarith)
  have h_step_21612 : (k * m * M : ℝ) * δ' ≤ δ := by
    rw [h_step_54848, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨c₀, hc₀, h_step_42243⟩ := mass m M N δ' hm aux_sym_5513
  refine ⟨k * m * (Real.log 2 + Real.log c₀) + (k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x n n' a b H h ha hb hH h_step_29410 hcan
  obtain ⟨τ, l, Y, Z, hτ, hl, hY, h_step_28320, aux_sym_5944, hZc, h_step_34073⟩ := h_step_29410
  have h_step_36822 : auxDef_3164 E C.field := (G.words' E C).1
  have aux_sym_6778 : Transcendental E τ := (param E C x τ hτ).1
  choose y h_step_17675 h_step_52459 h_step_16564 using fun v : InfinitePlace E =>
    h_step_34073 (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' h_step_19521 h_step_15156 h_step_27690 using fun v : FinitePlace E =>
    h_step_34073 (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  obtain ⟨A, hA⟩ : ∃ A : InfinitePlace E → ℝ, ∀ v, A v = c₀ * ∏ z ∈ Z, (max 1 (v z.2.2)⁻¹) ^ δ' :=
    ⟨_, fun _ => rfl⟩
  have hA1 : ∀ v, 1 ≤ A v := fun v => by
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le hc₀
      (Finset.one_le_prod₀ fun z _ => Real.one_le_rpow (le_max_left _ _) aux_sym_5513.le)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, h_step_19521 v, rfl⟩)
  have h_step_52656 : ∀ v : InfinitePlace E, ∀ σ, InfinitePlace.mk σ = v →
      integralRingHomComplexDef σ m (y v).1 τ ≤ ENNReal.ofReal (A v) := by
    intro v σ hσ
    have key := h_step_42243 E C.field h_step_36822 σ τ (y v).1 H Z aux_sym_6778 aux_sym_5944 hZc fun χ =>
      h_step_16564 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have aux_sym_7719 : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact aux_sym_7719
    subst hσ
    rw [hA]
    simpa only [InfinitePlace.apply] using key
  have aux_sym_9897 := scale E C x ∅ m N h τ (fun v => (y v).1) (fun v => (y v).2) (fun v => (y' v).1)
    (fun v => (y' v).2) A hm N.pos hcan hτ hfin (fun v => ⟨h_step_28320 _ (h_step_17675 v), hA1 v, h_step_52656 v⟩)
    fun v => ⟨h_step_28320 _ (h_step_19521 v), aux_sym_6468 E C.field h_step_36822 v.1 m M N τ (y' v).1 H aux_sym_6778 fun W hW => by
      obtain ⟨z, hz, hfz⟩ := h_step_27690 v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
        ((gauge C.field).1 W) fun M' e he => by
          have := (hW (((M' : ℕ) : E) * e)).2 he
          show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
          simpa only [map_mul, map_natCast] using this
      exact ⟨z, hZc z hz, hfz⟩⟩
  have hcmp := compare E n n' m k N a b l (fun v => (y v).2) (fun v => (y' v).2) hm N.pos ha hb hl
    hfin (fun v => ⟨(h_step_28320 _ (h_step_17675 v)).2.2, by
      obtain ⟨j, hj⟩ := h_step_52459 v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨(h_step_28320 _ (h_step_19521 v)).2.2, h_step_15156 v⟩
  have hT : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) ≤
      finrank ℚ E * (Real.log 2 + Real.log c₀) + δ' * (M * H) := by
    have e1 : ∀ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) = v.mult *
        (Real.log 2 + Real.log c₀) + δ' * ∑ z ∈ Z, v.mult * Real.log (max 1 (v z.2.2)⁻¹) := by
      intro v
      rw [hA, aux_sym_1909 Z (fun z => v z.2.2) c₀ δ' hc₀, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have aux_sym_4595 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, ← Finset.sum_mul, aux_sym_4595,
      ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ aux_sym_5513.le)
    calc ∑ z ∈ Z, ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v z.2.2)⁻¹)
        ≤ ∑ _z ∈ Z, H := Finset.sum_le_sum fun z hz => (place_log_le_of_number_field_lem_4 z.2.2).trans (hZc z hz).2.2.2.2
      _ = Z.card * H := by simp
      _ ≤ M * H := by gcongr
  have s1 := mul_le_mul_of_nonneg_left aux_sym_9897 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have s2 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ k * m)
  have aux_sym_7098 := mul_le_mul_of_nonneg_right h_step_21612 hH
  nlinarith

end AuxNs3144

theorem aux_lem_29600 : auxDef_6848 := by
  exact AuxNs3144.aux_decl_21

end aux_sym_5167.AuxNs2369.AuxNs409
