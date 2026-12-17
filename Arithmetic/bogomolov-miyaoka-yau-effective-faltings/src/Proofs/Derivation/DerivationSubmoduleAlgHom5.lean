import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem aux_lem_25612 : auxDef_5518 := by
  intro cl ad aux_sym_2765 aux_sym_6762 bu L Ω F _ _ _ _ _ _ t ht hg C b ⟨S, M, hM, _, triv⟩
  obtain ⟨a2, -, ⟨r, e, he, li, inv, rat, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨g, c, aux_sym_7757, hon⟩ := (ad.degree L Ω t ht F F F).aux_sym_7831 C.N (C.ν 2) r e b li rat (he ▸ a2.1 b)
  have aux_sym_6104 : ∀ γ (a : Ω) f, C.ρ γ (a • f) = γ a • C.ρ γ f := fun γ a f => by
    rw [Algebra.smul_def, map_mul, C.aux_sym_1933, Algebra.smul_def]
  have aux_sym_5443 : ∀ (γ : Ω ≃ₐ[C.N.1] Ω), ∀ a ∈ C.N.1, γ a = a := fun γ a ha => γ.commutes ⟨a, ha⟩
  have aux_sym_9911 : ∀ γ i, C.ρ γ (∑ j, g i j • e j) = ∑ j, g i j • e j := fun γ i => by
    simp only [map_sum, aux_sym_6104, inv, aux_sym_5443 γ _ (aux_sym_7757 _ _)]
  have pm : ∀ i, ∑ j, g i j • e j ∈ C.X.R 2 0 := fun i =>
    he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  generalize hp : (fun i => ∑ j, g i j • e j) = p' at *
  replace hp := fun i => congrFun hp i
  simp only [hp] at hon aux_sym_9911 pm
  have h_step_32409 : ∀ γ f, C.ρ γ (C.X.D f) = C.X.D (C.ρ γ f) := fun γ f => by
    let δ : Derivation Ω F F := Derivation.mk'
      { toFun := fun f => (C.ρ γ).symm (C.X.D (C.ρ γ f))
        map_add' := by simp
        map_smul' := fun a f => (C.ρ γ).injective (by simp [aux_sym_6104]) } (by simp)
    have := congrArg (fun D : Derivation Ω F F => D f) (cl.fld_949 Ω F C.X.D δ _ C.X.hD)
    exact ((C.ρ γ).symm_apply_eq.1 (by simpa [δ, C.fix, C.X.hD] using this)).symm
  have one : ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.AuxNs3684 γ b → ∀ j, b.1 (γ (c j) - c j) < b.1 (c j) := fun γ hγ j => by
    have h1 := (aux_lem_31098 hon).1 j
    rw [AuxNs409.ν, (aux_sym_6762 L Ω F t ht hg C.X b S M hM).2.2.2.1 2 (by omega) _ (Submodule.smul_mem _ _ (pm j))] at h1
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos)
      fun i => M.aux_sym_4658 C.X 2 i (c j • p' j)
    rw [hi, AuxStruct121.aux_sym_4658] at h1
    have z0 := (aux_sym_2765.vertex L Ω F t ht C.X b S M hM.pre i).2.2
    have h2 := triv γ hγ i _ h1.le
    have h3 := (hM.aux_sym_1508 i (aux_sym_31 C.X (C.X.D (M.z i))⁻¹) (by simp) (by simp [z0]) _).trans_lt
      (triv γ hγ i _ (hM.frame i).1)
    rw [map_div₀ (C.ρ γ), map_zpow₀, aux_sym_6104, aux_sym_9911, h_step_32409] at h2
    rw [aux_eq_lem_13599, map_sub, mul_sub, inv_mul_cancel₀ z0] at h3
    obtain ⟨u, hu⟩ : ∃ u, C.X.D (C.ρ γ (M.z i)) = C.X.D (M.z i) * u := ⟨_, (mul_inv_cancel_left₀ z0 _).symm⟩
    rw [hu, inv_mul_cancel_left₀ z0] at h3
    have u1 : M.v i u = 1 := by simpa using (M.v i).map_one_add_of_lt h3
    have u0 : u ≠ 0 := fun h => by simp [h] at u1
    have e1 : (γ (c j) - c j) • (p' j / C.X.D (M.z i) ^ (2 : ℤ)) =
        u ^ 2 * (γ (c j) • p' j / (C.X.D (M.z i) * u) ^ (2 : ℤ) - c j • p' j / C.X.D (M.z i) ^ (2 : ℤ)) +
          (u - 1) * (u + 1) * (c j • p' j / C.X.D (M.z i) ^ (2 : ℤ)) := by
      simp only [Algebra.smul_def, map_sub, zpow_ofNat]
      field_simp
      ring
    have h4 : M.v i ((γ (c j) - c j) • (p' j / C.X.D (M.z i) ^ (2 : ℤ))) < 1 := by
      rw [e1]
      refine (M.v i).map_add_lt (by rw [map_mul, map_pow, u1, ← hu]; simpa using h2) ?_
      rw [map_mul, h1, mul_one, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (by simp) h3 ((M.v i).map_add_le u1.le (by simp))
    rw [← h1, smul_div_assoc, hM.toAuxStruct159.aux_eq_lem_1998, hM.toAuxStruct159.aux_eq_lem_1998] at h4
    exact lt_of_mul_lt_mul_right h4 (by simp)
  have mean := ad.mean L Ω t ht
  obtain ⟨u0, ⟨w, h_step_28287, hw⟩, -⟩ := mean.aux_sym_4795 C.N b
  obtain ⟨N', -, cN, -⟩ := mean.level C.N (Finset.univ.image c)
  obtain ⟨m, u, ζ, γ, m0, hu, hζ, hγ, h_step_11818, -, aux_sym_8326, -⟩ := mean.aux_sym_939 C.N N' b w h_step_28287 hw
  have aux_sym_6643 : w ≠ 0 := fun h => by simp [← hw, h, aux_sym_6360] at u0
  have u0 : u ≠ 0 := fun h => aux_sym_6643 (by rw [← hu, h, zero_pow m0.ne'])
  have ex : ∀ j, ∃ a ∈ C.N.1, a ≠ 0 ∧ b.1 a = b.1 (c j) := fun j => by
    have c0 : b.1 (c j) ≠ 0 := (lt_of_le_of_lt (by simp) (one γ hγ j)).ne'
    obtain ⟨k, hk⟩ := aux_sym_8326 _ (cN (c j) (by simp))
    have bu : b.1 (u ^ k) ≠ 0 := (map_ne_zero _).2 (zpow_ne_zero k u0)
    rw [← aux_eq_lem_2543, ← map_zpow₀] at hk
    have e1 : b.1 (u ^ k) = b.1 (c j) := le_antisymm ((iff_of_nnreal_lem_7 c0 bu).1 hk.le) ((iff_of_nnreal_lem_7 bu c0).1 hk.ge)
    obtain ⟨ε, hε⟩ : ∃ ε, c j = u ^ k * ε := ⟨_, (mul_inv_cancel_left₀ (zpow_ne_zero k u0) _).symm⟩
    have h_step_49238 : b.1 ε = 1 := mul_left_cancel₀ bu (by rw [← map_mul, ← hε, mul_one, e1])
    obtain ⟨l, hl⟩ := mean.residue b ε h_step_49238.le
    have aux_sym_7933 : l ≠ 0 := fun h => by simp [h, h_step_49238] at hl
    have hl' : aux_sym_7087 b.1 (γ ε) l := by
      rw [hγ, map_sub, show γ (algebraMap L Ω l) = _ from γ.commutes (algebraMap L C.N.1 l)] at hl
      exact hl
    have h1 := one γ hγ j
    rw [← e1, hε, map_mul, map_zpow₀ γ, h_step_11818, mul_zpow, ← map_zpow₀, mul_comm _ (u ^ k), mul_assoc, ← mul_sub,
      map_mul, mul_lt_iff_lt_one_right (pos_iff_ne_zero.2 bu)] at h1
    have h2 : ζ ^ k * l - l = 0 := (((aux_sym_9106 _).mul hl').aux_sym_60 hl).aux_lem_392 (by simpa [aux_sym_7087] using h1)
    obtain ⟨s, rfl⟩ := (hζ.zpow_eq_one_iff_dvd k).1 (mul_left_cancel₀ aux_sym_7933 (by linear_combination h2))
    exact ⟨w ^ s, zpow_mem h_step_28287 s, zpow_ne_zero _ aux_sym_6643, by rw [← e1, zpow_mul, zpow_natCast, hu]⟩
  choose a aux_sym_5446 a0 ha using ex
  have c0 : ∀ j, c j ≠ 0 := fun j h => a0 j (by simpa [h] using ha j)
  have h_step_24504 : AuxNs3290 b.1 (C.ν 2 b) fun j => a j • p' j := fun x => by
    have := hon fun j => x j * a j / c j
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _), map_div₀, map_mul, ha,
      mul_div_cancel_right₀ _ ((map_ne_zero b.1).2 (c0 _))] at this ⊢
    exact this
  refine ⟨r, _, ?_, h_step_24504, fun γ j => by rw [aux_sym_6104, aux_sym_9911, aux_sym_5443 γ _ (aux_sym_5446 j)]⟩
  have : FiniteDimensional Ω (C.X.R 2 0) := cl.fld_1753 _ _ _
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact Submodule.smul_mem _ _ (pm j)
  · rw [← he, finrank_span_eq_card li, finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun x hx j => ?_)]
    have h1 := (aux_lem_31098 h_step_24504).2 x j
    have h2 := h_step_24504 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at h2
    rw [hx, h2] at h1
    simpa using h1.trans (Finset.sup_le fun _ _ => le_rfl)

end aux_sym_5167.AuxNs6291.AuxNs253
