module

public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs288.AuxNs4518

open MvPolynomial

namespace AuxNs4241

theorem aux_eq_lem_10329 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (f : aux_sym_3199) (z : ℚ × ℚ) : ev (σ f) z = ev f (aux_sym_3472 σ z) := by
  have h : (aeval ![z.1, z.2]).comp (σ : aux_sym_3199 →ₐ[ℚ] aux_sym_3199) =
      aeval ![ev (σ (X 0)) z, ev (σ (X 1)) z] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ev]
  have := congrArg (fun φ : aux_sym_3199 →ₐ[ℚ] ℚ => φ f) h
  simpa [ev, aux_sym_3472] using this

theorem eq_of_alg_hom_lem_223 (σ τ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (z : ℚ × ℚ) :
    aux_sym_3472 (σ.trans τ) z = aux_sym_3472 σ (aux_sym_3472 τ z) := by
  change (ev (τ (σ (X 0))) z, ev (τ (σ (X 1))) z) =
    (ev (σ (X 0)) (aux_sym_3472 τ z), ev (σ (X 1)) (aux_sym_3472 τ z))
  rw [aux_eq_lem_10329 τ (σ (X 0)) z, aux_eq_lem_10329 τ (σ (X 1)) z]

theorem eq_of_alg_hom_lem_163 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (z : ℚ × ℚ) : aux_sym_3472 σ.symm (aux_sym_3472 σ z) = z := by
  change (ev (σ.symm (X 0)) (aux_sym_3472 σ z), ev (σ.symm (X 1)) (aux_sym_3472 σ z)) = z
  rw [← aux_eq_lem_10329, ← aux_eq_lem_10329]
  simp [ev]

theorem eq_of_alg_hom_lem_118 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (z : ℚ × ℚ) : aux_sym_3472 σ (aux_sym_3472 σ.symm z) = z := by
  simpa using eq_of_alg_hom_lem_163 σ.symm z

theorem aux_lem_390 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (c : ℚ) : σ (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact σ.commutes c

theorem eq_zero_of_alg_hom_lem (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (h0 : aux_sym_3472 σ 0 = 0) (i : Fin 2) :
    constantCoeff (σ (X i)) = 0 := by
  have hz : (![(0 : ℚ), 0] : Fin 2 → ℚ) = 0 := by
    funext j
    fin_cases j <;> rfl
  fin_cases i
  · have := congrArg Prod.fst h0
    simpa [aux_sym_3472, ev, hz, eval_zero] using this
  · have := congrArg Prod.snd h0
    simpa [aux_sym_3472, ev, hz, eval_zero] using this

theorem aux_lt_lem_189 (p : aux_sym_3199) (hp : constantCoeff p = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 →
      ∃ w : ℤ, M ∣ w ∧ ev p ((z.1 : ℚ), (z.2 : ℚ)) = w := by
  set D : ℤ := ∏ m ∈ p.support, ((p.coeff m).den : ℤ)
  have hD0 : 0 < D := Finset.prod_pos fun m _ => by exact_mod_cast (p.coeff m).pos
  refine ⟨M * D, mul_pos hM hD0, fun z h1 h2 => ?_⟩
  set aux_sym_529 : Fin 2 → ℤ := ![z.1, z.2]
  have aux_sym_6080 : ∀ i, M * D ∣ aux_sym_529 i := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
  set Z : (Fin 2 →₀ ℕ) → ℤ := fun m => ∏ i, aux_sym_529 i ^ m i
  have hc0 : p.coeff 0 = 0 := by
    rw [← hp, constantCoeff_eq]
  have aux_sym_5944 : ∀ m ∈ p.support, ((p.coeff m).den : ℤ) * M ∣ Z m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.mp hm) hc0
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by simpa using Finsupp.ne_iff.mp hm0
    have hden : ((p.coeff m).den : ℤ) * M ∣ M * D := by
      rw [mul_comm]
      exact mul_dvd_mul_left M (Finset.dvd_prod_of_mem _ hm)
    exact hden.trans ((aux_sym_6080 i).trans ((dvd_pow_self (aux_sym_529 i) hi).trans
      (Finset.dvd_prod_of_mem (fun j => aux_sym_529 j ^ m j) (Finset.mem_univ i))))
  refine ⟨∑ m ∈ p.support, (p.coeff m).num * (Z m / (p.coeff m).den),
    Finset.dvd_sum fun m hm => ?_, ?_⟩
  · exact Dvd.dvd.mul_left (Int.dvd_div_of_mul_dvd (aux_sym_5944 m hm)) _
  · have hcast : ![(z.1 : ℚ), (z.2 : ℚ)] = fun i => (aux_sym_529 i : ℚ) := by
      funext i
      fin_cases i <;> simp [aux_sym_529]
    rw [ev, hcast, eval_eq', Int.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Int.cast_mul, Int.cast_div ((dvd_mul_right _ _).trans (aux_sym_5944 m hm))
      (by exact_mod_cast (p.coeff m).den_nz)]
    simp only [Z, Int.cast_prod, Int.cast_pow]
    conv_lhs => rw [← Rat.num_div_den (p.coeff m)]
    push_cast
    ring

theorem aux_decl_422 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (h0 : aux_sym_3472 σ 0 = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
      aux_sym_3472 σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ)) := by
  obtain ⟨A, hA, hA'⟩ := aux_lt_lem_189 (σ (X 0)) (eq_zero_of_alg_hom_lem σ h0 0) M hM
  obtain ⟨B, hB, hB'⟩ := aux_lt_lem_189 (σ (X 1)) (eq_zero_of_alg_hom_lem σ h0 1) M hM
  refine ⟨A * B, mul_pos hA hB, fun z h1 h2 => ?_⟩
  obtain ⟨a, ha, aux_sym_10896⟩ := hA' z ((dvd_mul_right A B).trans h1) ((dvd_mul_right A B).trans h2)
  obtain ⟨b, hb, aux_sym_8738⟩ := hB' z ((dvd_mul_left B A).trans h1) ((dvd_mul_left B A).trans h2)
  exact ⟨(a, b), ha, hb, Prod.ext aux_sym_10896 aux_sym_8738⟩

theorem of_alg_hom_lem_46 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (h0 : aux_sym_3472 σ 0 = 0) (f : aux_sym_3199) (S : Set (ℚ × ℚ))
    (h : AuxNs1162 f S) : AuxNs1162 (σ f) (aux_sym_3472 σ ⁻¹' S) := by
  obtain ⟨M, b, hM, hb⟩ := h
  obtain ⟨M', hM', hL⟩ := aux_decl_422 σ h0 M hM
  refine ⟨M', b, hM', fun z hz h1 h2 => ?_⟩
  obtain ⟨w, hw1, aux_sym_5848, hw⟩ := hL z h1 h2
  have h_step_53232 : ((w.1 : ℚ), (w.2 : ℚ)) ∈ S := by
    rw [← hw]
    exact hz
  calc b ≤ val f w := hb w h_step_53232 hw1 aux_sym_5848
    _ = val (σ f) z := by rw [val, val, aux_eq_lem_10329, hw]

theorem of_alg_hom_lem_40 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (f : aux_sym_3199) (h : AuxNs397 (σ f)) : AuxNs397 f := by
  have hf : f = σ.symm (σ f) := (σ.symm_apply_apply f).symm
  rcases h with ⟨P, Q, hP, h⟩ | ⟨u, v, Δ, c, e, hΔ, h⟩
  · refine Or.inl ⟨P, σ.symm Q, hP, ?_⟩
    conv_lhs => rw [hf]
    rw [h, Polynomial.aeval_algHom_apply]
  · refine Or.inr ⟨σ.symm u, σ.symm v, Δ, c, e, hΔ, ?_⟩
    conv_lhs => rw [hf]
    rw [h]
    simp [aux_lem_390]

theorem of_alg_hom_lem_34 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (h0 : aux_sym_3472 σ 0 = 0) (f : aux_sym_3199) (h : polyAlgHomAevalDef_5 (σ f)) :
    polyAlgHomAevalDef_5 f := by
  obtain ⟨τ, c, b, g, hτ, h⟩ := h
  refine ⟨σ.trans τ, c, b, g, ?_, ?_⟩
  · rw [eq_of_alg_hom_lem_223, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact h

theorem aux_lem_17010 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (h0 : aux_sym_3472 σ 0 = 0) (f : aux_sym_3199) (S : Set (ℚ × ℚ))
    (h : auxDef_12235 (σ f) (aux_sym_3472 σ ⁻¹' S)) : auxDef_12235 f S := by
  obtain ⟨τ, c₀, hτ, aux_sym_8921, hS⟩ := h
  refine ⟨σ.trans τ, c₀, ?_, ?_, fun c hc => ?_⟩
  · rw [eq_of_alg_hom_lem_223, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact aux_sym_8921
  · obtain ⟨t₀, ht⟩ := hS c hc
    exact ⟨t₀, fun t h_step_36891 => by
      rw [eq_of_alg_hom_lem_223]
      exact ht t h_step_36891⟩

theorem of_alg_hom_lem_133 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (h0 : aux_sym_3472 σ 0 = 0) (f : aux_sym_3199) (S : Set (ℚ × ℚ))
    (h : AuxNs5216 (σ f) (aux_sym_3472 σ ⁻¹' S)) : AuxNs5216 f S := by
  rcases h with h | h | ⟨hq, hb⟩
  · exact Or.inl (aux_lem_17010 σ h0 f S h)
  · exact Or.inr (Or.inl (of_alg_hom_lem_40 σ f h))
  · exact Or.inr (Or.inr ⟨of_alg_hom_lem_34 σ h0 f hq, fun hB => hb (of_alg_hom_lem_46 σ h0 f S hB)⟩)

theorem of_alg_hom_lem_172 (σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199) (f : aux_sym_3199) (S : Set (ℚ × ℚ))
    (hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, aux_sym_3472 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (h : auxDef_10555 (σ f) S) : auxDef_10555 f (aux_sym_3472 σ '' S) := by
  obtain ⟨H, δ, C, hH, hδ, hC⟩ := h
  choose g hg using hint
  have hinv : ∀ z : ℤ × ℤ,
      (((g z).1 : ℚ), ((g z).2 : ℚ)) = aux_sym_3472 σ.symm ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    rw [← hg z, eq_of_alg_hom_lem_163]
  have hinj : Function.Injective g := by
    intro z z' e
    have := hg z
    rw [e, hg z'] at this
    exact Prod.ext (by simpa using (congrArg Prod.fst this).symm)
      (by simpa using (congrArg Prod.snd this).symm)
  have h_step_47210 : σ.symm H ≠ 0 := fun e => hH (by simpa using congrArg σ e)
  refine ⟨σ.symm H, δ, C, h_step_47210, hδ, fun N hN T hT => ?_⟩
  rw [← Finset.card_image_of_injective T hinj]
  refine hC N hN _ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨s, hs, hs'⟩, h_step_44395, h_step_46842⟩ := hT z hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, ← hs', eq_of_alg_hom_lem_163]
    exact hs
  · rw [val, hinv, ← aux_eq_lem_10329]
    exact h_step_44395
  · rw [val, aux_eq_lem_10329, hg z]
    exact h_step_46842

end AuxNs4241

theorem aux_sym_166 : auxDef_181 := by
  intro σ f S h0
  exact ⟨AuxNs4241.aux_eq_lem_10329 σ f,
    Function.bijective_iff_has_inverse.mpr
      ⟨aux_sym_3472 σ.symm, AuxNs4241.eq_of_alg_hom_lem_163 σ, AuxNs4241.eq_of_alg_hom_lem_118 σ⟩,
    AuxNs4241.aux_decl_422 σ h0, AuxNs4241.of_alg_hom_lem_40 σ f, AuxNs4241.of_alg_hom_lem_34 σ h0 f,
    AuxNs4241.of_alg_hom_lem_133 σ h0 f S, AuxNs4241.of_alg_hom_lem_172 σ f S⟩

end aux_sym_5167.AuxNs288.AuxNs4518
