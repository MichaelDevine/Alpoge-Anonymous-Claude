import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.IntermediateFieldPolyNs3

open IntermediateField Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem aux_eq_lem_847 (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) {σ : Ω → Ω} {j j' : F ≃+* F}
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c))
    (hj' : ∀ c, j' (algebraMap Ω F c) = algebraMap Ω F (σ c)) : j = j' := by
  have h := hA (AlgEquiv.ofRingEquiv (f := j.trans j'.symm) fun c => by
    rw [RingEquiv.trans_apply, hj, RingEquiv.symm_apply_eq, hj'])
  ext f
  have hf := DFunLike.congr_fun h f
  simp only [AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.one_apply] at hf
  exact (RingEquiv.symm_apply_eq _).mp hf

variable (F) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (N : AuxNs345 L t)

def aux_sym_2086 (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, aux_sym_57 F γ) (γ : Ω ≃ₐ[N.1] Ω) : F ≃+* F := (hL γ).choose

theorem alg_hom_eq_lem_410 (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, aux_sym_57 F γ) (γ : Ω ≃ₐ[N.1] Ω) (c : Ω) :
    aux_sym_2086 F N hL γ (algebraMap Ω F c) = algebraMap Ω F (γ c) :=
  (hL γ).choose_spec c

def ringHomAlgHomDef_3 (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, aux_sym_57 F γ) :
    (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F) where
  toFun := aux_sym_2086 F N hL
  map_one' := aux_eq_lem_847 hA (alg_hom_eq_lem_410 F N hL 1) fun c => rfl
  map_mul' γ δ := aux_eq_lem_847 hA (alg_hom_eq_lem_410 F N hL (γ * δ)) fun c => by
    show aux_sym_2086 F N hL γ (aux_sym_2086 F N hL δ _) = _
    rw [alg_hom_eq_lem_410, alg_hom_eq_lem_410]
    rfl

variable {F N}
variable (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, aux_sym_57 F γ)

theorem eq_of_alg_hom_lem_92 (γ δ : Ω ≃ₐ[N.1] Ω) (y : F) :
    ringHomAlgHomDef_3 F N hA hL γ (ringHomAlgHomDef_3 F N hA hL δ y) = ringHomAlgHomDef_3 F N hA hL (γ * δ) y := by
  rw [map_mul]
  rfl

theorem eq_of_alg_hom_lem_153 (γ : Ω ≃ₐ[N.1] Ω) (y : F) :
    ringHomAlgHomDef_3 F N hA hL γ⁻¹ (ringHomAlgHomDef_3 F N hA hL γ y) = y := by
  rw [eq_of_alg_hom_lem_92, inv_mul_cancel, map_one]
  rfl

theorem aux_lem_19996 [AuxNs699 Ω F] (hB : AuxNs311 L t) (hD : auxDef_6647) (f : F) :
    ∃ N' : AuxNs345 L t, ∀ γ : Ω ≃ₐ[N.1] Ω, (∀ a ∈ N'.1, γ a = a) → ringHomAlgHomDef_3 F N hA hL γ f = f := by
  obtain ⟨s, hs⟩ := hD Ω F f
  have := hB.alg
  refine ⟨⟨adjoin L⟮t⟯ (s : Set Ω), finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩, fun γ hγ => ?_⟩
  obtain ⟨j, hj, aux_sym_4852⟩ := hs γ.toRingEquiv fun c hc => hγ c (subset_adjoin _ _ hc)
  have he : ringHomAlgHomDef_3 F N hA hL γ = j := aux_eq_lem_847 hA (σ := γ) (alg_hom_eq_lem_410 F N hL γ) fun c => hj c
  rw [he, aux_sym_4852]

def auxDef_5405 (N' : AuxNs345 L t) (γ : Ω ≃ₐ[N.1] Ω) : N'.1 →ₐ[L⟮t⟯] Ω :=
  ((γ.restrictScalars L⟮t⟯ : Ω ≃ₐ[L⟮t⟯] Ω) : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val

theorem aux_lem_21316 [AuxNs699 Ω F] (hB : AuxNs311 L t) (hD : auxDef_6647) (x : F) :
    (Set.range fun γ : Ω ≃ₐ[N.1] Ω => ringHomAlgHomDef_3 F N hA hL γ x).Finite := by
  obtain ⟨N', hN'⟩ := aux_lem_19996 hA hL hB hD x
  have := N'.2
  have key : ∀ γ δ, auxDef_5405 N' γ = auxDef_5405 N' δ →
      ringHomAlgHomDef_3 F N hA hL γ x = ringHomAlgHomDef_3 F N hA hL δ x := by
    intro γ δ h
    have h1 : ∀ a ∈ N'.1, (δ⁻¹ * γ) a = a := by
      intro a ha
      have h_step_54570 : γ a = δ a := DFunLike.congr_fun h ⟨a, ha⟩
      show δ.symm (γ a) = a
      rw [h_step_54570, AlgEquiv.symm_apply_apply]
    have e : γ = δ * (δ⁻¹ * γ) := (mul_inv_cancel_left δ γ).symm
    rw [e, ← eq_of_alg_hom_lem_92, hN' _ h1]
  let φ : (N'.1 →ₐ[L⟮t⟯] Ω) → F := fun ψ =>
    ringHomAlgHomDef_3 F N hA hL (Classical.epsilon fun γ => auxDef_5405 N' γ = ψ) x
  refine (Set.finite_range φ).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨auxDef_5405 N' γ, key _ _ (Classical.epsilon_spec (p := fun δ => auxDef_5405 N' δ = auxDef_5405 N' γ) ⟨γ, rfl⟩)⟩

theorem alg_hom_ne_lem_12 [AuxNs699 Ω F] (hB : AuxNs311 L t) (hD : auxDef_6647) :
    ∃ y : F, (∀ c : Ω, y ≠ algebraMap Ω F c) ∧ ∀ γ, ringHomAlgHomDef_3 F N hA hL γ y = y := by
  obtain ⟨x, hx, -⟩ := AuxNs699.aux_sym_1031 (k := Ω) (F := F)
  set O := (aux_lem_21316 hA hL hB hD x).toFinset with hO
  have hmem : ∀ y, y ∈ O ↔ ∃ γ, ringHomAlgHomDef_3 F N hA hL γ x = y := fun y => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  set P : F[X] := ∏ y ∈ O, (X - C y) with hP
  have h_step_16576 : P.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have aux_sym_5102 : P.eval x = 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_eq_zero ((hmem x).2 ⟨1, by rw [map_one]; rfl⟩) ?_
    rw [eval_sub, eval_X, eval_C, sub_self]
  have hfix : ∀ γ n, ringHomAlgHomDef_3 F N hA hL γ (P.coeff n) = P.coeff n := by
    intro γ n
    have aux_sym_5060 : P.map (ringHomAlgHomDef_3 F N hA hL γ).toRingHom = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      refine Finset.prod_nbij' (ringHomAlgHomDef_3 F N hA hL γ) (ringHomAlgHomDef_3 F N hA hL γ⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ * δ, (eq_of_alg_hom_lem_92 hA hL γ δ x).symm⟩
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ⁻¹ * δ, (eq_of_alg_hom_lem_92 hA hL γ⁻¹ δ x).symm⟩
      · intro y _
        exact eq_of_alg_hom_lem_153 hA hL γ y
      · intro y _
        have hi := eq_of_alg_hom_lem_153 hA hL γ⁻¹ y
        rwa [inv_inv] at hi
      · intro y _
        rfl
    have hc := congrArg (fun p : F[X] => p.coeff n) aux_sym_5060
    rw [coeff_map] at hc
    exact hc
  by_cases hc : ∀ n, P.coeff n ∈ Set.range (algebraMap Ω F)
  · exfalso
    obtain ⟨Q, hQ, -, h_step_30683⟩ :=
      lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap Ω F) P).2 hc) h_step_16576
    apply hx
    refine ⟨Q, h_step_30683.ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hQ, aux_sym_5102]
  · simp only [not_forall] at hc
    obtain ⟨n, hn⟩ := hc
    exact ⟨P.coeff n, fun c h => hn ⟨c, h.symm⟩, fun γ => hfix γ n⟩

end IntermediateFieldPolyNs3

open IntermediateFieldPolyNs3 in
theorem aux_lem_1171 : auxDef_11531 := by
  intro aux_sym_7773 hD L Ω F _ _ _ _ _ _ t hB N hA hL
  obtain ⟨y, hy, hfix⟩ := alg_hom_ne_lem_12 hA hL hB hD
  obtain ⟨D, hD1⟩ := aux_sym_7773.aux_sym_4124 Ω F y hy
  exact ⟨⟨N, ⟨y, D, hD1⟩, ringHomAlgHomDef_3 F N hA hL, alg_hom_eq_lem_410 F N hL, hfix, aux_lem_19996 hA hL hB hD⟩, rfl⟩

end aux_sym_5167.AuxNs6291.AuxNs4657
