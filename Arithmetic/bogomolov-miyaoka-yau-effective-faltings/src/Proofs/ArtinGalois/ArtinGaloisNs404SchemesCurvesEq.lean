import Proofs.PolynomialRings.ArtinGaloisNs2148Flat

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs404

open IntermediateField Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem schemes_curves_eq_of_ideal_scheme_lem_46 (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) {σ : Ω → Ω} {j j' : F ≃+* F}
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c))
    (hj' : ∀ c, j' (algebraMap Ω F c) = algebraMap Ω F (σ c)) : j = j' := by
  have h := hA (AlgEquiv.ofRingEquiv (f := j.trans j'.symm) fun c => by
    rw [RingEquiv.trans_apply, hj, RingEquiv.symm_apply_eq, hj'])
  ext f
  have hf := DFunLike.congr_fun h f
  simp only [AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.one_apply] at hf
  exact (RingEquiv.symm_apply_eq _).mp hf

variable (F) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (N : CoreArithmeticNs172 L t)

def artin_galois_eq_lem_1790 (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, ConvexMeasureNs16 F γ) (γ : Ω ≃ₐ[N.1] Ω) : F ≃+* F := (hL γ).choose

theorem artin_galois_eq_lem_10312 (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, ConvexMeasureNs16 F γ) (γ : Ω ≃ₐ[N.1] Ω) (c : Ω) :
    artin_galois_eq_lem_1790 F N hL γ (algebraMap Ω F c) = algebraMap Ω F (γ c) :=
  (hL γ).choose_spec c

def artinGaloisDef_86 (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, ConvexMeasureNs16 F γ) :
    (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F) where
  toFun := artin_galois_eq_lem_1790 F N hL
  map_one' := schemes_curves_eq_of_ideal_scheme_lem_46 hA (artin_galois_eq_lem_10312 F N hL 1) fun c => rfl
  map_mul' γ δ := schemes_curves_eq_of_ideal_scheme_lem_46 hA (artin_galois_eq_lem_10312 F N hL (γ * δ)) fun c => by
    show artin_galois_eq_lem_1790 F N hL γ (artin_galois_eq_lem_1790 F N hL δ _) = _
    rw [artin_galois_eq_lem_10312, artin_galois_eq_lem_10312]
    rfl

variable {F N}
variable (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, ConvexMeasureNs16 F γ)

theorem artin_galois_eq_lem_3338 (γ δ : Ω ≃ₐ[N.1] Ω) (y : F) :
    artinGaloisDef_86 F N hA hL γ (artinGaloisDef_86 F N hA hL δ y) = artinGaloisDef_86 F N hA hL (γ * δ) y := by
  rw [map_mul]
  rfl

theorem artin_galois_eq_lem_4980 (γ : Ω ≃ₐ[N.1] Ω) (y : F) :
    artinGaloisDef_86 F N hA hL γ⁻¹ (artinGaloisDef_86 F N hA hL γ y) = y := by
  rw [artin_galois_eq_lem_3338, inv_mul_cancel, map_one]
  rfl

theorem cont_prop_lem_58 [MatrixLinearNs232 Ω F] (hB : CoreArithmeticValuesNs L t) (hD : IsTendstoExistsPred6) (f : F) :
    ∃ N' : CoreArithmeticNs172 L t, ∀ γ : Ω ≃ₐ[N.1] Ω, (∀ a ∈ N'.1, γ a = a) → artinGaloisDef_86 F N hA hL γ f = f := by
  obtain ⟨s, hs⟩ := hD Ω F f
  have := hB.alg
  refine ⟨⟨adjoin L⟮t⟯ (s : Set Ω), finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩, fun γ hγ => ?_⟩
  obtain ⟨j, hj, core_arithmetic_lt_lem_364⟩ := hs γ.toRingEquiv fun c hc => hγ c (subset_adjoin _ _ hc)
  have he : artinGaloisDef_86 F N hA hL γ = j := schemes_curves_eq_of_ideal_scheme_lem_46 hA (σ := γ) (artin_galois_eq_lem_10312 F N hL γ) fun c => hj c
  rw [he, core_arithmetic_lt_lem_364]

def artinGaloisDef_630 (N' : CoreArithmeticNs172 L t) (γ : Ω ≃ₐ[N.1] Ω) : N'.1 →ₐ[L⟮t⟯] Ω :=
  ((γ.restrictScalars L⟮t⟯ : Ω ≃ₐ[L⟮t⟯] Ω) : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val

theorem core_arithmetic_eq_lem_16470 [MatrixLinearNs232 Ω F] (hB : CoreArithmeticValuesNs L t) (hD : IsTendstoExistsPred6) (x : F) :
    (Set.range fun γ : Ω ≃ₐ[N.1] Ω => artinGaloisDef_86 F N hA hL γ x).Finite := by
  obtain ⟨N', hN'⟩ := cont_prop_lem_58 hA hL hB hD x
  have := N'.2
  have key : ∀ γ δ, artinGaloisDef_630 N' γ = artinGaloisDef_630 N' δ →
      artinGaloisDef_86 F N hA hL γ x = artinGaloisDef_86 F N hA hL δ x := by
    intro γ δ h
    have h1 : ∀ a ∈ N'.1, (δ⁻¹ * γ) a = a := by
      intro a ha
      have h_step_hyp_61664 : γ a = δ a := DFunLike.congr_fun h ⟨a, ha⟩
      show δ.symm (γ a) = a
      rw [h_step_hyp_61664, AlgEquiv.symm_apply_apply]
    have e : γ = δ * (δ⁻¹ * γ) := (mul_inv_cancel_left δ γ).symm
    rw [e, ← artin_galois_eq_lem_3338, hN' _ h1]
  let φ : (N'.1 →ₐ[L⟮t⟯] Ω) → F := fun ψ =>
    artinGaloisDef_86 F N hA hL (Classical.epsilon fun γ => artinGaloisDef_630 N' γ = ψ) x
  refine (Set.finite_range φ).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨artinGaloisDef_630 N' γ, key _ _ (Classical.epsilon_spec (p := fun δ => artinGaloisDef_630 N' δ = artinGaloisDef_630 N' γ) ⟨γ, rfl⟩)⟩

theorem artin_galois_ne_lem_138 [MatrixLinearNs232 Ω F] (hB : CoreArithmeticValuesNs L t) (hD : IsTendstoExistsPred6) :
    ∃ y : F, (∀ c : Ω, y ≠ algebraMap Ω F c) ∧ ∀ γ, artinGaloisDef_86 F N hA hL γ y = y := by
  obtain ⟨x, hx, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := Ω) (F := F)
  set O := (core_arithmetic_eq_lem_16470 hA hL hB hD x).toFinset with hO
  have hmem : ∀ y, y ∈ O ↔ ∃ γ, artinGaloisDef_86 F N hA hL γ x = y := fun y => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  set P : F[X] := ∏ y ∈ O, (X - C y) with hP
  have h_step_hyp_18768 : P.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : P.eval x = 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_eq_zero ((hmem x).2 ⟨1, by rw [map_one]; rfl⟩) ?_
    rw [eval_sub, eval_X, eval_C, sub_self]
  have hfix : ∀ γ n, artinGaloisDef_86 F N hA hL γ (P.coeff n) = P.coeff n := by
    intro γ n
    have mvpoly_poly_coeff_eq_lem_106 : P.map (artinGaloisDef_86 F N hA hL γ).toRingHom = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      refine Finset.prod_nbij' (artinGaloisDef_86 F N hA hL γ) (artinGaloisDef_86 F N hA hL γ⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ * δ, (artin_galois_eq_lem_3338 hA hL γ δ x).symm⟩
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ⁻¹ * δ, (artin_galois_eq_lem_3338 hA hL γ⁻¹ δ x).symm⟩
      · intro y _
        exact artin_galois_eq_lem_4980 hA hL γ y
      · intro y _
        have hi := artin_galois_eq_lem_4980 hA hL γ⁻¹ y
        rwa [inv_inv] at hi
      · intro y _
        rfl
    have hc := congrArg (fun p : F[X] => p.coeff n) mvpoly_poly_coeff_eq_lem_106
    rw [coeff_map] at hc
    exact hc
  by_cases hc : ∀ n, P.coeff n ∈ Set.range (algebraMap Ω F)
  · exfalso
    obtain ⟨Q, hQ, -, h_eq_hyp_5318⟩ :=
      lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap Ω F) P).2 hc) h_step_hyp_18768
    apply hx
    refine ⟨Q, h_eq_hyp_5318.ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hQ, witt_subspace_prop_of_mvpoly_poly_lem_138]
  · simp only [not_forall] at hc
    obtain ⟨n, hn⟩ := hc
    exact ⟨P.coeff n, fun c h => hn ⟨c, h.symm⟩, fun γ => hfix γ n⟩

end ArtinGaloisNs404

open ArtinGaloisNs404 in
theorem core_arithmetic_eq_lem_776 : IsPolynomialRingsEqPred1366 := by
  intro val_fld_4704 hD L Ω F _ _ _ _ _ _ t hB N hA hL
  obtain ⟨y, hy, hfix⟩ := artin_galois_ne_lem_138 hA hL hB hD
  obtain ⟨D, hD1⟩ := val_fld_4704.val_fld_2444 Ω F y hy
  exact ⟨⟨N, ⟨y, D, hD1⟩, artinGaloisDef_86 F N hA hL, artin_galois_eq_lem_10312 F N hL, hfix, cont_prop_lem_58 hA hL hB hD⟩, rfl⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
