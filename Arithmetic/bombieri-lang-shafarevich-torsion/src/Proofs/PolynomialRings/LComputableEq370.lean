import Proofs.ArtinGalois.LLogHeightFinrank
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C ProjectiveVarieties.K.GeneralPosition

namespace ProjectiveVarieties.L

theorem computable_eq_lem_370 : PolynomialRingsStruct340 → IsAbelianHeightsLePred102 → IsPrimeIffPred8 → IsLogHeightDiscrFinrankExistsPred8 → IsLogHeightFinrankLePred10 → IsAbelianHeightsExistsPred66 → PolynomialRingsNs1106 ArtinGaloisNs42 → IsPrimeSpectrumDiscrFinrankLePred := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, absDef_232, hh⟩ ⟨IsCoreArithmeticLtPred24, pb, hb⟩ ⟨r1, ce, combinatorics_graph_eq_lem_5482, r2⟩ polynomial_rings_eq_lem_4466
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.val_fld_2690 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := polynomial_rings_eq_lem_4466 (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, combinatorics_graph_eq_lem_5482.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => IsCoreArithmeticLtPred24 (s₂ σ) + ch (s₂ σ), ad (pb.comp p2) (absDef_232.comp p2), ?_⟩
  intro σ N n d s M K _ _ G hσ M0 mvpolyPolyDef_182 gt go
  have nN := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K _).2 ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K _).1 d 0 0 mvpolyPolyDef_182).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, polynomial_rings_eq_lem_7340⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have tensor_liouville_eq_lem_788 := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [artinGaloisDef_934, Set.image_insert_eq, map_zero, ← Set.range_comp] at tensor_liouville_eq_lem_788
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have prop_fld_1252 := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 mvpolyPolyDef_182
  rw [PolynomialRingsNs38.polynomial_rings_eq_lem_5510 o] at prop_fld_1252
  have pr : (IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := mvpolyPolyDef_182.integral ℂ φ
    rwa [← PolynomialRingsNs38.polynomial_rings_eq_lem_5510 o, ← show P = IsAbsExistsPred10 _ from Ideal.ext b]
  have ga : IsDerivSumExistsPred2 n d (cm σ) e (complexAnalyticDef_134 φ G) := by
    obtain ⟨linear_recurrence_eq_lem_96, R, _, _, x, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := gt
    obtain ⟨⟨R', _, _, j, matrix_det_prod_eq_lem_42⟩, up⟩ := (o.val_fld_4734 N d K R _ G x linear_recurrence_eq_lem_96.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j coreArithmeticDef_2204 matrix_det_prod_eq_lem_42
    obtain ⟨z, hz⟩ := PolynomialRingsNs38.ArtinGaloisStruct2 (matrix_det_prod_eq_lem_42.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.val_fld_4424 ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.val_fld_4734 N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) prop_fld_1252 (b.2 artin_galois_eq_lem_10278) e fun l => ?_
    obtain ⟨q, -, u⟩ := tensor_liouville_eq_lem_788.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, abs_exists_lem_148, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), complexAnalyticDef_134 φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.polynomial_rings_iff_of_mvpoly_poly_lem_10 N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga tensor_liouville_eq_lem_788
  obtain ⟨τ, rfl, matrix_linear_eq_lem_12938⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  exact PolynomialRingsNs38.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (le_of_eq (by rw [pow_add, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ _ (by omega) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast r1)) l1)
      gt c2 (hh (s₂ σ) k p M _ K y τ (by omega) lp M0 matrix_linear_eq_lem_12938 polynomial_rings_eq_lem_7340))

end ProjectiveVarieties.L
