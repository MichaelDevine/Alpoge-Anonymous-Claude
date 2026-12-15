import Proofs.PolynomialRings.CPolynomialRingsEq
set_option autoImplicit false

namespace ProjectiveVarieties.C
open MvPolynomial NumberField SmoothHypersurfaces ProjectiveVarieties.E ProjectiveVarieties.B

theorem PolynomialRingsNs38.ArtinGaloisStruct2 {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ y : Fin n → R, IsTranscendenceBasis k y := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans h)
  exact ⟨_, hs.comp_equiv e.symm⟩

theorem PolynomialRingsNs38.up {N n c c' : ℕ} {B B' : ℝ} {K : Type} [Field K] [NumberField K] {I : Ideal (CombinatoricsGraphNs8 N K)} (l : c ≤ c') (l' : B ≤ B') :
    LogHeightFinrankCoeffStruct n c B I → LogHeightFinrankCoeffStruct n c' B' I := fun ⟨L, R, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => (h α).trans l'⟩

theorem PolynomialRingsNs38.polynomial_rings_eq_lem_5510 (o : PolynomialRingsStruct340) {N : ℕ} {K L J : Type} [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → CombinatoricsGraphNs8 N K) :
    IsAbsExistsPred10 ((IsAbsExistsPred10 (gen G)).map (map φ)) = IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G)) := by
  let _ := φ.toAlgebra
  rw [((o.gen N K J G).2.2.2 L φ).1]
  exact (congrArg IsAbsExistsPred10 (o.field N K L (gen G)).2.1.symm).trans (o.sat N L _).2.1

theorem computable_eq_lem_68 : PolynomialRingsStruct340 → IsAbelianHeightsLePred102 → IsPrimeIffPred8 → AbelianHeightsStruct90 → IsLogHeightDiscrFinrankExistsPred20 → IsLogHeightFinrankLePred6 → IsAbelianHeightsExistsPred66 → PolynomialRingsNs1106 IsAbelianHeightsExistsPred282 → IsDiscrFinrankLogLePred4 := by
  rintro o ⟨cm, pm, hm⟩ ir matrix_linear_le_lem_368 ⟨E, pE, ch, absDef_232, hh⟩ ⟨IsCoreArithmeticLtPred24, pb, hb⟩ ⟨r1, ce, combinatorics_graph_eq_lem_5482, r2⟩ polynomial_rings_eq_lem_4466
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.val_fld_2690 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := polynomial_rings_eq_lem_4466 (fun σ k => E (σ + k + k))
    (pE.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) Primrec.snd).to_comp)
  obtain ⟨g, logSuppCoeffDef, coreArithmeticDef_2634, matrixLinearDef_900⟩ := o.val_fld_3220 ch absDef_232
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, combinatorics_graph_eq_lem_5482.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => IsCoreArithmeticLtPred24 (s₂ σ) * (g (s₂ σ) + 1), ((o.val_fld_2690 _ _).2 (pb.comp p2) (ad (logSuppCoeffDef.comp p2) (.const 1))).2.1, ?_⟩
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
  obtain ⟨τ, rfl, matrix_linear_eq_lem_12938⟩ := (matrix_linear_le_lem_368 _ K ℂ φ _ k p y τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := hh (s₁ σ + k + k) k _ p M K y τ (by omega) M0 matrix_linear_eq_lem_12938 polynomial_rings_eq_lem_7340
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine PolynomialRingsNs38.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((matrixLinearDef_900 (s₁ σ + k + k)).trans (coreArithmeticDef_2634 (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))

end ProjectiveVarieties.C
