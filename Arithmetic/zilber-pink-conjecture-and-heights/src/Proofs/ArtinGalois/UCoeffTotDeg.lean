import Proofs.PolynomialRings.ULe234

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField

theorem coeff_tot_deg_le_of_abs_lem (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) : IsMvpolyPolyExistsPred210 := by
  intro D C ζ z c₀
  have B := (C.base 3 three_pos dvd_rfl).1.model
  let φ : MvPolynomial (Option (Fin (C.r 3))) ℤ →+* MvPolynomial (Fin (C.r 3)) ℂ :=
    (aeval fun o => o.elim (MvPolynomial.C ζ) MvPolynomial.X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (Fin (C.r 3)) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (Fin (C.r 3)) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ D.X | C.θ 3 τ c₀ ≠ 0}, RingHom.ker ((eval (linear_recurrence_le_lem (C.θ 3) c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ D.X, C.θ 3 τ c₀ ≠ 0 → eval (linear_recurrence_le_lem (C.θ 3) c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun x off => ⟨fun hx => ?_, by rintro ⟨τ, a, b, rfl⟩ f c; exact (hE f).1 (Ideal.subset_span c) τ a b⟩⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ D.X, C.θ 3 τ c₀ ≠ 0 → eval (linear_recurrence_le_lem (C.θ 3) c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have coreArithmeticDef_942 : ∀ c, MvPolynomial.X c ∈ φ.range := fun c => ⟨MvPolynomial.X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, MvPolynomial.C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap MvPolynomial.C)).2
    (Set.singleton_subset_iff.2 ⟨MvPolynomial.X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (coreArithmeticDef_942 c₀) (one_mem _)) fun τ _ b => by simp [linear_recurrence_le_lem, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x (by rintro rfl; simp at one) off fun k P h y => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ D.X (C.θ 3) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v => by
          obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (polynomial_rings_exists_lem_56 z (u ζ (Subfield.subset_closure rfl)))
          obtain ⟨p', w, a, b⟩ := e1 p v
          exact ⟨p', e2 _ _ _ a b⟩) k P h y)
    rintro Q ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩
    have mono : ∀ m, ∃ b ≠ 0, MvPolynomial.C b ∈ φ.range ∧ MvPolynomial.C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, w⟩ := Subfield.mem_closure_iff.1 (core_arithmetic_exists_lem_182 m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v core_arithmetic_eq_lem_15176, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (coreArithmeticDef_942 i) _)
    obtain ⟨b, matrix_linear_eq_lem_4104, -, mvpoly_poly_eq_lem_1986⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, MvPolynomial.C b ∈ φ.range ∧ MvPolynomial.C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ =>
        ⟨a * b, mul_ne_zero a0 matrix_linear_eq_lem_4104, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (MvPolynomial.C a) (MvPolynomial.C b), mul_assoc]
          exact ⟨mul_mem mvpoly_poly_eq_lem_1986 a1, add_mem (mul_mem mvpoly_poly_eq_lem_1986 a2) (mul_mem a1 polynomial_rings_eq_lem_4406)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at mvpoly_poly_eq_lem_1986
    have := hx _ mvpoly_poly_eq_lem_1986 fun τ a _ => by
      rw [map_mul, show linear_recurrence_le_lem (C.θ 3) c₀ τ = (C.θ 3 τ c₀)⁻¹ • C.θ 3 τ from funext fun _ => div_eq_inv_mul _ _,
        MatrixLinearNs2372.CoreArithmeticNs3844.matrix_linear_eq_lem_136 witt_subspace_eq_lem_336, matrix_linear_ne_zero_lem_334 τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left matrix_linear_eq_lem_4104
  replace one : s * C.θ 3 τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [linear_recurrence_le_lem, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem witt_subspace_le_lem_932 {X Y : ℕ} (h : 2 ≤ X) : Y + (X * Y + (Y + X * Y) + X * Y * Y) ≤ (X + Y) ^ 3 := by
  have a := Nat.mul_le_mul_right Y h
  have b := Nat.mul_le_mul_right (X * Y) h
  have e : (X + Y) ^ 3 = X ^ 3 + 3 * (X * (X * Y)) + 3 * (X * Y * Y) + Y ^ 3 := by ring
  omega
theorem artin_galois_eq_lem_3870 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) : IsPolynomialRingsEqPred1450 := fun D C ζ z m n _ => ⟨3, by
  intro L _ _ _ I T ξ S X Z ev N m₀ l Y Λ G mvpolyPolyDef_182 PolynomialRingsNs1210 ok
  classical
  refine ⟨fun j a => ?_, ?_⟩
  · obtain ⟨p, ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩, e⟩ := matrix_linear_exists_of_poly_lem ok
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := poly_coeff_eq_zero_of_mvpoly_lem p1 (e j a) ((N : L) ^ Y)
    have nN : (N : ℝ) ≤ 2 ^ X := by exact_mod_cast mvpolyPolyDef_182.le
    have convexMeasureDef_106 := witt_subspace_le_lem_932 (Y := Y) PolynomialRingsNs1210
    refine ((CoreArithmeticNs186.core_arithmetic_eq_lem_138 _ L T mvpolyPolyDef_182.basis _ (X * Y) (2 ^ (X * Y + (Y + X * Y)) * 2 ^ (X * Y * Y)) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two))).2.1 q witt_subspace_eq_lem_336 matrix_linear_ne_zero_lem_334 fun k h => ?_).mono (by omega) ?_
    · rw [core_arithmetic_exists_lem_1208 k h]
      refine ((polynomial_rings_eq_of_mvpoly_poly_lem_1140 mvpolyPolyDef_182 (I.u j) (core_arithmetic_ne_zero_lem_70 k)).mul (((CoreArithmeticNs1650.natCast N).pow Y).pow _)).mono ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · simpa using Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)
      · rw [pow_mul, pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ N.cast_nonneg nN Y) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ one_le_two)) (by omega))
    · have : (q.natDegree : ℝ) ≤ 2 ^ Y := by exact_mod_cast (core_arithmetic_exists_lem_182.trans_le p2).trans Nat.lt_two_pow_self.le
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two convexMeasureDef_106
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := mvpolyPolyDef_182.basis.isAlgebraic_field
  have artinGaloisDef_1328 := card_le_of_mvpoly_poly_lem_20 mvpolyPolyDef_182.basis
  have linear_recurrence_eq_lem_228 := ((Set.finite_range (G.U false)).union (Set.finite_range (G.U true))).to_subtype
  let E := IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range (G.U false) ∪ Set.range (G.U true))
  have e : G.K T ξ = K.restrictScalars (CoreArithmeticNs98 T) := by
    rw [IntermediateField.adjoin_adjoin_left, CoreArithmeticNs3620.K, ← Set.union_assoc]
  have IsConvexMeasureEqPred148 : FiniteDimensional (CoreArithmeticNs98 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have abelianHeightsDef_568 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have := Fintype.ofFinite Λ.G
  have rk := MatrixLinearNs2372.CoreArithmeticNs1376.mvpoly_poly_finrank_exists_lem (D := Bool → Λ.G) K (fun ι d => ∀ j a h, ι ⟨G.U j a, h⟩ = Λ.absDef_436 (d j) (G.U j) a)
    (fun ι => by
      obtain ⟨s, hs⟩ := MatrixLinearNs2372.CoreArithmeticNs1376.artin_galois_eq_lem_6674 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      choose d hd using polynomial_rings_exists_lem_210 artin_galois_eq_lem_6502 z ok (s := s) fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      exact ⟨d, fun j a h => G.j.injective ((hs _ h).trans (hd j a))⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact (h _ _ _).trans (h' _ _ _).symm)
  rw [e]
  refine ⟨FiniteDimensional.trans (CoreArithmeticNs98 T) E K, (Module.finrank_mul_finrank (CoreArithmeticNs98 T) E K).ge.trans ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card] at rk
  exact Nat.mul_le_mul mvpolyPolyDef_182.rank (rk.trans (Nat.pow_le_pow_left Λ.card.2 2))⟩

end PureShimura.H.U
