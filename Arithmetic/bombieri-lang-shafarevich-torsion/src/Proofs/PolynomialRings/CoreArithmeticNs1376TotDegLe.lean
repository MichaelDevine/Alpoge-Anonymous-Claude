import Proofs.PolynomialRings.CurveReductionCoeffNatDegPart2
import Proofs.ArtinGalois.CurveReductionValIff282

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs1376
open MatrixLinearNs2372.CurveReduction MvPolynomial

section
variable {σ F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
theorem tot_deg_le_of_mvpoly_poly_lem_72 (t : σ → F) {γ : Γ} (h1 : 1 ≤ γ) (ht : ∀ i, v (t i) ≤ γ) (f : MvPolynomial σ ℤ) :
    v (mvpolyPolyDef_146 t f) ≤ γ ^ f.totalDegree := by
  change v (aeval t f) ≤ _
  rw [aeval_def, eval₂_eq]
  refine v.map_sum_le fun μ hμ => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' (intCast_mem v.integer (f.coeff μ))).trans ?_
  refine (Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (ht i) _).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' h1 (le_totalDegree hμ)
theorem polynomial_rings_le_of_poly_coeff_lem {R : Type} [CommRing R] (j : R →+* F) {p : Polynomial R} (hp : p.Monic) {x : F} (e : p.eval₂ j x = 0)
    {δ : Γ} (hc : ∀ k, v (j (p.coeff k)) ≤ δ ^ (p.natDegree - k)) : v x ≤ δ := by
  by_contra! h
  have x0 : 0 < v x := zero_le.trans_lt h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at e
  have := v.map_sum_lt (s := Finset.range p.natDegree) (f := fun k => j (p.coeff k) * x ^ k)
    (pow_pos x0 p.natDegree).ne' fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [map_mul, map_pow, ← pow_sub_mul_pow (v x) hk.le]
      exact mul_lt_mul_of_pos_right ((hc k).trans_lt (pow_lt_pow_left₀ h zero_le (by omega))) (pow_pos x0 k)
  rw [e, Valuation.map_neg, map_pow] at this
  exact this.false
theorem polynomial_rings_le_of_mvpoly_poly_lem_128 (t : σ → F) {γ : Γ} (h1 : 1 ≤ γ) (ht : ∀ i, v (t i) ≤ γ) {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : p.Monic) {x : F} (e : p.eval₂ (mvpolyPolyDef_146 t) x = 0) {D : ℕ}
    (hc : ∀ k, (p.coeff k).totalDegree ≤ (p.natDegree - k) * D) : v x ≤ γ ^ D :=
  polynomial_rings_le_of_poly_coeff_lem v _ hp e fun k => (tot_deg_le_of_mvpoly_poly_lem_72 v t h1 ht _).trans (by rw [← pow_mul, mul_comm]; exact pow_le_pow_right' h1 (hc k))
end

def polynomialRingsDef_4 {k : Type} [Field k] (ν : AbsoluteValue k ℝ) (h : IsNonarchimedean ν) : Valuation k NNReal where
  toFun x := ⟨ν x, ν.nonneg x⟩
  map_zero' := NNReal.eq ν.map_zero
  map_one' := NNReal.eq ν.map_one
  map_mul' x y := NNReal.eq (ν.map_mul x y)
  map_add_le_max' x y := le_max_iff.2 (le_max_iff.1 (h x y))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1120 {σ k F : Type} [Field k] [Field F] (e : k →+* F) (t : σ → k) (x : k)
    (p : Polynomial (MvPolynomial σ ℤ)) : e (p.eval₂ (mvpolyPolyDef_146 t) x) = p.eval₂ (mvpolyPolyDef_146 fun i => e (t i)) (e x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  exact ringHom_ext (fun n => by simp) fun i => by simp [mvpolyPolyDef_146]
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_106 {σ L F : Type} [Field L] [Field F] {T : σ → L} (φ : mvpolyPolyDef_588 T →+* F) {a : L} (h : a ∈ mvpolyPolyDef_588 T)
    {p : Polynomial (MvPolynomial σ ℤ)} (e : p.eval₂ (mvpolyPolyDef_146 T) a = 0) :
    p.eval₂ (mvpolyPolyDef_146 fun i => val φ (T i)) (val φ a) = 0 := by
  have m : ∀ f, mvpolyPolyDef_146 T f ∈ mvpolyPolyDef_588 T := artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_198 T)
  rw [← artin_galois_eq_zero_lem_6 φ, ← e, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
    sum_mem_lem_4 φ _ fun k _ => mul_mem (m _) (pow_mem h k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [artin_galois_mem_lem_24 φ (m _) (pow_mem h k), artin_galois_eq_zero_lem_8 φ h]
  exact congrArg (· * _) (mvpoly_poly_mem_lem_304 φ (artin_galois_mem_lem_198 T) _).symm
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_168 {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} {p : Polynomial (MvPolynomial σ ℤ)}
    (h : p.map (mvpolyPolyDef_146 T) = (minpoly (CoreArithmeticNs98 T) a).map (algebraMap (CoreArithmeticNs98 T) L)) : p.eval₂ (mvpolyPolyDef_146 T) a = 0 := by
  rw [← Polynomial.eval_map, h, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]

theorem polynomial_rings_eq_lem_732 (h3 : MatrixLinearNs1458) : PolynomialRingsStruct424 := by
  intro σ L _ _ _ _ T hT F _ ev a D Y n Z ind hs deriv_norm_integral_le_lem_2 h1 h2 e
  obtain ⟨p, -, -, hm, hc⟩ := h3 σ L T hT a hs.1
  have e1 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_106 ev hs.artin_galois_le_lem_2152 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_168 hm)
  rw [e, Polynomial.eval₂_at_zero] at e1
  have e2 := ind _ ((hc D _ (one_le_pow₀ one_le_two) hs 0).mono ((Nat.mul_le_mul_right D deriv_norm_integral_le_lem_2).trans h1) (by
    rw [← pow_succ', ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_right _ deriv_norm_integral_le_lem_2).trans h2))) e1
  have matrix_linear_eq_lem_9940 := congrArg (·.coeff 0) hm
  simp only [Polynomial.coeff_map, e2, map_zero] at matrix_linear_eq_lem_9940
  exact (minpoly.coeff_zero_eq_zero (hT.isAlgebraic_field.isAlgebraic a).isIntegral).1
    ((map_eq_zero _).1 matrix_linear_eq_lem_9940.symm)

theorem mvpoly_poly_coeff_exists_lem_26 (p1 : PolynomialRingsNs244) (h0 : CardStruct) (h3 : MatrixLinearNs1458) : ArtinGaloisNs122 := by
  intro σ L _ _ _ _ T hT a D B hB
  have key : CoreArithmeticNs1650 T a D B → ∃ p : Polynomial (MvPolynomial σ ℤ), p.Monic ∧
      p.map (mvpolyPolyDef_146 T) = (minpoly (CoreArithmeticNs98 T) a).map (algebraMap (CoreArithmeticNs98 T) L) ∧
      ∀ k, (p.coeff k).totalDegree ≤ (p.natDegree - k) * D := fun hs =>
    let ⟨p, b, c, d, e⟩ := h3 σ L T hT a hs.1
    ⟨p, b, d, fun k => c ▸ (p1 _ _ _ _ (e D B hB hs k)).1⟩
  refine ⟨fun hs O γ h1 h2 => ?_, fun F k _ _ φ e t x ht hx => ?_⟩
  · obtain ⟨p, b, c, d⟩ := key hs
    exact polynomial_rings_le_of_mvpoly_poly_lem_128 _ T h1 h2 b (polynomial_rings_eq_zero_of_mvpoly_poly_lem_168 c) d
  have tr : a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T → ∀ p : Polynomial (MvPolynomial σ ℤ), p.eval₂ (mvpolyPolyDef_146 T) a = 0 → p.eval₂ (mvpolyPolyDef_146 t) x = 0 :=
    fun h p c => (map_eq_zero e).1 (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1120, hx, funext ht]; exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_106 φ (artin_galois_mem_lem_1018 h) c)
  refine ⟨fun ν hν => ⟨fun h h1 => ?_, fun hs ρ h1 h2 => ?_⟩, fun hs ψ ρ h1 h2 => ?_⟩
  · obtain ⟨p, b, c⟩ := poly_coeff_iff_lem_4.1 h
    exact polynomial_rings_le_of_poly_coeff_lem (polynomialRingsDef_4 ν hν) _ b (tr h p c) (δ := 1) fun i =>
      (tot_deg_le_of_mvpoly_poly_lem_72 (polynomialRingsDef_4 ν hν) t le_rfl h1 _).trans (by rw [one_pow, one_pow])
  · obtain ⟨p, b, c, d⟩ := key hs
    exact polynomial_rings_le_of_mvpoly_poly_lem_128 (polynomialRingsDef_4 ν hν) t (γ := ⟨ρ, zero_le_one.trans h1⟩) h1 h2 b (tr hs.1 p (polynomial_rings_eq_zero_of_mvpoly_poly_lem_168 c)) d
  · obtain ⟨p, b, c, -⟩ := key hs
    have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := hT.isAlgebraic_field
    have : IsAlgClosure (CoreArithmeticNs98 T) L := ⟨inferInstance, al⟩
    obtain ⟨φ', hφ⟩ := (h0 σ L T hT ℂ).1 fun i => ψ (t i)
    obtain ⟨a', -, r, e'⟩ := (h0 σ L T hT ℂ).2 φ' (p.map (mvpolyPolyDef_146 T)) (ψ x) (b.map _)
      (fun i => by rw [Polynomial.coeff_map]; exact artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_198 T) _) (by
        have := polynomial_rings_eq_of_mvpoly_poly_lem_1120 ψ t x p
        rw [tr hs.1 p (polynomial_rings_eq_zero_of_mvpoly_poly_lem_168 c), map_zero, Polynomial.eval₂_eq_sum_range, ← funext hφ] at this
        rw [this, b.natDegree_map]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Polynomial.coeff_map]; exact congrArg (· * _) (mvpoly_poly_mem_lem_304 φ' (artin_galois_mem_lem_198 T) _))
    rw [c, Polynomial.eval_map, ← Polynomial.aeval_def] at r
    obtain ⟨s, rfl⟩ := minpoly.exists_algEquiv_of_root' (al.isAlgebraic a) r
    exact e' ▸ (hs.polynomial_rings_eq_lem_90 s).2 φ' ρ h1 fun i => by rw [hφ]; exact h2 i

end MatrixLinearNs2372.CoreArithmeticNs1376
