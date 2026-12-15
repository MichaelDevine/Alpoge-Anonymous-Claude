module
public import Proofs.LinearRecurrence.CorollariesMvpolyPolyMemPart2
public import Proofs.LinearRecurrence.CorollariesLinearRecurrenceEq
public import Proofs.LinearRecurrence.CorollariesLinearRecurrenceEqPart2
public import Proofs.PolynomialRings.CorollariesMvpolyPolyMem
public import Proofs.MatrixLinear.CorollariesCoeffEqPrimePart2
public import Proofs.PolynomialRings.CorollariesPolynomialRings1518

@[expose] public section
namespace Corollaries

open UpperHalfPlane MvPolynomial

private theorem mvpoly_poly_eq_lem_362 {ι : Type*} (a : MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Polynomial.C a) = MvPolynomial.rename some a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp [MvPolynomial.optionEquivLeft_symm_C_C]
  | add a b ha hb => rw [Polynomial.C_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [Polynomial.C_mul, map_mul, map_mul, ha, MvPolynomial.optionEquivLeft_symm_C_X,
      MvPolynomial.rename_X]

private theorem mvpoly_poly_supp_mem_lem_50 {ι κ : Type*} (Q : Polynomial (MvPolynomial κ ℤ))
    (φ : MvPolynomial κ ℤ →+* MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Q.map φ) =
      ∑ n ∈ Q.support, MvPolynomial.rename some (φ (Q.coeff n)) * MvPolynomial.X none ^ n := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sum, map_mul, map_pow, mvpoly_poly_eq_lem_362,
    MvPolynomial.optionEquivLeft_symm_X]


theorem mvpoly_poly_mem_of_prime_prod_lem {ι : Type*} (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    {σ : ℂ ≃+* ℂ} (hσ : σ (zmodDef_408 p) = zmodDef_408 p ^ l) (s : Finset ι) {A : ℕ}
    {F H : ι → ℍ → ℂ} {c : ι → ℕ → ℂ} (hc : ∀ i ∈ s, ∀ n, c i n ∈ matrixZmodPrimeDef p)
    (hF : ∀ i ∈ s, PolynomialRingsNs2194 p (l * A) (F i) (c i))
    (hH : ∀ i ∈ s, PolynomialRingsNs2194 p (l * A) (H i) fun n => σ (c i n)) :
    PolynomialRingsNs242 p (polynomialRingsDef_608 (matrixZmodPrimeDef p) l) fun τ =>
      ∏ j : Fin l, (MvPolynomial.X none - ∑ i ∈ s, MvPolynomial.X (some i) *
          MvPolynomial.C (F i (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l)))) -
        (MvPolynomial.X none ^ l -
          ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_ne_zero_hyp_608 : 0 < l := hl.pos
  have hR : ∀ x ∈ matrixZmodPrimeDef p, ∀ y ∈ (matrixZmodPrimeDef p).toAddSubgroup,
      x * y ∈ (matrixZmodPrimeDef p).toAddSubgroup := fun x hx y hy => (matrixZmodPrimeDef p).mul_mem hx hy
  have hM : ∀ x ∈ matrixZmodPrimeDef p, ∀ y ∈ polynomialRingsDef_608 (matrixZmodPrimeDef p) l,
      x * y ∈ polynomialRingsDef_608 (matrixZmodPrimeDef p) l := fun x hx y hy => polynomial_rings_mem_lem_560 hx hy
  obtain ⟨Q, hQ⟩ := mvpoly_poly_eq_of_prime_lem_4 l hl
  obtain ⟨Φ, hΦ⟩ := mvpoly_poly_mem_of_prime_lem_8 l hl s
  obtain ⟨g, hg⟩ : ∃ g : ι → ℕ → ℍ → ℂ,
      ∀ i r, g i r = if i ∈ s then matrixSumDef_24 p A l r (c i) else 0 := ⟨_, fun _ _ => rfl⟩
  have hgs : ∀ i ∈ s, ∀ r, g i r = matrixSumDef_24 p A l r (c i) := fun i hi r => by simp [hg, hi]
  have hgx : ∀ i r, CoreArithmeticNs1940 p (matrixZmodPrimeDef p).toAddSubgroup (g i r) := by
    intro i r
    by_cases hi : i ∈ s
    · rw [hgs i hi]
      exact ⟨A, fun n => c i (l * n + r), fun n => hc i hi _,
        core_arithmetic_eq_lem_24996 hp h_ne_zero_hyp_608 (hF i hi) r⟩
    · simp only [hg, hi, ↓reduceIte]
      exact CoreArithmeticNs1940.const (zero_mem _)
  obtain ⟨G, hG⟩ : ∃ G : ℍ → Fin l → MvPolynomial ι ℂ,
      ∀ τ r, G τ r = ∑ i ∈ s, MvPolynomial.X i * MvPolynomial.C (g i r τ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℍ → Fin l → MvPolynomial ι ℂ, ∀ τ r, Ψ τ r =
      MvPolynomial.eval₂ (Int.castRingHom _)
        (fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) Φ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ι → ℍ → ℂ, ∀ i τ, E i τ =
      ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
        (g i r τ ^ l - matrixSumDef_24 p A l r (fun n => σ (c i n)) (mvpolyPolyAbsDef_84 l none τ)) :=
    ⟨_, fun _ _ => rfl⟩
  have h_ne_zero_hyp_1812 : ∀ r, PolynomialRingsNs242 p (matrixZmodPrimeDef p).toAddSubgroup fun τ => G τ r := by
    intro r
    simp only [hG]
    exact PolynomialRingsNs242.core_arithmetic_prop_lem_8 s fun i _ =>
      PolynomialRingsNs242.mul hp hR (mvpoly_poly_coeff_eq_lem_92 i) (mvpoly_poly_eq_lem_952 (hgx i r))
  have h_ideal_hyp_46 : PolynomialRingsNs242 p (matrixZmodPrimeDef p).toAddSubgroup fun τ =>
      (MvPolynomial.C (Function.Periodic.qParam p τ) : MvPolynomial ι ℂ) :=
    mvpoly_poly_eq_lem_952 (core_arithmetic_eq_lem_11486 _)
  have val_fld_3716 : PolynomialRingsNs242 p (matrixZmodPrimeDef p).toAddSubgroup fun τ =>
      ∑ n ∈ Q.support, MvPolynomial.rename some (MvPolynomial.eval₂ (Int.castRingHom _)
        (fun k => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ))
        (Q.coeff n)) *
        MvPolynomial.X none ^ n := by
    refine PolynomialRingsNs242.core_arithmetic_prop_lem_8 _ fun n _ => PolynomialRingsNs242.mul hp hR ?_
      (PolynomialRingsNs242.pow hp (mvpoly_poly_coeff_eq_lem_92 none) n)
    refine PolynomialRingsNs242.rename (Option.some_injective _) (PolynomialRingsNs242.eval₂ hp (Q.coeff n)
      (h := fun k τ => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ)) ?_)
    rintro (_ | r)
    · exact h_ideal_hyp_46
    · exact h_ne_zero_hyp_1812 r
  have val_fld_2744 : PolynomialRingsNs242 p (matrixZmodPrimeDef p).toAddSubgroup fun τ =>
      MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    refine PolynomialRingsNs242.rename (Option.some_injective _) (PolynomialRingsNs242.core_arithmetic_prop_lem_8 _ fun r _ =>
      PolynomialRingsNs242.mul hp hR (PolynomialRingsNs242.pow hp h_ideal_hyp_46 r) ?_)
    simp only [hΨ]
    exact PolynomialRingsNs242.eval₂ hp Φ fun i =>
      PolynomialRingsNs242.mul hp hR (mvpoly_poly_coeff_eq_lem_92 i) (mvpoly_poly_eq_lem_952 (hgx i r))
  have h_step_hyp_10822 : ∀ i ∈ s, CoreArithmeticNs1940 p (polynomialRingsDef_608 (matrixZmodPrimeDef p) l) (E i) := by
    intro i hi
    have : E i = fun τ => E i τ := rfl
    rw [this]
    simp only [hE]
    refine CoreArithmeticNs1940.core_arithmetic_prop_lem_8 _ fun r _ => CoreArithmeticNs1940.mul hp (I := (matrixZmodPrimeDef p).toAddSubgroup)
      (fun x hx y hy => polynomial_rings_mem_lem_560 hx hy)
      (CoreArithmeticNs1940.pow hp (core_arithmetic_eq_lem_11486 _) r) ?_
    rw [hgs i hi]
    exact CoreArithmeticNs1940.matrix_linear_eq_of_prime_lem_10 p l hl hσ (fun n => hc i hi (l * n + r))
      (core_arithmetic_eq_lem_24996 hp h_ne_zero_hyp_608 (hF i hi) r) (core_arithmetic_eq_lem_24996 hp h_ne_zero_hyp_608 (hH i hi) r)
  have hfin := (((PolynomialRingsNs242.mvpoly_poly_eq_lem_1114 l (val_fld_3716.core_arithmetic_prop_lem_12 val_fld_2744)).core_arithmetic_prop_lem_12 (PolynomialRingsNs242.core_arithmetic_prop_lem_8 s fun i hi =>
    PolynomialRingsNs242.mul hp hM (PolynomialRingsNs242.pow hp (mvpoly_poly_coeff_eq_lem_92 (some i)) l)
      (mvpoly_poly_eq_lem_952 (h_step_hyp_10822 i hi)))))
  convert hfin using 1
  funext τ
  have mvpoly_poly_tot_deg_le_lem_206 := mvpoly_poly_mem_of_prod_lem hp h_ne_zero_hyp_608 s hF τ
  have h_step_hyp_11264 : (fun r : Fin l => ∑ i ∈ s, MvPolynomial.X i *
      MvPolynomial.C (matrixSumDef_24 p A l r (c i) τ)) = G τ := by
    funext r
    rw [hG]
    exact Finset.sum_congr rfl fun i hi => by rw [hgs i hi]
  rw [h_step_hyp_11264, poly_eq_of_mvpoly_lem_162 hQ] at mvpoly_poly_tot_deg_le_lem_206
  have deriv_coeff_nat_deg_le_lem_6 : ∀ r : Fin l, G τ r ^ l =
      ∑ i ∈ s, MvPolynomial.X i ^ l * MvPolynomial.C (g i r τ ^ l) + l * Ψ τ r := by
    intro r
    have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial ι ℂ))
      fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) hΦ
    simpa [hG, hΨ, map_sum, mul_pow] using this
  have hk : ((mvpolyPolyAbsDef_84 l none τ : ℍ) : ℂ) = l * τ := by
    have core_arithmetic_eq_of_has_deriv_lem : 0 < ((l : ℂ) * τ).im := by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr h_ne_zero_hyp_608 : (0 : ℝ) < l) τ.im_pos
    simp only [mvpolyPolyAbsDef_84]
    rw [ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]
  have h_step_hyp_4864 : ∀ i ∈ s, H i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
      matrixSumDef_24 p A l r (fun n => σ (c i n)) (mvpolyPolyAbsDef_84 l none τ) := by
    intro i hi
    have h1 := (hH i hi).core_arithmetic_prop_of_sum_lem_14 hp h_ne_zero_hyp_608 (mvpolyPolyAbsDef_84 l none τ) 0
    have h2 : ofComplex ((((mvpolyPolyAbsDef_84 l none τ : ℍ) : ℂ) + p * ((0 : ℕ) : ℂ)) / l) = τ := by
      simp [hk, h_ne_zero_hyp_608.ne', ofComplex_apply]
    have h3 : Function.Periodic.qParam ((l : ℝ) * p) (mvpolyPolyAbsDef_84 l none τ) =
        Function.Periodic.qParam p τ := by
      simp only [Function.Periodic.qParam, hk]
      congr 1
      push_cast
      have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h_ne_zero_hyp_608.ne'
      have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [div_eq_div_iff (mul_ne_zero hl' hp') hp']
      ring
    rw [h2] at h1
    rw [h1]
    simp [h3]
  have h_mem_hyp_1912 : ∀ i ∈ s, E i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l -
      H i τ := by
    intro i hi
    rw [hE, h_step_hyp_4864 i hi, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hsum : MvPolynomial.rename some (∑ r : Fin l,
      MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * G τ r ^ l) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) +
      (l : MvPolynomial (Option ι) ℂ) * MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    simp only [deriv_coeff_nat_deg_le_lem_6, mul_add, Finset.sum_add_distrib, map_add, Finset.mul_sum, map_sum, map_mul,
      map_pow, map_natCast, MvPolynomial.rename_X, MvPolynomial.rename_C]
    rw [Finset.sum_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring
  rw [mvpoly_poly_tot_deg_le_lem_206, map_add, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.optionEquivLeft_symm_X,
    mvpoly_poly_eq_lem_362, hsum, mvpoly_poly_supp_mem_lem_50, MvPolynomial.coe_eval₂Hom]
  have h_mvpoly_poly_mem_hyp_8 : ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (E i τ) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) -
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [h_mem_hyp_1912 i hi, map_sub, mul_sub]
  rw [h_mvpoly_poly_mem_hyp_8]
  ring

end Corollaries
