import Proofs.PolynomialRings.PolynomialRingsNs1282PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1282MatrixLinearEqPart2
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs1282
open MvPolynomial CoreArithmeticNs3662 IntermediateField

abbrev matrix_linear_eq_lem_2540 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem polynomial_rings_eq_of_mvpoly_poly_lem_502 {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] (rename matrix_linear_eq_lem_2540 f) = aeval ![b, a] f := by
  rw [aeval_rename, show (![a, b] ∘ matrix_linear_eq_lem_2540 : Fin 2 → K) = ![b, a] from by funext j; fin_cases j <;> rfl]

theorem mvpoly_poly_irred_eq_lem_4 {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) : Irreducible (rename matrix_linear_eq_lem_2540 G) :=
  (MulEquiv.irreducible_iff (renameEquiv ℂ matrix_linear_eq_lem_2540).toMulEquiv).2 hG

theorem abs_lt_lem_18 (f : MvPolynomial (Fin 2) ℂ) : rename matrix_linear_eq_lem_2540 (rename matrix_linear_eq_lem_2540 f) = f := by
  rw [rename_rename]
  have : (matrix_linear_eq_lem_2540 ∘ matrix_linear_eq_lem_2540 : Fin 2 → Fin 2) = id := by funext j; fin_cases j <;> rfl
  rw [this, rename_id_apply]

theorem polynomial_rings_dvd_of_mvpoly_poly_lem_42 {G H : MvPolynomial (Fin 2) ℂ} (h : rename matrix_linear_eq_lem_2540 G ∣ rename matrix_linear_eq_lem_2540 H) : G ∣ H := by
  have := map_dvd (rename matrix_linear_eq_lem_2540 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) h
  rwa [abs_lt_lem_18, abs_lt_lem_18] at this

theorem convex_measure_eq_of_prime_lem_54 {K : Type} (z : Fin 2 → K) : ![z 0, z 1] = z := by
  funext j; fin_cases j <;> rfl

theorem polynomial_rings_ne_lem_48 (C : ArtinGaloisNs1732) : ∃ j, ∀ c : ℂ, C.z j ≠ algebraMap ℂ C.K c := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, -⟩ := C.polynomial_rings_mem_of_has_deriv_deriv_lem.prime_spectrum_abs_mem_lem
  have hle : adjoin ℂ (Set.range C.z) ≤ ⊥ := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := h j
    rw [hc]; exact IntermediateField.algebraMap_mem _ c
  rw [C.top] at hle
  have hxb : x ∈ (⊥ : IntermediateField ℂ C.K) := hle (mem_top (x := x))
  obtain ⟨c, rfl⟩ := mem_bot.1 hxb
  exact hx (isAlgebraic_algebraMap c)

theorem polynomial_rings_dvd_of_mvpoly_poly_lem_2 (C : ArtinGaloisNs1732) {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (h0 : aeval C.z G = 0) {H : MvPolynomial (Fin 2) ℂ} (hH : aeval C.z H = 0) : G ∣ H := by
  rw [← convex_measure_eq_of_prime_lem_54 C.z] at h0 hH
  by_cases h1 : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c
  · exact matrix_linear_dvd_of_nat_deg_lem _ _ (polynomial_rings_prop_lem_1528 h1) hG h0 hH
  · obtain ⟨j, hj⟩ := polynomial_rings_ne_lem_48 C
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj h1
    subst hj0
    apply polynomial_rings_dvd_of_mvpoly_poly_lem_42
    refine matrix_linear_dvd_of_nat_deg_lem (C.z 1) (C.z 0) (polynomial_rings_prop_lem_1528 hj) (mvpoly_poly_irred_eq_lem_4 hG) ?_ ?_
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_502]; exact h0
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_502]; exact hH

theorem mvpoly_poly_ne_zero_lem_4 (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![0, c + 1]) h
  simp at this

theorem mvpoly_poly_deg_ne_zero_lem_8 (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem deg_le_of_mvpoly_poly_lem_24 {G H : MvPolynomial (Fin 2) ℂ} (h : G ∣ H) (hH : H ≠ 0) (j : Fin 2) :
    G.degreeOf j ≤ H.degreeOf j := by
  obtain ⟨r, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
  omega

section
variable {K : Type} [Field K] [Algebra ℂ K] (z : Fin 2 → K) (G : MvPolynomial (Fin 2) ℂ)

theorem artin_galois_prop_of_val_lem_6 (hG : Irreducible G) (det_exists_lem_30 : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) (IsPolyCoeffNatDegLePred6 : 0 < G.degreeOf 0) :
    Transcendental ℂ (z 1) ∧ FiniteDimensional ℂ⟮z 1⟯ K := by
  have matrix_linear_mem_lem_1702 : Transcendental ℂ (z 1) := by
    intro ha
    obtain ⟨c, hc⟩ := polynomial_rings_eq_lem_7312 ha
    have hd : G ∣ X 1 - MvPolynomial.C c := (det_exists_lem_30 _).1 (by simp [hc])
    have := deg_le_of_mvpoly_poly_lem_24 hd (mvpoly_poly_ne_zero_lem_4 c) 0
    rw [mvpoly_poly_deg_ne_zero_lem_8] at this
    omega
  refine ⟨matrix_linear_mem_lem_1702, ?_⟩
  let F := ℂ⟮z 1⟯
  let w : F := ⟨z 1, mem_adjoin_simple_self ℂ (z 1)⟩
  let φ : MvPolynomial (Fin 1) ℂ →+* F := (aeval fun _ : Fin 1 => w).toRingHom
  have hcomp : (algebraMap F K).comp φ = (aeval fun _ : Fin 1 => z 1).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ, w]
  have hinj : Function.Injective ((algebraMap F K).comp φ) := by
    rw [hcomp]
    have h := (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 => z 1)).2 matrix_linear_mem_lem_1702
    exact algebraicIndependent_iff_injective_aeval.1 h
  have hφ : Function.Injective φ := fun a b h => hinj (by simp only [RingHom.comp_apply, h])
  let P := (finSuccEquiv ℂ 1 G).map φ
  have hP0 : P ≠ 0 := by
    intro h
    have : finSuccEquiv ℂ 1 G = 0 :=
      Polynomial.map_injective φ hφ (by rw [Polynomial.map_zero]; exact h)
    exact hG.ne_zero ((finSuccEquiv ℂ 1).injective (by rw [this, map_zero]))
  have hPe : Polynomial.aeval (z 0) P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← polynomial_rings_eq_of_mvpoly_poly_lem_968, convex_measure_eq_of_prime_lem_54]
    exact (det_exists_lem_30 G).2 dvd_rfl
  have ha : IsAlgebraic F (z 0) := ⟨P, hP0, hPe⟩
  have hint : IsIntegral F (z 0) := ha.isIntegral
  have hfd : FiniteDimensional F F⟮z 0⟯ := adjoin.finiteDimensional hint
  have h_mem_hyp_2526 : F⟮z 0⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, ← htop]
    congr 1
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    tauto
  rw [h_mem_hyp_2526] at hfd
  exact LinearEquiv.finiteDimensional (topEquiv (F := F) (E := K)).toLinearEquiv

theorem polynomial_rings_prop_of_irred_lem (hG : Irreducible G) (det_exists_lem_30 : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) : MatrixLinearNs232 ℂ K := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases h0 : 0 < G.degreeOf 0
  · exact ⟨z 1, artin_galois_prop_of_val_lem_6 z G hG det_exists_lem_30 htop h0⟩
  · have h1 : 0 < G.degreeOf 1 := by
      by_contra h1
      have hj : ∀ j, G.degreeOf j ≤ 0 := by
        intro j; fin_cases j
        · exact Nat.le_of_not_lt h0
        · exact Nat.le_of_not_lt h1
      have hc := coeff_eq_of_mvpoly_poly_lem_54 G 0 hj
      simp [matrix_linear_eq_of_mvpoly_poly_lem_274] at hc
      rw [← hc] at hG
      exact hG.not_isUnit ((val_iff_lem_2 _).2 ⟨_, fun h => hG.ne_zero (by rw [h, map_zero]), rfl⟩)
    have hd : 0 < (rename matrix_linear_eq_lem_2540 G).degreeOf 0 := by
      have := degreeOf_rename_of_injective (Equiv.injective matrix_linear_eq_lem_2540) (p := G) 1
      rw [show matrix_linear_eq_lem_2540 1 = 0 from rfl] at this
      rw [this]; exact h1
    have h_step_hyp_48420 : ∀ f, aeval (z ∘ matrix_linear_eq_lem_2540) f = 0 ↔ rename matrix_linear_eq_lem_2540 G ∣ f := by
      intro f
      rw [← aeval_rename, det_exists_lem_30]
      constructor
      · intro h; have := map_dvd (rename matrix_linear_eq_lem_2540 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [abs_lt_lem_18] at this
      · intro h; have := map_dvd (rename matrix_linear_eq_lem_2540 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [abs_lt_lem_18] at this
    have h_mem_hyp_2526 : adjoin ℂ (Set.range (z ∘ matrix_linear_eq_lem_2540)) = ⊤ := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, htop]
    exact ⟨z 0, artin_galois_prop_of_val_lem_6 (z ∘ matrix_linear_eq_lem_2540) (rename matrix_linear_eq_lem_2540 G) (mvpoly_poly_irred_eq_lem_4 hG) h_step_hyp_48420 h_mem_hyp_2526 hd⟩
end

section
variable (G : MvPolynomial (Fin 2) ℂ) [hp : (Ideal.span {G}).IsPrime]

abbrev Q := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {G}

def gen (j : Fin 2) : FractionRing (Q G) := algebraMap (Q G) _ (Ideal.Quotient.mk _ (X j))

theorem ideal_eq_of_mvpoly_poly_lem_32 (f : MvPolynomial (Fin 2) ℂ) :
    aeval (gen G) f = algebraMap (Q G) (FractionRing (Q G)) (Ideal.Quotient.mk _ f) := by
  have : (aeval (gen G) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G)) =
      (IsScalarTower.toAlgHom ℂ (Q G) (FractionRing (Q G))).comp (Ideal.Quotient.mkₐ ℂ _) :=
    MvPolynomial.algHom_ext fun i => by simp [gen]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G) => φ f) this

theorem ideal_iff_of_mvpoly_poly_lem_2 (f : MvPolynomial (Fin 2) ℂ) : aeval (gen G) f = 0 ↔ G ∣ f := by
  rw [ideal_eq_of_mvpoly_poly_lem_32, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h; exact IsFractionRing.injective (Q G) (FractionRing (Q G)) (by rw [h, map_zero])
  · intro h; rw [h, map_zero]

theorem polynomial_rings_eq_lem_4888 : adjoin ℂ (Set.range (gen G)) = ⊤ := by
  rw [eq_top_iff]
  intro k _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Q G) k
  have hm : ∀ a : Q G, algebraMap (Q G) (FractionRing (Q G)) a ∈ adjoin ℂ (Set.range (gen G)) := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← ideal_eq_of_mvpoly_poly_lem_32]
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  exact div_mem (hm a) (hm b)
end

def monoDef_18 (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) : ArtinGaloisNs1732 :=
  haveI : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  { K := FractionRing (Q G)
    polynomial_rings_mem_of_has_deriv_deriv_lem := polynomial_rings_prop_of_irred_lem (gen G) G hG (ideal_iff_of_mvpoly_poly_lem_2 G) (polynomial_rings_eq_lem_4888 G)
    z := gen G
    top := polynomial_rings_eq_lem_4888 G }

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_166 (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) :
    aeval (monoDef_18 G hG).z G = 0 := by
  have : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  exact (ideal_iff_of_mvpoly_poly_lem_2 G G).2 dvd_rfl

end Arithmetic2.EffectiveForm.PolynomialRingsNs1282
