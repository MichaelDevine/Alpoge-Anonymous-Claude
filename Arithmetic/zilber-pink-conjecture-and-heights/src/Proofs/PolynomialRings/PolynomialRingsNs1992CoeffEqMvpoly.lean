import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValues
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem coeff_eq_of_mvpoly_poly_lem_8 {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have coeff_ne_zero_of_val_lem : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [coeff_ne_zero_of_val_lem]
  | add G H hG hH => simp [hG, hH]

private theorem matrix_linear_eq_lem_7436 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem sum_eq_lem_500 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) :
    weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) a = ∑ l, absDef_436 p a l := by
  simp only [absDef_436, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem polynomial_rings_eq_lem_6222 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : CombinatoricsGraphNs4 dep}
    (h : absDef_436 p b = absDef_436 p a + absDef_436 p c) :
    weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) b =
      weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) a + weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) c := by
  rw [sum_eq_lem_500, sum_eq_lem_500, sum_eq_lem_500, h, ← Finset.sum_add_distrib]
  rfl

private theorem polynomial_rings_le_lem_1306 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : CombinatoricsGraphNs4 dep} {u : ConvexMeasureNs106 dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ absDef_436 p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : ConvexMeasureNs106 dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [absDef_436] using h

private theorem witt_subspace_eq_lem_458 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : ConvexMeasureNs106 dep) (l : ι) :
    absDef_436 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [absDef_436, weight_single]

private theorem polynomial_rings_eq_of_prime_supp_lem {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : CombinatoricsGraphNs4 dep} {v : ConvexMeasureNs106 dep} (ha : a ∈ (D p K I (X v)).support) :
    absDef_436 p (Finsupp.single v 1) = absDef_436 p a + absDef_436 p I := by
  obtain ⟨b, hb, e⟩ := supp_exists_lem_6 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def mvpolyPolyPrimeDef_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (ConvexMeasureNs106 dep)) :
    CoreArithmeticNs16 K dep →ₐ[K] MvPolynomial {v // v ∉ S} (CoreArithmeticNs16 K dep) :=
  ((killCompl (R := CoreArithmeticNs16 K dep) Subtype.val_injective).restrictScalars K).comp (core_arithmetic_eq_of_prime_lem_4 p dep K)

private theorem coeff_eq_of_prime_lem_24 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (ConvexMeasureNs106 dep)) (Q : CoreArithmeticNs16 K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (mvpolyPolyPrimeDef_12 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  coeff_eq_of_mvpoly_poly_lem_8 _ _ _

theorem polynomial_rings_mem_lem_288 : IsMvpolyPolyPrimeExistsPred42 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨mvpolyPolyPrimeDef_12 p K S, ⟨fun v core_arithmetic_eq_lem_15176 => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, coeff_eq_of_prime_lem_24 S⟩
  · have h_mem_hyp_2832 : v ∈ S := by
      by_contra h
      exact core_arithmetic_eq_lem_15176 ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeff_eq_of_prime_lem_24, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, witt_subspace_eq_lem_1384]
      rfl
    · by_contra coeff_ne_zero_of_val_lem
      obtain ⟨a, ha⟩ := ne_zero_iff.1 coeff_ne_zero_of_val_lem
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (polynomial_rings_eq_of_prime_supp_lem (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := polynomial_rings_le_lem_1306 p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [witt_subspace_eq_lem_458, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v h_mem_hyp_2832 u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_eq_of_prime_lem_24] at hβ
    rw [← matrix_linear_eq_lem_7436]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (supp_abs_eq_zero_lem (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (CoreArithmeticNs16 K (primeDef_54 r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := polynomial_rings_eq_lem_6222 p (polynomial_rings_eq_of_prime_supp_lem (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, coeff_eq_lem_818, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : ConvexMeasureNs106 (primeDef_54 r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_eq_of_prime_lem_24] at ha
    obtain ⟨b, hb, e⟩ := supp_exists_lem_6 ha
    rw [← matrix_linear_eq_lem_7436, ← polynomial_rings_eq_lem_6222 p e]
    exact hQ b hb

end Arithmetic2.PolynomialRingsNs1992
