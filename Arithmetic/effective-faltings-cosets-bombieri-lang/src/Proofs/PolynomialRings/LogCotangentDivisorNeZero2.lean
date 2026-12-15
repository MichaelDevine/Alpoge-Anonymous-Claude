module
public import Proofs.PolynomialRings.LogCotangentSubmodulePrimeSubmodule
public import Proofs.ArtinGalois.LogCotangentPolynomialRingsEqPart2
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial PolynomialRingsCoordsNs ArtinGaloisNs2792 Arithmetic2.V.PolynomialRingsNs496

namespace PolynomialRingsDivisorNs

section tensor_liouville_exists_lem_34
variable {t : ℕ}

theorem val_ne_zero_lem_2 {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0)
    (h : a ^ n ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem polynomial_rings_ne_zero_lem_500 {L : Type} [Field L] (w : Fin t → Lˣ) (n : ℕ) : combinatorics_graph_eq_of_finrank_lem (w ^ n) = fun l => combinatorics_graph_eq_of_finrank_lem w l ^ n :=
  polynomial_rings_eq_lem_6752 (by simp) (fun i => by simp) fun i => by simp [inv_pow]

theorem polynomial_rings_eq_lem_6196 {L : Type} [Field L] {c : L} (hc : c ≠ 0) (x : Fin (t + t + 1) → L) (hx : x 0 = 1)
    (l : Fin (t + t + 1)) : (c • x) l / (c • x) 0 = x l := by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx, mul_one, mul_div_cancel_left₀ _ hc]

end tensor_liouville_exists_lem_34

section divisor

def mvpolyPolyDef_148 : MvPolynomial (Fin (1 + 1 + 1)) ℚ := X (polynomialRingsDef_636 0) + X (IsPolynomialRingsExistsPred260 0) - C 3 * X 0

theorem val_exists_lem_10 : mvpolyPolyDef_148.IsHomogeneous 1 :=
  ((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_C_mul_X _ _)

private theorem val_exists_lem_146 {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have h_abs_hyp_36 : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := h_abs_hyp_36 c₀ f (coeff_ne_zero_of_val_lem 0)
  have h1 := h_abs_hyp_36 c₁ (D f) (coeff_ne_zero_of_val_lem 1)
  have h2 := h_abs_hyp_36 c₂ (D (D f)) (coeff_ne_zero_of_val_lem 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem core_arithmetic_le_of_prime_lem_10 (O : ValuationSubring (MvpolyPolyStruct318 1)) (hO : ∀ c : ℚ, algebraMap ℚ (MvpolyPolyStruct318 1) c ∈ O)
    {b : Fin (1 + 1 + 1)} (hb : b = 0 ∨ b = polynomialRingsDef_636 0 ∨ b = IsPolynomialRingsExistsPred260 0) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (artinGaloisDef_180 1 0)).foldr (fun D g => D g)
      (aeval (fun l => mvpolyPolyDef_1408 1 l / mvpolyPolyDef_1408 1 b) mvpolyPolyDef_148)) := by
  set P := (mvpolyPolyDef_258 1 0 : MvpolyPolyStruct318 1)
  have hP0 : P ≠ 0 := (mvpolyPolyDef_258 1 0).ne_zero
  have hP : artinGaloisDef_180 1 0 P = P := artin_galois_eq_lem_5828 0
  have hQ : artinGaloisDef_180 1 0 P⁻¹ = -P⁻¹ := artin_galois_eq_lem_1018 0
  have h3 : artinGaloisDef_180 1 0 (3 : MvpolyPolyStruct318 1) = 0 := by
    simpa using (artinGaloisDef_180 1 0).map_natCast 3
  have hf : aeval (fun l => mvpolyPolyDef_1408 1 l / mvpolyPolyDef_1408 1 b) mvpolyPolyDef_148 =
      P / mvpolyPolyDef_1408 1 b + P⁻¹ / mvpolyPolyDef_1408 1 b - 3 * (1 / mvpolyPolyDef_1408 1 b) := by
    simp only [mvpolyPolyDef_148, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, mvpolyPolyDef_1408,
      polynomial_rings_eq_lem_1220, polynomial_rings_eq_lem_5932, polynomial_rings_eq_zero_lem_320]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => mvpolyPolyDef_1408 1 l / mvpolyPolyDef_1408 1 0) mvpolyPolyDef_148 = P + P⁻¹ - 3 := by
      rw [hf, show mvpolyPolyDef_1408 1 0 = 1 from polynomial_rings_eq_zero_lem_320 _]
      ring
    rw [hf']
    refine val_exists_lem_146 O hO _ _ (-1 / 3) 0 (1 / 3) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, h3, map_div₀, map_one, map_zero, map_ofNat]
    ring
  · have hf' : aeval (fun l => mvpolyPolyDef_1408 1 l / mvpolyPolyDef_1408 1 (polynomialRingsDef_636 0)) mvpolyPolyDef_148 =
        1 + P⁻¹ * P⁻¹ - 3 * P⁻¹ := by
      rw [hf, show mvpolyPolyDef_1408 1 (polynomialRingsDef_636 0) = P from polynomial_rings_eq_lem_1220 _ _, div_self hP0]
      ring
    rw [hf']
    refine val_exists_lem_146 O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => mvpolyPolyDef_1408 1 l / mvpolyPolyDef_1408 1 (IsPolynomialRingsExistsPred260 0)) mvpolyPolyDef_148 =
        P * P + 1 - 3 * P := by
      rw [hf, show mvpolyPolyDef_1408 1 (IsPolynomialRingsExistsPred260 0) = P⁻¹ from polynomial_rings_eq_lem_5932 _ _, div_self (inv_ne_zero hP0)]
      field_simp
    rw [hf']
    refine val_exists_lem_146 O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem polynomial_rings_eq_zero_lem_272 : (forms ℚ 1).IsMvpolyPolyValExistsPred4 0 (mvpolyPolyDef_1408 1) (fun _ : Unit => mvpolyPolyDef_148) := by
  intro O b hO _ _
  have hb : b = 0 ∨ b = polynomialRingsDef_636 0 ∨ b = IsPolynomialRingsExistsPred260 0 := by
    rcases abs_exists_lem_192 b with h | ⟨a, h⟩ | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h, Fin.fin_one_eq_zero a]))
    · exact Or.inr (Or.inr (by rw [h, Fin.fin_one_eq_zero a]))
  obtain ⟨n, hn⟩ := core_arithmetic_le_of_prime_lem_10 O hO hb
  exact ⟨(), List.replicate n (artinGaloisDef_180 1 0), fun D hD a' =>
    (List.eq_of_mem_replicate hD) ▸ artin_galois_mem_lem_1170 0 a', hn⟩

def polyIrredDef : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1

theorem poly_irred_deg_eq_lem : Irreducible polyIrredDef := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · have h : polyIrredDef.natDegree = 2 := by unfold polyIrredDef; compute_degree!
    rw [h]
    decide
  · have h : x ^ 2 - 3 * x + 1 = 0 := by simpa [polyIrredDef] using hx
    have hsq : IsSquare (5 : ℚ) := ⟨2 * x - 3, by linear_combination (-4) * h⟩
    have h5 : IsSquare (5 : ℤ) := by simpa using (Rat.isSquare_iff.1 hsq).1
    obtain ⟨r, hr⟩ := h5
    have h1 : r ≤ 2 := by nlinarith
    have h2 : -2 ≤ r := by nlinarith
    interval_cases r <;> norm_num at hr

instance : Fact (Irreducible polyIrredDef) := ⟨poly_irred_deg_eq_lem⟩

theorem poly_eq_zero_lem_40 : AdjoinRoot.root polyIrredDef * (3 - AdjoinRoot.root polyIrredDef) = 1 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of polyIrredDef) (AdjoinRoot.root polyIrredDef)
      (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1) = 0 := AdjoinRoot.eval₂_root polyIrredDef
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
  rw [map_ofNat] at h
  linear_combination -h

def wittSubspaceDef_788 : (AdjoinRoot polyIrredDef)ˣ := Units.mkOfMulEqOne _ _ poly_eq_zero_lem_40

def polynomialRingsDef_860 : Fin (1 + 1 + 1) → AdjoinRoot polyIrredDef := combinatorics_graph_eq_of_finrank_lem fun _ => wittSubspaceDef_788

theorem polynomial_rings_eq_lem_4054 : polynomialRingsDef_860 0 = 1 := polynomial_rings_eq_zero_lem_320 _

theorem polynomial_rings_eq_lem_5458 : polynomialRingsDef_860 (polynomialRingsDef_636 0) = AdjoinRoot.root polyIrredDef := polynomial_rings_eq_lem_1220 _ _

theorem mvpoly_poly_eq_lem_36 : polynomialRingsDef_860 (IsPolynomialRingsExistsPred260 0) = 3 - AdjoinRoot.root polyIrredDef := by
  rw [polynomialRingsDef_860, polynomial_rings_eq_lem_5932]
  exact inv_eq_of_mul_eq_one_right poly_eq_zero_lem_40

def mvpolyPolyDef_10 (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : MvPolynomial (Fin (1 + 1 + 1)) ℚ :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X 0 ^ (p.totalDegree - d) * homogeneousComponent d p

theorem polynomial_rings_le_of_poly_lem (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) :
    (mvpolyPolyDef_10 p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have h := ((isHomogeneous_X ℚ (0 : Fin (1 + 1 + 1))).pow (p.totalDegree - d)).mul
    (homogeneousComponent_isHomogeneous d p)
  rwa [one_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))] at h

theorem artin_galois_eq_of_mvpoly_poly_lem_270 {L : Type} [CommRing L] [Algebra ℚ L] {x : Fin (1 + 1 + 1) → L} (hx : x 0 = 1)
    (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : aeval x (mvpolyPolyDef_10 p) = aeval x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [mvpolyPolyDef_10, map_sum, map_mul, map_pow, aeval_X, hx, one_pow, one_mul]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_18 {p : MvPolynomial (Fin (1 + 1 + 1)) ℚ} (hp : aeval (mvpolyPolyDef_1408 1) p = 0) :
    aeval polynomialRingsDef_860 p = 0 := by
  have h : aeval (mvpolyPolyDef_1408 1) (mvpolyPolyDef_10 p) = 0 := by
    rw [artin_galois_eq_of_mvpoly_poly_lem_270 (x := mvpolyPolyDef_1408 1) (polynomial_rings_eq_zero_lem_320 _), hp]
  rw [← artin_galois_eq_of_mvpoly_poly_lem_270 (x := polynomialRingsDef_860) polynomial_rings_eq_lem_4054]
  exact artin_galois_eq_zero_of_mvpoly_poly_lem_92 (polynomial_rings_le_of_poly_lem p) h _

theorem mvpoly_poly_ideal_eq_zero_lem_6 : aeval polynomialRingsDef_860 mvpolyPolyDef_148 = 0 := by
  simp only [mvpolyPolyDef_148, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, polynomial_rings_eq_lem_4054,
    polynomial_rings_eq_lem_5458, mvpoly_poly_eq_lem_36]
  ring

abbrev mvpolyPolyIdealDef_154 : Ideal (MvPolynomial (Fin (1 + 1 + 1)) ℚ) :=
  RingHom.ker (aeval (R := ℚ) (mvpolyPolyDef_1408 1)) ⊔ Ideal.span {mvpolyPolyDef_148}

theorem poly_ideal_le_lem : mvpolyPolyIdealDef_154 ≤ RingHom.ker (aeval (R := ℚ) polynomialRingsDef_860) :=
  sup_le (fun _ hp => RingHom.mem_ker.2 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_18 (RingHom.mem_ker.1 hp)))
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (RingHom.mem_ker.2 mvpoly_poly_ideal_eq_zero_lem_6)))

def polyDef_102 (l : Fin (1 + 1 + 1)) : Polynomial ℚ :=
  if l = polynomialRingsDef_636 0 then Polynomial.X else if l = IsPolynomialRingsExistsPred260 0 then 3 - Polynomial.X else 1

theorem mvpoly_poly_le_lem_340 : RingHom.ker (aeval (R := ℚ) polynomialRingsDef_860) ≤ mvpolyPolyIdealDef_154 := by
  intro p hp
  rw [RingHom.mem_ker] at hp
  let σ : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (1 + 1 + 1)) ℚ := Polynomial.aeval (X (polynomialRingsDef_636 0))
  let m := Ideal.Quotient.mk mvpolyPolyIdealDef_154
  have det_exists_lem_30 : ∀ q, aeval (mvpolyPolyDef_1408 1) q = 0 → m q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (RingHom.mem_ker.2 hq))
  have hg0 : mvpolyPolyDef_1408 1 0 = 1 := polynomial_rings_eq_zero_lem_320 _
  have hgu : mvpolyPolyDef_1408 1 (polynomialRingsDef_636 0) = mvpolyPolyDef_258 1 0 := polynomial_rings_eq_lem_1220 _ _
  have h_step_hyp_15664 : mvpolyPolyDef_1408 1 (IsPolynomialRingsExistsPred260 0) = (mvpolyPolyDef_258 1 0 : MvpolyPolyStruct318 1)⁻¹ := polynomial_rings_eq_lem_5932 _ _
  have h0 : m (X 0) = 1 := by
    have := det_exists_lem_30 (X 0 - 1) (by simp [hg0])
    rwa [map_sub, map_one, sub_eq_zero] at this
  have huv : m (X (polynomialRingsDef_636 0)) * m (X (IsPolynomialRingsExistsPred260 0)) = 1 := by
    have := det_exists_lem_30 (X (polynomialRingsDef_636 0) * X (IsPolynomialRingsExistsPred260 0) - 1) (by simp [hgu, h_step_hyp_15664, (mvpolyPolyDef_258 1 0).ne_zero])
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  have hs : m (X (polynomialRingsDef_636 0)) + m (X (IsPolynomialRingsExistsPred260 0)) - 3 * m (X 0) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span rfl) : mvpolyPolyDef_148 ∈ mvpolyPolyIdealDef_154)
    rwa [mvpolyPolyDef_148, show (C 3 : MvPolynomial (Fin (1 + 1 + 1)) ℚ) = 3 from map_ofNat C 3, map_sub, map_add,
      map_mul, map_ofNat] at this
  have schemes_curves_eq_lem_3492 : (Ideal.Quotient.mkₐ ℚ mvpolyPolyIdealDef_154).comp (σ.comp (aeval polyDef_102)) = Ideal.Quotient.mkₐ ℚ mvpolyPolyIdealDef_154 := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hvu : IsPolynomialRingsExistsPred260 (0 : Fin 1) ≠ polynomialRingsDef_636 0 := by decide
    rcases abs_exists_lem_192 l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [AlgHom.comp_apply, aeval_X, polyDef_102, if_neg (polynomial_rings_ne_zero_lem_452 0).symm,
        if_neg (polynomial_rings_ne_zero_lem_34 0).symm, map_one, Ideal.Quotient.mkₐ_eq_mk]
      exact h0.symm
    · obtain rfl := Fin.fin_one_eq_zero i
      simp [σ, polyDef_102]
    · obtain rfl := Fin.fin_one_eq_zero i
      have hc : polyDef_102 (IsPolynomialRingsExistsPred260 0) = 3 - Polynomial.X := by simp [polyDef_102, hvu]
      simp only [AlgHom.comp_apply, aeval_X, hc, Ideal.Quotient.mkₐ_eq_mk, σ, map_sub, map_ofNat, Polynomial.aeval_X]
      linear_combination -hs - 3 * h0
  have hp' : m p = m (σ (aeval polyDef_102 p)) := by
    have := congrArg (fun f => f p) schemes_curves_eq_lem_3492
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this.symm
  have hσ : ∀ q, aeval polynomialRingsDef_860 (σ q) = AdjoinRoot.mk polyIrredDef q := fun q => by
    change aeval polynomialRingsDef_860 (Polynomial.aeval (X (polynomialRingsDef_636 0)) q) = _
    rw [← Polynomial.aeval_algHom_apply, aeval_X, polynomial_rings_eq_lem_5458]
    exact AdjoinRoot.aeval_eq q
  have hdiff : aeval polynomialRingsDef_860 (p - σ (aeval polyDef_102 p)) = 0 :=
    RingHom.mem_ker.1 (poly_ideal_le_lem (Ideal.Quotient.eq.1 hp'))
  rw [map_sub, hp, zero_sub, neg_eq_zero, hσ, AdjoinRoot.mk_eq_zero] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have hq : m (σ polyIrredDef) = 0 := by
    simp only [polyIrredDef, σ, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat,
      map_one]
    linear_combination m (X (polynomialRingsDef_636 0)) * hs - huv + 3 * m (X (polynomialRingsDef_636 0)) * h0
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  rw [hp', hr, map_mul, map_mul, hq, zero_mul]

theorem polynomial_rings_eq_lem_3052 : (forms ℚ 1).CombinatoricsGraphNs10 (mvpolyPolyDef_1408 1) mvpolyPolyDef_148 := by
  intro b hb _
  obtain rfl := polynomial_rings_iff_lem_220.1 hb
  have hξ : (fun l => mvpolyPolyDef_1408 1 l / mvpolyPolyDef_1408 1 0) = mvpolyPolyDef_1408 1 := by
    funext l
    rw [show mvpolyPolyDef_1408 1 0 = 1 from polynomial_rings_eq_zero_lem_320 _, div_one]
  rw [hξ]
  change mvpolyPolyIdealDef_154.IsRadical
  rw [le_antisymm poly_ideal_le_lem mvpoly_poly_le_lem_340]
  exact (RingHom.ker_isPrime _).isRadical

end divisor

end PolynomialRingsDivisorNs

open PolynomialRingsDivisorNs in
theorem polynomial_rings_prop_lem_434 (k : Type) [Field k] (t : ℕ) (G : (forms k t).PolynomialRingsNs1508)
    (hG : ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.CoreArithmeticNs62 L ≃+ Additive (Fin t → Lˣ),
      ∀ P w, e P = .ofMul w ↔ P.ConvexMeasureNs74 (combinatorics_graph_eq_of_finrank_lem w)) : G.IsSubmodulePrimeSubmoduleExistsPred := by
  refine ⟨∅, fun L _ _ O _ n P x y hn hx hy ⟨o, ho, _, h_mem_hyp_2612⟩ => ?_⟩
  obtain rfl := polynomial_rings_iff_lem_220.1 ho
  obtain ⟨e, he⟩ := hG L
  have hP : P.ConvexMeasureNs74 (combinatorics_graph_eq_of_finrank_lem (Additive.toMul (e P))) := (he P _).1 rfl
  have h_le_hyp_10786 : (n • P).ConvexMeasureNs74 (combinatorics_graph_eq_of_finrank_lem (Additive.toMul (e P) ^ n)) :=
    (he _ _).1 (by rw [map_nsmul, ofMul_pow, ofMul_toMul])
  obtain ⟨c, hc, rfl⟩ := hP.artin_galois_ne_zero_lem_280 hx
  obtain ⟨d, hd, rfl⟩ := h_le_hyp_10786.artin_galois_ne_zero_lem_280 hy
  refine ⟨0, polynomial_rings_iff_lem_220.2 rfl, by simpa using hc, fun l => ?_⟩
  have hl := h_mem_hyp_2612 l
  rw [polynomial_rings_eq_lem_6196 hd _ (polynomial_rings_eq_zero_lem_320 _), polynomial_rings_ne_zero_lem_500] at hl
  rw [polynomial_rings_eq_lem_6196 hc _ (polynomial_rings_eq_zero_lem_320 _)]
  exact val_ne_zero_lem_2 O hn hl

open PolynomialRingsDivisorNs in
theorem polynomial_rings_eq_lem_3342 : ∃ ξ : Fin (1 + 1 + 1) → MvpolyPolyStruct318 1, (forms ℚ 1).IsMvpolyPolyEqZeroPred 0 ξ ∧
    mvpolyPolyDef_148.IsHomogeneous 1 ∧ (forms ℚ 1).CombinatoricsGraphNs10 ξ mvpolyPolyDef_148 ∧
    (forms ℚ 1).IsMvpolyPolyValExistsPred4 0 ξ (fun _ : Unit => mvpolyPolyDef_148) :=
  ⟨mvpolyPolyDef_1408 1, artin_galois_eq_lem_10544 1, val_exists_lem_10, polynomial_rings_eq_lem_3052, polynomial_rings_eq_zero_lem_272⟩

end Corollaries.LogCotangent
