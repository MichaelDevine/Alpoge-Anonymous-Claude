import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart4
import Proofs.WittSubspace.WittSubspaceNs882PolynomialRingsLe
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.PolynomialRingsNs1992IdealLe74

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882

private abbrev polynomialRingsDef_512 (K : Type) [Field K] {r n : ℕ} (S : Set (ConvexMeasureNs106 (primeDef_54 r n))) :
    Subalgebra K (CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 r n)) (primeDef_54 r n)) :=
  (MvPolynomial.mapAlgHom (σ := ConvexMeasureNs106 (primeDef_54 r n)) (supported K S).val).range

private theorem polynomial_rings_mem_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ}
    {S : Set (ConvexMeasureNs106 (primeDef_54 r n))}
    (hS : CoreArithmeticValuesNs S) {u : ConvexMeasureNs106 (primeDef_54 r n)} (hu : u ∈ S) :
    core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K (X u) ∈ polynomialRingsDef_512 K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ polynomialRingsDef_512 K S := fun t ht =>
    ⟨C ⟨X t, mvpoly_poly_supp_mem_lem_20 ht⟩, by simp⟩
  have hX : ∀ t, (X t : CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 r n)) (primeDef_54 r n)) ∈ polynomialRingsDef_512 K S :=
      fun t => ⟨X t, by simp⟩
  have hc : sumDef_32 p K u ∈ polynomialRingsDef_512 K S :=
    witt_subspace_mem_lem_276 u (polynomialRingsDef_512 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K (X u) = sumDef_32 p K u + C (X u) + X u := by rw [sumDef_32]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem supp_le_lem_4 : IsPrimeSuppMemPred2 := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (polynomialRingsDef_512 K S).comap (core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact polynomial_rings_mem_of_prime_lem_6 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K F := hG
  change ((core_arithmetic_eq_of_prime_lem_4 p (primeDef_54 r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end Arithmetic2.PolynomialRingsNs1992

end

end

section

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
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial,
          coeff_monomial]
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

private theorem sum_eq_lem_500 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (a : CombinatoricsGraphNs4 dep) :
    weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) a = ∑ l, absDef_436 p a l := by
  simp only [absDef_436, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem polynomial_rings_eq_lem_6222 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {a b c : CombinatoricsGraphNs4 dep}
    (h : absDef_436 p b = absDef_436 p a + absDef_436 p c) :
    weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) b =
      weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) a + weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) c := by
  rw [sum_eq_lem_500, sum_eq_lem_500, sum_eq_lem_500, h, ← Finset.sum_add_distrib]
  rfl

private theorem polynomial_rings_le_lem_1306 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : CombinatoricsGraphNs4 dep}
    {u : ConvexMeasureNs106 dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ absDef_436 p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : ConvexMeasureNs106 dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [absDef_436] using h

private theorem witt_subspace_eq_lem_458 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : ConvexMeasureNs106 dep) (l : ι) :
    absDef_436 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [absDef_436, weight_single]

private theorem polynomial_rings_eq_of_prime_supp_lem {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type}
    [Field K]
    {I a : CombinatoricsGraphNs4 dep} {v : ConvexMeasureNs106 dep} (ha : a ∈ (D p K I (X v)).support) :
    absDef_436 p (Finsupp.single v 1) = absDef_436 p a + absDef_436 p I := by
  obtain ⟨b, hb, e⟩ := supp_exists_lem_6 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def mvpolyPolyPrimeDef_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (ConvexMeasureNs106 dep)) :
    CoreArithmeticNs16 K dep →ₐ[K] MvPolynomial {v // v ∉ S} (CoreArithmeticNs16 K dep) :=
  ((killCompl (R := CoreArithmeticNs16 K dep) Subtype.val_injective).restrictScalars K).comp (core_arithmetic_eq_of_prime_lem_4 p dep K)

private theorem coeff_eq_of_prime_lem_24 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (ConvexMeasureNs106 dep)) (Q : CoreArithmeticNs16 K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (mvpolyPolyPrimeDef_12 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  coeff_eq_of_mvpoly_poly_lem_8 _ _ _

theorem polynomial_rings_mem_lem_288 : IsMvpolyPolyPrimeExistsPred42 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨mvpolyPolyPrimeDef_12 p K S, ⟨fun v core_arithmetic_eq_lem_15176 => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩,
      coeff_eq_of_prime_lem_24 S⟩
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
      have h1 := le_weight_of_ne_zero' (fun v : ConvexMeasureNs106 (primeDef_54 r n) => p ^ v.1.2)
          (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_eq_of_prime_lem_24] at ha
    obtain ⟨b, hb, e⟩ := supp_exists_lem_6 ha
    rw [← matrix_linear_eq_lem_7436, ← polynomial_rings_eq_lem_6222 p e]
    exact hQ b hb

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private theorem supp_mem_of_mvpoly_poly_lem_10 {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem polynomial_rings_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : ConvexMeasureNs106 (primeDef_54 r n)} (core_arithmetic_eq_lem_15176 : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * val_iff_lem_160 p v ≤ val_iff_lem_160 p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [val_iff_lem_160, primeDef_54, core_arithmetic_eq_lem_15176, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem polynomial_rings_le_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : ConvexMeasureNs106 (primeDef_54 r n)} {a : CombinatoricsGraphNs4 (primeDef_54 r n)}
    (ha : a y ≠ 0) : val_iff_lem_160 p y ≤ deg_ne_lem p 1 a := by
  have h := witt_subspace_le_lem_1044 (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, PolynomialRingsNs1992.polynomial_rings_eq_lem_1690] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := PolynomialRingsNs1992.witt_subspace_le_lem_214 (p := p) (a.erase y)
  have h3 := witt_subspace_le_lem_354 (p := p) y
  nlinarith

theorem polynomial_rings_eq_lem_814 : IsPolynomialRingsEqPred310 := by
  intro deriv_sum_eq_of_coeff_lem dvd two ext pow h_step_hyp_62628 h_step_hyp_54556 matrix_eq_lem_630 p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ h_le_hyp_10204 he hp h_step_hyp_35970
  classical
  by_contra hnot
  let M : Submonoid (CoreArithmeticNs16 K (primeDef_54 r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (IsIdealSuppAbsExistsPred p (c + 2 * δ) Q : Set (CoreArithmeticNs16 K (primeDef_54 r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx h_step_hyp_48178 => hnot ⟨x, hx, h_step_hyp_48178.2, h_step_hyp_48178.1⟩
  obtain ⟨q, hq, h_le_hyp_14648, h_dvd_hyp_212⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 h_dvd_hyp_212 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, h_step_hyp_14068, hRS, h_step_hyp_28772, h_deg_hyp_20⟩ := pow p K r m S Q c γ δ e hS hQ hδ h_le_hyp_10204 he h_step_hyp_35970
  have h_step_hyp_15776 : IsIdealPrimePropPred p q (ρ * δ) R := by
    refine h_step_hyp_62628 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ h_step_hyp_28772
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact h_le_hyp_14648
  have h_step_hyp_35234 : R ∈ IsSubmoduleAbsLePred p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have artin_galois_eq_lem_4406 : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have h_le_hyp_480 : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast artin_galois_eq_lem_4406
    exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h_deg_hyp_20 a ha).trans h_le_hyp_480
  obtain ⟨F, h_irred_hyp_84, h_step_hyp_46990, h_step_hyp_5102⟩ := h_step_hyp_54556 p K r (m + 1) q R (ρ * δ) hq h_step_hyp_14068 h_step_hyp_35234 h_step_hyp_15776
  have hF0 : F ≠ 0 := h_irred_hyp_84.ne_zero
  have h_mem_hyp_3848 : F ∈ supported K S := dvd _ K S F R h_step_hyp_14068 hRS h_step_hyp_46990
  have coeff_ne_zero_of_val_lem : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2
      (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_mem_hyp_926 : F ∈ q := by
    obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
    have h := h_step_hyp_5102 a ha 0 (by
      rw [PolynomialRingsNs1992.prime_supp_sum_eq_zero_lem]
      exact div_nonneg (PolynomialRingsNs1992.witt_subspace_le_lem_214 a) hp0.le)
    rwa [witt_subspace_eq_lem_1384, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F h_mem_hyp_926 (supp_mem_of_mvpoly_poly_lem_10 h_mem_hyp_3848 h))
  obtain ⟨v, abs_sum_le_lem_246, h_ne_zero_hyp_1506⟩ := matrix_eq_lem_630 p K r (m + 1) F h_irred_hyp_84
  set G := D p K (Finsupp.single v 1) F with hG
  have h_step_hyp_42908 : deg_ne_lem p 1 (Finsupp.single v 1) = val_iff_lem_160 p v := by
    rw [PolynomialRingsNs1992.polynomial_rings_eq_lem_1690, Nat.cast_one, one_mul]
  have h_card_hyp_48 : G ∈ q := by
    refine h_step_hyp_5102 a ha _ ?_
    rw [h_step_hyp_42908, le_div_iff₀ hp0, mul_comm]
    exact (polynomial_rings_le_of_prime_lem_10 abs_sum_le_lem_246 hy).trans (polynomial_rings_le_of_prime_lem_8 hay)
  have h_step_hyp_45194 : G ∈ supported K S := deriv_sum_eq_of_coeff_lem p K r (m + 1) S hS _ F h_mem_hyp_3848
  have h_le_hyp_14450 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' coeff_ne_zero_of_val_lem (deg_ne_lem p 1)
    have h_le_hyp_6994 : F ∈ IsSubmoduleAbsLePred p _ K 1 (F.support.sup' coeff_ne_zero_of_val_lem (deg_ne_lem p 1)) :=
      supp_iff_lem_50.2 fun b hb => Finset.le_sup' (deg_ne_lem p 1) hb
    have h_le_hyp_14222 := witt_subspace_mem_lem_516 (Finsupp.single v 1) h_le_hyp_6994
    have h_ne_zero_hyp_280 : H ≠ 0 := by
      rintro rfl
      exact h_ne_zero_hyp_1506 (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_ne_zero_hyp_280)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * val_iff_lem_160 p u) F H a₁ ha₁ b hb).2
    change deg_ne_lem p 1 a₁ + deg_ne_lem p 1 b ≤ deg_ne_lem p 1 d at hle
    rw [← hH] at hd
    have h_le_hyp_7622 := supp_iff_lem_50.1 h_le_hyp_14222 d hd
    rw [h_step_hyp_42908, ht] at h_le_hyp_7622
    have := PolynomialRingsNs1992.witt_subspace_le_lem_214 (p := p) b
    have := witt_subspace_le_lem_354 (p := p) v
    linarith
  obtain ⟨H, h_step_hyp_55026, h_ne_zero_hyp_280, h_step_hyp_10084⟩ := two _ K S y F G h_irred_hyp_84 h_mem_hyp_3848 h_step_hyp_45194 h_le_hyp_14450
  have h_le_hyp_4384 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h_mem_hyp_926, h_card_hyp_48⟩)) h_step_hyp_55026
  exact h_ne_zero_hyp_280 (hout H h_le_hyp_4384 h_step_hyp_10084)

end Arithmetic2.PolynomialRingsNs1992

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private def absDef_438 (r m : ℕ) :
    ({v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0}ᶜ : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [primeDef_54] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [primeDef_54]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, core_arithmetic_eq_lem_15176⟩ := v
    have h₂ : j ≠ 0 := core_arithmetic_eq_lem_15176
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem ncard_abs_eq_zero_lem_4 (r m : ℕ) :
    ({v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0}ᶜ : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (absDef_438 r m), Nat.card_prod, Nat.card_fin,
      Nat.card_fin]

private theorem abs_ne_zero_lem_152 (r m : ℕ) : CoreArithmeticValuesNs {v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0} := by
  intro v core_arithmetic_eq_lem_15176 u _ hu
  simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
  omega

private theorem polynomial_rings_prop_of_abs_lem_48 {r m : ℕ} {S : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))} (hS : CoreArithmeticValuesNs S)
    {y : ConvexMeasureNs106 (primeDef_54 r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) :
        CoreArithmeticValuesNs (S \ {y}) := by
  intro v core_arithmetic_eq_lem_15176 u hu₁ hu₂
  refine ⟨hS v core_arithmetic_eq_lem_15176.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨core_arithmetic_eq_lem_15176.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact core_arithmetic_eq_lem_15176.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem ncard_abs_eq_zero_of_prime_lem (h_step_hyp_35236 : IsPrimeNcardNeZeroPred) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : CoreArithmeticNs16 K (primeDef_54 r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ IsSubmoduleAbsLePred p _ K 1 γ)
        (hδ : 0 < δ)
    (h_le_hyp_10204 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))) (c : ℝ), CoreArithmeticValuesNs S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → SchemesCurvesNs516 (IsIdealSuppAbsExistsPred p c Q) S →
      SchemesCurvesNs516 (IsIdealSuppAbsExistsPred p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ h_eq_hyp_9666
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using h_eq_hyp_9666
  | succ n ih =>
    intro S c hS hsub hn hc h_eq_hyp_9666
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have coeff_ne_zero_of_val_lem : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2)
        (hfin.toFinset_nonempty.mpr coeff_ne_zero_of_val_lem)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have h_log_hyp_54 : ∀ v ∈ S \ {v : ConvexMeasureNs106 (primeDef_54 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v core_arithmetic_eq_lem_15176 =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr core_arithmetic_eq_lem_15176)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega))
          (Nat.pow_le_pow_right he0 (by omega))) hp
    have core_arithmetic_exists_lem_630 := h_step_hyp_35236 p K r m S y Q c γ δ e hS hy0 hγ hδ h_le_hyp_10204 he hpk h_eq_hyp_9666
    have h_step_hyp_35856 := Set.ncard_add_ncard_compl S
    have h_card_hyp_80 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have h_lt_hyp_2038 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (polynomial_rings_prop_of_abs_lem_48 hS hy0 h_log_hyp_54)
      (fun v core_arithmetic_eq_lem_15176 => ⟨hsub core_arithmetic_eq_lem_15176, by rintro rfl; exact hy0 core_arithmetic_eq_lem_15176⟩) hn' (by omega) core_arithmetic_exists_lem_630
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem polynomial_rings_eq_lem_6176 : IsPolynomialRingsEqPred214 := by
  intro deriv_coeff_nat_deg_le_lem_6 h_step_hyp_35236 p _ K _ _ _ r m Q γ δ e hQ hγ hδ h_le_hyp_10204 he hp
  have hstart : SchemesCurvesNs516 (IsIdealSuppAbsExistsPred p 0 Q) (Set.univ : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [deg_ne_lem], by rw [witt_subspace_eq_lem_1384]; rfl⟩,
        hQ, by simp [MvPolynomial.supported_univ]⟩
  have h_eq_hyp_9666 := ncard_abs_eq_zero_of_prime_lem h_step_hyp_35236 p K r m Q γ δ e hγ hδ h_le_hyp_10204 he hp (r * m) Set.univ 0
      (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, ncard_abs_eq_zero_lem_4]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, IsPolyCoeffNatDegLePred6⟩ :=
    deriv_coeff_nat_deg_le_lem_6 p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e
        (abs_ne_zero_lem_152 r m) hγ hδ h_le_hyp_10204 he h_eq_hyp_9666
  rw [ncard_abs_eq_zero_lem_4] at IsPolyCoeffNatDegLePred6
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, IsPolyCoeffNatDegLePred6⟩

end Arithmetic2.PolynomialRingsNs1992

end

end
