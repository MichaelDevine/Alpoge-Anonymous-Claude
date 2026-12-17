import Proofs.MvPolynomial.MvpolyEq2
import Proofs.IntermediateField.IntermediateFieldValuationDerivation24
import Proofs.Galois.GaloisIntermediateFieldValuationEq
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomEq2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly36
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial AuxNs IntermediateField
noncomputable section

def AuxNs152 (q : ValuationSubring aux_sym_7787 → Prop) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m →
  ∀ V : ValuationSubring aux_sym_7787, V.valuation (p : aux_sym_7787) < 1 → q V
def mvpolyCoeffDef_13 {σ : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ aux_sym_7787) : Prop := ∀ m, P.coeff m ∈ V
theorem eq_of_prime_lem_95 (V : ValuationSubring aux_sym_7787) (p n : ℕ) (hp : p.Prime)
    (aux_sym_6589 : V.valuation (p : aux_sym_7787) < 1) (hn : ¬ p ∣ n) : V.valuation (n : aux_sym_7787) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  have h1 : ((p : ℤ) * Nat.gcdA p n + n * Nat.gcdB p n) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hc]; simp
  have hle : ∀ z : ℤ, V.valuation (z : aux_sym_7787) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hn1 : V.valuation (n : aux_sym_7787) ≤ 1 := by exact_mod_cast hle n
  by_contra aux_sym_8036
  have hlt : V.valuation (n : aux_sym_7787) < 1 := lt_of_le_of_ne hn1 aux_sym_8036
  have h2 : (1 : aux_sym_7787) = p * (Nat.gcdA p n : aux_sym_7787) + n * (Nat.gcdB p n : aux_sym_7787) := by
    exact_mod_cast h1.symm
  have key : V.valuation ((p : aux_sym_7787) * (Nat.gcdA p n : aux_sym_7787) + n * (Nat.gcdB p n : aux_sym_7787)) < 1 := by
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) aux_sym_6589
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  rw [← h2, map_one] at key
  exact lt_irrefl _ key

theorem eq_of_prime_lem_147 (V : ValuationSubring aux_sym_7787) (p l : ℕ) (hp : p.Prime) (hl : l.Prime)
    (aux_sym_6589 : V.valuation (p : aux_sym_7787) < 1) (h_step_756 : V.valuation (l : aux_sym_7787) < 1) : l = p := by
  by_contra h
  have hnd : ¬ p ∣ l := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm
  have := eq_of_prime_lem_95 V p l hp aux_sym_6589 hnd
  rw [this] at h_step_756
  exact lt_irrefl _ h_step_756

theorem prime_lt_lem_5 (c : aux_sym_7787) : ∃ d : ℕ, 0 < d ∧ ∀ (V : ValuationSubring aux_sym_7787) (p : ℕ),
    p.Prime → ¬ p ∣ d → V.valuation (p : aux_sym_7787) < 1 → c ∈ V := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_7787).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun V p hp hpd aux_sym_6589 => ?_⟩
  have hint : IsIntegral V (y • c) := hy.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hmem : (y : aux_sym_7787) * c ∈ V := by
    rw [← zsmul_eq_mul, ← hz]; exact z.2
  have hy1 : V.valuation (y : aux_sym_7787) = 1 := by
    have hu := eq_of_prime_lem_95 V p y.natAbs hp aux_sym_6589 hpd
    rcases Int.natAbs_eq y with h | h
    · rw [h, Int.cast_natCast]; exact hu
    · rw [h, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact hu
  have := (V.valuation_le_one_iff _).2 hmem
  rw [map_mul, hy1, one_mul] at this
  exact (V.valuation_le_one_iff _).1 this
theorem AuxNs152.aux_decl_400 {q q'} (h : AuxNs152 q) (h' : AuxNs152 q') : AuxNs152 fun V => q V ∧ q' V := by
  obtain ⟨m, hm0, hm⟩ := h
  obtain ⟨m', h_step_54061, hm'⟩ := h'
  refine ⟨m * m', Nat.mul_pos hm0 h_step_54061, fun p hp hd V aux_sym_6589 => ⟨?_, ?_⟩⟩
  · exact hm p hp (fun h => hd (dvd_mul_of_dvd_left h _)) V aux_sym_6589
  · exact hm' p hp (fun h => hd (dvd_mul_of_dvd_right h _)) V aux_sym_6589
theorem AuxNs152.all {ι : Type} [Finite ι] {q : ι → _} (h : ∀ i, AuxNs152 (q i)) : AuxNs152 fun V => ∀ i, q i V := by
  cases nonempty_fintype ι
  choose m hm0 hm using h
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm0 i), fun p hp hd V aux_sym_6589 i => ?_⟩
  exact hm i p hp (fun h => hd (h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V aux_sym_6589
theorem AuxNs152.aux_sym_6371 {σ : Type} (P : MvPolynomial σ aux_sym_7787) : AuxNs152 fun V => mvpolyCoeffDef_13 V P := by
  choose d aux_sym_6653 hd using prime_lt_lem_5
  refine ⟨∏ m ∈ P.support, d (P.coeff m), Finset.prod_pos (fun m _ => aux_sym_6653 _), fun p hp hpd V aux_sym_6589 m => ?_⟩
  by_cases hm : m ∈ P.support
  · exact hd _ V p hp (fun h => hpd (h.trans (Finset.dvd_prod_of_mem _ hm))) aux_sym_6589
  · rw [MvPolynomial.notMem_support_iff.1 hm]; exact V.zero_mem
theorem AuxNs152.aux_sym_7269 (N : ℕ) : AuxNs152 fun V => ∀ p : ℕ, p.Prime → (p : aux_sym_8642 V) = 0 → N < p := by
  refine ⟨N.factorial, Nat.factorial_pos N, fun p hp hd V aux_sym_6589 l hl h_step_17229 => ?_⟩
  have h1 : IsLocalRing.residue V (l : V) = 0 := by rw [map_natCast]; exact h_step_17229
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1
  have h2 : V.valuation (l : aux_sym_7787) < 1 := by simpa using h1
  rw [eq_of_prime_lem_147 V p l hp hl aux_sym_6589 h2]
  exact not_le.1 (fun h => hd ((hp.dvd_factorial).2 h))
theorem aux_ne_lem_153 (V : ValuationSubring aux_sym_7787) (x : aux_sym_7787) (hx : x ≠ 0) (h : V.valuation x < 1) :
    V ≠ ⊤ := by
  rintro rfl
  have h1 : (⊤ : ValuationSubring aux_sym_7787).valuation x⁻¹ ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 trivial
  have h2 : (⊤ : ValuationSubring aux_sym_7787).valuation (x * x⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul] at h2
  have : (⊤ : ValuationSubring aux_sym_7787).valuation x * (⊤ : ValuationSubring aux_sym_7787).valuation x⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
  rw [h2] at this
  exact lt_irrefl _ this

theorem eventually_filter_ne_lem_3 {q} (h : ¬ AuxNs152 q) : ∃ V : ℕ → ValuationSubring aux_sym_7787, (∀ i, V i ≠ ⊤ ∧ ¬ q (V i)) ∧
    ∀ q', AuxNs152 q' → ∀ᶠ i in Filter.atTop, q' (V i) := by
  have key : ∀ i : ℕ, ∃ p : ℕ, p.Prime ∧ i < p ∧ ∃ V : ValuationSubring aux_sym_7787,
      V.valuation (p : aux_sym_7787) < 1 ∧ ¬ q V := by
    intro i
    have hi : ¬ ∀ p : ℕ, p.Prime → ¬ p ∣ i.factorial →
        ∀ V : ValuationSubring aux_sym_7787, V.valuation (p : aux_sym_7787) < 1 → q V :=
      fun H => h ⟨i.factorial, Nat.factorial_pos i, H⟩
    push Not at hi
    obtain ⟨p, hp, hpd, V, hV, hq⟩ := hi
    refine ⟨p, hp, ?_, V, hV, hq⟩
    by_contra hle
    push Not at hle
    exact hpd (Nat.dvd_factorial hp.pos hle)
  choose p hp hip V hV hq using key
  refine ⟨V, fun i => ⟨aux_ne_lem_153 (V i) (p i)
    (Nat.cast_ne_zero.2 (hp i).ne_zero) (hV i), hq i⟩, ?_⟩
  rintro q' ⟨m, hm, H⟩
  rw [Filter.eventually_atTop]
  refine ⟨m, fun i hi => H (p i) (hp i) ?_ (V i) (hV i)⟩
  intro hd
  have := Nat.le_of_dvd hm hd
  have := hip i
  omega

section
variable {σ : Type} [Fintype σ]
theorem coeff_eq_of_mvpoly_lem_37 {σ : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ aux_sym_7787) (m : σ →₀ ℕ) :
    (mvpolyCoeffSumDef_10 V P).coeff m = localRingDef_8 V (P.coeff m) := by
  classical
  unfold mvpolyCoeffSumDef_10
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp only [coeff_monomial, ↓reduceIte]
  · intro b _ hb
    simp only [coeff_monomial, hb, ↓reduceIte]
  · intro h
    simp only [coeff_monomial, ↓reduceIte]
    rw [notMem_support_iff.mp h]
    unfold localRingDef_8
    split_ifs with h0
    · exact map_zero (IsLocalRing.residue V)
    · rfl

theorem mvpoly_eq_of_coeff_lem_3 {σ : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ aux_sym_7787)
    (h : ∀ m, P.coeff m ∈ V) : ∃ P' : MvPolynomial σ V, map V.toSubring.subtype P' = P := by
  have : P ∈ Set.range (map (σ := σ) V.toSubring.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem local_ring_eq_of_mvpoly_lem_5 {σ : Type} (V : ValuationSubring aux_sym_7787) (P' : MvPolynomial σ V) :
    mvpolyCoeffSumDef_10 V (map V.toSubring.subtype P') = map (IsLocalRing.residue V) P' := by
  ext m
  rw [coeff_eq_of_mvpoly_lem_37, coeff_map, coeff_map]
  unfold localRingDef_8
  split_ifs with h
  · rfl
  · exact absurd (P'.coeff m).2 h

theorem ideal_local_ring_eq_of_mvpoly_lem {σ : Type} (V : ValuationSubring aux_sym_7787) (J : Ideal (MvPolynomial σ aux_sym_7787)) :
    mvpolyIdealCoeffDef_3 V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (σ := σ) V.toSubring.subtype) J) := by
  apply le_antisymm
  · rw [mvpolyIdealCoeffDef_3, Ideal.span_le]
    rintro _ ⟨P, ⟨aux_sym_5952, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := mvpoly_eq_of_coeff_lem_3 V P hV
    rw [local_ring_eq_of_mvpoly_lem_5]
    exact Ideal.mem_map_of_mem _ aux_sym_5952
  · rw [Ideal.map_le_iff_le_comap]
    intro P' hP'
    rw [Ideal.mem_comap, ← local_ring_eq_of_mvpoly_lem_5]
    apply Ideal.subset_span
    refine ⟨_, ⟨hP', fun m => ?_⟩, rfl⟩
    rw [coeff_map]
    exact (P'.coeff m).2

theorem iff_of_mvpoly_ideal_lem {V} {J : Ideal (MvPolynomial σ aux_sym_7787)} {Q} : Q ∈ mvpolyIdealCoeffDef_3 V J ↔ ∃ P ∈ J, mvpolyCoeffDef_13 V P ∧ mvpolyCoeffSumDef_10 V P = Q := by
  rw [ideal_local_ring_eq_of_mvpoly_lem, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  constructor
  · rintro ⟨P', hP', rfl⟩
    refine ⟨_, hP', fun m => ?_, local_ring_eq_of_mvpoly_lem_5 V P'⟩
    rw [coeff_map]
    exact (P'.coeff m).2
  · rintro ⟨P, aux_sym_5952, hV, rfl⟩
    obtain ⟨P', rfl⟩ := mvpoly_eq_of_coeff_lem_3 V P hV
    exact ⟨P', aux_sym_5952, (local_ring_eq_of_mvpoly_lem_5 V P').symm⟩
theorem mvpoly_alg_hom_eq_of_coeff_lem {τ : Type} (V : ValuationSubring aux_sym_7787) (Q : MvPolynomial τ aux_sym_7787)
    (h : ∀ m, Q.coeff m ∈ V) : ∃ aux_sym_4709 : MvPolynomial τ V, map (algebraMap V aux_sym_7787) aux_sym_4709 = Q := by
  classical
  refine ⟨∑ m ∈ Q.support, monomial m ⟨Q.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact Q.support_sum_monomial_coeff

theorem eq_of_mvpoly_ring_hom_lem_38 {τ R S : Type} [CommRing R] [CommRing S] (m : MonomialOrder τ) (f : R →+* S)
    (hf : Function.Injective f) (p : MvPolynomial τ R) : m.degree (map f p) = m.degree p := by
  classical
  simp only [MonomialOrder.degree, support_map_of_injective p hf]

theorem mvpoly_finset_ne_zero_of_ideal_lem_2 {τ : Type} [Finite τ] (m : MonomialOrder τ) (I : Ideal (MvPolynomial τ aux_sym_7787)) :
    ∃ (D : Finset (τ →₀ ℕ)) (G : (τ →₀ ℕ) → MvPolynomial τ aux_sym_7787),
      (∀ d ∈ D, G d ∈ I ∧ m.degree (G d) = d ∧ m.leadingCoeff (G d) = 1) ∧
      ∀ P ∈ I, P ≠ 0 → ∃ d ∈ D, d ≤ m.degree P := by
  classical
  let M : Set (τ →₀ ℕ) := {d | ∃ P ∈ I, P ≠ 0 ∧ m.degree P = d}
  let aux_sym_4418 : Set (MvPolynomial τ aux_sym_7787) := (fun s => monomial s (1 : aux_sym_7787)) '' M
  have hfg : (Submodule.span (MvPolynomial τ aux_sym_7787) aux_sym_4418).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs', h_step_26873⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  let ch : MvPolynomial τ aux_sym_7787 → (τ →₀ ℕ) := fun x => if h : x ∈ aux_sym_4418 then h.choose else 0
  have hch : ∀ x ∈ aux_sym_4418, ch x ∈ M ∧ monomial (ch x) (1 : aux_sym_7787) = x := by
    intro x hx
    simp only [ch, hx, ↓reduceDIte]
    exact hx.choose_spec
  let pick : (τ →₀ ℕ) → MvPolynomial τ aux_sym_7787 := fun d => if h : d ∈ M then h.choose else 0
  have h_step_46044 : ∀ d ∈ M, pick d ∈ I ∧ pick d ≠ 0 ∧ m.degree (pick d) = d := by
    intro d hd
    simp only [pick, hd, ↓reduceDIte]
    exact hd.choose_spec
  refine ⟨s'.image ch, fun d => (m.leadingCoeff (pick d))⁻¹ • pick d, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨h1, h2, h3⟩ := h_step_46044 _ (hch x (hs' hx)).1
    have hl : m.leadingCoeff (pick (ch x)) ≠ 0 := m.leadingCoeff_ne_zero_iff.2 h2
    have hreg : IsRegular (m.leadingCoeff (pick (ch x)))⁻¹ := IsRegular.of_ne_zero (inv_ne_zero hl)
    have aux_sym_8921 := m.degree_smul_of_isRegular hreg (f := pick (ch x))
    refine ⟨Submodule.smul_of_tower_mem _ _ h1, aux_sym_8921.trans h3, ?_⟩
    rw [MonomialOrder.leadingCoeff, aux_sym_8921, coeff_smul, ← MonomialOrder.leadingCoeff, smul_eq_mul,
      inv_mul_cancel₀ hl]
  · intro P hP hP0
    have hM : m.degree P ∈ M := ⟨P, hP, hP0, rfl⟩
    have hmem : monomial (m.degree P) (1 : aux_sym_7787) ∈ Submodule.span (MvPolynomial τ aux_sym_7787) aux_sym_4418 :=
      Submodule.subset_span ⟨_, hM, rfl⟩
    rw [h_step_26873] at hmem
    have hle : Submodule.span (MvPolynomial τ aux_sym_7787) (s' : Set (MvPolynomial τ aux_sym_7787)) ≤
        Ideal.span ((fun s => monomial s (1 : aux_sym_7787)) '' ((s'.image ch : Finset (τ →₀ ℕ)) : Set (τ →₀ ℕ))) := by
      refine Submodule.span_le.2 fun x hx => Ideal.subset_span ?_
      refine ⟨ch x, ?_, (hch x (hs' hx)).2⟩
      simp only [Finset.coe_image]
      exact Set.mem_image_of_mem _ hx
    have h2 := mem_ideal_span_monomial_image.1 (hle hmem) (m.degree P) (by
      simp)
    obtain ⟨d, hd, h_step_27260⟩ := h2
    exact ⟨d, by simpa using hd, h_step_27260⟩

theorem mvpoly_ideal_eq_lem_16 {ι : Type} [Fintype ι] (g : ι → MvPolynomial σ aux_sym_7787) : AuxNs152 fun V => ∀ P ∈ Ideal.span (Set.range g), mvpolyCoeffDef_13 V P →
    ∃ c : ι → MvPolynomial σ aux_sym_7787, (∀ i, mvpolyCoeffDef_13 V (c i)) ∧ P = ∑ i, c i * g i := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  let m : MonomialOrder σ := MonomialOrder.lex
  obtain ⟨D, G, hG, aux_sym_2099⟩ := mvpoly_finset_ne_zero_of_ideal_lem_2 m (Ideal.span (Set.range g))
  have ha : ∀ d : D, ∃ a : ι → MvPolynomial σ aux_sym_7787, ∑ i, a i * g i = G d := fun d =>
    Ideal.mem_span_range_iff_exists_fun.1 (hG d d.2).1
  choose a ha using ha
  obtain ⟨N, hN, hq⟩ := AuxNs152.all (ι := D) (q := fun d V => mvpolyCoeffDef_13 V (G d) ∧ ∀ i, mvpolyCoeffDef_13 V (a d i))
    (fun d => AuxNs152.aux_decl_400 (AuxNs152.aux_sym_6371 _) (AuxNs152.all fun i => AuxNs152.aux_sym_6371 _))
  refine ⟨N, hN, fun p hp h_step_13302 V hV => ?_⟩
  have hV' := hq p hp h_step_13302 V hV
  intro P hP h_step_9001
  have hf : Function.Injective (algebraMap V aux_sym_7787) := FaithfulSMul.algebraMap_injective _ _
  choose aux_sym_1699 h_step_22868 using fun d : D => mvpoly_alg_hom_eq_of_coeff_lem V (G d) (hV' d).1
  choose aux_sym_7835 hav using fun (d : D) (i : ι) => mvpoly_alg_hom_eq_of_coeff_lem V (a d i) ((hV' d).2 i)
  obtain ⟨aux_sym_10993, h_step_22719⟩ := mvpoly_alg_hom_eq_of_coeff_lem V P h_step_9001
  have h_step_34960 : ∀ d : D, m.degree (aux_sym_1699 d) = d := fun d => by
    rw [← eq_of_mvpoly_ring_hom_lem_38 m _ hf, h_step_22868 d]; exact (hG d d.2).2.1
  have hunit : ∀ d : D, IsUnit (m.leadingCoeff (aux_sym_1699 d)) := by
    intro d
    have h1 : m.leadingCoeff (aux_sym_1699 d) = 1 := by
      apply hf
      rw [map_one, ← (hG d d.2).2.2, MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff, ← coeff_map,
        h_step_22868 d, h_step_34960 d, (hG d d.2).2.1]
    rw [h1]; exact isUnit_one
  obtain ⟨q, r, hqr, -, hr⟩ := m.div hunit aux_sym_10993
  have hsum : map (algebraMap V aux_sym_7787) (Finsupp.linearCombination (MvPolynomial σ V) aux_sym_1699 q) =
      ∑ d : D, map (algebraMap V aux_sym_7787) (q d) * G d := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, map_mul, h_step_22868 d]
  have h_step_44488 : P = ∑ d : D, map (algebraMap V aux_sym_7787) (q d) * G d + map (algebraMap V aux_sym_7787) r := by
    rw [← h_step_22719, hqr, map_add, hsum]
  have hr0 : map (algebraMap V aux_sym_7787) r = 0 := by
    by_contra aux_sym_8036
    have hI : map (algebraMap V aux_sym_7787) r ∈ Ideal.span (Set.range g) := by
      have : map (algebraMap V aux_sym_7787) r = P - ∑ d : D, map (algebraMap V aux_sym_7787) (q d) * G d := by
        rw [h_step_44488]; ring
      rw [this]
      refine Ideal.sub_mem _ hP (Ideal.sum_mem _ fun d _ => Ideal.mul_mem_left _ _ (hG d d.2).1)
    obtain ⟨d, hd, hle⟩ := aux_sym_2099 _ hI aux_sym_8036
    have h_step_23729 : r ≠ 0 := fun h => aux_sym_8036 (by rw [h, map_zero])
    rw [eq_of_mvpoly_ring_hom_lem_38 m _ hf] at hle
    exact hr _ (m.degree_mem_support h_step_23729) ⟨d, hd⟩ (by rw [h_step_34960]; exact hle)
  refine ⟨fun i => map (algebraMap V aux_sym_7787) (∑ d : D, q d * aux_sym_7835 d i), fun i n => ?_, ?_⟩
  · rw [coeff_map]; exact Subtype.prop _
  · rw [h_step_44488, hr0, add_zero]
    simp only [map_sum, map_mul, hav, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
theorem local_ring_eq_lem_27 (V : ValuationSubring aux_sym_7787) (a : aux_sym_7787) (h : a ∈ V) :
    localRingDef_8 V a = IsLocalRing.residue V ⟨a, h⟩ := by
  unfold localRingDef_8
  split_ifs
  rfl

theorem aux_eq_zero_lem_299 (V : ValuationSubring aux_sym_7787) : localRingDef_8 V 0 = 0 := by
  rw [local_ring_eq_lem_27 V 0 V.zero_mem]; exact map_zero (IsLocalRing.residue V)

theorem aux_eq_lem_4036 (V : ValuationSubring aux_sym_7787) : localRingDef_8 V 1 = 1 := by
  rw [local_ring_eq_lem_27 V 1 V.one_mem]; exact map_one (IsLocalRing.residue V)

theorem aux_eq_lem_6192 (V : ValuationSubring aux_sym_7787) (x c y : aux_sym_7787) (hx : x ∈ V) (hc : c ∈ V) (hy : y ∈ V)
    (h : localRingDef_8 V c = 0) : localRingDef_8 V (x - c * y) = localRingDef_8 V x := by
  have hm : x - c * y ∈ V := sub_mem hx (mul_mem hc hy)
  rw [local_ring_eq_lem_27 V _ hm, local_ring_eq_lem_27 V _ hx]
  rw [local_ring_eq_lem_27 V _ hc] at h
  have e : (⟨x - c * y, hm⟩ : V) = ⟨x, hx⟩ - ⟨c, hc⟩ * ⟨y, hy⟩ := rfl
  rw [e, map_sub, map_mul, h, zero_mul, sub_zero]

theorem coeff_eq_of_mvpoly_lem_41 (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ aux_sym_7787) (μ : σ →₀ ℕ) :
    (mvpolyCoeffSumDef_10 V P).coeff μ = localRingDef_8 V (P.coeff μ) := by
  classical
  unfold mvpolyCoeffSumDef_10
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, aux_eq_zero_lem_299]

theorem coeff_eq_of_mvpoly_lem_42 (V : ValuationSubring aux_sym_7787) (r : MvPolynomial σ aux_sym_7787) (hr : r ≠ 0) :
    ∃ (c : aux_sym_7787) (μ : σ →₀ ℕ), mvpolyCoeffDef_13 V (c • r) ∧ (c • r).coeff μ = 1 := by
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image r.support (fun ν => V.valuation (r.coeff ν))
    (support_nonempty.2 hr)
  have h0 : r.coeff μ ≠ 0 := mem_support_iff.1 hμ
  refine ⟨(r.coeff μ)⁻¹, μ, fun ν => ?_, ?_⟩
  · rw [coeff_smul, smul_eq_mul]
    by_cases hν : ν ∈ r.support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have aux_sym_6589 : V.valuation (r.coeff μ) ≠ 0 := by simpa using h0
      have := hmax ν hν
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 aux_sym_6589), mul_one]; exact this
    · rw [notMem_support_iff.1 hν, mul_zero]; exact V.zero_mem
  · rw [coeff_smul, smul_eq_mul, inv_mul_cancel₀ h0]

theorem ne_zero_of_mvpoly_ideal_lem_4 (V : ValuationSubring aux_sym_7787) (aux_sym_1403 : MonomialOrder σ) (J : Ideal (MvPolynomial σ aux_sym_7787))
    (ι : Type) (g : ι → MvPolynomial σ aux_sym_7787) (h_step_31856 : ∀ i, g i ∈ J) (hg1 : ∀ i, aux_sym_1403.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, aux_sym_1403.degree (g i) ≤ aux_sym_1403.degree f) (hgV : ∀ i, mvpolyCoeffDef_13 V (g i))
    (P : MvPolynomial σ aux_sym_7787) (hPJ : P ∈ J) (h_step_9001 : mvpolyCoeffDef_13 V P) (hP : mvpolyCoeffSumDef_10 V P ≠ 0) :
    ∃ P' ∈ J, mvpolyCoeffDef_13 V P' ∧ mvpolyCoeffSumDef_10 V P' = mvpolyCoeffSumDef_10 V P ∧ localRingDef_8 V (aux_sym_1403.leadingCoeff P') ≠ 0 := by
  classical
  suffices H : ∀ s : aux_sym_1403.syn, ∀ P0 : MvPolynomial σ aux_sym_7787, aux_sym_1403.toSyn (aux_sym_1403.degree P0) = s → P0 ∈ J → mvpolyCoeffDef_13 V P0 →
      mvpolyCoeffSumDef_10 V P0 = mvpolyCoeffSumDef_10 V P → ∃ P' ∈ J, mvpolyCoeffDef_13 V P' ∧ mvpolyCoeffSumDef_10 V P' = mvpolyCoeffSumDef_10 V P ∧ localRingDef_8 V (aux_sym_1403.leadingCoeff P') ≠ 0 from
    H _ P rfl hPJ h_step_9001 rfl
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro P0 hs h_step_13313 h_step_31585 h_step_19866
  by_cases hlc : localRingDef_8 V (aux_sym_1403.leadingCoeff P0) = 0
  · have h_step_22275 : P0 ≠ 0 := by
      rintro rfl
      apply hP
      rw [← h_step_19866]
      simp [mvpolyCoeffSumDef_10]
    obtain ⟨i, hi⟩ := hgb P0 h_step_13313 h_step_22275
    obtain ⟨c, hc⟩ : ∃ c, c = aux_sym_1403.leadingCoeff P0 := ⟨_, rfl⟩
    rw [← hc] at hlc
    obtain ⟨d, hd⟩ : ∃ d, d = aux_sym_1403.degree P0 - aux_sym_1403.degree (g i) := ⟨_, rfl⟩
    obtain ⟨aux_sym_918, hP1⟩ : ∃ aux_sym_918, aux_sym_918 = P0 - monomial d c * g i := ⟨_, rfl⟩
    have h_step_5169 : c ∈ V := hc ▸ h_step_31585 _
    have aux_sym_8282 : ∀ μ, aux_sym_918.coeff μ = P0.coeff μ - c * (if d ≤ μ then (g i).coeff (μ - d) else 0) := by
      intro μ
      rw [hP1, coeff_sub, coeff_monomial_mul']
      split_ifs <;> simp
    have h_step_29918 : mvpolyCoeffDef_13 V aux_sym_918 := by
      intro μ
      rw [aux_sym_8282]
      refine sub_mem (h_step_31585 μ) (mul_mem h_step_5169 ?_)
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have h_step_24021 : mvpolyCoeffSumDef_10 V aux_sym_918 = mvpolyCoeffSumDef_10 V P := by
      rw [← h_step_19866]
      ext μ
      rw [coeff_eq_of_mvpoly_lem_41, coeff_eq_of_mvpoly_lem_41, aux_sym_8282]
      refine aux_eq_lem_6192 V _ _ _ (h_step_31585 μ) h_step_5169 ?_ hlc
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have h_step_38782 : aux_sym_918 ∈ J := hP1 ▸ J.sub_mem h_step_13313 (J.mul_mem_left _ (h_step_31856 i))
    have h_step_15279 : aux_sym_918 ≠ 0 := by
      intro h0
      apply hP
      rw [← h_step_24021, h0]
      simp [mvpolyCoeffSumDef_10]
    have htop : aux_sym_918.coeff (aux_sym_1403.degree P0) = 0 := by
      rw [aux_sym_8282, hd, if_pos (tsub_le_self), tsub_tsub_cancel_of_le hi]
      have : (g i).coeff (aux_sym_1403.degree (g i)) = 1 := hg1 i
      rw [this, mul_one, hc, MonomialOrder.leadingCoeff, sub_self]
    have hle : aux_sym_1403.toSyn (aux_sym_1403.degree aux_sym_918) ≤ aux_sym_1403.toSyn (aux_sym_1403.degree P0) := by
      rw [hP1]
      apply le_trans MonomialOrder.degree_sub_le
      simp only [sup_le_iff, le_refl, true_and]
      apply le_trans MonomialOrder.degree_mul_le
      have h1 : aux_sym_1403.toSyn (aux_sym_1403.degree (monomial d c)) ≤ aux_sym_1403.toSyn d := MonomialOrder.degree_monomial_le c
      calc aux_sym_1403.toSyn (aux_sym_1403.degree (monomial d c) + aux_sym_1403.degree (g i))
          = aux_sym_1403.toSyn (aux_sym_1403.degree (monomial d c)) + aux_sym_1403.toSyn (aux_sym_1403.degree (g i)) := map_add _ _ _
        _ ≤ aux_sym_1403.toSyn d + aux_sym_1403.toSyn (aux_sym_1403.degree (g i)) := add_le_add h1 le_rfl
        _ = aux_sym_1403.toSyn (aux_sym_1403.degree P0) := by rw [← map_add, hd, tsub_add_cancel_of_le hi]
    have hlt : aux_sym_1403.toSyn (aux_sym_1403.degree aux_sym_918) < s := by
      rw [← hs]
      refine lt_of_le_of_ne hle fun e => ?_
      have e' : aux_sym_1403.degree aux_sym_918 = aux_sym_1403.degree P0 := aux_sym_1403.toSyn.injective e
      exact (aux_sym_1403.coeff_degree_ne_zero_iff.2 h_step_15279) (e' ▸ htop)
    exact ih _ hlt aux_sym_918 rfl h_step_38782 h_step_29918 h_step_24021
  · exact ⟨P0, h_step_13313, h_step_31585, h_step_19866, hlc⟩

theorem mvpoly_ne_zero_of_ideal_lem_2 (aux_sym_1403 : MonomialOrder σ) (J : Ideal (MvPolynomial σ aux_sym_7787)) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → MvPolynomial σ aux_sym_7787), (∀ i, g i ∈ J) ∧
      (∀ i, aux_sym_1403.leadingCoeff (g i) = 1) ∧ ∀ f ∈ J, f ≠ 0 → ∃ i, aux_sym_1403.degree (g i) ≤ aux_sym_1403.degree f := by
  classical
  let S : Set (σ →₀ ℕ) := {μ | ∃ f ∈ J, f ≠ 0 ∧ aux_sym_1403.degree f = μ}
  let M : Set (σ →₀ ℕ) := {μ | Minimal (· ∈ S) μ}
  have hM : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hch : ∀ μ : M, ∃ f ∈ J, f ≠ 0 ∧ aux_sym_1403.degree f = μ.1 := fun μ => μ.2.prop
  choose f h_step_23171 aux_sym_706 hfd using hch
  have hreg : ∀ μ : M, IsRegular (aux_sym_1403.leadingCoeff (f μ))⁻¹ := fun μ =>
    IsRegular.of_ne_zero (inv_ne_zero (aux_sym_1403.leadingCoeff_ne_zero_iff.2 (aux_sym_706 μ)))
  refine ⟨M, hM.to_subtype, fun μ => (aux_sym_1403.leadingCoeff (f μ))⁻¹ • f μ, fun μ => ?_, fun μ => ?_, ?_⟩
  · exact Submodule.smul_of_tower_mem J _ (h_step_23171 μ)
  · rw [MonomialOrder.leadingCoeff, MonomialOrder.degree_smul_of_isRegular (hreg μ), coeff_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (aux_sym_1403.leadingCoeff_ne_zero_iff.2 (aux_sym_706 μ))
  · intro F h_step_41361 hF0
    have hS : aux_sym_1403.degree F ∈ S := ⟨F, h_step_41361, hF0, rfl⟩
    obtain ⟨b, hb, h_step_55500⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hS
    refine ⟨⟨b, h_step_55500⟩, ?_⟩
    simp only
    rw [MonomialOrder.degree_smul_of_isRegular (hreg _), hfd]
    exact hb

theorem mvpoly_mem_of_ideal_lem_2 (V : ValuationSubring aux_sym_7787) (aux_sym_1403 : MonomialOrder σ) (J : Ideal (MvPolynomial σ aux_sym_7787))
    (ι : Type) (g : ι → MvPolynomial σ aux_sym_7787) (h_step_31856 : ∀ i, g i ∈ J) (hg1 : ∀ i, aux_sym_1403.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, aux_sym_1403.degree (g i) ≤ aux_sym_1403.degree f) (hgV : ∀ i, mvpolyCoeffDef_13 V (g i))
    (a : MvPolynomial σ aux_sym_7787) (ha : a ∉ J) :
    ∃ (c : aux_sym_7787) (P : MvPolynomial σ aux_sym_7787), mvpolyCoeffDef_13 V P ∧ c • a - P ∈ J ∧ mvpolyCoeffSumDef_10 V P ∉ mvpolyIdealCoeffDef_3 V J := by
  classical
  obtain ⟨q, r, aux_sym_2075, -, hr⟩ := MonomialOrder.div (m := aux_sym_1403) (b := g)
    (fun i => by rw [hg1 i]; exact isUnit_one) a
  have aux_sym_8385 : Finsupp.linearCombination (MvPolynomial σ aux_sym_7787) g q ∈ J := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact J.sum_mem fun i _ => J.smul_mem _ (h_step_31856 i)
  have aux_sym_9696 : a - r ∈ J := by
    have : a - r = Finsupp.linearCombination (MvPolynomial σ aux_sym_7787) g q := by
      rw [aux_sym_2075]; ring
    rw [this]; exact aux_sym_8385
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply ha
    simpa using aux_sym_9696
  obtain ⟨c, μ, h_step_5169, hc1⟩ := coeff_eq_of_mvpoly_lem_42 V r hr0
  refine ⟨c, c • r, h_step_5169, ?_, ?_⟩
  · rw [← smul_sub]
    exact Submodule.smul_of_tower_mem J c aux_sym_9696
  · intro hmem
    have aux_sym_8036 : mvpolyCoeffSumDef_10 V (c • r) ≠ 0 := by
      intro h
      have := congrArg (fun Q : MvPolynomial σ (aux_sym_8642 V) => Q.coeff μ) h
      rw [coeff_eq_of_mvpoly_lem_41, hc1, aux_eq_lem_4036] at this
      exact one_ne_zero (this.trans (by simp))
    obtain ⟨P0, h_step_13313, h_step_31585, h_step_31430⟩ := iff_of_mvpoly_ideal_lem.1 hmem
    obtain ⟨P', h_step_19232, h_step_17525, h_step_54909, hlc⟩ :=
      ne_zero_of_mvpoly_ideal_lem_4 V aux_sym_1403 J ι g h_step_31856 hg1 hgb hgV P0 h_step_13313 h_step_31585 (by rw [h_step_31430]; exact aux_sym_8036)
    have h_step_52263 : P' ≠ 0 := by
      rintro rfl
      apply hlc
      rw [MonomialOrder.leadingCoeff_zero, aux_eq_zero_lem_299]
    obtain ⟨i, hi⟩ := hgb P' h_step_19232 h_step_52263
    have h1 : (mvpolyCoeffSumDef_10 V (c • r)).coeff (aux_sym_1403.degree P') ≠ 0 := by
      rw [← h_step_31430, ← h_step_54909, coeff_eq_of_mvpoly_lem_41]
      exact hlc
    rw [coeff_eq_of_mvpoly_lem_41] at h1
    have h2 : (c • r).coeff (aux_sym_1403.degree P') ≠ 0 := by
      intro h
      rw [h, aux_eq_zero_lem_299] at h1
      exact h1 rfl
    rw [coeff_smul, smul_eq_mul] at h2
    exact hr _ (mem_support_iff.2 (right_ne_zero_of_mul h2)) i hi

theorem mvpoly_mem_of_ideal_lem (J : Ideal (MvPolynomial σ aux_sym_7787)) : AuxNs152 fun V => ∀ a ∉ J, ∃ (c : aux_sym_7787) (P : MvPolynomial σ aux_sym_7787), mvpolyCoeffDef_13 V P ∧ c • a - P ∈ J ∧
    mvpolyCoeffSumDef_10 V P ∉ mvpolyIdealCoeffDef_3 V J := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨ι, hι, g, h_step_31856, hg1, hgb⟩ := mvpoly_ne_zero_of_ideal_lem_2 (MonomialOrder.lex (σ := σ)) J
  obtain ⟨m, hm, h_step_14678⟩ := AuxNs152.all (q := fun i V => mvpolyCoeffDef_13 V (g i)) fun i => AuxNs152.aux_sym_6371 (g i)
  exact ⟨m, hm, fun p hp aux_sym_6094 V hV a ha =>
    mvpoly_mem_of_ideal_lem_2 V _ J ι g h_step_31856 hg1 hgb (h_step_14678 p hp aux_sym_6094 V hV) a ha⟩
theorem coeff_eq_of_mvpoly_lem_61 (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ aux_sym_7787) (m : σ →₀ ℕ) :
    (mvpolyCoeffSumDef_10 V P).coeff m = localRingDef_8 V (P.coeff m) := by
  classical
  unfold mvpolyCoeffSumDef_10
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    simp only [localRingDef_8, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm
theorem aux_lt_lem_738 (V : ValuationSubring aux_sym_7787) {x y : aux_sym_7787} (hx : x ∈ V) (hy : y ∈ V)
    (h : localRingDef_8 V x = localRingDef_8 V y) : V.valuation (x - y) < 1 := by
  simp only [localRingDef_8, hx, hy, ↓reduceDIte] at h
  have h' := sub_eq_zero.mpr h
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h'
  simpa using h'
theorem mvpoly_eval_mem_lem_3 (V : ValuationSubring aux_sym_7787) (c : MvPolynomial σ aux_sym_7787) (hc : mvpolyCoeffDef_13 V c) (z : σ → aux_sym_7787)
    (hz : ∀ i, z i ∈ V) : MvPolynomial.eval z c ∈ V := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (hc d) (prod_mem fun i _ => pow_mem (hz i) _)
theorem mvpoly_eval_eq_zero_of_ideal_lem (J : Ideal (MvPolynomial σ aux_sym_7787)) (a : MvPolynomial σ aux_sym_7787) (ha : a ∉ J) :
    ∃ z : σ → aux_sym_7787, ∀ u, u * a ∈ J → MvPolynomial.eval z u = 0 := by
  have hL : J.colon {a} ≠ ⊤ := by
    intro htop
    apply ha
    have h1 : (1 : MvPolynomial σ aux_sym_7787) ∈ J.colon {a} := htop ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨M, hM, h_step_53199⟩ := Ideal.exists_le_maximal _ hL
  obtain ⟨z, hz⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  refine ⟨z, fun u hu => ?_⟩
  have hu' : u ∈ M := h_step_53199 (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hu))
  rw [hz, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hu'
  simpa [MvPolynomial.coe_aeval_eq_eval] using hu'
theorem of_mvpoly_ideal_lem_8 {J : Ideal (MvPolynomial σ aux_sym_7787)} {a} (h : a ∉ J) : AuxNs152 fun V => mvpolyCoeffDef_13 V a ∧ mvpolyCoeffSumDef_10 V a ∉ mvpolyIdealCoeffDef_3 V J := by
  classical
  obtain ⟨z, hz⟩ := mvpoly_eval_eq_zero_of_ideal_lem J a h
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ aux_sym_7787 := fun o => Option.elim o a (fun x => x.1)
  have h_step_34109 : J ≤ Ideal.span (Set.range g) := by
    rw [← hs]
    exact Ideal.span_mono fun x hx => ⟨some ⟨x, hx⟩, rfl⟩
  obtain ⟨m, hm, H⟩ := AuxNs152.aux_decl_400 (AuxNs152.aux_sym_6371 a)
    (AuxNs152.aux_decl_400 (mvpoly_ideal_eq_lem_16 g) (prime_coeff_lt_of_mvpoly_lem fun i : σ => (MvPolynomial.C (z i) : MvPolynomial σ aux_sym_7787)))
  refine ⟨m, hm, fun p hp aux_sym_6094 V hV => ?_⟩
  obtain ⟨ha, hf, hzV⟩ := H p hp aux_sym_6094 V hV
  have h_step_3792 : ∀ i, z i ∈ V := fun i => by simpa using hzV i 0
  refine ⟨ha, fun hmem => ?_⟩
  obtain ⟨Q, h_step_38694, hQ, hQa⟩ := iff_of_mvpoly_ideal_lem.mp hmem
  have h_step_15025 : ∀ m', V.valuation ((a - Q).coeff m') < 1 := by
    intro m'
    have h1 := congrArg (fun R => R.coeff m') hQa
    simp only [coeff_eq_of_mvpoly_lem_61] at h1
    have h2 := aux_lt_lem_738 V (ha m') (hQ m') h1.symm
    simpa [MvPolynomial.coeff_sub] using h2
  have aux_sym_989 : a - Q ≠ 0 := by
    intro h0
    apply h
    rw [sub_eq_zero.mp h0]
    exact h_step_38694
  obtain ⟨m0, hm0, hmax⟩ := (a - Q).support.exists_max_image (fun m' => V.valuation ((a - Q).coeff m'))
    (MvPolynomial.support_nonempty.mpr aux_sym_989)
  have aux_sym_5293 : (a - Q).coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have he : mvpolyCoeffDef_13 V (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
    intro m'
    rw [MvPolynomial.coeff_C_mul]
    by_cases hm' : m' ∈ (a - Q).support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have aux_sym_6589 : 0 < V.valuation ((a - Q).coeff m0) := (Valuation.pos_iff _).mpr aux_sym_5293
      rw [inv_mul_le_one₀ aux_sym_6589]
      exact hmax m' hm'
    · rw [MvPolynomial.notMem_support_iff.mp hm', mul_zero]
      exact V.zero_mem
  have h_step_54341 : MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q) ∈ Ideal.span (Set.range g) :=
    Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨none, rfl⟩) (h_step_34109 h_step_38694))
  obtain ⟨c, hc, hce⟩ := hf _ h_step_54341 he
  have hu : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a ∈ J := by
    have hbe : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ aux_sym_5293, MvPolynomial.C_1, one_mul]
    rw [hce, Fintype.sum_option] at hbe
    have h_step_41068 : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (c none * a + ∑ x : s, c (some x) * x.1) := hbe
    have aux_sym_8526 : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a
        = Q + MvPolynomial.C ((a - Q).coeff m0) * ∑ x : s, c (some x) * x.1 := by
      linear_combination h_step_41068
    rw [aux_sym_8526]
    refine J.add_mem h_step_38694 (J.mul_mem_left _ (J.sum_mem fun x _ => J.mul_mem_left _ ?_))
    rw [← hs]
    exact Ideal.subset_span x.2
  have h0 := hz _ hu
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C] at h0
  have hcz := mvpoly_eval_mem_lem_3 V (c none) (hc none) z h_step_3792
  have hlt : V.valuation ((a - Q).coeff m0 * MvPolynomial.eval z (c none)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff V _).mpr hcz)) (h_step_15025 m0)
  rw [← sub_eq_zero.mp h0] at hlt
  simp at hlt
theorem local_ring_eq_of_mvpoly_lem_4 (V : ValuationSubring aux_sym_7787) (Q : MvPolynomial σ V) :
    mvpolyCoeffSumDef_10 V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  classical
  ext m
  rw [coeff_map]
  unfold mvpolyCoeffSumDef_10
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [coeff_map]
    simp [localRingDef_8, (Q.coeff m).2]
  · rw [MvPolynomial.notMem_support_iff, coeff_map] at h
    have h0 : Q.coeff m = 0 := by
      apply Subtype.ext
      simpa using h
    rw [h0, map_zero]

theorem mvpoly_eq_lem_21 (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ aux_sym_7787) (hP : mvpolyCoeffDef_13 V P) :
    ∃ Q : MvPolynomial σ V, map V.subtype Q = P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (MvPolynomial.as_sum P).symm

theorem aux_lem_29565 (J : Ideal (MvPolynomial σ aux_sym_7787)) (f) :
    AuxNs152 fun V => mvpolyIdealCoeffDef_3 V (J ⊔ Ideal.span {f}) = mvpolyIdealCoeffDef_3 V J ⊔ Ideal.span {mvpolyCoeffSumDef_10 V f} := by
  classical
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ aux_sym_7787 := fun o => Option.elim o f (fun i => (i : MvPolynomial σ aux_sym_7787))
  have h_step_19081 : ∀ i : s, (i : MvPolynomial σ aux_sym_7787) ∈ J := fun i => by
    rw [← hs]
    exact Ideal.subset_span i.2
  have h_step_26873 : Ideal.span (Set.range g) = J ⊔ Ideal.span {f} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
      | some i => exact Ideal.mem_sup_left (h_step_19081 i)
    · apply sup_le
      · rw [← hs]
        apply Ideal.span_le.mpr
        intro x hx
        exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨none, rfl⟩
  obtain ⟨m, hm, aux_sym_3246⟩ := (mvpoly_ideal_eq_lem_16 g).aux_decl_400 (AuxNs152.aux_sym_6371 f)
  refine ⟨m, hm, fun p hp aux_sym_6094 V hV => ?_⟩
  obtain ⟨hfl, hf⟩ := aux_sym_3246 p hp aux_sym_6094 V hV
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨P, ⟨hPJ, h_step_9001⟩, rfl⟩
    rw [← h_step_26873] at hPJ
    obtain ⟨c, h_step_5169, hPc⟩ := hfl P hPJ h_step_9001
    obtain ⟨P', hP'⟩ := mvpoly_eq_lem_21 V P h_step_9001
    obtain ⟨c', hc'⟩ := mvpoly_eq_lem_21 V (c none) (h_step_5169 none)
    obtain ⟨f', hf'⟩ := mvpoly_eq_lem_21 V f hf
    have hA : P - c none * f ∈ J := by
      have : P - c none * f = ∑ i : s, c (some i) * (i : MvPolynomial σ aux_sym_7787) := by
        rw [hPc, Fintype.sum_option]
        simp [g]
      rw [this]
      exact J.sum_mem fun i _ => J.mul_mem_left _ (h_step_19081 i)
    have h_step_1720 : map V.subtype (P' - c' * f') = P - c none * f := by
      rw [map_sub, map_mul, hP', hc', hf']
    have h_step_51990 : mvpolyCoeffDef_13 V (P - c none * f) := fun n => by
      rw [← h_step_1720, coeff_map]
      exact ((P' - c' * f').coeff n).2
    have hR : mvpolyCoeffSumDef_10 V P = mvpolyCoeffSumDef_10 V (P - c none * f) + map (IsLocalRing.residue V) c' * mvpolyCoeffSumDef_10 V f := by
      rw [← h_step_1720, ← hf', local_ring_eq_of_mvpoly_lem_4, local_ring_eq_of_mvpoly_lem_4, ← hP', local_ring_eq_of_mvpoly_lem_4, map_sub, map_mul]
      ring
    rw [hR]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, ⟨hA, h_step_51990⟩, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  · apply sup_le
    · apply Ideal.span_mono
      rintro _ ⟨P, ⟨h1, h2⟩, rfl⟩
      exact ⟨P, ⟨Ideal.mem_sup_left h1, h2⟩, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨f, ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self f), hf⟩, rfl⟩
theorem coeff_eq_of_mvpoly_lem_64 {τ : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial τ aux_sym_7787) (m : τ →₀ ℕ) :
    (mvpolyCoeffSumDef_10 V P).coeff m = localRingDef_8 V (P.coeff m) := by
  classical
  unfold mvpolyCoeffSumDef_10
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    unfold localRingDef_8
    rw [dif_pos V.zero_mem]
    show IsLocalRing.residue V 0 = 0
    exact map_zero _

theorem mvpoly_local_ring_eq_lem_2 {τ : Type} (V : ValuationSubring aux_sym_7787) (x : MvPolynomial τ V) :
    mvpolyCoeffSumDef_10 V (MvPolynomial.map (algebraMap V aux_sym_7787) x) = MvPolynomial.map (IsLocalRing.residue V) x := by
  ext m
  rw [coeff_eq_of_mvpoly_lem_64, coeff_map, coeff_map]
  unfold localRingDef_8
  rw [dif_pos (show (algebraMap V aux_sym_7787) (x.coeff m) ∈ V from (x.coeff m).2)]
  rfl

theorem mvpoly_alg_hom_eq_lem_70 {τ : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial τ aux_sym_7787) (h : mvpolyCoeffDef_13 V P) :
    ∃ x : MvPolynomial τ V, MvPolynomial.map (algebraMap V aux_sym_7787) x = P := by
  classical
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (as_sum P).symm

theorem mvpoly_alg_hom_lem_13 {τ : Type} (V : ValuationSubring aux_sym_7787) (x : MvPolynomial τ V) :
    mvpolyCoeffDef_13 V (MvPolynomial.map (algebraMap V aux_sym_7787) x) := fun m => by
  rw [coeff_map]
  exact (x.coeff m).2

theorem mvpoly_local_ring_eq_lem {τ : Type} (V : ValuationSubring aux_sym_7787) (x : MvPolynomial τ V)
    (hx : MvPolynomial.map (IsLocalRing.residue V) x = 0) :
    ∃ w ∈ IsLocalRing.maximalIdeal V, ∃ b : MvPolynomial τ V, x = C w * b := by
  have hc : ∀ m, x.coeff m ∈ IsLocalRing.maximalIdeal V := fun m => by
    have := congrArg (fun y : MvPolynomial τ (aux_sym_8642 V) => y.coeff m) hx
    have h1 : IsLocalRing.residue V (x.coeff m) = 0 := by
      rw [coeff_map] at this
      exact this
    exact (IsLocalRing.residue_eq_zero_iff _).mp h1
  let I : Ideal V := Ideal.span ((fun m => x.coeff m) '' (x.support : Set (τ →₀ ℕ)))
  have hI : I.IsPrincipal := IsBezout.isPrincipal_of_FG I (Submodule.fg_span (Set.Finite.image _ x.support.finite_toSet))
  let w := Submodule.IsPrincipal.generator I
  have h_step_48086 : I = Ideal.span {w} := (Ideal.span_singleton_generator I).symm
  have hle : I ≤ IsLocalRing.maximalIdeal V := by
    refine Ideal.span_le.mpr ?_
    intro y hy
    obtain ⟨m, -, rfl⟩ := hy
    exact hc m
  refine ⟨w, hle (Submodule.IsPrincipal.generator_mem I), ?_⟩
  have hdvd : C w ∣ x := by
    rw [C_dvd_iff_dvd_coeff]
    intro m
    by_cases hm : x.coeff m = 0
    · rw [hm]; exact dvd_zero w
    · have hmem : x.coeff m ∈ I := Ideal.subset_span (Set.mem_image_of_mem _ (mem_support_iff.mpr hm))
      rw [h_step_48086] at hmem
      exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨b, hb⟩ := hdvd
  exact ⟨b, hb⟩

theorem mem_of_mvpoly_ideal_lem_34 {J : Ideal (MvPolynomial σ aux_sym_7787)} {g} (h : ∀ a, g * a ∈ J → a ∈ J) :
    AuxNs152 fun V => ∀ a, mvpolyCoeffSumDef_10 V g * a ∈ mvpolyIdealCoeffDef_3 V J → a ∈ mvpolyIdealCoeffDef_3 V J := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  have h_step_19081 : ∀ x ∈ s, x ∈ J := fun x hx => hs ▸ Submodule.subset_span hx
  let G : Option s → MvPolynomial σ aux_sym_7787 := fun o => Option.elim o g Subtype.val
  have h_step_45966 : J ≤ Ideal.span (Set.range G) := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
  have h_step_2978 : Ideal.span {g} ≤ Ideal.span (Set.range G) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨none, rfl⟩))
  obtain ⟨m, hm, hP⟩ := AuxNs152.aux_decl_400 (mvpoly_ideal_eq_lem_16 G) (AuxNs152.aux_sym_6371 g)
  refine ⟨m, hm, fun p hp aux_sym_6094 V hV => ?_⟩
  obtain ⟨aux_sym_10493, hg⟩ := hP p hp aux_sym_6094 V hV
  intro Q hQ
  obtain ⟨g', hg'⟩ := mvpoly_alg_hom_eq_lem_70 V g hg
  obtain ⟨q', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := V)) Q
  have aux_sym_8200 : mvpolyCoeffSumDef_10 V g * MvPolynomial.map (IsLocalRing.residue V) q' =
      mvpolyCoeffSumDef_10 V (g * MvPolynomial.map (algebraMap V aux_sym_7787) q') := by
    rw [← hg', ← map_mul, mvpoly_local_ring_eq_lem_2, mvpoly_local_ring_eq_lem_2, map_mul]
  rw [aux_sym_8200, iff_of_mvpoly_ideal_lem] at hQ
  obtain ⟨P, hPJ, h_step_9001, h_step_44488⟩ := hQ
  obtain ⟨p', hp'⟩ := mvpoly_alg_hom_eq_lem_70 V P h_step_9001
  have hd : MvPolynomial.map (IsLocalRing.residue V) (g' * q' - p') = 0 := by
    rw [← hg', ← hp', ← map_mul, mvpoly_local_ring_eq_lem_2, mvpoly_local_ring_eq_lem_2] at h_step_44488
    rw [map_sub, h_step_44488, sub_self]
  obtain ⟨w, hw, b', hb'⟩ := mvpoly_local_ring_eq_lem V _ hd
  have key : g * MvPolynomial.map (algebraMap V aux_sym_7787) q' - P =
      C (algebraMap V aux_sym_7787 w) * MvPolynomial.map (algebraMap V aux_sym_7787) b' := by
    rw [← hg', ← hp', ← map_mul, ← map_sub, hb', map_mul, map_C]
  have hres : IsLocalRing.residue V w = 0 := (IsLocalRing.residue_eq_zero_iff w).mpr hw
  by_cases h0 : algebraMap V aux_sym_7787 w = 0
  · rw [h0, C_0, zero_mul, sub_eq_zero] at key
    have ha : MvPolynomial.map (algebraMap V aux_sym_7787) q' ∈ J := h _ (by rw [key]; exact hPJ)
    exact iff_of_mvpoly_ideal_lem.mpr ⟨_, ha, mvpoly_alg_hom_lem_13 V q', mvpoly_local_ring_eq_lem_2 V q'⟩
  · have hu : IsUnit (C (algebraMap V aux_sym_7787 w) : MvPolynomial σ aux_sym_7787) := (Ne.isUnit h0).map C
    have hb1 : C (algebraMap V aux_sym_7787 w) * MvPolynomial.map (algebraMap V aux_sym_7787) b' ∈ J ⊔ Ideal.span {g} := by
      rw [← key]
      exact sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)))
        (Ideal.mem_sup_left hPJ)
    have hb2 : MvPolynomial.map (algebraMap V aux_sym_7787) b' ∈ Ideal.span (Set.range G) :=
      sup_le h_step_45966 h_step_2978 ((Ideal.unit_mul_mem_iff_mem _ hu).mp hb1)
    obtain ⟨c, h_step_5169, hc⟩ := aux_sym_10493 _ hb2 (mvpoly_alg_hom_lem_13 V b')
    rw [Fintype.sum_option] at hc
    obtain ⟨c0, hc0⟩ := mvpoly_alg_hom_eq_lem_70 V (c none) (h_step_5169 none)
    have h_step_12352 : ∑ i : s, c (some i) * G (some i) ∈ J :=
      Ideal.sum_mem _ (fun i _ => J.mul_mem_left _ (h_step_19081 i.1 i.2))
    have h_step_41509 : G none = g := rfl
    rw [h_step_41509] at hc
    have hmem : MvPolynomial.map (algebraMap V aux_sym_7787) q' - C (algebraMap V aux_sym_7787 w) * c none ∈ J := by
      refine h _ ?_
      have e : g * (MvPolynomial.map (algebraMap V aux_sym_7787) q' - C (algebraMap V aux_sym_7787 w) * c none) =
          P + C (algebraMap V aux_sym_7787 w) * ∑ i : s, c (some i) * G (some i) := by
        linear_combination key + C (algebraMap V aux_sym_7787 w) * hc
      rw [e]
      exact add_mem hPJ (J.mul_mem_left _ h_step_12352)
    have e2 : MvPolynomial.map (algebraMap V aux_sym_7787) q' - C (algebraMap V aux_sym_7787 w) * c none =
        MvPolynomial.map (algebraMap V aux_sym_7787) (q' - C w * c0) := by
      rw [map_sub, map_mul, map_C, hc0]
    refine iff_of_mvpoly_ideal_lem.mpr ⟨_, hmem, ?_, ?_⟩
    · rw [e2]; exact mvpoly_alg_hom_lem_13 V _
    · rw [e2, mvpoly_local_ring_eq_lem_2, map_sub, map_mul, map_C, hres, C_0, zero_mul, sub_zero]
theorem local_ring_eq_lem_3 (V : ValuationSubring aux_sym_7787) (a : V) : localRingDef_8 V (a : aux_sym_7787) = IsLocalRing.residue V a := by
  simp [localRingDef_8, a.2]

theorem mvpoly_local_ring_eq_of_coeff_lem {ι : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial ι aux_sym_7787)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = mvpolyCoeffSumDef_10 V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold mvpolyCoeffSumDef_10
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← local_ring_eq_lem_3 V ⟨P.coeff m, hP m⟩]

theorem mvpoly_sum_of_ring_hom_lem {τ R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (S T : Finset (τ →₀ ℕ))
    (f : MvPolynomial τ R) :
    map (map φ) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R')) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R')) - map C (map φ f) := by
  simp only [map_sub, map_mul, map_sum, map_monomial, map_X, MvPolynomial.map_map, map_comp_C]

theorem mvpoly_eval_of_finset_lem {τ R : Type} [CommRing R] (S T : Finset (τ →₀ ℕ)) (f : MvPolynomial τ R)
    (z : S ⊕ T → R) :
    map (eval z) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (z (Sum.inl m))) * (∑ m : T, monomial (m : τ →₀ ℕ) (z (Sum.inr m))) - f := by
  have h : (eval z).comp C = RingHom.id R := RingHom.ext fun r => eval_C r
  simp only [map_sub, map_mul, map_sum, map_monomial, eval_X, MvPolynomial.map_map, h, MvPolynomial.map_id]

theorem of_mvpoly_lem_272 {τ K : Type} [Field K] {g h f : MvPolynomial τ K} (hgh : g * h = f) (hf : f ≠ 0)
    {a d : ℕ} (hd : f.totalDegree = d) (ha : 1 ≤ a) (aux_sym_5150 : a < d) (hg : g.totalDegree ≤ a)
    (hh : h.totalDegree ≤ d - a) : ¬ IsUnit g ∧ ¬ IsUnit h := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, zero_mul])
  have aux_sym_8602 : h ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, mul_zero])
  have hs := totalDegree_mul_of_isDomain hg0 aux_sym_8602
  rw [hgh, hd] at hs
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega

theorem mvpoly_le_lem_220 {τ K : Type} [Field K] {g : MvPolynomial τ K} (h0 : g ≠ 0) (hu : ¬ IsUnit g) :
    1 ≤ g.totalDegree := by
  by_contra hlt
  have hz : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hz
  apply hu
  rw [hz]
  exact (isUnit_iff_ne_zero.2 fun hc => h0 (by rw [hz, hc, C_0])).map C

theorem coeff_sum_eq_of_mvpoly_lem_65 {τ R : Type} [CommSemiring R] (S : Finset (τ →₀ ℕ)) (g : MvPolynomial τ R)
    (hS : g.support ⊆ S) : ∑ m : S, monomial (m : τ →₀ ℕ) (g.coeff m) = g := by
  rw [Finset.sum_coe_sort S (fun m => monomial m (g.coeff m))]
  conv_rhs => rw [g.as_sum]
  symm
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, monomial_zero]

theorem mvpoly_sum_le_of_finset_lem_2 {τ R : Type} [CommSemiring R] (a : ℕ) (S : Finset (τ →₀ ℕ))
    (hS : ∀ m ∈ S, m.degree ≤ a) (c : S → R) :
    (∑ m : S, monomial (m : τ →₀ ℕ) (c m)).totalDegree ≤ a := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_monomial_le _ _).trans ?_)
  exact hS m.1 m.2

theorem mvpoly_le_lem_151 {τ R : Type} [CommSemiring R] (g : MvPolynomial τ R) (m : τ →₀ ℕ)
    (hm : m ∈ g.support) : m.degree ≤ g.totalDegree :=
  le_totalDegree hm

theorem mvpoly_mem_of_ideal_eval_lem {τ : Type} [Finite τ] (J : Ideal (MvPolynomial τ aux_sym_7787))
    (h : ∀ x : τ → aux_sym_7787, ∃ p ∈ J, eval x p ≠ 0) : (1 : MvPolynomial τ aux_sym_7787) ∈ J := by
  have h1 : (1 : MvPolynomial τ aux_sym_7787) ∈ vanishingIdeal aux_sym_7787 (zeroLocus aux_sym_7787 J) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    obtain ⟨p, hp, aux_sym_8036⟩ := h x
    exact absurd (by simpa using hx p hp) aux_sym_8036
  rw [vanishingIdeal_zeroLocus_eq_radical] at h1
  obtain ⟨n, hn⟩ := h1
  simpa using hn

theorem mvpoly_le_lem_88 (χ : MvPolynomial σ aux_sym_7787) (hχ : Irreducible χ) (a : ℕ) :
    AuxNs152 fun V => 1 ≤ a → a < χ.totalDegree → ∀ g h : MvPolynomial σ (aux_sym_8642 V), g.totalDegree ≤ a →
      h.totalDegree ≤ χ.totalDegree - a → g * h ≠ mvpolyCoeffSumDef_10 V χ := by
  by_cases hA : 1 ≤ a ∧ a < χ.totalDegree
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ _ h1 h2 => absurd ⟨h1, h2⟩ hA⟩
  obtain ⟨aux_sym_4153, aux_sym_2090⟩ := hA
  set S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) a).toFinset with hS
  set T : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) (χ.totalDegree - a)).toFinset with hT
  have hSd : ∀ m ∈ S, m.degree ≤ a := fun m hm => by simpa [hS] using hm
  have h_step_23456 : ∀ m ∈ T, m.degree ≤ χ.totalDegree - a := fun m hm => by simpa [hT] using hm
  set E : MvPolynomial σ (MvPolynomial (S ⊕ T) aux_sym_7787) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) aux_sym_7787)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) aux_sym_7787)) - map C χ with hE
  have h1 : (1 : MvPolynomial (S ⊕ T) aux_sym_7787) ∈ Ideal.span (Set.range fun m : E.support => E.coeff m) := by
    apply mvpoly_mem_of_ideal_eval_lem
    intro x
    by_contra aux_sym_8036
    simp only [not_exists, not_and, not_not] at aux_sym_8036
    have h0 : map (eval x) E = 0 := by
      ext m
      rw [coeff_map, show (0 : MvPolynomial σ aux_sym_7787).coeff m = 0 by simp]
      by_cases hm : m ∈ E.support
      · exact aux_sym_8036 (E.coeff m) (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩)
      · rw [notMem_support_iff.1 hm, map_zero]
    rw [hE, mvpoly_eval_of_finset_lem] at h0
    have hgh := sub_eq_zero.1 h0
    have h_step_13830 := of_mvpoly_lem_272 hgh hχ.ne_zero rfl aux_sym_4153 aux_sym_2090 (mvpoly_sum_le_of_finset_lem_2 a S hSd _)
      (mvpoly_sum_le_of_finset_lem_2 _ T h_step_23456 _)
    rcases hχ.isUnit_or_isUnit hgh.symm with hu | hu
    · exact h_step_13830.1 hu
    · exact h_step_13830.2 hu
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
  obtain ⟨M, hM, hMp⟩ := AuxNs152.aux_decl_400 (AuxNs152.aux_sym_6371 χ) (AuxNs152.all (fun i : E.support => AuxNs152.aux_sym_6371 (c i)))
  refine ⟨M, hM, fun p hp h_step_41104 V hV _ _ g h hg hh hgh => ?_⟩
  obtain ⟨h_step_25948, h_step_5169⟩ := hMp p hp h_step_41104 V hV
  obtain ⟨h_step_11138, h_step_20672, h_step_46616⟩ := mvpoly_local_ring_eq_of_coeff_lem V χ h_step_25948
  choose aux_sym_3048 hc1 aux_sym_514 using fun i => mvpoly_local_ring_eq_of_coeff_lem V (c i) (h_step_5169 i)
  set aux_sym_6202 : MvPolynomial σ (MvPolynomial (S ⊕ T) V) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) V)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) V)) - map C h_step_11138 with h_step_41553
  have h_step_266 : map (map V.subtype) aux_sym_6202 = E := by
    rw [h_step_41553, mvpoly_sum_of_ring_hom_lem, h_step_20672]
  have aux_sym_8526 : ∑ i, aux_sym_3048 i * aux_sym_6202.coeff i = 1 := by
    apply MvPolynomial.map_injective (f := V.subtype) Subtype.val_injective
    rw [map_sum, map_one, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hc1, ← coeff_map, h_step_266]
  set z : S ⊕ T → aux_sym_8642 V := Sum.elim (fun m => g.coeff m) (fun m => h.coeff m) with hz
  have aux_sym_6647 : ∀ i, eval z (map (IsLocalRing.residue V) (aux_sym_6202.coeff i)) = 0 := by
    intro i
    rw [← coeff_map, ← coeff_map, h_step_41553, mvpoly_sum_of_ring_hom_lem, h_step_46616, mvpoly_eval_of_finset_lem]
    have hg' : ∑ m : S, monomial (m : σ →₀ ℕ) (z (Sum.inl m)) = g :=
      coeff_sum_eq_of_mvpoly_lem_65 S g fun m hm => by
        simpa [hS] using (mvpoly_le_lem_151 g m hm).trans hg
    have hh' : ∑ m : T, monomial (m : σ →₀ ℕ) (z (Sum.inr m)) = h :=
      coeff_sum_eq_of_mvpoly_lem_65 T h fun m hm => by
        simpa [hT] using (mvpoly_le_lem_151 h m hm).trans hh
    rw [hg', hh', hgh, sub_self]
    simp
  have hfin := congrArg (fun P => eval z (map (IsLocalRing.residue V) P)) aux_sym_8526
  simp only [map_sum, map_mul, map_one, aux_sym_6647, mul_zero, Finset.sum_const_zero] at hfin
  exact zero_ne_one hfin

theorem of_mvpoly_lem_190 {χ : MvPolynomial σ aux_sym_7787} (h : Irreducible χ) : AuxNs152 fun V => Irreducible (mvpolyCoeffSumDef_10 V χ) := by
  have h_step_30991 : χ ≠ 0 := h.ne_zero
  have aux_sym_1538 : 1 ≤ χ.totalDegree := mvpoly_le_lem_220 h_step_30991 h.not_isUnit
  obtain ⟨m0, hm0, h_step_6672⟩ : ∃ m0 ∈ χ.support, m0.degree = χ.totalDegree := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hlt : ∀ m ∈ χ.support, m.degree ≤ χ.totalDegree - 1 := fun m hm => by
      have h1 := mvpoly_le_lem_151 χ m hm
      have h2 := hno m hm
      omega
    have h3 : χ.totalDegree ≤ χ.totalDegree - 1 := by
      unfold totalDegree
      exact Finset.sup_le fun m hm => hlt m hm
    omega
  obtain ⟨M, hM, hMp⟩ := AuxNs152.aux_decl_400 (AuxNs152.aux_decl_400 (AuxNs152.aux_sym_6371 χ) (AuxNs152.aux_sym_6371 (C (χ.coeff m0)⁻¹ : MvPolynomial σ aux_sym_7787)))
    (AuxNs152.all (fun a : Fin χ.totalDegree => mvpoly_le_lem_88 χ h a))
  refine ⟨M, hM, fun p hp h_step_41104 V hV => ?_⟩
  obtain ⟨⟨h_step_25948, hinv⟩, aux_sym_5024⟩ := hMp p hp h_step_41104 V hV
  obtain ⟨h_step_11138, h_step_20672, h_step_46616⟩ := mvpoly_local_ring_eq_of_coeff_lem V χ h_step_25948
  have aux_sym_1515 : ((h_step_11138.coeff m0 : V) : aux_sym_7787) = χ.coeff m0 := by rw [← h_step_20672, coeff_map]; rfl
  have hnz : χ.coeff m0 ≠ 0 := mem_support_iff.1 hm0
  have hi : (χ.coeff m0)⁻¹ ∈ V := by simpa using hinv 0
  have hu : IsUnit (h_step_11138.coeff m0) :=
    IsUnit.of_mul_eq_one (⟨(χ.coeff m0)⁻¹, hi⟩ : V) (Subtype.ext (by simp [aux_sym_1515, hnz]))
  have hc0 : (mvpolyCoeffSumDef_10 V χ).coeff m0 ≠ 0 := by
    rw [← h_step_46616, coeff_map]
    exact (hu.map (IsLocalRing.residue V)).ne_zero
  have aux_sym_8036 : mvpolyCoeffSumDef_10 V χ ≠ 0 := fun h0 => hc0 (by rw [h0]; simp)
  have aux_sym_1561 : χ.totalDegree ≤ (mvpolyCoeffSumDef_10 V χ).totalDegree := h_step_6672 ▸ le_totalDegree (mem_support_iff.2 hc0)
  have hle : (mvpolyCoeffSumDef_10 V χ).totalDegree ≤ χ.totalDegree := by
    unfold mvpolyCoeffSumDef_10
    exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans (le_totalDegree hm))
  refine ⟨fun hu' => ?_, fun g k hgk => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu').2
    omega
  · by_contra hcon
    rw [not_or] at hcon
    have hg0 : g ≠ 0 := by rintro rfl; exact aux_sym_8036 (by rw [hgk, zero_mul])
    have aux_sym_6142 : k ≠ 0 := by rintro rfl; exact aux_sym_8036 (by rw [hgk, mul_zero])
    have hg1 := mvpoly_le_lem_220 hg0 hcon.1
    have aux_sym_6640 := mvpoly_le_lem_220 aux_sym_6142 hcon.2
    have hs := totalDegree_mul_of_isDomain hg0 aux_sym_6142
    rw [← hgk] at hs
    exact aux_sym_5024 ⟨g.totalDegree, by omega⟩ hg1 (show g.totalDegree < χ.totalDegree by omega) g k le_rfl
      (show k.totalDegree ≤ χ.totalDegree - g.totalDegree by omega) hgk.symm

variable {k : Type} [Field k] {n : ℕ}
structure AuxStruct121 (I : Ideal (MvPolynomial σ k)) (u : Fin n → MvPolynomial σ k) (θ Δ : MvPolynomial σ k) (N : ℕ) : Prop where
  out : ∃ χ : MvPolynomial (Option (Fin n)) k, Irreducible χ ∧ (optionEquivLeft k _ χ).Monic ∧ χ.degreeOf none = N ∧
    (∀ P, aeval (fun o => Option.elim o θ u) P ∈ I ↔ χ ∣ P) ∧ Δ - aeval (fun o => Option.elim o θ u) (pderiv none χ) ∈ I
  ne : Δ ∉ I
  int : ∀ i, ∃ ψ : MvPolynomial (Option (Fin n)) k, (optionEquivLeft k _ ψ).Monic ∧ aeval (fun o => Option.elim o (X i) u) ψ ∈ I
  aux_sym_4111 : ∀ i, ∃ Q : MvPolynomial (Option (Fin n)) k, Δ * X i - aeval (fun o => Option.elim o θ u) Q ∈ I
variable {I : Ideal (MvPolynomial σ k)} {u : Fin n → MvPolynomial σ k} {θ Δ : MvPolynomial σ k} {N : ℕ}
theorem mem_of_mvpoly_lem_59 (hr : ∀ a, Δ * a ∈ I → a ∈ I) (d : ℕ) (a : MvPolynomial σ k)
    (ha : Δ ^ d * a ∈ I) : a ∈ I := by
  induction d generalizing a with
  | zero => simpa using ha
  | succ d ih => exact hr a (ih (Δ * a) (by rwa [pow_succ, mul_assoc] at ha))
theorem mvpoly_ideal_eq_lem_11 (h : AuxStruct121 I u θ Δ N) (f : MvPolynomial σ k) :
    ∃ d : ℕ, ∃ Q : MvPolynomial (Option (Fin n)) k,
      Ideal.Quotient.mk I (Δ ^ d * f) = Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) Q) := by
  obtain ⟨χ, -, -, -, -, hD⟩ := h.out
  have hD' : Ideal.Quotient.mk I Δ =
      Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) (pderiv none χ)) :=
    Ideal.Quotient.eq.mpr hD
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨dp, P, hP⟩ := hp
    obtain ⟨dq, Q, hQ⟩ := hq
    refine ⟨dp + dq, pderiv none χ ^ dq * P + pderiv none χ ^ dp * Q, ?_⟩
    simp only [map_mul, map_pow, map_add] at hP hQ ⊢
    rw [← hD', ← hP, ← hQ]
    ring
  | mul_X p i hp =>
    obtain ⟨d, P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := h.aux_sym_4111 i
    have hQ' := Ideal.Quotient.eq.mpr hQ
    refine ⟨d + 1, P * Q, ?_⟩
    simp only [map_mul, map_pow] at hP hQ' ⊢
    rw [← hP, ← hQ']
    ring
theorem AuxStruct121.aux_decl_50 (h : AuxStruct121 I u θ Δ N) (hr : ∀ a, Δ * a ∈ I → a ∈ I) : I.IsPrime := by
  obtain ⟨χ, hirr, -, -, aux_sym_2075, -⟩ := h.out
  have hp : Prime χ := irreducible_iff_prime.mp hirr
  refine Ideal.isPrime_iff.mpr ⟨fun htop => h.ne (by rw [htop]; exact Submodule.mem_top), ?_⟩
  intro x y hxy
  obtain ⟨d, P, hP⟩ := mvpoly_ideal_eq_lem_11 h x
  obtain ⟨e, Q, hQ⟩ := mvpoly_ideal_eq_lem_11 h y
  have hPQ : aeval (fun o => Option.elim o θ u) (P * Q) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, ← hP, ← hQ,
      ← map_mul (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    have hxy' : Δ ^ d * x * (Δ ^ e * y) = Δ ^ d * Δ ^ e * (x * y) := by ring
    rw [hxy']
    exact I.mul_mem_left _ hxy
  rcases hp.dvd_or_dvd ((aux_sym_2075 _).mp hPQ) with h1 | h1
  · left
    refine mem_of_mvpoly_lem_59 hr d x ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hP, Ideal.Quotient.eq_zero_iff_mem]
    exact (aux_sym_2075 _).mpr h1
  · right
    refine mem_of_mvpoly_lem_59 hr e y ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hQ, Ideal.Quotient.eq_zero_iff_mem]
    exact (aux_sym_2075 _).mpr h1
theorem poly_aeval_mem_lem_2 {A K L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] (t : L) (ht : Algebra.adjoin K {t} = ⊤)
    (h_step_31185 : IsIntegral A t) (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : L)
    (hc : IsIntegral A c) : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have hK : minpoly K t = (minpoly A t).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K h_step_31185
  have hd : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) = Polynomial.aeval t (Polynomial.derivative (minpoly A t)) := by
    rw [hK, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have h_step_12115 : IsIntegral K t := h_step_31185.tower_top
  have h_step_43479 : IsSeparable K t := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible h_step_12115)]
    intro h0
    apply hsep
    rw [← hd, h0, map_zero]
  have htop : IntermediateField.adjoin K {t} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin K {t} := by rw [ht]; exact Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin K {t} hx
  have h1 : Algebra.IsSeparable K (IntermediateField.adjoin K {t}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).2 h_step_43479
  have : Algebra.IsSeparable K L :=
    Algebra.IsSeparable.of_algHom K (IntermediateField.adjoin K {t})
      (((IntermediateField.equivOfEq htop).symm.toAlgHom).comp
        (IntermediateField.topEquiv (F := K) (E := L)).symm.toAlgHom)
  have hmem : c ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {t})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hai : IsIntegral A a := adjoin_le_integralClosure h_step_31185 ha
    rw [Algebra.traceForm_apply]
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := K) (hc.mul hai))
    exact Submodule.mem_one.2 ⟨r, hr⟩
  rw [traceForm_dualSubmodule_adjoin A K ht h_step_31185, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨b, hb, hbc⟩ := hmem
  have aux_sym_8036 : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) ≠ 0 := hd ▸ hsep
  rw [← hd, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ aux_sym_8036, one_mul]
  exact hb

theorem mvpoly_poly_of_option_lem {ι R : Type} [CommRing R] (P : MvPolynomial (Option ι) R) :
    MvPolynomial.optionEquivLeft R ι (MvPolynomial.pderiv none P) =
      Polynomial.derivative (MvPolynomial.optionEquivLeft R ι P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.derivative_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    cases i with
    | none =>
      simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.pderiv_X_self]
      ring
    | some j =>
      simp [MvPolynomial.optionEquivLeft_X_some, MvPolynomial.pderiv_X_of_ne]
      ring

theorem mvpoly_poly_lem_41 {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (s : Ω) (P : MvPolynomial (Option ι) k) :
    Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      MvPolynomial.aeval (fun o => Option.elim o s x) P := by
  have : ((Polynomial.aeval s : Polynomial (Algebra.adjoin k (Set.range x)) →ₐ[_] Ω).restrictScalars k).comp
      hx.mvPolynomialOptionEquivPolynomialAdjoin.toAlgHom =
      MvPolynomial.aeval (fun o => Option.elim o s x) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_none]
    | some i =>
      simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_some,
        hx.algebraMap_aevalEquiv]
  exact DFunLike.congr_fun this P

theorem poly_aeval_mem_of_intermediate_field_lem_6 {A K Ω : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [Algebra A Ω]
    [IsScalarTower A K Ω] (t : Ω) (h_step_31185 : IsIntegral A t)
    (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : Ω)
    (h_step_55273 : c ∈ IntermediateField.adjoin K {t}) (hc : IsIntegral A c) :
    Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have h_step_12115 : IsIntegral K t := h_step_31185.tower_top
  have : FiniteDimensional K (IntermediateField.adjoin K {t}) :=
    IntermediateField.adjoin.finiteDimensional h_step_12115
  have : IsScalarTower A (IntermediateField.adjoin K {t}) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : IntermediateField.adjoin K {t} →ₐ[A] Ω :=
    IsScalarTower.toAlgHom A (IntermediateField.adjoin K {t}) Ω
  have hf : Function.Injective f := fun a b h => (algebraMap (IntermediateField.adjoin K {t}) Ω).injective h
  let tg : IntermediateField.adjoin K {t} := IntermediateField.AdjoinSimple.gen K t
  have h_step_48690 : f tg = t := rfl
  have aux_sym_2099 : minpoly A tg = minpoly A t :=
    (minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K {t}) Ω).injective tg).symm
  have h_step_38266 : IsIntegral A tg := (isIntegral_algHom_iff f hf).1 h_step_31185
  have htop : Algebra.adjoin K {tg} = ⊤ := by
    have := (IntermediateField.adjoin.powerBasis h_step_12115).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at this
  have hc' : IsIntegral A (⟨c, h_step_55273⟩ : IntermediateField.adjoin K {t}) :=
    (isIntegral_algHom_iff f hf).1 hc
  have h_step_54826 : Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) ≠ 0 := by
    rw [aux_sym_2099]
    intro h0
    apply hsep
    have h1 := congrArg f h0
    rw [← Polynomial.aeval_algHom_apply, h_step_48690, map_zero] at h1
    exact h1
  have key := poly_aeval_mem_lem_2 tg htop h_step_38266 h_step_54826 ⟨c, h_step_55273⟩ hc'
  have aux_sym_4295 : f (Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) * ⟨c, h_step_55273⟩) ∈
      (Algebra.adjoin A {tg}).map f := Subalgebra.mem_map.2 ⟨_, key, rfl⟩
  rw [AlgHom.map_adjoin_singleton, map_mul, ← Polynomial.aeval_algHom_apply, h_step_48690, aux_sym_2099] at aux_sym_4295
  exact aux_sym_4295

theorem option_aeval_of_mvpoly_lem_5 {ι τ Ω : Type} [Field Ω] [Algebra k Ω] (y : τ → Ω)
    (θ : MvPolynomial τ k) (u : ι → MvPolynomial τ k) (P : MvPolynomial (Option ι) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) P := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hf : (fun o : Option ι => aeval y (Option.elim o θ u)) =
      fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a)) := by
    funext o
    cases o <;> rfl
  rw [hf]

theorem poly_eq_of_mvpoly_lem_8 {ι : Type} (P : MvPolynomial ι k) :
    optionEquivLeft k ι (rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

open IntermediateField.algebraAdjoinAdjoin in
theorem intermediate_field_aeval_eq_lem_2 (h : AuxStruct121 I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω]
    {y : σ → Ω} (hy : aux_sym_407 k y = I) (t : Ω) (ht : aeval y θ = t) (ub : Fin n → Ω)
    (aux_sym_1520 : ∀ a, aeval y (u a) = ub a) :
    (IntermediateField.adjoin k (Set.range ub)).relfinrank
        (IntermediateField.adjoin k (Set.range y)) = N ∧
      ∀ c ∈ IntermediateField.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range y)) c →
        aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) := by
  obtain ⟨χ, hirr, h_step_16576, aux_sym_8921, aux_sym_2075, hΔ⟩ := h.out
  have hI : ∀ P, P ∈ I ↔ aeval y P = 0 := fun P => by rw [← hy]; exact RingHom.mem_ker
  have h_step_55675 : (fun o : Option (Fin n) => Option.elim o (aeval y θ) (fun a => aeval y (u a))) =
      fun o => Option.elim o t ub := by
    funext o
    cases o with
    | none => exact ht
    | some a => exact aux_sym_1520 a
  have hcomp : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o t ub) P := fun P => by
    rw [option_aeval_of_mvpoly_lem_5, h_step_55675]
  have aux_sym_6647 : ∀ P, χ ∣ P → aeval (fun o => Option.elim o t ub) P = 0 := fun P hP => by
    rw [← hcomp]; exact (hI _).1 ((aux_sym_2075 P).2 hP)
  have h_step_39194 : aeval y Δ = aeval (fun o => Option.elim o t ub) (pderiv none χ) := by
    have := (hI _).1 hΔ
    rw [map_sub, sub_eq_zero, hcomp] at this
    exact this
  have h_step_392 : aeval y Δ ≠ 0 := fun h0 => h.ne ((hI Δ).2 h0)
  have aux_sym_1276 : (optionEquivLeft k (Fin n) χ).natDegree = N := by
    rw [natDegree_optionEquivLeft, aux_sym_8921]
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have h1 : optionEquivLeft k (Fin n) χ = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero h_step_16576 (aux_sym_1276.trans h0)
      have h2 : χ = 1 := (optionEquivLeft k (Fin n)).injective (by rw [h1, map_one])
      exact hirr.not_isUnit (h2 ▸ isUnit_one)
    · exact h0
  have hx : AlgebraicIndependent k ub := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    have hQ : aeval (fun o => Option.elim o t ub) (rename some P) = 0 := by
      rw [aeval_rename]; exact hP
    have hdvd : χ ∣ rename some P := (aux_sym_2075 _).1 ((hI _).2 (by rw [hcomp]; exact hQ))
    have h3 := map_dvd (optionEquivLeft k (Fin n)) hdvd
    rw [poly_eq_of_mvpoly_lem_8] at h3
    have h4 := Polynomial.natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.2 hP0)
    rw [Polynomial.natDegree_C, aux_sym_1276] at h4
    omega
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range ub)) :=
    IsIntegrallyClosed.of_equiv hx.aevalEquiv.toRingEquiv
  have heqv : ∀ P, hx.mvPolynomialOptionEquivPolynomialAdjoin P =
      (optionEquivLeft k (Fin n) P).map
        (hx.aevalEquiv : MvPolynomial (Fin n) k →+* Algebra.adjoin k (Set.range ub)) :=
    fun P => rfl
  have aux_sym_398 : ∀ (s : Ω) P, Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      aeval (fun o => Option.elim o s ub) P := mvpoly_poly_lem_41 ub hx
  have h_step_42066 : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).Monic := by
    rw [heqv]; exact h_step_16576.map _
  have h_step_9670 : Irreducible (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) :=
    (MulEquiv.irreducible_iff hx.mvPolynomialOptionEquivPolynomialAdjoin.toMulEquiv).2 hirr
  have h_step_20209 : Polynomial.aeval t (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) = 0 := by
    rw [aux_sym_398]; exact aux_sym_6647 χ dvd_rfl
  have h_step_31185 : IsIntegral (Algebra.adjoin k (Set.range ub)) t :=
    ⟨_, h_step_42066, by rw [← Polynomial.aeval_def]; exact h_step_20209⟩
  have h_step_27337 : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).natDegree = N := by
    rw [heqv, Polynomial.natDegree_map_eq_of_injective hx.aevalEquiv.injective, aux_sym_1276]
  have h_step_9581 : minpoly (IntermediateField.adjoin k (Set.range ub)) t =
      (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).map
        (algebraMap (Algebra.adjoin k (Set.range ub)) (IntermediateField.adjoin k (Set.range ub))) := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (h_step_42066.map _)).symm
    · exact (h_step_42066.irreducible_iff_irreducible_map_fraction_map).1 h_step_9670
    · rw [Polynomial.aeval_map_algebraMap]; exact h_step_20209
  have h_step_3001 : minpoly (Algebra.adjoin k (Set.range ub)) t =
      hx.mvPolynomialOptionEquivPolynomialAdjoin χ := by
    have := minpoly.isIntegrallyClosed_eq_field_fractions'
      (IntermediateField.adjoin k (Set.range ub)) h_step_31185
    rw [h_step_9581] at this
    exact (Polynomial.map_injective _ (IsFractionRing.injective (Algebra.adjoin k (Set.range ub))
      (IntermediateField.adjoin k (Set.range ub))) this).symm
  have aux_sym_2511 : Polynomial.aeval t (Polynomial.derivative
      (minpoly (Algebra.adjoin k (Set.range ub)) t)) = aeval y Δ := by
    rw [h_step_3001, heqv, Polynomial.derivative_map, ← mvpoly_poly_of_option_lem, ← heqv, aux_sym_398, h_step_39194]
  have h_step_33645 : ∀ P, aeval y P ∈ Algebra.adjoin k (Set.range y) := fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  have h_step_48323 : ∀ P, aeval y P ∈ IntermediateField.adjoin k (Set.range y) := fun P =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (h_step_33645 P)
  have aux_sym_2575 : IntermediateField.adjoin k (Set.range ub) ≤ IntermediateField.adjoin k (Set.range y) :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; rw [← aux_sym_1520]; exact h_step_48323 (u a))
  have h_step_9549 : ∀ P : MvPolynomial (Option (Fin n)) k, aeval (fun o => Option.elim o t ub) P ∈
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    intro P
    have hle : Algebra.adjoin k (Set.range (fun o : Option (Fin n) => Option.elim o t ub)) ≤
        ((IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars
          k).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact IntermediateField.mem_adjoin_simple_self _ t
      | some a =>
        exact IntermediateField.algebraMap_mem _
          (⟨ub a, IntermediateField.subset_adjoin k _ ⟨a, rfl⟩⟩ : IntermediateField.adjoin k (Set.range ub))
    exact hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have h_step_1973 : IntermediateField.adjoin k (Set.range y) ≤
      (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨Q, hQ⟩ := h.aux_sym_4111 i
    have hQ' := (hI _).1 hQ
    rw [map_sub, map_mul, aeval_X, sub_eq_zero, hcomp] at hQ'
    have hyi : y i = aeval (fun o => Option.elim o t ub) Q / aeval y Δ := by
      rw [← hQ', mul_div_cancel_left₀ _ h_step_392]
    show y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}
    rw [hyi]
    exact div_mem (h_step_9549 Q) (by rw [h_step_39194]; exact h_step_9549 _)
  have h_step_12015 : IntermediateField.extendScalars aux_sym_2575 =
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    apply le_antisymm
    · intro x hx'
      exact h_step_1973 ((IntermediateField.mem_extendScalars aux_sym_2575).1 hx')
    · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_extendScalars, ← ht]
      exact h_step_48323 θ
  constructor
  · rw [IntermediateField.relfinrank_eq_finrank_of_le aux_sym_2575, h_step_12015,
      IntermediateField.adjoin.finrank h_step_31185.tower_top, h_step_9581, h_step_42066.natDegree_map, h_step_27337]
  · intro c hc hint
    have h_step_7954 : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} :=
      h_step_1973 hc
    have hyi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range ub)) (y i) := by
      intro i
      obtain ⟨ψ, h_step_38366, hψ⟩ := h.int i
      refine ⟨hx.mvPolynomialOptionEquivPolynomialAdjoin ψ, ?_, ?_⟩
      · rw [heqv]; exact h_step_38366.map _
      · rw [← Polynomial.aeval_def, aux_sym_398]
        have h5 := (hI _).1 hψ
        rw [option_aeval_of_mvpoly_lem_5, aeval_X] at h5
        have h_step_21865 : (fun o : Option (Fin n) => Option.elim o (y i) (fun a => aeval y (u a))) =
            fun o => Option.elim o (y i) ub := by
          funext o
          cases o with
          | none => rfl
          | some a => exact aux_sym_1520 a
        rw [h_step_21865] at h5
        exact h5
    have hBint : ∀ b ∈ Algebra.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range ub)) b := by
      intro b hb
      have hle : Algebra.adjoin k (Set.range y) ≤
          (integralClosure (Algebra.adjoin k (Set.range ub)) Ω).restrictScalars k := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hyi i
      exact hle hb
    have hAB : Algebra.adjoin k (Set.range ub) ≤ Algebra.adjoin k (Set.range y) :=
      Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; rw [← aux_sym_1520]; exact h_step_33645 (u a))
    let _ : Algebra (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      (Subalgebra.inclusion hAB).toAlgebra
    have : IsScalarTower (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Algebra.IsIntegral (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      ⟨fun b => (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range ub))
        (Algebra.adjoin k (Set.range y)) Ω) (fun a b h => Subtype.val_injective h)).1
          (hBint b b.2)⟩
    have h_step_54585 : IsIntegral (Algebra.adjoin k (Set.range ub)) c := isIntegral_trans c hint
    have key := poly_aeval_mem_of_intermediate_field_lem_6 (K := IntermediateField.adjoin k (Set.range ub)) t h_step_31185
      (by rw [aux_sym_2511]; exact h_step_392) c h_step_7954 h_step_54585
    rw [aux_sym_2511] at key
    have h_step_22545 : (Algebra.adjoin (Algebra.adjoin k (Set.range ub)) {t}).restrictScalars k ≤
        Algebra.adjoin k (Set.range y) := by
      rw [← Algebra.adjoin_union_eq_adjoin_adjoin, Algebra.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | rfl)
      · rw [← aux_sym_1520]; exact h_step_33645 (u a)
      · rw [← ht]; exact h_step_33645 θ
    exact h_step_22545 key

theorem AuxStruct121.aux_decl_449 (h : AuxStruct121 I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y : σ → Ω} (hy : aux_sym_407 k y = I) :
    (adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) = N ∧
    ∀ c ∈ adjoin k (Set.range y), IsIntegral (Algebra.adjoin k (Set.range y)) c →
      aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) :=
  intermediate_field_aeval_eq_lem_2 h hy _ rfl _ (fun _ => rfl)
theorem aeval_mem_of_mvpoly_alg_hom_lem_5 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x : ι → Ω) (hx : ∀ i, x i ∈ O) (P : MvPolynomial ι k) :
    aeval x P ∈ O := by
  induction P using MvPolynomial.induction_on
  next a => simpa using hk a
  next p q hp hq => simpa using add_mem hp hq
  next p i hp => simpa using mul_mem hp (hx i)

theorem aeval_lt_of_mvpoly_alg_hom_lem_3 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x x' : ι → Ω) (hx : ∀ i, x i ∈ O) (hx' : ∀ i, x' i ∈ O)
    (hd : ∀ i, O.valuation (x' i - x i) < 1) (P : MvPolynomial ι k) :
    O.valuation (aeval x' P - aeval x P) < 1 := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq =>
    have e : aeval x' (p + q) - aeval x (p + q) = (aeval x' p - aeval x p) + (aeval x' q - aeval x q) := by
      simp only [map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ hp hq
  next p i hp =>
    have e : aeval x' (p * X i) - aeval x (p * X i) =
        (aeval x' p - aeval x p) * x' i + aeval x p * (x' i - x i) := by
      simp only [map_mul, aeval_X]; ring
    rw [e]
    have h1 : O.valuation ((aeval x' p - aeval x p) * x' i) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (hx' i))) hp
    have h2 : O.valuation (aeval x p * (x' i - x i)) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (aeval_mem_of_mvpoly_alg_hom_lem_5 O hk x hx p))) (hd i)
    exact Valuation.map_add_lt _ h1 h2

theorem mvpoly_option_eq_of_alg_hom_lem {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (U : ι → Ω) (hU : ∀ i, U i ∈ O) (s s' : Ω) (hs : s ∈ O)
    (hs' : s' ∈ O) (P : MvPolynomial (Option ι) k) : ∃ e ∈ O,
    aeval (fun o => Option.elim o s' U) P - aeval (fun o => Option.elim o s U) P -
      (s' - s) * aeval (fun o => Option.elim o s U) (pderiv none P) = (s' - s) ^ 2 * e := by
  have hW : ∀ o : Option ι, Option.elim o s U ∈ O := fun o => by cases o <;> simp [hs, hU]
  induction P using MvPolynomial.induction_on
  next a =>
    exact ⟨0, zero_mem O, by simp⟩
  next p q hp hq =>
    obtain ⟨e1, he1, h1⟩ := hp
    obtain ⟨e2, aux_sym_5187, h2⟩ := hq
    refine ⟨e1 + e2, add_mem he1 aux_sym_5187, ?_⟩
    simp only [map_add]
    linear_combination h1 + h2
  next p j hp =>
    obtain ⟨e, he, h⟩ := hp
    cases j with
    | none =>
      refine ⟨aeval (fun o => Option.elim o s U) (pderiv none p) + e * s',
        add_mem (aeval_mem_of_mvpoly_alg_hom_lem_5 O hk _ hW _) (mul_mem he hs'), ?_⟩
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X_self, map_add, aeval_X, map_one,
        Option.elim_none]
      linear_combination s' * h
    | some i =>
      refine ⟨e * U i, mul_mem he (hU i), ?_⟩
      have h0 : pderiv (none : Option ι) (X (some i) : MvPolynomial (Option ι) k) = 0 :=
        pderiv_X_of_ne (Option.some_ne_none i)
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h0, map_zero, Option.elim_some, Option.elim_none]
      linear_combination U i * h
theorem AuxStruct121.aux_sym_3679 (h : AuxStruct121 I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y y' : σ → Ω} (hy : I ≤ aux_sym_407 k y)
    (hy' : I ≤ aux_sym_407 k y') (hu : ∀ a, aeval y' (u a) = aeval y (u a)) {O : ValuationSubring Ω} {D} (hc : auxDef_1495 O y D) (hD : Δ ∉ D)
    (hn : ∀ i, O.valuation (y' i - y i) < 1) : y' = y := by
  obtain ⟨hk, h_step_33697, hD'⟩ := hc
  obtain ⟨χ, -, -, -, hχ, hΔ⟩ := h.out
  have h_step_25538 : ∀ i, y' i ∈ O := fun i => by
    have := add_mem (h_step_33697 i) ((O.valuation_le_one_iff _).mp (hn i).le)
    simpa using this
  have comp : ∀ (x : σ → Ω) (P : MvPolynomial (Option (Fin n)) k),
      aeval x (aeval (fun o => Option.elim o θ u) P) =
        aeval (fun o => Option.elim o (aeval x θ) (fun a => aeval x (u a))) P := by
    intro x P
    rw [show (fun o : Option (Fin n) => Option.elim o (aeval x θ) (fun a => aeval x (u a))) =
      fun o => aeval x (Option.elim o θ u) from by funext o; cases o <;> rfl]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ker : ∀ x : σ → Ω, I ≤ aux_sym_407 k x → ∀ P ∈ I, aeval x P = 0 := fun x hx P hP => RingHom.mem_ker.mp (hx hP)
  have h0 : aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) χ = 0 := by
    rw [← comp]; exact ker y hy _ ((hχ χ).mpr dvd_rfl)
  have h_step_51736 : aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) χ = 0 := by
    have := comp y' χ
    simp only [hu] at this
    rw [← this]; exact ker y' hy' _ ((hχ χ).mpr dvd_rfl)
  have hd : aeval y Δ = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    rw [← comp]; have := ker y hy _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hd' : aeval y' Δ = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    have e := comp y' (pderiv none χ)
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hv1 : O.valuation (aeval y Δ) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (aeval_mem_of_mvpoly_alg_hom_lem_5 O hk y h_step_33697 Δ))
      (not_lt.mp fun hlt => hD ((hD' Δ).mpr hlt))
  have hδ : O.valuation (aeval y' θ - aeval y θ) < 1 := aeval_lt_of_mvpoly_alg_hom_lem_3 O hk y y' h_step_33697 h_step_25538 hn θ
  obtain ⟨e, h_step_32639, he⟩ := mvpoly_option_eq_of_alg_hom_lem O hk (fun a => aeval y (u a))
    (fun a => aeval_mem_of_mvpoly_alg_hom_lem_5 O hk y h_step_33697 (u a)) (aeval y θ) (aeval y' θ)
    (aeval_mem_of_mvpoly_alg_hom_lem_5 O hk y h_step_33697 θ) (aeval_mem_of_mvpoly_alg_hom_lem_5 O hk y' h_step_25538 θ) χ
  rw [h0, h_step_51736, ← hd] at he
  have h_step_36891 : aeval y' θ = aeval y θ := by
    by_contra aux_sym_8036
    have hne' : aeval y' θ - aeval y θ ≠ 0 := sub_ne_zero.mpr aux_sym_8036
    have hb : aeval y Δ = -((aeval y' θ - aeval y θ) * e) := by
      apply mul_left_cancel₀ hne'
      linear_combination -he
    rw [hb, Valuation.map_neg, Valuation.map_mul] at hv1
    have : O.valuation (aeval y' θ - aeval y θ) * O.valuation e < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr h_step_32639)) hδ
    rw [hv1] at this
    exact lt_irrefl _ this
  have h_step_40691 : aeval y' Δ = aeval y Δ := by rw [hd', hd, h_step_36891]
  have h_step_36501 : aeval y Δ ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hv1
    exact zero_ne_one hv1
  funext i
  obtain ⟨Q, hQ⟩ := h.aux_sym_4111 i
  have e1 : aeval y Δ * y i = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) Q := by
    rw [← comp]; have := ker y hy _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  have e2 : aeval y' Δ * y' i = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) Q := by
    have e := comp y' Q
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  rw [h_step_40691, h_step_36891, ← e1] at e2
  exact mul_left_cancel₀ h_step_36501 e2
theorem poly_eq_of_mvpoly_ring_hom_lem {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Option τ) R) :
    optionEquivLeft S τ (map f P) = Polynomial.map (map f) (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem mvpoly_poly_eq_of_option_lem_8 {R τ : Type} [CommRing R] (P : MvPolynomial (Option τ) R) :
    optionEquivLeft R τ (pderiv none P) = Polynomial.derivative (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    cases o <;> simp [pderiv_X] <;> ring

theorem aux_eq_zero_lem_440 (V : ValuationSubring aux_sym_7787) : localRingDef_8 V 0 = 0 := by
  unfold localRingDef_8; rw [dif_pos V.zero_mem]; exact map_zero _

theorem coeff_eq_of_mvpoly_lem_4 (V : ValuationSubring aux_sym_7787) {ι : Type} (P : MvPolynomial ι aux_sym_7787) (m : ι →₀ ℕ) :
    (mvpolyCoeffSumDef_10 V P).coeff m = localRingDef_8 V (P.coeff m) := by
  classical
  unfold mvpolyCoeffSumDef_10
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, aux_eq_zero_lem_440]

theorem local_ring_alg_hom_eq_of_mvpoly_lem (V : ValuationSubring aux_sym_7787) {ι : Type} (P : MvPolynomial ι V) :
    mvpolyCoeffSumDef_10 V (map (algebraMap V aux_sym_7787) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [coeff_eq_of_mvpoly_lem_4, coeff_map, coeff_map]
  unfold localRingDef_8
  have hm : (algebraMap V aux_sym_7787) (P.coeff m) ∈ V := (P.coeff m).2
  rw [dif_pos hm]
  rfl

theorem mvpoly_alg_hom_eq_lem_18 (V : ValuationSubring aux_sym_7787) {ι : Type} {P : MvPolynomial ι aux_sym_7787} (h : mvpolyCoeffDef_13 V P) :
    ∃ P' : MvPolynomial ι V, map (algebraMap V aux_sym_7787) P' = P := by
  have : P ∈ Set.range (map (algebraMap V aux_sym_7787) : MvPolynomial ι V →+* _) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h m⟩, rfl⟩
  exact this

theorem mvpoly_ring_hom_injective_lem (V : ValuationSubring aux_sym_7787) (ι : Type) :
    Function.Injective (map (algebraMap V aux_sym_7787) : MvPolynomial ι V →+* MvPolynomial ι aux_sym_7787) :=
  map_injective _ Subtype.val_injective

theorem ideal_local_ring_eq_of_mvpoly_lem_2 (V : ValuationSubring aux_sym_7787) {ι : Type} (J : Ideal (MvPolynomial ι aux_sym_7787)) :
    mvpolyIdealCoeffDef_3 V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (algebraMap V aux_sym_7787)) J) := by
  unfold mvpolyIdealCoeffDef_3
  rw [Ideal.map]
  congr 1
  ext x
  constructor
  · rintro ⟨P, ⟨hI, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := mvpoly_alg_hom_eq_lem_18 V hV
    exact ⟨P', hI, (local_ring_alg_hom_eq_of_mvpoly_lem V P').symm⟩
  · rintro ⟨P', hP', rfl⟩
    exact ⟨map (algebraMap V aux_sym_7787) P', ⟨hP', fun m => by rw [coeff_map]; exact (P'.coeff m).2⟩,
      local_ring_alg_hom_eq_of_mvpoly_lem V P'⟩

theorem mvpoly_local_ring_iff_of_ideal_lem (V : ValuationSubring aux_sym_7787) {ι : Type} (J : Ideal (MvPolynomial ι aux_sym_7787))
    (x : MvPolynomial ι (aux_sym_8642 V)) :
    x ∈ mvpolyIdealCoeffDef_3 V J ↔ ∃ j : MvPolynomial ι V, map (algebraMap V aux_sym_7787) j ∈ J ∧ map (IsLocalRing.residue V) j = x := by
  rw [ideal_local_ring_eq_of_mvpoly_lem_2, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  rfl

theorem of_mvpoly_poly_lem_26 {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {c P : MvPolynomial (Option τ) R} (hc : (optionEquivLeft R τ c).Monic) (h : map f c ∣ map f P) : c ∣ P := by
  rw [← map_dvd_iff (optionEquivLeft R τ), ← Polynomial.modByMonic_eq_zero_iff_dvd hc]
  apply Polynomial.map_injective (map f) (map_injective f hf)
  rw [Polynomial.map_modByMonic _ hc, Polynomial.map_zero, ← poly_eq_of_mvpoly_ring_hom_lem, ← poly_eq_of_mvpoly_ring_hom_lem,
    Polynomial.modByMonic_eq_zero_iff_dvd, map_dvd_iff]
  · exact h
  · rw [poly_eq_of_mvpoly_ring_hom_lem]; exact hc.map _

theorem local_ring_mem_of_mvpoly_ideal_lem (V : ValuationSubring aux_sym_7787) {ι : Type} (J : Ideal (MvPolynomial ι aux_sym_7787))
    (j : MvPolynomial ι V) (h : map (algebraMap V aux_sym_7787) j ∈ J) : map (IsLocalRing.residue V) j ∈ mvpolyIdealCoeffDef_3 V J :=
  (mvpoly_local_ring_iff_of_ideal_lem V J _).mpr ⟨j, h, rfl⟩

theorem option_aeval_of_mvpoly_lem_6 {R S τ : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (t : MvPolynomial τ R) (w : Fin n → MvPolynomial τ R) (P : MvPolynomial (Option (Fin n)) R) :
    aeval (fun o => Option.elim o (map f t) fun a => map f (w a)) (map f P) =
      map f (aeval (fun o => Option.elim o t w) P) := by
  have h_step_55675 : (fun o : Option (Fin n) => Option.elim o (map f t) fun a => map f (w a)) =
      fun o => map f (Option.elim o t w) := by
    funext o; cases o <;> rfl
  rw [h_step_55675, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem poly_of_mvpoly_ring_hom_lem {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {P : MvPolynomial (Option τ) R} (h : (optionEquivLeft S τ (map f P)).Monic) : (optionEquivLeft R τ P).Monic := by
  rw [poly_eq_of_mvpoly_ring_hom_lem] at h
  exact Polynomial.monic_of_injective (map_injective f hf) h

theorem aeval_mem_of_mvpoly_ideal_lem_6 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (e : ι → MvPolynomial τ R)
    (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J) (k : ℕ) : D ^ k - aeval e (d ^ k) ∈ J := by
  rw [map_pow]
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow D (aeval e d) k
  rw [hc]
  exact J.mul_mem_right _ hD

theorem mvpoly_aeval_mem_of_ideal_lem_2 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (C0 : Ideal (MvPolynomial ι R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (aux_sym_8407 aux_sym_6691 : MvPolynomial τ R) (h1 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * aux_sym_8407 - aeval e q ∈ J)
    (h2 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * aux_sym_6691 - aeval e q ∈ J) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * (aux_sym_8407 + aux_sym_6691) - aeval e q ∈ J := by
  obtain ⟨aux_sym_1090, aux_sym_1323, aux_sym_1386, h1⟩ := h1
  obtain ⟨M2, aux_sym_1492, aux_sym_5010, h2⟩ := h2
  have p1 := aeval_mem_of_mvpoly_ideal_lem_6 J e D d hD aux_sym_1090
  have p2 := aeval_mem_of_mvpoly_ideal_lem_6 J e D d hD M2
  refine ⟨aux_sym_1090 + M2, d ^ M2 * aux_sym_1323 + d ^ aux_sym_1090 * aux_sym_1492, C0.add_mem (C0.mul_mem_left _ aux_sym_1386) (C0.mul_mem_left _ aux_sym_5010), ?_⟩
  have hx : D ^ (aux_sym_1090 + M2) * (aux_sym_8407 + aux_sym_6691) - aeval e (d ^ M2 * aux_sym_1323 + d ^ aux_sym_1090 * aux_sym_1492) =
      D ^ M2 * (D ^ aux_sym_1090 * aux_sym_8407 - aeval e aux_sym_1323) + (D ^ M2 - aeval e (d ^ M2)) * aeval e aux_sym_1323 +
        (D ^ aux_sym_1090 * (D ^ M2 * aux_sym_6691 - aeval e aux_sym_1492) + (D ^ aux_sym_1090 - aeval e (d ^ aux_sym_1090)) * aeval e aux_sym_1492) := by
    simp only [map_add, map_mul, map_pow]; ring
  rw [hx]
  exact J.add_mem (J.add_mem (J.mul_mem_left _ h1) (J.mul_mem_right _ p2))
    (J.add_mem (J.mul_mem_left _ h2) (J.mul_mem_right _ p1))

theorem mvpoly_ideal_mem_lem_10 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (b : MvPolynomial τ R) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ (⊤ : Ideal (MvPolynomial ι R)) ∧ D ^ M * b - aeval e q ∈ J := by
  induction b using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, trivial, by simp [algebraMap_eq]⟩
  | add p q hp hq => exact mvpoly_aeval_mem_of_ideal_lem_2 J ⊤ e D d hD p q hp hq
  | mul_X p i hp =>
    obtain ⟨M, q, -, h⟩ := hp
    refine ⟨M + 1, q * Q i, trivial, ?_⟩
    have hx : D ^ (M + 1) * (p * X i) - aeval e (q * Q i) =
        (D ^ M * p) * (D * X i - aeval e (Q i)) + aeval e (Q i) * (D ^ M * p - aeval e q) := by
      rw [map_mul]; ring
    rw [hx]
    exact J.add_mem (J.mul_mem_left _ (hQ i)) (J.mul_mem_left _ h)

theorem mvpoly_ideal_mem_lem_8 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (a : Ideal R) (b : MvPolynomial τ R)
    (hb : b ∈ Ideal.map (C : R →+* MvPolynomial τ R) a) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J := by
  have hc := mem_map_C_iff.mp hb
  rw [as_sum b]
  refine Finset.sum_induction _ (fun b => ∃ (M : ℕ) (q : MvPolynomial ι R),
      q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J)
    (fun x y hx hy => mvpoly_aeval_mem_of_ideal_lem_2 J _ e D d hD x y hx hy) ⟨0, 0, Ideal.zero_mem _, by simp⟩ ?_
  intro m _
  obtain ⟨M, r, -, h⟩ := mvpoly_ideal_mem_lem_10 J e D d hD Q hQ (monomial m 1)
  refine ⟨M, C (b.coeff m) * r, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc m)), ?_⟩
  have hx : D ^ M * monomial m (b.coeff m) - aeval e (C (b.coeff m) * r) =
      C (b.coeff m) * (D ^ M * monomial m 1 - aeval e r) := by
    rw [map_mul, aeval_C, algebraMap_eq, ← mul_one (b.coeff m), ← C_mul_monomial, mul_one]; ring
  rw [hx]
  exact J.mul_mem_left _ h

theorem mvpoly_of_poly_prime_lem {K τ : Type} [Field K] (c : MvPolynomial (Option τ) K) (hc : (optionEquivLeft K τ c).Monic)
    (hu : ¬ IsUnit c) (hN : ∀ p : ℕ, p.Prime → (p : K) = 0 → c.degreeOf none < p) : ¬ c ∣ pderiv none c := by
  intro hd
  rw [← map_dvd_iff (optionEquivLeft K τ), mvpoly_poly_eq_of_option_lem_8] at hd
  set F := optionEquivLeft K τ c with hF
  have aux_sym_8921 : F.natDegree = c.degreeOf none := natDegree_optionEquivLeft _ _
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · apply hu
    have h1 : F = 1 := hc.natDegree_eq_zero.mp h0
    have : c = 1 := (optionEquivLeft K τ).injective (by rw [← hF, h1, map_one])
    rw [this]; exact isUnit_one
  obtain ⟨k, hk⟩ : ∃ k, F.natDegree = k + 1 := ⟨F.natDegree - 1, by omega⟩
  have hK : ((k + 1 : ℕ) : K) ≠ 0 := by
    intro h0
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      have h2 := hN _ hp (ringChar.Nat.cast_ringChar)
      have h3 := Nat.le_of_dvd (by omega) h1
      omega
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      rw [hp] at h1
      have := Nat.eq_zero_of_zero_dvd h1
      omega
  have aux_sym_2511 : Polynomial.derivative F ≠ 0 := by
    intro h0
    have := congrArg (fun g => Polynomial.coeff g k) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at this
    rw [← hk, hc.coeff_natDegree, one_mul] at this
    apply hK
    have h2 : ((k : MvPolynomial τ K) + 1) = C (((k + 1 : ℕ) : K)) := by simp
    rw [h2] at this
    exact (C_eq_zero).mp this
  have h1 := Polynomial.natDegree_le_of_dvd hd aux_sym_2511
  have h2 := Polynomial.natDegree_derivative_lt (p := F) (by omega)
  omega

theorem AuxStruct121.aux_sym_27 {I : Ideal (MvPolynomial σ aux_sym_7787)} {u : Fin n → _} {θ Δ} (h : AuxStruct121 I u θ Δ N) :
    AuxNs152 fun V => AuxStruct121 (mvpolyIdealCoeffDef_3 V I) (fun a => mvpolyCoeffSumDef_10 V (u a)) (mvpolyCoeffSumDef_10 V θ) (mvpolyCoeffSumDef_10 V Δ) N := by
  obtain ⟨χ, hirr, h_step_16576, aux_sym_8921, hiff, hΔ⟩ := h.out
  choose ψ h_step_38366 hψ using h.int
  choose Q hQ using h.aux_sym_4111
  have key := AuxNs152.aux_decl_400 (AuxNs152.aux_sym_6371 χ) (AuxNs152.aux_decl_400 (AuxNs152.aux_sym_6371 θ) (AuxNs152.aux_decl_400 (AuxNs152.aux_sym_6371 Δ)
    (AuxNs152.aux_decl_400 (AuxNs152.all (q := fun a V => mvpolyCoeffDef_13 V (u a)) fun a => AuxNs152.aux_sym_6371 (u a))
    (AuxNs152.aux_decl_400 (AuxNs152.all (q := fun i V => mvpolyCoeffDef_13 V (ψ i)) fun i => AuxNs152.aux_sym_6371 (ψ i))
    (AuxNs152.aux_decl_400 (AuxNs152.all (q := fun i V => mvpolyCoeffDef_13 V (Q i)) fun i => AuxNs152.aux_sym_6371 (Q i))
    (AuxNs152.aux_decl_400 (of_mvpoly_lem_190 hirr) (AuxNs152.aux_decl_400 (of_mvpoly_ideal_lem_8 h.ne) (AuxNs152.aux_sym_7269 N))))))))
  obtain ⟨m, hm, hk⟩ := key
  refine ⟨m, hm, fun p hp aux_sym_6094 V hV => ?_⟩
  obtain ⟨h_step_25948, h_step_35864, h_step_4293, huV, h_step_14081, h_step_37018, h_step_46238, ⟨-, aux_sym_8036⟩, h_step_34892⟩ := hk p hp aux_sym_6094 V hV
  obtain ⟨χ', rfl⟩ := mvpoly_alg_hom_eq_lem_18 V h_step_25948
  obtain ⟨θ', rfl⟩ := mvpoly_alg_hom_eq_lem_18 V h_step_35864
  obtain ⟨Δ', rfl⟩ := mvpoly_alg_hom_eq_lem_18 V h_step_4293
  choose u' hu' using fun a => mvpoly_alg_hom_eq_lem_18 V (huV a)
  choose ψ' hψ' using fun i => mvpoly_alg_hom_eq_lem_18 V (h_step_14081 i)
  choose Q' hQ' using fun i => mvpoly_alg_hom_eq_lem_18 V (h_step_37018 i)
  obtain rfl : u = fun a => map (algebraMap V aux_sym_7787) (u' a) := funext fun a => (hu' a).symm
  obtain rfl : ψ = fun i => map (algebraMap V aux_sym_7787) (ψ' i) := funext fun i => (hψ' i).symm
  obtain rfl : Q = fun i => map (algebraMap V aux_sym_7787) (Q' i) := funext fun i => (hQ' i).symm
  simp only [local_ring_alg_hom_eq_of_mvpoly_lem] at h_step_46238 aux_sym_8036 ⊢
  have hinj := mvpoly_ring_hom_injective_lem V
  have h_step_38947 := poly_of_mvpoly_ring_hom_lem _ Subtype.val_injective h_step_16576
  have h_step_50931 : (optionEquivLeft (aux_sym_8642 V) (Fin n) (map (IsLocalRing.residue V) χ')).Monic := by
    rw [poly_eq_of_mvpoly_ring_hom_lem]; exact h_step_38947.map _
  have h_step_13311 : degreeOf none (map (IsLocalRing.residue V) χ') = N := by
    rw [← natDegree_optionEquivLeft, poly_eq_of_mvpoly_ring_hom_lem, h_step_38947.natDegree_map, natDegree_optionEquivLeft]
    rw [← natDegree_optionEquivLeft, poly_eq_of_mvpoly_ring_hom_lem, h_step_38947.natDegree_map, natDegree_optionEquivLeft] at aux_sym_8921
    exact aux_sym_8921
  set J' := Ideal.comap (map (algebraMap V aux_sym_7787) : MvPolynomial σ V →+* _) I with hJ'
  set e' : Option (Fin n) → MvPolynomial σ V := fun o => Option.elim o θ' u' with aux_sym_7719
  have hD : Δ' - aeval e' (pderiv none χ') ∈ J' := by
    rw [Ideal.mem_comap, map_sub, ← option_aeval_of_mvpoly_lem_6, ← pderiv_map]; exact hΔ
  have h_step_38694 : ∀ i, Δ' * X i - aeval e' (Q' i) ∈ J' := by
    intro i
    rw [Ideal.mem_comap, map_sub, map_mul, map_X, ← option_aeval_of_mvpoly_lem_6]; exact hQ i
  refine ⟨⟨map (IsLocalRing.residue V) χ', h_step_46238, h_step_50931, h_step_13311, ?_, ?_⟩, aux_sym_8036, ?_, ?_⟩
  · intro aux_sym_5800
    constructor
    · intro hmem
      obtain ⟨P', rfl⟩ := map_surjective _ IsLocalRing.residue_surjective aux_sym_5800
      rw [option_aeval_of_mvpoly_lem_6, mvpoly_local_ring_iff_of_ideal_lem] at hmem
      obtain ⟨j, h_step_10507, hj⟩ := hmem
      have hE : aeval e' P' - j ∈ Ideal.map (C : V →+* MvPolynomial σ V) (RingHom.ker (IsLocalRing.residue V)) := by
        rw [← ker_map, RingHom.mem_ker, map_sub, hj, sub_self]
      obtain ⟨M, q, hq, hMq⟩ := mvpoly_ideal_mem_lem_8 J' e' Δ' (pderiv none χ') hD Q' h_step_38694 _ _ hE
      have aux_sym_5406 := aeval_mem_of_mvpoly_ideal_lem_6 J' e' Δ' (pderiv none χ') hD M
      have h_step_7750 : j ∈ J' := h_step_10507
      have aux_sym_7472 : aeval e' (pderiv none χ' ^ M * P' - q) ∈ J' := by
        have hx : aeval e' (pderiv none χ' ^ M * P' - q) =
            -((Δ' ^ M - aeval e' (pderiv none χ' ^ M)) * aeval e' P') + (Δ' ^ M * (aeval e' P' - j) - aeval e' q)
              + Δ' ^ M * j := by
          rw [map_sub, map_mul]; ring
        rw [hx]
        exact J'.add_mem (J'.add_mem (J'.neg_mem (J'.mul_mem_right _ aux_sym_5406)) hMq) (J'.mul_mem_left _ h_step_7750)
      have h_step_37899 : map (algebraMap V aux_sym_7787) χ' ∣ map (algebraMap V aux_sym_7787) (pderiv none χ' ^ M * P' - q) := by
        rw [← hiff, option_aeval_of_mvpoly_lem_6]; exact aux_sym_7472
      have h_step_25847 := map_dvd (map (IsLocalRing.residue V))
        (of_mvpoly_poly_lem_26 _ Subtype.val_injective h_step_38947 h_step_37899)
      have aux_sym_2439 : map (IsLocalRing.residue V) q = 0 := by
        rw [← RingHom.mem_ker, ker_map]; exact hq
      rw [map_sub, aux_sym_2439, sub_zero, map_mul, map_pow, ← pderiv_map] at h_step_25847
      have hpr := h_step_46238.prime
      rcases hpr.dvd_or_dvd h_step_25847 with h1 | h1
      · exfalso
        refine mvpoly_of_poly_prime_lem _ h_step_50931 h_step_46238.not_isUnit ?_ (hpr.dvd_of_dvd_pow h1)
        rw [h_step_13311]; exact h_step_34892
      · exact h1
    · rintro ⟨G, rfl⟩
      rw [map_mul]
      apply Ideal.mul_mem_right
      rw [option_aeval_of_mvpoly_lem_6]
      apply local_ring_mem_of_mvpoly_ideal_lem
      rw [← option_aeval_of_mvpoly_lem_6]
      exact (hiff _).mpr dvd_rfl
  · rw [pderiv_map, option_aeval_of_mvpoly_lem_6, ← map_sub]
    apply local_ring_mem_of_mvpoly_ideal_lem
    rw [map_sub, ← option_aeval_of_mvpoly_lem_6, ← pderiv_map]; exact hΔ
  · intro i
    refine ⟨map (IsLocalRing.residue V) (ψ' i), ?_, ?_⟩
    · rw [poly_eq_of_mvpoly_ring_hom_lem]; exact (poly_of_mvpoly_ring_hom_lem _ Subtype.val_injective (h_step_38366 i)).map _
    · rw [← map_X (IsLocalRing.residue V) i, option_aeval_of_mvpoly_lem_6]
      apply local_ring_mem_of_mvpoly_ideal_lem
      rw [← option_aeval_of_mvpoly_lem_6, map_X]; exact hψ i
  · intro i
    refine ⟨map (IsLocalRing.residue V) (Q' i), ?_⟩
    rw [option_aeval_of_mvpoly_lem_6, ← map_X (IsLocalRing.residue V) i, ← map_mul, ← map_sub]
    apply local_ring_mem_of_mvpoly_ideal_lem
    rw [map_sub, map_mul, map_X, ← option_aeval_of_mvpoly_lem_6]; exact hQ i

theorem of_alg_hom_lem_121 {B K : Type} [CommRing B] [IsDomain B] [Field K] [Algebra B K] [IsFractionRing B K] {f g : B} (h0 : f ≠ 0)
    (hf : ∀ c : K, IsIntegral B c → f • c ∈ (algebraMap B K).range ∧ g • c ∈ (algebraMap B K).range)
    (h : ∀ a, f ∣ g * a → f ∣ a) : IsIntegrallyClosed B := by
  rw [isIntegrallyClosed_iff K]
  intro c hc
  obtain ⟨⟨aux_sym_8407, hb1⟩, ⟨aux_sym_6691, hb2⟩⟩ := hf c hc
  rw [Algebra.smul_def] at hb1 hb2
  have hinj := IsFractionRing.injective B K
  have key : g * aux_sym_8407 = f * aux_sym_6691 := by
    apply hinj
    rw [map_mul, map_mul, hb1, hb2]
    ring
  obtain ⟨a, ha⟩ := h aux_sym_8407 ⟨aux_sym_6691, key⟩
  refine ⟨a, ?_⟩
  have aux_sym_706 : algebraMap B K f ≠ 0 := by
    intro h1
    exact h0 (hinj (by rw [h1, map_zero]))
  apply mul_left_cancel₀ aux_sym_706
  rw [← map_mul, ← ha, hb1]
end

section
variable {k : Type} [Field k] [IsAlgClosed k] {Ω : Type} [Field Ω] [Algebra k Ω]
theorem aeval_lem_26 (S : AuxStruct217 k) (y : S.ι → Ω) (hy : S.AuxStruct27 y) (u : Fin S.n → S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) :
    AlgebraicIndependent k (fun a => aeval y (u a)) := by
  classical
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  let D' : Subalgebra A' Ω := Algebra.adjoin A' (Set.range y)
  have h_step_36478 : Algebra.IsIntegral A' D' := Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hi i)
  let aux_sym_3206 : Fin S.n → D' := fun j => ⟨y (.inl j), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have h_step_21468 : AlgebraicIndependent k (fun j => y (.inl j)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply S.indep
    rw [← hy]
    show aeval y (rename Sum.inl p) = 0
    rw [aeval_rename]; exact hp
  have h_step_10459 : AlgebraicIndependent k aux_sym_3206 := by
    apply AlgebraicIndependent.of_comp ((D'.val).restrictScalars k)
    exact h_step_21468
  have h1 : Cardinal.mk (Fin S.n) ≤ Algebra.trdeg k D' := h_step_10459.cardinalMk_le_trdeg
  have aux_sym_6822 : FaithfulSMul A' D' := (faithfulSMul_iff_algebraMap_injective A' D').mpr
    (fun a b h => by
      have h' := congrArg (fun z : D' => (z : Ω)) h
      exact Subtype.ext h')
  have h2 : Algebra.trdeg k A' + Algebra.trdeg A' D' = Algebra.trdeg k D' := trdeg_add_eq k A' (A := D')
  have h3 : Algebra.trdeg A' D' = 0 := by
    have : Algebra.IsAlgebraic A' D' := inferInstance
    exact _root_.trdeg_eq_zero
  rw [h3, add_zero] at h2
  let aux_sym_9707 : Fin S.n → A' := fun a => ⟨aeval y (u a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range aux_sym_9707) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := k) (s := Set.range fun a => aeval y (u a))]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_preimage, aux_sym_9707]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range aux_sym_9707)) A' := ⟨fun a => by
    have ha : a ∈ Algebra.adjoin k (Set.range aux_sym_9707) := htop ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range aux_sym_9707))⟩
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k aux_sym_9707 (h2 ▸ h1)
  exact hb.1.map' (f := A'.val) Subtype.val_injective

theorem poly_aeval_mem_lem_4 (A K L : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (x : L) (hx : Algebra.adjoin K {x} = ⊤) (hAx : IsIntegral A x) (c : L)
    (hc : IsIntegral A c) :
    Polynomial.aeval x (Polynomial.derivative (minpoly A x)) * c ∈ Algebra.adjoin A {x} := by
  have hD := traceForm_dualSubmodule_adjoin A K hx hAx
  have aux_sym_2099 : minpoly K x = (minpoly A x).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hAx
  have aux_sym_2511 : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) =
      Polynomial.aeval x (Polynomial.derivative (minpoly A x)) := by
    rw [aux_sym_2099, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have aux_sym_8036 : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)
  have h_step_36264 : c ∈ (Algebra.traceForm K L).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro b hb
    have aux_sym_6026 : IsIntegral A b := by
      have h1 := Algebra.IsIntegral.adjoin (R := A) (S := ({x} : Set L)) (by simpa using hAx)
      exact (h1.isIntegral (⟨b, hb⟩ : Algebra.adjoin A {x})).map (Algebra.adjoin A {x}).val
    have hint : IsIntegral A (Algebra.trace K L (c * b)) := Algebra.isIntegral_trace (hc.mul aux_sym_6026)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [Algebra.traceForm_apply, ← ha]
    exact ⟨a, by simp [Algebra.algebraMap_eq_smul_one]⟩
  rw [hD] at h_step_36264
  obtain ⟨b, hb, hbc⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp h_step_36264
  rw [← aux_sym_2511, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ aux_sym_8036, one_mul]
  exact hb
theorem poly_aeval_mem_of_intermediate_field_lem [CharZero k] (s : Set Ω) (hA : IsIntegrallyClosed (Algebra.adjoin k s)) (t c : Ω)
    (ht : IsIntegral (Algebra.adjoin k s) t) (hc : IsIntegral (Algebra.adjoin k s) c)
    (hmem : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k s) {t}) :
    Polynomial.aeval t (Polynomial.derivative (minpoly (Algebra.adjoin k s) t)) * c ∈
      Algebra.adjoin (Algebra.adjoin k s) {t} := by
  have h_step_13401 := IntermediateField.algebra_adjoin_le_adjoin k s
  have aux_sym_2075 : ∀ z ∈ IntermediateField.adjoin k s, ∃ r ∈ Algebra.adjoin k s, ∃ q ∈ Algebra.adjoin k s, z = r / q :=
    fun z hz => IntermediateField.mem_adjoin_iff_div.1 hz
  generalize Algebra.adjoin k s = A at *
  generalize IntermediateField.adjoin k s = K at *
  have := hA
  let φ : A →+* K :=
    { toFun := fun a => ⟨a.1, h_step_13401 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra A K := φ.toAlgebra
  have : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2
    (fun a b h => Subtype.ext (congrArg Subtype.val h :))
  have : IsFractionRing A K := IsFractionRing.of_field A K (fun z => by
    obtain ⟨r, hr, q, hq, hz⟩ := aux_sym_2075 z.1 z.2
    refine ⟨⟨r, hr⟩, ⟨q, hq⟩, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_div]
    exact hz)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have aux_sym_9582 : IsIntegral K t := ht.tower_top
  let L := IntermediateField.adjoin K {t}
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional aux_sym_9582
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable K L := inferInstance
  let f : L →ₐ[A] Ω := IsScalarTower.toAlgHom A L Ω
  have hf : Function.Injective f := Subtype.val_injective
  let x : L := IntermediateField.AdjoinSimple.gen K t
  have hfx : f x = t := rfl
  have hx : Algebra.adjoin K {x} = ⊤ := (IntermediateField.adjoin.powerBasis aux_sym_9582).adjoin_gen_eq_top
  have hAx : IsIntegral A x := (isIntegral_algHom_iff f hf).1 ht
  let c' : L := ⟨c, hmem⟩
  have hfc : f c' = c := rfl
  have hc' : IsIntegral A c' := (isIntegral_algHom_iff f hf).1 hc
  have key := poly_aeval_mem_lem_4 A K L x hx hAx c' hc'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at key
  obtain ⟨q, hq⟩ := key
  change Polynomial.aeval x q = _ at hq
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨q, ?_⟩
  change Polynomial.aeval t q = _
  have h2 := congrArg f hq
  rw [map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, ← minpoly.algHom_eq f hf x,
    hfx, hfc] at h2
  exact h2

theorem mvpoly_poly_eq_of_alg_hom_lem_2 (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial (MvPolynomial (Fin m) k)) :
    Polynomial.mapAlgEquiv f p = p.map (f : MvPolynomial (Fin m) k →+* B) := by
  simp [Polynomial.mapAlgEquiv]
theorem mvpoly_poly_of_alg_hom_lem (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (P : MvPolynomial (Option (Fin m)) k) :
    ((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) (pderiv none P) =
      Polynomial.derivative (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, ← hp]
    rcases o with _ | i
    · simp [optionEquivLeft_X_none, pderiv_X, mul_comm, add_comm]
    · simp [optionEquivLeft_X_some, pderiv_X, mul_comm]
theorem poly_of_mvpoly_alg_hom_lem (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial B) (hp : p.Monic) :
    (optionEquivLeft k (Fin m) (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)).symm p)).Monic := by
  rw [AlgEquiv.symm_trans_apply, AlgEquiv.apply_symm_apply]
  have : (Polynomial.mapAlgEquiv f).symm p = p.map (f.symm : B →+* MvPolynomial (Fin m) k) := by
    simp [Polynomial.mapAlgEquiv]
  rw [this]
  exact hp.map _
theorem poly_option_of_mvpoly_lem (S : AuxStruct217 k) (y : S.ι → Ω) (u : Fin S.n → S.R)
    (hind : AlgebraicIndependent k (fun a => aeval y (u a))) (θ : S.R) (P : MvPolynomial (Option (Fin S.n)) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      Polynomial.aeval (aeval y θ) (((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) P) := by
  have h : (aeval y).comp (aeval (fun o => Option.elim o θ u)) =
      ((Polynomial.aeval (aeval y θ)).restrictScalars k).comp
        ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a
    · simp [optionEquivLeft_X_none]
    · have e1 : ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) (X (some a)) =
          Polynomial.C (hind.aevalEquiv (X a)) := by
        rw [AlgEquiv.trans_apply, optionEquivLeft_X_some, mvpoly_poly_eq_of_alg_hom_lem_2, Polynomial.map_C]
        rfl
      have e2 := hind.algebraMap_aevalEquiv (X a)
      rw [aeval_X] at e2
      simp only [AlgHom.comp_apply, aeval_X, Option.elim_some, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
      rw [e1, Polynomial.aeval_C, e2]
  exact congrArg (fun g => g P) h
theorem exists_of_aeval_lem_2 [CharZero k] (S : AuxStruct217 k) {y : S.ι → Ω} (hy : S.AuxStruct27 y) (u : Fin S.n → S.R) (θ : S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i))
    (hθ : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.aux_sym_4696 y) : ∃ Δ N, AuxStruct121 S.I u θ Δ N := by
  classical
  have hind := aeval_lem_26 S y hy u hi
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  have hic : IsIntegrallyClosed A' := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  set e := (optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv) with he
  set t := aeval y θ with h_step_26333
  have hI : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := by
    intro P; rw [← hy]; exact RingHom.mem_ker
  have hint : ∀ P : S.R, IsIntegral A' (aeval y P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k A' Ω]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hi i)
  have ht : IsIntegral A' t := hint θ
  set m := minpoly A' t with hm
  have h_step_2717 : e (e.symm m) = m := e.apply_symm_apply m
  refine ⟨aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m)), (e.symm m).degreeOf none,
    ⟨⟨e.symm m, ?_, poly_of_mvpoly_alg_hom_lem S.n A' hind.aevalEquiv m (minpoly.monic ht), rfl, ?_, by simp⟩, ?_, ?_, ?_⟩⟩
  · rw [← MulEquiv.irreducible_iff e, h_step_2717]
    exact minpoly.irreducible ht
  · intro P
    rw [hI, poly_option_of_mvpoly_lem S y u hind θ P, minpoly.isIntegrallyClosed_dvd_iff ht]
    have h_step_37899 := map_dvd_iff e (a := e.symm m) (b := P)
    rw [h_step_2717] at h_step_37899
    exact h_step_37899
  · have hΔ : aeval y (aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m))) =
        Polynomial.aeval t (Polynomial.derivative m) := by
      rw [poly_option_of_mvpoly_lem S y u hind θ, mvpoly_poly_of_alg_hom_lem S.n A' hind.aevalEquiv, ← he, h_step_2717]
    rw [hI, hΔ]
    intro h0
    have hdvd : m ∣ Polynomial.derivative m := minpoly.isIntegrallyClosed_dvd ht h0
    have hpos : 0 < m.natDegree := minpoly.natDegree_pos ht
    have hz : Polynomial.derivative m = 0 :=
      Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (Polynomial.natDegree_derivative_lt hpos.ne')
    have : CharZero A' := charZero_of_injective_algebraMap (algebraMap k A').injective
    have := Polynomial.derivative_eq_zero.mp hz
    omega
  · intro i
    refine ⟨e.symm (minpoly A' (y i)), poly_of_mvpoly_alg_hom_lem S.n A' hind.aevalEquiv _ (minpoly.monic (hi i)), ?_⟩
    rw [hI, poly_option_of_mvpoly_lem S y u hind (X i), ← he, e.apply_symm_apply, aeval_X]
    exact minpoly.aeval _ _
  · intro i
    have hmem : y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t} := by
      have h1 : y i ∈ S.aux_sym_4696 y := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [← hθ] at h1
      have h2 : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮t⟯ ≤
          (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).restrictScalars k := by
        refine sup_le ?_ ?_
        · intro x hx
          exact (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).algebraMap_mem
            (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)))
        · rw [IntermediateField.adjoin_simple_le_iff]
          exact IntermediateField.mem_adjoin_simple_self _ t
      exact h2 h1
    have hd := poly_aeval_mem_of_intermediate_field_lem (Set.range fun a => aeval y (u a)) hic t (y i) ht (hi i) hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
    obtain ⟨q, hq⟩ := hd
    refine ⟨e.symm q, ?_⟩
    rw [hI, map_sub, map_mul, aeval_X, poly_option_of_mvpoly_lem S y u hind θ, poly_option_of_mvpoly_lem S y u hind θ,
      mvpoly_poly_of_alg_hom_lem S.n A' hind.aevalEquiv, ← he, h_step_2717, e.apply_symm_apply]
    rw [sub_eq_zero]
    exact hq.symm
theorem coeff_finsupp_eq_of_mvpoly_lem_11 {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R)
    (m : τ →₀ ℕ) : (aeval (fun i => C (c ^ w i) * X i) P).coeff m = c ^ Finsupp.weight w m * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    have aux_sym_8200 : (n.prod fun i e => (C (c ^ w i) * X i : MvPolynomial τ R) ^ e) =
        C (c ^ Finsupp.weight w n) * monomial n 1 := by
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [monomial_eq, C_1, one_mul, ← map_finsuppProd]
      congr 2
      rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, smul_eq_mul, mul_comm]
    rw [aeval_monomial, aux_sym_8200, coeff_monomial, algebraMap_eq, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]

theorem aeval_eq_of_mvpoly_lem_25 {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R) (e : ℕ)
    (h : IsWeightedHomogeneous w P e) : aeval (fun i => C (c ^ w i) * X i) P = C (c ^ e) * P := by
  ext m
  rw [coeff_finsupp_eq_of_mvpoly_lem_11, coeff_C_mul]
  by_cases hm : P.coeff m = 0
  · simp [hm]
  · rw [h hm]

theorem of_mvpoly_aeval_lem_11 {τ R : Type} [Field R] [CharZero R] (w : τ → ℕ) (P : MvPolynomial τ R) (e : ℕ)
    (h : aeval (fun i => C ((2 : R) ^ w i) * X i) P = C (2 ^ e) * P) : IsWeightedHomogeneous w P e := by
  intro m hm
  have h1 := congrArg (fun Q : MvPolynomial τ R => Q.coeff m) h
  rw [coeff_finsupp_eq_of_mvpoly_lem_11, coeff_C_mul] at h1
  have h2 : (2 : R) ^ Finsupp.weight w m = 2 ^ e := mul_right_cancel₀ hm h1
  have h3 : ((2 ^ Finsupp.weight w m : ℕ) : R) = ((2 ^ e : ℕ) : R) := by push_cast; exact h2
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h3)

theorem aeval_eq_lem_114 (S : AuxStruct217 k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (P : S.R)
    (y : S.ι → L) : aeval y ((bind₁ S.F)^[l] P) = aeval (S.aux_sym_387^[l] y) P := by
  induction l generalizing P y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, ih, aeval_bind₁, Function.iterate_succ_apply']
    rfl

theorem aux_lem_3565 (S : aux_sym_10109 k) (l : ℕ) (P : S.R) (e : ℕ) (hP : P.IsHomogeneous e) :
    ((bind₁ S.F)^[l] P).IsHomogeneous (S.d ^ l * e) := by
  induction l generalizing P e with
  | zero => simpa using hP
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (bind₁ S.F P).IsHomogeneous (S.d * e) := hP.aeval S.F S.aux_sym_2222
    have := ih _ _ h1
    rwa [pow_succ, mul_assoc]

theorem iff_of_subalgebra_lem_2 {L : Type} [Field L] [Algebra k L] (A : Subalgebra k L) (x : L) :
    IsIntegral A x ↔ ∀ O : ValuationSubring L, (∀ a ∈ A, a ∈ O) → x ∈ O := by
  have h := iInf_valuationSubring_superset (K := L) (s := (A : Set L))
  have hc : Subring.closure (A : Set L) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hc] at h
  have h2 : x ∈ (integralClosure A.toSubring L).toSubring ↔ _ := Iff.of_eq (congrArg (x ∈ ·) h.symm)
  rw [Subring.mem_iInf] at h2
  constructor
  · intro hx O hO
    exact h2.mp hx ⟨O, fun a ha => hO a ha⟩
  · intro H
    exact h2.mpr fun V => H V.1 fun a ha => V.2 ha

theorem aux_mem_lem_539 (S : AuxStruct217 k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (z : S.ι → L) (hz : S.aux_sym_7508 z) (h : ∀ a, S.aux_sym_387 z (.inl a) ∈ O) : ∀ a, z (.inl a) ∈ O := by
  have hp := S.pole L z O hO hz
  have h1 : aux_sym_9734 O (fun i => aeval z (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (h i)
  rw [max_eq_left h1] at hp
  have h2 : max 1 (aux_sym_9734 O fun i => z (.inl i)) ≤ 1 := by
    have hle : max 1 (aux_sym_9734 O fun i => z (.inl i)) ≤ max 1 (aux_sym_9734 O fun i => z (.inl i)) ^ S.d :=
      le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
    rw [← hp] at hle
    exact hle
  intro a
  rw [← O.valuation_le_one_iff]
  exact le_trans (Finset.le_sup (f := fun i => O.valuation (z (.inl i))) (Finset.mem_univ a))
    (le_trans (le_max_right _ _) h2)

theorem aux_mem_lem_65 (S : AuxStruct217 k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (l : ℕ) : ∀ y : S.ι → L, S.aux_sym_7508 y → (∀ a, (S.aux_sym_387^[l] y) (.inl a) ∈ O) → ∀ a, y (.inl a) ∈ O := by
  induction l with
  | zero => intro y _ h; exact h
  | succ l ih =>
    intro y hy h
    apply aux_mem_lem_539 S O hO y hy
    apply ih (S.aux_sym_387 y) hy.aux_sym_387
    intro a
    rw [← Function.iterate_succ_apply]
    exact h a

theorem aux_mem_lem_2163 (S : AuxStruct217 k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : S.ι → L) (hy : S.aux_sym_7508 y) (h : ∀ a, y (.inl a) ∈ O) (j : Fin S.M) : y (.inr j) ∈ O := by
  let A := Algebra.adjoin k (Set.range fun a => y (.inl a))
  have hint : IsIntegral A (y (.inr j)) := by
    obtain ⟨χ, hm, hχ⟩ := S.integral j
    let φ : MvPolynomial (Fin S.n) k →ₐ[k] A := aeval fun a => ⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
    refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have key : (algebraMap A L).comp φ.toRingHom = (aeval (R := k) y).toRingHom.comp (rename Sum.inl).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro a; simp [φ]
    have hx : y (.inr j) = (aeval (R := k) y).toRingHom (X (.inr j)) := by simp
    rw [key, hx, ← Polynomial.hom_eval₂]
    exact RingHom.mem_ker.mp (hy hχ)
  let B : Subalgebra k L := { O.toSubring with algebraMap_mem' := hO }
  have hAB : A ≤ B := Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h a)
  exact (iff_of_subalgebra_lem_2 A _).mp hint O fun a ha => hAB ha

theorem mem_of_aeval_lem (S : AuxStruct217 k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (y : S.ι → L) (hy : S.aux_sym_7508 y)
    (O : ValuationSubring L) (hO : Over k O) (h : ∀ a, aeval y ((bind₁ S.F)^[l] (X (.inl a))) ∈ O) :
    ∀ i, y i ∈ O := by
  have h' : ∀ a, (S.aux_sym_387^[l] y) (.inl a) ∈ O := fun a => by
    have := h a
    rwa [aeval_eq_lem_114, aeval_X] at this
  have hl := aux_mem_lem_65 S O hO l y hy h'
  rintro (a | j)
  · exact hl a
  · exact aux_mem_lem_2163 S O hO y hy hl j

theorem alg_hom_sum_eq_of_finset_lem_4 {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (C : Set F) (hC : C.Infinite) {ι : Type} (y : ι → E) (s : Finset ι) :
    ∃ c : ι → F, (∀ i, c i ∈ C) ∧ F⟮∑ i ∈ s, algebraMap F E (c i) * y i⟯ = adjoin F (y '' s) := by
  classical
  have : Finite (IntermediateField F E) :=
    Field.finite_intermediateField_of_exists_primitive_element F E (Field.exists_primitive_element F E)
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c0, hc0⟩ := hC.nonempty
    exact ⟨fun _ => c0, fun _ => hc0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, h_step_43568, hc⟩ := ih
    set γ := ∑ i ∈ s, algebraMap F E (c i) * y i with h_step_12806
    let f : C → IntermediateField F E := fun x => F⟮γ + algebraMap F E (x : F) * y a⟯
    have : Infinite C := hC.to_subtype
    obtain ⟨x, x', aux_sym_8036, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have h_step_42628 : γ + algebraMap F E (x : F) * y a ∈ f x := mem_adjoin_simple_self F _
    have h_step_13899 : γ + algebraMap F E (x' : F) * y a ∈ f x := by
      rw [heq]; exact mem_adjoin_simple_self F _
    have hya : y a ∈ f x := by
      have hsub := sub_mem h_step_42628 h_step_13899
      have e1 : (γ + algebraMap F E (x : F) * y a) - (γ + algebraMap F E (x' : F) * y a) =
          algebraMap F E ((x : F) - x') * y a := by rw [map_sub]; ring
      rw [e1] at hsub
      have hne' : ((x : F) - x') ≠ 0 := sub_ne_zero.mpr fun h => aux_sym_8036 (Subtype.ext h)
      have := mul_mem ((f x).algebraMap_mem ((x : F) - x')⁻¹) hsub
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul] at this
    have hγ : γ ∈ f x := by
      have := sub_mem h_step_42628 (mul_mem ((f x).algebraMap_mem (x : F)) hya)
      simpa using this
    refine ⟨Function.update c a x, fun i => ?_, ?_⟩
    · by_cases h : i = a
      · subst h; simp [x.2]
      · simp [h, h_step_43568 i]
    · rw [Finset.sum_insert ha, Function.update_self]
      have hs : ∑ i ∈ s, algebraMap F E (Function.update c a (x : F) i) * y i = γ :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      rw [hs, add_comm]
      change f x = _
      apply le_antisymm
      · rw [adjoin_simple_le_iff]
        apply add_mem
        · have : γ ∈ adjoin F (y '' s) := hc ▸ mem_adjoin_simple_self F γ
          exact adjoin.mono F _ _ (Set.image_mono (by simp)) this
        · exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin F _ ⟨a, by simp, rfl⟩)
      · rw [adjoin_le_iff]
        rintro _ ⟨i, hi, rfl⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi
        · exact hya
        · have h1 : y i ∈ adjoin F (y '' s) := subset_adjoin F _ ⟨i, hi, rfl⟩
          rw [← hc] at h1
          exact (adjoin_simple_le_iff.mpr hγ) h1

theorem lt_of_mvpoly_poly_lem {R : Type} [Field R] [CharZero R] {n : ℕ} (w : Option (Fin n) → ℕ)
    (hw : w none = 1) (χ : MvPolynomial (Option (Fin n)) R) (N : ℕ) (hirr : Irreducible χ)
    (h_step_16576 : (optionEquivLeft R (Fin n) χ).Monic) (aux_sym_8921 : χ.degreeOf none = N)
    (hdvd : χ ∣ aeval (fun o => C ((2 : R) ^ w o) * X o) χ) : IsWeightedHomogeneous w χ N ∧ 0 < N := by
  classical
  set p := optionEquivLeft R (Fin n) χ with hp
  have h_step_13302 : p.natDegree = N := by rw [hp, natDegree_optionEquivLeft, aux_sym_8921]
  have h_step_7190 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      rw [h] at h_step_13302
      have hp1 := h_step_16576.natDegree_eq_zero.mp h_step_13302
      have h1 : χ = 1 := (optionEquivLeft R (Fin n)).injective (by rw [← hp, hp1, map_one])
      exact hirr.not_isUnit (h1 ▸ isUnit_one)
    · exact h
  set P := aeval (fun o => C ((2 : R) ^ w o) * X o) χ - C ((2 : R) ^ N) * χ with hP
  have h_step_28935 : χ ∣ P := dvd_sub hdvd (dvd_mul_left _ _)
  have h_step_36023 : ∀ m : Option (Fin n) →₀ ℕ, N ≤ m none → P.coeff m = 0 := by
    intro m hm
    have e1 : P.coeff m = (2 : R) ^ Finsupp.weight w m * χ.coeff m - 2 ^ N * χ.coeff m := by
      rw [hP, MvPolynomial.coeff_sub, coeff_finsupp_eq_of_mvpoly_lem_11, coeff_C_mul]
    by_cases hc : χ.coeff m = 0
    · rw [e1, hc]; ring
    have hmem : m ∈ χ.support := mem_support_iff.mpr hc
    have hle := monomial_le_degreeOf none hmem
    have hmN : m none = N := le_antisymm (aux_sym_8921 ▸ hle) hm
    have e2 : m = (Finsupp.some m).optionElim (m none) := by
      ext o; cases o <;> simp
    have hc' : (p.coeff (m none)).coeff (Finsupp.some m) ≠ 0 := by
      rw [hp, optionEquivLeft_coeff_coeff, ← e2]; exact hc
    rw [hmN, ← h_step_13302, h_step_16576.coeff_natDegree, coeff_one] at hc'
    have hs : 0 = Finsupp.some m := by
      by_contra h; simp [h] at hc'
    have hwt : Finsupp.weight w m = N := by
      rw [Finsupp.weight_eq_sum, Fintype.sum_option, hmN, hw]
      have : ∀ a : Fin n, m (some a) = 0 := fun a => by
        have := DFunLike.congr_fun hs a
        rw [Finsupp.some_apply] at this
        exact this.symm
      simp [this]
    rw [e1, hwt]; ring
  have hP0 : P = 0 := by
    by_contra aux_sym_8036
    obtain ⟨g, hg⟩ := h_step_28935
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact aux_sym_8036 hg
    have h_step_41157 : optionEquivLeft R (Fin n) g ≠ 0 :=
      (map_ne_zero_iff _ (optionEquivLeft R (Fin n)).injective).mpr hg0
    have h1 : (optionEquivLeft R (Fin n) P).natDegree = N + (optionEquivLeft R (Fin n) g).natDegree := by
      rw [hg, map_mul, ← hp, h_step_16576.natDegree_mul' h_step_41157, h_step_13302]
    have h2 : P.degreeOf none < N := (degreeOf_lt_iff h_step_7190).mpr fun m hm => by
      by_contra h
      exact (mem_support_iff.mp hm) (h_step_36023 m (not_lt.mp h))
    rw [natDegree_optionEquivLeft] at h1
    omega
  exact ⟨of_mvpoly_aeval_lem_11 w χ N (sub_eq_zero.mp hP0), h_step_7190⟩

theorem aux_lem_7012 [CharZero k] (S : aux_sym_10109 k) (l : ℕ) : ∃ θ Δ N e,
    AuxStruct121 S.I (fun a => (bind₁ S.F)^[l] (X (.inl a))) θ Δ N ∧ Δ.IsHomogeneous e := by
  classical
  obtain ⟨L, _, _, y, hy, htop⟩ := AuxStruct217.aux_lem_7490 S.toAuxStruct217
  set u : Fin S.n → S.R := fun a => (bind₁ S.F)^[l] (X (.inl a)) with hu
  have h_step_23016 : S.aux_sym_7508 y := le_of_eq hy.symm
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → (∀ a, aeval y (u a) ∈ O) →
      ∀ i, y i ∈ O := fun O h1 h2 => mem_of_aeval_lem S.toAuxStruct217 l y h_step_23016 O h1 h2
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i) := fun i =>
    (iff_of_subalgebra_lem_2 _ _).mpr fun O hA =>
      hO O (fun c => hA _ (Subalgebra.algebraMap_mem _ c)) (fun a => hA _ (Algebra.subset_adjoin ⟨a, rfl⟩)) i
  set K : IntermediateField k L := IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) with hK
  have h_step_47289 : ∀ i, IsIntegral K (y i) := fun i =>
    (iff_of_subalgebra_lem_2 K.toSubalgebra (y i)).mpr fun O hA =>
      hO O (fun c => hA _ (K.algebraMap_mem c)) (fun a => hA _ (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩)) i
  have h_step_21838 : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range y) := by
      have h0 : S.aux_sym_4696 y = ⊤ := htop
      rw [AuxStruct217.aux_sym_4696] at h0
      rw [h0]
      trivial
    have hle : IntermediateField.adjoin k (Set.range y) ≤
        (IntermediateField.adjoin K (Set.range y)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin K _ hz
    exact hle hx
  have : FiniteDimensional K L := by
    have h0 := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range y)
      (fun x ⟨i, hi'⟩ => hi' ▸ h_step_47289 i)
    rw [h_step_21838] at h0
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable K L := inferInstance
  have : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨c, h_step_43568, hc⟩ := alg_hom_sum_eq_of_finset_lem_4 (F := K) (E := L) (Set.range (algebraMap k K))
    (Set.infinite_range_of_injective (algebraMap k K).injective) y Finset.univ
  choose c0 hc0 using h_step_43568
  set θ : S.R := ∑ i, C (c0 i) * X i with h_step_34178
  have h_step_21550 : aeval y θ = ∑ i, algebraMap K L (c i) * y i := by
    rw [h_step_34178, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_X, ← hc0 i]
    rfl
  have hθ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.aux_sym_4696 y := by
    have h1 : K⟮aeval y θ⟯ = ⊤ := by rw [h_step_21550, hc, Finset.coe_univ, Set.image_univ, h_step_21838]
    have h2 := congrArg (IntermediateField.restrictScalars k) h1
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
      IntermediateField.adjoin_union, IntermediateField.adjoin_self] at h2
    rw [h2]
    exact htop.symm
  obtain ⟨Δ, N, hch⟩ := exists_of_aeval_lem_2 S.toAuxStruct217 hy u θ hi hθ
  obtain ⟨χ, hirr, h_step_16576, aux_sym_8921, aux_sym_2075, hΔ⟩ := hch.out
  set ev : Option (Fin S.n) → S.R := fun o => Option.elim o θ u with aux_sym_398
  set Δ' := aeval ev (pderiv none χ) with h_step_49070
  have h_step_21128 : AuxStruct121 S.I u θ Δ' N := by
    refine ⟨⟨χ, hirr, h_step_16576, aux_sym_8921, aux_sym_2075, by rw [sub_self]; exact S.I.zero_mem⟩, ?_, hch.int, ?_⟩
    · intro h
      apply hch.ne
      have h0 := S.I.add_mem hΔ h
      rwa [sub_add_cancel] at h0
    · intro i
      obtain ⟨Q, hQ⟩ := hch.aux_sym_4111 i
      refine ⟨Q, ?_⟩
      have h0 := S.I.sub_mem hQ (S.I.mul_mem_right (X i) hΔ)
      convert h0 using 1
      ring
  set D := S.d ^ l with hD
  have h_step_10994 : θ.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have h_step_35656 : ∀ a, (u a).IsHomogeneous D := fun a => by
    simpa using aux_lem_3565 S l (X (.inl a)) 1 (isHomogeneous_X _ _)
  let sc : S.ι → S.R := fun i => C ((2 : k) ^ (1 : S.ι → ℕ) i) * X i
  let w : Option (Fin S.n) → ℕ := fun o => Option.elim o 1 (fun _ => D)
  let sg : Option (Fin S.n) → MvPolynomial (Option (Fin S.n)) k := fun o => C ((2 : k) ^ w o) * X o
  have hcomm : ∀ Q : MvPolynomial (Option (Fin S.n)) k,
      aeval (R := k) sc (aeval (R := k) ev Q) = aeval (R := k) ev (aeval (R := k) sg Q) := by
    intro Q
    have h0 : (aeval (R := k) sc).comp (aeval (R := k) ev) = (aeval (R := k) ev).comp (aeval (R := k) sg) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, aeval_X, sg, map_mul, aeval_C, algebraMap_eq]
      cases o with
      | none => exact aeval_eq_of_mvpoly_lem_25 1 2 θ 1 h_step_10994
      | some a => exact aeval_eq_of_mvpoly_lem_25 1 2 (u a) D (h_step_35656 a)
    exact DFunLike.congr_fun h0 Q
  have h_step_52889 : ∀ P ∈ S.I, aeval sc P ∈ S.I := by
    intro P hP
    rw [← sum_homogeneousComponent P, map_sum]
    refine sum_mem fun j _ => ?_
    rw [aeval_eq_of_mvpoly_lem_25 1 2 _ j (homogeneousComponent_isHomogeneous j P)]
    exact Ideal.mul_mem_left _ _ (S.hom P hP j)
  have hdvd : χ ∣ aeval sg χ := by
    apply (aux_sym_2075 _).mp
    have h0 := h_step_52889 _ ((aux_sym_2075 χ).mpr dvd_rfl)
    rw [hcomm] at h0
    exact h0
  obtain ⟨h_step_1673, h_step_7190⟩ := lt_of_mvpoly_poly_lem w rfl χ N hirr h_step_16576 aux_sym_8921 hdvd
  have h_step_53698 : IsWeightedHomogeneous w (pderiv none χ) (N - 1) := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 : χ.coeff (m + Finsupp.single none 1) ≠ 0 := left_ne_zero_of_mul hm
    have h2 := h_step_1673 h1
    have hw1 : w none = 1 := rfl
    rw [map_add, Finsupp.weight_single, hw1, smul_eq_mul, mul_one] at h2
    omega
  have aux_sym_4289 : aeval sg (pderiv none χ) = C ((2 : k) ^ (N - 1)) * pderiv none χ :=
    aeval_eq_of_mvpoly_lem_25 w 2 _ _ h_step_53698
  refine ⟨θ, Δ', N, N - 1, h_step_21128, ?_⟩
  apply of_mvpoly_aeval_lem_11 1 Δ' (N - 1)
  show aeval (R := k) sc (aeval (R := k) ev (pderiv none χ)) = _
  rw [hcomm, aux_sym_4289, map_mul, aeval_C, algebraMap_eq]
theorem aux_lem_5001 [CharZero k] (S : AuxStruct217 k) {D} (h : S.AuxNs190 D) : ∃ (u : Fin S.n → S.R) (θ Δ : S.R) (N : ℕ),
    AuxStruct121 S.I u θ Δ N ∧ Δ ∉ D := by
  classical
  obtain ⟨Ω, _, _, _, y, hy⟩ := aux_sym_10583.D.aux_sym_296 S.prime
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨O, hc⟩ := aux_sym_10583.D.aux_sym_2728 y h.1 (hy.le.trans h.2.1)
  obtain ⟨u, θ, hi, hu⟩ := aeval_lt_lem_6 S h hy hc
  have hm : ∀ P : S.R, aeval y P ∈ S.aux_sym_4696 y := fun P =>
    aeval_mem_of_mvpoly_alg_hom_lem_2 (S.aux_sym_4696 y).toSubring (fun i => subset_adjoin k _ ⟨i, rfl⟩) fun _ => (S.aux_sym_4696 y).algebraMap_mem _
  obtain ⟨Δ, N, hΔ⟩ := exists_of_aeval_lem_2 S hy u θ hi (le_antisymm
    (sup_le (adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hm _)) (adjoin_simple_le_iff.2 (hm _))) (adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      generalize hE : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = E
      have h1 : ∀ a, aeval y (u a) ∈ E := fun a => (le_sup_left.trans hE.le) (subset_adjoin k _ ⟨a, rfl⟩)
      have h2 : aeval y θ ∈ E := (le_sup_right.trans hE.le) (mem_adjoin_simple_self k _)
      have h3 : IsAlgebraic E (y i) := IsAlgebraic.tower_top_of_subalgebra_le (B := E.toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h1 a)) (hi i).isAlgebraic
      obtain ⟨c, e⟩ := C.aux_sym_35 (y i) h3 fun τ => by
        have h4 : ∀ P : S.R, aeval y P ∈ E → aeval (τ ∘ y) P = aeval y P := fun P hP =>
          (aux_sym_9015.aeval_eq_of_mvpoly_lem_4 (τ.restrictScalars k : Ω →ₐ[k] Ω) y P).trans (τ.commutes ⟨_, hP⟩)
        exact congrFun (hu (τ ∘ y) (hy.symm.trans (eq_of_alg_hom_lem_249 (τ.restrictScalars k : Ω →ₐ[k] Ω) y).symm).le
          (fun a => h4 _ (h1 a)) (by simp [h4 _ h2])) i
      exact e ▸ c.2)))
  refine ⟨u, θ, Δ, N, hΔ, fun hD => ?_⟩
  obtain ⟨χ, -, h1, -, h2, h3⟩ := hΔ.out
  have h4 : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P := fun P =>
    (comp_aeval_apply _ _ P).trans (by congr 2; ext (_ | a) <;> rfl)
  have h5 := h1.map (aeval fun a => aeval y (u a) : _ →ₐ[k] Ω).toRingHom
  have aux_sym_10106 : aeval y Δ = _ := (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hy.ge h3))).trans ((h4 _).trans
    ((mvpoly_alg_hom_eq_lem_71 _ _ χ).2.trans ((IsAlgClosed.splits _).eval_root_derivative h5 ((Polynomial.mem_roots h5.ne_zero).2
      ((mvpoly_alg_hom_eq_lem_71 _ _ χ).1.symm.trans ((h4 χ).symm.trans (hy.ge ((h2 χ).2 dvd_rfl))))))))
  have h7 := (hc.2.2 Δ).1 hD
  rw [aux_sym_10106, map_multiset_prod] at h7
  refine h7.not_ge (Multiset.one_le_prod_of_one_le fun b hb => ?_)
  obtain ⟨_, hb', rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb'
  refine not_lt.1 fun hlt => hΔ.ne (hy.le (aux_sym_10106.trans (Multiset.prod_eq_zero ?_)))
  suffices aeval y θ - r = 0 from this ▸ hb'
  have h_step_21241 := (mvpoly_alg_hom_eq_lem_71 _ r χ).1.trans (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_mem_erase hr))
  obtain ⟨ξ, hξ⟩ := mvpoly_ring_hom_eq_lem_4 (k := k) (y := fun o => Option.elim o (aeval y θ) fun a => aeval y (u a))
    (z := fun o => Option.elim o r fun a => aeval y (u a)) fun P hP => by
      obtain ⟨Q, rfl⟩ := (h2 P).1 (hy.le ((h4 P).trans hP))
      exact (map_mul _ _ _).trans (mul_eq_zero_of_left h_step_21241 _)
  obtain ⟨O₁, hO, φ, h_step_256, -⟩ := ring_hom_iff_of_subring_lem _ ξ
  have h_step_42554 : ∀ (a : Ω) (P : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P = a → ∃ h : a ∈ O₁,
      φ ⟨a, h⟩ = aeval (fun o => Option.elim o r fun a => aeval y (u a)) P := by
    rintro _ P rfl
    exact ⟨hO ⟨P, rfl⟩, (h_step_256 ⟨_, P, rfl⟩).trans (hξ P)⟩
  have h_step_11541 : ∀ i, y i ∈ O₁ := fun i => mem_of_ring_hom_lem_2 O₁ _
    (aux_sym_9015.aux_sym_8037 (fun c => (h_step_42554 _ _ (aeval_C _ c)).1) fun a => (h_step_42554 _ _ (aeval_X _ (some a))).1) (mvpoly_alg_hom_lem_34 _ (hi i))
  have h12 : ∀ (P : S.R) (Q : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) Q = aeval y P →
      aeval (fun i => φ ⟨y i, h_step_11541 i⟩) P = aeval (fun o => Option.elim o r fun a => aeval y (u a)) Q := fun P Q e => by
    obtain ⟨c, e'⟩ := aeval_mem_of_mvpoly_alg_hom_lem (O₁.subtype.prod φ).range (y := y) (fun i => ⟨⟨y i, h_step_11541 i⟩, rfl⟩) (P := P) fun α =>
      ⟨⟨_, (h_step_42554 _ _ (aeval_C _ (P.coeff α))).1⟩, Prod.ext rfl ((h_step_42554 _ _ (aeval_C _ (P.coeff α))).2.trans (aeval_C _ _))⟩
    exact (congrArg Prod.snd e').symm.trans ((congrArg φ (Subtype.ext (congrArg Prod.fst e'))).trans (h_step_42554 _ _ e).2)
  have h13 : aeval (fun i => φ ⟨y i, h_step_11541 i⟩) θ = r := (h12 θ _ (aeval_X _ none)).trans (aeval_X _ none)
  rw [← h13, hu _ (fun P hP => (h12 P 0 ((map_zero _).trans (hy.ge hP).symm)).trans (map_zero _))
    (fun a => (h12 _ _ (aeval_X _ (some a))).trans (aeval_X _ _)) (by rwa [h13]), sub_self]
theorem of_ring_hom_alg_hom_lem_45 {R₁ R₂ L : Type} [CommRing R₁] [CommRing R₂] [CommRing L] [Algebra R₁ L]
    [Algebra R₂ L] (φ : R₁ →+* R₂) (hφ : ∀ r, algebraMap R₂ L (φ r) = algebraMap R₁ L r) {x : L}
    (hx : IsIntegral R₁ x) : IsIntegral R₂ x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map φ, hm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap R₂ L).comp φ = algebraMap R₁ L := RingHom.ext hφ
  rw [this]; exact hp

theorem aeval_lem_23 (S : AuxStruct217 k) (L : Type) [CommRing L] [Algebra k L] (z : S.ι → L)
    (hz : ∀ P ∈ S.I, aeval z P = 0) (P : S.R) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (aeval z P) := by
  set C := Algebra.adjoin k (Set.range fun i => z (Sum.inl i)) with hC
  have hgen : ∀ i, IsIntegral C (z i) := by
    intro i
    rcases i with i | j
    · exact isIntegral_algebraMap (R := C) (A := L) (x := ⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →+* C :=
        (aeval fun i => (⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : C)).toRingHom
      refine ⟨χ.map φ, hm.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have hc : (algebraMap C L).comp φ = (aeval (R := k) z).toRingHom.comp
          (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro i; simp [φ]
      have hx : z (Sum.inr j) = (aeval (R := k) z).toRingHom (X (Sum.inr j)) := by simp
      rw [hc, hx, ← Polynomial.hom_eval₂]
      exact hz _ hχ
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k C L]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hgen i)


theorem aeval_mem_of_mvpoly_lem_18 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ aux_sym_8634 v) (P : MvPolynomial σ k) : aeval s P ∈ aux_sym_8634 v := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using aux_sym_5914 v a
  | add p q hp hq => simpa using (aux_sym_8634 v).add_mem _ _ hp hq
  | mul_X p i hp => simpa using (aux_sym_8634 v).mul_mem _ _ hp (hs i)

theorem local_ring_eq_lem_16 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (x : K) (hx : x ∈ aux_sym_8634 v) :
    aux_sym_27 v x = IsLocalRing.residue (aux_sym_8634 v) ⟨x, hx⟩ := by
  simp [aux_sym_27, hx]

theorem aeval_eq_of_mvpoly_lem_167 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ aux_sym_8634 v) (P : MvPolynomial σ k) :
    aeval (fun i => aux_sym_27 v (s i)) P = aux_sym_27 v (aeval s P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, local_ring_eq_lem_16 v _ (aux_sym_5914 v a)]
    rfl
  | add p q hp hq =>
    have hmp := aeval_mem_of_mvpoly_lem_18 v s hs p
    have aux_sym_1714 := aeval_mem_of_mvpoly_lem_18 v s hs q
    rw [map_add, map_add, hp, hq, local_ring_eq_lem_16 v _ hmp, local_ring_eq_lem_16 v _ aux_sym_1714,
      local_ring_eq_lem_16 v _ ((aux_sym_8634 v).add_mem _ _ hmp aux_sym_1714), ← map_add]
    rfl
  | mul_X p i hp =>
    have hmp := aeval_mem_of_mvpoly_lem_18 v s hs p
    rw [map_mul, map_mul, hp, aeval_X, aeval_X, local_ring_eq_lem_16 v _ hmp,
      local_ring_eq_lem_16 v _ (hs i),
      local_ring_eq_lem_16 v _ ((aux_sym_8634 v).mul_mem _ _ hmp (hs i)), ← map_mul]
    rfl


theorem aux_iff_lem_171 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (x : K) :
    (aux_sym_8634 v).valuation x < 1 ↔ v.val x < 1 :=
  ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem eq_of_local_ring_lem_2 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (x : aux_sym_8634 v)
    (h : IsLocalRing.residue (aux_sym_8634 v) x ≠ 0) : v.val (x : K) = 1 := by
  have hx : v.val (x : K) ≤ 1 := x.2
  refine le_antisymm hx (not_lt.1 fun hlt => h ?_)
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u : aux_sym_8634 v) : K) * ((u⁻¹ : (aux_sym_8634 v)ˣ) : aux_sym_8634 v) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have h2 : v.val (((u⁻¹ : (aux_sym_8634 v)ˣ) : aux_sym_8634 v) : K) ≤ 1 := ((u⁻¹ : (aux_sym_8634 v)ˣ) : aux_sym_8634 v).2
  have h3 := congrArg v.val h1
  rw [map_mul, map_one] at h3
  have : v.val ((u : aux_sym_8634 v) : K) * v.val (((u⁻¹ : (aux_sym_8634 v)ˣ) : aux_sym_8634 v) : K) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem option_of_local_ring_lem {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) {ι : Type} (x : ι → aux_sym_8634 v)
    (hx : AlgebraicIndependent k fun i => IsLocalRing.residue (aux_sym_8634 v) (x i)) :
    AlgebraicIndependent k fun o : Option ι => o.elim v.aux_sym_4795 fun i => (x i : K) := by
  let φ : MvPolynomial ι k →+* aux_sym_8634 v := eval₂Hom ((algebraMap k K).codRestrict (aux_sym_8634 v) (aux_sym_5914 v)) x
  have hA : ∀ Q : MvPolynomial ι k, ((φ Q : aux_sym_8634 v) : K) = aeval (fun i => (x i : K)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
    | mul_X p i hp =>
      rw [map_mul, map_mul, ← hp, aeval_X]
      exact congrArg₂ (· * ·) rfl (by simp [φ])
  have hB : ∀ Q : MvPolynomial ι k, IsLocalRing.residue (aux_sym_8634 v) (φ Q) =
      aeval (fun i => IsLocalRing.residue (aux_sym_8634 v) (x i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [φ, coe_eval₂Hom, eval₂_C, aeval_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, φ, eval₂Hom_X', aeval_X]
  have hC : ∀ y ∈ Algebra.adjoin k (Set.range fun i => (x i : K)), v.val y ≤ 1 ∧ (y ≠ 0 → v.val y = 1) := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hA Q]
    refine ⟨(φ Q).2, fun aux_sym_8036 => eq_of_local_ring_lem_2 v _ fun h0 => aux_sym_8036 ?_⟩
    rw [hB] at h0
    rw [algebraicIndependent_iff.1 hx Q h0, map_zero]; rfl
  refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun Q hQ => ?_, ?_⟩
  · apply algebraicIndependent_iff.1 hx Q
    rw [← hB, ← hA] at *
    have : φ Q = 0 := Subtype.ext hQ
    rw [this, map_zero]
  rw [transcendental_iff]
  have hu : v.val v.aux_sym_4795 < 1 := by
    rw [v.exp_eq_lem_36, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hD : ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      v.val (Polynomial.aeval v.aux_sym_4795 p) ≤ 1 := by
    intro p
    rw [Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]
    exact mul_le_one' (hC _ (p.coeff i).2).1 (pow_le_one' hu.le _)
  have key : ∀ n, ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      p.natDegree = n → Polynomial.aeval v.aux_sym_4795 p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p hn hp
    by_contra aux_sym_8036
    have e := Polynomial.divX_mul_X_add p
    have hp' : Polynomial.aeval v.aux_sym_4795 p =
        Polynomial.aeval v.aux_sym_4795 p.divX * v.aux_sym_4795 + ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
      conv_lhs => rw [← e]
      simp
    by_cases hc : p.coeff 0 = 0
    · have h0 : Polynomial.aeval v.aux_sym_4795 p.divX = 0 := by
        rw [hp', hc] at hp
        simpa [v.aux_ne_zero_lem_451] using hp
      have aux_sym_8921 : p.natDegree ≠ 0 := fun h =>
        aux_sym_8036 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      have h2 := ih (p.natDegree - 1) (by omega) p.divX
        Polynomial.natDegree_divX_eq_natDegree_tsub_one h0
      apply aux_sym_8036
      rw [← e, h2, hc]
      simp
    · have h_step_10306 : ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) ≠ 0 :=
        fun h => hc (by exact_mod_cast h)
      have h1 := (hC _ (p.coeff 0).2).2 h_step_10306
      have hlt : v.val (Polynomial.aeval v.aux_sym_4795 p.divX * v.aux_sym_4795) <
          v.val ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
        rw [h1, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hD _)) hu
      have h3 := congrArg v.val hp
      rw [hp', add_comm, v.val.map_add_eq_of_lt_left hlt, h1, map_zero] at h3
      exact one_ne_zero h3
  exact fun p hp => key _ p rfl hp

theorem aux_le_lem_10101 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) : Algebra.trdeg k (AuxNs451 v) + 1 ≤ Algebra.trdeg k K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (AuxNs451 v)
  have hsurj : ∀ r : AuxNs451 v, ∃ y : aux_sym_8634 v, IsLocalRing.residue (aux_sym_8634 v) y = r :=
    IsLocalRing.residue_surjective
  choose x hx using hsurj
  have hi : AlgebraicIndependent k fun i : s => IsLocalRing.residue (aux_sym_8634 v) (x i) := by
    have e : (fun i : s => IsLocalRing.residue (aux_sym_8634 v) (x i)) = ((↑) : s → AuxNs451 v) := funext fun i => hx i
    rw [e]; exact hs.1
  have h := (option_of_local_ring_lem v (fun i : s => x i) hi).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h
  exact h
theorem aux_iff_lem_1307 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (x : K) (hx : x ∈ aux_sym_8634 v) :
    aux_sym_27 v x = 0 ↔ v.val x < 1 := by
  rw [local_ring_eq_lem_16 v x hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact aux_iff_lem_171 v x

open IntermediateField.algebraAdjoinAdjoin in
theorem mvpoly_ring_hom_lem_22 {ι R : Type} [Field R] [Algebra k R] (f : ι → R) :
    Algebra.trdeg k (adjoin k (Set.range f)) =
      Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (aeval f : MvPolynomial ι k →ₐ[k] R)) := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range f)) k (Algebra.adjoin k (Set.range f))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range f)) (A := adjoin k (Set.range f)), add_zero] at h1
  rw [← h1, ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial ι k →ₐ[k] R)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq]

theorem aux_eq_lem_2404 (S : AuxStruct217 k) [S.I.IsPrime] : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  set z : S.ι → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X i) with hz
  have aux_sym_398 : ∀ P : S.R, aeval z P = Ideal.Quotient.mk S.I P := by
    intro P
    have : (aeval z : S.R →ₐ[k] S.R ⧸ S.I) = Ideal.Quotient.mkₐ k S.I := by
      apply MvPolynomial.algHom_ext; intro i; simp [z]
    rw [this]; rfl
  have hind : AlgebraicIndependent k fun i : Fin S.n => z (Sum.inl i) := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← aux_sym_398, aeval_rename]
    exact hP
  have hint : Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← aux_sym_398]
    exact aeval_lem_23 S _ z (fun P hP => by rw [aux_sym_398]; exact Ideal.Quotient.eq_zero_iff_mem.2 hP) P
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) :=
    Algebra.IsIntegral.isAlgebraic
  apply le_antisymm
  · calc Algebra.trdeg k (S.R ⧸ S.I) ≤ Cardinal.mk (Set.range fun i : Fin S.n => z (Sum.inl i)) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk k _
      _ ≤ Cardinal.mk (Fin S.n) := Cardinal.mk_range_le
      _ = S.n := Cardinal.mk_fin _
  · have := hind.cardinalMk_le_trdeg
    simpa using this

theorem localization_eq_lem_4 (S : AuxStruct217 k) [S.I.IsPrime] :
    Algebra.trdeg k (FractionRing (S.R ⧸ S.I)) = S.n := by
  have : Algebra.IsAlgebraic (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : FaithfulSMul k (S.R ⧸ S.I) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have : FaithfulSMul (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have h := trdeg_add_eq (A := FractionRing (S.R ⧸ S.I)) k (S.R ⧸ S.I)
  rw [trdeg_eq_zero (R := S.R ⧸ S.I) (A := FractionRing (S.R ⧸ S.I)), add_zero, aux_eq_lem_2404] at h
  exact h.symm

theorem of_subalgebra_lem_26 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (B : Subalgebra k K)
    (hB : ∀ b ∈ B, v.aux_sym_10637 b 0) (x : K) (hx : IsIntegral B x) : v.aux_sym_10637 x 0 := by
  have hle : ∀ b ∈ B, b ∈ v.val.integer := fun b hb => v.aux_iff_lem_68.1 (hB b hb)
  let φ : B →+* v.val.integer :=
    { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hx' : IsIntegral v.val.integer x := of_ring_hom_alg_hom_lem_45 φ (fun _ => rfl) hx
  exact v.aux_iff_lem_68.2 ((Valuation.integer.integers v.val).mem_of_integral hx')

theorem ideal_localization_lem_4 (S : AuxStruct217 k) [S.I.IsPrime] (P : S.R) :
    aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) P =
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I P) := by
  have : (aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) :
      S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
      (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [this]; rfl

theorem ideal_localization_lem (S : AuxStruct217 k) [S.I.IsPrime] :
    FiniteDimensional (adjoin k (Set.range fun i : Fin S.n =>
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))))
      (FractionRing (S.R ⧸ S.I)) := by
  set K := FractionRing (S.R ⧸ S.I)
  set y : S.ι → K := fun i => algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I (X i)) with hy
  have aux_sym_398 : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I P) :=
    ideal_localization_lem_4 S
  set E := adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) with hE
  have hint : ∀ i, IsIntegral E (y i) := by
    intro i
    have h0 := aeval_lem_23 S K y
      (fun P hP => by rw [aux_sym_398, Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]) (X i)
    rw [aeval_X] at h0
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)), b ∈ E := fun b hb =>
      algebra_adjoin_le_adjoin k _ hb
    let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) →+* E :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact of_ring_hom_alg_hom_lem_45 φ (fun _ => rfl) h0
  have hmem : ∀ P : S.R, aeval y P ∈ adjoin E (Set.range y) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k E K]
      exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have htop : adjoin E (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S.R ⧸ S.I) x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← aux_sym_398, ← aux_sym_398]
    exact div_mem (hmem P) (hmem Q)
  have hfd : FiniteDimensional E (adjoin E (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact hint i)
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := E) (E := K)).toLinearEquiv.finiteDimensional

theorem aeval_lem_5 (S : AuxStruct217 k) {f g : S.R} (h : ∀ D, S.AuxNs190 D → f ∈ D → g ∉ D) (a r : S.R)
    (K : Type) [Field K] [Algebra k K] (y : S.ι → K) (hI : ∀ P ∈ S.I, aeval y P = 0)
    (aux_sym_6778 : Algebra.trdeg k K = S.n) (hr : g * a - r * f ∈ S.I) (aux_sym_706 : aeval y f ≠ 0) (v : aux_sym_9762 k K)
    (aux_sym_6589 : auxDef_10997 (fun i => y (Sum.inl i)) v) : v.aux_sym_10637 (aeval y a / aeval y f) 0 := by
  have hyv : ∀ i, v.aux_sym_10637 (y i) 0 := by
    intro i
    have h0 := aeval_lem_23 S K y hI (X i)
    rw [aeval_X] at h0
    refine of_subalgebra_lem_26 v _ (fun b hb => ?_) _ h0
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨Q, rfl⟩ := hb
    exact aux_sym_9762.aux_sym_10637.aeval (fun j => aux_sym_6589.1 j) Q
  have h_step_49800 : ∀ P : S.R, v.aux_sym_10637 (aeval y P) 0 := fun P => aux_sym_9762.aux_sym_10637.aeval hyv P
  have hmem : ∀ i, y i ∈ aux_sym_8634 v := fun i =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.aux_iff_lem_68.1 (hyv i))
  have hP : ∀ P, aeval y P ∈ aux_sym_8634 v := aeval_mem_of_mvpoly_lem_18 v y hmem
  set z : S.ι → AuxNs451 v := fun i => aux_sym_27 v (y i) with hz
  set D := RingHom.ker (aeval z : S.R →ₐ[k] AuxNs451 v) with h_step_7547
  have hD : ∀ P, P ∈ D ↔ v.val (aeval y P) < 1 := by
    intro P
    rw [RingHom.mem_ker]
    have := aeval_eq_of_mvpoly_lem_167 v y hmem P
    rw [← aux_iff_lem_1307 v _ (hP P), ← this]
  have hDiv : S.AuxNs190 D := by
    refine ⟨RingHom.ker_isPrime _, fun P h_step_50880 => (hD P).2 ?_, ?_⟩
    · rw [hI P h_step_50880, map_zero]; exact zero_lt_one
    have aux_sym_10764 : Algebra.trdeg k (S.R ⧸ D) ≤ Algebra.trdeg k (AuxNs451 v) :=
      trdeg_le_of_injective (Ideal.kerLiftAlg (aeval z : S.R →ₐ[k] AuxNs451 v)) (Ideal.kerLiftAlg_injective _)
    have hres := aux_le_lem_10101 v
    have hT := aux_sym_6589.2
    have hQ : D.comap (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R) =
        RingHom.ker (aeval (fun i => aux_sym_27 v (y (Sum.inl i))) : MvPolynomial (Fin S.n) k →ₐ[k] AuxNs451 v) := by
      ext P
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
      rfl
    have aux_sym_8976 : aux_sym_79 k (Set.range fun i => aux_sym_27 v (y (Sum.inl i))) ≤ Algebra.trdeg k (S.R ⧸ D) := by
      unfold aux_sym_79
      rw [mvpoly_ring_hom_lem_22, ← hQ]
      exact trdeg_le_of_injective (Ideal.quotientMapₐ D (rename Sum.inl) le_rfl)
        (Ideal.quotientMap_injective' (H := le_rfl) le_rfl)
    rw [← aux_sym_6778]
    apply le_antisymm
    · exact (add_le_add aux_sym_10764 le_rfl).trans hres
    · rw [← hT]; exact add_le_add aux_sym_8976 le_rfl
  have hrel : aeval y g * aeval y a = aeval y r * aeval y f := by
    have := hI _ hr
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  rw [v.aux_iff_lem_68]
  by_cases hlt : v.val (aeval y f) < 1
  · have h_step_9062 : f ∈ D := (hD f).2 hlt
    have hg : ¬ v.val (aeval y g) < 1 := fun hh => h D hDiv h_step_9062 ((hD g).2 hh)
    have hg1 : v.val (aeval y g) = 1 := le_antisymm (v.aux_iff_lem_68.1 (h_step_49800 g)) (not_lt.1 hg)
    have hg0 : aeval y g ≠ 0 := by
      intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
    have he : aeval y a / aeval y f = aeval y r / aeval y g := by
      rw [div_eq_div_iff aux_sym_706 hg0]; linear_combination hrel
    rw [he, map_div₀, hg1, div_one]
    exact v.aux_iff_lem_68.1 (h_step_49800 r)
  · have hf1 : v.val (aeval y f) = 1 := le_antisymm (v.aux_iff_lem_68.1 (h_step_49800 f)) (not_lt.1 hlt)
    rw [map_div₀, hf1, div_one]
    exact v.aux_iff_lem_68.1 (h_step_49800 a)
theorem ideal_mem_lem_12 (S : AuxStruct217 k) {f g : S.R} (hf : f ∉ S.I) (h : ∀ D, S.AuxNs190 D → f ∈ D → g ∉ D) (a : S.R)
    (ha : g * a ∈ S.I ⊔ Ideal.span {f}) : a ∈ S.I ⊔ Ideal.span {f} := by
  have : S.I.IsPrime := S.prime
  obtain ⟨i₀, hi₀, z₀, hz₀, hsum⟩ := Submodule.mem_sup.1 ha
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz₀
  have hr : g * a - r * f ∈ S.I := by rw [← hsum]; simpa using hi₀
  have aux_sym_398 := ideal_localization_lem_4 S
  have aux_sym_6647 : ∀ P, aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X i))) P = 0 ↔ P ∈ S.I := by
    intro P
    rw [aux_sym_398, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hfd := ideal_localization_lem S
  have aux_sym_706 := fun h0 => hf ((aux_sym_6647 f).1 h0)
  have hc := aux_lem_3409 (k := k) (fun i : Fin S.n => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X (Sum.inl i)))) (fun v aux_sym_6589 => aeval_lem_5 S h a r _ _
      (fun P hP => (aux_sym_6647 P).2 hP) (localization_eq_lem_4 S) hr aux_sym_706 v aux_sym_6589)
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)))
    (IsFractionRing.injective _ _)
  have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))),
      b ∈ (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range := by
    intro b hb
    refine Algebra.adjoin_le ?_ hb
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))) →+* S.R ⧸ S.I :=
    e.symm.toRingHom.comp
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
  have key : ∀ w : (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range,
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) = (w : FractionRing (S.R ⧸ S.I)) := by
    intro w
    have h2 : ((e (e.symm w)) : FractionRing (S.R ⧸ S.I)) =
        algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hφ : ∀ b, algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (φ b) = (b : FractionRing (S.R ⧸ S.I)) :=
    fun b => key ⟨b, hle b b.2⟩
  have h_step_54585 := of_ring_hom_alg_hom_lem_45 φ hφ hc
  have hn : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  obtain ⟨q, hq⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (S.R ⧸ S.I))).1 h_step_54585
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← aux_sym_398, eq_div_iff aux_sym_706] at hq
  have hQ : a - Q * f ∈ S.I := by
    rw [← aux_sym_6647, map_sub, map_mul, hq, sub_self]
  exact Submodule.mem_sup.2 ⟨a - Q * f, hQ, Q * f, Ideal.mem_span_singleton'.2 ⟨Q, rfl⟩, by ring⟩

theorem mvpoly_aeval_eq_of_derivation_lem_20 {K : Type} [Field K] [Algebra k K] {n : ℕ} (D : Derivation k K K) (s : Fin n → K)
    (P : MvPolynomial (Fin n) k) : D (aeval s P) = ∑ b, aeval s (pderiv b P) * D (s b) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Derivation.leibniz, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [apply_ite (aeval s), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    apply Finset.sum_congr rfl; intros; ring

theorem mvpoly_le_lem_239 {n : ℕ} (β : MvPolynomial (Fin n) k) (a : Fin n) (h : pderiv a β ≠ 0) :
    (pderiv a β).totalDegree + 1 ≤ β.totalDegree := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m ∈ (pderiv a β).support := by
    by_contra hc; push Not at hc; exact h (by ext m; simpa using hc m)
  have key : ∀ m ∈ (pderiv a β).support, (m.sum fun _ e => e) + 1 ≤ β.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 : m + Finsupp.single a 1 ∈ β.support := by
      rw [mem_support_iff]; intro h0; exact hm (by simp [h0])
    have := le_totalDegree h1
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  have : (pderiv a β).totalDegree ≤ β.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem mvpoly_eq_zero_lem_54 {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) (a : Fin n)
    (h : β ∣ pderiv a β) : pderiv a β = 0 := by
  by_contra h0
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by simp [hr])
  have h1 := mvpoly_le_lem_239 β a h0
  rw [hr, totalDegree_mul_of_isDomain hβ.ne_zero hr0] at h1
  omega

theorem eq_zero_of_mvpoly_lem_5 {n : ℕ} {β : MvPolynomial (Fin n) k} (h : ∀ a, pderiv a β = 0)
    (m : Fin n →₀ ℕ) (hm : m ∈ β.support) (i : Fin n) : ((m i : ℕ) : k) = 0 := by
  classical
  by_cases hi : m i = 0
  · simp [hi]
  have hm' : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]
  have h2 := coeff_pderiv (i := i) β (m - Finsupp.single i 1)
  rw [h i, ← hm'] at h2
  have h2' : β.coeff m * (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) + 1 : k) = 0 := by rw [← h2]; simp
  rw [mem_support_iff] at hm
  have h3 : ((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : k) + 1 = 0 := by
    rcases mul_eq_zero.1 h2' with h4 | h4
    · exact absurd h4 hm
    · exact h4
  have h5 : (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = m i := by simp; omega
  rw [← h5]; push_cast; exact h3

theorem mvpoly_exists_lem {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) : ∃ a, ¬ β ∣ pderiv a β := by
  classical
  by_contra hc
  push Not at hc
  have hz : ∀ a, pderiv a β = 0 := fun a => mvpoly_eq_zero_lem_54 hβ a (hc a)
  have aux_sym_4200 := eq_zero_of_mvpoly_lem_5 hz
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · set p := ringChar k with h_step_12248
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (MvPolynomial (Fin n) k) p :=
      charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin n) k) p
    have hdvd : ∀ m ∈ β.support, ∀ i, p ∣ m i := fun m hm i =>
      (CharP.cast_eq_zero_iff k p _).1 (aux_sym_4200 m hm i)
    let r : k → k := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    have hr : ∀ c, r c ^ p = c := fun c => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    let g : MvPolynomial (Fin n) k :=
      ∑ m ∈ β.support, monomial (Finsupp.mapRange (fun e => e / p) (by simp) m) (r (β.coeff m))
    have hg : g ^ p = β := by
      simp only [g]
      rw [sum_pow_char]
      conv_rhs => rw [← β.support_sum_monomial_coeff]
      apply Finset.sum_congr rfl
      intro m hm
      have aux_sym_6094 : p • Finsupp.mapRange (fun e => e / p) (by simp) m = m := by
        ext i; simp [Nat.mul_div_cancel' (hdvd m hm i)]
      rw [monomial_pow, hr, aux_sym_6094]
    have hp2 : 2 ≤ p := hp.two_le
    have hsplit : β = g * g ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hg]
    rcases hβ.isUnit_or_isUnit hsplit with hu | hu
    · exact hβ.not_isUnit (hg ▸ hu.pow p)
    · have hu' : IsUnit g := (isUnit_pow_iff (by omega)).1 hu
      exact hβ.not_isUnit (hg ▸ hu'.pow p)
  · have : CharP k 0 := hp ▸ ringChar.charP k
    have hm0 : ∀ m ∈ β.support, m = 0 := by
      intro m hm; ext i
      exact Nat.eq_zero_of_zero_dvd ((CharP.cast_eq_zero_iff k 0 _).1 (aux_sym_4200 m hm i))
    have hC : β = C (β.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with h0
      · rw [h0]
      · by_contra aux_sym_8036
        exact h0 (hm0 m (mem_support_iff.2 aux_sym_8036)).symm
    have hc0 : β.coeff 0 ≠ 0 := by
      intro h0; rw [h0, C_0] at hC; exact hβ.ne_zero hC
    exact hβ.not_isUnit (hC ▸ (isUnit_iff_ne_zero.2 hc0).map C)


theorem aux_mem_lem_2448 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    {x : K} (hx : x ∈ adjoin k (Set.range s)) (hi : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    x ∈ Algebra.adjoin k (Set.range s) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have hi' : IsIntegral (Algebra.adjoin k (Set.range s)) (⟨x, hx⟩ : adjoin k (Set.range s)) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K)
      (algebraMap (adjoin k (Set.range s)) K).injective]
    exact hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  have h2 : (y : K) = x := congrArg Subtype.val hy
  rw [← h2]
  exact y.2

theorem aux_lem_10465 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : aux_sym_9762 k K}
    (hs0 : ∀ i, v.aux_sym_10637 (s i) 0) (a : Algebra.adjoin k (Set.range s)) : v.aux_sym_10637 (a : K) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  rw [← hr]
  exact aux_sym_9762.aux_sym_10637.aeval hs0 r

theorem aux_lem_14994 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : aux_sym_9762 k K}
    (hs0 : ∀ i, v.aux_sym_10637 (s i) 0) {z : K} (hz : IsIntegral (Algebra.adjoin k (Set.range s)) z) : v.aux_sym_10637 z 0 := by
  have hA : ∀ a : Algebra.adjoin k (Set.range s), v.val (a : K) ≤ 1 := fun a =>
    v.aux_iff_lem_68.1 (aux_lem_10465 hs0 a)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) v.val.integer :=
    (RingHom.codRestrict (algebraMap (Algebra.adjoin k (Set.range s)) K) v.val.integer (fun a => hA a)).toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) v.val.integer K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral v.val.integer z := hz.tower_top
  have h2 := Valuation.Integers.mem_of_integral (Valuation.integer.integers v.val) h1
  exact v.aux_iff_lem_68.2 h2

theorem of_derivation_lem_182 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : aux_sym_9762 k K}
    (hs0 : ∀ i, v.aux_sym_10637 (s i) 0) (D : Derivation k K K) (hD : ∀ j, v.aux_sym_10637 (D (s j)) 0) (a : Algebra.adjoin k (Set.range s)) :
    v.aux_sym_10637 (D (a : K)) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  have hr' : aeval s r = (a : K) := hr
  rw [← hr', mvpoly_aeval_eq_of_derivation_lem_20]
  apply aux_sym_9762.aux_sym_10637.aux_sym_39
  intro b _
  simpa using (aux_sym_9762.aux_sym_10637.aeval hs0 (pderiv b r)).mul (hD b)

theorem exists_of_derivation_lem_2 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] {v : aux_sym_9762 k K}
    (aux_sym_6589 : auxDef_10997 s v) (D : Derivation k K K) (hD : ∀ j, v.aux_sym_10637 (D (s j)) 0) :
    ∃ c : ℕ, ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D g) (-c) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have _ : IsNoetherianRing (Algebra.adjoin k (Set.range s)) :=
    isNoetherianRing_of_ringEquiv _ hs.aevalEquiv.toRingEquiv
  have hfin : Module.Finite (Algebra.adjoin k (Set.range s)) (integralClosure (Algebra.adjoin k (Set.range s)) K) :=
    IsIntegralClosure.finite (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K
      (integralClosure (Algebra.adjoin k (Set.range s)) K)
  obtain ⟨S, hS⟩ := hfin.fg_top
  let c : ℕ := ∑ z ∈ S, (-(v.aux_sym_61 (D (z : K)))).toNat
  have hz : ∀ z ∈ S, v.aux_sym_10637 (D (z : K)) (-c) := by
    intro z h_step_3067
    rw [aux_sym_9762.aux_sym_6017]
    by_cases h0 : D (z : K) = 0
    · exact Or.inl h0
    · right
      have h1 : (-(v.aux_sym_61 (D (z : K)))).toNat ≤ c :=
        Finset.single_le_sum (f := fun z : integralClosure (Algebra.adjoin k (Set.range s)) K =>
          (-(v.aux_sym_61 (D (z : K)))).toNat) (fun _ _ => Nat.zero_le _) h_step_3067
      have h2 : -(v.aux_sym_61 (D (z : K))) ≤ ((-(v.aux_sym_61 (D (z : K)))).toNat : ℤ) := Int.self_le_toNat _
      omega
  have hint : ∀ b, IsIntegral (Algebra.adjoin k (Set.range s)) b → v.aux_sym_10637 (D b) (-c) := by
    intro b hb
    have hmem : (⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) ∈
        Submodule.span (Algebra.adjoin k (Set.range s)) (S : Set _) := by
      rw [hS]; exact Submodule.mem_top
    obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 hmem
    have hb' : b = ∑ z ∈ S, ((f z : Algebra.adjoin k (Set.range s)) : K) * (z : K) := by
      have := congrArg Subtype.val hf
      calc b = ((⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) : K) := rfl
        _ = _ := by rw [← this]; simp [Algebra.smul_def]
    rw [hb', map_sum]
    apply aux_sym_9762.aux_sym_10637.aux_sym_39
    intro z h_step_3067
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply aux_sym_9762.aux_sym_10637.add
    · simpa using (aux_lem_10465 aux_sym_6589.1 (f z)).mul (hz z h_step_3067)
    · have h3 := (aux_lem_14994 aux_sym_6589.1 z.2).mul (of_derivation_lem_182 aux_sym_6589.1 D hD (f z))
      exact h3.mono (by simp)
  refine ⟨c, fun g hg => ?_⟩
  obtain ⟨s', h_step_31579, h_step_39978, h_step_8100⟩ := aux_eq_lem_3036 s aux_sym_6589 hg
  have h_step_44136 : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_step_31579; exact zero_ne_one h_step_31579
  have key : s' * D g = D (s' * g) - g * D s' := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have aux_sym_1561 : v.aux_sym_10637 (s' * D g) (0 + -(c : ℤ)) := by
    rw [key, zero_add]
    apply aux_sym_9762.aux_sym_10637.aux_sym_60 (hint _ h_step_8100)
    have := hg.mul (hint _ h_step_39978)
    simpa using this
  refine aux_sym_9762.aux_sym_10637.aux_lem_43 aux_sym_1561 ?_
  rw [zero_add, aux_sym_9762.aux_iff_lem_631, h_step_31579]
  exact lt_irrefl 1

theorem eq_of_intermediate_field_lem_10 {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : aux_sym_9762 k K} {v₀ : aux_sym_9762 k F} (h : algHomDef_30 F.val v v₀ e) (x : F) : v.aux_sym_61 (x : K) = e * v₀.aux_sym_61 x := h.2 x

theorem of_intermediate_field_lem_35 {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : aux_sym_9762 k K} {v₀ : aux_sym_9762 k F} (h : algHomDef_30 F.val v v₀ e) {x : F} (hx : v.aux_sym_10637 (x : K) 0) : v₀.aux_sym_10637 x 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  have hx0 : (x : K) ≠ 0 := fun h' => h0 (Subtype.ext h')
  rw [v.aux_iff_lem_29 hx0, eq_of_intermediate_field_lem_10 h] at hx
  rw [v₀.aux_iff_lem_29 h0]
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  nlinarith

theorem aeval_mem_of_mvpoly_lem_25 {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K)
    (Q : MvPolynomial (Fin n) k) : aeval s Q ∈ adjoin k (Set.range s) := by
  have : aeval s Q ∈ Algebra.adjoin k (Set.range s) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ this

theorem mvpoly_aeval_eq_lem_5 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {x : adjoin k (Set.range s)}
    (hx : IsIntegral (Algebra.adjoin k (Set.range
      (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))))) x) :
    ∃ P : MvPolynomial (Fin n) k, aeval s P = x := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have aux_sym_5060 : (Algebra.adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = Algebra.adjoin k (Set.range s) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  have hmem : ∀ a : Algebra.adjoin k (Set.range t),
      ((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap (Algebra.adjoin k (Set.range t)) (adjoin k (Set.range s)))) a ∈ Algebra.adjoin k (Set.range s) := by
    intro a; rw [← aux_sym_5060]; exact Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩
  have hi := IsIntegral.map_of_comp_eq (((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap _ (adjoin k (Set.range s)))).codRestrict _ hmem)
    (adjoin k (Set.range s)).val.toRingHom (RingHom.ext fun a => rfl) hx
  have hx' := aux_mem_lem_2448 hs (x := (x : K)) x.2 hi
  rw [Algebra.adjoin_range_eq_range_aeval] at hx'
  obtain ⟨P, hP⟩ := hx'
  exact ⟨P, hP⟩

theorem aux_eq_lem_3951 {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))) = ⊤ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have aux_sym_5060 : (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = adjoin k (Set.range s) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  rw [eq_top_iff]
  intro x _
  have hx : (x : K) ∈ (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val := by rw [aux_sym_5060]; exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

theorem aux_lem_13323 {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    FiniteDimensional (adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))))
      (adjoin k (Set.range s)) := by
  rw [aux_eq_lem_3951 (k := k) s]
  have : Module.Free (⊤ : IntermediateField k (adjoin k (Set.range s))) (adjoin k (Set.range s)) :=
    Module.Free.of_divisionRing _ _
  exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)

theorem aux_lem_32307 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : aux_sym_9762 k K} (aux_sym_6589 : auxDef_10997 s v)
    {v₀ : aux_sym_9762 k (adjoin k (Set.range s))} (h : algHomDef_30 (adjoin k (Set.range s)).val v v₀ e) :
    auxDef_10997 (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))) v₀ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  refine ⟨fun i => of_intermediate_field_lem_35 h (aux_sym_6589.1 i), ?_⟩
  obtain ⟨ψ, hψ⟩ := alg_hom_eq_lem_329 _ h
  have aux_sym_6778 : aux_sym_79 k (Set.range fun i => aux_sym_27 v₀ (t i)) = aux_sym_79 k (Set.range fun i => aux_sym_27 v (s i)) := by
    unfold aux_sym_79
    have hr : (Set.range fun i => aux_sym_27 v (s i)) = ψ '' Set.range (fun i => aux_sym_27 v₀ (t i)) := by
      rw [← Set.range_comp]; congr 1; funext i; simp only [Function.comp_apply, hψ]; rfl
    rw [hr, ← IntermediateField.adjoin_map]
    exact (IntermediateField.equivMap _ ψ).trdeg_eq
  rw [aux_sym_6778, aux_sym_6589.2, ← trdeg_add_eq k (adjoin k (Set.range s)) (A := K), trdeg_eq_zero (R := adjoin k (Set.range s)) (A := K), add_zero]

theorem mvpoly_aeval_eq_lem_27 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : aux_sym_9762 k K} (aux_sym_6589 : auxDef_10997 s v) {v₀ : aux_sym_9762 k (adjoin k (Set.range s))}
    (h : algHomDef_30 (adjoin k (Set.range s)).val v v₀ e) {g : K} (hg : g ∈ adjoin k (Set.range s)) (hg0 : v.aux_sym_10637 g 0) :
    ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ g = aeval s P / aeval s Q := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have hvt : auxDef_10997 t v₀ := aux_lem_32307 aux_sym_6589 h
  have : FiniteDimensional (adjoin k (Set.range t)) (adjoin k (Set.range s)) := aux_lem_13323 (k := k) s
  have h_step_12876 : v₀.aux_sym_10637 ⟨g, hg⟩ 0 := of_intermediate_field_lem_35 h hg0
  obtain ⟨s', h_step_31579, h_step_39978, h_step_8100⟩ := aux_eq_lem_3036 t hvt h_step_12876
  obtain ⟨Q, hQ⟩ := mvpoly_aeval_eq_lem_5 hs h_step_39978
  obtain ⟨P, hP⟩ := mvpoly_aeval_eq_lem_5 hs h_step_8100
  have h_step_44136 : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_step_31579; exact zero_ne_one h_step_31579
  have h_step_37273 : (s' : K) ≠ 0 := fun h' => h_step_44136 (Subtype.ext h')
  refine ⟨P, Q, ?_, ?_⟩
  · rw [hQ, v.aux_lem_611 h_step_37273, eq_of_intermediate_field_lem_10 h]
    simp [aux_sym_9762.aux_sym_61, h_step_31579]
  · rw [hP, hQ]
    push_cast
    field_simp

theorem aeval_ne_zero_of_mvpoly_lem_8 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) : aeval s Q ≠ 0 :=
  fun h0 => hQ (hs.eq_zero_of_aeval_eq_zero Q h0)

theorem aeval_eq_of_mvpoly_lem_53 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : aux_sym_9762 k K} (aux_sym_6589 : ∀ i, v.aux_sym_10637 (s i) 0) {v₀ : aux_sym_9762 k (adjoin k (Set.range s))}
    (h : algHomDef_30 (adjoin k (Set.range s)).val v v₀ e) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) :
    ∃ m : ℕ, v.aux_sym_61 (aeval s Q) = e * m := by
  have aux_sym_8036 := aeval_ne_zero_of_mvpoly_lem_8 hs hQ
  have hmem := aeval_mem_of_mvpoly_lem_25 (k := k) s Q
  have h1 : v.aux_sym_61 (aeval s Q) = e * v₀.aux_sym_61 ⟨aeval s Q, hmem⟩ := eq_of_intermediate_field_lem_10 h ⟨aeval s Q, hmem⟩
  have h2 : 0 ≤ v.aux_sym_61 (aeval s Q) := (v.aux_iff_lem_29 aux_sym_8036).1 (aux_sym_9762.aux_sym_10637.aeval aux_sym_6589 Q)
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have h3 : 0 ≤ v₀.aux_sym_61 ⟨aeval s Q, hmem⟩ := by nlinarith
  refine ⟨(v₀.aux_sym_61 ⟨aeval s Q, hmem⟩).toNat, ?_⟩
  rw [h1, Int.toNat_of_nonneg h3]

theorem prime_aeval_ne_zero_of_mvpoly_lem {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : aux_sym_9762 k K} (aux_sym_6589 : ∀ i, v.aux_sym_10637 (s i) 0) (P : MvPolynomial (Fin n) k) :
    P ≠ 0 → 0 < v.aux_sym_61 (aeval s P) → ∃ β, Prime β ∧ β ∣ P ∧ 0 < v.aux_sym_61 (aeval s β) := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hpos
    obtain ⟨u, rfl⟩ := hx
    have h1 : aeval s (u : MvPolynomial (Fin n) k) ≠ 0 := aeval_ne_zero_of_mvpoly_lem_8 hs u.ne_zero
    have h2 : aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) ≠ 0 :=
      aeval_ne_zero_of_mvpoly_lem_8 hs (u⁻¹).ne_zero
    have hu : aeval s (u : MvPolynomial (Fin n) k) * aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h3 := congrArg v.aux_sym_61 hu
    rw [v.aux_lem_136 h1 h2, aux_sym_9762.aux_lem_603] at h3
    have h4 := (v.aux_iff_lem_29 h2).1 (aux_sym_9762.aux_sym_10637.aeval aux_sym_6589 _)
    omega
  | h₃ a p ha hp ih =>
    intro hpa hpos
    have hp0 := aeval_ne_zero_of_mvpoly_lem_8 hs hp.ne_zero
    have ha0 := aeval_ne_zero_of_mvpoly_lem_8 hs ha
    rw [map_mul, v.aux_lem_136 hp0 ha0] at hpos
    by_cases hpp : 0 < v.aux_sym_61 (aeval s p)
    · exact ⟨p, hp, dvd_mul_right p a, hpp⟩
    · have : 0 < v.aux_sym_61 (aeval s a) := by omega
      obtain ⟨β, hβ, h_step_29591, h_step_42089⟩ := ih ha this
      exact ⟨β, hβ, dvd_mul_of_dvd_right h_step_29591 p, h_step_42089⟩

theorem mvpoly_aeval_ne_zero_lem_32 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : aux_sym_9762 k K} (aux_sym_6589 : auxDef_10997 s v) {v₀ : aux_sym_9762 k (adjoin k (Set.range s))}
    (h : algHomDef_30 (adjoin k (Set.range s)).val v v₀ e) :
    ∃ (β : MvPolynomial (Fin n) k) (a : Fin n), aeval s β ≠ 0 ∧ v.aux_sym_61 (aeval s β) = e ∧ v.val (aeval s (pderiv a β)) = 1 := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have hu0 := v₀.aux_ne_zero_lem_451
  have h_step_38095 : ((v₀.aux_sym_4795 : adjoin k (Set.range s)) : K) ≠ 0 := fun h' => hu0 (Subtype.ext h')
  have h_step_27856 : v.aux_sym_61 ((v₀.aux_sym_4795 : adjoin k (Set.range s)) : K) = e := by
    rw [eq_of_intermediate_field_lem_10 h, aux_sym_9762.aux_eq_lem_12366, mul_one]
  obtain ⟨P₀, Q₀, h_step_38679, hPQ⟩ := mvpoly_aeval_eq_lem_27 hs aux_sym_6589 h (v₀.aux_sym_4795).2
    ((v.aux_iff_lem_29 h_step_38095).2 (by rw [h_step_27856]; exact he.le))
  have h_step_36099 : aeval s Q₀ ≠ 0 := by intro h0; rw [h0, map_zero] at h_step_38679; exact zero_ne_one h_step_38679
  have h_step_11348 : v.aux_sym_61 (aeval s Q₀) = 0 := by simp [aux_sym_9762.aux_sym_61, h_step_38679]
  have h_step_2809 : aeval s P₀ = ((v₀.aux_sym_4795 : adjoin k (Set.range s)) : K) * aeval s Q₀ := by
    rw [hPQ]; field_simp
  have h_step_35718 : aeval s P₀ ≠ 0 := by rw [h_step_2809]; exact mul_ne_zero h_step_38095 h_step_36099
  have h_step_13016 : v.aux_sym_61 (aeval s P₀) = e := by rw [h_step_2809, v.aux_lem_136 h_step_38095 h_step_36099, h_step_27856, h_step_11348, add_zero]
  have h_step_38789 : P₀ ≠ 0 := by rintro rfl; simp at h_step_35718
  obtain ⟨β, hβ, h_step_617, h_step_49034⟩ := prime_aeval_ne_zero_of_mvpoly_lem hs aux_sym_6589.1 P₀ h_step_38789 (by rw [h_step_13016]; exact he)
  have h_step_45916 : aeval s β ≠ 0 := aeval_ne_zero_of_mvpoly_lem_8 hs hβ.ne_zero
  obtain ⟨r, hr⟩ := h_step_617
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact h_step_38789 hr
  have h_step_19245 := aeval_ne_zero_of_mvpoly_lem_8 hs hr0
  have h_step_3022 : v.aux_sym_61 (aeval s β) ≤ e := by
    have h1 : v.aux_sym_61 (aeval s P₀) = v.aux_sym_61 (aeval s β) + v.aux_sym_61 (aeval s r) := by
      rw [hr, map_mul, v.aux_lem_136 h_step_45916 h_step_19245]
    have h2 := (v.aux_iff_lem_29 h_step_19245).1 (aux_sym_9762.aux_sym_10637.aeval aux_sym_6589.1 r)
    omega
  obtain ⟨m, hm⟩ := aeval_eq_of_mvpoly_lem_53 hs aux_sym_6589.1 h hβ.ne_zero
  have h_step_7912 : v.aux_sym_61 (aeval s β) = e := by
    rw [hm] at h_step_49034 h_step_3022 ⊢
    have hm1 : m = 1 := by
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · interval_cases m
        · simp at h_step_49034
        · rfl
      · have : (e : ℤ) * 2 ≤ e * m := by exact_mod_cast Nat.mul_le_mul_left e h2
        nlinarith
    subst hm1; simp
  have hdvd : ∀ Q, v.aux_sym_10637 (aeval s Q) 1 → β ∣ Q := by
    intro Q hQ
    by_cases h_step_17208 : Q = 0
    · simp [h_step_17208]
    have h_step_42869 := aeval_ne_zero_of_mvpoly_lem_8 hs h_step_17208
    obtain ⟨aux_sym_3042, aux_sym_1714⟩ := aeval_eq_of_mvpoly_lem_53 hs aux_sym_6589.1 h h_step_17208
    have h1 : 1 ≤ v.aux_sym_61 (aeval s Q) := (v.aux_iff_lem_29 h_step_42869).1 hQ
    have hQe : (e : ℤ) ≤ v.aux_sym_61 (aeval s Q) := by
      rw [aux_sym_1714] at h1 ⊢
      have : 1 ≤ aux_sym_3042 := by
        rcases Nat.eq_zero_or_pos aux_sym_3042 with h0 | h0
        · subst h0; simp at h1
        · exact h0
      have : (e : ℤ) * 1 ≤ e * aux_sym_3042 := by exact_mod_cast Nat.mul_le_mul_left e this
      linarith
    have h_step_24888 : aeval s Q / aeval s β ∈ adjoin k (Set.range s) :=
      div_mem (aeval_mem_of_mvpoly_lem_25 (k := k) s Q) (aeval_mem_of_mvpoly_lem_25 (k := k) s β)
    have h_step_10292 : v.aux_sym_10637 (aeval s Q / aeval s β) 0 := by
      rw [v.aux_iff_lem_29 (div_ne_zero h_step_42869 h_step_45916), v.aux_eq_lem_10546 h_step_42869 h_step_45916]; omega
    obtain ⟨P', Q', h_step_30076, hy⟩ := mvpoly_aeval_eq_lem_27 hs aux_sym_6589 h h_step_24888 h_step_10292
    have h_step_54612 : aeval s Q' ≠ 0 := by intro h0; rw [h0, map_zero] at h_step_30076; exact zero_ne_one h_step_30076
    have heq : aeval s (Q * Q') = aeval s (β * P') := by
      rw [map_mul, map_mul]
      field_simp at hy
      linear_combination hy
    have heq' : Q * Q' = β * P' := (algebraicIndependent_iff_injective_aeval.1 hs) heq
    rcases hβ.dvd_or_dvd ⟨P', heq'⟩ with h' | h'
    · exact h'
    · exfalso
      obtain ⟨r', hr'⟩ := h'
      have h_step_23892 : r' ≠ 0 := by
        rintro rfl; rw [mul_zero] at hr'; rw [hr', map_zero] at h_step_54612; exact h_step_54612 rfl
      have h_step_36729 := aeval_ne_zero_of_mvpoly_lem_8 hs h_step_23892
      have h3 : v.aux_sym_61 (aeval s Q') = v.aux_sym_61 (aeval s β) + v.aux_sym_61 (aeval s r') := by
        rw [hr', map_mul, v.aux_lem_136 h_step_45916 h_step_36729]
      have h_step_15315 : v.aux_sym_61 (aeval s Q') = 0 := by simp [aux_sym_9762.aux_sym_61, h_step_30076]
      have h4 := (v.aux_iff_lem_29 h_step_36729).1 (aux_sym_9762.aux_sym_10637.aeval aux_sym_6589.1 r')
      omega
  obtain ⟨a, ha⟩ := mvpoly_exists_lem hβ.irreducible
  refine ⟨β, a, h_step_45916, h_step_7912, ?_⟩
  have h0 := aux_sym_9762.aux_sym_10637.aeval aux_sym_6589.1 (pderiv a β)
  have h1 : ¬ v.aux_sym_10637 (aeval s (pderiv a β)) 1 := fun h' => ha (hdvd _ h')
  rw [aux_sym_9762.aux_iff_lem_68] at h0
  rw [aux_sym_9762.aux_iff_lem_631] at h1
  exact le_antisymm h0 (not_lt.1 h1)

theorem of_finrank_prime_lem {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    (hp : ∀ p : ℕ, p.Prime → (p : E) = 0 → Module.finrank E L < p) : Algebra.IsSeparable E L := by
  refine ⟨fun x => ?_⟩
  have hint : IsIntegral E x := IsIntegral.of_finite E x
  have hirr := minpoly.irreducible hint
  have aux_sym_8921 : (minpoly E x).natDegree ≤ Module.finrank E L := minpoly.natDegree_le x
  have hpos : 0 < (minpoly E x).natDegree := minpoly.natDegree_pos hint
  obtain ⟨q, hq⟩ := CharP.exists E
  have := hq
  rcases CharP.char_is_prime_or_zero E q with hqp | aux_sym_2439
  · rcases Polynomial.separable_or q hirr with h | ⟨_, g, _, hg⟩
    · exact h
    · exfalso
      have h1 := hp q hqp (CharP.cast_eq_zero E q)
      have h2 : (minpoly E x).natDegree = g.natDegree * q := by rw [← hg, Polynomial.natDegree_expand]
      have hg0 : g.natDegree ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        omega
      have h3 : q ≤ g.natDegree * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hg0)
      omega
  · subst aux_sym_2439
    have := CharP.charP_to_charZero E
    exact hirr.separable

theorem derivation_eq_lem_25 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] :
    ∃ D : Fin n → Derivation k K K, ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  let F := adjoin k (Set.range s)
  let t : Fin n → F := fun i => ⟨s i, subset_adjoin k _ (Set.mem_range_self i)⟩
  letI : Algebra (MvPolynomial (Fin n) k) F := (aeval t).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) k) K := (aeval s).toRingHom.toAlgebra
  have aux_sym_1515 : ∀ P : MvPolynomial (Fin n) k, ((aeval t P : F) : K) = aeval s P := by
    intro P
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) t F.val) P
    simpa [t] using this
  have : IsScalarTower (MvPolynomial (Fin n) k) F K := IsScalarTower.of_algebraMap_eq (fun P => (aux_sym_1515 P).symm)
  have : IsScalarTower k (MvPolynomial (Fin n) k) K := IsScalarTower.of_algebraMap_eq (fun c => ((aeval s).commutes c).symm)
  have hinj : Function.Injective (aeval s : MvPolynomial (Fin n) k →ₐ[k] K) :=
    (algebraicIndependent_iff_injective_aeval).mp hs
  have : FaithfulSMul (MvPolynomial (Fin n) k) F := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr fun P Q h => hinj ?_
    have h' := congrArg (fun z : F => (z : K)) h
    change ((aeval t P : F) : K) = ((aeval t Q : F) : K) at h'
    rwa [aux_sym_1515, aux_sym_1515] at h'
  have : IsFractionRing (MvPolynomial (Fin n) k) F := IsFractionRing.of_field (MvPolynomial (Fin n) k) F (fun z => by
    obtain ⟨r, q, h⟩ := (mem_adjoin_range_iff k s (z : K)).mp z.2
    refine ⟨r, q, Subtype.ext ?_⟩
    change (z : K) = ((aeval t r / aeval t q : F) : K)
    rw [IntermediateField.coe_div, aux_sym_1515, aux_sym_1515]
    exact h)
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) F :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors _)
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) K := Algebra.FormallyEtale.comp _ F K
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial (Fin n) k) K
  refine ⟨fun a => KaehlerDifferential.linearMapEquivDerivation k K (hbc.lift
    ((KaehlerDifferential.linearMapEquivDerivation k (MvPolynomial (Fin n) k)).symm
      (MvPolynomial.mkDerivation k (fun i => if a = i then (1 : K) else 0)))), fun a b => ?_⟩
  have aux_sym_8090 : s b = algebraMap (MvPolynomial (Fin n) k) K (X b) := by
    change s b = aeval s (X b)
    simp
  rw [aux_sym_8090]
  change hbc.lift _ (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  rw [← KaehlerDifferential.map_D k k (MvPolynomial (Fin n) k) K, IsBaseChange.lift_eq]
  change Derivation.liftKaehlerDifferential _ (KaehlerDifferential.D k _ (X b)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.mkDerivation_X]

theorem finrank_alg_hom_le_of_prime_lem {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : aux_sym_9762 k K}
    {v₀ : aux_sym_9762 k (adjoin k (Set.range s))} (h : algHomDef_30 (adjoin k (Set.range s)).val v v₀ e) :
    ∃ ψ : AuxNs451 v₀ →ₐ[k] AuxNs451 v, (∀ a, ψ (aux_sym_27 v₀ a) = aux_sym_27 v ((adjoin k (Set.range s)).val a)) ∧ 0 < aux_sym_332 ψ ∧
      e * aux_sym_332 ψ ≤ Module.finrank (adjoin k (Set.range s)) K := by
  have hsep : Algebra.IsSeparable (adjoin k (Set.range s)) K := of_finrank_prime_lem fun p hpr hp0 => hp p hpr (by
    have : algebraMap k (adjoin k (Set.range s)) (p : k) = 0 := by rw [map_natCast]; exact hp0
    exact (map_eq_zero_iff _ (algebraMap k (adjoin k (Set.range s))).injective).1 this)
  have key : ∀ E : IntermediateField k K, E = adjoin k (Set.range s) →
      Algebra.IsSeparable E K ∧ Module.finrank E K = Module.finrank (adjoin k (Set.range s)) K := by
    rintro E rfl; exact ⟨hsep, rfl⟩
  obtain ⟨h_step_54826, hrk⟩ := key (adjoin k (Set.range s)).val.fieldRange (fieldRange_val _)
  have hpos : 0 < aux_sym_332 (adjoin k (Set.range s)).val := by
    unfold aux_sym_332; rw [hrk]; exact Module.finrank_pos
  obtain ⟨S, aux_sym_2758, aux_sym_5926, hS1, hS2, aux_sym_6639, aux_sym_2784⟩ := alg_hom_finset_iff_lem_4 (adjoin k (Set.range s)).val hpos v₀
  obtain ⟨h_step_36671, hee⟩ := (hS1 v e).1 h
  obtain ⟨ψ, hψ⟩ := alg_hom_eq_lem_329 (adjoin k (Set.range s)).val h
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [hS2 v h_step_36671 ψ hψ]; exact aux_sym_6639 v h_step_36671
  · rw [hS2 v h_step_36671 ψ hψ, hee]
    have : aux_sym_2758 v * aux_sym_5926 v ≤ ∑ w ∈ S, aux_sym_2758 w * aux_sym_5926 w :=
      Finset.single_le_sum (f := fun w => aux_sym_2758 w * aux_sym_5926 w) (fun _ _ => Nat.zero_le _) h_step_36671
    rw [aux_sym_2784] at this
    unfold aux_sym_332 at this; rw [hrk] at this; exact this

theorem ne_zero_of_finrank_prime_lem_2 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : aux_sym_9762 k K}
    {v₀ : aux_sym_9762 k (adjoin k (Set.range s))} (h : algHomDef_30 (adjoin k (Set.range s)).val v v₀ e) : (e : k) ≠ 0 := by
  obtain ⟨ψ, -, hpos, hle⟩ := finrank_alg_hom_le_of_prime_lem hp h
  have he : 0 < e := h.1
  have hle' : e ≤ Module.finrank (adjoin k (Set.range s)) K := le_trans (Nat.le_mul_of_pos_right e hpos) hle
  intro h0
  obtain ⟨p, hchar⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpr | hp0
  · have hdvd : p ∣ e := (CharP.cast_eq_zero_iff k p e).1 h0
    have hlt := hp p hpr (CharP.cast_eq_zero k p)
    have := Nat.le_of_dvd he hdvd
    omega
  · subst hp0
    have : CharZero k := CharP.charP_to_charZero k
    exact (Nat.cast_ne_zero.2 he.ne') h0

theorem local_ring_eq_lem_4 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (y : aux_sym_8634 v) :
    aux_sym_27 v (y : K) = IsLocalRing.residue (aux_sym_8634 v) y := by
  simp [aux_sym_27, y.2]

theorem aux_iff_lem_1480 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) {g : K} :
    v.aux_sym_10637 g 0 ↔ g ∈ aux_sym_8634 v := by
  rw [v.aux_iff_lem_68, Valuation.mem_valuationSubring_iff]

theorem aux_iff_lem_2067 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (y : aux_sym_8634 v) :
    IsUnit y ↔ v.val (y : K) = 1 := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
    have hw' : (y : K) * (w : K) = 1 := by
      have := congrArg (fun z : aux_sym_8634 v => (z : K)) hw
      simpa using this
    have hw1 : v.val (w : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 w.2
    by_contra aux_sym_8036
    have hlt : v.val (y : K) < 1 := lt_of_le_of_ne hy1 aux_sym_8036
    have h2 : v.val (y : K) * v.val (w : K) ≤ v.val (y : K) * 1 := by gcongr
    rw [← map_mul, hw', map_one, mul_one] at h2
    exact absurd (lt_of_le_of_lt h2 hlt) (lt_irrefl _)
  · intro h1
    have hy0 : (y : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hmem : (y : K)⁻¹ ∈ aux_sym_8634 v := by
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, h1, inv_one]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ hy0]

theorem local_ring_ne_zero_lem_3 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (y : aux_sym_8634 v) :
    (IsLocalRing.residue (aux_sym_8634 v) y = 0 → v.aux_sym_10637 (y : K) 1) ∧ (IsLocalRing.residue (aux_sym_8634 v) y ≠ 0 → ¬ v.aux_sym_10637 (y : K) 1) := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  rw [v.aux_iff_lem_631]
  constructor
  · intro h0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      aux_iff_lem_2067] at h0
    exact lt_of_le_of_ne hy1 h0
  · intro h0
    rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
      aux_iff_lem_2067] at h0
    rw [h0]; exact lt_irrefl _

theorem local_ring_eval_eq_of_poly_lem {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (q : Polynomial (aux_sym_8634 v))
    (x₀ : aux_sym_8634 v) : (q.map (SubringClass.subtype (aux_sym_8634 v))).eval (x₀ : K) = ((q.eval x₀ : aux_sym_8634 v) : K) ∧
      IsLocalRing.residue (aux_sym_8634 v) (q.eval x₀) =
        (q.map (IsLocalRing.residue (aux_sym_8634 v))).eval (IsLocalRing.residue (aux_sym_8634 v) x₀) := by
  constructor
  · have := Polynomial.eval₂_hom (p := q) (SubringClass.subtype (aux_sym_8634 v)) x₀
    rw [Polynomial.eval_map]; exact this
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom]

theorem aux_lem_22197 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} {v : aux_sym_9762 k K}
    {v₀ : aux_sym_9762 k (adjoin k (Set.range s))} (h : algHomDef_30 (adjoin k (Set.range s)).val v v₀ e) (a : adjoin k (Set.range s))
    (ha : v₀.aux_sym_10637 a 0) : v.aux_sym_10637 (a : K) 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hK : (a : K) ≠ 0 := by simpa using ha0
    rw [v.aux_iff_lem_29 hK]; rw [v₀.aux_iff_lem_29 ha0] at ha
    have h2 : v.aux_sym_61 (a : K) = e * v₀.aux_sym_61 a := h.2 a
    rw [h2]; exact mul_nonneg (Nat.cast_nonneg e) ha

theorem mvpoly_poly_eq_of_finrank_lem {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : aux_sym_9762 k K} (aux_sym_6589 : auxDef_10997 s v)
    {v₀ : aux_sym_9762 k (adjoin k (Set.range s))} (h : algHomDef_30 (adjoin k (Set.range s)).val v v₀ e) (x : K) (hx : v.aux_sym_10637 x 0) :
    ∃ f : Polynomial K, (∀ i, ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ f.coeff i = aeval s P / aeval s Q) ∧
      v.aux_sym_10637 (f.eval x) 1 ∧ ¬ v.aux_sym_10637 (f.derivative.eval x) 1 := by
  obtain ⟨ψ, hψ, hpos, hle⟩ := finrank_alg_hom_le_of_prime_lem hp h
  have : FiniteDimensional ψ.fieldRange (AuxNs451 v) := Module.finite_of_finrank_pos hpos
  have : Algebra.IsSeparable ψ.fieldRange (AuxNs451 v) := of_finrank_prime_lem fun p hpr hp0 => by
    have hk : (p : k) = 0 := (map_eq_zero_iff (algebraMap k ψ.fieldRange) (algebraMap k ψ.fieldRange).injective).1
      (by rw [map_natCast]; exact hp0)
    have h1 := hp p hpr hk
    have h2 : aux_sym_332 ψ ≤ e * aux_sym_332 ψ := Nat.le_mul_of_pos_left _ h.1
    exact lt_of_le_of_lt (le_trans h2 hle) h1
  have hx' : x ∈ aux_sym_8634 v := (aux_iff_lem_1480 v).1 hx
  let x₀ : aux_sym_8634 v := ⟨x, hx'⟩
  have h_step_17997 : (minpoly ψ.fieldRange (IsLocalRing.residue (aux_sym_8634 v) x₀)).Separable :=
    Algebra.IsSeparable.isSeparable _ _
  have hρ : ∀ z : aux_sym_8634 v₀, ((z : adjoin k (Set.range s)) : K) ∈ aux_sym_8634 v := fun z =>
    (aux_iff_lem_1480 v).1 (aux_lem_22197 h _ ((aux_iff_lem_1480 v₀).2 z.2))
  let g : aux_sym_8634 v₀ →+* K := (algebraMap (adjoin k (Set.range s)) K).comp (SubringClass.subtype (aux_sym_8634 v₀))
  let ρ : aux_sym_8634 v₀ →+* aux_sym_8634 v := g.codRestrict (aux_sym_8634 v) hρ
  let τ : aux_sym_8634 v₀ →+* AuxNs451 v := ψ.toRingHom.comp (IsLocalRing.residue (aux_sym_8634 v₀))
  have hτ : (IsLocalRing.residue (aux_sym_8634 v)).comp ρ = τ := by
    ext z
    simp only [RingHom.comp_apply]
    rw [← local_ring_eq_lem_4]
    have h3 := local_ring_eq_lem_4 v₀ z
    change aux_sym_27 v ((z : adjoin k (Set.range s)) : K) = ψ (IsLocalRing.residue (aux_sym_8634 v₀) z)
    rw [← h3]; exact (hψ _).symm
  have hlift : (minpoly ψ.fieldRange (IsLocalRing.residue (aux_sym_8634 v) x₀)).map (algebraMap ψ.fieldRange (AuxNs451 v)) ∈
      Polynomial.lifts τ := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro i
    rw [Polynomial.coeff_map]
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 ((minpoly ψ.fieldRange (IsLocalRing.residue (aux_sym_8634 v) x₀)).coeff i).2
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, hy⟩
  obtain ⟨f₀, hf₀⟩ := (Polynomial.mem_lifts _).1 hlift
  refine ⟨(f₀.map ρ).map (SubringClass.subtype (aux_sym_8634 v)), ?_, ?_, ?_⟩
  · intro i
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨P, Q, hQ, hPQ⟩ := mvpoly_aeval_eq_lem_27 hs aux_sym_6589 h
      (g := (((f₀.coeff i : aux_sym_8634 v₀) : adjoin k (Set.range s)) : K)) (SetLike.coe_mem _)
      ((aux_iff_lem_1480 v).2 (hρ _))
    exact ⟨P, Q, hQ, hPQ⟩
  · obtain ⟨h1, h2⟩ := local_ring_eval_eq_of_poly_lem v (f₀.map ρ) x₀
    have h_step_48525 : ((f₀.map ρ).map (SubringClass.subtype (aux_sym_8634 v))).eval x = _ := h1
    rw [h_step_48525]
    apply (local_ring_ne_zero_lem_3 v _).1
    rw [h2, Polynomial.map_map, hτ, hf₀, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval _ _
  · rw [Polynomial.derivative_map]
    obtain ⟨h1, h2⟩ := local_ring_eval_eq_of_poly_lem v (f₀.map ρ).derivative x₀
    have h_step_48525 : ((f₀.map ρ).derivative.map (SubringClass.subtype (aux_sym_8634 v))).eval x = _ := h1
    rw [h_step_48525]
    apply (local_ring_ne_zero_lem_3 v _).2
    rw [h2, ← Polynomial.derivative_map, Polynomial.map_map, hτ, hf₀, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact h_step_17997.aeval_derivative_ne_zero (minpoly.aeval _ _)

theorem eval_sum_eq_of_derivation_lem {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = f.derivative.eval x * D x + f.sum (fun i a => D a * x ^ i) := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval]
  simp only [Polynomial.sum_def, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem aux_ne_zero_lem_850 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) {b : K} {e : ℕ} (h0 : b ≠ 0)
    (h_step_26621 : v.aux_sym_61 b = e) : b / v.aux_sym_4795 ^ e ≠ 0 ∧ v.aux_sym_61 (b / v.aux_sym_4795 ^ e) = 0 ∧ v.aux_sym_10637 (b / v.aux_sym_4795 ^ e) 0 ∧
      v.val (b / v.aux_sym_4795 ^ e) = 1 ∧ b = v.aux_sym_4795 ^ e * (b / v.aux_sym_4795 ^ e) := by
  have hu := v.aux_ne_zero_lem_451
  have hw : b / v.aux_sym_4795 ^ e ≠ 0 := div_ne_zero h0 (pow_ne_zero _ hu)
  have ho : v.aux_sym_61 (b / v.aux_sym_4795 ^ e) = 0 := by
    rw [v.aux_eq_lem_10546 h0 (pow_ne_zero _ hu), v.aux_lem_108, aux_sym_9762.aux_eq_lem_12366, h_step_26621]; ring
  refine ⟨hw, ho, (v.aux_iff_lem_29 hw).2 ho.ge, ?_, ?_⟩
  · rw [v.aux_lem_611 hw, ho]; rfl
  · field_simp

theorem eq_of_derivation_lem_230 {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (π w : K) (e : ℕ) :
    D (π ^ e * w) = π ^ e * D w + (e : K) * w * π ^ (e - 1) * D π := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem of_derivation_lem_135 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (D : Derivation k K K)
    (hD : ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D g) 0) {b : K} {e : ℕ} (he : 0 < e) (h0 : b ≠ 0) (h_step_26621 : v.aux_sym_61 b = e) :
    v.aux_sym_10637 (D b) ((e : ℤ) - 1) := by
  obtain ⟨hw, -, hw0, -, hb⟩ := aux_ne_zero_lem_850 v h0 h_step_26621
  rw [hb, eq_of_derivation_lem_230]
  have aux_sym_5293 : v.aux_sym_10637 v.aux_sym_4795 0 := (v.aux_iff_lem_29 v.aux_ne_zero_lem_451).2 (by simp)
  have h_step_13317 : v.aux_sym_10637 v.aux_sym_4795 1 := (v.aux_iff_lem_29 v.aux_ne_zero_lem_451).2 (by simp)
  refine aux_sym_9762.aux_sym_10637.add ?_ ?_
  · have := (h_step_13317.pow e).mul (hD _ hw0)
    exact this.mono (by push_cast; omega)
  · have h1 : v.aux_sym_10637 ((e : K) * (b / v.aux_sym_4795 ^ e)) 0 := by
      have := (v.aux_sym_1816 (e : k)).mul hw0
      simpa using this
    have h2 := (h1.mul (h_step_13317.pow (e - 1))).mul (hD _ aux_sym_5293)
    exact h2.mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)

theorem le_of_derivation_lem_29 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (D : Derivation k K K) {b : K} {e : ℕ}
    (he : 0 < e) (h_step_44514 : (e : k) ≠ 0) (h0 : b ≠ 0) (h_step_26621 : v.aux_sym_61 b = e) (h_step_46571 : v.aux_sym_10637 (D b) ((e : ℤ) - 1)) :
    ∀ c : ℕ, 1 ≤ c → (∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D g) (-c)) → v.aux_sym_10637 (D v.aux_sym_4795) (1 - c) := by
  intro c hc hb
  obtain ⟨hw, hwo, hw0, -, hbe⟩ := aux_ne_zero_lem_850 v h0 h_step_26621
  set w := b / v.aux_sym_4795 ^ e
  have h_step_13317 : v.aux_sym_10637 v.aux_sym_4795 1 := (v.aux_iff_lem_29 v.aux_ne_zero_lem_451).2 (by simp)
  have key : (e : K) * w * v.aux_sym_4795 ^ (e - 1) * D v.aux_sym_4795 = D b - v.aux_sym_4795 ^ e * D w := by
    conv_rhs => rw [hbe, eq_of_derivation_lem_230]
    ring
  have aux_sym_1561 : v.aux_sym_10637 ((e : K) * w * v.aux_sym_4795 ^ (e - 1) * D v.aux_sym_4795) (((e : ℤ) - 1) + (1 - c)) := by
    rw [key]
    refine aux_sym_9762.aux_sym_10637.aux_sym_60 (h_step_46571.mono (by omega)) ?_
    have := (h_step_13317.pow e).mul (hb w hw0)
    exact this.mono (by push_cast; omega)
  have h_step_10424 : (e : K) = algebraMap k K (e : k) := by simp
  have h_step_23455 : (e : K) * w * v.aux_sym_4795 ^ (e - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hw) (pow_ne_zero _ v.aux_ne_zero_lem_451)
    rw [h_step_10424]; exact (map_ne_zero _).2 h_step_44514
  have hUo : v.aux_sym_61 ((e : K) * w * v.aux_sym_4795 ^ (e - 1)) = (e : ℤ) - 1 := by
    have hc0 : (e : K) ≠ 0 := by rw [h_step_10424]; exact (map_ne_zero _).2 h_step_44514
    rw [v.aux_lem_136 (mul_ne_zero hc0 hw) (pow_ne_zero _ v.aux_ne_zero_lem_451), v.aux_lem_136 hc0 hw, hwo, v.aux_lem_108,
      aux_sym_9762.aux_eq_lem_12366, h_step_10424, aux_sym_9762.alg_hom_eq_zero_lem_20]
    push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
  refine aux_sym_9762.aux_sym_10637.aux_lem_43 aux_sym_1561 ?_
  rw [v.aux_iff_lem_29 h_step_23455, hUo]; omega

theorem of_derivation_poly_lem_9 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (D : Derivation k K K) (π : K)
    (h_step_13317 : v.aux_sym_61 π = 1)
    (hS : ∀ x, v.aux_sym_10637 x 0 → ∃ f : Polynomial K, (∀ i, v.aux_sym_10637 (f.coeff i) 0 ∧ v.aux_sym_10637 (D (f.coeff i)) 0) ∧ v.aux_sym_10637 (f.eval x) 1 ∧
      ¬ v.aux_sym_10637 (f.derivative.eval x) 1)
    (hπ : ∀ c : ℕ, 1 ≤ c → (∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D g) (-c)) → v.aux_sym_10637 (D π) (1 - c))
    (hfin : ∃ c : ℕ, ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D g) (-c)) : ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D g) 0 := by
  have aux_sym_5293 : π ≠ 0 := by
    intro h; rw [h, aux_sym_9762.aux_sym_210] at h_step_13317; exact absurd h_step_13317 (by decide)
  have step : ∀ c : ℕ, (∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D g) (-((c + 1 : ℕ) : ℤ))) → ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D g) (-c) := by
    intro c hb x hx
    obtain ⟨f, hf, hfx, hf'⟩ := hS x hx
    have h_step_21017 := hπ (c + 1) (by omega) hb
    set y := f.eval x / π
    have hy : v.aux_sym_10637 y 0 := by
      by_cases h : f.eval x = 0
      · simp [y, h]
      rw [v.aux_iff_lem_29 h] at hfx
      rw [v.aux_iff_lem_29 (div_ne_zero h aux_sym_5293), v.aux_eq_lem_10546 h aux_sym_5293, h_step_13317]; omega
    have hfy : f.eval x = π * y := by simp only [y]; field_simp
    have hsum : v.aux_sym_10637 (f.sum (fun i a => D a * x ^ i)) 0 := by
      rw [Polynomial.sum_def]
      refine aux_sym_9762.aux_sym_10637.aux_sym_39 fun i _ => ?_
      simpa using (hf i).2.mul (hx.pow i)
    have h_step_53961 : v.aux_sym_10637 π 1 := (v.aux_iff_lem_29 aux_sym_5293).2 h_step_13317.ge
    have h_step_40348 : v.aux_sym_10637 (D (f.eval x)) (-c) := by
      rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine aux_sym_9762.aux_sym_10637.add ?_ ?_
      · exact (h_step_53961.mul (hb y hy)).mono (by push_cast; omega)
      · exact (hy.mul h_step_21017).mono (by push_cast; omega)
    have h_step_7688 : v.aux_sym_10637 (f.derivative.eval x * D x) (0 + -c) := by
      have e1 : f.derivative.eval x * D x = D (f.eval x) - f.sum (fun i a => D a * x ^ i) := by
        rw [eval_sum_eq_of_derivation_lem]; ring
      rw [e1, zero_add]
      exact h_step_40348.aux_sym_60 (hsum.mono (by omega))
    exact aux_sym_9762.aux_sym_10637.aux_lem_43 h_step_7688 (by simpa using hf')
  obtain ⟨c, hc⟩ := hfin
  induction c with
  | zero => simpa using hc
  | succ c ih => exact ih (step c hc)

theorem matrix_det_eq_lem_27 {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (g : Fin n → K)
    (a : Fin n) : (M.updateCol a (M.mulVec g)).det = M.det * g a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec M (M.mulVec g)) a
  rw [Matrix.cramer_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rw [h]; simp

theorem matrix_det_eq_lem_110 {K : Type} [Field K] {n : ℕ} (a : Fin n) (x : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateCol a x).det = x a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec (1 : Matrix (Fin n) (Fin n) K) x) a
  rw [Matrix.cramer_apply, Matrix.adjugate_one, Matrix.one_mulVec] at h
  exact h

theorem det_of_matrix_lem_23 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (a : Fin n) (m : ℤ) (h1 : ∀ i j, j ≠ a → v.aux_sym_10637 (N i j) 0) (h2 : ∀ i, v.aux_sym_10637 (N i a) m) :
    v.aux_sym_10637 N.det m := by
  rw [Matrix.det_apply]
  refine aux_sym_9762.aux_sym_10637.aux_sym_39 fun σ _ => ?_
  have hp : v.aux_sym_10637 (∏ i, N (σ i) i) (∑ i, if i = a then m else 0) :=
    aux_sym_9762.aux_sym_10637.aux_decl_100 fun i _ => by
      by_cases h : i = a
      · subst h; simpa using h2 (σ i)
      · simpa [h] using h1 (σ i) i h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hp
  · simpa [h, Units.smul_def] using hp.aux_sym_191

theorem aeval_of_derivation_mvpoly_lem {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (D : Derivation k K K) {n : ℕ}
    (s : Fin n → K) (hs0 : ∀ j, v.aux_sym_10637 (s j) 0) (hD : ∀ j, v.aux_sym_10637 (D (s j)) 0) (P Q : MvPolynomial (Fin n) k)
    (hQ : v.val (aeval s Q) = 1) : v.aux_sym_10637 (aeval s P / aeval s Q) 0 ∧ v.aux_sym_10637 (D (aeval s P / aeval s Q)) 0 := by
  have h_step_17208 : aeval s Q ≠ 0 := by intro h; rw [h, map_zero] at hQ; exact zero_ne_one hQ
  have hinv : v.aux_sym_10637 (aeval s Q)⁻¹ 0 := by
    rw [aux_sym_9762.aux_iff_lem_68, map_inv₀, hQ, inv_one]
  have h_step_42762 : ∀ R : MvPolynomial (Fin n) k, v.aux_sym_10637 (D (aeval s R)) 0 := by
    intro R
    rw [mvpoly_aeval_eq_of_derivation_lem_20]
    exact aux_sym_9762.aux_sym_10637.aux_sym_39 fun j _ => by simpa using (aux_sym_9762.aux_sym_10637.aeval hs0 (pderiv j R)).mul (hD j)
  have hP := aux_sym_9762.aux_sym_10637.aeval hs0 P
  have hQ' := aux_sym_9762.aux_sym_10637.aeval hs0 Q
  refine ⟨by simpa [div_eq_mul_inv] using hP.mul hinv, ?_⟩
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine aux_sym_9762.aux_sym_10637.add ?_ ?_
  · have := hP.mul ((hinv.pow 2).mul (h_step_42762 Q))
    simpa using this.aux_sym_191
  · simpa using hinv.mul (h_step_42762 P)

theorem ne_zero_of_finrank_prime_lem_3 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : aux_sym_9762 k K} (aux_sym_6589 : auxDef_10997 s v)
    {v₀} (h : algHomDef_30 (adjoin k (Set.range s)).val v v₀ e) : (∀ D, AuxNs5301 v D → v.aux_sym_10637 (aux_sym_211 D s) (e - 1)) ∧
      ∃ D, AuxNs5301 v D ∧ aux_sym_211 D s ≠ 0 ∧ v.aux_sym_61 (aux_sym_211 D s) = e - 1 := by
  obtain ⟨β, a, h_step_45916, h_step_29365, hga⟩ := mvpoly_aeval_ne_zero_lem_32 hs aux_sym_6589 h
  have he : 0 < e := h.1
  have hs0 : ∀ j, v.aux_sym_10637 (s j) 0 := aux_sym_6589.1
  set g : Fin n → K := fun j => aeval s (pderiv j β) with hg
  have hg0 : ∀ j, v.aux_sym_10637 (g j) 0 := fun j => aux_sym_9762.aux_sym_10637.aeval hs0 _
  have h_step_48195 : v.val (g a) = 1 := hga
  have h_step_40718 : g a ≠ 0 := by intro h0; rw [h0, map_zero] at h_step_48195; exact zero_ne_one h_step_48195
  have h_step_1018 : v.aux_sym_61 (g a) = 0 := by
    have h1 := (v.aux_iff_lem_29 h_step_40718).1 (hg0 a)
    have h2 : ¬ v.aux_sym_10637 (g a) 1 := by rw [aux_sym_9762.aux_iff_lem_631, h_step_48195]; exact lt_irrefl _
    rw [v.aux_iff_lem_29 h_step_40718] at h2; omega
  have h_step_13317 : v.aux_sym_10637 v.aux_sym_4795 1 := (v.aux_iff_lem_29 v.aux_ne_zero_lem_451).2 (by simp)
  constructor
  · intro D hD
    have h_step_46571 : ∀ i, v.aux_sym_10637 (D i (aeval s β)) ((e : ℤ) - 1) := fun i =>
      of_derivation_lem_135 v (D i) (fun x hx => hD i x hx) he h_step_45916 h_step_29365
    set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D i (s j) with hM
    have hMg : M.mulVec g = fun i => D i (aeval s β) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, M, g, Matrix.of_apply, mvpoly_aeval_eq_of_derivation_lem_20, mul_comm]
    have aux_sym_1561 : v.aux_sym_10637 (M.updateCol a (M.mulVec g)).det ((e : ℤ) - 1) := by
      refine det_of_matrix_lem_23 v _ a _ (fun i j hj => ?_) (fun i => ?_)
      · rw [Matrix.updateCol_ne hj]; exact hD i _ (hs0 j)
      · rw [Matrix.updateCol_self, hMg]; exact h_step_46571 i
    rw [matrix_det_eq_lem_27] at aux_sym_1561
    show v.aux_sym_10637 M.det _
    refine aux_sym_9762.aux_sym_10637.aux_lem_43 (m := 0) (u := g a) ?_ ?_
    · rw [zero_add, mul_comm]; exact aux_sym_1561
    · rw [zero_add, v.aux_iff_lem_29 h_step_40718, h_step_1018]; omega
  · have : Algebra.IsSeparable (adjoin k (Set.range s)) K := of_finrank_prime_lem fun p hp' h0 =>
      hp p hp' ((algebraMap k (adjoin k (Set.range s))).injective (by rw [map_natCast, map_zero]; exact h0))
    obtain ⟨d, hd⟩ := derivation_eq_lem_25 hs
    have h_step_44514 := ne_zero_of_finrank_prime_lem_2 hp h
    have h_step_30961 : v.aux_sym_10637 (g a)⁻¹ 0 := by rw [aux_sym_9762.aux_iff_lem_68, map_inv₀, h_step_48195, inv_one]
    let x : Fin n → K := fun i => if i = a then v.aux_sym_4795 ^ (e - 1) * (g a)⁻¹ else -(g i * (g a)⁻¹)
    let D : Fin n → Derivation k K K := fun i =>
      if i = a then (v.aux_sym_4795 ^ (e - 1) * (g a)⁻¹) • d a else d i - (g i * (g a)⁻¹) • d a
    have hDs : ∀ i j, D i (s j) = (Matrix.updateCol (1 : Matrix (Fin n) (Fin n) K) a x) i j := by
      intro i j
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · subst hi; simp [D, x, hd]
        · simp [D, x, hd, hi]
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        by_cases hi : i = a
        · subst hi; simp [D, hd, Ne.symm hj]
        · simp [D, hd, hi, Ne.symm hj]
    have h_step_48063 : ∀ i j, v.aux_sym_10637 (D i (s j)) 0 := by
      intro i j
      rw [hDs]
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · simp only [x, hi, ite_true]
          exact ((h_step_13317.pow (e - 1)).mono (by positivity)).mul h_step_30961 |>.mono (by simp)
        · simp only [x, hi, ite_false]
          exact ((hg0 i).mul h_step_30961).aux_sym_191.mono (by simp)
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        split_ifs
        · exact v.aux_sym_6020
        · exact v.aux_sym_9741 0
    have h_step_44397 : ∀ b, d b (aeval s β) = g b := by
      intro b
      rw [mvpoly_aeval_eq_of_derivation_lem_20]
      simp [hd, g]
    have h_step_28697 : ∀ i, v.aux_sym_10637 (D i (aeval s β)) ((e : ℤ) - 1) := by
      intro i
      by_cases hi : i = a
      · subst hi
        have : D i (aeval s β) = v.aux_sym_4795 ^ (e - 1) := by
          simp only [D, ite_true, Derivation.smul_apply, h_step_44397, smul_eq_mul]
          field_simp
        rw [this]
        exact (h_step_13317.pow (e - 1)).mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)
      · have : D i (aeval s β) = 0 := by
          simp only [D, hi, ite_false, Derivation.sub_apply, Derivation.smul_apply, h_step_44397, smul_eq_mul]
          field_simp; ring
        rw [this]; exact v.aux_sym_9741 _
    have h_step_4656 : aux_sym_211 D s = v.aux_sym_4795 ^ (e - 1) * (g a)⁻¹ := by
      unfold aux_sym_211
      have : (Matrix.of fun i j => D i (s j)) = Matrix.updateCol 1 a x := by
        ext i j; exact hDs i j
      rw [this, matrix_det_eq_lem_110]; simp [x]
    refine ⟨D, fun i y hy => ?_, ?_, ?_⟩
    · refine of_derivation_poly_lem_9 v (D i) v.aux_sym_4795 v.aux_eq_lem_12366 (fun z hz => ?_)
        (le_of_derivation_lem_29 v (D i) he h_step_44514 h_step_45916 h_step_29365 (h_step_28697 i)) (exists_of_derivation_lem_2 hs aux_sym_6589 (D i) (h_step_48063 i)) y hy
      obtain ⟨f, h_step_36023, hfx, hf'⟩ := mvpoly_poly_eq_of_finrank_lem hs hp aux_sym_6589 h z hz
      refine ⟨f, fun l => ?_, hfx, hf'⟩
      obtain ⟨P, Q, hQ, hc⟩ := h_step_36023 l
      rw [hc]
      exact aeval_of_derivation_mvpoly_lem v (D i) s hs0 (h_step_48063 i) P Q hQ
    · rw [h_step_4656]; exact mul_ne_zero (pow_ne_zero _ v.aux_ne_zero_lem_451) (inv_ne_zero h_step_40718)
    · rw [h_step_4656, v.aux_lem_136 (pow_ne_zero _ v.aux_ne_zero_lem_451) (inv_ne_zero h_step_40718), v.aux_lem_108, aux_sym_9762.aux_eq_lem_12366, aux_sym_9762.aux_eq_lem_15486,
        h_step_1018]
      push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
def AuxNs3782 (S : AuxStruct217 k) (δ J : S.R) : Prop := δ ∉ S.I ∧ J ∉ S.I ∧ ∃ (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
  (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R), J = N.det ∧ (∀ s, g s ∈ S.I) ∧ ∀ b i,
    δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i - ∑ s, c b s * pderiv i (g s) ∈ S.I
theorem mvpoly_alg_hom_eq_zero_lem_3 {k : Type} [Field k] {n M : ℕ} (c : MvPolynomial (Fin n) k) (j' : Fin M) :
    pderiv (Sum.inr j') ((rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, rename_X, pderiv_X]
    simp [Pi.single_apply]

theorem mvpoly_poly_eq_lem_28 {k : Type} [Field k] {n M : ℕ} (χ : Polynomial (MvPolynomial (Fin n) k)) (j j' : Fin M) :
    pderiv (Sum.inr j') (χ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom
      (X (Sum.inr j))) = if j = j' then (Polynomial.derivative χ).eval₂
        (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom (X (Sum.inr j)) else 0 := by
  induction χ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
    split_ifs <;> simp
  | monomial m c =>
    rw [Polynomial.eval₂_monomial, Derivation.leibniz]
    have h0 := mvpoly_alg_hom_eq_zero_lem_3 (M := M) c j'
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0 ⊢
    rw [h0, smul_zero, add_zero, Derivation.leibniz_pow, pderiv_X, Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial]
    split_ifs with h
    · subst h
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one, RingHom.coe_coe, map_mul, map_natCast]
      ring
    · simp [Pi.single_apply, Ne.symm h]

theorem mvpoly_poly_mem_lem_15 {k : Type} [Field k] [CharZero k] (S : AuxStruct217 k) (j : Fin S.M) :
    ∃ χ : Polynomial (MvPolynomial (Fin S.n) k),
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I ∧
      (Polynomial.derivative χ).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (X (Sum.inr j)) ∉ S.I := by
  classical
  have hex : ∃ m : ℕ, ∃ χ : Polynomial (MvPolynomial (Fin S.n) k), χ ≠ 0 ∧ χ.natDegree = m ∧
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I := by
    obtain ⟨χ, hm, h⟩ := S.integral j
    exact ⟨_, χ, hm.ne_zero, rfl, h⟩
  obtain ⟨χ, aux_sym_8036, aux_sym_8921, hmem⟩ := Nat.find_spec hex
  refine ⟨χ, hmem, fun hd => ?_⟩
  by_cases h0 : χ.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hmem
    have hc := S.indep _ hmem
    apply aux_sym_8036
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  · have h_step_55943 : Polynomial.derivative χ ≠ 0 := by
      intro h
      exact h0 (Polynomial.derivative_eq_zero.mp h)
    have hlt := Polynomial.natDegree_derivative_lt h0
    have aux_sym_2099 := Nat.find_min' hex ⟨_, h_step_55943, rfl, hd⟩
    omega

theorem mvpoly_aeval_eq_of_derivation_lem_16 {κ σ K : Type} [CommRing κ] [Fintype σ] [CommRing K] [Algebra κ K]
    (D : Derivation κ K K) (y : σ → K) (P : MvPolynomial σ κ) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, pderiv_X, Pi.single_apply]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      map_one, map_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp [pderiv_X]
      · intro b _ hb
        simp [pderiv_X, Pi.single_apply, Ne.symm hb]
      · simp
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem poly_aeval_eq_of_derivation_lem {κ K : Type} [CommRing κ] [Field K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) (x : K) (p : Polynomial T) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a =>
    have ha : D (algebraMap T K a) = 0 := hT _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

theorem eq_zero_of_derivation_subring_lem {κ K : Type} [CommRing κ] [Field K] [CharZero K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) {x : K} (hx : IsIntegral T x) : D x = 0 := by
  have : CharZero T := ⟨fun a b h => by
    have := congrArg (fun z : T => (z : K)) h
    simpa using this⟩
  have hex : ∃ m : ℕ, ∃ p : Polynomial T, p ≠ 0 ∧ p.natDegree = m ∧ Polynomial.aeval x p = 0 := by
    obtain ⟨p, hm, hp⟩ := hx
    exact ⟨_, p, hm.ne_zero, rfl, hp⟩
  classical
  obtain ⟨p, hp0, hpd, hpx⟩ := Nat.find_spec hex
  by_contra hD
  have h1 := poly_aeval_eq_of_derivation_lem D T hT x p
  rw [hpx, map_zero] at h1
  have h2 : Polynomial.aeval x (Polynomial.derivative p) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hD
  have aux_sym_8921 : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hpx hp0
    simp only [Polynomial.aeval_C, Polynomial.algebraMap_apply] at hpx
    have : p.coeff 0 = 0 := by
      have : ((p.coeff 0 : T) : K) = 0 := hpx
      exact_mod_cast this
    exact hp0 (by rw [this, map_zero])
  have aux_sym_6653 : Polynomial.derivative p ≠ 0 := by
    intro h
    exact aux_sym_8921 (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative p).natDegree < p.natDegree := Polynomial.natDegree_derivative_lt aux_sym_8921
  have := Nat.find_min' hex ⟨_, aux_sym_6653, rfl, h2⟩
  omega

theorem alg_hom_subring_lem_2 {k : Type} [Field k] (S : AuxStruct217 k) {K : Type} [Field K] [Algebra k K] (y : S.ι → K)
    (hy : S.aux_sym_7508 y) (a : Fin S.n) : IsIntegral (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) (y (.inl a)) := by
  by_contra aux_sym_8036
  have hmem : y (.inl a) ∉ (integralClosure (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) K).toSubring := fun h => aux_sym_8036 h
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at hmem
  push Not at hmem
  obtain ⟨⟨O, hs⟩, hO⟩ := hmem
  have h_step_54029 : Over k O := fun c => hs (Or.inr ⟨c, rfl⟩)
  have hp := S.pole K y O h_step_54029 hy
  have hL : aux_sym_9734 O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (hs (Or.inl ⟨i, rfl⟩))
  have h1 : 1 < O.valuation (y (.inl a)) := by
    rw [← not_le, O.valuation_le_one_iff]; exact hO
  have h2 : O.valuation (y (.inl a)) ≤ aux_sym_9734 O (fun i => y (.inl i)) :=
    Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ a)
  have h3 : 1 < max 1 (aux_sym_9734 O (fun i => y (.inl i))) := lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_max_right _ _)
  have h4 : 1 < max 1 (aux_sym_9734 O (fun i => y (.inl i))) ^ S.d := one_lt_pow₀ h3 (by have := S.two_le; omega)
  rw [← hp, max_eq_left hL] at h4
  exact lt_irrefl _ h4

theorem derivation_mvpoly_eq_lem {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) k) K] [IsScalarTower k (MvPolynomial (Fin n) k) K]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) k) K] (a : Fin n) :
    ∃ D : Derivation k K K, ∀ b, D (algebraMap (MvPolynomial (Fin n) k) K (X b)) = if b = a then 1 else 0 := by
  let d : Derivation k (MvPolynomial (Fin n) k) K := MvPolynomial.mkDerivation k (fun b => if b = a then (1 : K) else 0)
  let L : Ω[K⁄k] →ₗ[K] K := (d.liftKaehlerDifferential.liftBaseChange K).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) K).symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D k K), fun b => ?_⟩
  show L (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D, d, MvPolynomial.mkDerivation_X]

theorem of_alg_hom_lem_164 {P A K : Type} [CommRing P] [IsDomain P] [CommRing A] [IsDomain A] [Field K]
    [Algebra P A] [Algebra A K] [IsFractionRing A K] [Algebra P K] [IsScalarTower P A K] [Algebra.IsIntegral P A]
    [CharZero K] (hinj : Function.Injective (algebraMap P A)) : Algebra.FormallyEtale P K := by
  have h_step_21209 : Function.Injective (algebraMap P K) := by
    rw [IsScalarTower.algebraMap_eq P A K]
    exact (IsFractionRing.injective A K).comp hinj
  haveI : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).mpr h_step_21209
  letI := FractionRing.liftAlgebra P K
  haveI := FractionRing.isScalarTower_liftAlgebra P K
  haveI : Algebra.IsAlgebraic (FractionRing P) K := isAlgebraic_of_isFractionRing P A (FractionRing P) K
  haveI : CharZero (FractionRing P) := (algebraMap (FractionRing P) K).charZero
  haveI : Algebra.IsSeparable (FractionRing P) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (FractionRing P) K := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale P (FractionRing P) := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  exact Algebra.FormallyEtale.comp P (FractionRing P) K

theorem derivation_eq_of_mvpoly_ideal_lem_2 {k : Type} [Field k] [CharZero k] (S : AuxStruct217 k)
    [Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)]
    (hρ : ∀ p, algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) p = Ideal.Quotient.mk S.I (rename Sum.inl p)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.AuxStruct27 y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  have : S.I.IsPrime := S.prime
  letI : SMul (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := Algebra.toSMul
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => algebraMap (S.R ⧸ S.I) _ (Ideal.Quotient.mk S.I (X i))
  have aux_sym_398 : ∀ Q : S.R, aeval y Q = algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I Q) := by
    intro Q
    have h1 : (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
        (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
      ext i; simp [y]
    rw [h1]; rfl
  have hmem : ∀ Q : S.R, aeval y Q = 0 ↔ Q ∈ S.I := by
    intro Q
    rw [aux_sym_398, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨FractionRing (S.R ⧸ S.I), inferInstance, inferInstance, y, ?_, ?_⟩
  · ext Q
    simp only [AuxStruct217.AuxStruct27, aux_sym_407, RingHom.mem_ker]
    exact hmem Q
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hρ, Ideal.Quotient.eq_zero_iff_mem] at hp
    exact S.indep p hp
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [hρ, MvPolynomial.algebraMap_eq, rename_C]; rfl)
  letI : Algebra (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    ((algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp
      (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I))).toAlgebra
  letI : SMul (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) := Algebra.toSMul
  haveI : IsScalarTower (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change _ = algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (algebraMap k _ c))
      rw [← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I),
        ← IsScalarTower.algebraMap_apply k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))])
  haveI : Algebra.IsIntegral (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := by
    constructor
    intro q
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk S.I (C c) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (C c) := by
        rw [hρ, rename_C]
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with b | j
      · have : Ideal.Quotient.mk S.I (X (Sum.inl b)) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b) := by
          rw [hρ, rename_X]
        rw [this]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := S.integral j
        refine ⟨χ, hm, ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem] at hχ
        rw [← hχ, Polynomial.hom_eval₂]
        congr 1
        ext p <;> simp only [RingHom.comp_apply, hρ] <;> rfl
  haveI : CharZero (FractionRing (S.R ⧸ S.I)) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing (S.R ⧸ S.I))).injective
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    of_alg_hom_lem_164 hinj
  intro a
  obtain ⟨D, hD⟩ := derivation_mvpoly_eq_lem (K := FractionRing (S.R ⧸ S.I)) (k := k) a
  refine ⟨D, fun b => ?_⟩
  rw [← hD b]
  change _ = D (algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b)))
  rw [hρ, rename_X]

theorem derivation_eq_lem_31 {k : Type} [Field k] [CharZero k] (S : AuxStruct217 k) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.AuxStruct27 y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  letI : Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) :=
    ((Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)).toRingHom.toAlgebra
  exact derivation_eq_of_mvpoly_ideal_lem_2 S (fun _ => rfl)

theorem matrix_det_ne_zero_of_derivation_lem_5 {k : Type} [Field k] (S : AuxStruct217 k) {K : Type} [Field K] [CharZero K] [Algebra k K]
    (y : S.ι → K) (hy : S.aux_sym_7508 y) (D : Fin S.n → Derivation k K K)
    (hD : ∀ a b, D a (y (.inl b)) = if b = a then 1 else 0) :
    (Matrix.of fun a b => D a (aeval y (S.F (.inl b)))).det ≠ 0 := by
  intro h0
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  let D' : Derivation k K K := ∑ a, v a • D a
  have hD' : ∀ x, D' x = ∑ a, v a * D a x := by
    intro x
    simp only [D', _root_.sum_apply, Derivation.smul_apply, smul_eq_mul]
  have hz : ∀ b, D' (aeval y (S.F (.inl b))) = 0 := by
    intro b
    have := congrFun aux_sym_6589 b
    rw [hD']
    simpa [Matrix.vecMul, dotProduct] using this
  have hT : ∀ x ∈ Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K)), D' x = 0 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩ | ⟨c, rfl⟩
      · exact hz b
      · exact D'.map_algebraMap c
    | zero => exact D'.map_zero
    | one => exact D'.map_one_eq_zero
    | add x z _ _ hx hz => rw [D'.map_add, hx, hz, add_zero]
    | neg x _ hx => rw [D'.map_neg, hx, neg_zero]
    | mul x z _ _ hx hz => rw [D'.leibniz, hx, hz, smul_zero, smul_zero, add_zero]
  apply aux_sym_10642
  funext a'
  have h1 := eq_zero_of_derivation_subring_lem D' _ hT (alg_hom_subring_lem_2 S y hy a')
  rw [hD'] at h1
  simpa [hD] using h1

theorem aeval_eq_of_derivation_mvpoly_lem_2 {k : Type} [Field k] (S : AuxStruct217 k) {K : Type} [Field K] [Algebra k K]
    (y : S.ι → K) (hy : S.aux_sym_7508 y) (D : Derivation k K K) (a : Fin S.n)
    (hD : ∀ b, D (y (.inl b)) = if b = a then 1 else 0) (δ : S.R) (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
    (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R) (hg : ∀ s, g s ∈ S.I)
    (h : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I) (b : Fin S.n) :
    aeval y (N a b) = aeval y δ * D (aeval y (S.F (.inl b))) := by
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => hy hP
  have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D (y i) = 0 := by
    intro s
    rw [← mvpoly_aeval_eq_of_derivation_lem_16, hz _ (hg s), D.map_zero]
  have hi : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
      aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
    intro i
    have := hz _ (h b i)
    simp only [map_sub, map_mul, map_sum] at this
    linear_combination this
  rw [mvpoly_aeval_eq_of_derivation_lem_16, Finset.mul_sum]
  have : ∑ i, aeval y δ * (aeval y (pderiv i (S.F (.inl b))) * D (y i)) =
      ∑ i, aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) * D (y i) +
        ∑ s, aeval y (c b s) * ∑ i, aeval y (pderiv i (g s)) * D (y i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun s i => aeval y (c b s) * (aeval y (pderiv i (g s)) * D (y i))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hi i, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [this]
  simp only [hgs, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    map_zero, zero_mul, hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem aux_exists_lem_362 [CharZero k] (S : AuxStruct217 k) : ∃ δ J, AuxNs3782 S δ J := by
  obtain ⟨K, _, _, y, hy, hD⟩ := derivation_eq_lem_31 S
  choose D hD using hD
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose χ h_step_20672 h_step_46616 using mvpoly_poly_mem_lem_15 S
  let g : Fin S.M → S.R := fun j =>
    (χ j).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j))
  let e : Fin S.M → S.R := fun j =>
    (Polynomial.derivative (χ j)).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (X (Sum.inr j))
  let δ : S.R := ∏ j, e j
  let c : Fin S.n → Fin S.M → S.R := fun b j =>
    (∏ j' ∈ Finset.univ.erase j, e j') * pderiv (Sum.inr j) (S.F (Sum.inl b))
  let N : Matrix (Fin S.n) (Fin S.n) S.R := Matrix.of fun a b =>
    δ * pderiv (Sum.inl a) (S.F (Sum.inl b)) - ∑ j, c b j * pderiv (Sum.inl a) (g j)
  have hprime := S.prime
  have hδ : δ ∉ S.I := by
    intro h
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact h_step_46616 j hj
  have hcong : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I := by
    intro b i
    rcases i with a | j'
    · simp only [Sum.elim_inl, N, Matrix.of_apply, sub_sub_cancel, sub_self]
      exact S.I.zero_mem
    · have hpd : ∀ j, pderiv (Sum.inr j') (g j) = if j = j' then e j else 0 :=
        fun j => mvpoly_poly_eq_lem_28 (χ j) j j'
      simp only [Sum.elim_inr, sub_zero, hpd, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have : δ = (∏ j'' ∈ Finset.univ.erase j', e j'') * e j' := (Finset.prod_erase_mul _ _ (Finset.mem_univ j')).symm
      have h0 : δ * pderiv (Sum.inr j') (S.F (Sum.inl b)) - c b j' * e j' = 0 := by
        simp only [c]; rw [this]; ring
      rw [h0]; exact S.I.zero_mem
  have h_step_13974 : ∀ s, g s ∈ S.I := h_step_20672
  refine ⟨δ, N.det, hδ, ?_, N, S.M, g, c, rfl, h_step_13974, hcong⟩
  have hyI : ∀ P, P ∈ S.I ↔ aeval y P = 0 := by
    intro P
    rw [← hy]
    rfl
  rw [hyI]
  have aux_sym_5060 : (aeval y : S.R →ₐ[k] K).toRingHom.mapMatrix N =
      aeval y δ • Matrix.of fun a b => D a (aeval y (S.F (.inl b))) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_eq_of_derivation_mvpoly_lem_2 S y (le_of_eq hy.symm) (D a) a (hD a) δ N S.M g c h_step_13974 hcong b
  have aux_sym_6395 := RingHom.map_det (aeval y : S.R →ₐ[k] K).toRingHom N
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at aux_sym_6395
  rw [aux_sym_6395]
  simp only [AlgHom.toRingHom_eq_coe] at aux_sym_5060
  rw [aux_sym_5060, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ ?_) (matrix_det_ne_zero_of_derivation_lem_5 S y (le_of_eq hy.symm) D hD)
  exact fun h => hδ ((hyI δ).mpr h)
def aux_sym_9917 (O : ValuationSubring Ω) (E : Set Ω) (β : Ω) : Prop := β ∈ E ∧ β ≠ 0 ∧ O.valuation β < 1 ∧
  ∀ a ∈ E, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation β ^ n
variable {S : AuxStruct217 k} {δ J : S.R} {y y' : S.ι → Ω} {O : ValuationSubring Ω} {D D' : Ideal S.R}
theorem aux_iff_lem_320 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, not_le, A.valuation.one_lt_val_iff (inv_ne_zero hx), inv_inv]

theorem comap_iff_of_ring_hom_lem_12 {K L : Type} [Field K] [Field L] (f : K →+* L) (A : ValuationSubring L) (x : K) :
    (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [aux_iff_lem_320, aux_iff_lem_320, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem aux_eq_lem_12439 {K : Type} [Field K] (A : ValuationSubring K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a / b ∈ A) (h2 : b / a ∈ A) : A.valuation a = A.valuation b := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀] at h1 h2
  have ha' : A.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : A.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  exact le_antisymm ((div_le_one₀ (zero_lt_iff.2 hb')).1 h1) ((div_le_one₀ (zero_lt_iff.2 ha')).1 h2)

theorem aux_eq_lem_9231 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (s : ι → Ω) :
    adjoin k (Set.range fun a => (⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ : adjoin k (Set.range s))) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨x, hx⟩ -
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact subset_adjoin _ _ ⟨a, rfl⟩
  | algebraMap c => exact _root_.algebraMap_mem _ c
  | add x y hx hy ihx ihy => exact add_mem ihx ihy
  | inv x hx ih => exact inv_mem ih
  | mul x y hx hy ihx ihy => exact mul_mem ihx ihy

theorem of_intermediate_field_lem_42 {k E : Type} [Field k] [Field E] [Algebra k E] (L : IntermediateField k E) (h : L = ⊤) :
    FiniteDimensional L E := by
  subst h
  exact Module.finite_of_finrank_eq_succ IntermediateField.finrank_top

open IntermediateField.algebraAdjoinAdjoin in
theorem aux_eq_lem_12865 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} (s : Fin n → Ω)
    (hs : AlgebraicIndependent k s) : Algebra.trdeg k (adjoin k (Set.range s)) = n := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range s)) k (Algebra.adjoin k (Set.range s))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range s)) (A := adjoin k (Set.range s)), add_zero] at h1
  rw [← h1, ← hs.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp
theorem mvpoly_ideal_lem_10 {k : Type} [Field k] (S : AuxStruct217 k) (D : Ideal S.R) (hD : D.IsPrime) (hI : S.I ≤ D) :
    Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸ RingHom.ker
      (aeval (fun a => Ideal.Quotient.mk D (X (Sum.inl a) : S.R)) : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) =
      Algebra.trdeg k (S.R ⧸ D) := by
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  set A := Algebra.adjoin k (Set.range f) with hA
  have e1 : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) = Algebra.trdeg k A :=
    ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq
  rw [e1]
  have : IsDomain (S.R ⧸ D) := Ideal.Quotient.isDomain D
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : FaithfulSMul A (S.R ⧸ D) := (faithfulSMul_iff_algebraMap_injective A _).mpr Subtype.val_injective
  let g : MvPolynomial (Fin S.n) k →+* A :=
    (aeval fun a => (⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A)).toRingHom
  have hg : (algebraMap A (S.R ⧸ D)).comp g =
      (Ideal.Quotient.mk D).comp (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [g]
      rfl
    · intro a
      simp [g, f]
  have hx : ∀ i : S.ι, IsIntegral A (Ideal.Quotient.mk D (X i : S.R)) := by
    rintro (a | j)
    · show IsIntegral A (algebraMap A (S.R ⧸ D) ⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
      exact isIntegral_algebraMap
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map g, hm.map g, ?_⟩
      rw [Polynomial.eval₂_map, hg, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hI hχ
  have : Algebra.IsIntegral A (S.R ⧸ D) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk D (C c : S.R) = algebraMap A (S.R ⧸ D) (algebraMap k A c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hx i)
  have h2 := trdeg_add_eq k A (A := S.R ⧸ D)
  rw [trdeg_eq_zero (R := A) (A := S.R ⧸ D), add_zero] at h2
  exact h2
theorem aux_exists_lem_73 (hy : S.AuxStruct27 y) (hD : S.AuxNs190 D) (hc : auxDef_1495 O y D) :
    ∃ β, aux_sym_9917 O (adjoin k (Set.range fun a => y (.inl a))) β := by
  set s : Fin S.n → Ω := fun a => y (.inl a) with hs
  set E := adjoin k (Set.range s) with hE
  set t : Fin S.n → E := fun a => ⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ with ht
  have : FiniteDimensional (adjoin k (Set.range t)) E := of_intermediate_field_lem_42 _ (aux_eq_lem_9231 s)
  set O' := O.comap (algebraMap E Ω) with h_step_27837
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  have aux_sym_5181 : ∀ P, P ∈ RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) ↔
      rename Sum.inl P ∈ D := by
    intro P
    have : (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) = (Ideal.Quotient.mkₐ k D).comp (rename Sum.inl) :=
      MvPolynomial.algHom_ext fun a => by simp [f]
    rw [RingHom.mem_ker, this, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hcoe : ∀ P : MvPolynomial (Fin S.n) k, algebraMap E Ω (aeval t P) = aeval s P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]; rfl
  have h_step_46732 : auxDef_1495 O' t (RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) := by
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hc.1 c
    · rw [ValuationSubring.mem_comap]
      exact hc.2.1 (.inl i)
    · rw [aux_sym_5181, hc.2.2, aeval_rename, comap_iff_of_ring_hom_lem_12, hcoe]
      exact Iff.rfl
  have hind : AlgebraicIndependent k s := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h1 : rename Sum.inl P ∈ aux_sym_407 k y := by
      rw [aux_sym_407, RingHom.mem_ker, aeval_rename]
      exact hP
    rw [hy] at h1
    exact S.indep P h1
  have aux_sym_6778 : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) + 1 = Algebra.trdeg k E := by
    rw [mvpoly_ideal_lem_10 S D hD.1 hD.2.1, hD.2.2, aux_eq_lem_12865 s hind]
  obtain ⟨v, aux_sym_6589, -⟩ := eq_of_mvpoly_ideal_lem_16 t O' _ h_step_46732 aux_sym_6778
  have hmem : ∀ x : E, x ∈ O' ↔ v.aux_sym_10637 x 0 := by
    intro x
    rw [← aux_sym_6589, aux_sym_9762.aux_iff_lem_68]
    exact Iff.rfl
  have hu : (v.aux_sym_4795 : E) ≠ 0 := v.aux_ne_zero_lem_451
  refine ⟨algebraMap E Ω v.aux_sym_4795, v.aux_sym_4795.2, (map_ne_zero _).2 hu, ?_, ?_⟩
  · rw [← comap_iff_of_ring_hom_lem_12 (algebraMap E Ω) O, aux_iff_lem_320]
    right
    rw [hmem, v.aux_iff_lem_29 (inv_ne_zero hu), aux_sym_9762.aux_eq_lem_15486, aux_sym_9762.aux_eq_lem_12366]
    norm_num
  · intro a ha ha0
    set a' : E := ⟨a, ha⟩
    have ha' : a' ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
    refine ⟨v.aux_sym_61 a', ?_⟩
    have hz : v.aux_sym_4795 ^ v.aux_sym_61 a' ≠ 0 := zpow_ne_zero _ hu
    have key : ∀ b c : E, b ≠ 0 → c ≠ 0 → v.aux_sym_61 b = v.aux_sym_61 c → algebraMap E Ω b / algebraMap E Ω c ∈ O := by
      intro b c hb hc' h
      rw [← map_div₀, ← ValuationSubring.mem_comap, hmem, v.aux_iff_lem_29 (div_ne_zero hb hc'), aux_sym_9762.aux_eq_lem_10546 _ hb hc', h,
        sub_self]
    have h_step_26621 : v.aux_sym_61 a' = v.aux_sym_61 (v.aux_sym_4795 ^ v.aux_sym_61 a') := by rw [aux_sym_9762.aux_eq_lem_11419, aux_sym_9762.aux_eq_lem_12366, mul_one]
    rw [← map_zpow₀, ← map_zpow₀ (algebraMap E Ω)]
    show O.valuation (algebraMap E Ω a') = _
    exact aux_eq_lem_12439 O ((map_ne_zero _).2 ha') ((map_ne_zero _).2 hz) (key _ _ ha' hz h_step_26621)
      (key _ _ hz ha' h_step_26621.symm)
theorem of_subalgebra_lem_14 {A B : Subalgebra k Ω} (h : A ≤ B) {x : Ω} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem aeval_mem_of_mvpoly_lem_37 {n : ℕ} (t : Fin n → Ω) (P : MvPolynomial (Fin n) k) :
    aeval t P ∈ Algebra.adjoin k (Set.range t) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

theorem aux_lt_lem_585 (S : AuxStruct217 k) (y : S.ι → Ω) (hy : S.AuxStruct27 y) :
    AlgebraicIndependent k (fun a => y (.inl a)) ∧
    (∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => y (.inl a))) (y i)) ∧
    0 < (adjoin k (Set.range fun a => y (.inl a))).relfinrank (S.aux_sym_4696 y) := by
  set t : Fin S.n → Ω := fun a => y (.inl a) with ht
  have aux_sym_5826 : (aeval y).comp (rename (Sum.inl : Fin S.n → S.ι)) = (aeval t : MvPolynomial (Fin S.n) k →ₐ[k] Ω) := by
    ext a; simp [ht]
  have hind : AlgebraicIndependent k t := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← hy]
    change aeval y (rename Sum.inl P) = 0
    rw [← AlgHom.comp_apply, aux_sym_5826]
    exact hP
  have hint : ∀ i, IsIntegral (Algebra.adjoin k (Set.range t)) (y i) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := Algebra.adjoin k (Set.range t)) (A := Ω)
        (x := (⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin k (Set.range t)))
    · obtain ⟨χ, hχ, h_step_15566⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range t) :=
        (aeval t).codRestrict _ (aeval_mem_of_mvpoly_lem_37 t)
      refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := by
        rw [← hy] at h_step_15566
        exact h_step_15566
      have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom
        (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j))
      have e : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ.toRingHom =
          (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom.comp
            (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom := by
        refine RingHom.ext fun P => ?_
        change aeval t P = aeval y (rename Sum.inl P)
        rw [← AlgHom.comp_apply, aux_sym_5826]
      rw [e]
      have h2 : (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j)) = y (Sum.inr j) := by simp
      rw [← h2, ← h1]
      exact h0
  refine ⟨hind, hint, ?_⟩
  have hle : adjoin k (Set.range t) ≤ S.aux_sym_4696 y :=
    adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨Sum.inl a, rfl⟩)
  rw [relfinrank_eq_finrank_of_le hle]
  have hE : extendScalars hle = adjoin (adjoin k (Set.range t)) (Set.range y) := extendScalars_adjoin hle
  have hfd : FiniteDimensional (adjoin k (Set.range t)) (adjoin (adjoin k (Set.range t)) (Set.range y)) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact of_subalgebra_lem_14 (algebra_adjoin_le_adjoin k _) (hint i)
  have : FiniteDimensional (adjoin k (Set.range t)) (extendScalars hle) := by rw [hE]; exact hfd
  exact Module.finrank_pos

theorem derivation_ne_zero_of_finrank_prime_lem {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) (v : aux_sym_9762 k K)
    (aux_sym_6589 : auxDef_10997 s v) (β : K) (hβ : β ∈ adjoin k (Set.range s)) (h_step_45916 : β ≠ 0) (h_step_10953 : v.val β < 1)
    (hgen : ∀ a ∈ adjoin k (Set.range s), a ≠ 0 → ∃ m : ℤ, v.val a = v.val β ^ m) :
    (∀ D : Fin n → Derivation k K K, AuxNs5301 v D → v.aux_sym_10637 (aux_sym_211 D s) (v.aux_sym_61 β - 1)) ∧
      ∃ D : Fin n → Derivation k K K, AuxNs5301 v D ∧ aux_sym_211 D s ≠ 0 ∧ v.aux_sym_61 (aux_sym_211 D s) = v.aux_sym_61 β - 1 := by
  set E := adjoin k (Set.range s) with hE
  have hrk : 0 < aux_sym_332 E.val := by
    unfold aux_sym_332
    rw [IntermediateField.fieldRange_val]
    exact Module.finrank_pos
  obtain ⟨⟨v₀, e⟩, hL, -⟩ := aux_lem_6134 E.val hrk v
  have hft := ne_zero_of_finrank_prime_lem_3 hs hp aux_sym_6589 hL
  have he : 0 < e := hL.1
  have h_step_26621 : v.aux_sym_61 β = e := by
    set a : E := v₀.aux_sym_4795
    have ha0 : (a : K) ≠ 0 := fun h0 => v₀.aux_ne_zero_lem_451 (Subtype.ext h0)
    obtain ⟨m, hm⟩ := hgen (a : K) a.2 ha0
    have h1 : v.aux_sym_61 (a : K) = m * v.aux_sym_61 β := by
      rw [aux_sym_9762.aux_sym_61, hm, WithZero.log_zpow, aux_sym_9762.aux_sym_61, smul_eq_mul]
      ring
    have h2 : v.aux_sym_61 (a : K) = e * v₀.aux_sym_61 a := hL.2 a
    rw [aux_sym_9762.aux_eq_lem_12366, mul_one] at h2
    set b : E := ⟨β, hβ⟩
    have h3 : v.aux_sym_61 β = e * v₀.aux_sym_61 b := hL.2 b
    have h4 : 1 ≤ v.aux_sym_61 β := by
      have := (v.aux_iff_lem_631 (u := β)).2 h_step_10953
      exact (v.aux_iff_lem_29 h_step_45916).1 this
    have aux_sym_7719 : (0 : ℤ) < e := by exact_mod_cast he
    have h5 : 1 ≤ v₀.aux_sym_61 b := by
      by_contra hc
      push Not at hc
      have : (e : ℤ) * v₀.aux_sym_61 b ≤ 0 := by nlinarith
      omega
    have aux_sym_10106 : (e : ℤ) * (m * v₀.aux_sym_61 b) = e * 1 := by
      linear_combination (-1 : ℤ) * h1 + h2 - m * h3
    have h7 : m * v₀.aux_sym_61 b = 1 := mul_left_cancel₀ (ne_of_gt aux_sym_7719) aux_sym_10106
    have h_step_21241 : v₀.aux_sym_61 b = 1 := Int.eq_one_of_mul_eq_one_left (by omega) h7
    rw [h3, h_step_21241, mul_one]
  rw [h_step_26621]
  exact hft

theorem local_ring_eq_lem_20 {K : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) {a : K} (h : a ∈ aux_sym_8634 v) :
    aux_sym_27 v a = IsLocalRing.residue (aux_sym_8634 v) ⟨a, h⟩ := by
  unfold aux_sym_27; rw [dite_cond_eq_true (eq_true h)]

theorem aeval_eq_of_mvpoly_lem_120 {K ι : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (x : ι → K)
    (hx : ∀ i, x i ∈ aux_sym_8634 v) (P : MvPolynomial ι k) :
    ∃ h : aeval x P ∈ aux_sym_8634 v, aux_sym_27 v (aeval x P) = aeval (fun i => aux_sym_27 v (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : aeval x (C c : MvPolynomial ι k) ∈ aux_sym_8634 v := by simpa using aux_sym_5914 v c
    refine ⟨h0, ?_⟩
    rw [local_ring_eq_lem_20 v h0]
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    have h3 : aeval x (p + q) ∈ aux_sym_8634 v := by rw [map_add]; exact add_mem h1 h2
    refine ⟨h3, ?_⟩
    rw [local_ring_eq_lem_20 v h3, map_add (aeval fun i => aux_sym_27 v (x i)), ← e1, ← e2,
      local_ring_eq_lem_20 v h1, local_ring_eq_lem_20 v h2, ← map_add]
    congr 1
    ext
    simp
  | mul_X p i hp =>
    obtain ⟨h1, e1⟩ := hp
    have h3 : aeval x (p * X i) ∈ aux_sym_8634 v := by rw [map_mul, aeval_X]; exact mul_mem h1 (hx i)
    refine ⟨h3, ?_⟩
    rw [local_ring_eq_lem_20 v h3, map_mul (aeval fun i => aux_sym_27 v (x i)), ← e1, aeval_X,
      local_ring_eq_lem_20 v h1, local_ring_eq_lem_20 v (hx i), ← map_mul]
    congr 1
    ext
    simp

theorem aux_eq_lem_13726 {L : Type} [Field L] [Algebra k L] (S T : Set L) (hST : S ⊆ adjoin k T)
    (hT : ∀ t ∈ T, IsAlgebraic (adjoin k S) t) : aux_sym_79 k S = aux_sym_79 k T := by
  have hAB : adjoin k S ≤ adjoin k T := adjoin_le_iff.2 hST
  have hle : adjoin k T ≤ (algebraicClosure (adjoin k S) L).restrictScalars k :=
    adjoin_le_iff.2 fun t ht => (mem_algebraicClosure_iff).2 (hT t ht)
  have halg : Algebra.IsAlgebraic (adjoin k S) (extendScalars hAB) :=
    ⟨fun x => (IntermediateField.isAlgebraic_iff).2 ((mem_algebraicClosure_iff).1 (hle x.2))⟩
  have : FaithfulSMul (adjoin k S) (extendScalars hAB) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have aux_sym_1264 := trdeg_add_eq k (adjoin k S) (A := extendScalars hAB)
  have h0 : Algebra.trdeg (adjoin k S) (extendScalars hAB) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at aux_sym_1264
  unfold aux_sym_79
  rw [aux_sym_1264]
  exact AlgEquiv.trdeg_eq
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

theorem aux_lem_31675 {K ι' : Type} [Field K] [Algebra k K] (v : aux_sym_9762 k K) (s : ι' → K)
    (hs0 : ∀ i, s i ∈ aux_sym_8634 v) (x : K) (hx0 : x ∈ aux_sym_8634 v) (hx : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    IsIntegral (adjoin k (Set.range fun i => aux_sym_27 v (s i))) (aux_sym_27 v x) := by
  set aux_sym_7579 := Algebra.adjoin k (Set.range s) with h_step_51769
  have h_step_12408 : ∀ c : aux_sym_7579, ∃ h : (c : K) ∈ aux_sym_8634 v, aux_sym_27 v c ∈ adjoin k (Set.range fun i => aux_sym_27 v (s i)) := by
    intro c
    have hc : (c : K) ∈ Algebra.adjoin k (Set.range s) := c.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨P, hP⟩ := hc
    change aeval s P = (c : K) at hP
    obtain ⟨h1, h2⟩ := aeval_eq_of_mvpoly_lem_120 v s hs0 P
    rw [hP] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  let j : aux_sym_7579 →+* aux_sym_8634 v :=
    { toFun := fun c => ⟨c, (h_step_12408 c).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : aux_sym_7579 →+* IsLocalRing.ResidueField (aux_sym_8634 v) := (IsLocalRing.residue (aux_sym_8634 v)).comp j
  have hφ : ∀ c, φ c ∈ adjoin k (Set.range fun i => aux_sym_27 v (s i)) := by
    intro c
    obtain ⟨h1, h2⟩ := h_step_12408 c
    rw [local_ring_eq_lem_20 v h1] at h2
    exact h2
  let ψ := φ.codRestrict (adjoin k (Set.range fun i => aux_sym_27 v (s i))) hφ
  obtain ⟨p, aux_sym_6094, hp⟩ := hx
  refine ⟨p.map ψ, aux_sym_6094.map ψ, ?_⟩
  have hj : (p.eval₂ j ⟨x, hx0⟩ : aux_sym_8634 v) = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ p j (aux_sym_8634 v).subtype ⟨x, hx0⟩
    have e : (aux_sym_8634 v).subtype.comp j = algebraMap aux_sym_7579 K := rfl
    rw [e] at this
    exact this.trans hp
  rw [Polynomial.eval₂_map, local_ring_eq_lem_20 v hx0]
  have e1 : (algebraMap (adjoin k (Set.range fun i => aux_sym_27 v (s i))) (AuxNs451 v)).comp ψ =
      (IsLocalRing.residue (aux_sym_8634 v)).comp j := rfl
  rw [e1, ← Polynomial.hom_eval₂, hj, map_zero]

theorem aux_lem_19763 {K ι ι' : Type} [Field K] [Algebra k K] [Fintype ι] [Fintype ι'] (y : ι → K)
    (s : ι' → K) (v : aux_sym_9762 k K) (aux_sym_6589 : auxDef_10997 y v) (hs : ∀ i, s i ∈ Algebra.adjoin k (Set.range y))
    (hy : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (y i)) : auxDef_10997 s v := by
  obtain ⟨hyv, aux_sym_6778⟩ := aux_sym_6589
  have aux_sym_4150 : ∀ g : K, v.aux_sym_10637 g 0 ↔ g ∈ aux_sym_8634 v := fun g =>
    (aux_sym_9762.aux_iff_lem_68 v).trans (Valuation.mem_valuationSubring_iff _ _).symm
  have hy0 : ∀ i, y i ∈ aux_sym_8634 v := fun i => (aux_sym_4150 _).1 (hyv i)
  have hsP : ∀ i, ∃ P : MvPolynomial ι k, aeval y P = s i := fun i => by
    have := hs i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hsP
  have hs0 : ∀ i, s i ∈ aux_sym_8634 v := fun i => by
    obtain ⟨h1, _⟩ := aeval_eq_of_mvpoly_lem_120 v y hy0 (P i)
    rwa [hP i] at h1
  have hsr : ∀ i, aux_sym_27 v (s i) = aeval (fun j => aux_sym_27 v (y j)) (P i) := fun i => by
    obtain ⟨_, h2⟩ := aeval_eq_of_mvpoly_lem_120 v y hy0 (P i)
    rwa [hP i] at h2
  refine ⟨fun i => (aux_sym_4150 _).2 (hs0 i), ?_⟩
  rw [← aux_sym_6778]
  congr 1
  apply aux_eq_lem_13726
  · rintro _ ⟨i, rfl⟩
    show aux_sym_27 v (s i) ∈ _
    rw [hsr i]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact (aux_lem_31675 v s hs0 (y i) (hy0 i) (hy i)).isAlgebraic

theorem mvpoly_aeval_eq_of_derivation_lem_3 {K σ : Type} [Field K] [Algebra k K] [Fintype σ] (y : σ → K)
    (D : Derivation k K K) (P : MvPolynomial σ k) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, map_add, map_mul, pderiv_X, aeval_X, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    · simp [Pi.single_apply]
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem aeval_eq_of_derivation_lem {K : Type} [Field K] [Algebra k K] (S : AuxStruct217 k) {δ J : S.R} (h : AuxNs3782 S δ J)
    (y : S.ι → K) (hy : S.AuxStruct27 y) (D : Fin S.n → Derivation k K K) :
    aeval y δ ^ S.n * aux_sym_211 D (fun b => S.aux_sym_387 y (.inl b)) = aux_sym_211 D (fun a => y (.inl a)) * aeval y J := by
  classical
  obtain ⟨-, -, N, r, g, c, h_step_20789, hg, hmem⟩ := h
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => by
    have h1 : P ∈ aux_sym_407 k y := by rw [hy]; exact hP
    exact (RingHom.mem_ker).1 h1
  have key : ∀ a b, aeval y δ * D a (S.aux_sym_387 y (.inl b)) =
      ∑ c', D a (y (.inl c')) * aeval y (N c' b) := by
    intro a b
    have hb : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
        aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
      intro i
      have e := hz _ (hmem b i)
      simp only [map_sub, map_mul, map_sum] at e
      rw [sub_sub, sub_eq_zero] at e
      rw [e]
    have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      intro s
      rw [← mvpoly_aeval_eq_of_derivation_lem_3, hz _ (hg s), map_zero]
    rw [AuxStruct217.aux_sym_387, mvpoly_aeval_eq_of_derivation_lem_3, Finset.mul_sum]
    simp_rw [← mul_assoc, hb, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i s => aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i))]
    have h0 : ∑ s, ∑ i, aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hgs s, mul_zero]
    rw [h0, add_zero, Fintype.sum_sum_type]
    simp [mul_comm]
  have h_step_47478 : aeval y δ • (Matrix.of fun a b => D a (S.aux_sym_387 y (.inl b))) =
      (Matrix.of fun a b => D a (y (.inl b))) * (N.map (aeval y)) := by
    ext a b
    simp [Matrix.mul_apply, key]
  have aux_sym_6395 := congrArg Matrix.det h_step_47478
  rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at aux_sym_6395
  unfold aux_sym_211
  rw [aux_sym_6395, h_step_20789, AlgHom.map_det]
  rfl

theorem aeval_eq_of_intermediate_field_mvpoly_lem {σ : Type} (F : IntermediateField k Ω) (x : σ → F) (P : MvPolynomial σ k) :
    ((aeval x P : F) : Ω) = aeval (fun i => (x i : Ω)) P := by
  simp

theorem comap_of_intermediate_field_lem (F : IntermediateField k Ω) (O : ValuationSubring Ω) :
    (O.comap F.val.toRingHom).valuation.IsEquiv (O.valuation.comap F.val.toRingHom) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  ext x
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]

theorem comap_eq_of_intermediate_field_lem (F : IntermediateField k Ω) (O : ValuationSubring Ω) {m : ℕ} (u : Fin m → F) {β : Ω}
    (h : aux_sym_9917 O (adjoin k (Set.range fun a => (u a : Ω))) β) :
    ∃ b : F, (b : Ω) = β ∧ aux_sym_9917 (O.comap F.val.toRingHom) (adjoin k (Set.range u)) b := by
  have hl : adjoin k (Set.range fun a => (u a : Ω)) = lift (adjoin k (Set.range u)) := by
    rw [lift_adjoin, ← Set.range_comp]; rfl
  have e := comap_of_intermediate_field_lem F O
  obtain ⟨hm, h0, h1, hg⟩ := h
  rw [hl] at hm hg
  have h_step_17477 : β ∈ F := lift_le _ hm
  set b : F := ⟨β, h_step_17477⟩ with hb
  have h_step_36039 : b ∈ adjoin k (Set.range u) := (mem_lift b).1 hm
  refine ⟨b, rfl, h_step_36039, fun h => h0 (by simpa [hb] using congrArg Subtype.val h), ?_, ?_⟩
  · have := (e.lt_iff_lt (x := b) (y := 1)).2 (by
      rw [Valuation.comap_apply, Valuation.comap_apply, map_one, map_one]; exact h1)
    rwa [map_one] at this
  · intro a ha ha0
    have h_step_4123 : (a : Ω) ∈ lift (adjoin k (Set.range u)) := (mem_lift a).2 ha
    have h_step_27332 : (a : Ω) ≠ 0 := fun h => ha0 (Subtype.ext h)
    obtain ⟨n, hn⟩ := hg _ h_step_4123 h_step_27332
    refine ⟨n, ?_⟩
    rw [← map_zpow₀]
    refine (e.eq_iff (r := a) (s := b ^ n)).2 ?_
    rw [Valuation.comap_apply, Valuation.comap_apply]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_zpow₀]
    rw [hn]


theorem aeval_eq_lem_108 (hy : S.AuxStruct27 y') (hc : auxDef_1495 O y' D) {β β' : Ω}
    (hβ : aux_sym_9917 O (adjoin k (Set.range fun a => y' (.inl a))) β)
    (hβ' : aux_sym_9917 O (adjoin k (Set.range fun a => S.aux_sym_387 y' (.inl a))) β') :
    ∃ (z : S.ι → ↥(S.aux_sym_4696 y')) (aux_sym_7050 : ValuationSubring ↥(S.aux_sym_4696 y')) (b b' : ↥(S.aux_sym_4696 y')), S.AuxStruct27 z ∧ auxDef_1495 aux_sym_7050 z D ∧
      S.aux_sym_4696 z = ⊤ ∧ aux_sym_9917 aux_sym_7050 (adjoin k (Set.range fun a => z (.inl a))) b ∧
      aux_sym_9917 aux_sym_7050 (adjoin k (Set.range fun a => S.aux_sym_387 z (.inl a))) b' ∧
      (aux_sym_7050.valuation (aeval z J / aeval z δ ^ S.n) * aux_sym_7050.valuation b = aux_sym_7050.valuation b' →
        O.valuation (aeval y' J / aeval y' δ ^ S.n) * O.valuation β = O.valuation β') := by
  set F := S.aux_sym_4696 y' with hF
  let z : S.ι → F := fun i => ⟨y' i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have h_step_7754 : ∀ P : MvPolynomial S.ι k, ((aeval z P : F) : Ω) = aeval y' P := fun P => by
    rw [aeval_eq_of_intermediate_field_mvpoly_lem]
  have e := comap_of_intermediate_field_lem F O
  obtain ⟨b, hb, hbG⟩ := comap_eq_of_intermediate_field_lem F O (fun a => z (.inl a)) (β := β) hβ
  obtain ⟨b', hb', h_step_47560⟩ := comap_eq_of_intermediate_field_lem F O (fun a => S.aux_sym_387 z (.inl a)) (β := β') (by
    have : (fun a => ((S.aux_sym_387 z (.inl a) : F) : Ω)) = fun a => S.aux_sym_387 y' (.inl a) := by
      funext a; exact h_step_7754 _
    rw [this]; exact hβ')
  refine ⟨z, O.comap F.val.toRingHom, b, b', ?_, ?_, ?_, hbG, h_step_47560, ?_⟩
  · unfold AuxStruct217.AuxStruct27 at hy ⊢
    rw [← hy]
    ext P
    simp only [aux_sym_407, RingHom.mem_ker]
    exact ⟨fun h => by rw [← h_step_7754, h]; rfl, fun h => Subtype.ext (by rw [h_step_7754, h]; rfl)⟩
  · obtain ⟨hO, h_step_33697, hD⟩ := hc
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap]; simpa using hO c
    · rw [ValuationSubring.mem_comap]; exact h_step_33697 i
    · rw [hD P]
      have := e.lt_iff_lt (x := aeval z P) (y := 1)
      simp only [Valuation.comap_apply, map_one] at this
      rw [this, ← h_step_7754 P]
      rfl
  · apply lift_injective
    rw [AuxStruct217.aux_sym_4696, lift_adjoin, lift_top, ← Set.range_comp]; rfl
  · intro H
    have H2 : (O.comap F.val.toRingHom).valuation ((aeval z J / aeval z δ ^ S.n) * b) =
        (O.comap F.val.toRingHom).valuation b' := by rw [map_mul, H]
    have aux_sym_5587 := (e.eq_iff).1 H2
    simp only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_mul, map_div₀,
      map_pow] at aux_sym_5587
    rw [← map_mul, ← hb, ← hb', ← h_step_7754, ← h_step_7754]
    convert aux_sym_5587 using 2
    simp

theorem aeval_eq_lem_123 (h : AuxNs3782 S δ J) (hS : S.AuxNs5212) (hy : S.AuxStruct27 y) (hD : S.AuxNs190 D) (hc : auxDef_1495 O y D)
    (htop : S.aux_sym_4696 y = ⊤) {β β' : Ω}
    (hβ : aux_sym_9917 O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : aux_sym_9917 O (adjoin k (Set.range fun a => S.aux_sym_387 y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  have h_step_23016 : S.aux_sym_7508 y := by unfold AuxStruct217.aux_sym_7508; rw [hy]
  have hy' : S.AuxStruct27 (S.aux_sym_387 y) := (S.aux_iff_lem_1917 h_step_23016).2 hy
  obtain ⟨hind, hint, hpos⟩ := aux_lt_lem_585 S y hy
  obtain ⟨h_step_5858, hint', h_step_47541⟩ := aux_lt_lem_585 S (S.aux_sym_387 y) hy'
  set E := adjoin k (Set.range fun a => y (.inl a)) with hE
  set E' := adjoin k (Set.range fun a => S.aux_sym_387 y (.inl a)) with h_step_42058
  have h_step_50394 : E' ≤ S.aux_sym_4696 (S.aux_sym_387 y) := adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨.inl a, rfl⟩)
  have happ : S.aux_sym_4696 (S.aux_sym_387 y) ≤ S.aux_sym_4696 y := by rw [htop]; exact le_top
  have hmul := relfinrank_mul_relfinrank h_step_50394 happ
  rw [S.aux_eq_lem_13109 hy] at hmul
  have hfE : Module.finrank E Ω = E.relfinrank (S.aux_sym_4696 y) := by rw [htop, relfinrank_top_right]
  have h_step_46521 : Module.finrank E' Ω = E'.relfinrank (S.aux_sym_4696 y) := by rw [htop, relfinrank_top_right]
  have h_step_43532 : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω y hy
    rw [hfE]
    have h1 : 1 ≤ S.d ^ S.n := Nat.one_le_pow _ _ (by have := S.two_le; omega)
    calc E.relfinrank (S.aux_sym_4696 y) ≤ E.relfinrank (S.aux_sym_4696 y) * S.d ^ S.n := Nat.le_mul_of_pos_right _ h1
      _ < p := this
  have h_step_1577 : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E' Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω (S.aux_sym_387 y) hy'
    rw [h_step_46521, ← hmul]
    exact this
  haveI : FiniteDimensional E Ω := Module.finite_of_finrank_pos (by rw [hfE]; exact hpos)
  haveI : FiniteDimensional E' Ω := Module.finite_of_finrank_pos (by rw [h_step_46521, ← hmul]; exact Nat.mul_pos h_step_47541 (by
    have := S.two_le; positivity))

  have aux_sym_6778 : Algebra.trdeg k Ω = S.n := by
    have h1 := (S.aux_iff_lem_112 h_step_23016).1 hy
    unfold aux_sym_79 at h1
    rw [← (topEquiv (F := k) (E := Ω)).trdeg_eq, ← h1]
    show Algebra.trdeg k (⊤ : IntermediateField k Ω) = Algebra.trdeg k (S.aux_sym_4696 y)
    rw [htop]
  haveI : FiniteDimensional (adjoin k (Set.range y)) Ω := by
    have h1 : adjoin k (Set.range y) = ⊤ := htop
    rw [h1]
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  obtain ⟨v, h_step_43541, hvy⟩ := eq_of_mvpoly_ideal_lem_16 y O D hc (by rw [aux_sym_6778, ← hD.2.2])
  have hequiv : v.val.IsEquiv O.valuation := by
    have := Valuation.isEquiv_valuation_valuationSubring v.val
    rw [show v.val.valuationSubring = O from h_step_43541] at this
    exact this

  have hvt : auxDef_10997 (fun a => y (.inl a)) v :=
    aux_lem_19763 y _ v hvy (fun a => Algebra.subset_adjoin ⟨.inl a, rfl⟩) hint
  have h_step_3309 : auxDef_10997 (fun a => S.aux_sym_387 y (.inl a)) v := by
    refine aux_lem_19763 y _ v hvy (fun a => ?_) (fun i => ?_)
    · rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    · rw [aux_sym_10583.D.aux_iff_lem_1041]
      intro O' h_step_27837
      have h1 : ∀ j, S.aux_sym_387 y j ∈ O' := fun j => (aux_sym_10583.D.aux_iff_lem_1041 _ _).1 (hint' j) O' h_step_27837
      have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.aux_sym_387 y)), a ∈ O' := by
        intro a ha
        rw [Algebra.adjoin_range_eq_range_aeval] at ha
        obtain ⟨P, rfl⟩ := ha
        have hC : ∀ c : k, algebraMap k Ω c ∈ O' := fun c =>
          h_step_27837 _ (Subalgebra.algebraMap_mem _ c)
        induction P using MvPolynomial.induction_on with
        | C a => simpa using hC a
        | add p q hp hq => simpa using O'.add_mem _ _ hp hq
        | mul_X p i hp => simpa using O'.mul_mem _ _ hp (h1 i)
      exact (aux_sym_10583.D.aux_iff_lem_1041 _ _).1 (S.aux_lem_25600 h_step_23016 i) O' h2
  have hgen : ∀ {F : IntermediateField k Ω} {b : Ω}, aux_sym_9917 O F b → v.val b < 1 ∧
      ∀ a ∈ F, a ≠ 0 → ∃ m : ℤ, v.val a = v.val b ^ m := by
    intro F b hb
    refine ⟨?_, fun a ha ha0 => ?_⟩
    · have := (hequiv.lt_iff_lt (x := b) (y := 1)).2 (by simpa using hb.2.2.1)
      simpa using this
    · obtain ⟨m, hm⟩ := hb.2.2.2 a ha ha0
      refine ⟨m, ?_⟩
      rw [← map_zpow₀]
      exact hequiv.eq_iff.2 (by rw [map_zpow₀]; exact hm)
  obtain ⟨A1, aux_sym_1531, hK0, hj0, h_step_6475⟩ := derivation_ne_zero_of_finrank_prime_lem (fun a => y (.inl a)) hind h_step_43532 v hvt β hβ.1 hβ.2.1
    (hgen hβ).1 (hgen hβ).2
  obtain ⟨aux_sym_10729, D1, hK1, hj1, h_step_6791⟩ := derivation_ne_zero_of_finrank_prime_lem (fun a => S.aux_sym_387 y (.inl a)) h_step_5858 h_step_1577 v h_step_3309 β' hβ'.1
    hβ'.2.1 (hgen hβ').1 (hgen hβ').2
  have hδ : aeval y δ ≠ 0 := by
    intro h0
    apply h.1
    rw [← hy]
    exact h0
  set r := aeval y J / aeval y δ ^ S.n with hr
  have hch : ∀ D : Fin S.n → Derivation k Ω Ω, aux_sym_211 D (fun b => S.aux_sym_387 y (.inl b)) = aux_sym_211 D (fun a => y (.inl a)) * r := by
    intro D
    have := aeval_eq_of_derivation_lem S h y hy D
    rw [hr, mul_div_assoc', eq_div_iff (pow_ne_zero _ hδ), mul_comm _ (aeval y δ ^ S.n), this]
  have h_step_32404 := hch D1
  have h_step_48126 := hch aux_sym_1531
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h_step_32404; exact hj1 h_step_32404
  have h_step_23500 : aux_sym_211 D1 (fun a => y (.inl a)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h_step_32404; exact hj1 h_step_32404
  have h_step_30347 : aux_sym_211 aux_sym_1531 (fun b => S.aux_sym_387 y (.inl b)) ≠ 0 := by
    rw [h_step_48126]; exact mul_ne_zero hj0 hr0
  have e1 := (v.aux_iff_lem_29 h_step_23500).1 (A1 D1 hK1)
  have e2 := (v.aux_iff_lem_29 h_step_30347).1 (aux_sym_10729 aux_sym_1531 hK0)
  rw [h_step_32404, v.aux_lem_136 h_step_23500 hr0] at h_step_6791
  rw [h_step_48126, v.aux_lem_136 hj0 hr0, h_step_6475] at e2
  have h_step_26621 : v.aux_sym_61 (r * β) = v.aux_sym_61 β' := by
    rw [v.aux_lem_136 hr0 hβ.2.1]; omega
  have aux_sym_1515 : v.val (r * β) = v.val β' := by
    rw [v.aux_lem_611 (mul_ne_zero hr0 hβ.2.1), v.aux_lem_611 hβ'.2.1, h_step_26621]
  rw [← map_mul]
  exact hequiv.eq_iff.1 aux_sym_1515

theorem AuxNs3782.val (h : AuxNs3782 S δ J) (hS : S.AuxNs5212) (hy : S.AuxStruct27 y) (hD : S.AuxNs190 D) (hc : auxDef_1495 O y D) {β β' : Ω}
    (hβ : aux_sym_9917 O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : aux_sym_9917 O (adjoin k (Set.range fun a => S.aux_sym_387 y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  obtain ⟨z, aux_sym_7050, b, b', h1, h2, h3, h4, h5, aux_sym_10106⟩ := aeval_eq_lem_108 hy hc hβ hβ'
  exact aux_sym_10106 (aeval_eq_lem_123 h hS h1 hD h2 h3 h4 h5)
def aux_sym_10170 (S : AuxStruct217 k) (δ J : S.R) (l : ℕ) (y : S.ι → Ω) : Ω :=
  ∏ i ∈ Finset.range l, aeval (S.aux_sym_387^[i] y) J / aeval (S.aux_sym_387^[i] y) δ ^ S.n
theorem finset_card_le_lem_11 (p : ℕ → Prop) [DecidablePred p] (n c L l : ℕ)
    (hl : 2 * c + 2 * n * L < l) (hV : l ≤ n * ((Finset.range l).filter p).card + c) :
    ∃ m, m + L ≤ l ∧ ∀ u ≤ L, u ≤ 2 * n * ((Finset.range u).filter fun i => p (m + i)).card := by
  classical
  set g : ℕ → ℕ := fun i => if p i then 1 else 0 with hg
  have hcard : ∀ a u, ((Finset.range u).filter fun i => p (a + i)).card = ∑ i ∈ Finset.range u, g (a + i) := by
    intro a u; rw [Finset.card_filter]
  have hcard0 : ∀ u, ((Finset.range u).filter p).card = ∑ i ∈ Finset.range u, g i := by
    intro u; rw [Finset.card_filter]
  have aux_sym_4341 : ∀ i, g i ≤ 1 := by intro i; simp only [hg]; split_ifs <;> omega
  have h_step_18220 : ∀ a u, ∑ i ∈ Finset.range u, g (a + i) ≤ u := by
    intro a u
    calc ∑ i ∈ Finset.range u, g (a + i) ≤ ∑ _i ∈ Finset.range u, 1 := Finset.sum_le_sum fun i _ => aux_sym_4341 _
      _ = u := by simp
  set V : ℕ → ℕ := fun i => ∑ t ∈ Finset.range i, g t with h_step_49860
  have h_step_13815 : ∀ a u, V (a + u) = V a + ∑ i ∈ Finset.range u, g (a + i) := fun a u => Finset.sum_range_add _ _ _
  set f : ℕ → ℤ := fun i => 2 * n * (V i : ℤ) - i with h_step_21895
  obtain ⟨m, hm, aux_sym_2099⟩ := Finset.exists_min_image (Finset.range (l + 1)) f ⟨0, by simp⟩
  have hm' : m ≤ l := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
  have aux_sym_706 : f 0 = 0 := by simp [h_step_21895, h_step_49860]
  have hfm : f m ≤ 0 := aux_sym_706 ▸ aux_sym_2099 0 (by simp)
  have h_step_13481 : 2 * (n : ℤ) * (V m : ℤ) - m ≤ 0 := by simpa [h_step_21895] using hfm
  have hVl : l ≤ n * V l + c := by rw [hcard0] at hV; exact hV
  refine ⟨m, ?_, ?_⟩
  · by_contra hcon
    obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
    have h_step_54832 : r < L := by omega
    have h1 := h_step_13815 m r
    have h2 := h_step_18220 m r
    rw [← hr] at h1
    set s := ∑ i ∈ Finset.range r, g (m + i)
    have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
    have h_step_41501 : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
      have := hVl; rw [h1] at this; exact_mod_cast this
    have h_step_54981 : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
    have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
    have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
    nlinarith
  · intro u hu
    have h_step_53620 : m + u ∈ Finset.range (l + 1) := by
      by_contra hcon
      have : l < m + u := by simpa [Finset.mem_range] using hcon
      exact absurd this (by
        have key : m + L ≤ l := by
          by_contra aux_sym_514
          obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
          have h_step_54832 : r < L := by omega
          have h1 := h_step_13815 m r
          have h2 := h_step_18220 m r
          rw [← hr] at h1
          set s := ∑ i ∈ Finset.range r, g (m + i)
          have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
          have h_step_41501 : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
            have := hVl; rw [h1] at this; exact_mod_cast this
          have h_step_54981 : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
          have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
          have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
          nlinarith
        omega)
    have hle := aux_sym_2099 _ h_step_53620
    have h1 := h_step_13815 m u
    rw [hcard]
    set s := ∑ i ∈ Finset.range u, g (m + i)
    have : f m ≤ 2 * n * ((V m : ℤ) + s) - (m + u : ℕ) := by
      have := hle; simp only [h_step_21895] at this ⊢; rw [h1] at this; push_cast at this ⊢; linarith
    simp only [h_step_21895] at this
    have : (u : ℤ) ≤ 2 * n * s := by push_cast at this; linarith
    exact_mod_cast this


open Classical in
theorem mvpoly_eval_eq_zero_of_finset_lem (S : AuxStruct217 k) (Δ : S.R) (z : S.ι → k) (C : ℕ)
    (h_step_34892 : ∀ l, ∃ y, S.aux_sym_7508 y ∧ S.aux_sym_387^[l] y = z ∧ S.d ^ l ≤
      C * S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.aux_sym_387^[i] y) Δ = 0).card)) (L : ℕ) :
    ∃ (w : ℕ → S.ι → k) (j : ℕ), S.aux_sym_387^[j] (w 0) = z ∧ ∀ u ≤ L, S.aux_sym_387 (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ MvPolynomial.eval (w i) Δ = 0}.ncard := by
  obtain ⟨y, hy, hyz, h_step_33282⟩ := h_step_34892 (2 * C + 2 * S.n * (L + 2) + 1)
  set l := 2 * C + 2 * S.n * (L + 2) + 1 with hl
  set V := ((Finset.range l).filter fun i => MvPolynomial.eval (S.aux_sym_387^[i] y) Δ = 0).card with h_step_49860
  have h_step_54298 : l ≤ S.n * V + C := by
    by_contra hcon
    have h2 : 1 < S.d := by have := S.two_le; omega
    have h3 : C + 1 < S.d ^ (C + 1) := Nat.lt_pow_self h2
    have h4 : S.d ^ (S.n * V) * S.d ^ (C + 1) ≤ S.d ^ l := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hX : 0 < S.d ^ (S.n * V) := by positivity
    nlinarith
  have hrefl : ((Finset.range l).filter fun i => MvPolynomial.eval (S.aux_sym_387^[l - 1 - i] y) Δ = 0).card = V := by
    rw [h_step_49860, Finset.card_filter, Finset.card_filter]
    exact Finset.sum_range_reflect (fun j => if MvPolynomial.eval (S.aux_sym_387^[j] y) Δ = 0 then 1 else 0) l
  obtain ⟨m, hm, h_step_26491⟩ := finset_card_le_lem_11 (fun i => MvPolynomial.eval (S.aux_sym_387^[l - 1 - i] y) Δ = 0) S.n C (L + 2) l
    (by omega) (by rw [hrefl]; exact h_step_54298)
  refine ⟨fun i => S.aux_sym_387^[l - 1 - (m + i)] y, m + 1, ?_, ?_⟩
  · show S.aux_sym_387^[m + 1] (S.aux_sym_387^[l - 1 - (m + 0)] y) = z
    rw [← Function.iterate_add_apply, ← hyz]
    congr 1
    omega
  · intro u hu
    refine ⟨?_, ?_⟩
    · show S.aux_sym_387 (S.aux_sym_387^[l - 1 - (m + (u + 1))] y) = S.aux_sym_387^[l - 1 - (m + u)] y
      rw [← Function.iterate_succ_apply' S.aux_sym_387]
      congr 1
      omega
    · have hc := h_step_26491 u (by omega)
      have hs : {i | i < u ∧ MvPolynomial.eval (S.aux_sym_387^[l - 1 - (m + i)] y) Δ = 0} =
          ↑((Finset.range u).filter fun i => MvPolynomial.eval (S.aux_sym_387^[l - 1 - (m + i)] y) Δ = 0) := by
        ext i; simp
      rw [hs, Set.ncard_coe_finset]
      exact hc

open Classical in
theorem mvpoly_finset_eq_zero_of_ideal_lem (S : AuxStruct217 k) (hS : S.AuxNs5212) (Δ : S.R) (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) :
    ∀ (l : ℕ) (y : S.ι → k), S.aux_sym_7508 y → ∃ e, S.Loc l (aux_sym_407 k y) e ∧
      e ≤ S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.aux_sym_387^[i] y) Δ = 0).card) := by
  have hprime : ∀ y : S.ι → k, (aux_sym_407 k y).IsPrime := fun y => by unfold aux_sym_407; exact RingHom.ker_isPrime _
  intro l
  induction l with
  | zero =>
    intro y hy
    obtain ⟨e, -, he, hl, -⟩ := S.aux_lem_24541 hS 0 (hprime y) hy
    exact ⟨e, hl, by simpa using he⟩
  | succ l ih =>
    intro y hy
    obtain ⟨e', aux_sym_7719, hb'⟩ := ih (S.aux_sym_387 y) hy.aux_sym_387
    have h_step_27571 : S.push^[1] (aux_sym_407 k y) = aux_sym_407 k (S.aux_sym_387 y) := by rw [Function.iterate_one, S.aux_lem_21274]
    have he'' : S.Loc l (S.push^[1] (aux_sym_407 k y)) e' := by rw [h_step_27571]; exact aux_sym_7719
    have hc : ((Finset.range (l + 1)).filter fun i => MvPolynomial.eval (S.aux_sym_387^[i] y) Δ = 0).card =
        (if MvPolynomial.eval y Δ = 0 then 1 else 0) +
          ((Finset.range l).filter fun i => MvPolynomial.eval (S.aux_sym_387^[i] (S.aux_sym_387 y)) Δ = 0).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]
      congr 1
    by_cases hz : MvPolynomial.eval y Δ = 0
    · obtain ⟨e1, -, he1, aux_sym_2961, -⟩ := S.aux_lem_24541 hS 1 (hprime y) hy
      refine ⟨e1 * e', ?_, ?_⟩
      · have := S.aux_lem_24896 hS aux_sym_2961 he''
        rwa [add_comm] at this
      · rw [hc, if_pos hz, mul_add, pow_add, mul_one]
        exact Nat.mul_le_mul (by simpa using he1) hb'
    · have h1 : S.Loc 1 (aux_sym_407 k y) 1 := hΔ _ (by
        simp only [aux_sym_407, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval]; exact hz)
      refine ⟨1 * e', ?_, ?_⟩
      · have := S.aux_lem_24896 hS h1 he''
        rwa [add_comm] at this
      · rw [hc, if_neg hz]
        simpa using hb'

theorem eval_eq_zero_of_ideal_lem (hS : S.AuxNs5212) {Δ : S.R} (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) {z : S.ι → k} (hz : S.aux_sym_7508 z)
    (h : ¬ S.evalDef_18 z) (L : ℕ) : ∃ (w : ℕ → S.ι → k) (j : ℕ), S.aux_sym_387^[j] (w 0) = z ∧ ∀ u ≤ L, S.aux_sym_387 (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ eval (w i) Δ = 0}.ncard := by
  obtain ⟨P, hP, hPz⟩ : ∃ P ∉ S.I, ∀ (j : ℕ) (z' : S.ι → k), S.aux_sym_7508 z' → S.aux_sym_387^[j] z' = z → eval z' P = 0 := by
    by_contra hc
    apply h
    intro P hP
    by_contra aux_sym_514
    apply hc
    refine ⟨P, hP, fun j z' h1 h2 => ?_⟩
    by_contra h3
    exact aux_sym_514 ⟨j, z', h1, h2, h3⟩
  obtain ⟨C, hC⟩ := S.aeval_eq_zero_lem_5 hP
  refine mvpoly_eval_eq_zero_of_finset_lem S Δ z C ?_ L
  intro l
  obtain ⟨y, e, hy, hyz, hloc, hbl⟩ := S.aux_le_lem_3724 (Ω := k) hS l hz
  obtain ⟨e', h_step_28353, hb'⟩ := mvpoly_finset_eq_zero_of_ideal_lem S hS Δ hΔ l y hy
  obtain ⟨e0, -, -, -, huniq⟩ := S.aux_lem_24541 hS l (D := aux_sym_407 k y) (by unfold aux_sym_407; exact RingHom.ker_isPrime _) hy
  have hee : e = e' := (huniq e hloc).trans (huniq e' h_step_28353).symm
  have h_step_23817 : {y' | S.aux_sym_7508 y' ∧ S.aux_sym_387^[l] y' = z ∧ aeval y' P = 0} = {y' | S.aux_sym_7508 y' ∧ S.aux_sym_387^[l] y' = z} := by
    ext y'
    simp only [Set.mem_setOf_eq]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      exact ⟨h.1, h.2, by simpa [MvPolynomial.coe_aeval_eq_eval] using hPz l y' h.1 h.2⟩
  have h_step_8071 := hC k l z
  rw [h_step_23817] at h_step_8071
  refine ⟨y, hy, hyz, ?_⟩
  have hpos : 0 < S.d ^ (l * S.n) := by have := S.two_le; positivity
  have hm : S.d ^ (l * S.n) * S.d ^ l ≤ S.d ^ (l * S.n) * (C * e) := by
    calc S.d ^ (l * S.n) * S.d ^ l ≤ e * {y' | S.aux_sym_7508 y' ∧ S.aux_sym_387^[l] y' = z}.ncard * S.d ^ l :=
          Nat.mul_le_mul_right _ hbl
      _ = e * ({y' | S.aux_sym_7508 y' ∧ S.aux_sym_387^[l] y' = z}.ncard * S.d ^ l) := by ring
      _ ≤ e * (C * S.d ^ (l * S.n)) := Nat.mul_le_mul_left _ h_step_8071
      _ = S.d ^ (l * S.n) * (C * e) := by ring
  calc S.d ^ l ≤ C * e := Nat.le_of_mul_le_mul_left hm hpos
    _ ≤ _ := Nat.mul_le_mul_left _ (hee ▸ hb')
end

theorem mem_of_ideal_ring_hom_lem_10 {R : Type} [CommRing R] (φ : R →+* R) (p : ℕ → Ideal R)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) (b : ℕ) : ∀ (n : ℕ) (a : R), a ∈ p n → φ^[b] a ∈ p (n + b) := by
  induction b with
  | zero => intro n a ha; simpa using ha
  | succ b ih =>
    intro n a ha
    have h1 : φ a ∈ p (n + 1) := by
      have : a ∈ (p (n + 1)).comap φ := by rw [hφ n]; exact ha
      exact this
    have h2 := ih (n + 1) (φ a) h1
    rw [Function.iterate_succ_apply]
    have e : n + 1 + b = n + (b + 1) := by omega
    rw [e] at h2
    exact h2

theorem ideal_le_of_ring_hom_comap_lem_2 {R : Type} [CommRing R] [IsNoetherianRing R] (φ : R →+* R) (p : ℕ → Ideal R) (hp : ∀ u, (p u).IsPrime)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) {g : R} (h : ¬ AuxNs3220 {u | g ∈ p u}) : ∃ (Y : Ideal R) (b u : ℕ), 0 < b ∧ g ∈ Y ∧
      (∀ a ∈ Y, φ^[b] a ∈ Y) ∧ Y ≤ p u := by
  obtain ⟨Y, h_step_46156, hL, hmax⟩ := ideal_le_lem_21 p hp {u | g ∈ p u} h
  have h_step_5591 : g ∈ Y := by
    by_contra hg
    apply hL
    refine AuxNs3220.mono (hmax g hg) ?_
    intro u hu
    exact ⟨hu.1, hu.2, hu.1⟩
  obtain ⟨b, hb, hT⟩ := aux_sym_9374 hL
  have aux_sym_8036 : ({u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u} : Set ℕ).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    apply hL
    rw [he]
    exact AuxNs3220.aux_lem_565 Set.finite_empty
  obtain ⟨u, h_step_54790, hu2⟩ := aux_sym_8036
  refine ⟨Y, b, u, hb, h_step_5591, ?_, hu2⟩
  intro a ha
  by_contra hab
  apply hT
  have hA := (aux_iff_lem_1455 {u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u ∧ φ^[b] a ∈ p u} b).2 (hmax _ hab)
  refine AuxNs3220.mono hA ?_
  intro n hn
  obtain ⟨hn1, hn2⟩ := hn
  exact ⟨hn2.1, hn2.2, mem_of_ideal_ring_hom_lem_10 φ p hφ b n a (hn1.2 ha)⟩
def aevalDef_14 {Ω ι : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (W : ValuationSubring Ω) (t : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι aux_sym_7787, mvpolyCoeffDef_13 V P → aeval t P ∈ W ∧ (W.valuation (aeval t P) < 1 ↔ mvpolyCoeffSumDef_10 V P = 0)
theorem alg_hom_subring_mem_of_mvpoly_lem {Ω ι : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Fintype ι] (V : ValuationSubring aux_sym_7787)
    (t : ι → Ω) (P : MvPolynomial ι aux_sym_7787) (hP : mvpolyCoeffDef_13 V P) :
    aeval t P ∈ Subring.closure (algebraMap aux_sym_7787 Ω '' V ∪ Set.range t) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Subring.sum_mem _ fun d _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · exact Subring.subset_closure (Or.inl ⟨_, hP d, rfl⟩)
  · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)

theorem aux_eq_zero_lem_1900 (V : ValuationSubring aux_sym_7787) : localRingDef_8 V 0 = 0 := by
  rw [localRingDef_8, dite_cond_eq_true (eq_true V.zero_mem)]
  exact map_zero (IsLocalRing.residue V)

theorem coeff_eq_of_mvpoly_lem_18 {ι : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial ι aux_sym_7787)
    (m : ι →₀ ℕ) : (mvpolyCoeffSumDef_10 V P).coeff m = localRingDef_8 V (P.coeff m) := by
  classical
  unfold mvpolyCoeffSumDef_10
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]
    exact (aux_eq_zero_lem_1900 V).symm

theorem aux_iff_lem_422 {c : aux_sym_7787} (V : ValuationSubring aux_sym_7787) (hc : c ∈ V) :
    localRingDef_8 V c = 0 ↔ V.valuation c < 1 := by
  simp only [localRingDef_8, hc, dite_true]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem aux_iff_lem_1068 {K : Type} [Field K] (O : ValuationSubring K) {y : K} (hy : y ≠ 0) :
    O.valuation y < 1 ↔ y⁻¹ ∉ O := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  simp [hy]

theorem alg_hom_iff_of_comap_lem_4 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap aux_sym_7787 Ω) = V) (c : aux_sym_7787) :
    O.valuation (algebraMap aux_sym_7787 Ω c) < 1 ↔ V.valuation c < 1 := by
  by_cases h0 : c = 0
  · subst h0; simp
  have h1 : algebraMap aux_sym_7787 Ω c ≠ 0 := (map_ne_zero _).2 h0
  rw [aux_iff_lem_1068 O h1, aux_iff_lem_1068 V h0, ← map_inv₀, ← hO,
    ValuationSubring.mem_comap]

theorem alg_hom_iff_of_comap_lem_3 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap aux_sym_7787 Ω) = V) (c : aux_sym_7787) :
    O.valuation (algebraMap aux_sym_7787 Ω c) ≤ 1 ↔ c ∈ V := by
  rw [ValuationSubring.valuation_le_one_iff, ← hO, ValuationSubring.mem_comap]

theorem aeval_iff_of_mvpoly_alg_hom_lem_2 {Ω ι : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap aux_sym_7787 Ω) = V) (t : ι → Ω)
    (aux_sym_1515 : ∀ P : MvPolynomial ι aux_sym_7787,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap aux_sym_7787 Ω (P.coeff α)))
    (P : MvPolynomial ι aux_sym_7787) : O.valuation (aeval t P) ≤ 1 ↔ mvpolyCoeffDef_13 V P := by
  rw [aux_sym_1515, Finset.sup_le_iff]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (alg_hom_iff_of_comap_lem_3 V O hO _).1 (h m hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact V.zero_mem
  · intro h m _
    exact (alg_hom_iff_of_comap_lem_3 V O hO _).2 (h m)

theorem aeval_iff_of_mvpoly_alg_hom_lem {Ω ι : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap aux_sym_7787 Ω) = V) (t : ι → Ω)
    (aux_sym_1515 : ∀ P : MvPolynomial ι aux_sym_7787,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap aux_sym_7787 Ω (P.coeff α)))
    (P : MvPolynomial ι aux_sym_7787) (hP : mvpolyCoeffDef_13 V P) : O.valuation (aeval t P) < 1 ↔ mvpolyCoeffSumDef_10 V P = 0 := by
  rw [aux_sym_1515, Finset.sup_lt_iff (by rw [bot_eq_zero'']; exact zero_lt_iff.2 one_ne_zero)]
  rw [MvPolynomial.ext_iff]
  simp only [coeff_eq_of_mvpoly_lem_18, AddMonoidAlgebra.coeff_zero]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (aux_iff_lem_422 V (hP m)).2 ((alg_hom_iff_of_comap_lem_4 V O hO _).1 (h m hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact aux_eq_zero_lem_1900 V
  · intro h m _
    exact (alg_hom_iff_of_comap_lem_4 V O hO _).2 ((aux_iff_lem_422 V (hP m)).1 (h m))

theorem coeff_finsupp_eq_of_poly_lem_2 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    (p.toMvPolynomial ()).coeff (Finsupp.single () n) = p.coeff n := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    simp only [(Finsupp.single_injective ()).eq_iff]

theorem coeff_mem_of_poly_lem_4 {K : Type} [Field K] (O : ValuationSubring K) (F Q G : Polynomial K)
    (hF : F.Monic) (hG : G = F * Q) (h_step_32086 : ∀ n, G.coeff n ∈ O) (h_step_17229 : G.leadingCoeff ≠ 0)
    (hl : G.leadingCoeff⁻¹ ∈ O) (n : ℕ) : F.coeff n ∈ O := by
  classical
  let L := FractionRing (MvPolynomial Unit K)
  let x : Unit → L := fun s => algebraMap (MvPolynomial Unit K) L (MvPolynomial.X s)
  have hx : AlgebraicIndependent K x :=
    (MvPolynomial.algebraicIndependent_X _ _ :
      AlgebraicIndependent K (MvPolynomial.X : Unit → MvPolynomial Unit K)).map'
      (f := IsScalarTower.toAlgHom K (MvPolynomial Unit K) L) (IsFractionRing.injective _ _)
  obtain ⟨O', hcomap, h_step_27837⟩ := aux_lem_26219 O x hx
  have hmem : ∀ c : K, algebraMap K L c ∈ O' ↔ c ∈ O := fun c => by
    rw [← ValuationSubring.mem_comap, hcomap]
  let ν : Polynomial K → O'.ValueGroup := fun p => O'.valuation (Polynomial.aeval (x ()) p)
  have hν : ∀ p : Polynomial K, ν p = (p.toMvPolynomial ()).support.sup
      fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α)) := fun p => by
    show O'.valuation (Polynomial.aeval (x ()) p) = _
    rw [← MvPolynomial.aeval_toMvPolynomial x () p, h_step_27837]
  have h_step_36023 : ∀ (p : Polynomial K) (k : ℕ), O'.valuation (algebraMap K L (p.coeff k)) ≤ ν p := fun p k => by
    rw [hν]
    by_cases hk : p.coeff k = 0
    · rw [hk, map_zero, map_zero]; exact zero_le'
    · have hα : Finsupp.single () k ∈ (p.toMvPolynomial ()).support := by
        rw [MvPolynomial.mem_support_iff, coeff_finsupp_eq_of_poly_lem_2]; exact hk
      have := Finset.le_sup (f := fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α))) hα
      rwa [coeff_finsupp_eq_of_poly_lem_2] at this
  have aux_sym_4939 : ν G ≤ 1 := by
    rw [hν]
    refine Finset.sup_le fun α _ => ?_
    rw [ValuationSubring.valuation_le_one_iff, hmem,
      show α = Finsupp.single () (α ()) from Finsupp.unique_single α, coeff_finsupp_eq_of_poly_lem_2]
    exact h_step_32086 _
  have hlc : G.leadingCoeff = Q.leadingCoeff := by
    rw [hG, Polynomial.leadingCoeff_mul, hF.leadingCoeff, one_mul]
  have h_step_8187 : 1 ≤ ν Q := by
    refine le_trans ?_ (h_step_36023 Q Q.natDegree)
    have e1 : Q.coeff Q.natDegree = G.leadingCoeff := hlc.symm
    rw [e1]
    have h2 : (algebraMap K L G.leadingCoeff)⁻¹ ∈ O' := by rw [← map_inv₀, hmem]; exact hl
    have h3 := O'.valuation.map_mul (algebraMap K L G.leadingCoeff) (algebraMap K L G.leadingCoeff)⁻¹
    rw [mul_inv_cancel₀ ((map_ne_zero _).2 h_step_17229), map_one] at h3
    calc (1 : O'.ValueGroup) = _ := h3
      _ ≤ _ := mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 h2)
  have aux_sym_2568 : ν F ≤ 1 := by
    have hm : ν G = ν F * ν Q := by
      show O'.valuation (Polynomial.aeval (x ()) G) =
        O'.valuation (Polynomial.aeval (x ()) F) * O'.valuation (Polynomial.aeval (x ()) Q)
      rw [hG, map_mul, map_mul]
    calc ν F ≤ ν F * ν Q := le_mul_of_one_le_right' h_step_8187
      _ = ν G := hm.symm
      _ ≤ 1 := aux_sym_4939
  rw [← hmem, ← ValuationSubring.valuation_le_one_iff]
  exact (h_step_36023 F n).trans aux_sym_2568

theorem alg_hom_subring_mem_of_mvpoly_lem_2 {Ω ι : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap aux_sym_7787 Ω) = V) (t : ι → Ω)
    (aux_sym_1515 : ∀ P : MvPolynomial ι aux_sym_7787,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap aux_sym_7787 Ω (P.coeff α))) :
    ∀ y ∈ Subring.closure (algebraMap aux_sym_7787 Ω '' V ∪ Set.range t), y ∈ O := by
  classical
  have : Subring.closure (algebraMap aux_sym_7787 Ω '' V ∪ Set.range t) ≤ O.toSubring := by
    rw [Subring.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · show _ ∈ O
      rw [← ValuationSubring.valuation_le_one_iff, alg_hom_iff_of_comap_lem_3 V O hO]
      exact hc
    · show _ ∈ O
      rw [← MvPolynomial.aeval_X (R := aux_sym_7787) t i, ← ValuationSubring.valuation_le_one_iff,
        aeval_iff_of_mvpoly_alg_hom_lem_2 V O hO t aux_sym_1515]
      intro m
      rw [MvPolynomial.coeff_X']
      split_ifs
      exacts [V.one_mem, V.zero_mem]
  exact fun y hy => this hy

theorem alg_hom_subring_of_mvpoly_lem {Ω ι : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Fintype ι] (V : ValuationSubring aux_sym_7787)
    {t : ι → Ω} (ht : AlgebraicIndependent aux_sym_7787 t) {a : Ω} (ha : IsIntegral (Algebra.adjoin aux_sym_7787 (Set.range t)) a)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap aux_sym_7787 Ω) = V)
    (aux_sym_1515 : ∀ P : MvPolynomial ι aux_sym_7787,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap aux_sym_7787 Ω (P.coeff α)))
    (G : Polynomial Ω) (h_step_32086 : ∀ n, G.coeff n ∈ Subring.closure (algebraMap aux_sym_7787 Ω '' V ∪ Set.range t))
    (h_step_16401 : Polynomial.eval a G = 0) (h_step_17229 : G.leadingCoeff ≠ 0) (hl : G.leadingCoeff⁻¹ ∈ O) :
    IsIntegral (Subring.closure (algebraMap aux_sym_7787 Ω '' V ∪ Set.range t)) a := by
  classical
  set B := Subring.closure (algebraMap aux_sym_7787 Ω '' V ∪ Set.range t) with hB
  let _ : Algebra (MvPolynomial ι aux_sym_7787) Ω := (aeval t : MvPolynomial ι aux_sym_7787 →ₐ[aux_sym_7787] Ω).toRingHom.toAlgebra
  have ham : ∀ P : MvPolynomial ι aux_sym_7787, algebraMap (MvPolynomial ι aux_sym_7787) Ω P = aeval t P := fun _ => rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial ι aux_sym_7787) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 ht
  have : Module.IsTorsionFree (MvPolynomial ι aux_sym_7787) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have h_step_19706 : IsIntegral (MvPolynomial ι aux_sym_7787) a := by
    obtain ⟨p, aux_sym_6094, hp⟩ := ha
    refine ⟨p.map (ht.aevalEquiv.symm : Algebra.adjoin aux_sym_7787 (Set.range t) ≃ₐ[aux_sym_7787] MvPolynomial ι aux_sym_7787).toRingEquiv.toRingHom,
      aux_sym_6094.map _, ?_⟩
    have e : (algebraMap (MvPolynomial ι aux_sym_7787) Ω).comp
        (ht.aevalEquiv.symm : Algebra.adjoin aux_sym_7787 (Set.range t) ≃ₐ[aux_sym_7787] MvPolynomial ι aux_sym_7787).toRingEquiv.toRingHom =
        algebraMap (Algebra.adjoin aux_sym_7787 (Set.range t)) Ω := RingHom.ext fun y => ht.aeval_repr y
    rw [Polynomial.eval₂_map, e]
    exact hp
  have h_step_49886 : ∀ y ∈ B, y ∈ Set.range (algebraMap (MvPolynomial ι aux_sym_7787) Ω) := by
    have : B ≤ (algebraMap (MvPolynomial ι aux_sym_7787) Ω).range := by
      rw [hB, Subring.closure_le]
      rintro _ (⟨c, -, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.C c, by rw [ham, MvPolynomial.aeval_C]⟩
      · exact ⟨MvPolynomial.X i, by rw [ham, MvPolynomial.aeval_X]⟩
    intro y hy
    exact RingHom.mem_range.1 (this hy)
  obtain ⟨aux_sym_5566, h_step_54421⟩ := (Polynomial.mem_lifts G).1 ((Polynomial.lifts_iff_coeff_lifts G).2 fun n => h_step_49886 _ (h_step_32086 n))
  have h_step_21108 : Polynomial.aeval a aux_sym_5566 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_step_54421]
    exact h_step_16401
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd h_step_19706 h_step_21108
  have h_step_48952 := alg_hom_subring_mem_of_mvpoly_lem_2 V O hO t aux_sym_1515
  have hFc : ∀ n, ((minpoly (MvPolynomial ι aux_sym_7787) a).map (algebraMap (MvPolynomial ι aux_sym_7787) Ω)).coeff n ∈ O :=
    fun n => coeff_mem_of_poly_lem_4 O _ (Q.map (algebraMap (MvPolynomial ι aux_sym_7787) Ω)) G
      ((minpoly.monic h_step_19706).map _) (by rw [← h_step_54421, hQ, Polynomial.map_mul]) (fun n => h_step_48952 _ (h_step_32086 n)) h_step_17229 hl n
  have h_step_43326 : ∀ n, ((minpoly (MvPolynomial ι aux_sym_7787) a).map (algebraMap (MvPolynomial ι aux_sym_7787) Ω)).coeff n ∈ B := by
    intro n
    have h1 := hFc n
    rw [Polynomial.coeff_map, ham] at h1 ⊢
    exact alg_hom_subring_mem_of_mvpoly_lem V t _ ((aeval_iff_of_mvpoly_alg_hom_lem_2 V O hO t aux_sym_1515 _).1
      ((ValuationSubring.valuation_le_one_iff _ _).2 h1))
  set F' := (minpoly (MvPolynomial ι aux_sym_7787) a).map (algebraMap (MvPolynomial ι aux_sym_7787) Ω) with hF'
  have hsub : (↑F'.coeffs : Set Ω) ⊆ B := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact h_step_43326 n
  refine ⟨F'.toSubring B hsub, (Polynomial.monic_toSubring _ _ _).2 ((minpoly.monic h_step_19706).map _), ?_⟩
  have e2 : (algebraMap B Ω) = B.subtype := rfl
  rw [e2, ← Polynomial.eval_map, Polynomial.map_toSubring, hF', Polynomial.eval_map, ← Polynomial.aeval_def,
    minpoly.aeval]

theorem alg_hom_subring_lem {Ω ι : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] [Fintype ι] (V : ValuationSubring aux_sym_7787)
    {t : ι → Ω} (ht : AlgebraicIndependent aux_sym_7787 t) {a : Ω} (ha : IsIntegral (Algebra.adjoin aux_sym_7787 (Set.range t)) a)
    (h : ∀ W : ValuationSubring Ω, aevalDef_14 V W t → a ∈ W) :
    IsIntegral (Subring.closure (algebraMap aux_sym_7787 Ω '' V ∪ Set.range t)) a := by
  classical
  obtain ⟨O, hO, aux_sym_1515⟩ := aux_lem_26219 V t ht
  set B := Subring.closure (algebraMap aux_sym_7787 Ω '' V ∪ Set.range t) with hB
  have h_step_48952 := alg_hom_subring_mem_of_mvpoly_lem_2 V O hO t aux_sym_1515
  by_contra hni
  have ha0 : a ≠ 0 := by rintro rfl; exact hni isIntegral_zero
  let h_step_55939 : B →+* O := B.subtype.codRestrict O (fun y => h_step_48952 y y.2)
  let P0 : Ideal B := (IsLocalRing.maximalIdeal O).comap h_step_55939
  have hP0 : ∀ y : B, y ∈ P0 ↔ O.valuation (y : Ω) < 1 := fun y => by
    show h_step_55939 y ∈ IsLocalRing.maximalIdeal O ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]
    rfl
  let aux_sym_7579 := LocalSubring.ofPrime B P0
  have h_step_6159 : B ≤ aux_sym_7579.toSubring := LocalSubring.le_ofPrime B P0
  have hS1 : ∀ y : B, y ∉ P0 → O.valuation (y : Ω) = 1 := fun y hy =>
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (h_step_48952 _ y.2))
      (not_lt.1 fun h' => hy ((hP0 y).2 h'))
  have h_step_14663 : ∀ r : aux_sym_7579.toSubring, (r : Ω) ∈ O := by
    intro r
    obtain ⟨⟨y, s⟩, aux_sym_3988⟩ := IsLocalization.surj P0.primeCompl r
    have e : (r : Ω) * ((s : B) : Ω) = (y : Ω) := congrArg Subtype.val aux_sym_3988
    rw [← ValuationSubring.valuation_le_one_iff]
    have h1 := congrArg O.valuation e
    rw [map_mul, hS1 s s.2, mul_one] at h1
    rw [h1]
    exact (ValuationSubring.valuation_le_one_iff _ _).2 (h_step_48952 _ y.2)
  have hinv : ∀ r : aux_sym_7579.toSubring, IsUnit r → ∃ s : aux_sym_7579.toSubring, (r : Ω) * (s : Ω) = 1 := by
    rintro r ⟨u, rfl⟩
    exact ⟨((u⁻¹ : aux_sym_7579.toSubringˣ) : aux_sym_7579.toSubring), congrArg Subtype.val u.mul_inv⟩
  have h_step_16953 : ∀ r : aux_sym_7579.toSubring, IsUnit r → (r : Ω)⁻¹ ∈ O := by
    intro r hr
    obtain ⟨s, hs⟩ := hinv r hr
    rw [inv_eq_of_mul_eq_one_right hs]
    exact h_step_14663 s
  let _ : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha0)
  let B' := Algebra.adjoin aux_sym_7579.toSubring {a⁻¹}
  let xinv : B' := ⟨a⁻¹, Algebra.subset_adjoin rfl⟩
  by_cases htop : (IsLocalRing.maximalIdeal aux_sym_7579.toSubring).map (algebraMap aux_sym_7579.toSubring B') ⊔
      Ideal.span {xinv} = ⊤
  · obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top (a⁻¹) _
      (IsLocalRing.maximalIdeal.isMaximal aux_sym_7579.toSubring).ne_top htop
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    have hpa : Polynomial.aeval a p = 0 := by simpa [invOf_eq_inv] using hpx
    obtain ⟨b, hb, h_step_17067⟩ := IsLocalization.integerNormalization_spec P0.primeCompl p
    set aux_sym_3717 := IsLocalization.integerNormalization P0.primeCompl p
    let G : Polynomial Ω := aux_sym_3717.map B.subtype
    have h_step_23409 : G = Polynomial.C (b : Ω) * p.map aux_sym_7579.toSubring.subtype := by
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map]
      have := congrArg (fun q => q.coeff n) h_step_17067
      simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at this
      have := congrArg Subtype.val this
      rw [Algebra.smul_def] at this
      exact this
    have h_step_32086 : ∀ n, G.coeff n ∈ B := fun n => by
      rw [Polynomial.coeff_map]
      exact (aux_sym_3717.coeff n).2
    have hpe : Polynomial.eval a (p.map aux_sym_7579.toSubring.subtype) = Polynomial.aeval a p := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
      rfl
    have h_step_16401 : Polynomial.eval a G = 0 := by
      rw [h_step_23409, Polynomial.eval_mul, Polynomial.eval_C, hpe, hpa, mul_zero]
    have hlc : G.leadingCoeff = (b : Ω) * (p.leadingCoeff : Ω) := by
      rw [h_step_23409, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_map_of_injective aux_sym_7579.toSubring.subtype_injective]
      rfl
    have hbu : IsUnit (algebraMap B aux_sym_7579.toSubring b) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff aux_sym_7579.toSubring P0 b).2 hb
    obtain ⟨aux_sym_6682, aux_sym_8090⟩ := hinv _ hbu
    obtain ⟨sp, aux_sym_2720⟩ := hinv _ H
    have aux_sym_989 : (b : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one aux_sym_8090
    have hp0 : (p.leadingCoeff : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one aux_sym_2720
    refine hni (alg_hom_subring_of_mvpoly_lem V ht ha O hO aux_sym_1515 G h_step_32086 h_step_16401 ?_ ?_)
    · rw [hlc]; exact mul_ne_zero aux_sym_989 hp0
    · rw [hlc, mul_inv]
      exact O.mul_mem _ _ (h_step_16953 _ hbu) (h_step_16953 _ H)
  · obtain ⟨W, hW⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B'.toSubring) _ htop
    have h_step_24638 : a ∉ W := (W.inv_mem_nonunits_iff.mp
      (hW.2 ⟨_, le_sup_right (a := (IsLocalRing.maximalIdeal aux_sym_7579.toSubring).map (algebraMap aux_sym_7579.toSubring B'))
        (Ideal.subset_span rfl), rfl⟩)).resolve_left ha0
    apply h_step_24638
    apply h W
    intro P hP
    have hmem : aeval t P ∈ B := alg_hom_subring_mem_of_mvpoly_lem V t P hP
    have h_step_36579 : ∀ y ∈ aux_sym_7579.toSubring, y ∈ W := fun y hy => hW.1 (B'.algebraMap_mem ⟨y, hy⟩)
    refine ⟨h_step_36579 _ (h_step_6159 hmem), ?_⟩
    rw [← aeval_iff_of_mvpoly_alg_hom_lem V O hO t aux_sym_1515 P hP]
    let y : B := ⟨aeval t P, hmem⟩
    change W.valuation (y : Ω) < 1 ↔ O.valuation (y : Ω) < 1
    rw [← hP0 y]
    constructor
    · intro h_step_22255
      by_contra hy
      have hu : IsUnit (algebraMap B aux_sym_7579.toSubring y) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff aux_sym_7579.toSubring P0 y).2 hy
      obtain ⟨s, hs⟩ := hinv _ hu
      have h3 := congrArg W.valuation hs
      rw [map_mul, map_one] at h3
      have h4 : W.valuation (s : Ω) ≤ 1 := (W.valuation_le_one_iff _).2 (h_step_36579 _ s.2)
      have h5 : (1 : W.ValueGroup) ≤ W.valuation (y : Ω) := h3 ▸ mul_le_of_le_one_right' h4
      exact absurd h_step_22255 (not_lt.2 h5)
    · intro hy
      have h1 : algebraMap B aux_sym_7579.toSubring y ∈ IsLocalRing.maximalIdeal aux_sym_7579.toSubring := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact ((IsLocalization.AtPrime.isUnit_to_map_iff aux_sym_7579.toSubring P0 y).1 hu) hy
      have h2 := hW.2 ⟨_, le_sup_left (b := Ideal.span {xinv}) (Ideal.mem_map_of_mem _ h1), rfl⟩
      exact (W.mem_nonunits_iff).1 h2

variable (S : aux_sym_10109 aux_sym_7787)
theorem aux_lem_31079 : AuxNs152 fun V => (aux_sym_10481 S V).IsPrime := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := aux_lem_7012 S 0
  have hr : ∀ a, Δ * a ∈ S.I → a ∈ S.I := fun a ha =>
    (S.prime.mem_or_mem ha).resolve_left hc.ne
  obtain ⟨m, hm, h⟩ := AuxNs152.aux_decl_400 (AuxStruct121.aux_sym_27 hc) (mem_of_mvpoly_ideal_lem_34 hr)
  refine ⟨m, hm, fun p hp aux_sym_6094 V hV => ?_⟩
  obtain ⟨h1, h2⟩ := h p hp aux_sym_6094 V hV
  rw [aux_eq_lem_14876]
  exact AuxStruct121.aux_decl_50 h1 h2
theorem mvpoly_local_ring_eq_lem_3 {σ : Type} (V : ValuationSubring aux_sym_7787) (Q : MvPolynomial σ V) :
    mvpolyCoeffSumDef_10 V (MvPolynomial.map V.subtype Q) = MvPolynomial.map (IsLocalRing.residue V) Q := by
  classical
  ext m
  have h1 : (mvpolyCoeffSumDef_10 V (MvPolynomial.map V.subtype Q)).coeff m = localRingDef_8 V ((MvPolynomial.map V.subtype Q).coeff m) := by
    unfold mvpolyCoeffSumDef_10
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      simp only [localRingDef_8, ZeroMemClass.zero_mem, ↓reduceDIte]
      exact (map_zero (IsLocalRing.residue V)).symm
  rw [h1, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  simp [localRingDef_8]

theorem mvpoly_eq_lem_92 {σ : Type} (V : ValuationSubring aux_sym_7787) {P : MvPolynomial σ aux_sym_7787} (h : mvpolyCoeffDef_13 V P) :
    ∃ Q : MvPolynomial σ V, MvPolynomial.map V.subtype Q = P := by
  have : P ∈ Set.range (MvPolynomial.map (σ := σ) V.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, h m⟩, rfl⟩
  exact this

theorem mvpoly_lem_193 {σ : Type} (V : ValuationSubring aux_sym_7787) (Q : MvPolynomial σ V) :
    mvpolyCoeffDef_13 V (MvPolynomial.map V.subtype Q) := by
  intro m
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem sum_eq_of_mvpoly_finset_lem_15 {σ ι : Type} (V : ValuationSubring aux_sym_7787) (s : Finset ι)
    (a b : ι → MvPolynomial σ aux_sym_7787) (ha : ∀ i ∈ s, mvpolyCoeffDef_13 V (a i)) (hb : ∀ i ∈ s, mvpolyCoeffDef_13 V (b i)) :
    mvpolyCoeffSumDef_10 V (∑ i ∈ s, a i * b i) = ∑ i ∈ s, mvpolyCoeffSumDef_10 V (a i) * mvpolyCoeffSumDef_10 V (b i) := by
  classical
  have key : ∀ i ∈ s, ∃ A B : MvPolynomial σ V, MvPolynomial.map V.subtype A = a i ∧
      MvPolynomial.map V.subtype B = b i := fun i hi =>
    let ⟨A, hA⟩ := mvpoly_eq_lem_92 V (ha i hi)
    let ⟨B, hB⟩ := mvpoly_eq_lem_92 V (hb i hi)
    ⟨A, B, hA, hB⟩
  choose! A B hA hB using key
  have e1 : ∑ i ∈ s, a i * b i = MvPolynomial.map V.subtype (∑ i ∈ s, A i * B i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, hA i hi, hB i hi]
  rw [e1, mvpoly_local_ring_eq_lem_3, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, ← hA i hi, ← hB i hi, mvpoly_local_ring_eq_lem_3, mvpoly_local_ring_eq_lem_3]

theorem lt_of_ideal_lem_4 {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (hA : Algebra.trdeg k A < Cardinal.aleph0) (Q : Ideal A) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Algebra.trdeg k (A ⧸ Q) < Algebra.trdeg k A := by
  have hle : Algebra.trdeg k (A ⧸ Q) ≤ Algebra.trdeg k A :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ k Q) Ideal.Quotient.mk_surjective
  refine lt_of_le_of_ne hle fun heq => ?_
  have : FaithfulSMul k (A ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k (A ⧸ Q)).mpr (algebraMap k (A ⧸ Q)).injective
  obtain ⟨ι, aux_sym_7898, hxb⟩ := exists_isTranscendenceBasis' k (A ⧸ Q)
  have hcard : Cardinal.mk ι = Algebra.trdeg k (A ⧸ Q) := hxb.cardinalMk_eq_trdeg
  have hfin : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ heq ▸ hA)
  choose x hx using fun i => Ideal.Quotient.mk_surjective (I := Q) (aux_sym_7898 i)
  have hcomp : (Ideal.Quotient.mkₐ k Q) ∘ x = aux_sym_7898 := funext fun i => hx i
  have hxi : AlgebraicIndependent k x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k Q) (by rw [hcomp]; exact hxb.1)
  have hbasis : IsTranscendenceBasis k x :=
    hxi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← heq, hcard])
  have halg := hbasis.isAlgebraic
  obtain ⟨a, h_step_26397, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  obtain ⟨p, hp0, hpa⟩ := halg.isAlgebraic a
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hpq hq
  have aux_sym_2439 : q.coeff 0 ≠ 0 := fun h => hq (Polynomial.X_dvd_iff.mpr h)
  have hqa : Polynomial.aeval a q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hpa
    exact (mul_eq_zero.mp hpa).resolve_left (pow_ne_zero _ ha0)
  have h_step_36346 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) ∈ Q := by
    have h2 := congrArg (Polynomial.aeval a) (Polynomial.X_mul_divX_add q)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hqa] at h2
    have h3 : algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) = -(a * Polynomial.aeval a q.divX) :=
      eq_neg_of_add_eq_zero_right h2
    have h4 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) =
        algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) := rfl
    rw [h4, h3]
    exact Q.neg_mem (Q.mul_mem_right _ h_step_26397)
  have aux_sym_10106 : ∀ z ∈ Algebra.adjoin k (Set.range x), ∃ P : MvPolynomial ι k, MvPolynomial.aeval x P = z := by
    intro z hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    exact hz
  obtain ⟨P, hP⟩ := aux_sym_10106 _ (q.coeff 0).2
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply aux_sym_2439
    apply Subtype.ext
    rw [← hP, map_zero]
    rfl
  apply hP0
  have h5 : MvPolynomial.aeval aux_sym_7898 P = 0 := by
    have h7 : (Ideal.Quotient.mkₐ k Q).comp (MvPolynomial.aeval x) = MvPolynomial.aeval aux_sym_7898 :=
      MvPolynomial.algHom_ext fun i => by simp [← hx i]
    rw [← h7, AlgHom.comp_apply, hP, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_step_36346
  exact hxb.1 (h5.trans (map_zero _).symm)

theorem mvpoly_lt_of_ideal_lem_3 {k σ : Type} [Field k] [Fintype σ] {P D : Ideal (MvPolynomial σ k)}
    [P.IsPrime] [D.IsPrime] (hle : P ≤ D) (aux_sym_8036 : P ≠ D) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ D) < Algebra.trdeg k (MvPolynomial σ k ⧸ P) := by
  have hA : Algebra.trdeg k (MvPolynomial σ k ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hQ : (D.map (Ideal.Quotient.mkₐ k P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      intro z hz
      rw [RingHom.mem_ker] at hz
      exact hle (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have h_step_17208 : D.map (Ideal.Quotient.mkₐ k P) ≠ ⊥ := by
    obtain ⟨d, h_step_45764, hdP⟩ : ∃ d ∈ D, d ∉ P := by
      by_contra hc
      push Not at hc
      exact aux_sym_8036 (le_antisymm hle hc)
    intro hb
    have : Ideal.Quotient.mkₐ k P d ∈ D.map (Ideal.Quotient.mkₐ k P) := Ideal.mem_map_of_mem _ h_step_45764
    rw [hb, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk] at this
    exact hdP (Ideal.Quotient.eq_zero_iff_mem.mp this)
  have h := lt_of_ideal_lem_4 hA _ h_step_17208
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ k hle).trdeg_eq] at h

theorem aux_le_lem_3211 {k : Type} [Field k] (aux_sym_8460 : AuxStruct217 k) :
    Algebra.trdeg k (aux_sym_8460.R ⧸ aux_sym_8460.I) ≤ aux_sym_8460.n := by
  have hprime := aux_sym_8460.prime
  let s : Set (aux_sym_8460.R ⧸ aux_sym_8460.I) := Set.range fun a : Fin aux_sym_8460.n => Ideal.Quotient.mk aux_sym_8460.I (X (Sum.inl a))
  let aux_sym_7833 := Algebra.adjoin k s
  have hgen : ∀ i : aux_sym_8460.ι, IsIntegral aux_sym_7833 (Ideal.Quotient.mk aux_sym_8460.I (X i)) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := aux_sym_7833) (x := ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
    · obtain ⟨χ, h_step_16576, hχ⟩ := aux_sym_8460.integral j
      let φ : MvPolynomial (Fin aux_sym_8460.n) k →+* aux_sym_7833 :=
        (MvPolynomial.aeval fun a : Fin aux_sym_8460.n => (⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : aux_sym_7833)).toRingHom
      have hφ : (algebraMap aux_sym_7833 (aux_sym_8460.R ⧸ aux_sym_8460.I)).comp φ =
          (Ideal.Quotient.mk aux_sym_8460.I).comp (rename Sum.inl : MvPolynomial (Fin aux_sym_8460.n) k →ₐ[k] aux_sym_8460.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [φ]
          rfl
        · intro a
          simp [φ]
      refine ⟨χ.map φ, h_step_16576.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hχ
  have hint : Algebra.IsIntegral aux_sym_7833 (aux_sym_8460.R ⧸ aux_sym_8460.I) := by
    constructor
    intro z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk aux_sym_8460.I (C c) = algebraMap aux_sym_7833 (aux_sym_8460.R ⧸ aux_sym_8460.I) (algebraMap k aux_sym_7833 c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add P Q hP hQ => rw [map_add]; exact hP.add hQ
    | mul_X P i hP => rw [map_mul]; exact hP.mul (hgen i)
  have : Algebra.IsAlgebraic aux_sym_7833 (aux_sym_8460.R ⧸ aux_sym_8460.I) := inferInstance
  calc Algebra.trdeg k (aux_sym_8460.R ⧸ aux_sym_8460.I) ≤ Cardinal.mk s := Algebra.IsAlgebraic.trdeg_le_cardinalMk k s
    _ ≤ Cardinal.mk (Fin aux_sym_8460.n) := Cardinal.mk_range_le
    _ = aux_sym_8460.n := Cardinal.mk_fin _

theorem ideal_mem_lem_46 {k : Type} [Field k] (aux_sym_8460 : AuxStruct217 k) {f : aux_sym_8460.R} (hf : f ∉ aux_sym_8460.I) {D : Ideal aux_sym_8460.R}
    (hD : aux_sym_8460.AuxNs190 D) (h_step_9062 : f ∈ D) : D ∈ (aux_sym_8460.I ⊔ Ideal.span {f}).minimalPrimes := by
  obtain ⟨h_step_13365, hID, aux_sym_6778⟩ := hD
  refine ⟨⟨h_step_13365, sup_le hID ((Ideal.span_singleton_le_iff_mem D).mpr h_step_9062)⟩, ?_⟩
  rintro P ⟨hPp, hIP⟩ h_step_49761
  by_contra h_step_42762
  have aux_sym_8036 : P ≠ D := fun h => h_step_42762 (h ▸ le_refl P)
  have h_step_55625 : aux_sym_8460.I ≤ P := le_trans le_sup_left hIP
  have hfP : f ∈ P := hIP (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  have hne' : aux_sym_8460.I ≠ P := fun h => hf (h ▸ hfP)
  have hp := aux_sym_8460.prime
  have h1 := mvpoly_lt_of_ideal_lem_3 h_step_49761 aux_sym_8036
  have h2 := mvpoly_lt_of_ideal_lem_3 h_step_55625 hne'
  have h3 := aux_le_lem_3211 aux_sym_8460
  have hc : Algebra.trdeg k (aux_sym_8460.R ⧸ P) < Cardinal.aleph0 := lt_of_lt_of_le h2 (le_trans h3 (Cardinal.natCast_lt_aleph0).le)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp hc
  have hc' : Algebra.trdeg k (aux_sym_8460.R ⧸ D) < Cardinal.aleph0 := lt_trans h1 hc
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp hc'
  have aux_sym_1661 : Algebra.trdeg k (aux_sym_8460.R ⧸ aux_sym_8460.I) < Cardinal.aleph0 := lt_of_le_of_lt h3 (Cardinal.natCast_lt_aleph0)
  obtain ⟨c, hcc⟩ := Cardinal.lt_aleph0.mp aux_sym_1661
  rw [ha, hb] at h1
  rw [hb, hcc] at h2
  rw [hcc] at h3
  rw [ha] at aux_sym_6778
  norm_cast at h1 h2 h3 aux_sym_6778
  omega

theorem ideal_mem_lem_10 {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (aux_sym_8460 : AuxStruct217 k) {f : aux_sym_8460.R}
    (hf : f ∉ aux_sym_8460.I) : ∃ g ∈ Ideal.span {Δ : aux_sym_8460.R | ∃ (u : Fin aux_sym_8460.n → aux_sym_8460.R) (θ : aux_sym_8460.R) (N : ℕ), AuxStruct121 aux_sym_8460.I u θ Δ N},
      ∀ D, aux_sym_8460.AuxNs190 D → f ∈ D → g ∉ D := by
  classical
  set T : Set aux_sym_8460.R := {Δ : aux_sym_8460.R | ∃ (u : Fin aux_sym_8460.n → aux_sym_8460.R) (θ : aux_sym_8460.R) (N : ℕ), AuxStruct121 aux_sym_8460.I u θ Δ N}
  set Qs : Set (Ideal aux_sym_8460.R) := {D | D ∈ (aux_sym_8460.I ⊔ Ideal.span {f}).minimalPrimes ∧ aux_sym_8460.AuxNs190 D}
  have hQs : Qs.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (aux_sym_8460.I ⊔ Ideal.span {f})).subset fun D hD => hD.1
  have hnot : ∀ D ∈ Qs, ¬ Ideal.span T ≤ D := by
    intro D hD hle
    obtain ⟨u, θ, Δ, N, hch, hΔ⟩ := aux_lem_5001 aux_sym_8460 hD.2
    exact hΔ (hle (Ideal.subset_span ⟨u, θ, N, hch⟩))
  have hav : ∃ g ∈ Ideal.span T, ∀ D ∈ Qs, g ∉ D := by
    by_contra hc
    push Not at hc
    have hsub : (Ideal.span T : Set aux_sym_8460.R) ⊆ ⋃ D ∈ (hQs.toFinset : Set (Ideal aux_sym_8460.R)), (id D : Set aux_sym_8460.R) := by
      intro z hz
      obtain ⟨D, hD, h_step_11302⟩ := hc z hz
      exact Set.mem_biUnion (by simpa using hD) h_step_11302
    obtain ⟨D, hD, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun D hD _ _ => (by simpa using hD : D ∈ Qs).2.1)).mp hsub
    exact hnot D (by simpa using hD) hle
  obtain ⟨g, hg, h_step_234⟩ := hav
  exact ⟨g, hg, fun D hD h_step_9062 => h_step_234 D ⟨ideal_mem_lem_46 aux_sym_8460 hf hD h_step_9062, hD⟩⟩

theorem mvpoly_ideal_mem_lem_11 {κ σ : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {Δ : MvPolynomial σ κ}
    (h : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), AuxStruct121 J u θ Δ N)
    (c : FractionRing (MvPolynomial σ κ ⧸ J)) (hc : IsIntegral (MvPolynomial σ κ ⧸ J) c) :
    Ideal.Quotient.mk J Δ • c ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
  let y : σ → (FractionRing (MvPolynomial σ κ ⧸ J)) := fun i => algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J (X i))
  have h_step_49800 : ∀ P, MvPolynomial.aeval y P = algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J P) := by
    intro P
    have e : (IsScalarTower.toAlgHom κ (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).comp (Ideal.Quotient.mkₐ κ J) = MvPolynomial.aeval y :=
      MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.aeval_X]; rfl
    rw [← e]
    rfl
  have hidl : aux_sym_407 κ y = J := by
    ext P
    rw [aux_sym_407, RingHom.mem_ker, h_step_49800,
      IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hadj : ∀ z, z ∈ Algebra.adjoin κ (Set.range y) ↔ z ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
    intro z
    rw [Algebra.adjoin_range_eq_range_aeval]
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨Ideal.Quotient.mk J P, (h_step_49800 P).symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨P, h_step_49800 P⟩
  have hcF : c ∈ IntermediateField.adjoin κ (Set.range y) := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := (MvPolynomial σ κ ⧸ J)) c
    have hs : ∀ x : (MvPolynomial σ κ ⧸ J), algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) x ∈ IntermediateField.adjoin κ (Set.range y) := fun x =>
      IntermediateField.algebra_adjoin_le_adjoin κ _ ((hadj _).mpr ⟨x, rfl⟩)
    exact div_mem (hs a) (hs b)
  have h_step_51065 : IsIntegral (Algebra.adjoin κ (Set.range y)) c := by
    let φ : (MvPolynomial σ κ ⧸ J) →+* Algebra.adjoin κ (Set.range y) :=
      (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).codRestrict (Algebra.adjoin κ (Set.range y)) (fun b => (hadj _).mpr ⟨b, rfl⟩)
    exact IsIntegral.map_of_comp_eq φ (RingHom.id (FractionRing (MvPolynomial σ κ ⧸ J))) (RingHom.ext fun b => rfl) hc
  obtain ⟨n, u, θ, N, hC⟩ := h
  have key := (hC.aux_decl_449 hidl).2 c hcF h_step_51065
  rw [h_step_49800] at key
  obtain ⟨b, hb⟩ := (hadj _).mp key
  exact ⟨b, by rw [hb, Algebra.smul_def]⟩

theorem mvpoly_of_ideal_finset_lem {κ σ ι : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {f g : MvPolynomial σ κ} (hf : f ∉ J)
    (hfC : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), AuxStruct121 J u θ f N)
    (s : Finset ι) (a Δ : ι → MvPolynomial σ κ)
    (hΔ : ∀ i ∈ s, ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), AuxStruct121 J u θ (Δ i) N)
    (hg : g = ∑ i ∈ s, a i * Δ i)
    (hreg : ∀ b, g * b ∈ J ⊔ Ideal.span {f} → b ∈ J ⊔ Ideal.span {f}) :
    IsIntegrallyClosed (MvPolynomial σ κ ⧸ J) := by
  refine of_alg_hom_lem_121 (K := FractionRing (MvPolynomial σ κ ⧸ J)) (f := Ideal.Quotient.mk J f) (g := Ideal.Quotient.mk J g)
    (fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mp h)) (fun c hc => ⟨mvpoly_ideal_mem_lem_11 J hfC c hc, ?_⟩) ?_
  · rw [hg, map_sum, Finset.sum_smul]
    refine Subring.sum_mem _ fun i hi => ?_
    obtain ⟨b, hb⟩ := mvpoly_ideal_mem_lem_11 J (hΔ i hi) c hc
    refine ⟨Ideal.Quotient.mk J (a i) * b, ?_⟩
    rw [map_mul, map_mul, mul_smul, ← hb, Algebra.smul_def]
  · intro x hx
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hy
    have h1 : g * x' ∈ J ⊔ Ideal.span {f} := by
      have : g * x' = (g * x' - f * y') + f * y' := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hy)
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)))
    obtain ⟨j, hj, z, hz, h_step_14654⟩ := Submodule.mem_sup.mp (hreg x' h1)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨Ideal.Quotient.mk J r, ?_⟩
    rw [← h_step_14654, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add, map_mul, mul_comm]

theorem mvpoly_lem_53 : AuxNs152 fun V => IsIntegrallyClosed (MvPolynomial S.ι (aux_sym_8642 V) ⧸ aux_sym_10481 S V) := by
  classical
  obtain ⟨θ, f, N, e, hch, -⟩ := aux_lem_7012 S 0
  have hf : f ∉ S.I := hch.ne
  obtain ⟨g, h_step_3337, hg⟩ := ideal_mem_lem_10 S.toAuxStruct217 hf
  have hcol := ideal_mem_lem_12 S.toAuxStruct217 hf hg
  obtain ⟨aux_sym_8380, aux_sym_4786, h_step_47413⟩ := Submodule.mem_span_finite_of_mem_span h_step_3337
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp h_step_47413
  have h_step_19614 : ∀ t : aux_sym_8380, ∃ (u : Fin S.n → S.R) (θ : S.R) (N : ℕ), AuxStruct121 S.I u θ (t : S.R) N := fun t => aux_sym_4786 t.2
  choose u θ' N' h_step_21128 using h_step_19614
  obtain ⟨m, hm, H⟩ := ((((((aux_lem_31079 S).aux_decl_400 (of_mvpoly_ideal_lem_8 hf)).aux_decl_400 (AuxStruct121.aux_sym_27 hch)).aux_decl_400
    (AuxNs152.all fun t : aux_sym_8380 => AuxStruct121.aux_sym_27 (h_step_21128 t))).aux_decl_400 (AuxNs152.all fun t : aux_sym_8380 => AuxNs152.aux_sym_6371 (c t))).aux_decl_400
    (AuxNs152.all fun t : aux_sym_8380 => AuxNs152.aux_sym_6371 (t : S.R))).aux_decl_400
    ((mem_of_mvpoly_ideal_lem_34 (J := S.I ⊔ Ideal.span {f}) (g := g) fun a ha => hcol a ha).aux_decl_400 (aux_lem_29565 S.I f))
  refine ⟨m, hm, fun p hp aux_sym_6094 V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hprime, -, h_step_6581⟩, h_step_49284⟩, h_step_10503⟩, hvc⟩, hvt⟩, hreg, hsup⟩ := H p hp aux_sym_6094 V hV
  rw [aux_eq_lem_14876] at hprime ⊢
  have h_step_2441 : mvpolyCoeffSumDef_10 V g = ∑ t ∈ aux_sym_8380, mvpolyCoeffSumDef_10 V (c t) * mvpolyCoeffSumDef_10 V t := by
    rw [← hc]
    simp only [smul_eq_mul]
    exact sum_eq_of_mvpoly_finset_lem_15 V aux_sym_8380 c id (fun t ht => hvc ⟨t, ht⟩) (fun t ht => hvt ⟨t, ht⟩)
  refine mvpoly_of_ideal_finset_lem (mvpolyIdealCoeffDef_3 V S.I) h_step_6581 ⟨_, _, _, _, h_step_49284⟩ aux_sym_8380 (fun t => mvpolyCoeffSumDef_10 V (c t)) (fun t => mvpolyCoeffSumDef_10 V t)
    (fun t ht => ⟨_, _, _, _, h_step_10503 ⟨t, ht⟩⟩) h_step_2441 ?_
  rw [← hsup]
  exact hreg
theorem mvpoly_eq_lem_56 {ι : Type} (V : ValuationSubring aux_sym_7787) (i : ι) :
    mvpolyCoeffSumDef_10 V (X i : MvPolynomial ι aux_sym_7787) = X i := by
  classical
  have h1 : localRingDef_8 V 1 = 1 := by
    unfold localRingDef_8
    split_ifs with h
    exacts [map_one (IsLocalRing.residue V), absurd V.one_mem h]
  unfold mvpolyCoeffSumDef_10
  simp only [support_X, Finset.sum_singleton, coeff_X, ↓reduceIte, h1]
  rfl
theorem aux_lem_22457 : AuxNs152 fun V => ∀ h : MvpolyPolyAlgHomStruct S V, (auxDef_14261 S V h).AuxNs5212 := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := aux_lem_7012 (k := aux_sym_7787) S 0
  obtain ⟨m, hm, aux_sym_3246⟩ := (AuxStruct121.aux_sym_27 hc).aux_decl_400 (AuxNs152.aux_sym_7269 (N * S.d ^ S.n))
  refine ⟨m, hm, fun p hp aux_sym_6094 V hV hg => ?_⟩
  obtain ⟨hC, hB⟩ := aux_sym_3246 p hp aux_sym_6094 V hV
  intro q hq aux_sym_2439 Ω _ _ (y : S.ι → Ω) hy
  have h_step_28198 := (hC.aux_decl_449 (Ω := Ω) (y := y) hy).1
  have h_step_55675 : (fun a : Fin S.n => aeval y (mvpolyCoeffSumDef_10 V ((bind₁ S.F)^[0] (X (Sum.inl a) : MvPolynomial S.ι aux_sym_7787)))) =
      fun a => y (Sum.inl a) := by
    funext a
    rw [Function.iterate_zero, id, mvpoly_eq_lem_56, aeval_X]
  rw [h_step_55675] at h_step_28198
  change (IntermediateField.adjoin (aux_sym_8642 V) (Set.range fun i => y (Sum.inl i))).relfinrank
    (IntermediateField.adjoin (aux_sym_8642 V) (Set.range y)) * S.d ^ S.n < q
  rw [h_step_28198]
  exact hB q hq aux_sym_2439
theorem coeff_eq_of_mvpoly_lem_46 {σ : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ aux_sym_7787) (m : σ →₀ ℕ) :
    (mvpolyCoeffSumDef_10 V P).coeff m = localRingDef_8 V (P.coeff m) := by
  classical
  unfold mvpolyCoeffSumDef_10
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm]
    unfold localRingDef_8
    simp only [zero_mem, dite_true]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem local_ring_alg_hom_eq_of_mvpoly_lem_3 {σ : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ V) :
    mvpolyCoeffSumDef_10 V (map (algebraMap V aux_sym_7787) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [coeff_eq_of_mvpoly_lem_46, coeff_map, coeff_map]
  have hm : algebraMap V aux_sym_7787 (P.coeff m) ∈ V := (P.coeff m).2
  simp only [localRingDef_8, hm, dite_true]
  rfl

theorem mvpoly_alg_hom_eq_lem_48 {σ : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ aux_sym_7787) (h : mvpolyCoeffDef_13 V P) :
    ∃ P' : MvPolynomial σ V, map (algebraMap V aux_sym_7787) P' = P := by
  have : P ∈ Set.range (map (σ := σ) (algebraMap V aux_sym_7787)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨n, -, rfl⟩ := hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem AuxNs3782.aux_sym_27 {δ J} (h : AuxNs3782 S.toAuxStruct217 δ J) : AuxNs152 fun V => mvpolyCoeffDef_13 V δ ∧ mvpolyCoeffDef_13 V J ∧
    ∀ h' : MvpolyPolyAlgHomStruct S V, AuxNs3782 (auxDef_14261 S V h') (mvpolyCoeffSumDef_10 V δ) (mvpolyCoeffSumDef_10 V J) := by
  obtain ⟨hδ, aux_sym_5952, N, r, g, c, h_step_20789, hg, hc⟩ := h
  have h1 := of_mvpoly_ideal_lem_8 (J := S.I) hδ
  have h2 := of_mvpoly_ideal_lem_8 (J := S.I) aux_sym_5952
  have h3 := AuxNs152.all fun a => AuxNs152.all fun b => AuxNs152.aux_sym_6371 (N a b)
  have h4 := AuxNs152.all fun s => AuxNs152.aux_sym_6371 (g s)
  have h5 := AuxNs152.all fun b => AuxNs152.all fun s => AuxNs152.aux_sym_6371 (c b s)
  have aux_sym_10106 := AuxNs152.all fun i => AuxNs152.aux_sym_6371 (S.F i)
  obtain ⟨m, hm, hq⟩ := ((((h1.aux_decl_400 h2).aux_decl_400 h3).aux_decl_400 h4).aux_decl_400 h5).aux_decl_400 aux_sym_10106
  refine ⟨m, hm, fun p hp aux_sym_6094 V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨h_step_9255, h_step_8133⟩, aux_sym_9072, aux_sym_8643⟩, aux_sym_8466⟩, aux_sym_9042⟩, aux_sym_5049⟩, aux_sym_7955⟩ := hq p hp aux_sym_6094 V hV
  refine ⟨h_step_9255, aux_sym_9072, fun h' => ⟨h_step_8133, aux_sym_8643, ?_⟩⟩
  obtain ⟨δ', rfl⟩ := mvpoly_alg_hom_eq_lem_48 V _ h_step_9255
  choose N' hN' using fun a b => mvpoly_alg_hom_eq_lem_48 V (N a b) (aux_sym_8466 a b)
  choose g' hg' using fun s => mvpoly_alg_hom_eq_lem_48 V (g s) (aux_sym_9042 s)
  choose c' hc' using fun b s => mvpoly_alg_hom_eq_lem_48 V (c b s) (aux_sym_5049 b s)
  choose F' hF' using fun i => mvpoly_alg_hom_eq_lem_48 V (S.F i) (aux_sym_7955 i)
  have aux_sym_2971 : N = (Matrix.of N').map (map (algebraMap V aux_sym_7787)) := by
    funext a b
    exact (hN' a b).symm
  have eg : g = fun s => map (algebraMap V aux_sym_7787) (g' s) := funext fun s => (hg' s).symm
  have aux_sym_4538 : c = fun b s => map (algebraMap V aux_sym_7787) (c' b s) := funext fun b => funext fun s => (hc' b s).symm
  subst aux_sym_2971 eg aux_sym_4538 h_step_20789
  refine ⟨(Matrix.of N').map (map (IsLocalRing.residue V)), r, fun s => map (IsLocalRing.residue V) (g' s),
    fun b s => map (IsLocalRing.residue V) (c' b s), ?_, ?_, ?_⟩
  · rw [show ((Matrix.of N').map (map (algebraMap V aux_sym_7787))).det = map (algebraMap V aux_sym_7787) (Matrix.of N').det from
      (RingHom.map_det _ _).symm]
    exact (local_ring_alg_hom_eq_of_mvpoly_lem_3 V _).trans (RingHom.map_det _ _)
  · intro s
    have hx : mvpolyCoeffSumDef_10 V (map (algebraMap V aux_sym_7787) (g' s)) ∈ aux_sym_10481 S V := Ideal.subset_span ⟨_, ⟨hg s, aux_sym_9042 s⟩, rfl⟩
    rw [local_ring_alg_hom_eq_of_mvpoly_lem_3] at hx
    exact hx
  · intro b₀ i₀
    obtain ⟨b, rfl⟩ : ∃ b : Fin S.n, b = b₀ := ⟨b₀, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i : S.ι, i = i₀ := ⟨i₀, rfl⟩
    have key := hc b i
    set E' : MvPolynomial S.ι V := δ' * pderiv i (F' (.inl b)) - Sum.elim (fun a => N' a b) (fun _ => 0) i -
      ∑ s, c' b s * pderiv i (g' s) with h_step_42058
    have hmem : map (algebraMap V aux_sym_7787) E' ∈ S.I := by
      convert key using 1
      rcases i with a | j <;> simp [E', pderiv_map, ← hF']
    have h_step_8116 : mvpolyCoeffSumDef_10 V (map (algebraMap V aux_sym_7787) E') ∈ aux_sym_10481 S V :=
      Ideal.subset_span ⟨_, ⟨hmem, fun m => by rw [coeff_map]; exact SetLike.coe_mem _⟩, rfl⟩
    rw [local_ring_alg_hom_eq_of_mvpoly_lem_3] at h_step_8116
    have e1 : mvpolyCoeffSumDef_10 V (map (algebraMap V aux_sym_7787) δ') = map (IsLocalRing.residue V) δ' := local_ring_alg_hom_eq_of_mvpoly_lem_3 V δ'
    have e2 : aux_sym_9391 S V (.inl b) = map (IsLocalRing.residue V) (F' (.inl b)) := by
      rw [aux_sym_9391, ← hF' (.inl b)]
      exact local_ring_alg_hom_eq_of_mvpoly_lem_3 V _
    show mvpolyCoeffSumDef_10 V (map (algebraMap V aux_sym_7787) δ') * pderiv i (aux_sym_9391 S V (.inl b)) -
      Sum.elim (fun a => ((Matrix.of N').map (map (IsLocalRing.residue V))) a b) (fun _ => 0) i -
      ∑ s, map (IsLocalRing.residue V) (c' b s) * pderiv i (map (IsLocalRing.residue V) (g' s)) ∈ aux_sym_10481 S V
    rw [e1, e2]
    convert h_step_8116 using 1
    rcases i with a | j <;> simp [E', pderiv_map]
theorem mvpoly_aeval_le_of_alg_hom_lem_3 {σ Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap aux_sym_7787 Ω c ∈ W) (P : MvPolynomial σ aux_sym_7787) (hP : mvpolyCoeffDef_13 V P) (y : σ → Ω) (μ : W.ValueGroup)
    (hμ : 1 ≤ μ) (hy : ∀ i, W.valuation (y i) ≤ μ) : W.valuation (aeval y P) ≤ μ ^ P.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun s hs => ?_
  rw [Valuation.map_mul]
  have h1 : W.valuation (algebraMap aux_sym_7787 Ω (P.coeff s)) ≤ 1 :=
    (W.valuation_le_one_iff _).2 (hVW _ (hP s))
  have h2 : W.valuation (∏ i ∈ s.support, y i ^ s i) ≤ μ ^ P.totalDegree := by
    rw [map_prod]
    calc ∏ i ∈ s.support, W.valuation (y i ^ s i) ≤ ∏ i ∈ s.support, μ ^ s i := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hy i) _
      _ = μ ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ P.totalDegree := pow_le_pow_right₀ hμ (MvPolynomial.le_totalDegree hs)
  calc W.valuation (algebraMap aux_sym_7787 Ω (P.coeff s)) * W.valuation (∏ i ∈ s.support, y i ^ s i)
      ≤ 1 * μ ^ P.totalDegree := mul_le_mul' h1 h2
    _ = μ ^ P.totalDegree := one_mul _

theorem aeval_mem_of_mvpoly_alg_hom_lem_3 {σ Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap aux_sym_7787 Ω c ∈ W) (P : MvPolynomial σ aux_sym_7787) (hP : mvpolyCoeffDef_13 V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    aeval y P ∈ W := by
  rw [← W.valuation_le_one_iff]
  have := mvpoly_aeval_le_of_alg_hom_lem_3 V W hVW P hP y 1 le_rfl (fun i => (W.valuation_le_one_iff _).2 (hy i))
  simpa using this

theorem le_of_mvpoly_alg_hom_lem {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap aux_sym_7787 Ω c ∈ W) (y : S.ι → Ω) (hy : S.aux_sym_7508 y) (j : Fin S.M) (e : ℕ)
    (a : ℕ → MvPolynomial (Fin S.n) aux_sym_7787) (ha : ∀ k, (a k).IsHomogeneous k) (hav : ∀ k ≤ e, mvpolyCoeffDef_13 V (a k))
    (hrel : (X (Sum.inr j) : MvPolynomial S.ι aux_sym_7787) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι aux_sym_7787) ^ l ∈ S.I)
    (μ : W.ValueGroup) (hμ : 1 ≤ μ) (hb : ∀ i, W.valuation (y (Sum.inl i)) ≤ μ) : W.valuation (y (Sum.inr j)) ≤ μ := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set x := y (Sum.inr j) with hx
  have hz : aeval y ((X (Sum.inr j) : MvPolynomial S.ι aux_sym_7787) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι aux_sym_7787) ^ l) = 0 := hy hrel
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_rename] at hz
  have hvx : 0 < W.valuation x := lt_of_le_of_lt zero_le hlt
  have hsum : W.valuation (∑ l ∈ Finset.range e, aeval (y ∘ Sum.inl) (a (e - l)) * x ^ l) < W.valuation (x ^ e) := by
    refine Valuation.map_sum_lt _ ?_ fun l hl => ?_
    · rw [map_pow]; exact pow_ne_zero _ hvx.ne'
    have hl' : l < e := Finset.mem_range.1 hl
    rw [map_mul, map_pow, map_pow]
    have hA : W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) ≤ μ ^ (e - l) :=
      (mvpoly_aeval_le_of_alg_hom_lem_3 V W hVW (a (e - l)) (hav _ (Nat.sub_le _ _)) _ μ hμ fun i => hb i).trans
        (pow_le_pow_right₀ hμ (ha (e - l)).totalDegree_le)
    have hB : μ ^ (e - l) < W.valuation x ^ (e - l) := pow_lt_pow_left₀ hlt zero_le (by omega)
    calc W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) * W.valuation x ^ l
        ≤ μ ^ (e - l) * W.valuation x ^ l := by gcongr
      _ < W.valuation x ^ (e - l) * W.valuation x ^ l := mul_lt_mul_of_pos_right hB (pow_pos hvx _)
      _ = W.valuation x ^ e := by rw [← pow_add, Nat.sub_add_cancel hl'.le]
  have := Valuation.map_add_eq_of_lt_left W.valuation hsum
  rw [hz, map_zero, map_pow] at this
  exact (pow_ne_zero _ hvx.ne') this.symm

theorem lt_of_mvpoly_alg_hom_lem_2 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap aux_sym_7787 Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) aux_sym_7787), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, mvpolyCoeffDef_13 V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι aux_sym_7787) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι aux_sym_7787) ^ l ∈ S.I)
    (h_step_30039 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι aux_sym_7787,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, mvpolyCoeffDef_13 V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι aux_sym_7787) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (y : S.ι → Ω) (hy : S.aux_sym_7508 y) (h1 : ∃ a, 1 < W.valuation (y (Sum.inl a))) :
    ∃ b, 1 < W.valuation (S.aux_sym_387 y (Sum.inl b)) := by
  obtain ⟨a0, ha0⟩ := h1
  have : Nonempty (Fin S.n) := ⟨a0⟩
  obtain ⟨a1, aux_sym_4153⟩ := Finite.exists_max fun a => W.valuation (y (Sum.inl a))
  set μ := W.valuation (y (Sum.inl a1)) with h_step_44800
  have hμ1 : 1 < μ := lt_of_lt_of_le ha0 (aux_sym_4153 a0)
  have aux_sym_3246 : ∀ i : S.ι, W.valuation (y i) ≤ μ := by
    intro i
    rcases i with i | j
    · exact aux_sym_4153 i
    · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
      exact le_of_mvpoly_alg_hom_lem S V W hVW y hy j e a ha hav hrel μ hμ1.le aux_sym_4153
  obtain ⟨N, h_step_27621, hc⟩ := h_step_30039
  obtain ⟨c, hch, h_step_8070, hrel⟩ := hc a1
  by_contra hno
  have h_step_37749 : ∀ b, W.valuation (S.aux_sym_387 y (Sum.inl b)) ≤ 1 := fun b => not_lt.1 fun hb => hno ⟨b, hb⟩
  have hz : aeval y ((X (Sum.inl a1) : MvPolynomial S.ι aux_sym_7787) ^ N - ∑ j, c j * S.F (Sum.inl j)) = 0 := hy hrel
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X] at hz
  have heq : y (Sum.inl a1) ^ N = ∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j)) := sub_eq_zero.1 hz
  have hle : W.valuation (∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) := by
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul]
    have hA : W.valuation (aeval y (c j)) ≤ μ ^ (N - S.d) :=
      (mvpoly_aeval_le_of_alg_hom_lem_3 V W hVW (c j) (h_step_8070 j) y μ hμ1.le aux_sym_3246).trans
        (pow_le_pow_right₀ hμ1.le (hch j).totalDegree_le)
    have hB : W.valuation (aeval y (S.F (Sum.inl j))) ≤ 1 := h_step_37749 j
    calc W.valuation (aeval y (c j)) * W.valuation (aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) * 1 := by gcongr
      _ = μ ^ (N - S.d) := mul_one _
  rw [← heq, map_pow] at hle
  have h2 := S.two_le
  have hlt : μ ^ (N - S.d) < μ ^ N := pow_lt_pow_right₀ hμ1 (by omega)
  exact absurd hle (not_le.2 hlt)

theorem mem_of_mvpoly_alg_hom_lem_4 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap aux_sym_7787 Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) aux_sym_7787), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, mvpolyCoeffDef_13 V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι aux_sym_7787) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι aux_sym_7787) ^ l ∈ S.I)
    (h_step_30039 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι aux_sym_7787,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, mvpolyCoeffDef_13 V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι aux_sym_7787) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (w : S.ι → Ω) (hw : S.aux_sym_7508 w) (l : ℕ) (ht : ∀ a, S.aux_sym_387^[l] w (Sum.inl a) ∈ W) : ∀ i, w i ∈ W := by
  have key : ∀ (m : ℕ) (y : S.ι → Ω), S.aux_sym_7508 y → (∃ a, 1 < W.valuation (y (Sum.inl a))) →
      ∃ b, 1 < W.valuation (S.aux_sym_387^[m] y (Sum.inl b)) := by
    intro m
    induction m with
    | zero => intro y _ h; simpa using h
    | succ m ih =>
      intro y hy h
      rw [Function.iterate_succ_apply]
      exact ih _ (AuxStruct217.aux_sym_7508.aux_sym_387 hy) (lt_of_mvpoly_alg_hom_lem_2 S V W hVW hint h_step_30039 y hy h)
  have hinl : ∀ a, W.valuation (w (Sum.inl a)) ≤ 1 := by
    intro a
    by_contra ha
    obtain ⟨b, hb⟩ := key l w hw ⟨a, not_le.1 ha⟩
    exact absurd ((W.valuation_le_one_iff _).2 (ht b)) (not_le.2 hb)
  intro i
  rw [← W.valuation_le_one_iff]
  rcases i with i | j
  · exact hinl i
  · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
    exact le_of_mvpoly_alg_hom_lem S V W hVW w hw j e a ha hav hrel 1 le_rfl hinl


theorem of_mvpoly_aeval_lem_27 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (T : AuxStruct217 k) (z : T.ι → Ω) (hz : T.aux_sym_7508 z)
    (hi : ∀ Q : MvPolynomial (Fin T.n) k, aeval (fun a => z (Sum.inl a)) Q = 0 → Q = 0) : T.AuxStruct27 z := by
  have := T.prime
  let _ : Algebra (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) :=
    ((Ideal.Quotient.mk T.I).comp (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom).toAlgebra
  have hA : ∀ Q : MvPolynomial (Fin T.n) k, algebraMap (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) Q =
      Ideal.Quotient.mk T.I (rename Sum.inl Q) := fun Q => by
    rw [RingHom.algebraMap_toAlgebra]; rfl
  have : Algebra.IsIntegral (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have h : Ideal.Quotient.mk T.I (C c) = algebraMap (MvPolynomial (Fin T.n) k) _ (C c) := by
        rw [hA, rename_C]
      rw [h]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]; refine hp.mul ?_
      rcases i with a | j
      · have h : Ideal.Quotient.mk T.I (X (Sum.inl a)) = algebraMap (MvPolynomial (Fin T.n) k) _ (X a) := by
          rw [hA, rename_X]
        rw [h]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := T.integral j
        refine ⟨χ, hm, ?_⟩
        have h := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom
          (Ideal.Quotient.mk T.I) (X (Sum.inr j))
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hχ] at h
        rw [RingHom.algebraMap_toAlgebra]
        exact h.symm
  let f : (MvPolynomial T.ι k ⧸ T.I) →+* Ω := Ideal.Quotient.lift T.I (aeval z : MvPolynomial T.ι k →ₐ[k] Ω).toRingHom
    (fun a ha => (RingHom.mem_ker).1 (hz ha))
  have hf : ∀ P, f (Ideal.Quotient.mk T.I P) = aeval z P := fun P => by
    simp only [f, Ideal.Quotient.lift_mk]; rfl
  have aux_sym_5952 : RingHom.ker f = ⊥ := by
    apply Ideal.eq_bot_of_under_eq_bot (R := MvPolynomial (Fin T.n) k)
    rw [eq_bot_iff]
    intro Q hQ
    have hQ' : f (algebraMap (MvPolynomial (Fin T.n) k) _ Q) = 0 := (RingHom.mem_ker).1 hQ
    rw [hA, hf, aeval_rename] at hQ'
    exact (Ideal.mem_bot).2 (hi Q hQ')
  refine le_antisymm (fun P hP => ?_) hz
  have h0 : f (Ideal.Quotient.mk T.I P) = 0 := by rw [hf]; exact (RingHom.mem_ker).1 hP
  have h1 : Ideal.Quotient.mk T.I P ∈ RingHom.ker f := (RingHom.mem_ker).2 h0
  rw [aux_sym_5952, Ideal.mem_bot] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1


theorem aux_eq_zero_lem_1929 (V : ValuationSubring aux_sym_7787) : localRingDef_8 V 0 = 0 := by
  unfold localRingDef_8
  split_ifs with h
  · exact map_zero _
  · rfl

theorem local_ring_eq_lem_26 (V : ValuationSubring aux_sym_7787) (c : V) : localRingDef_8 V (c : aux_sym_7787) = IsLocalRing.residue V c := by
  unfold localRingDef_8
  split_ifs with h
  · rfl
  · exact absurd c.2 h

theorem local_ring_eq_lem_12 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : W) :
    localRingDef_4 W (x : Ω) = IsLocalRing.residue W x := by
  unfold localRingDef_4
  split_ifs with h
  · rfl
  · exact absurd x.2 h

theorem aux_iff_lem_1561 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : Ω) (hx : x ∈ W) :
    localRingDef_4 W x = 0 ↔ W.valuation x < 1 := by
  rw [show x = ((⟨x, hx⟩ : W) : Ω) from rfl, local_ring_eq_lem_12, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]

theorem coeff_eq_of_mvpoly_lem_13 {σ : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ aux_sym_7787) (m : σ →₀ ℕ) :
    (mvpolyCoeffSumDef_10 V P).coeff m = localRingDef_8 V (P.coeff m) := by
  classical
  unfold mvpolyCoeffSumDef_10
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, aux_eq_zero_lem_1929]

theorem mvpoly_eq_lem_207 {σ : Type} (V : ValuationSubring aux_sym_7787) (Q : MvPolynomial σ (aux_sym_8642 V)) :
    ∃ P : MvPolynomial σ aux_sym_7787, mvpolyCoeffDef_13 V P ∧ mvpolyCoeffSumDef_10 V P = Q := by
  classical
  have hs : ∀ r : aux_sym_8642 V, ∃ c : V, IsLocalRing.residue V c = r := fun r => IsLocalRing.residue_surjective r
  choose L hL using hs
  refine ⟨∑ m ∈ Q.support, monomial m ((L (Q.coeff m) : V) : aux_sym_7787), ?_, ?_⟩
  · intro m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact (L _).2
    · exact V.zero_mem
  · ext m
    rw [coeff_eq_of_mvpoly_lem_13, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rw [local_ring_eq_lem_26, hL]
    · rw [aux_eq_zero_lem_1929]
      exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem aeval_eval_eq_of_mvpoly_lem_70 {σ Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (W : ValuationSubring Ω)
    (φ : aux_sym_8642 V →+* IsLocalRing.ResidueField W)
    (hφ : ∀ c ∈ V, algebraMap aux_sym_7787 Ω c ∈ W ∧ φ (localRingDef_8 V c) = localRingDef_4 W (algebraMap aux_sym_7787 Ω c))
    (P : MvPolynomial σ aux_sym_7787) (hP : mvpolyCoeffDef_13 V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    eval₂ φ (fun i => localRingDef_4 W (y i)) (mvpolyCoeffSumDef_10 V P) = localRingDef_4 W (aeval y P) := by
  classical
  have hx : aeval y P = ((∑ m ∈ P.support, (⟨algebraMap aux_sym_7787 Ω (P.coeff m), (hφ _ (hP m)).1⟩ : W) *
      ∏ i ∈ m.support, (⟨y i, hy i⟩ : W) ^ m i : W) : Ω) := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    push_cast
    rfl
  rw [hx, local_ring_eq_lem_12]
  unfold mvpolyCoeffSumDef_10
  rw [map_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial, map_mul, map_prod]
  congr 1
  · exact (hφ _ (hP m)).2.trans (local_ring_eq_lem_12 W ⟨_, (hφ _ (hP m)).1⟩)
  · unfold Finsupp.prod
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    exact congrArg (· ^ m i) (local_ring_eq_lem_12 W ⟨y i, hy i⟩)
theorem of_mvpoly_finset_lem_11 (V : ValuationSubring aux_sym_7787) (h : MvpolyPolyAlgHomStruct S V) {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω]
    (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ) (hw : S.aux_sym_7508 w)
    (hG : aevalDef_14 V W (fun a => S.aux_sym_387^[l] w (.inl a)))
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) aux_sym_7787), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, mvpolyCoeffDef_13 V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι aux_sym_7787) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι aux_sym_7787) ^ l ∈ S.I)
    (h_step_30039 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι aux_sym_7787,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, mvpolyCoeffDef_13 V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι aux_sym_7787) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I) :
    AuxNs5237 S V W w := by
  classical
  have := aux_lem_23617 V
  have hC : ∀ c ∈ V, algebraMap aux_sym_7787 Ω c ∈ W ∧ (W.valuation (algebraMap aux_sym_7787 Ω c) < 1 ↔ localRingDef_8 V c = 0) := by
    intro c hc
    have h_step_41242 : mvpolyCoeffDef_13 V (C c : MvPolynomial (Fin S.n) aux_sym_7787) := by
      intro m
      rw [coeff_C]
      split_ifs
      · exact hc
      · exact V.zero_mem
    obtain ⟨h1, h2⟩ := hG _ h_step_41242
    rw [aeval_C] at h1 h2
    refine ⟨h1, h2.trans ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · have := congrArg (fun Q => Q.coeff 0) h0
      simpa [coeff_eq_of_mvpoly_lem_13] using this
    · ext m
      rw [coeff_eq_of_mvpoly_lem_13, coeff_C]
      split_ifs
      · simp [h0]
      · simp [aux_eq_zero_lem_1929]
  have hVW : ∀ c ∈ V, algebraMap aux_sym_7787 Ω c ∈ W := fun c hc => (hC c hc).1
  have h_step_16462 : ∀ i, w i ∈ W := by
    refine mem_of_mvpoly_alg_hom_lem_4 S V W hVW hint h_step_30039 w hw l fun a => ?_
    have h_step_41242 : mvpolyCoeffDef_13 V (X a : MvPolynomial (Fin S.n) aux_sym_7787) := by
      intro m
      rw [show (X a : MvPolynomial (Fin S.n) aux_sym_7787) = monomial (Finsupp.single a 1) 1 from rfl, coeff_monomial]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    simpa using (hG _ h_step_41242).1
  let h_step_35953 : V →+* W := ((algebraMap aux_sym_7787 Ω).comp V.subtype).codRestrict W fun c => hVW c c.2
  let φ : aux_sym_8642 V →+* IsLocalRing.ResidueField W :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal V) ((IsLocalRing.residue W).comp h_step_35953) fun c hc => by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      refine ((hC c c.2).2).2 ?_
      rw [local_ring_eq_lem_26, IsLocalRing.residue_eq_zero_iff]
      exact hc
  have hφ : ∀ c ∈ V, algebraMap aux_sym_7787 Ω c ∈ W ∧ φ (localRingDef_8 V c) = localRingDef_4 W (algebraMap aux_sym_7787 Ω c) := by
    intro c hc
    refine ⟨hVW c hc, ?_⟩
    rw [show c = ((⟨c, hc⟩ : V) : aux_sym_7787) from rfl, local_ring_eq_lem_26]
    rw [show algebraMap aux_sym_7787 Ω ((⟨c, hc⟩ : V) : aux_sym_7787) = ((h_step_35953 ⟨c, hc⟩ : W) : Ω) from rfl, local_ring_eq_lem_12]
    rfl
  let _ : Algebra (aux_sym_8642 V) (IsLocalRing.ResidueField W) := φ.toAlgebra
  have aux_sym_6304 : ∀ {σ : Type} (P : MvPolynomial σ aux_sym_7787), mvpolyCoeffDef_13 V P → ∀ y : σ → Ω, (∀ i, y i ∈ W) →
      aeval (fun i => localRingDef_4 W (y i)) (mvpolyCoeffSumDef_10 V P) = localRingDef_4 W (aeval y P) := by
    intro σ P hP y hy
    rw [aeval_def, RingHom.algebraMap_toAlgebra]
    exact aeval_eval_eq_of_mvpoly_lem_70 V W φ hφ P hP y hy
  have h_step_33517 : ∀ j i, S.aux_sym_387^[j] w i ∈ W := by
    intro j
    induction j with
    | zero => simpa using h_step_16462
    | succ j ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact aeval_mem_of_mvpoly_alg_hom_lem_3 V W hVW _ (h.coef i) _ ih
  let T := auxDef_14261 S V h
  let aux_sym_9191 : T.ι → IsLocalRing.ResidueField W := fun i => localRingDef_4 W (w i)
  have h_step_25556 : ∀ j, T.aux_sym_387^[j] aux_sym_9191 = fun i => localRingDef_4 W (S.aux_sym_387^[j] w i) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext i
      exact aux_sym_6304 (S.F i) (h.coef i) _ (h_step_33517 j)
  have h_step_23016 : T.aux_sym_7508 aux_sym_9191 := by
    show aux_sym_10481 S V ≤ aux_sym_407 (aux_sym_8642 V) aux_sym_9191
    refine Ideal.span_le.2 ?_
    rintro _ ⟨Q, ⟨h_step_38780, h_step_37018⟩, rfl⟩
    show aeval (fun i => localRingDef_4 W (w i)) (mvpolyCoeffSumDef_10 V Q) = 0
    rw [aux_sym_6304 Q h_step_37018 w h_step_16462, (RingHom.mem_ker).1 (hw h_step_38780)]
    exact (aux_iff_lem_1561 W 0 W.zero_mem).2 (by simp)
  have h_step_15691 : ∀ j, T.aux_sym_7508 (T.aux_sym_387^[j] aux_sym_9191) := by
    intro j
    induction j with
    | zero => exact h_step_23016
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact AuxStruct217.aux_sym_7508.aux_sym_387 ih
  have h_step_7652 : T.AuxStruct27 (T.aux_sym_387^[l] aux_sym_9191) := by
    refine of_mvpoly_aeval_lem_27 T _ (h_step_15691 l) fun Q hQ => ?_
    obtain ⟨P, h_step_9001, rfl⟩ := mvpoly_eq_lem_207 V Q
    refine ((hG P h_step_9001).2).1 ?_
    have hz := aux_sym_6304 P h_step_9001 (fun a => S.aux_sym_387^[l] w (.inl a)) fun a => h_step_33517 l _
    rw [h_step_25556 l] at hQ
    exact (aux_iff_lem_1561 W _ (aeval_mem_of_mvpoly_alg_hom_lem_3 V W hVW P h_step_9001 _ fun a => h_step_33517 l _)).1 (hz.symm.trans hQ)
  have h_step_17875 : T.AuxStruct27 aux_sym_9191 := by
    have key : ∀ j (y : T.ι → IsLocalRing.ResidueField W), T.aux_sym_7508 y → T.AuxStruct27 (T.aux_sym_387^[j] y) → T.AuxStruct27 y := by
      intro j
      induction j with
      | zero => intro y _ hy; exact hy
      | succ j ih =>
        intro y hy hg
        rw [Function.iterate_succ_apply] at hg
        exact (AuxStruct217.aux_iff_lem_1917 T hy).1 (ih _ (AuxStruct217.aux_sym_7508.aux_sym_387 hy) hg)
    exact key l aux_sym_9191 h_step_23016 h_step_7652
  refine ⟨h_step_16462, fun P hP => ⟨fun hlt => ?_, fun hmem => ?_⟩⟩
  · have h0 : aeval (fun i => localRingDef_4 W (w i)) (mvpolyCoeffSumDef_10 V P) = 0 := by
      rw [aux_sym_6304 P hP w h_step_16462]
      exact (aux_iff_lem_1561 W _ (aeval_mem_of_mvpoly_alg_hom_lem_3 V W hVW P hP w h_step_16462)).2 hlt
    have h1 : mvpolyCoeffSumDef_10 V P ∈ aux_sym_407 (aux_sym_8642 V) aux_sym_9191 := (RingHom.mem_ker).2 h0
    rw [h_step_17875] at h1
    exact h1
  · have h1 : aeval (fun i => localRingDef_4 W (w i)) (mvpolyCoeffSumDef_10 V P) = 0 := (RingHom.mem_ker).1 (h_step_23016 hmem)
    rw [aux_sym_6304 P hP w h_step_16462] at h1
    exact (aux_iff_lem_1561 W _ (aeval_mem_of_mvpoly_alg_hom_lem_3 V W hVW P hP w h_step_16462)).1 h1

theorem aux_lem_25229 : AuxNs152 fun V => MvpolyPolyAlgHomStruct S V → ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ),
    S.aux_sym_7508 w → aevalDef_14 V W (fun a => S.aux_sym_387^[l] w (.inl a)) → AuxNs5237 S V W w := by
  obtain ⟨_, h_step_12817, h_step_36487⟩ := aux_lem_28026 S
  choose e a ha hrel using h_step_12817
  obtain ⟨N, hN, hc⟩ := h_step_36487
  choose c hch h_step_36709 using hc
  have h1 : AuxNs152 fun V => ∀ j : Fin S.M, ∀ k : Fin (e j + 1), mvpolyCoeffDef_13 V (a j k) :=
    AuxNs152.all (q := fun j V => ∀ k : Fin (e j + 1), mvpolyCoeffDef_13 V (a j k)) fun j =>
      AuxNs152.all (q := fun (k : Fin (e j + 1)) V => mvpolyCoeffDef_13 V (a j k)) fun k => AuxNs152.aux_sym_6371 _
  have h2 : AuxNs152 fun V => ∀ i : Fin S.n, ∀ j : Fin S.n, mvpolyCoeffDef_13 V (c i j) :=
    AuxNs152.all (q := fun i V => ∀ j : Fin S.n, mvpolyCoeffDef_13 V (c i j)) fun i =>
      AuxNs152.all (q := fun j V => mvpolyCoeffDef_13 V (c i j)) fun j => AuxNs152.aux_sym_6371 _
  obtain ⟨m, hm, hq⟩ := AuxNs152.aux_decl_400 h1 h2
  refine ⟨m, hm, fun p hp aux_sym_6094 V hV h_step_52168 Ω _ _ W w l hw hG => ?_⟩
  obtain ⟨hv1, aux_sym_3543⟩ := hq p hp aux_sym_6094 V hV
  exact of_mvpoly_finset_lem_11 S V h_step_52168 W w l hw hG
    (fun j => ⟨e j, a j, ha j, fun k hk => hv1 j ⟨k, by omega⟩, hrel j⟩)
    ⟨N, hN, fun i => ⟨c i, hch i, aux_sym_3543 i, h_step_36709 i⟩⟩
theorem aux_eq_zero_lem_755 (V : ValuationSubring aux_sym_7787) : localRingDef_8 V 0 = 0 := by
  unfold localRingDef_8
  rw [dif_pos V.zero_mem]
  exact map_zero _

theorem coeff_eq_of_mvpoly_lem_57 {ι : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial ι aux_sym_7787) (m : ι →₀ ℕ) :
    (mvpolyCoeffSumDef_10 V P).coeff m = localRingDef_8 V (P.coeff m) := by
  classical
  unfold mvpolyCoeffSumDef_10
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, aux_eq_zero_lem_755]

theorem eq_of_mvpoly_lem_83 {σ τ : Type} (V : ValuationSubring aux_sym_7787) (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial σ aux_sym_7787) : mvpolyCoeffSumDef_10 V (rename f P) = rename f (mvpolyCoeffSumDef_10 V P) ∧ (mvpolyCoeffDef_13 V P → mvpolyCoeffDef_13 V (rename f P)) := by
  have key : ∀ d : τ →₀ ℕ, (∃ u : σ →₀ ℕ, u.mapDomain f = d ∧ (rename f P).coeff d = P.coeff u ∧
      (rename f (mvpolyCoeffSumDef_10 V P)).coeff d = (mvpolyCoeffSumDef_10 V P).coeff u) ∨
      ((rename f P).coeff d = 0 ∧ (rename f (mvpolyCoeffSumDef_10 V P)).coeff d = 0) := by
    intro d
    by_cases h : ∃ u : σ →₀ ℕ, u.mapDomain f = d
    · obtain ⟨u, rfl⟩ := h
      exact Or.inl ⟨u, rfl, coeff_rename_mapDomain f hf P u, coeff_rename_mapDomain f hf _ u⟩
    · push Not at h
      exact Or.inr ⟨coeff_rename_eq_zero f P d (fun u hu => absurd hu (h u)),
        coeff_rename_eq_zero f _ d (fun u hu => absurd hu (h u))⟩
  refine ⟨?_, ?_⟩
  · ext d
    rw [coeff_eq_of_mvpoly_lem_57]
    rcases key d with ⟨u, -, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, coeff_eq_of_mvpoly_lem_57]
    · rw [h1, h2, aux_eq_zero_lem_755]
  · intro hP d
    rcases key d with ⟨u, -, h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact hP u
    · rw [h1]; exact V.zero_mem

theorem AuxNs5237.of_alg_hom_lem_173 {S : aux_sym_10109 aux_sym_7787} {V} (h : MvpolyPolyAlgHomStruct S V) {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] {W : ValuationSubring Ω}
    (hW : ∀ c ∈ V, algebraMap aux_sym_7787 Ω c ∈ W) {w : S.ι → Ω} (hw : AuxNs5237 S V W w) : aevalDef_14 V W fun a => w (.inl a) := by
  intro P hP
  have he : aeval (fun a => w (.inl a)) P = aeval w (rename Sum.inl P) := by
    rw [aeval_rename]; rfl
  obtain ⟨hr, aux_sym_6589⟩ := eq_of_mvpoly_lem_83 V Sum.inl Sum.inl_injective P
  refine ⟨?_, ?_⟩
  · rw [aeval_def, eval₂_eq]
    exact sum_mem fun d _ => mul_mem (hW _ (hP d)) (prod_mem fun i _ => pow_mem (hw.1 _) _)
  · rw [he, hw.2 _ (aux_sym_6589 hP), hr]
    constructor
    · exact h.indep _
    · intro h0; rw [h0, map_zero]; exact (aux_sym_10481 S V).zero_mem
end
end aux_sym_10583
