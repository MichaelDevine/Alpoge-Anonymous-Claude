import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs
noncomputable section
variable {k K L Ω ι : Type} [Field k] [Field K] [Field L] [Field Ω]

theorem mvpoly_poly_val_ne_zero_lem [Algebra K L] (O : ValuationSubring K) (x : ι → L)
    (hx : AlgebraicIndependent K x) :
    ∃ O' : ValuationSubring L, ∀ Q : MvPolynomial ι O,
      (MvPolynomial.map (IsLocalRing.residue O) Q = 0 → O'.valuation (aeval x (MvPolynomial.map O.subtype Q)) < 1) ∧
      (MvPolynomial.map (IsLocalRing.residue O) Q ≠ 0 → O'.valuation (aeval x (MvPolynomial.map O.subtype Q)) = 1) := by
  classical
  let p : Ideal (MvPolynomial ι O) := RingHom.ker (MvPolynomial.map (IsLocalRing.residue O))
  have : p.IsPrime := RingHom.ker_isPrime _
  let φ : MvPolynomial ι O →+* L :=
    (aeval x : MvPolynomial ι K →ₐ[K] L).toRingHom.comp (MvPolynomial.map O.subtype)
  have hφ : Function.Injective φ :=
    (algebraicIndependent_iff_injective_aeval.mp hx).comp
      (MvPolynomial.map_injective _ Subtype.val_injective)
  have hunit : ∀ y : p.primeCompl, IsUnit (φ y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr fun h => y.2 ?_
    have : (y : MvPolynomial ι O) = 0 := hφ (h.trans (map_zero φ).symm)
    rw [this]
    exact p.zero_mem
  let f : Localization.AtPrime p →+* L := IsLocalization.lift (M := p.primeCompl) hunit
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hf : ∀ Q, f (algebraMap _ _ Q) = aeval x (MvPolynomial.map O.subtype Q) := fun Q =>
    IsLocalization.lift_eq (M := p.primeCompl) hunit Q
  refine ⟨A, fun Q => ⟨fun hQ => ?_, fun hQ => ?_⟩⟩
  · have h1 : algebraMap _ (Localization.AtPrime p) Q ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p Q).mpr hQ
    have h2 : f.codRestrict A.toSubring hA (algebraMap _ _ Q) ∈ IsLocalRing.maximalIdeal A := by
      intro hu
      exact h1 (isUnit_of_map_unit (f.codRestrict A.toSubring hA) _ hu)
    have h3 := (A.valuation_lt_one_iff _).mp h2
    rw [← hf]
    exact h3
  · have h1 : IsUnit (algebraMap _ (Localization.AtPrime p) Q) :=
      IsLocalization.map_units (M := p.primeCompl) _ ⟨Q, hQ⟩
    have h3 := (A.valuation_eq_one_iff _).mp (h1.map (f.codRestrict A.toSubring hA))
    rw [← hf]
    exact h3

theorem sum_eq_lem_2034 [Algebra K L] (O : ValuationSubring K) (x : ι → L) (hx : AlgebraicIndependent K x) :
    ∃ O' : ValuationSubring L, O'.comap (algebraMap K L) = O ∧ ∀ P : MvPolynomial ι K,
      O'.valuation (aeval x P) = P.support.sup fun α => O'.valuation (algebraMap K L (P.coeff α)) := by
  classical
  obtain ⟨O', h_eq_hyp_4800⟩ := mvpoly_poly_val_ne_zero_lem O x hx
  have hC : ∀ a : O, aeval x (MvPolynomial.map O.subtype (C a : MvPolynomial ι O)) = algebraMap K L a := by
    intro a
    simp
  have hle : ∀ a : O, O'.valuation (algebraMap K L a) ≤ 1 := by
    intro a
    rw [← hC a]
    by_cases h : MvPolynomial.map (IsLocalRing.residue O) (C a : MvPolynomial ι O) = 0
    · exact ((h_eq_hyp_4800 _).1 h).le
    · exact ((h_eq_hyp_4800 _).2 h).le
  have hlt : ∀ a : O, a ∈ IsLocalRing.maximalIdeal O → O'.valuation (algebraMap K L a) < 1 := by
    intro a ha
    rw [← hC a]
    apply (h_eq_hyp_4800 _).1
    rw [MvPolynomial.map_C, (IsLocalRing.residue_eq_zero_iff a).mpr ha, C_0]
  have hcomap : O'.comap (algebraMap K L) = O := by
    ext a
    rw [ValuationSubring.mem_comap]
    constructor
    · intro h
      by_contra ha
      have ha0 : a ≠ 0 := fun e => ha (e ▸ O.zero_mem)
      have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left ha
      have core_arithmetic_eq_lem_15176 : O.valuation a⁻¹ < 1 := by
        rw [map_inv₀]
        have : 1 < O.valuation a := lt_of_not_ge fun h' => ha ((O.valuation_le_one_iff a).mp h')
        exact inv_lt_one_of_one_lt₀ this
      have h2 := hlt ⟨a⁻¹, hinv⟩ ((O.valuation_lt_one_iff ⟨a⁻¹, hinv⟩).mpr core_arithmetic_eq_lem_15176)
      have h3 : O'.valuation (algebraMap K L a) ≤ 1 := (O'.valuation_le_one_iff _).mpr h
      have h4 : O'.valuation (algebraMap K L a) * O'.valuation (algebraMap K L a⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
      have h5 : O'.valuation (algebraMap K L a) * O'.valuation (algebraMap K L a⁻¹) < 1 :=
        calc _ ≤ 1 * O'.valuation (algebraMap K L a⁻¹) := by gcongr
          _ < 1 := by rw [one_mul]; exact h2
      exact absurd h4 h5.ne
    · intro h
      exact (O'.valuation_le_one_iff _).mp (hle ⟨a, h⟩)
  refine ⟨O', hcomap, fun P => ?_⟩
  by_cases hP : P = 0
  · subst hP
    simp only [map_zero, support_zero, Finset.sup_empty]
    first
      | exact bot_eq_zero'.symm
      | exact le_antisymm zero_le bot_le
  obtain ⟨α₀, hα₀, hmax⟩ := Finset.exists_max_image P.support
    (fun α => O'.valuation (algebraMap K L (P.coeff α))) (Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty]))
  have hc0 : P.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hα₀
  have hsup : (P.support.sup fun α => O'.valuation (algebraMap K L (P.coeff α))) =
      O'.valuation (algebraMap K L (P.coeff α₀)) :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun α => O'.valuation (algebraMap K L (P.coeff α))) hα₀)
  rw [hsup]
  have abs_sum_le_lem_246 : O'.valuation (algebraMap K L (P.coeff α₀)) ≠ 0 := by
    rw [Ne, map_eq_zero, map_eq_zero]
    exact hc0
  have hcoeff : ∀ α, (P.coeff α₀)⁻¹ * P.coeff α ∈ O := by
    intro α
    rw [← hcomap, ValuationSubring.mem_comap]
    apply O'.mem_of_valuation_le_one
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hα : α ∈ P.support
    · calc _ ≤ (O'.valuation (algebraMap K L (P.coeff α₀)))⁻¹ * O'.valuation (algebraMap K L (P.coeff α₀)) := by
            gcongr
            exact hmax α hα
        _ = 1 := inv_mul_cancel₀ abs_sum_le_lem_246
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      simp
  obtain ⟨Q, hQ⟩ : C (P.coeff α₀)⁻¹ * P ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    rw [coeff_C_mul]
    exact ⟨⟨_, hcoeff n⟩, rfl⟩
  have h_ne_zero_hyp_604 : Q.coeff α₀ = 1 := by
    apply Subtype.val_injective
    have := congrArg (fun R => R.coeff α₀) hQ
    simp only [coeff_map, coeff_C_mul] at this
    rw [inv_mul_cancel₀ hc0] at this
    exact this
  have hres : MvPolynomial.map (IsLocalRing.residue O) Q ≠ 0 := by
    intro h
    have := congrArg (fun R => R.coeff α₀) h
    simp [coeff_map, h_ne_zero_hyp_604] at this
  have h1 := (h_eq_hyp_4800 Q).2 hres
  rw [hQ, map_mul, aeval_C, map_mul] at h1
  rw [map_inv₀, map_inv₀] at h1
  calc O'.valuation (aeval x P)
      = O'.valuation (algebraMap K L (P.coeff α₀)) * ((O'.valuation (algebraMap K L (P.coeff α₀)))⁻¹ * O'.valuation (aeval x P)) := by
        rw [← mul_assoc, mul_inv_cancel₀ abs_sum_le_lem_246, one_mul]
    _ = O'.valuation (algebraMap K L (P.coeff α₀)) := by rw [h1, mul_one]

theorem artin_galois_exists_lem_292 (R : Subring Ω) (ξ : R →+* K) : ∃ (B : Subring Ω) (h_le_hyp_8554 : R ≤ B) (g : B →+* K),
    (∀ a : R, g (Subring.inclusion h_le_hyp_8554 a) = ξ a) ∧ ∀ (C : Subring Ω) (hBC : B ≤ C) (g' : C →+* K),
      (∀ b : B, g' (Subring.inclusion hBC b) = g b) → C ≤ B := by
  classical
  let P := {p : Subring Ω × (Ω → K) // R ≤ p.1 ∧ p.2 1 = 1 ∧
    (∀ a ∈ p.1, ∀ b ∈ p.1, p.2 (a + b) = p.2 a + p.2 b ∧ p.2 (a * b) = p.2 a * p.2 b) ∧
    ∀ a : R, p.2 a = ξ a}
  let r : P → P → Prop := fun p q => p.1.1 ≤ q.1.1 ∧ ∀ a ∈ p.1.1, q.1.2 a = p.1.2 a
  have hrefl : ∀ p, r p p := fun p => ⟨le_rfl, fun _ _ => rfl⟩
  have h_not_hyp_46 : ∀ {a b c : P}, r a b → r b c → r a c := fun hab hbc =>
    ⟨hab.1.trans hbc.1, fun x hx => (hbc.2 x (hab.1 hx)).trans (hab.2 x hx)⟩
  let base : P := ⟨(R, fun x => if h : x ∈ R then ξ ⟨x, h⟩ else 0), le_rfl, by
      show (if h : (1 : Ω) ∈ R then ξ ⟨1, h⟩ else 0) = 1
      rw [dite_eq_left R.one_mem]; exact ξ.map_one, by
      intro a ha b hb
      show (if h : a + b ∈ R then ξ ⟨a + b, h⟩ else 0) =
          (if h : a ∈ R then ξ ⟨a, h⟩ else 0) + (if h : b ∈ R then ξ ⟨b, h⟩ else 0) ∧
        (if h : a * b ∈ R then ξ ⟨a * b, h⟩ else 0) =
          (if h : a ∈ R then ξ ⟨a, h⟩ else 0) * (if h : b ∈ R then ξ ⟨b, h⟩ else 0)
      rw [dite_eq_left (R.add_mem ha hb), dite_eq_left (R.mul_mem ha hb), dite_eq_left ha, dite_eq_left hb]
      exact ⟨ξ.map_add ⟨a, ha⟩ ⟨b, hb⟩, ξ.map_mul ⟨a, ha⟩ ⟨b, hb⟩⟩, by
      intro a
      show (if h : (a : Ω) ∈ R then ξ ⟨a, h⟩ else 0) = ξ a
      rw [dite_eq_left a.2]⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (r := r) (fun c hc => by
    by_cases coeff_ne_zero_of_val_lem : c.Nonempty
    swap
    · exact ⟨base, fun a ha => (coeff_ne_zero_of_val_lem ⟨a, ha⟩).elim⟩
    obtain ⟨y, hy⟩ := coeff_ne_zero_of_val_lem
    have hdir : ∀ p ∈ c, ∀ q ∈ c, r p q ∨ r q p := by
      intro p hp q hq
      by_cases hpq : p = q
      · subst hpq; exact Or.inl (hrefl p)
      · exact hc hp hq hpq
    have h_step_hyp_57348 : ∀ p ∈ c, ∀ q ∈ c, ∃ s ∈ c, r p s ∧ r q s := by
      intro p hp q hq
      rcases hdir p hp q hq with h | h
      · exact ⟨q, hq, h, hrefl q⟩
      · exact ⟨p, hp, hrefl p, h⟩
    let U : Subring Ω :=
      { carrier := {x | ∃ p ∈ c, x ∈ p.1.1}
        mul_mem' := by
          rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
          obtain ⟨s, hs, hps, hqs⟩ := h_step_hyp_57348 p hp q hq
          exact ⟨s, hs, s.1.1.mul_mem (hps.1 ha) (hqs.1 hb)⟩
        one_mem' := ⟨y, hy, y.1.1.one_mem⟩
        add_mem' := by
          rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
          obtain ⟨s, hs, hps, hqs⟩ := h_step_hyp_57348 p hp q hq
          exact ⟨s, hs, s.1.1.add_mem (hps.1 ha) (hqs.1 hb)⟩
        zero_mem' := ⟨y, hy, y.1.1.zero_mem⟩
        neg_mem' := by
          rintro a ⟨p, hp, ha⟩
          exact ⟨p, hp, p.1.1.neg_mem ha⟩ }
    have hU : ∀ x, x ∈ U ↔ ∃ p ∈ c, x ∈ p.1.1 := fun x => Iff.rfl
    let F : Ω → K := fun x => if h : ∃ p ∈ c, x ∈ p.1.1 then h.choose.1.2 x else 0
    have hF : ∀ p ∈ c, ∀ x ∈ p.1.1, F x = p.1.2 x := by
      intro p hp x hx
      have h : ∃ p ∈ c, x ∈ p.1.1 := ⟨p, hp, hx⟩
      obtain ⟨hq, hxq⟩ := h.choose_spec
      show (if h : ∃ p ∈ c, x ∈ p.1.1 then h.choose.1.2 x else 0) = p.1.2 x
      rw [dite_eq_left h]
      rcases hdir p hp _ hq with h1 | h1
      · exact h1.2 x hx
      · exact (h1.2 x hxq).symm
    let ub : P := ⟨(U, F), fun a ha => ⟨y, hy, y.2.1 ha⟩, (hF y hy 1 y.1.1.one_mem).trans y.2.2.1, by
        intro a ha b hb
        obtain ⟨p, hp, ha⟩ := (hU a).1 ha
        obtain ⟨q, hq, hb⟩ := (hU b).1 hb
        obtain ⟨s, hs, hps, hqs⟩ := h_step_hyp_57348 p hp q hq
        have ha' := hps.1 ha
        have hb' := hqs.1 hb
        show F (a + b) = F a + F b ∧ F (a * b) = F a * F b
        rw [hF s hs _ (s.1.1.add_mem ha' hb'), hF s hs _ (s.1.1.mul_mem ha' hb'), hF s hs _ ha',
          hF s hs _ hb']
        exact s.2.2.2.1 a ha' b hb', by
        intro a
        show F a = ξ a
        rw [hF y hy a (y.2.1 a.2)]
        exact y.2.2.2.2 a⟩
    exact ⟨ub, fun p hp => ⟨fun x hx => ⟨p, hp, hx⟩, fun x hx => hF p hp x hx⟩⟩) h_not_hyp_46
  let g : m.1.1 →+* K := RingHom.mk' ⟨⟨fun b => m.1.2 b, m.2.2.1⟩, fun a b => (m.2.2.2.1 a a.2 b b.2).2⟩
    (fun a b => (m.2.2.2.1 a a.2 b b.2).1)
  refine ⟨m.1.1, m.2.1, g, fun a => m.2.2.2.2 a, ?_⟩
  intro C hBC g' hg'
  let q : P := ⟨(C, fun x => if h : x ∈ C then g' ⟨x, h⟩ else 0), m.2.1.trans hBC, by
      show (if h : (1 : Ω) ∈ C then g' ⟨1, h⟩ else 0) = 1
      rw [dite_eq_left C.one_mem]; exact g'.map_one, by
      intro a ha b hb
      show (if h : a + b ∈ C then g' ⟨a + b, h⟩ else 0) =
          (if h : a ∈ C then g' ⟨a, h⟩ else 0) + (if h : b ∈ C then g' ⟨b, h⟩ else 0) ∧
        (if h : a * b ∈ C then g' ⟨a * b, h⟩ else 0) =
          (if h : a ∈ C then g' ⟨a, h⟩ else 0) * (if h : b ∈ C then g' ⟨b, h⟩ else 0)
      rw [dite_eq_left (C.add_mem ha hb), dite_eq_left (C.mul_mem ha hb), dite_eq_left ha, dite_eq_left hb]
      exact ⟨g'.map_add ⟨a, ha⟩ ⟨b, hb⟩, g'.map_mul ⟨a, ha⟩ ⟨b, hb⟩⟩, by
      intro a
      show (if h : (a : Ω) ∈ C then g' ⟨a, h⟩ else 0) = ξ a
      rw [dite_eq_left (hBC (m.2.1 a.2))]
      exact (hg' ⟨a, m.2.1 a.2⟩).trans (m.2.2.2.2 a)⟩
  have hr : r m q := ⟨hBC, fun x hx => by
    show (if h : x ∈ C then g' ⟨x, h⟩ else 0) = m.1.2 x
    rw [dite_eq_left (hBC hx)]
    exact hg' ⟨x, hx⟩⟩
  exact (hm q hr).1

theorem artin_galois_ne_zero_lem_728 (A : Subring Ω) (f : A →+* K) : ∃ (C : Subring Ω) (hAC : A ≤ C) (f' : C →+* K),
    (∀ a : A, f' (Subring.inclusion hAC a) = f a) ∧ ∀ c : C, f' c ≠ 0 → (c : Ω)⁻¹ ∈ C := by
  have hP : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hu : ∀ y : (RingHom.ker f).primeCompl, IsUnit (f y) := by
    rintro ⟨y, hy⟩
    exact isUnit_iff_ne_zero.mpr (fun h => hy (RingHom.mem_ker.mpr h))
  refine ⟨(LocalSubring.ofPrime A (RingHom.ker f)).toSubring, LocalSubring.le_ofPrime A (RingHom.ker f),
    IsLocalization.lift (M := (RingHom.ker f).primeCompl)
      (S := (LocalSubring.ofPrime A (RingHom.ker f)).toSubring) hu, ?_, ?_⟩
  · intro a
    exact IsLocalization.lift_eq (M := (RingHom.ker f).primeCompl)
      (S := (LocalSubring.ofPrime A (RingHom.ker f)).toSubring) hu a
  · intro c hc
    have hmax : IsLocalRing.maximalIdeal (LocalSubring.ofPrime A (RingHom.ker f)).toSubring ≤
        RingHom.ker (IsLocalization.lift (M := (RingHom.ker f).primeCompl)
          (S := (LocalSubring.ofPrime A (RingHom.ker f)).toSubring) hu) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker f)
        (LocalSubring.ofPrime A (RingHom.ker f)).toSubring, Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [IsLocalization.lift_eq]
      exact RingHom.mem_ker.mp ha
    have hcu : IsUnit c := by
      by_contra h
      exact hc (RingHom.mem_ker.mp (hmax ((IsLocalRing.mem_maximalIdeal c).mpr h)))
    obtain ⟨u, hu'⟩ := hcu
    have h1 : ((u⁻¹ : _) : (LocalSubring.ofPrime A (RingHom.ker f)).toSubring) * c = 1 := by
      rw [← hu']; exact u.inv_mul
    have h2 : (((u⁻¹ : _) : (LocalSubring.ofPrime A (RingHom.ker f)).toSubring) : Ω) * (c : Ω) = 1 := by
      exact_mod_cast congrArg Subtype.val h1
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact Subtype.property _

theorem artin_galois_prop_lem_2968 (A : Subring Ω) (f : A →+* K) (hf : ∀ a : A, f a ≠ 0 → (a : Ω)⁻¹ ∈ A) :
    (RingHom.ker f).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [RingHom.mem_ker], fun J a _ ha haJ => ?_⟩
  have ha' : f a ≠ 0 := fun h => ha (RingHom.mem_ker.2 h)
  have ha0 : (a : Ω) ≠ 0 := fun h => ha' (by rw [show a = 0 from Subtype.ext h, map_zero])
  have h1 : a * ⟨_, hf a ha'⟩ = 1 := Subtype.ext (by simp [ha0])
  rw [← h1]
  exact J.mul_mem_right _ haJ

theorem artin_galois_eq_of_ideal_lem_92 [IsAlgClosed K] (A : Subring Ω) (f : A →+* K)
    (hf : ∀ a : A, f a ≠ 0 → (a : Ω)⁻¹ ∈ A) (x : Ω) (M : Ideal (Algebra.adjoin A {x}))
    (hM : M.IsMaximal) (det_exists_lem_30 : RingHom.ker f ≤ M.comap (algebraMap A (Algebra.adjoin A {x}))) :
    ∃ f' : Algebra.adjoin A {x} →+* K, ∀ a : A, f' (algebraMap A _ a) = f a := by
  classical
  let _ : (RingHom.ker f).IsMaximal := artin_galois_prop_lem_2968 A f hf
  let _ : M.IsMaximal := hM
  let _ : Field (A ⧸ RingHom.ker f) := Ideal.Quotient.field _
  let _ : Field (Algebra.adjoin A {x} ⧸ M) := Ideal.Quotient.field _
  let _ : Algebra (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M) :=
    (Ideal.quotientMap M (algebraMap A (Algebra.adjoin A {x})) det_exists_lem_30).toAlgebra
  let _ : Algebra (A ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have hφ : ∀ a : A, algebraMap (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M) (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk M (algebraMap A (Algebra.adjoin A {x}) a) := fun a => Ideal.quotientMap_mk
  have core_arithmetic_eq_lem_7230 : ∀ (s : Ω) (hs : s ∈ Algebra.adjoin A {x}), Ideal.Quotient.mk M ⟨s, hs⟩ ∈
      Algebra.adjoin (A ⧸ RingHom.ker f)
        {Ideal.Quotient.mk M (⟨x, Algebra.self_mem_adjoin_singleton A x⟩ : Algebra.adjoin A {x})} := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Algebra.subset_adjoin rfl
    | algebraMap r =>
      have := hφ r
      rw [show (⟨algebraMap A Ω r, _⟩ : Algebra.adjoin A {x}) = algebraMap A (Algebra.adjoin A {x}) r from rfl,
        ← this]
      exact Subalgebra.algebraMap_mem _ _
    | add a b ha hb iha ihb =>
      rw [show (⟨a + b, _⟩ : Algebra.adjoin A {x}) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, map_add]
      exact add_mem iha ihb
    | mul a b ha hb iha ihb =>
      rw [show (⟨a * b, _⟩ : Algebra.adjoin A {x}) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul]
      exact mul_mem iha ihb
  have htop : Algebra.adjoin (A ⧸ RingHom.ker f)
      {Ideal.Quotient.mk M (⟨x, Algebra.self_mem_adjoin_singleton A x⟩ : Algebra.adjoin A {x})} = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨⟨s, hs⟩, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact core_arithmetic_eq_lem_7230 s hs
  have : Algebra.FiniteType (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M) :=
    ⟨⟨{Ideal.Quotient.mk M (⟨x, Algebra.self_mem_adjoin_singleton A x⟩ : Algebra.adjoin A {x})},
      by rw [Finset.coe_singleton, htop]⟩⟩
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M) :=
    Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp_left fun h => (map_eq_zero _).1 h
  have := finite_of_finite_type_of_isJacobsonRing (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M)
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M) :=
    Algebra.IsAlgebraic.of_finite (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M)
  let ψ : (Algebra.adjoin A {x} ⧸ M) →ₐ[A ⧸ RingHom.ker f] K := IsAlgClosed.lift
  refine ⟨ψ.toRingHom.comp (Ideal.Quotient.mk M), fun a => ?_⟩
  change ψ (Ideal.Quotient.mk M (algebraMap A (Algebra.adjoin A {x}) a)) = f a
  rw [← hφ, ψ.commutes]
  exact RingHom.kerLift_mk f a

theorem val_iff_lem_320 [IsAlgClosed K] (R : Subring Ω) (ξ : R →+* K) : ∃ (O : ValuationSubring Ω) (h : R ≤ O.toSubring)
    (val_fld_48 : O →+* K), (∀ a : R, val_fld_48 ⟨a, h a.2⟩ = ξ a) ∧ ∀ a : O, val_fld_48 a = 0 ↔ O.valuation a < 1 := by
  obtain ⟨B, h_le_hyp_8554, g, h_eq_hyp_9244, hmax⟩ := artin_galois_exists_lem_292 R ξ
  have h_step_hyp_11710 : ∀ b : B, g b ≠ 0 → (b : Ω) ≠ 0 := fun b hb h0 => hb (by
    have : b = 0 := Subtype.ext h0
    rw [this, map_zero])
  have hinv : ∀ b : B, g b ≠ 0 → (b : Ω)⁻¹ ∈ B := by
    intro b hb
    obtain ⟨C, hBC, g', hg', hC⟩ := artin_galois_ne_zero_lem_728 B g
    exact hmax C hBC g' hg' (hC (Subring.inclusion hBC b) (by rw [hg']; exact hb))
  have hunit : ∀ b : B, g b ≠ 0 → IsUnit b := fun b hb =>
    isUnit_iff_exists_inv.mpr ⟨⟨(b : Ω)⁻¹, hinv b hb⟩, Subtype.ext (mul_inv_cancel₀ (h_step_hyp_11710 b hb))⟩
  have h_eq_hyp_2436 : (RingHom.ker g).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => by simp at h, fun J b matrix_eq_zero_lem_168 hb h_step_hyp_53618 => ?_⟩
    obtain ⟨u, rfl⟩ := hunit b hb
    have := J.mul_mem_left (↑u⁻¹ : B) h_step_hyp_53618
    rwa [Units.inv_mul] at this
  have schemes_curves_eq_lem_3492 : ∀ (y : Ω) (M : Ideal (Algebra.adjoin B {y})), M.IsMaximal →
      RingHom.ker g ≤ M.comap (algebraMap B (Algebra.adjoin B {y})) → y ∈ B := by
    intro y M hM hle
    obtain ⟨f', hf'⟩ := artin_galois_eq_of_ideal_lem_92 B g hinv y M hM hle
    have hBC : B ≤ (Algebra.adjoin B {y}).toSubring := fun b hb =>
      (Algebra.adjoin B {y}).algebraMap_mem (⟨b, hb⟩ : B)
    exact hmax _ hBC f' (fun b => hf' b) (Algebra.subset_adjoin rfl)
  have zmodDef_48 : ∀ x : Ω, x ∈ B ∨ x⁻¹ ∈ B := by
    intro x
    by_cases hx : x ∈ B
    · exact Or.inl hx
    right
    have hx0 : x ≠ 0 := fun h => hx (h ▸ B.zero_mem)
    have htop : (RingHom.ker g).map (algebraMap B (Algebra.adjoin B {x})) = ⊤ := by
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
      exact hx (schemes_curves_eq_lem_3492 x M hM (Ideal.map_le_iff_le_comap.mp hle))
    let := invertibleOfNonzero hx0
    obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top
      (R := B) x (RingHom.ker g) h_eq_hyp_2436.ne_top (top_unique (htop.ge.trans le_sup_left))
    have H : IsUnit p.leadingCoeff := by
      apply hunit
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
      rw [hp]; exact one_ne_zero
    have hint : IsIntegral B x⁻¹ :=
      ⟨.C H.unit⁻¹.1 * p, by simp [Polynomial.Monic], by simpa using .inr hpx⟩
    have : Algebra.IsIntegral B (Algebra.adjoin B {x⁻¹}) := Algebra.IsIntegral.adjoin (by simpa)
    obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
      (S := Algebra.adjoin B {x⁻¹}) (RingHom.ker g) (by
        intro b hb
        have h0 : ((algebraMap B (Algebra.adjoin B {x⁻¹}) b : Algebra.adjoin B {x⁻¹}) : Ω) = 0 := by
          rw [RingHom.mem_ker] at hb; rw [hb]; rfl
        have : b = 0 := Subtype.ext h0
        rw [this]; exact (RingHom.ker g).zero_mem)
    exact schemes_curves_eq_lem_3492 x⁻¹ Q hQ e.ge
  let O : ValuationSubring Ω := { B with mem_or_inv_mem' := zmodDef_48 }
  refine ⟨O, h_le_hyp_8554, g, h_eq_hyp_9244, fun a => ?_⟩
  rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h hu
    exact (hu.map g).ne_zero h
  · intro h_eq_hyp_2426
    by_contra h
    exact h_eq_hyp_2426 (hunit a h)

theorem ideal_inj_eq_lem_8 {B : Type} [CommRing B] (Q : Ideal B) (ψ : B →+* K)
    (h : RingHom.ker ψ = Q) :
    Function.Injective (Ideal.Quotient.lift Q ψ (fun a ha => by rw [← h] at ha; exact RingHom.mem_ker.mp ha)) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.lift_mk] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem, ← h]
  exact hy

theorem ideal_eq_of_prime_lem_22 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (Q : Ideal B) [Q.IsPrime]
    (P : Ideal A) [Q.LiesOver P] (ψ₁ ψ₂ : B →+* K) (h₁ : RingHom.ker ψ₁ = Q) (h₂ : RingHom.ker ψ₂ = Q)
    (hA : ∀ a : A, ψ₁ (algebraMap A B a) = ψ₂ (algebraMap A B a))
    (hr : ∀ b, ∃ c, ψ₂ b = ψ₁ c) (hr' : ∀ b, ∃ c, ψ₁ b = ψ₂ c) :
    ∃ f : (B ⧸ Q) ≃ₐ[A ⧸ P] (B ⧸ Q), ∀ b c : B,
      Ideal.Quotient.mk Q c = f (Ideal.Quotient.mk Q b) → ψ₁ c = ψ₂ b := by
  classical
  set φ₁ := Ideal.Quotient.lift Q ψ₁ (fun a ha => by rw [← h₁] at ha; exact RingHom.mem_ker.mp ha) with hφ₁
  set φ₂ := Ideal.Quotient.lift Q ψ₂ (fun a ha => by rw [← h₂] at ha; exact RingHom.mem_ker.mp ha) with hφ₂
  have i₁ : Function.Injective φ₁ := ideal_inj_eq_lem_8 Q ψ₁ h₁
  have i₂ : Function.Injective φ₂ := ideal_inj_eq_lem_8 Q ψ₂ h₂
  have hrange : φ₂.range = φ₁.range := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨c, hc⟩ := hr b
      exact ⟨Ideal.Quotient.mk Q c, by simp only [φ₁, φ₂, Ideal.Quotient.lift_mk]; exact hc.symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨c, hc⟩ := hr' b
      exact ⟨Ideal.Quotient.mk Q c, by simp only [φ₁, φ₂, Ideal.Quotient.lift_mk]; exact hc.symm⟩
  let e₁ : (B ⧸ Q) ≃+* φ₁.range :=
    RingEquiv.ofBijective φ₁.rangeRestrict ⟨fun x y hxy => i₁ (congrArg Subtype.val hxy), φ₁.rangeRestrict_surjective⟩
  let e₂ : (B ⧸ Q) ≃+* φ₂.range :=
    RingEquiv.ofBijective φ₂.rangeRestrict ⟨fun x y hxy => i₂ (congrArg Subtype.val hxy), φ₂.rangeRestrict_surjective⟩
  let f : (B ⧸ Q) ≃+* (B ⧸ Q) := e₂.trans ((RingEquiv.subringCongr hrange).trans e₁.symm)
  have key : ∀ y, φ₁ (f y) = φ₂ y := by
    intro y
    have h1 : e₁ (f y) = (RingEquiv.subringCongr hrange) (e₂ y) := by
      simp [f]
    calc φ₁ (f y) = ((e₁ (f y) : φ₁.range) : K) := rfl
      _ = ((RingEquiv.subringCongr hrange (e₂ y) : φ₁.range) : K) := congrArg Subtype.val h1
      _ = φ₂ y := rfl
  have hc : ∀ x : A ⧸ P, f (algebraMap (A ⧸ P) (B ⧸ Q) x) = algebraMap (A ⧸ P) (B ⧸ Q) x := by
    intro x
    apply i₁
    rw [key]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
    simp only [φ₁, φ₂]
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    exact (hA a).symm
  refine ⟨AlgEquiv.ofRingEquiv (f := f) hc, ?_⟩
  intro b c hbc
  have := key (Ideal.Quotient.mk Q b)
  rw [AlgEquiv.ofRingEquiv_apply] at hbc
  rw [← hbc] at this
  simpa only [φ₁, φ₂, Ideal.Quotient.lift_mk] using this

open scoped Polynomial in
theorem artin_galois_exists_of_nat_deg_lem [IsAlgClosed Ω] (R : Subring Ω) (ψ : integralClosure R Ω →+* K) (n : ℕ) :
    ∀ q : (integralClosure R Ω)[X], q.Monic → q.natDegree = n → ∀ x : K, (q.map ψ).IsRoot x →
      ∃ c, x = ψ c := by
  induction n with
  | zero =>
    intro q hq hn x hx
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq hn] at hx
    simp at hx
  | succ n ih =>
    intro q hq hn x hx
    have IsPolyCoeffNatDegLePred6 : (q.map (algebraMap (integralClosure R Ω) Ω)).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (hq.map _).ne_zero, hq.natDegree_map, hn]
      exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root _ IsPolyCoeffNatDegLePred6
    have h_log_height_hyp_6 : IsIntegral (integralClosure R Ω) ω := by
      refine ⟨q, hq, ?_⟩
      rwa [Polynomial.IsRoot, Polynomial.eval_map] at hω
    have h_abs_mem_hyp_8 : IsIntegral R ω := isIntegral_trans ω h_log_height_hyp_6
    let s : integralClosure R Ω := ⟨ω, h_abs_mem_hyp_8⟩
    have hs : q.IsRoot s := by
      have h1 : (q.map (algebraMap (integralClosure R Ω) Ω)).IsRoot (algebraMap _ Ω s) := hω
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply] at h1
      exact (FaithfulSMul.algebraMap_injective (integralClosure R Ω) Ω) (h1.trans (map_zero _).symm)
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hs
    have hq' : (q /ₘ (Polynomial.X - Polynomial.C s)).Monic := (Polynomial.monic_X_sub_C s).of_mul_monic_left
      (show ((Polynomial.X - Polynomial.C s) * (q /ₘ (Polynomial.X - Polynomial.C s))).Monic by rw [hfac]; exact hq)
    have hn' : (q /ₘ (Polynomial.X - Polynomial.C s)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic q (Polynomial.monic_X_sub_C s), hn, Polynomial.natDegree_X_sub_C]
      rfl
    rw [← hfac, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul] at hx
    rcases mul_eq_zero.mp hx with h0 | h0
    · refine ⟨s, ?_⟩
      simpa [sub_eq_zero] using h0
    · exact ih _ hq' hn' x h0

open scoped Polynomial in
theorem artin_galois_exists_lem_560 [IsAlgClosed Ω] (R : Subring Ω) (ψ₁ ψ₂ : integralClosure R Ω →+* K)
    (h : ∀ a : R, ψ₁ (algebraMap _ _ a) = ψ₂ (algebraMap _ _ a)) (b : integralClosure R Ω) :
    ∃ c, ψ₂ b = ψ₁ c := by
  obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := R) b
  have hc : ψ₁.comp (algebraMap R (integralClosure R Ω)) = ψ₂.comp (algebraMap R (integralClosure R Ω)) :=
    RingHom.ext h
  refine artin_galois_exists_of_nat_deg_lem R ψ₁ _ (p.map (algebraMap R (integralClosure R Ω))) (hp.map _) rfl (ψ₂ b) ?_
  rw [Polynomial.IsRoot, Polynomial.map_map, hc, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_map, ← Polynomial.hom_eval₂, hpb, map_zero]

theorem artin_galois_mem_lem_950 (R : Subring Ω) [IsIntegrallyClosed R] (x : Ω)
    (hx : x ∈ Subfield.closure (R : Set Ω)) (hi : IsIntegral R x) : x ∈ R := by
  have hg : Function.Injective (algebraMap R Ω) := Subtype.val_injective
  have hr : (IsFractionRing.lift (K := FractionRing R) hg).fieldRange = Subfield.closure (R : Set Ω) := by
    apply IsFractionRing.lift_fieldRange_eq_of_range_eq
    rw [Subring.closure_eq]
    ext z
    simp only [RingHom.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.2
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  rw [← hr] at hx
  obtain ⟨w, rfl⟩ := hx
  let φ : FractionRing R →ₐ[R] Ω :=
    { IsFractionRing.lift (K := FractionRing R) hg with
      commutes' := fun r => IsFractionRing.lift_algebraMap hg r }
  have hw : IsIntegral R w := (isIntegral_algHom_iff φ (IsFractionRing.lift (K := FractionRing R) hg).injective).mp hi
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hw
  rw [IsFractionRing.lift_algebraMap]
  exact y.2

theorem artin_galois_eq_lem_10392 [IsAlgClosed Ω] (R : Subring Ω) [IsIntegrallyClosed R]
    (ξ val_fld_48 : integralClosure R Ω →+* K) (h : ∀ a : R, ξ (algebraMap _ _ a) = val_fld_48 (algebraMap _ _ a))
    (b : integralClosure R Ω) (hb : (b : Ω) ∈ perfectClosure (Subfield.closure (R : Set Ω)) Ω) :
    ξ b = val_fld_48 b := by
  obtain ⟨q, hq⟩ := ExpChar.exists (Subfield.closure (R : Set Ω))
  obtain ⟨n, f, hf⟩ := (mem_perfectClosure_iff_pow_mem q).mp hb
  have hmem : (b : Ω) ^ q ^ n ∈ R := by
    refine artin_galois_mem_lem_950 R _ ?_ ?_
    · rw [← hf]
      exact f.2
    · exact (b.2 : IsIntegral R (b : Ω)).pow _
  have key : ξ (b ^ q ^ n) = val_fld_48 (b ^ q ^ n) := by
    have e : (b ^ q ^ n : integralClosure R Ω) = algebraMap R (integralClosure R Ω) ⟨_, hmem⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow]
      rfl
    rw [e]
    exact h _
  rw [map_pow, map_pow] at key
  cases hq with
  | zero => simpa using key
  | prime hp =>
    have h0 : ((q : ℕ) : Ω) = 0 := by
      have := congrArg (algebraMap (Subfield.closure (R : Set Ω)) Ω)
        (CharP.cast_eq_zero (Subfield.closure (R : Set Ω)) q)
      rw [map_natCast, map_zero] at this
      exact this
    have h1 : ((q : ℕ) : integralClosure R Ω) = 0 := by
      apply Subtype.ext
      simpa using h0
    have hK : ((q : ℕ) : K) = 0 := by
      rw [← map_natCast ξ, h1, map_zero]
    have : CharP K q := (CharP.charP_iff_prime_eq_zero hp).mpr hK
    have : ExpChar K q := ExpChar.prime hp
    exact iterateFrobenius_inj K q n (by simpa [iterateFrobenius_def] using key)

theorem artin_galois_prop_lem_1900 (R : Subring Ω) [Algebra.IsAlgebraic R Ω] :
    Algebra.IsAlgebraic (perfectClosure (Subfield.closure (R : Set Ω)) Ω) Ω := by
  have hmem : ∀ r : R, (r : Ω) ∈ perfectClosure (Subfield.closure (R : Set Ω)) Ω := fun r =>
    (perfectClosure (Subfield.closure (R : Set Ω)) Ω).algebraMap_mem
      ⟨(r : Ω), Subfield.subset_closure r.2⟩
  let _ : Algebra R (perfectClosure (Subfield.closure (R : Set Ω)) Ω) :=
    ((R.subtype).codRestrict (perfectClosure (Subfield.closure (R : Set Ω)) Ω) hmem).toAlgebra
  have : IsScalarTower R (perfectClosure (Subfield.closure (R : Set Ω)) Ω) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine Algebra.IsAlgebraic.extendScalars (R := R) ?_
  intro a b hab
  exact Subtype.ext (congrArg Subtype.val hab :)

theorem galois_prop_lem_2 [IsAlgClosed Ω] (R : Subring Ω) [Algebra.IsAlgebraic R Ω] :
    IsGalois (perfectClosure (Subfield.closure (R : Set Ω)) Ω) Ω := by
  have := artin_galois_prop_lem_1900 R
  have : IsAlgClosure (perfectClosure (Subfield.closure (R : Set Ω)) Ω) Ω := ⟨inferInstance, inferInstance⟩
  exact ⟨⟩

theorem cont_prop_lem_38 (F : Type) [Field F] [Algebra F Ω] [Algebra.IsIntegral F Ω] (U : Subring Ω)
    [IsInvariantSubring (Ω ≃ₐ[F] Ω) U] [TopologicalSpace U] [DiscreteTopology U] :
    ContinuousSMul (Ω ≃ₐ[F] Ω) U := by
  refine ⟨?_⟩
  rw [continuous_discrete_rng]
  intro v
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨g₀, u₀⟩ core_arithmetic_eq_lem_15176
  refine ⟨{g | g₀⁻¹ * g ∈ MulAction.stabilizer (Ω ≃ₐ[F] Ω) (u₀ : Ω)} ×ˢ {u₀}, ?_, ?_, ?_⟩
  · rintro ⟨g, u⟩ ⟨hg, hu⟩
    simp only [Set.mem_singleton_iff] at hu
    rw [hu] at hg ⊢
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at core_arithmetic_eq_lem_15176 ⊢
    rw [← core_arithmetic_eq_lem_15176]
    apply Subtype.ext
    have hs : (g₀⁻¹ * g) • (u₀ : Ω) = u₀ := hg
    show g • (u₀ : Ω) = g₀ • (u₀ : Ω)
    calc g • (u₀ : Ω) = g₀ • ((g₀⁻¹ * g) • (u₀ : Ω)) := by rw [smul_smul, mul_inv_cancel_left]
      _ = g₀ • (u₀ : Ω) := by rw [hs]
  · exact ((stabilizer_isOpen_of_isIntegral (u₀ : Ω)).preimage (continuous_const.mul continuous_id : Continuous fun g : Ω ≃ₐ[F] Ω => g₀⁻¹ * g)).prod
      (isOpen_discrete _)
  · refine ⟨?_, rfl⟩
    show g₀⁻¹ * g₀ ∈ MulAction.stabilizer (Ω ≃ₐ[F] Ω) (u₀ : Ω)
    rw [inv_mul_cancel]
    exact one_mem _

theorem artin_galois_eq_lem_5064 (R : Subring Ω) (E : Type) [Field E] [Algebra E Ω]
    (hR : ∀ r : R, (r : Ω) ∈ Set.range (algebraMap E Ω)) (σ : Ω ≃ₐ[E] Ω) :
    ∃ τ : Ω ≃ₐ[R] Ω, ∀ x, τ x = σ x :=
  ⟨{ σ.toRingEquiv with
      commutes' := fun r => by
        obtain ⟨e, he⟩ := hR r
        show σ (algebraMap R Ω r) = algebraMap R Ω r
        have h1 : algebraMap R Ω r = (r : Ω) := rfl
        rw [h1, ← he, σ.commutes] }, fun _ => rfl⟩

theorem conj [IsAlgClosed Ω] (R : Subring Ω) [IsIntegrallyClosed R] [Algebra.IsAlgebraic R Ω]
    (ξ val_fld_48 : integralClosure R Ω →+* K) (h : ∀ a : R, ξ (algebraMap _ _ a) = val_fld_48 (algebraMap _ _ a)) :
    ∃ τ : Ω ≃ₐ[R] Ω, ∀ a b : integralClosure R Ω, (b : Ω) = τ a → val_fld_48 a = ξ b := by
  classical
  let F' := perfectClosure (Subfield.closure (R : Set Ω)) Ω
  have : IsGalois F' Ω := galois_prop_lem_2 R
  have h_step_hyp_53930 : ∀ r : R, (r : Ω) ∈ Set.range (algebraMap F' Ω) := fun r =>
    ⟨⟨(r : Ω), F'.algebraMap_mem ⟨(r : Ω), Subfield.subset_closure r.2⟩⟩, rfl⟩
  let S := (integralClosure R Ω).toSubring
  have : IsInvariantSubring (Ω ≃ₐ[F'] Ω) S := ⟨fun σ x hx => by
    obtain ⟨τ, hτ⟩ := artin_galois_eq_lem_5064 R F' h_step_hyp_53930 σ
    have : IsIntegral R (τ x) := (hx : IsIntegral R x).map τ
    rw [hτ] at this
    exact this⟩
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F'] Ω) S := cont_prop_lem_38 F' S
  let A := FixedPoints.subring S (Ω ≃ₐ[F'] Ω)
  have : SMulCommClass (Ω ≃ₐ[F'] Ω) A S := ⟨fun g a b => by
    change g • ((a : S) * b) = (a : S) * (g • b)
    rw [smul_mul', a.2 g]⟩
  have : Algebra.IsInvariant A S (Ω ≃ₐ[F'] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  let h_step_hyp_17124 : S →+* K := ξ
  let h_step_hyp_30660 : S →+* K := val_fld_48
  have hfix : ∀ a : A, h_step_hyp_17124 (algebraMap A S a) = h_step_hyp_30660 (algebraMap A S a) := by
    intro a
    apply artin_galois_eq_lem_10392 R ξ val_fld_48 h
    have h1 : ((a : S) : Ω) ∈ (⊥ : IntermediateField F' Ω) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      intro f
      exact congrArg Subtype.val (a.2 f)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp h1
    show ((a : S) : Ω) ∈ perfectClosure _ Ω
    rw [← hy]
    exact y.2
  let Q₁ := RingHom.ker h_step_hyp_17124
  let Q₂ := RingHom.ker h_step_hyp_30660
  have : Q₁.IsPrime := RingHom.ker_isPrime h_step_hyp_17124
  have : Q₂.IsPrime := RingHom.ker_isPrime h_step_hyp_30660
  have hPQ : Q₁.under A = Q₂.under A := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, Q₁, Q₂, RingHom.mem_ker]
    rw [hfix a]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := A) (G := Ω ≃ₐ[F'] Ω) Q₁ Q₂ hPQ
  let ψ₁ : S →+* K := h_step_hyp_17124.comp (MulSemiringAction.toRingHom _ S g⁻¹)
  have hψ₁ : RingHom.ker ψ₁ = Q₂ := by
    ext b
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  have h_step_hyp_58592 : ∀ a : A, ψ₁ (algebraMap A S a) = h_step_hyp_30660 (algebraMap A S a) := by
    intro a
    have : g⁻¹ • (algebraMap A S a) = algebraMap A S a := a.2 g⁻¹
    simp only [ψ₁, RingHom.comp_apply, MulSemiringAction.toRingHom_apply, this]
    exact hfix a
  have h_step_hyp_33678 : ∀ r : R, ψ₁ (algebraMap R (integralClosure R Ω) r) =
      val_fld_48 (algebraMap R (integralClosure R Ω) r) := by
    intro r
    let r' : S := algebraMap R (integralClosure R Ω) r
    have hr : g⁻¹ • r' = r' := by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := h_step_hyp_53930 r
      change g⁻¹ (r : Ω) = (r : Ω)
      rw [← hy]
      exact g⁻¹.commutes y
    show h_step_hyp_17124 (g⁻¹ • r') = val_fld_48 r'
    rw [hr]
    exact h r
  let P := Q₂.under A
  have : Q₂.LiesOver P := ⟨rfl⟩
  obtain ⟨f, hf⟩ := ideal_eq_of_prime_lem_22 Q₂ P ψ₁ h_step_hyp_30660 hψ₁ rfl h_step_hyp_58592
    (fun b => artin_galois_exists_lem_560 R ψ₁ val_fld_48 h_step_hyp_33678 b)
    (fun b => artin_galois_exists_lem_560 R val_fld_48 ψ₁ (fun r => (h_step_hyp_33678 r).symm) b)
  obtain ⟨hh, hhf⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := Ω ≃ₐ[F'] Ω) P Q₂ f
  have key : ∀ b : S, h_step_hyp_30660 b = h_step_hyp_17124 ((g⁻¹ * hh.1) • b) := by
    intro b
    have := hf b (hh.1 • b) (by rw [← hhf]; rfl)
    rw [mul_smul]
    exact this.symm
  obtain ⟨τ, hτ⟩ := artin_galois_eq_lem_5064 R F' h_step_hyp_53930 (g⁻¹ * hh.1)
  refine ⟨τ, fun a b hab => ?_⟩
  let a' : S := a
  let b' : S := b
  have hb : b' = (g⁻¹ * hh.1) • a' := Subtype.ext (by
    rw [show (b' : Ω) = τ a from hab, hτ]
    rfl)
  exact (key a').trans (congrArg h_step_hyp_17124 hb.symm)

abbrev valDef_28 [Algebra k K] (v : Place k K) : ValuationSubring K := v.val.valuationSubring
abbrev TensorRestricts [Algebra k K] (v : Place k K) : Type := IsLocalRing.ResidueField (valDef_28 v)
theorem artin_galois_mem_lem_718 [Algebra k K] (v : Place k K) (c : k) : algebraMap k K c ∈ valDef_28 v := by
  by_cases h : c = 0
  · simp [h]
  · exact (v.const c h).le
instance [Algebra k K] (v : Place k K) : Algebra k (TensorRestricts v) :=
  ((IsLocalRing.residue (valDef_28 v)).comp ((algebraMap k K).codRestrict (valDef_28 v) (artin_galois_mem_lem_718 v))).toAlgebra
open Classical in
def zmodZmodDef [Algebra k K] (v : Place k K) (a : K) : TensorRestricts v := if h : a ∈ valDef_28 v then IsLocalRing.residue _ ⟨a, h⟩ else 0

def IsArtinGaloisPropPred20 [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (w : Place k L) (v : Place k K) (e : ℕ) : Prop :=
  0 < e ∧ ∀ a, w.nat_deg_exists_lem (φ a) = e * v.nat_deg_exists_lem a

section
variable [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L)
theorem artin_galois_ne_zero_lem_460 (hφ : 0 < artinGaloisDef_56 φ) (w : Place k L) : ∃ a : K, w.nat_deg_exists_lem (φ a) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : FiniteDimensional φ.fieldRange L := Module.finite_of_finrank_pos hφ
  have hx0 : w.deriv_norm_eventually_lem ≠ 0 := w.artin_galois_ne_zero_lem_320
  have hx1 : w.ArtinGaloisNs3068 w.deriv_norm_eventually_lem 1 := (w.artin_galois_iff_lem_16 hx0).2 (by simp)
  have hint : IsIntegral φ.fieldRange w.deriv_norm_eventually_lem := IsIntegral.of_finite _ _
  have hc0 : (minpoly φ.fieldRange w.deriv_norm_eventually_lem).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hx0
  have hF : ∀ c : φ.fieldRange, c ≠ 0 → w.nat_deg_exists_lem (algebraMap φ.fieldRange L c) = 0 := by
    intro c _
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1 c.2
    rw [IntermediateField.algebraMap_apply, ← ha]; exact hcon a
  have hF0 : ∀ c : φ.fieldRange, w.ArtinGaloisNs3068 (algebraMap φ.fieldRange L c) 0 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · exact (w.artin_galois_iff_lem_16 (by simpa using hc)).2 (by rw [hF c hc])
  have h_step_hyp_23690 := minpoly.aeval φ.fieldRange w.deriv_norm_eventually_lem
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ'] at h_step_hyp_23690
  have hS : w.ArtinGaloisNs3068 (∑ i ∈ Finset.range (minpoly φ.fieldRange w.deriv_norm_eventually_lem).natDegree,
      (minpoly φ.fieldRange w.deriv_norm_eventually_lem).coeff (i+1) • w.deriv_norm_eventually_lem ^ (i+1)) 1 := by
    apply Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8
    intro i _
    rw [Algebra.smul_def]
    have := (hF0 ((minpoly φ.fieldRange w.deriv_norm_eventually_lem).coeff (i+1))).mul
      ((hx1.pow (i+1)).mono (m := 1) (by push_cast; omega))
    simpa using this
  rw [pow_zero, Algebra.smul_def, mul_one] at h_step_hyp_23690
  have h0 : algebraMap φ.fieldRange L ((minpoly φ.fieldRange w.deriv_norm_eventually_lem).coeff 0) = -(∑ i ∈ Finset.range (minpoly φ.fieldRange w.deriv_norm_eventually_lem).natDegree,
      (minpoly φ.fieldRange w.deriv_norm_eventually_lem).coeff (i+1) • w.deriv_norm_eventually_lem ^ (i+1)) := by
    linear_combination h_step_hyp_23690
  have h1 := hS.mvpoly_poly_eq_lem_14
  rw [← h0, w.artin_galois_iff_lem_16 (by simpa using hc0), hF _ hc0] at h1
  omega

theorem artin_galois_eq_lem_1602 (w : Place k L) (v v' : Place k K) (e e' : ℕ) (h : IsArtinGaloisPropPred20 φ w v e)
    (h' : IsArtinGaloisPropPred20 φ w v' e') : v = v' ∧ e = e' := by
  obtain ⟨he, h⟩ := h
  obtain ⟨matrix_linear_eq_zero_lem_1192, h'⟩ := h'
  have h1 := (h v.deriv_norm_eventually_lem).symm.trans (h' v.deriv_norm_eventually_lem)
  have h2 := (h v'.deriv_norm_eventually_lem).symm.trans (h' v'.deriv_norm_eventually_lem)
  rw [v.artin_galois_eq_zero_lem_734] at h1
  rw [v'.artin_galois_eq_zero_lem_734] at h2
  have he0 : (0:ℤ) < e := by exact_mod_cast he
  have h_lt_hyp_1230 : (0:ℤ) < e' := by exact_mod_cast matrix_linear_eq_zero_lem_1192
  have hee : e = e' := by
    have hn : 0 < v'.nat_deg_exists_lem v.deriv_norm_eventually_lem := by
      by_contra hn; push Not at hn; nlinarith
    have hm : 0 < v.nat_deg_exists_lem v'.deriv_norm_eventually_lem := by
      by_contra hm; push Not at hm; nlinarith
    have : (e:ℤ) = e' := by nlinarith
    exact_mod_cast this
  subst hee
  refine ⟨?_, rfl⟩
  have h_step_hyp_30152 : ∀ a, v.nat_deg_exists_lem a = v'.nat_deg_exists_lem a := fun a =>
    (mul_right_inj' he0.ne').1 ((h a).symm.trans (h' a))
  apply Place.ext
  ext a
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.matrix_linear_eq_lem_226 ha, v'.matrix_linear_eq_lem_226 ha, h_step_hyp_30152 a]

theorem artin_galois_prop_lem_996 (w : Place k L) (e : ℕ) (he : 0 < e) (b : K) (hb : w.nat_deg_exists_lem (φ b) = e)
    (hd : ∀ a, (e:ℤ) ∣ w.nat_deg_exists_lem (φ a)) : ∃ v : Place k K, IsArtinGaloisPropPred20 φ w v e := by
  classical
  have he0 : (0:ℤ) < e := by exact_mod_cast he
  have h_ne_zero_hyp_34 : ∀ a : K, a ≠ 0 → φ a ≠ 0 := fun a ha => (map_ne_zero φ).2 ha
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, Place.artin_galois_eq_zero_lem_4] at hb
    omega
  let V : Valuation K (WithZero (Multiplicative ℤ)) :=
    { toFun := fun a => if a = 0 then 0 else WithZero.exp (-(w.nat_deg_exists_lem (φ a) / e))
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [mul_eq_zero, hx, hy, or_self, ite_false, map_mul]
        rw [w.artin_galois_ne_zero_lem_4 (h_ne_zero_hyp_34 x hx) (h_ne_zero_hyp_34 y hy), Int.add_ediv_of_dvd_left (hd x), ← WithZero.exp_add]
        congr 1
        ring
      map_add_le_max' := by
        intro x y
        by_cases hxy : x + y = 0
        · simp [hxy]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [hxy, hx, hy, ite_false]
        have key : min (w.nat_deg_exists_lem (φ x)) (w.nat_deg_exists_lem (φ y)) ≤ w.nat_deg_exists_lem (φ (x + y)) := by
          have g1 := (w.artin_galois_iff_lem_220 (φ x)).mono (min_le_left (w.nat_deg_exists_lem (φ x)) (w.nat_deg_exists_lem (φ y)))
          have g2 := (w.artin_galois_iff_lem_220 (φ y)).mono (min_le_right (w.nat_deg_exists_lem (φ x)) (w.nat_deg_exists_lem (φ y)))
          have g := g1.add g2
          rw [← map_add, w.artin_galois_iff_lem_16 (h_ne_zero_hyp_34 _ hxy)] at g
          exact g
        rcases le_total (w.nat_deg_exists_lem (φ x)) (w.nat_deg_exists_lem (φ y)) with hle | hle
        · rw [min_eq_left hle] at key
          have := Int.ediv_le_ediv he0 key
          exact le_max_of_le_left (WithZero.exp_le_exp.2 (by omega))
        · rw [min_eq_right hle] at key
          have := Int.ediv_le_ediv he0 key
          exact le_max_of_le_right (WithZero.exp_le_exp.2 (by omega)) }
  have hV : ∀ a, V a = if a = 0 then 0 else WithZero.exp (-(w.nat_deg_exists_lem (φ a) / e)) := fun a => rfl
  have hsurj : Function.Surjective V := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0, by rw [hz, map_zero]⟩
    refine ⟨b ^ (-WithZero.log z), ?_⟩
    rw [hV, ite_eq_right (zpow_ne_zero _ polynomial_rings_eq_lem_496), map_zpow₀, w.artin_galois_eq_zero_lem_668, hb, Int.mul_ediv_cancel _ he0.ne',
      neg_neg, WithZero.exp_log hz]
  have hconst : ∀ c : k, c ≠ 0 → V (algebraMap k K c) = 1 := by
    intro c hc
    rw [hV, ite_eq_right ((map_ne_zero (algebraMap k K)).2 hc), AlgHom.commutes, w.artin_galois_ne_zero_lem_566]
    simp
  refine ⟨⟨V, hsurj, hconst⟩, he, fun a => ?_⟩
  by_cases ha : a = 0
  · subst ha
    rw [map_zero, Place.artin_galois_eq_zero_lem_4, Place.artin_galois_eq_zero_lem_4, mul_zero]
  · show w.nat_deg_exists_lem (φ a) = e * (-WithZero.log (V a))
    rw [hV, ite_eq_right ha, WithZero.log_exp, neg_neg, Int.mul_ediv_cancel' (hd a)]

theorem val_iff_lem_112 (hφ : 0 < artinGaloisDef_56 φ) (w : Place k L) : ∃! p : Place k K × ℕ, IsArtinGaloisPropPred20 φ w p.1 p.2 := by
  classical
  obtain ⟨a0, ha0⟩ := artin_galois_ne_zero_lem_460 φ hφ w
  have hpos : ∃ n : ℕ, 0 < n ∧ ∃ b : K, w.nat_deg_exists_lem (φ b) = n := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · refine ⟨(-(w.nat_deg_exists_lem (φ a0))).toNat, by omega, a0⁻¹, ?_⟩
      rw [map_inv₀, w.artin_galois_eq_lem_9850]
      omega
    · exact ⟨(w.nat_deg_exists_lem (φ a0)).toNat, by omega, a0, by omega⟩
  obtain ⟨e, ⟨he, b, hb⟩, artin_galois_exists_of_submodule_matrix_lem⟩ : ∃ e : ℕ, (0 < e ∧ ∃ b : K, w.nat_deg_exists_lem (φ b) = e) ∧
      ∀ n : ℕ, n < e → ¬ (0 < n ∧ ∃ b : K, w.nat_deg_exists_lem (φ b) = n) :=
    ⟨Nat.find hpos, Nat.find_spec hpos, fun n hn => Nat.find_min hpos hn⟩
  have he0 : (0:ℤ) < e := by exact_mod_cast he
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, Place.artin_galois_eq_zero_lem_4] at hb
    omega
  have hd : ∀ a, (e:ℤ) ∣ w.nat_deg_exists_lem (φ a) := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    have hr : w.nat_deg_exists_lem (φ (a * b ^ (-(w.nat_deg_exists_lem (φ a) / e)))) = w.nat_deg_exists_lem (φ a) % e := by
      rw [map_mul, map_zpow₀, w.artin_galois_ne_zero_lem_4 ((map_ne_zero φ).2 ha) (zpow_ne_zero _ ((map_ne_zero φ).2 polynomial_rings_eq_lem_496)),
        w.artin_galois_eq_zero_lem_668, hb]
      have := Int.emod_def (w.nat_deg_exists_lem (φ a)) e
      linear_combination -this
    have h0 : 0 ≤ w.nat_deg_exists_lem (φ a) % e := Int.emod_nonneg _ he0.ne'
    have h1 : w.nat_deg_exists_lem (φ a) % e < e := Int.emod_lt_of_pos _ he0
    have : w.nat_deg_exists_lem (φ a) % e = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact artin_galois_exists_of_submodule_matrix_lem (w.nat_deg_exists_lem (φ a) % e).toNat (by omega) ⟨by omega, _, by rw [hr]; omega⟩
    exact Int.dvd_of_emod_eq_zero this
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := artin_galois_prop_lem_996 φ w e he b hb hd
  refine ⟨(v, e), core_arithmetic_eq_lem_15176, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := artin_galois_eq_lem_1602 φ w p.1 v p.2 e hp core_arithmetic_eq_lem_15176
  exact Prod.ext h1 h2
theorem artin_galois_iff_lem_272 {M : Type} [Field M] [Algebra k M] (u : Place k M) (x : M) :
    x ∈ valDef_28 u ↔ x = 0 ∨ 0 ≤ u.nat_deg_exists_lem x := by
  rw [Valuation.mem_valuationSubring_iff, ← u.artin_galois_iff_lem_30, u.artin_galois_iff_lem_442]

theorem artin_galois_iff_lem_474 {w : Place k L} {v : Place k K} {e : ℕ} (h : IsArtinGaloisPropPred20 φ w v e) (a : K) :
    φ a ∈ valDef_28 w ↔ a ∈ valDef_28 v := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  rw [artin_galois_iff_lem_272, artin_galois_iff_lem_272, map_eq_zero, h.2 a, mul_nonneg_iff_of_pos_left he]

def artinGaloisDef_1098 {w : Place k L} {v : Place k K} {e : ℕ} (h : IsArtinGaloisPropPred20 φ w v e) : valDef_28 v →+* valDef_28 w :=
  φ.toRingHom.restrict (valDef_28 v) (valDef_28 w) fun a ha => (artin_galois_iff_lem_474 φ h a).2 ha

theorem artin_galois_prop_lem_1820 {w : Place k L} {v : Place k K} {e : ℕ} (h : IsArtinGaloisPropPred20 φ w v e) :
    IsLocalHom (artinGaloisDef_1098 φ h) := by
  constructor
  intro a ha
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 ha
  have hb' : φ (a : K) * (b : L) = 1 := congrArg Subtype.val hb
  have ha0 : (a : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hb'
    exact zero_ne_one hb'
  have hinv : (a : K)⁻¹ ∈ valDef_28 v := by
    rw [← artin_galois_iff_lem_474 φ h, map_inv₀, inv_eq_of_mul_eq_one_right hb']
    exact b.2
  exact isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

theorem artin_galois_eq_lem_8590 {w : Place k L} {v : Place k K} {e : ℕ} (h : IsArtinGaloisPropPred20 φ w v e) :
    ∃ ψ : TensorRestricts v →ₐ[k] TensorRestricts w, ∀ a, ψ (zmodZmodDef v a) = zmodZmodDef w (φ a) := by
  have := artin_galois_prop_lem_1820 φ h
  refine ⟨{ IsLocalRing.ResidueField.map (artinGaloisDef_1098 φ h) with
    commutes' := fun c => ?_ }, fun a => ?_⟩
  · change IsLocalRing.ResidueField.map (artinGaloisDef_1098 φ h) (IsLocalRing.residue _ _) =
      IsLocalRing.residue _ _
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    exact Subtype.ext (φ.commutes c)
  · change IsLocalRing.ResidueField.map (artinGaloisDef_1098 φ h) (zmodZmodDef v a) = zmodZmodDef w (φ a)
    by_cases ha : a ∈ valDef_28 v
    · have hb : φ a ∈ valDef_28 w := (artin_galois_iff_lem_474 φ h a).2 ha
      simp only [zmodZmodDef, ha, hb, dite_true, IsLocalRing.ResidueField.map_residue]
      rfl
    · have hb : φ a ∉ valDef_28 w := fun hb => ha ((artin_galois_iff_lem_474 φ h a).1 hb)
      simp only [zmodZmodDef, ha, hb, dite_false, map_zero]
theorem val_iff_lem_262 (v : Place k K) (O : ValuationSubring L)
    (h : O.comap φ.toRingHom = valDef_28 v) (a : K) : O.valuation (φ a) ≤ 1 ↔ v.val a ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ← Valuation.mem_valuationSubring_iff]
  change φ a ∈ O ↔ a ∈ valDef_28 v
  rw [← h]
  exact Iff.rfl

theorem val_iff_lem_216 (v : Place k K) (O : ValuationSubring L)
    (h : O.comap φ.toRingHom = valDef_28 v) (a : K) (ha : a ≠ 0) : O.valuation (φ a) = 1 ↔ v.val a = 1 := by
  have h1 := val_iff_lem_262 φ v O h a
  have h2 := val_iff_lem_262 φ v O h a⁻¹
  simp only [map_inv₀] at h2
  have hu : O.valuation (φ a) ≠ 0 := by simp [ha]
  have core_arithmetic_eq_lem_15176 : v.val a ≠ 0 := by simp [ha]
  constructor
  · intro e
    rw [e] at h1 h2
    exact le_antisymm (h1.1 le_rfl) ((inv_le_one₀ (zero_lt_iff.2 core_arithmetic_eq_lem_15176)).1 (h2.1 (by simp)))
  · intro e
    rw [e] at h1 h2
    exact le_antisymm (h1.2 le_rfl) ((inv_le_one₀ (zero_lt_iff.2 hu)).1 (h2.2 (by simp)))

theorem val_ne_zero_lem_56 (hφ : 0 < artinGaloisDef_56 φ) (O : ValuationSubring L) (x : L)
    (hx : x ≠ 0) : ∃ m, 0 < m ∧ m ≤ artinGaloisDef_56 φ ∧ ∃ a : K, a ≠ 0 ∧ O.valuation (x ^ m) = O.valuation (φ a) := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_exists, not_and] at coeff_ne_zero_of_val_lem
  have hfin : Module.Finite φ.fieldRange L := Module.finite_of_finrank_pos hφ
  have key : ∀ (i j : ℕ) (c d : φ.fieldRange), i < j → j ≤ artinGaloisDef_56 φ → c ≠ 0 → d ≠ 0 →
      O.valuation ((c : L) * x ^ i) ≠ O.valuation ((d : L) * x ^ j) := by
    intro i j c d hij hj hc hd e
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1 (c / d).2
    have hxi : O.valuation (x ^ i) ≠ 0 := by simp [hx]
    have hdj : (d : L) * x ^ j = ((d : L) * x ^ (j - i)) * x ^ i := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
    rw [hdj, map_mul, map_mul O.valuation ((d : L) * _)] at e
    have e2 := mul_right_cancel₀ hxi e
    rw [map_mul] at e2
    have h_step_hyp_42908 : O.valuation (d : L) ≠ 0 := by simpa using hd
    refine coeff_ne_zero_of_val_lem (j - i) (by omega) (by omega) a ?_ ?_
    · rintro rfl
      simp only [map_zero, IntermediateField.coe_div] at ha
      exact div_ne_zero (by simpa using hc) (by simpa using hd) ha.symm
    · rw [ha]
      push_cast
      rw [map_div₀, e2]
      exact (mul_div_cancel_left₀ _ h_step_hyp_42908).symm
  have hli : LinearIndependent φ.fieldRange (fun i : Fin (artinGaloisDef_56 φ + 1) => x ^ (i : ℕ)) := by
    rw [linearIndependent_iff']
    intro s g hg i0 matrix_linear_eq_zero_lem_1390
    by_contra h_norm_le_hyp_164
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (c : φ.fieldRange) (y : L), c • y = (c : L) * y := fun c y => rfl
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_560] at hg
    have hs' : (s.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [matrix_linear_eq_zero_lem_1390, h_norm_le_hyp_164]⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (fun i => O.valuation ((g i : L) * x ^ (i : ℕ))) hs'
    have hsum : ∑ i ∈ s.filter (fun i => g i ≠ 0), (g i : L) * x ^ (i : ℕ) = 0 := by
      rw [Finset.sum_filter_of_ne]
      · exact hg
      · intro i _ h_step_hyp_11710 hgi
        apply h_step_hyp_11710
        simp [hgi]
    have zmodDef_48 := Valuation.map_sum_eq_of_lt O.valuation hj (f := fun i => (g i : L) * x ^ (i : ℕ)) (by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter] at hi
      have hj' := (Finset.mem_filter.1 hj).2
      refine lt_of_le_of_ne (hmax i (Finset.mem_filter.2 hi.1)) ?_
      have hij : (i : ℕ) ≠ (j : ℕ) := fun e => hi.2 (Fin.ext e)
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact key i j (g i) (g j) hlt (by omega) hi.1.2 hj'
      · exact (key j i (g j) (g i) hlt (by omega) hj' hi.1.2).symm)
    rw [hsum, map_zero] at zmodDef_48
    have hj' := (Finset.mem_filter.1 hj).2
    have : (g j : L) * x ^ (j : ℕ) ≠ 0 := mul_ne_zero (by simpa using hj') (pow_ne_zero _ hx)
    exact this ((Valuation.zero_iff _).1 zmodDef_48.symm)
  have hc := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hc
  unfold artinGaloisDef_56 at hφ
  have : Module.finrank φ.fieldRange L = artinGaloisDef_56 φ := rfl
  omega

theorem artin_galois_eq_lem_340 (hφ : 0 < artinGaloisDef_56 φ) (v : Place k K) (O : ValuationSubring L)
    (h : O.comap φ.toRingHom = valDef_28 v) : ∃ w : Place k L, valDef_28 w = O := by
  classical
  have matrix_linear_le_lem_796 := val_iff_lem_216 φ v O h
  let ψ : Kˣ →* (O.ValueGroup)ˣ :=
    Units.map (O.valuation.toMonoidWithZeroHom.toMonoidHom.comp φ.toRingHom.toMonoidHom)
  let χ : Kˣ →* (WithZero (Multiplicative ℤ))ˣ := Units.map v.val.toMonoidWithZeroHom.toMonoidHom
  have hψ : ∀ a : Kˣ, ((ψ a : (O.ValueGroup)ˣ) : O.ValueGroup) = O.valuation (φ a) := fun a => rfl
  have hχ : ∀ a : Kˣ, ((χ a : (WithZero (Multiplicative ℤ))ˣ) : WithZero (Multiplicative ℤ)) = v.val a :=
    fun a => rfl
  have det_exists_lem_30 : ψ.ker = χ.ker := by
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff, Units.ext_iff, hψ, hχ, Units.val_one,
      Units.val_one]
    exact matrix_linear_le_lem_796 a a.ne_zero
  let θ : ψ.range →* (WithZero (Multiplicative ℤ))ˣ := (QuotientGroup.kerLift χ).comp
    ((QuotientGroup.quotientMulEquivOfEq det_exists_lem_30).toMonoidHom.comp
      (QuotientGroup.quotientKerEquivRange ψ).symm.toMonoidHom)
  have hθ : Function.Injective θ := by
    simp only [θ, MonoidHom.coe_comp]
    exact (QuotientGroup.kerLift_injective χ).comp ((MulEquiv.injective _).comp (MulEquiv.injective _))
  have deriv_coeff_nat_deg_le_lem_6 : ∀ γ : (O.ValueGroup)ˣ, γ ^ (artinGaloisDef_56 φ).factorial ∈ ψ.range := by
    intro γ
    obtain ⟨x, hx⟩ := ValuationSubring.valuation_surjective O (γ : O.ValueGroup)
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact (Units.ne_zero γ) (by rw [← hx, map_zero])
    obtain ⟨m, hm0, hmn, a, ha0, hxa⟩ := val_ne_zero_lem_56 φ hφ O x hx0
    have h_step_hyp_26646 : γ ^ m = ψ (Units.mk0 a ha0) := by
      ext
      rw [Units.val_pow_eq_pow_val, hψ, Units.val_mk0, ← hx, ← map_pow, hxa]
    obtain ⟨q, hq⟩ := Nat.dvd_factorial hm0 hmn
    rw [hq, pow_mul, h_step_hyp_26646]
    exact Subgroup.pow_mem ψ.range (MonoidHom.mem_range.2 ⟨_, rfl⟩) q
  let P : (O.ValueGroup)ˣ →* ψ.range := (powMonoidHom (artinGaloisDef_56 φ).factorial).codRestrict ψ.range deriv_coeff_nat_deg_le_lem_6
  have hP : Function.Injective P := by
    intro γ δ e
    have e' : γ ^ (artinGaloisDef_56 φ).factorial = δ ^ (artinGaloisDef_56 φ).factorial := congrArg Subtype.val e
    exact pow_left_injective (Nat.factorial_ne_zero _) e'
  have : IsCyclic (O.ValueGroup)ˣ := isCyclic_of_injective (θ.comp P) (hθ.comp hP)
  have hunif : v.val v.deriv_norm_eventually_lem ≠ 1 := by simp [v.artin_galois_ne_zero_lem_228]
  have hπ : ψ (Units.mk0 v.deriv_norm_eventually_lem v.artin_galois_ne_zero_lem_320) ≠ 1 := by
    intro e
    apply hunif
    refine (matrix_linear_le_lem_796 _ v.artin_galois_ne_zero_lem_320).1 ?_
    have e' := congrArg Units.val e
    rwa [hψ, Units.val_mk0, Units.val_one] at e'
  have : Nontrivial (MonoidWithZeroHom.valueGroup (MonoidWithZeroHom.ofClass O.valuation)) :=
    ⟨⟨⟨ψ (Units.mk0 v.deriv_norm_eventually_lem v.artin_galois_ne_zero_lem_320),
      MonoidWithZeroHom.mem_valueGroup _ ⟨φ v.deriv_norm_eventually_lem, rfl⟩⟩, 1, fun e => hπ (congrArg Subtype.val e)⟩⟩
  have : O.valuation.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' _
  have hE := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono O.valuation
  let E := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt O.valuation
  let IsMvpolyPolyLtPred22 : Valuation L (WithZero (Multiplicative ℤ)) :=
    O.valuation.restrict.map (MonoidWithZeroHom.ofClass E) hE.monotone
  have hwv : ∀ x, IsMvpolyPolyLtPred22 x = E (O.valuation.restrict x) := fun x => rfl
  have hmono : ∀ x y : L, IsMvpolyPolyLtPred22 x ≤ IsMvpolyPolyLtPred22 y ↔ O.valuation x ≤ O.valuation y := by
    intro x y
    rw [hwv, hwv, hE.le_iff_le, ← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.le_iff_le,
      Valuation.restrict_def, Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀,
      MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]
    rfl
  refine ⟨⟨IsMvpolyPolyLtPred22, ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨g, rfl⟩ := E.surjective z
    obtain ⟨x, hx⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (f := MonoidWithZeroHom.ofClass O.valuation) g
    exact ⟨x, by rw [hwv, Valuation.restrict_def, hx]; rfl⟩
  · intro c hc
    have hc' : algebraMap k K c ≠ 0 := by simpa using hc
    have h1 : O.valuation (algebraMap k L c) = 1 := by
      rw [← φ.commutes c]
      exact (matrix_linear_le_lem_796 _ hc').2 (v.const c hc)
    rw [hwv, Valuation.restrict_def,
      (MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_one_iff (f := MonoidWithZeroHom.ofClass O.valuation)).2 h1,
      map_one]
  · ext x
    change IsMvpolyPolyLtPred22 x ≤ 1 ↔ x ∈ O
    rw [← map_one IsMvpolyPolyLtPred22, hmono, map_one, ValuationSubring.valuation_le_one_iff]
open WithZero in
theorem artin_galois_eq_of_surj_val_lem_2 {F : Type} [Field F] (v₁ v₂ : Valuation F ℤᵐ⁰) (h₁ : Function.Surjective v₁)
    (h₂ : Function.Surjective v₂) (h : v₁.valuationSubring = v₂.valuationSubring) : v₁ = v₂ := by
  have he : v₁.IsEquiv v₂ := (Valuation.isEquiv_iff_valuationSubring v₁ v₂).2 h
  obtain ⟨π₁, hπ₁⟩ := h₁ (exp 1)
  obtain ⟨π₂, hπ₂⟩ := h₂ (exp 1)
  have one_lt : (1 : ℤᵐ⁰) < exp 1 := by rw [← exp_zero, exp_lt_exp]; norm_num
  have key : v₂ π₁ = exp 1 := by
    have a1 : 1 < v₂ π₁ := by
      have : v₁ 1 < v₁ π₁ := by rw [map_one, hπ₁]; exact one_lt
      simpa using (he.lt_iff_lt).1 this
    have a2 : 1 < v₁ π₂ := by
      have : v₂ 1 < v₂ π₂ := by rw [map_one, hπ₂]; exact one_lt
      simpa using (he.lt_iff_lt).2 this
    have hne2 : v₁ π₂ ≠ 0 := ne_of_gt (lt_trans zero_lt_one a2)
    have a3 : v₁ π₁ ≤ v₁ π₂ := by
      rw [hπ₁, ← exp_log hne2, exp_le_exp]
      rw [← exp_log hne2, ← exp_zero, exp_lt_exp] at a2
      omega
    have polynomial_rings_le_lem_1128 : v₂ π₁ ≤ v₂ π₂ := (he.le_iff_le).1 a3
    rw [hπ₂] at polynomial_rings_le_lem_1128
    have coeff_ne_zero_of_val_lem : v₂ π₁ ≠ 0 := ne_of_gt (lt_trans zero_lt_one a1)
    rw [← exp_log coeff_ne_zero_of_val_lem] at a1 polynomial_rings_le_lem_1128 ⊢
    rw [← exp_zero, exp_lt_exp] at a1
    rw [exp_le_exp] at polynomial_rings_le_lem_1128
    congr 1
    omega
  have nat_deg_lt_fld_2 : π₁ ≠ 0 := by
    rintro rfl
    simp at hπ₁
    exact exp_ne_zero hπ₁.symm
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have coeff_ne_zero_of_val_lem : v₁ x ≠ 0 := by simpa using hx
  set n := log (v₁ x) with hn
  have hy : v₁ (x * (π₁ ^ n)⁻¹) = v₁ 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ₁, map_one, ← exp_zsmul, ← exp_log coeff_ne_zero_of_val_lem, ← hn]
    simp [← exp_neg, ← exp_add]
  have hy2 : v₂ (x * (π₁ ^ n)⁻¹) = v₂ 1 :=
    le_antisymm ((he.le_iff_le).1 hy.le) ((he.le_iff_le).1 hy.ge)
  rw [map_mul, map_inv₀, map_zpow₀, key, map_one] at hy2
  have hz : (exp 1 : ℤᵐ⁰) ^ n ≠ 0 := by simp
  rw [← exp_log coeff_ne_zero_of_val_lem, ← hn]
  rw [mul_inv_eq_one₀ hz] at hy2
  rw [hy2, ← exp_zsmul]
  simp

open WithZero in
theorem artin_galois_iff_lem_714 (v : Place k K) (a : valDef_28 v) : IsUnit a ↔ v.val (a : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : ((u : valDef_28 v) : K) * (((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) = 1 := by
      rw [← MulMemClass.coe_mul, u.mul_inv]
      rfl
    have ha : v.val ((u : valDef_28 v) : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 (u : valDef_28 v).2
    have hb : v.val (((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) ≤ 1 :=
      (Valuation.mem_valuationSubring_iff _ _).1 ((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v).2
    have h1 := congrArg v.val hu
    rw [map_mul, map_one] at h1
    refine le_antisymm ha ?_
    calc (1 : ℤᵐ⁰) = _ := h1.symm
      _ ≤ v.val ((u : valDef_28 v) : K) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have ha0 : (a : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    let b : valDef_28 v := ⟨(a : K)⁻¹, by rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]⟩
    exact IsUnit.of_mul_eq_one (b := b) (Subtype.ext (by simp [b, mul_inv_cancel₀ ha0]))

open WithZero in
theorem artin_galois_eq_lem_2808 (v : Place k K) : IsDiscreteValuationRing (valDef_28 v) := by
  obtain ⟨π, hπ⟩ := v.surj (exp (-1))
  have h_mem_hyp_1878 : π ∈ valDef_28 v := by
    rw [Valuation.mem_valuationSubring_iff, hπ, ← exp_zero, exp_le_exp]
    norm_num
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have h_step_hyp_30152 : v.nat_deg_exists_lem π = 1 := by simp [Place.nat_deg_exists_lem, hπ]
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨π, h_mem_hyp_1878⟩, ?_, ?_⟩
  · refine ⟨fun hu => ?_, fun {a b} hab => ?_⟩
    · rw [artin_galois_iff_lem_714] at hu
      simp only at hu
      rw [hu, ← exp_zero] at hπ
      have := exp_injective hπ
      norm_num at this
    · rw [artin_galois_iff_lem_714, artin_galois_iff_lem_714]
      have h1 : v.val (a : K) * v.val (b : K) = exp (-1) := by
        rw [← map_mul, ← MulMemClass.coe_mul, ← hab]
        exact hπ
      have ha : v.val (a : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 a.2
      have hb : v.val (b : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 b.2
      have ha0 : v.val (a : K) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        exact exp_ne_zero h1.symm
      have polynomial_rings_eq_lem_496 : v.val (b : K) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        exact exp_ne_zero h1.symm
      rw [← exp_log ha0, ← exp_log polynomial_rings_eq_lem_496, ← exp_add] at h1
      have h2 := exp_injective h1
      rw [← exp_log ha0, ← exp_zero, exp_le_exp] at ha
      rw [← exp_log polynomial_rings_eq_lem_496, ← exp_zero, exp_le_exp] at hb
      rw [← exp_log ha0, ← exp_log polynomial_rings_eq_lem_496, ← exp_zero]
      by_cases hA : log (v.val (a : K)) = 0
      · left
        rw [hA]
      · right
        congr 1
        omega
  · intro x hx
    have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    have hxo : 0 ≤ v.nat_deg_exists_lem (x : K) := by
      rw [← v.artin_galois_iff_lem_16 hx0, v.artin_galois_iff_lem_30]
      exact (Valuation.mem_valuationSubring_iff _ _).1 x.2
    refine ⟨(v.nat_deg_exists_lem (x : K)).toNat, ?_⟩
    have hpn : π ^ (v.nat_deg_exists_lem (x : K)).toNat ≠ 0 := pow_ne_zero _ nat_deg_lt_fld_2
    have zmodDef_48 : v.val ((x : K) / π ^ (v.nat_deg_exists_lem (x : K)).toNat) = 1 := by
      have hq : (x : K) / π ^ (v.nat_deg_exists_lem (x : K)).toNat ≠ 0 := div_ne_zero hx0 hpn
      rw [v.matrix_linear_eq_lem_226 hq, v.sum_prod_ne_zero_lem_10 hx0 hpn, Place.artin_galois_eq_lem_18, h_step_hyp_30152, Int.toNat_of_nonneg hxo]
      simp
    let q : valDef_28 v := ⟨(x : K) / π ^ (v.nat_deg_exists_lem (x : K)).toNat, by
      rw [Valuation.mem_valuationSubring_iff, zmodDef_48]⟩
    have hq : IsUnit q := (artin_galois_iff_lem_714 v q).2 zmodDef_48
    refine ⟨hq.unit, Subtype.ext ?_⟩
    simp [q, mul_div_cancel₀ _ hpn]

theorem ideal_ne_lem_30 (v : Place k K) : IsLocalRing.maximalIdeal (valDef_28 v) ≠ ⊥ := by
  have := artin_galois_eq_lem_2808 v
  exact IsDiscreteValuationRing.not_a_field _

theorem val_eq_of_prime_spectrum_lem_74 (v : Place k K) [IsDedekindDomain (valDef_28 v)]
    (p : IsDedekindDomain.HeightOneSpectrum (valDef_28 v)) : p.valuation K = v.val := by
  refine artin_galois_eq_of_surj_val_lem_2 _ _ (p.valuation_surjective K) v.surj ?_
  rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  symm
  refine ValuationSubring.eq_of_le_of_ne_top (valDef_28 v) ?_ ?_
  · intro x hx
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff]
    have : x = algebraMap (valDef_28 v) K ⟨x, hx⟩ := rfl
    rw [this, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact p.intValuation_le_one _
  · rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring, ne_eq,
      Valuation.valuationSubring_eq_top_iff, not_not]
    infer_instance

theorem artin_galois_iff_lem_582 [Algebra K L] [IsScalarTower k K L] (v : Place k K)
    (w : Place k L) (e : ℕ) (h : IsArtinGaloisPropPred20 (IsScalarTower.toAlgHom k K L) w v e) (a : K) :
    (v.val a ≤ 1 ↔ w.val (algebraMap K L a) ≤ 1) ∧ (v.val a < 1 ↔ w.val (algebraMap K L a) < 1) := by
  obtain ⟨he, h_step_hyp_30152⟩ := h
  have h1 : w.nat_deg_exists_lem (algebraMap K L a) = e * v.nat_deg_exists_lem a := by simpa using h_step_hyp_30152 a
  have h0 : algebraMap K L a = 0 ↔ a = 0 := map_eq_zero_iff _ (algebraMap K L).injective
  have h_lt_hyp_36 : (0:ℤ) < e := by exact_mod_cast he
  constructor
  · rw [← v.artin_galois_iff_lem_30, ← w.artin_galois_iff_lem_30, v.artin_galois_iff_lem_442, w.artin_galois_iff_lem_442, h1, h0]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by nlinarith)
    · rintro (h | h)
      · exact Or.inl h
      · right; by_contra hc; push Not at hc; nlinarith
  · rw [← v.artin_galois_iff_lem_208, ← w.artin_galois_iff_lem_208, v.artin_galois_iff_lem_442, w.artin_galois_iff_lem_442, h1, h0]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by nlinarith)
    · rintro (h | h)
      · exact Or.inl h
      · right; by_contra hc; push Not at hc; nlinarith

theorem val_eq_of_prime_spectrum_lem_12 [Algebra K L] [IsScalarTower k K L] (v : Place k K)
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (valDef_28 v) S] [Algebra (valDef_28 v) L] [IsScalarTower (valDef_28 v) K L] [IsScalarTower (valDef_28 v) S L]
    [IsIntegralClosure S (valDef_28 v) L] (P : IsDedekindDomain.HeightOneSpectrum S) :
    ∃ w : Place k L, w.val = P.valuation L := by
  refine ⟨⟨P.valuation L, P.valuation_surjective L, fun c hc => ?_⟩, rfl⟩
  have key : ∀ c : k, ∃ s : S, algebraMap S L s = algebraMap k L c := by
    intro c
    refine ⟨algebraMap (valDef_28 v) S ⟨algebraMap k K c, artin_galois_mem_lem_718 v c⟩, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (valDef_28 v) K L,
      IsScalarTower.algebraMap_apply k K L]
    rfl
  obtain ⟨s, hs⟩ := key c
  obtain ⟨t, ht⟩ := key c⁻¹
  have h1 : P.valuation L (algebraMap k L c) ≤ 1 := hs ▸ P.valuation_le_one (K := L) s
  have h2 : P.valuation L (algebraMap k L c⁻¹) ≤ 1 := ht ▸ P.valuation_le_one (K := L) t
  have h3 : P.valuation L (algebraMap k L c) * P.valuation L (algebraMap k L c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  have h4 := mul_le_of_le_one_right' (a := P.valuation L (algebraMap k L c)) h2
  rwa [h3] at h4

theorem prime_spectrum_ideal_val_eq_lem [Algebra K L] [IsScalarTower k K L] (v : Place k K)
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (valDef_28 v) S] [Algebra (valDef_28 v) L] [IsScalarTower (valDef_28 v) K L] [IsScalarTower (valDef_28 v) S L]
    [IsIntegralClosure S (valDef_28 v) L] (w : Place k L) (e : ℕ) (h : IsArtinGaloisPropPred20 (IsScalarTower.toAlgHom k K L) w v e) :
    ∃ P : IsDedekindDomain.HeightOneSpectrum S, w.val = P.valuation L ∧
      P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (valDef_28 v)) := by
  have core_arithmetic_eq_lem_15176 := artin_galois_iff_lem_582 v w e h
  have hequiv : ∀ x : L, w.val x < 1 ↔ (valDef_28 w).valuation x < 1 := fun x =>
    Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring w.val)
  have h_step_hyp_37730 : ∀ x : K, v.val x < 1 ↔ (valDef_28 v).valuation x < 1 := fun x =>
    Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring v.val)
  have h_mem_hyp_3948 : ∀ r : valDef_28 v, algebraMap S L (algebraMap (valDef_28 v) S r) = algebraMap K L (r : K) := by
    intro r
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (valDef_28 v) K L]
    rfl
  have hR : ∀ r : valDef_28 v, algebraMap (valDef_28 v) L r ∈ valDef_28 w := by
    intro r
    rw [IsScalarTower.algebraMap_apply (valDef_28 v) K L]
    exact (core_arithmetic_eq_lem_15176 (r : K)).1.1 r.2
  let schemesCurvesDef_408 : valDef_28 v →+* valDef_28 w := (algebraMap (valDef_28 v) L).codRestrict (valDef_28 w) hR
  have hS : ∀ s : S, algebraMap S L s ∈ valDef_28 w := by
    intro s
    have hi : IsIntegral (valDef_28 v) s := IsIntegralClosure.isIntegral (valDef_28 v) L s
    have norm_le_lem_352 : IsIntegral (valDef_28 w) (algebraMap S L s) :=
      IsIntegral.map_of_comp_eq schemesCurvesDef_408 (algebraMap S L)
        (RingHom.ext fun r => IsScalarTower.algebraMap_apply (valDef_28 v) S L r) hi
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp norm_le_lem_352
    exact hy ▸ y.2
  let σ : S →+* valDef_28 w := (algebraMap S L).codRestrict (valDef_28 w) hS
  let P0 : Ideal S := (IsLocalRing.maximalIdeal (valDef_28 w)).comap σ
  have hmem : ∀ s, s ∈ P0 ↔ w.val (algebraMap S L s) < 1 := fun s => by
    rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff, hequiv]
    rfl
  have hprime : P0.IsPrime := Ideal.comap_isPrime σ _
  have h_le_hyp_3274 : v.val v.deriv_norm_eventually_lem ≤ 1 := v.artin_galois_iff_lem_30.1 (v.artin_galois_iff_lem_442.2 (Or.inr (by simp)))
  have h_lt_hyp_862 : v.val v.deriv_norm_eventually_lem < 1 := v.artin_galois_iff_lem_208.1 (v.artin_galois_iff_lem_442.2 (Or.inr (by simp)))
  have coeff_ne_zero_of_val_lem : P0 ≠ ⊥ := by
    intro hbot
    have hm : algebraMap (valDef_28 v) S ⟨v.deriv_norm_eventually_lem, h_le_hyp_3274⟩ ∈ P0 := by
      rw [hmem, h_mem_hyp_3948]
      exact (core_arithmetic_eq_lem_15176 v.deriv_norm_eventually_lem).2.1 h_lt_hyp_862
    rw [hbot, Ideal.mem_bot] at hm
    have := congrArg (algebraMap S L) hm
    rw [h_mem_hyp_3948, map_zero, map_eq_zero_iff _ (algebraMap K L).injective] at this
    exact v.artin_galois_ne_zero_lem_320 this
  let P : IsDedekindDomain.HeightOneSpectrum S := ⟨P0, hprime, coeff_ne_zero_of_val_lem⟩
  have h_ideal_hyp_142 : P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (valDef_28 v)) := by
    constructor
    ext r
    show r ∈ IsLocalRing.maximalIdeal (valDef_28 v) ↔ algebraMap (valDef_28 v) S r ∈ P0
    rw [hmem, h_mem_hyp_3948, ValuationSubring.valuation_lt_one_iff, ← h_step_hyp_37730]
    exact (core_arithmetic_eq_lem_15176 (r : K)).2
  refine ⟨P, ?_, h_ideal_hyp_142⟩
  have hle : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L P ≤ valDef_28 w := by
    rintro x ⟨a, s, hs, rfl⟩
    have ha : w.val (algebraMap S L a) ≤ 1 := hS a
    have hs1 : w.val (algebraMap S L s) = 1 := by
      refine le_antisymm (hS s) ?_
      by_contra hc
      push Not at hc
      exact hs ((hmem s).2 hc)
    show w.val _ ≤ 1
    simp only [map_mul, map_inv₀]
    rw [hs1, inv_one, mul_one]
    exact ha
  have hne_top : valDef_28 w ≠ ⊤ := by
    intro htop
    have hx : w.deriv_norm_eventually_lem⁻¹ ∈ valDef_28 w := htop ▸ ValuationSubring.mem_top _
    have h1 : w.ArtinGaloisNs3068 w.deriv_norm_eventually_lem⁻¹ 0 := w.artin_galois_iff_lem_30.2 hx
    rcases w.artin_galois_iff_lem_442.1 h1 with h2 | h2
    · exact inv_ne_zero w.artin_galois_ne_zero_lem_320 h2
    · simp at h2
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hle hne_top
  apply artin_galois_eq_of_surj_val_lem_2 w.val (P.valuation L) w.surj (P.valuation_surjective L)
  rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring, heq]

theorem artin_galois_prop_of_prime_spectrum_ideal_lem_14 [Algebra K L] [IsScalarTower k K L] (v : Place k K)
    [IsDedekindDomain (valDef_28 v)]
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (valDef_28 v) S] [Algebra (valDef_28 v) L] [IsScalarTower (valDef_28 v) K L] [IsScalarTower (valDef_28 v) S L]
    [Module.IsTorsionFree (valDef_28 v) S]
    (P : IsDedekindDomain.HeightOneSpectrum S) [P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (valDef_28 v))]
    (w : Place k L) (hw : w.val = P.valuation L) :
    IsArtinGaloisPropPred20 (IsScalarTower.toAlgHom k K L) w v ((IsLocalRing.maximalIdeal (valDef_28 v)).ramificationIdx' P.asIdeal) := by
  have hp := ideal_ne_lem_30 v
  let p : IsDedekindDomain.HeightOneSpectrum (valDef_28 v) := ⟨IsLocalRing.maximalIdeal (valDef_28 v), inferInstance, hp⟩
  have : P.asIdeal.LiesOver p.asIdeal := inferInstance
  refine ⟨Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P.asIdeal p.ne_bot), fun a => ?_⟩
  have key := IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L p P a
  rw [val_eq_of_prime_spectrum_lem_74 v p] at key
  simp only [Place.nat_deg_exists_lem, IsScalarTower.coe_toAlgHom', hw, ← key, WithZero.log_pow]
  push_cast
  ring

theorem artin_galois_prop_of_prime_spectrum_ideal_lem_16 [Algebra K L] [IsScalarTower k K L] (v : Place k K)
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (valDef_28 v) S] [Algebra (valDef_28 v) L] [IsScalarTower (valDef_28 v) K L] [IsScalarTower (valDef_28 v) S L]
    [IsIntegralClosure S (valDef_28 v) L]
    (P : IsDedekindDomain.HeightOneSpectrum S) [P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (valDef_28 v))]
    (w : Place k L) (hw : w.val = P.valuation L) (ψ : TensorRestricts v →ₐ[k] TensorRestricts w)
    (hψ : ∀ a, ψ (zmodZmodDef v a) = zmodZmodDef w (algebraMap K L a)) :
    artinGaloisDef_56 ψ = (IsLocalRing.maximalIdeal (valDef_28 v)).inertiaDeg' P.asIdeal := by
  classical
  have : P.asIdeal.IsMaximal := P.isMaximal
  let _ : Field (S ⧸ P.asIdeal) := Ideal.Quotient.field _
  have hmem : ∀ x : S, algebraMap S L x ∈ valDef_28 w := by
    intro x
    show w.val (algebraMap S L x) ≤ 1
    rw [hw]; exact P.valuation_le_one x
  have hmax : ∀ y : valDef_28 w, y ∈ IsLocalRing.maximalIdeal (valDef_28 w) ↔ w.val (y : L) < 1 := by
    intro y
    rw [ValuationSubring.valuation_lt_one_iff]
    exact ((Valuation.isEquiv_valuation_valuationSubring w.val).lt_one_iff_lt_one).symm
  let g : S →+* valDef_28 w := (algebraMap S L).codRestrict (valDef_28 w) hmem
  let linear_recurrence_eq_lem_96 : S →+* TensorRestricts w := (IsLocalRing.residue (valDef_28 w)).comp g
  have core_arithmetic_eq_zero_lem_46 : ∀ a ∈ P.asIdeal, linear_recurrence_eq_lem_96 a = 0 := by
    intro a ha
    show IsLocalRing.residue (valDef_28 w) (g a) = 0
    rw [IsLocalRing.residue_eq_zero_iff, hmax]
    show w.val (algebraMap S L a) < 1
    rw [hw]; exact (P.valuation_lt_one_iff_mem a).2 ha
  let ideal_zmod_eventually_lem : S ⧸ P.asIdeal →+* TensorRestricts w := Ideal.Quotient.lift P.asIdeal linear_recurrence_eq_lem_96 core_arithmetic_eq_zero_lem_46
  have hj0 : Function.Bijective ideal_zmod_eventually_lem := by
    refine ⟨ideal_zmod_eventually_lem.injective, ?_⟩
    intro z
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
    have hy : P.valuation L (y : L) ≤ 1 := by rw [← hw]; exact y.2
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (y : L) hy
    have hd : linear_recurrence_eq_lem_96 d ≠ 0 := by
      intro h0
      have h1 : g d ∈ IsLocalRing.maximalIdeal (valDef_28 w) := (IsLocalRing.residue_eq_zero_iff _).1 h0
      rw [hmax] at h1
      change w.val (algebraMap S L d) < 1 at h1
      rw [hw, P.valuation_lt_one_iff_mem] at h1
      exact d.2 h1
    refine ⟨Ideal.Quotient.mk _ n * (Ideal.Quotient.mk _ (d : S))⁻¹, ?_⟩
    rw [map_mul, map_inv₀]
    show linear_recurrence_eq_lem_96 n * (linear_recurrence_eq_lem_96 d)⁻¹ = _
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    show IsLocalRing.residue (valDef_28 w) (g n) = IsLocalRing.residue (valDef_28 w) y * IsLocalRing.residue (valDef_28 w) (g d)
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    simp [g, hnd]
  let j : S ⧸ P.asIdeal ≃+* TensorRestricts w := RingEquiv.ofBijective ideal_zmod_eventually_lem hj0
  let i0 : TensorRestricts v →+* ψ.fieldRange := ψ.toRingHom.codRestrict ψ.fieldRange (fun x => ⟨x, rfl⟩)
  have matrix_linear_eq_zero_lem_1390 : Function.Bijective i0 := by
    refine ⟨i0.injective, ?_⟩
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  let i : (valDef_28 v ⧸ IsLocalRing.maximalIdeal (valDef_28 v)) ≃+* ψ.fieldRange := RingEquiv.ofBijective i0 matrix_linear_eq_zero_lem_1390
  have hc : (algebraMap ψ.fieldRange (TensorRestricts w)).comp i.toRingHom =
      j.toRingHom.comp (algebraMap (valDef_28 v ⧸ IsLocalRing.maximalIdeal (valDef_28 v)) (S ⧸ P.asIdeal)) := by
    ext r
    have hr : zmodZmodDef v (r : K) = Ideal.Quotient.mk (IsLocalRing.maximalIdeal (valDef_28 v)) r := by
      rw [zmodZmodDef, dif_pos r.2]; rfl
    show ψ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (valDef_28 v)) r) = ideal_zmod_eventually_lem (algebraMap _ _ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (valDef_28 v)) r))
    have hl : ψ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (valDef_28 v)) r) = zmodZmodDef w (algebraMap K L r) := by
      rw [← hr, hψ]
    rw [hl, Ideal.Quotient.algebraMap_mk_of_liesOver]
    show zmodZmodDef w (algebraMap K L r) = IsLocalRing.residue (valDef_28 w) (g (algebraMap (valDef_28 v) S r))
    have h_mem_hyp_2002 : algebraMap K L r ∈ valDef_28 w := by
      have : algebraMap K L r = algebraMap S L (algebraMap (valDef_28 v) S r) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (valDef_28 v) K L]; rfl
      rw [this]; exact hmem _
    rw [zmodZmodDef, dif_pos h_mem_hyp_2002]
    congr 1
    apply Subtype.ext
    show algebraMap K L r = algebraMap S L (algebraMap (valDef_28 v) S r)
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (valDef_28 v) K L]; rfl
  rw [Ideal.inertiaDeg'_algebraMap, artinGaloisDef_56]
  exact (Algebra.finrank_eq_of_equiv_equiv i j hc).symm

theorem finrank_sum_iff_of_separable_lem [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (v : Place k K) :
    ∃ (s : Finset (Place k L)) (e f : Place k L → ℕ),
      (∀ w e', IsArtinGaloisPropPred20 (IsScalarTower.toAlgHom k K L) w v e' ↔ w ∈ s ∧ e' = e w) ∧
      (∀ w ∈ s, ∀ ψ : TensorRestricts v →ₐ[k] TensorRestricts w, (∀ a, ψ (zmodZmodDef v a) = zmodZmodDef w (algebraMap K L a)) → artinGaloisDef_56 ψ = f w) ∧
      (∀ w ∈ s, 0 < f w) ∧ ∑ w ∈ s, e w * f w = Module.finrank K L := by
  classical
  haveI := artin_galois_eq_lem_2808 v
  letI : Algebra (valDef_28 v) L := ((algebraMap K L).comp (algebraMap (valDef_28 v) K)).toAlgebra
  haveI : IsScalarTower (valDef_28 v) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.IsTorsionFree (valDef_28 v) L := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap K L).injective.comp (IsFractionRing.injective (valDef_28 v) K))
  haveI : IsDedekindDomain (integralClosure (valDef_28 v) L) := integralClosure.isDedekindDomain (valDef_28 v) K L
  haveI : IsFractionRing (integralClosure (valDef_28 v) L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension (valDef_28 v) K L (integralClosure (valDef_28 v) L)
  haveI : Module.Finite (valDef_28 v) (integralClosure (valDef_28 v) L) :=
    IsIntegralClosure.finite (valDef_28 v) K L (integralClosure (valDef_28 v) L)
  haveI : Module.IsTorsionFree (valDef_28 v) (integralClosure (valDef_28 v) L) :=
    IsIntegralClosure.isTorsionFree (valDef_28 v) L
  have hp0 := ideal_ne_lem_30 v
  have hsum := Ideal.sum_ramification_inertia (integralClosure (valDef_28 v) L) K L hp0
  set p := IsLocalRing.maximalIdeal (valDef_28 v) with h_step_hyp_13888
  set T := IsDedekindDomain.primesOverFinset p (integralClosure (valDef_28 v) L) with hT
  have h_step_hyp_29812 : ∀ P, P ∈ T ↔ P.IsPrime ∧ P.LiesOver p := fun P => by
    rw [hT, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  choose W hW using fun (P : IsDedekindDomain.HeightOneSpectrum (integralClosure (valDef_28 v) L)) =>
    val_eq_of_prime_spectrum_lem_12 (k := k) (L := L) v P
  have h_step_hyp_63254 : Function.Injective W := fun P Q h => by
    apply IsDedekindDomain.HeightOneSpectrum.valuation_injective (K := L)
    rw [← hW P, ← hW Q, h]
  let H : T → IsDedekindDomain.HeightOneSpectrum (integralClosure (valDef_28 v) L) := fun P =>
    ⟨P.1, ((h_step_hyp_29812 P.1).1 P.2).1, by
      haveI := ((h_step_hyp_29812 P.1).1 P.2).2
      exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P.1⟩
  have h_inj_hyp_38 : Function.Injective H := fun P Q h => Subtype.ext (congrArg (·.asIdeal) h)
  let PolynomialRingsNs922 : Place k L → Ideal (integralClosure (valDef_28 v) L) := fun w =>
    if h : ∃ P, W P = w then h.choose.asIdeal else ⊥
  have h_eq_hyp_998 : ∀ P, PolynomialRingsNs922 (W P) = P.asIdeal := fun P => by
    have h : ∃ Q, W Q = W P := ⟨P, rfl⟩
    simp only [PolynomialRingsNs922, dif_pos h]
    rw [h_step_hyp_63254 h.choose_spec]
  refine ⟨T.attach.image (fun P => W (H P)), fun w => p.ramificationIdx' (PolynomialRingsNs922 w),
    fun w => p.inertiaDeg' (PolynomialRingsNs922 w), ?_, ?_, ?_, ?_⟩
  · intro w e'
    constructor
    · intro h
      obtain ⟨P, hP, hlo⟩ := prime_spectrum_ideal_val_eq_lem v (S := integralClosure (valDef_28 v) L) w e' h
      have hwP : w = W P := Place.ext (by rw [hP, hW P])
      subst hwP
      have h_step_hyp_50318 : P.asIdeal ∈ T := (h_step_hyp_29812 _).2 ⟨P.isPrime, hlo⟩
      refine ⟨Finset.mem_image.2 ⟨⟨P.asIdeal, h_step_hyp_50318⟩, Finset.mem_attach _ _, ?_⟩, ?_⟩
      · congr 1
      · have hl := artin_galois_prop_of_prime_spectrum_ideal_lem_14 v P (W P) (hW P)
        have h1 := h.2 v.deriv_norm_eventually_lem
        have h2 := hl.2 v.deriv_norm_eventually_lem
        beta_reduce
        rw [h_eq_hyp_998 P]
        simp only [Place.artin_galois_eq_zero_lem_734, mul_one] at h1 h2
        exact_mod_cast h1.symm.trans h2
    · rintro ⟨hw, rfl⟩
      obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
      haveI : (H P).asIdeal.LiesOver p := ((h_step_hyp_29812 P.1).1 P.2).2
      beta_reduce
      rw [h_eq_hyp_998]
      exact artin_galois_prop_of_prime_spectrum_ideal_lem_14 v (H P) (W (H P)) (hW _)
  · intro w hw ψ hψ
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    haveI : (H P).asIdeal.LiesOver p := ((h_step_hyp_29812 P.1).1 P.2).2
    beta_reduce
    rw [h_eq_hyp_998]
    exact artin_galois_prop_of_prime_spectrum_ideal_lem_16 v (H P) (W (H P)) (hW _) ψ hψ
  · intro w hw
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    haveI : (H P).asIdeal.LiesOver p := ((h_step_hyp_29812 P.1).1 P.2).2
    beta_reduce
    rw [h_eq_hyp_998]
    exact Ideal.inertiaDeg'_pos p (H P).asIdeal
  · rw [Finset.sum_image (fun P _ Q _ h => h_inj_hyp_38 (h_step_hyp_63254 h)), ← hsum, ← Finset.sum_attach T]
    refine Finset.sum_congr rfl fun P _ => ?_
    beta_reduce
    rw [h_eq_hyp_998]

theorem sum_iff_of_separable_lem (hφ : 0 < artinGaloisDef_56 φ) [Algebra.IsSeparable φ.fieldRange L] (v : Place k K) :
    ∃ (s : Finset (Place k L)) (e f : Place k L → ℕ), (∀ w e', IsArtinGaloisPropPred20 φ w v e' ↔ w ∈ s ∧ e' = e w) ∧
      (∀ w ∈ s, ∀ ψ : TensorRestricts v →ₐ[k] TensorRestricts w, (∀ a, ψ (zmodZmodDef v a) = zmodZmodDef w (φ a)) → artinGaloisDef_56 ψ = f w) ∧
      (∀ w ∈ s, 0 < f w) ∧ ∑ w ∈ s, e w * f w = artinGaloisDef_56 φ := by
  let _ : Algebra K L := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  have h_step_hyp_4032 : IsScalarTower.toAlgHom k K L = φ := AlgHom.ext fun _ => rfl
  let i : K ≃+* φ.fieldRange := RingEquiv.ofBijective
    ({ toFun := fun a => ⟨φ a, φ.mem_fieldRange.2 ⟨a, rfl⟩⟩
       map_one' := by ext; simp
       map_mul' := fun a b => by ext; simp
       map_zero' := by ext; simp
       map_add' := fun a b => by ext; simp } : K →+* φ.fieldRange)
    ⟨fun a b h => φ.toRingHom.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨a, rfl⟩ := φ.mem_fieldRange.1 hx
      exact ⟨a, rfl⟩⟩
  have he : (algebraMap K L).comp i.symm.toRingHom =
      (RingEquiv.refl L).toRingHom.comp (algebraMap φ.fieldRange L) := by
    ext ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := φ.mem_fieldRange.1 hx
    have : i.symm ⟨φ a, hx⟩ = a := i.symm_apply_eq.2 rfl
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this]
    rfl
  have hfin : Module.finrank K L = artinGaloisDef_56 φ :=
    (Algebra.finrank_eq_of_equiv_equiv i.symm (RingEquiv.refl L) he).symm
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_equiv_equiv i.symm (RingEquiv.refl L) he
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (hfin ▸ hφ)
  obtain ⟨s, e, f, h1, h2, h3, h4⟩ := finrank_sum_iff_of_separable_lem v (k := k) (K := K) (L := L)
  refine ⟨s, e, f, ?_, h2, h3, h4.trans hfin⟩
  rw [← h_step_hyp_4032]
  exact h1
theorem galois_prop_of_separable_lem (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] :
    IsGalois F (IntermediateField.normalClosure F E (AlgebraicClosure E)) := by
  have : IsAlgClosure F (AlgebraicClosure E) :=
    ⟨AlgebraicClosure.isAlgClosed E, Algebra.IsAlgebraic.trans F E (AlgebraicClosure E)⟩
  have hle : IntermediateField.normalClosure F E (AlgebraicClosure E) ≤ separableClosure F (AlgebraicClosure E) := by
    rw [normalClosure_le_iff]
    rintro f _ ⟨x, rfl⟩
    rw [mem_separableClosure_iff]
    exact (Algebra.IsSeparable.isSeparable F x).map f f.injective
  have : Algebra.IsSeparable F (IntermediateField.normalClosure F E (AlgebraicClosure E)) :=
    Algebra.IsSeparable.of_algHom F _ (IntermediateField.inclusion hle)
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

theorem artin_galois_prop_of_galois_lem_14 (A T F M : Type) [CommRing A] [IsDomain A] [CommRing T] [IsDomain T] [Algebra A T]
    [FaithfulSMul A T] [Field F] [Field M] [Algebra A F] [IsFractionRing A F] [Algebra T M] [IsFractionRing T M]
    [Algebra F M] [Algebra A M] [IsScalarTower A F M] [IsScalarTower A T M] [IsGalois F M] :
    letI := FractionRing.liftAlgebra A (FractionRing T); IsGalois (FractionRing A) (FractionRing T) := by
  let _ : Algebra (FractionRing A) (FractionRing T) := FractionRing.liftAlgebra A _
  have := FractionRing.isScalarTower_liftAlgebra A (FractionRing T)
  exact IsGalois.of_equiv_equiv (F := F) (E := M) (f := (FractionRing.algEquiv A F).symm.toRingEquiv)
      (g := (FractionRing.algEquiv T M).symm.toRingEquiv) <| RingHom.ext fun x =>
        IsFractionRing.algEquiv_commutes (FractionRing.algEquiv A F).symm (FractionRing.algEquiv T M).symm x

theorem artin_galois_prop_lem_1884 {A B T : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [CommRing T] [IsDedekindDomain T] [Algebra A B] [Algebra B T] [Algebra A T] [IsScalarTower A B T]
    [Module.Finite A B] [Module.Finite B T] [Module.Finite A T]
    [Module.IsTorsionFree A B] [Module.IsTorsionFree B T] [Module.IsTorsionFree A T]
    (hA : letI := FractionRing.liftAlgebra A (FractionRing T); IsGalois (FractionRing A) (FractionRing T))
    (hB : letI := FractionRing.liftAlgebra B (FractionRing T); IsGalois (FractionRing B) (FractionRing T))
    (P : Ideal B) (p : Ideal A) [P.LiesOver p] [P.IsMaximal] [p.IsMaximal] :
    Ideal.relNorm A P = p ^ P.inertiaDeg A := by
  let _ : Algebra (FractionRing A) (FractionRing T) := FractionRing.liftAlgebra A _
  let _ : Algebra (FractionRing B) (FractionRing T) := FractionRing.liftAlgebra B _
  obtain ⟨Q, hQ₁, hQ₂⟩ : ∃ Q : Ideal T, Q.IsMaximal ∧ Q.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  have : Q.LiesOver p := Ideal.LiesOver.trans Q P p
  have h1 : Ideal.relNorm A Q = p ^ Q.inertiaDeg A := Ideal.relNorm_eq_pow_of_isPrime_isGalois Q p
  have h2 : Ideal.relNorm B Q = P ^ Q.inertiaDeg B := Ideal.relNorm_eq_pow_of_isPrime_isGalois Q P
  have h3 : Ideal.relNorm A (Ideal.relNorm B Q) = Ideal.relNorm A Q := Ideal.relNorm_relNorm A B Q
  have h4 : Q.inertiaDeg A = P.inertiaDeg A * Q.inertiaDeg B := Ideal.inertiaDeg_tower (R := A) P Q
  rw [← h3, h2, map_pow, h4, pow_mul] at h1
  exact (pow_left_inj (Ideal.inertiaDeg_pos Q B).ne').mp h1

theorem ideal_eq_of_separable_lem {A B F E : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B] [Field F] [Field E] [Algebra A F] [IsFractionRing A F]
    [Algebra B E] [IsFractionRing B E] [Algebra F E] [Algebra A E] [IsScalarTower A F E] [IsScalarTower A B E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] (P : Ideal B) (p : Ideal A) [P.LiesOver p] [P.IsMaximal] [p.IsMaximal] :
    Ideal.relNorm A P = p ^ P.inertiaDeg A := by
  let M := IntermediateField.normalClosure F E (AlgebraicClosure E)
  have : IsGalois F M := galois_prop_of_separable_lem F E
  have : IsGalois E M := IsGalois.tower_top_of_isGalois F E M
  let _ : Algebra B M := ((algebraMap E M).comp (algebraMap B E)).toAlgebra
  have : IsScalarTower B E M := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra A M := ((algebraMap F M).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F M := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional E M := Module.Finite.right F E M
  have : FaithfulSMul B M := (faithfulSMul_iff_algebraMap_injective B M).mpr
    ((FaithfulSMul.algebraMap_injective E M).comp (FaithfulSMul.algebraMap_injective B E))
  let T := integralClosure B M
  have : IsFractionRing T M := integralClosure.isFractionRing_of_finite_extension E M
  have : IsIntegrallyClosed T := integralClosure.isIntegrallyClosedOfFiniteExtension E
  have : Module.Finite B T := IsIntegralClosure.finite B E M T
  have : IsDedekindDomain T := integralClosure.isDedekindDomain B E M
  let _ : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite A T := Module.Finite.trans B T
  have : Module.IsTorsionFree B T := Subalgebra.instIsTorsionFree (integralClosure B M)
  have : IsScalarTower A T M := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap F M (algebraMap A F a) = algebraMap E M (algebraMap B E (algebraMap A B a))
    rw [← IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A F E,
      ← IsScalarTower.algebraMap_apply F E M])
  have : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective A T).mpr
    ((FaithfulSMul.algebraMap_injective B T).comp (FaithfulSMul.algebraMap_injective A B))
  have : Module.IsTorsionFree A T := inferInstance
  have : IsScalarTower B T M := inferInstance
  exact artin_galois_prop_lem_1884 (T := T) (artin_galois_prop_of_galois_lem_14 A T F M)
    (artin_galois_prop_of_galois_lem_14 B T E M) P p

theorem ideal_eq_of_prime_spectrum_val_lem {A F : Type} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    (P : IsDedekindDomain.HeightOneSpectrum A) (x : F) (hx : P.valuation F x ≤ 1) :
    ∃ a s : A, s ∉ P.asIdeal ∧ x * algebraMap A F s = algebraMap A F a := by
  obtain ⟨n, d, h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq x
  · exact ⟨n, d, d.2, h⟩
  · refine ⟨d, n, ?_, h⟩
    intro hn
    have h1 : P.valuation F (algebraMap A F d) = 1 :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) P).2 d.2
    have h2 : P.valuation F (algebraMap A F n) < 1 :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P n).2 hn
    have h3 := congrArg (P.valuation F) h
    rw [map_mul, h1] at h3
    have h4 : P.valuation F x * P.valuation F (algebraMap A F n) < 1 :=
      (mul_le_of_le_one_left' hx).trans_lt h2
    rw [h3] at h4
    exact lt_irrefl _ h4

theorem artin_galois_eq_of_prime_spectrum_ideal_lem_22 {A F : Type} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] (P : IsDedekindDomain.HeightOneSpectrum A) (u : Valuation F (WithZero (Multiplicative ℤ)))
    (h1 : ∀ a : A, u (algebraMap A F a) ≤ 1) (h2 : ∀ a : A, u (algebraMap A F a) < 1 ↔ a ∈ P.asIdeal)
    (y : F) (hy : P.valuation F y = 1) : u y = 1 := by
  obtain ⟨a, s, hs, h⟩ := ideal_eq_of_prime_spectrum_val_lem P y hy.le
  have hus : u (algebraMap A F s) = 1 := le_antisymm (h1 s) (not_lt.1 fun h => hs ((h2 s).1 h))
  have hPa : P.valuation F (algebraMap A F a) = 1 := by
    rw [← h, map_mul, hy, one_mul]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) P).2 hs
  have ha : a ∉ P.asIdeal :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) P).1 hPa
  have hua : u (algebraMap A F a) = 1 := le_antisymm (h1 a) (not_lt.1 fun h => ha ((h2 a).1 h))
  have h3 := congrArg u h
  rw [map_mul, hus, hua, mul_one] at h3
  exact h3

theorem val_eq_of_prime_spectrum_ideal_lem_16 {A F : Type} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    (P : IsDedekindDomain.HeightOneSpectrum A) (u : Valuation F (WithZero (Multiplicative ℤ))) (hu : Function.Surjective u)
    (h1 : ∀ a : A, u (algebraMap A F a) ≤ 1) (h2 : ∀ a : A, u (algebraMap A F a) < 1 ↔ a ∈ P.asIdeal) :
    u = P.valuation F := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer' F
  have hπ' : P.valuation F (algebraMap A F π) = WithZero.exp (-1) := hπ
  have nat_deg_lt_fld_2 : algebraMap A F π ≠ 0 := by
    intro h; rw [h, map_zero] at hπ'; exact WithZero.exp_ne_zero hπ'.symm
  have h_ideal_norm_ideal_eq_hyp_4 : π ∈ P.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P π]
    change P.valuation F (algebraMap A F π) < 1
    rw [hπ', ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hg1 : u (algebraMap A F π) < 1 := (h2 π).2 h_ideal_norm_ideal_eq_hyp_4
  have hg0 : u (algebraMap A F π) ≠ 0 := (Valuation.ne_zero_iff u).2 nat_deg_lt_fld_2
  have key : ∀ x : F, x ≠ 0 →
      WithZero.log (u x) = - WithZero.log (P.valuation F x) * WithZero.log (u (algebraMap A F π)) := by
    intro x hx
    have hPx : P.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have h_step_hyp_61118 : u x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    set m := WithZero.log (P.valuation F x)
    have core_arithmetic_eq_lem_15176 : P.valuation F (x * (algebraMap A F π) ^ m) = 1 := by
      rw [map_mul, map_zpow₀, hπ', ← WithZero.exp_log hPx, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp [m]
    have hu1 := artin_galois_eq_of_prime_spectrum_ideal_lem_22 P u h1 h2 _ core_arithmetic_eq_lem_15176
    rw [map_mul, map_zpow₀] at hu1
    have := congrArg WithZero.log hu1
    rw [WithZero.log_mul h_step_hyp_61118 (zpow_ne_zero _ hg0), WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at this
    linarith
  have hc : WithZero.log (u (algebraMap A F π)) = -1 := by
    obtain ⟨z, hz⟩ := hu (WithZero.exp (-1))
    have h_step_hyp_21172 : z ≠ 0 := by
      rintro rfl; rw [map_zero] at hz; exact WithZero.exp_ne_zero hz.symm
    have hk := key z h_step_hyp_21172
    rw [hz, WithZero.log_exp] at hk
    have hneg : WithZero.log (u (algebraMap A F π)) < 0 := by
      rw [← WithZero.log_one]
      exact (WithZero.log_lt_log hg0 one_ne_zero).2 hg1
    have hmul : (WithZero.log (P.valuation F z)) * WithZero.log (u (algebraMap A F π)) = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmul with h | h <;> omega
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have hPx : P.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h_step_hyp_61118 : u x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hk := key x hx
  rw [hc] at hk
  rw [← WithZero.exp_log h_step_hyp_61118, ← WithZero.exp_log hPx, hk]
  congr 1
  ring

theorem artin_galois_prop_lem_1506 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) :
    IsDiscreteValuationRing (valDef_28 v) := by
  have hP : IsPrincipalIdealRing (valDef_28 v) := by
    rw [(Valuation.valuationSubring.integers v.val).isPrincipalIdealRing_iff_not_denselyOrdered,
      WithZero.denselyOrdered_set_iff_subsingleton]
    intro h
    have h1 := h (Set.mem_range_self (1 : K)) (Set.mem_range_self v.deriv_norm_eventually_lem)
    rw [map_one, v.artin_galois_ne_zero_lem_228] at h1
    have h2 := congrArg WithZero.log h1
    rw [WithZero.log_exp] at h2
    simp at h2
  refine { toIsPrincipalIdealRing := hP, toIsLocalRing := inferInstance, not_a_field' := ?_ }
  intro h
  have hle : v.val v.deriv_norm_eventually_lem ≤ 1 := by rw [v.artin_galois_ne_zero_lem_228]; decide
  have hu : (⟨v.deriv_norm_eventually_lem, hle⟩ : valDef_28 v) ∈ IsLocalRing.maximalIdeal (valDef_28 v) := by
    rw [Valuation.mem_maximalIdeal_iff]
    change v.val v.deriv_norm_eventually_lem < 1
    rw [v.artin_galois_ne_zero_lem_228]; decide
  rw [h, Ideal.mem_bot] at hu
  exact v.artin_galois_ne_zero_lem_320 (congrArg Subtype.val hu)

theorem ideal_prop_of_prime_spectrum_lem {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [IsLocalRing A] (p : IsDedekindDomain.HeightOneSpectrum A)
    (P : IsDedekindDomain.HeightOneSpectrum B) : P.asIdeal.LiesOver p.asIdeal := by
  have matrix_linear_eq_lem_7668 : p.asIdeal = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal p.isMaximal
  have coeff_ne_zero_of_val_lem : P.asIdeal.under A ≠ ⊥ := fun h => P.ne_bot (Ideal.eq_bot_of_under_eq_bot h)
  have hmax : (P.asIdeal.under A).IsMaximal :=
    Ideal.IsPrime.isMaximal (Ideal.IsPrime.under A P.asIdeal) coeff_ne_zero_of_val_lem
  constructor
  rw [matrix_linear_eq_lem_7668, IsLocalRing.eq_maximalIdeal hmax]

theorem artin_galois_prop_of_prime_spectrum_separable_lem {A B F E : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B] [Field F] [Field E] [Algebra A F] [IsFractionRing A F]
    [Algebra B E] [IsFractionRing B E] [Algebra F E] [Algebra A E] [IsScalarTower A F E] [IsScalarTower A B E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] [IsLocalRing A] (p : IsDedekindDomain.HeightOneSpectrum A)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum B)) (hS : ∀ P, P ∈ S) (b : B) (hb : b ≠ 0) :
    -WithZero.log (p.intValuation (Algebra.intNorm A B b)) =
      ∑ P ∈ S, (P.asIdeal.inertiaDeg A : ℤ) * -WithZero.log (P.intValuation b) := by
  classical
  have polynomial_rings_eq_lem_496 : Ideal.span ({b} : Set B) ≠ 0 := by
    simpa [Ideal.span_singleton_eq_bot] using hb
  set c : IsDedekindDomain.HeightOneSpectrum B → ℕ := fun P =>
    (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span ({b} : Set B))).factors with hc
  have h_mem_hyp_2074 : Ideal.span {Algebra.intNorm A B b} =
      p.asIdeal ^ (∑ P ∈ S, P.asIdeal.inertiaDeg A * c P) := by
    rw [← Ideal.relNorm_singleton, ← Ideal.finprod_heightOneSpectrum_factorization polynomial_rings_eq_lem_496,
      finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun P _ => hS P), map_prod,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun P _ => ?_
    have := ideal_prop_of_prime_spectrum_lem p P
    have := P.isMaximal
    have := p.isMaximal
    rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, map_pow,
      ideal_eq_of_separable_lem (F := F) (E := E) P.asIdeal p.asIdeal, ← pow_mul]
  have hN : Algebra.intNorm A B b ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at h_mem_hyp_2074
    exact pow_ne_zero _ p.ne_bot h_mem_hyp_2074.symm
  have hR : ∀ P : IsDedekindDomain.HeightOneSpectrum B, -WithZero.log (P.intValuation b) = (c P : ℤ) := by
    intro P
    rw [P.intValuation_if_neg hb, WithZero.log_exp, neg_neg]
  simp_rw [hR]
  rw [p.intValuation_if_neg hN, WithZero.log_exp, neg_neg, h_mem_hyp_2074, Associates.mk_pow,
    Associates.count_pow (Associates.mk_ne_zero.mpr p.ne_bot) p.associates_irreducible,
    Associates.count_self p.associates_irreducible, mul_one]
  push_cast
  rfl

theorem artin_galois_prop_of_ideal_lem_38 {k K L B : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (v : Place k K) (w : Place k L) [CommRing B] [IsDomain B] [Algebra B L] [Algebra (valDef_28 v) B]
    [Algebra (valDef_28 v) L] [IsScalarTower (valDef_28 v) K L] [IsScalarTower (valDef_28 v) B L] (P : Ideal B) [P.IsMaximal]
    [P.LiesOver (IsLocalRing.maximalIdeal (valDef_28 v))] (hle : ∀ b : B, w.val (algebraMap B L b) ≤ 1)
    (hlt : ∀ b : B, w.val (algebraMap B L b) < 1 ↔ b ∈ P)
    (hloc : ∀ x : L, w.val x ≤ 1 → ∃ b s : B, s ∉ P ∧ x * algebraMap B L s = algebraMap B L b)
    (ψ : TensorRestricts v →ₐ[k] TensorRestricts w) (hψ : ∀ a, ψ (zmodZmodDef v a) = zmodZmodDef w (algebraMap K L a)) :
    artinGaloisDef_56 ψ = P.inertiaDeg (valDef_28 v) := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal (valDef_28 v)) P, artinGaloisDef_56]
  let g : B →+* TensorRestricts w := (IsLocalRing.residue (valDef_28 w)).comp
    ((algebraMap B L).codRestrict (valDef_28 w).toSubring (fun b => (Valuation.mem_valuationSubring_iff _ _).2 (hle b)))
  have hg : ∀ b, g b = 0 ↔ b ∈ P := by
    intro b
    rw [← hlt b]
    simp only [g, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [(Valuation.valuationSubring.integers w.val).isUnit_iff_valuation_eq_one]
    show ¬ w.val (algebraMap B L b) = 1 ↔ _
    exact ⟨fun h => lt_of_le_of_ne (hle b) h, fun h => h.ne⟩
  let gb : B ⧸ P →+* TensorRestricts w := Ideal.Quotient.lift P g (fun b hb => (hg b).2 hb)
  have artin_galois_eq_lem_782 : ∀ b, gb (Ideal.Quotient.mk P b) = g b := fun b => Ideal.Quotient.lift_mk _ _ _
  have hinj : Function.Injective gb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [artin_galois_eq_lem_782] at hx
    exact (hg b).1 hx
  have hsurj : Function.Surjective gb := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨b, s, hs, hbs⟩ := hloc x ((Valuation.mem_valuationSubring_iff _ _).1 x.2)
    have hs0 : Ideal.Quotient.mk P s ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨t, ht⟩ := Ideal.Quotient.exists_inv hs0
    refine ⟨Ideal.Quotient.mk P b * t, ?_⟩
    have h1 : gb (Ideal.Quotient.mk P s) * gb t = 1 := by rw [← map_mul, ht, map_one]
    have h2 : IsLocalRing.residue (valDef_28 w) x * g s = g b := by
      simp only [g, RingHom.comp_apply, ← map_mul]
      congr 1
      exact Subtype.ext hbs
    rw [map_mul, artin_galois_eq_lem_782, ← h2, mul_assoc, ← artin_galois_eq_lem_782, h1, mul_one]
  let j : (B ⧸ P) ≃+* TensorRestricts w := RingEquiv.ofBijective gb ⟨hinj, hsurj⟩
  let i : (valDef_28 v ⧸ IsLocalRing.maximalIdeal (valDef_28 v)) ≃+* ψ.fieldRange := (AlgEquiv.ofInjectiveField ψ).toRingEquiv
  symm
  apply Algebra.finrank_eq_of_equiv_equiv i j
  apply Ideal.Quotient.ringHom_ext
  ext a
  have hmem : algebraMap K L (a : K) = algebraMap B L (algebraMap (valDef_28 v) B a) := by
    rw [← IsScalarTower.algebraMap_apply (valDef_28 v) B L, IsScalarTower.algebraMap_apply (valDef_28 v) K L]
    rfl
  have hL : ψ (Ideal.Quotient.mk _ a) = zmodZmodDef w (algebraMap K L a) := by
    rw [← hψ]
    congr 1
    rw [zmodZmodDef, dite_eq_left a.2]
    rfl
  have hR : j (algebraMap (valDef_28 v ⧸ IsLocalRing.maximalIdeal (valDef_28 v)) (B ⧸ P) (Ideal.Quotient.mk _ a)) =
      g (algebraMap (valDef_28 v) B a) := artin_galois_eq_lem_782 _
  show (ψ (Ideal.Quotient.mk _ a) : TensorRestricts w) = j (algebraMap _ _ (Ideal.Quotient.mk _ a))
  rw [hL, hR, zmodZmodDef, dite_eq_left (by rw [hmem]; exact (Valuation.mem_valuationSubring_iff _ _).2 (hle _))]
  simp only [g, RingHom.comp_apply]
  congr 1
  exact Subtype.ext hmem

theorem artin_galois_iff_lem_414 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (v : Place k K) (w : Place k L) (e : ℕ) (h : IsArtinGaloisPropPred20 (IsScalarTower.toAlgHom k K L) w v e)
    (a : K) : (v.val a ≤ 1 ↔ w.val (algebraMap K L a) ≤ 1) ∧ (v.val a < 1 ↔ w.val (algebraMap K L a) < 1) := by
  have ho := h.2 a
  simp only [IsScalarTower.coe_toAlgHom'] at ho
  by_cases ha : a = 0
  · simp [ha]
  have ha' : algebraMap K L a ≠ 0 := by simpa using ha
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  rw [← v.artin_galois_iff_lem_30, ← w.artin_galois_iff_lem_30, ← v.artin_galois_iff_lem_208, ← w.artin_galois_iff_lem_208, v.artin_galois_iff_lem_16 ha, w.artin_galois_iff_lem_16 ha', v.artin_galois_iff_lem_16 ha,
    w.artin_galois_iff_lem_16 ha', ho]
  constructor <;> constructor <;> intro hh <;> nlinarith

theorem artin_galois_le_lem_1766 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (v : Place k K) (w : Place k L) (e : ℕ) (h : IsArtinGaloisPropPred20 (IsScalarTower.toAlgHom k K L) w v e)
    [Algebra (valDef_28 v) L] [IsScalarTower (valDef_28 v) K L] (x : L) (hx : IsIntegral (valDef_28 v) x) : w.val x ≤ 1 := by
  let φ : valDef_28 v →+* valDef_28 w := ((algebraMap K L).comp (algebraMap (valDef_28 v) K)).codRestrict (valDef_28 w).toSubring
    (fun a => (Valuation.mem_valuationSubring_iff _ _).2
      ((artin_galois_iff_lem_414 v w e h a).1.1 ((Valuation.mem_valuationSubring_iff _ _).1 a.2)))
  letI : Algebra (valDef_28 v) (valDef_28 w) := φ.toAlgebra
  haveI : IsScalarTower (valDef_28 v) (valDef_28 w) L := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply (valDef_28 v) K L]; rfl)
  have hx' : IsIntegral (valDef_28 w) x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  rw [← hy]
  exact (Valuation.mem_valuationSubring_iff _ _).1 y.2

theorem sum_mem_of_separable_lem [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] (v : Place k K)
    (s : Finset (Place k L)) (f : Place k L → ℕ) (hs : ∀ w, w ∈ s ↔ ∃ e, IsArtinGaloisPropPred20 (IsScalarTower.toAlgHom k K L) w v e)
    (hf : ∀ w ∈ s, ∀ ψ : TensorRestricts v →ₐ[k] TensorRestricts w, (∀ a, ψ (zmodZmodDef v a) = zmodZmodDef w (algebraMap K L a)) → artinGaloisDef_56 ψ = f w) (a : L) :
    v.nat_deg_exists_lem (Algebra.norm K a) = ∑ w ∈ s, f w * w.nat_deg_exists_lem a := by
  classical
  letI : Algebra (valDef_28 v) L := ((algebraMap K L).comp (algebraMap (valDef_28 v) K)).toAlgebra
  haveI : IsScalarTower (valDef_28 v) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsDiscreteValuationRing (valDef_28 v) := artin_galois_prop_lem_1506 v
  let B := integralClosure (valDef_28 v) L
  haveI : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain (valDef_28 v) K L _
  haveI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  haveI : Module.Finite (valDef_28 v) B := IsIntegralClosure.finite (valDef_28 v) K L _
  haveI : Module.IsTorsionFree (valDef_28 v) B := Module.isTorsionFree_iff_algebraMap_injective.2 (fun x y h => by
    have h' := congrArg (algebraMap B L) h
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (valDef_28 v) K L, IsScalarTower.algebraMap_apply (valDef_28 v) K L] at h'
    exact Subtype.ext ((algebraMap K L).injective h'))
  let p : IsDedekindDomain.HeightOneSpectrum (valDef_28 v) :=
    ⟨IsLocalRing.maximalIdeal _, inferInstance, IsDiscreteValuationRing.not_a_field _⟩
  have core_arithmetic_eq_lem_15176 : v.val = p.valuation K := val_eq_of_prime_spectrum_ideal_lem_16 p v.val v.surj
    (fun a => (Valuation.mem_valuationSubring_iff _ _).1 a.2) (fun a => (Valuation.mem_maximalIdeal_iff _ _).symm)
  have hle : ∀ w ∈ s, ∀ b : B, w.val (algebraMap B L b) ≤ 1 := fun w hw b => by
    obtain ⟨e, he⟩ := (hs w).1 hw
    exact artin_galois_le_lem_1766 v w e he _ b.2
  let ρ : ∀ w ∈ s, B →+* valDef_28 w := fun w hw => (algebraMap B L).codRestrict (valDef_28 w).toSubring
    (fun b => (Valuation.mem_valuationSubring_iff _ _).2 (hle w hw b))
  have hmem : ∀ w (hw : w ∈ s) (b : B), b ∈ Ideal.comap (ρ w hw) (IsLocalRing.maximalIdeal (valDef_28 w)) ↔
      w.val (algebraMap B L b) < 1 := fun w hw b => by
    rw [Ideal.mem_comap]; exact Valuation.mem_maximalIdeal_iff _ _
  have hu : v.deriv_norm_eventually_lem ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 (by rw [v.artin_galois_ne_zero_lem_228]; decide)
  let c0 : B := algebraMap (valDef_28 v) B ⟨v.deriv_norm_eventually_lem, hu⟩
  have hc0 : algebraMap B L c0 = algebraMap K L v.deriv_norm_eventually_lem := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (valDef_28 v) K L]; rfl
  have h_ne_zero_hyp_1602 : c0 ≠ 0 := by
    intro h0
    have := congrArg (algebraMap B L) h0
    rw [hc0, map_zero] at this
    exact v.artin_galois_ne_zero_lem_320 ((map_eq_zero_iff _ (algebraMap K L).injective).1 this)
  have h_mem_hyp_2380 : ∀ w ∈ s, w.val (algebraMap B L c0) < 1 := fun w hw => by
    obtain ⟨e, he⟩ := (hs w).1 hw
    rw [hc0]
    exact ((artin_galois_iff_lem_414 v w e he v.deriv_norm_eventually_lem).2).1 (by rw [v.artin_galois_ne_zero_lem_228]; decide)
  let PolynomialRingsNs922 : ∀ w ∈ s, IsDedekindDomain.HeightOneSpectrum B := fun w hw =>
    ⟨Ideal.comap (ρ w hw) (IsLocalRing.maximalIdeal (valDef_28 w)), Ideal.comap_isPrime _ _, by
      intro hbot
      have h1 := (hmem w hw c0).2 (h_mem_hyp_2380 w hw)
      rw [hbot] at h1
      exact h_ne_zero_hyp_1602 ((Submodule.mem_bot _).1 h1)⟩
  have h_step_hyp_5184 : ∀ w (hw : w ∈ s), w.val = (PolynomialRingsNs922 w hw).valuation L := fun w hw =>
    val_eq_of_prime_spectrum_ideal_lem_16 (PolynomialRingsNs922 w hw) w.val w.surj (hle w hw) (fun b => (hmem w hw b).symm)

  have val_fld_1804 : ∀ Q : IsDedekindDomain.HeightOneSpectrum B, Q.asIdeal.LiesOver p.asIdeal := fun Q => by
    constructor
    haveI : Q.asIdeal.IsMaximal := Q.isMaximal
    have hm : (Q.asIdeal.under (valDef_28 v)).IsMaximal := inferInstance
    exact (IsLocalRing.eq_maximalIdeal hm).symm
  have hsurj : ∀ Q : IsDedekindDomain.HeightOneSpectrum B, ∃ w, ∃ hw : w ∈ s, PolynomialRingsNs922 w hw = Q := fun Q => by
    haveI := val_fld_1804 Q
    have hlo := fun x : K => IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L p Q x
    have he : p.asIdeal.ramificationIdx' Q.asIdeal ≠ 0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q.asIdeal p.ne_bot
    let h_step_hyp_29826 : Place k L := ⟨Q.valuation L, Q.valuation_surjective L, fun c hc => by
      rw [IsScalarTower.algebraMap_apply k K L, ← hlo, ← core_arithmetic_eq_lem_15176, v.const c hc, one_pow]⟩
    have hL : IsArtinGaloisPropPred20 (IsScalarTower.toAlgHom k K L) h_step_hyp_29826 v (p.asIdeal.ramificationIdx' Q.asIdeal) :=
      ⟨Nat.pos_of_ne_zero he, fun a => by
        simp only [IsScalarTower.coe_toAlgHom', Place.nat_deg_exists_lem]
        show -WithZero.log (Q.valuation L (algebraMap K L a)) = _
        rw [← hlo, ← core_arithmetic_eq_lem_15176, WithZero.log_pow]; simp⟩
    have hw : h_step_hyp_29826 ∈ s := (hs h_step_hyp_29826).2 ⟨_, hL⟩
    refine ⟨h_step_hyp_29826, hw, ?_⟩
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext b
    rw [hmem h_step_hyp_29826 hw b]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem Q b
  have hfw : ∀ w (hw : w ∈ s), (f w : ℤ) = ((PolynomialRingsNs922 w hw).asIdeal.inertiaDeg (valDef_28 v) : ℤ) := fun w hw => by
    obtain ⟨e, he⟩ := (hs w).1 hw
    obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_8590 (IsScalarTower.toAlgHom k K L) he
    haveI : (PolynomialRingsNs922 w hw).asIdeal.LiesOver (IsLocalRing.maximalIdeal (valDef_28 v)) := val_fld_1804 _
    haveI : (PolynomialRingsNs922 w hw).asIdeal.IsMaximal := (PolynomialRingsNs922 w hw).isMaximal
    have h1 := hf w hw ψ (by simpa using hψ)
    have h2 := artin_galois_prop_of_ideal_lem_38 v w (PolynomialRingsNs922 w hw).asIdeal (hle w hw) (fun b => (hmem w hw b).symm)
      (fun x hx => ideal_eq_of_prime_spectrum_val_lem (PolynomialRingsNs922 w hw) x (by rw [← h_step_hyp_5184 w hw]; exact hx)) ψ (by simpa using hψ)
    rw [← h1, h2]
  let S : Finset (IsDedekindDomain.HeightOneSpectrum B) := s.attach.image (fun w => PolynomialRingsNs922 w.1 w.2)
  have hS : ∀ Q, Q ∈ S := fun Q => by
    obtain ⟨w, hw, h⟩ := hsurj Q
    exact Finset.mem_image.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, h⟩
  have hinj : ∀ abelianHeightsDef_260 (h1 : abelianHeightsDef_260 ∈ s) complexAnalyticDef_38 (h2 : complexAnalyticDef_38 ∈ s), PolynomialRingsNs922 abelianHeightsDef_260 h1 = PolynomialRingsNs922 complexAnalyticDef_38 h2 → abelianHeightsDef_260 = complexAnalyticDef_38 := fun abelianHeightsDef_260 h1 complexAnalyticDef_38 h2 h => by
    apply Place.ext
    rw [h_step_hyp_5184 abelianHeightsDef_260 h1, h_step_hyp_5184 complexAnalyticDef_38 h2, h]
  have h_step_hyp_37850 : ∀ w (hw : w ∈ s) (b : B), w.nat_deg_exists_lem (algebraMap B L b) = -WithZero.log ((PolynomialRingsNs922 w hw).intValuation b) :=
    fun w hw b => by
      rw [Place.nat_deg_exists_lem, h_step_hyp_5184 w hw, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have key : ∀ b : B, b ≠ 0 → v.nat_deg_exists_lem (Algebra.norm K (algebraMap B L b)) =
      ∑ w ∈ s, (f w : ℤ) * w.nat_deg_exists_lem (algebraMap B L b) := fun b hb => by
    rw [← Algebra.algebraMap_intNorm (A := valDef_28 v), Place.nat_deg_exists_lem, DFunLike.congr_fun core_arithmetic_eq_lem_15176,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, artin_galois_prop_of_prime_spectrum_separable_lem (F := K) (E := L) p S hS b hb,
      Finset.sum_image (fun x _ y _ h => Subtype.ext (hinj _ x.2 _ y.2 h))]
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [hfw w.1 w.2, h_step_hyp_37850 w.1 w.2]
  by_cases ha : a = 0
  · subst ha; simp
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) a
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyL : algebraMap B L y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hy0
  have hx0 : x ≠ 0 := by rintro rfl; simp at ha
  set z := algebraMap B L x / algebraMap B L y with hz
  have hzy : algebraMap B L x = z * algebraMap B L y := by rw [hz, div_mul_cancel₀ _ hyL]
  have e1 := key x hx0
  have e2 := key y hy0
  rw [hzy, map_mul, v.artin_galois_ne_zero_lem_4 (Algebra.norm_ne_zero_iff.2 ha) (Algebra.norm_ne_zero_iff.2 hyL)] at e1
  have matrix_linear_eq_lem_662 : ∑ w ∈ s, (f w : ℤ) * w.nat_deg_exists_lem (z * algebraMap B L y) =
      ∑ w ∈ s, (f w : ℤ) * w.nat_deg_exists_lem z + ∑ w ∈ s, (f w : ℤ) * w.nat_deg_exists_lem (algebraMap B L y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => by rw [w.artin_galois_ne_zero_lem_4 ha hyL, mul_add])
  linarith [e1, e2, matrix_linear_eq_lem_662]
end

section h_step_hyp_39384
variable [Algebra k K] [Fintype ι] (t : ι → K)
def IsArtinGaloisMemPred50 (v : Place k K) : Prop := (∀ i, v.ArtinGaloisNs3068 (t i) 0) ∧ mvpoly_poly_eq_lem_4 k (Set.range fun i => zmodZmodDef v (t i)) + 1 = Algebra.trdeg k K
variable [FiniteDimensional (adjoin k (Set.range t)) K]
theorem artin_galois_eq_lem_1354 (v : Place k K) (a : K) (h : a ∈ valDef_28 v) :
    zmodZmodDef v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [zmodZmodDef, h, dite_true]

theorem artin_galois_eq_lem_9764 (v : Place k K) (a b : K) (ha : a ∈ valDef_28 v) (hb : b ∈ valDef_28 v) :
    zmodZmodDef v (a + b) = zmodZmodDef v a + zmodZmodDef v b := by
  rw [artin_galois_eq_lem_1354 v _ (add_mem ha hb), artin_galois_eq_lem_1354 v _ ha,
    artin_galois_eq_lem_1354 v _ hb, ← map_add]
  rfl

theorem artin_galois_eq_lem_6696 (v : Place k K) (a b : K) (ha : a ∈ valDef_28 v) (hb : b ∈ valDef_28 v) :
    zmodZmodDef v (a * b) = zmodZmodDef v a * zmodZmodDef v b := by
  rw [artin_galois_eq_lem_1354 v _ (mul_mem ha hb), artin_galois_eq_lem_1354 v _ ha,
    artin_galois_eq_lem_1354 v _ hb, ← map_mul]
  rfl

theorem artin_galois_eq_of_mvpoly_poly_lem_244 {σ : Type} (v : Place k K) (x : σ → K) (hx : ∀ i, v.ArtinGaloisNs3068 (x i) 0)
    (h : MvPolynomial σ k) : zmodZmodDef v (aeval x h) = aeval (fun i => zmodZmodDef v (x i)) h := by
  have hm : ∀ p : MvPolynomial σ k, aeval x p ∈ valDef_28 v := fun p =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 (Place.ArtinGaloisNs3068.aeval hx p))
  induction h using MvPolynomial.induction_on with
  | C a =>
    have hc : algebraMap k K a ∈ valDef_28 v := by simpa using hm (C a)
    rw [aeval_C, aeval_C, artin_galois_eq_lem_1354 v _ hc]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    exact artin_galois_eq_lem_9764 v _ _ (hm p) (hm q)
  | mul_X p i hp =>
    have hxi : x i ∈ valDef_28 v := by simpa using hm (X i)
    rw [map_mul, map_mul, ← hp, aeval_X, aeval_X]
    exact artin_galois_eq_lem_6696 v _ _ (hm p) hxi

theorem artin_galois_iff_lem_478 (v : Place k K) (y : K) (hy : v.ArtinGaloisNs3068 y 0) :
    zmodZmodDef v y = 0 ↔ v.val y < 1 := by
  have hm : y ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 hy)
  rw [artin_galois_eq_lem_1354 v y hm, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, ← not_le, e]

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_30 {n : ℕ} (x : Fin n → K) (f : MvPolynomial (Fin n) k)
    (u : Place k K) (h_step_hyp_61118 : ∀ i, u.ArtinGaloisNs3068 (x i) 0) (hu : ∀ h : MvPolynomial (Fin n) k, u.val (aeval x h) < 1 ↔ f ∣ h)
    (a : ℕ) (P : MvPolynomial (Fin n) k) (hP : ¬ f ∣ P) :
    aeval x P ≠ 0 ∧ u.nat_deg_exists_lem (aeval x (f ^ a * P)) = a * u.nat_deg_exists_lem (aeval x f) := by
  have h1 : ¬ u.val (aeval x P) < 1 := fun h => hP ((hu P).1 h)
  have hP0 : aeval x P ≠ 0 := fun h => h1 (by rw [h, map_zero]; exact zero_lt_one)
  refine ⟨hP0, ?_⟩
  have IsSumExistsPred28 : 0 ≤ u.nat_deg_exists_lem (aeval x P) := (u.artin_galois_iff_lem_16 hP0).1 (Place.ArtinGaloisNs3068.aeval h_step_hyp_61118 P)
  have hlt : u.nat_deg_exists_lem (aeval x P) < 1 := by
    by_contra hc
    exact h1 (u.artin_galois_iff_lem_208.1 ((u.artin_galois_iff_lem_16 hP0).2 (by omega)))
  by_cases core_arithmetic_eq_zero_lem_46 : aeval x f = 0
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; simp; omega
    · rw [map_mul, map_pow, core_arithmetic_eq_zero_lem_46, zero_pow ha.ne', zero_mul]; simp
  · rw [map_mul, map_pow, u.artin_galois_ne_zero_lem_4 (pow_ne_zero _ core_arithmetic_eq_zero_lem_46) hP0, u.artin_galois_eq_lem_18]; omega

theorem artin_galois_le_of_mvpoly_poly_lem_56 {n : ℕ} (x : Fin n → K) (f : MvPolynomial (Fin n) k) (hf : Irreducible f)
    (v w : Place k K) (hvx : ∀ i, v.ArtinGaloisNs3068 (x i) 0) (hwx : ∀ i, w.ArtinGaloisNs3068 (x i) 0)
    (core_arithmetic_eq_lem_15176 : ∀ h : MvPolynomial (Fin n) k, v.val (aeval x h) < 1 ↔ f ∣ h)
    (hw : ∀ h : MvPolynomial (Fin n) k, w.val (aeval x h) < 1 ↔ f ∣ h)
    (c : K) (hc : c ∈ adjoin k (Set.range x)) (h1 : v.val c ≤ 1) : w.val c ≤ 1 := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 hc
  rw [Algebra.adjoin_range_eq_range_aeval] at hp hq
  obtain ⟨P, rfl⟩ := hp
  obtain ⟨Q, rfl⟩ := hq
  change v.val (aeval x P / aeval x Q) ≤ 1 at h1
  change w.val (aeval x P / aeval x Q) ≤ 1
  by_cases hP0 : aeval x P = 0
  · simp [hP0]
  by_cases h_ne_zero_hyp_604 : aeval x Q = 0
  · simp [h_ne_zero_hyp_604]
  have h_mem_hyp_3346 : P ≠ 0 := fun h => hP0 (by simp [h])
  have h_nat_deg_hyp_20 : Q ≠ 0 := fun h => h_ne_zero_hyp_604 (by simp [h])
  obtain ⟨a, P', hP', rfl⟩ := WfDvdMonoid.max_power_factor' h_mem_hyp_3346 hf.not_isUnit
  obtain ⟨b, Q', hQ', rfl⟩ := WfDvdMonoid.max_power_factor' h_nat_deg_hyp_20 hf.not_isUnit
  have hc0 : aeval x (f ^ a * P') / aeval x (f ^ b * Q') ≠ 0 := div_ne_zero hP0 h_ne_zero_hyp_604
  have key : ∀ u : Place k K, (∀ i, u.ArtinGaloisNs3068 (x i) 0) → (∀ h : MvPolynomial (Fin n) k, u.val (aeval x h) < 1 ↔ f ∣ h) →
      (u.val (aeval x (f ^ a * P') / aeval x (f ^ b * Q')) ≤ 1 ↔ (b : ℤ) * u.nat_deg_exists_lem (aeval x f) ≤ a * u.nat_deg_exists_lem (aeval x f)) := by
    intro u h_step_hyp_61118 hu
    rw [← u.artin_galois_iff_lem_30, u.artin_galois_iff_lem_16 hc0, u.sum_prod_ne_zero_lem_10 hP0 h_ne_zero_hyp_604,
      (artin_galois_ne_zero_of_mvpoly_poly_lem_30 x f u h_step_hyp_61118 hu a P' hP').2, (artin_galois_ne_zero_of_mvpoly_poly_lem_30 x f u h_step_hyp_61118 hu b Q' hQ').2]
    omega
  have pos : ∀ u : Place k K, (∀ h : MvPolynomial (Fin n) k, u.val (aeval x h) < 1 ↔ f ∣ h) →
      aeval x f ≠ 0 → 0 < u.nat_deg_exists_lem (aeval x f) := by
    intro u hu core_arithmetic_eq_zero_lem_46
    have := (u.artin_galois_iff_lem_16 core_arithmetic_eq_zero_lem_46).1 (u.artin_galois_iff_lem_208.2 ((hu f).2 dvd_rfl))
    omega
  rw [key w hwx hw]
  rw [key v hvx core_arithmetic_eq_lem_15176] at h1
  by_cases core_arithmetic_eq_zero_lem_46 : aeval x f = 0
  · have ha : a = 0 := by
      rcases Nat.eq_zero_or_pos a with h | h
      · exact h
      · exact absurd (by rw [map_mul, map_pow, core_arithmetic_eq_zero_lem_46, zero_pow h.ne', zero_mul]) hP0
    have hb : b = 0 := by
      rcases Nat.eq_zero_or_pos b with h | h
      · exact h
      · exact absurd (by rw [map_mul, map_pow, core_arithmetic_eq_zero_lem_46, zero_pow h.ne', zero_mul]) h_ne_zero_hyp_604
    simp [ha, hb]
  · have e1 := pos v core_arithmetic_eq_lem_15176 core_arithmetic_eq_zero_lem_46
    have e2 := pos w hw core_arithmetic_eq_zero_lem_46
    have hab : (b : ℤ) ≤ a := le_of_mul_le_mul_right h1 e1
    exact mul_le_mul_of_nonneg_right hab e2.le

theorem artin_galois_eq_lem_7786 {n : ℕ} (x : Fin n → K) (v : Place k K) (hx : ∀ i, v.ArtinGaloisNs3068 (x i) 0)
    (y : K) (hy : v.ArtinGaloisNs3068 y 0) (hint : IsIntegral (Algebra.adjoin k (Set.range x)) y) :
    IsIntegral (adjoin k (Set.range fun i => zmodZmodDef v (x i))) (zmodZmodDef v y) := by
  have hO : ∀ z : K, v.ArtinGaloisNs3068 z 0 → z ∈ valDef_28 v := fun z hz =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 hz)
  have hB : ∀ b : Algebra.adjoin k (Set.range x), (b : K) ∈ valDef_28 v := by
    rintro ⟨b, hb⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨P, rfl⟩ := hb
    exact hO _ (Place.ArtinGaloisNs3068.aeval hx P)
  let ιB : Algebra.adjoin k (Set.range x) →+* valDef_28 v :=
    { toFun := fun b => ⟨b, hB b⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hmem : ∀ b : Algebra.adjoin k (Set.range x), IsLocalRing.residue (valDef_28 v) (ιB b) ∈ adjoin k (Set.range fun i => zmodZmodDef v (x i)) := by
    rintro ⟨b, hb⟩
    have hb' := hb
    rw [Algebra.adjoin_range_eq_range_aeval] at hb'
    obtain ⟨P, hP⟩ := hb'
    have e : IsLocalRing.residue (valDef_28 v) (ιB ⟨b, hb⟩) = zmodZmodDef v b :=
      (artin_galois_eq_lem_1354 v b (hB ⟨b, hb⟩)).symm
    rw [e, ← hP]
    change zmodZmodDef v (aeval x P) ∈ _
    rw [artin_galois_eq_of_mvpoly_poly_lem_244 v x hx P]
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  let ρ : Algebra.adjoin k (Set.range x) →+* adjoin k (Set.range fun i => zmodZmodDef v (x i)) :=
    ((IsLocalRing.residue (valDef_28 v)).comp ιB).codRestrict (adjoin k (Set.range fun i => zmodZmodDef v (x i))).toSubalgebra hmem
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hint
  refine ⟨p.map ρ, matrix_linear_eq_lem_7668.map ρ, ?_⟩
  have hy' := hO y hy
  have h1 : (valDef_28 v).subtype (p.eval₂ ιB ⟨y, hy'⟩) = 0 := by
    rw [Polynomial.hom_eval₂]
    exact hp
  have h2 : p.eval₂ ιB ⟨y, hy'⟩ = 0 := by
    have := congrArg (fun z => z) h1
    exact Subtype.ext (by simpa using h1)
  have h3 := congrArg (IsLocalRing.residue (valDef_28 v)) h2
  rw [Polynomial.hom_eval₂, map_zero] at h3
  rw [Polynomial.eval₂_map, artin_galois_eq_lem_1354 v y hy']
  convert h3 using 2
  ext b
  rfl

theorem artin_galois_le_lem_2938 {n : ℕ} (t : ι → K) (x : Fin n → K) (v : Place k K) (hx : ∀ i, v.ArtinGaloisNs3068 (x i) 0)
    (ht : ∀ i, v.ArtinGaloisNs3068 (t i) 0) (hint : ∀ i, IsIntegral (Algebra.adjoin k (Set.range x)) (t i)) :
    mvpoly_poly_eq_lem_4 k (Set.range fun i => zmodZmodDef v (t i)) ≤ mvpoly_poly_eq_lem_4 k (Set.range fun i => zmodZmodDef v (x i)) := by
  let R := adjoin k (Set.range fun i => zmodZmodDef v (x i))
  let T := IntermediateField.adjoin R (Set.range fun i => zmodZmodDef v (t i))
  have : Algebra.IsAlgebraic R T := by
    apply isAlgebraic_adjoin
    rintro _ ⟨i, rfl⟩
    exact artin_galois_eq_lem_7786 x v hx (t i) (ht i) (hint i)
  have : FaithfulSMul k R := (faithfulSMul_iff_algebraMap_injective k R).2 (algebraMap k R).injective
  have : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).2 (algebraMap R T).injective
  have e1 := trdeg_add_eq k R (A := T)
  rw [trdeg_eq_zero (R := R) (A := T), add_zero] at e1
  have hle : adjoin k (Set.range fun i => zmodZmodDef v (t i)) ≤ T.restrictScalars k := by
    rw [adjoin_le_iff]
    exact fun z hz => subset_adjoin R _ hz
  have h2 := trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
  unfold mvpoly_poly_eq_lem_4
  refine h2.trans (le_of_eq ?_)
  exact e1.symm

theorem artin_galois_iff_lem_178 (v : Place k K) {z : K} (hz : z ≠ 0) :
    v.val z < 1 ↔ 0 < v.nat_deg_exists_lem z := by
  rw [← v.artin_galois_iff_lem_208, v.artin_galois_iff_lem_16 hz]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem artin_galois_ne_zero_lem_28 (v : Place k K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : v.nat_deg_exists_lem a < v.nat_deg_exists_lem b) : a + b ≠ 0 ∧ v.nat_deg_exists_lem (a + b) = v.nat_deg_exists_lem a := by
  have hlt : v.val b < v.val a := by
    rw [v.matrix_linear_eq_lem_226 ha, v.matrix_linear_eq_lem_226 hb, WithZero.exp_lt_exp]; omega
  have he : v.val (a + b) = v.val a := Valuation.map_add_eq_of_lt_left _ hlt
  refine ⟨fun h0 => ?_, by simp only [Place.nat_deg_exists_lem, he]⟩
  rw [h0, map_zero, v.matrix_linear_eq_lem_226 ha] at he
  exact WithZero.exp_ne_zero he.symm

theorem artin_galois_ne_zero_lem_66 (v w : Place k K) (h : v ≠ w) :
    ∃ z : K, z ≠ 0 ∧ 0 ≤ v.nat_deg_exists_lem z ∧ w.nat_deg_exists_lem z < 0 := by
  by_contra H
  push Not at H
  apply h
  have h0 : ∀ u : K, u ≠ 0 → v.nat_deg_exists_lem u = 0 → w.nat_deg_exists_lem u = 0 := by
    intro u hu core_arithmetic_eq_lem_15176
    have h1 := H u hu (by omega)
    have h2 := H u⁻¹ (inv_ne_zero hu) (by rw [Place.artin_galois_eq_lem_9850]; omega)
    rw [Place.artin_galois_eq_lem_9850] at h2
    omega
  have nat_deg_lt_fld_2 : v.deriv_norm_eventually_lem ≠ 0 := v.artin_galois_ne_zero_lem_320
  have h_val_ne_zero_hyp_6 : v.nat_deg_exists_lem v.deriv_norm_eventually_lem = 1 := v.artin_galois_eq_zero_lem_734
  have he : ∀ z : K, z ≠ 0 → w.nat_deg_exists_lem z = v.nat_deg_exists_lem z * w.nat_deg_exists_lem v.deriv_norm_eventually_lem := by
    intro z hz
    have hu : z * v.deriv_norm_eventually_lem ^ (-v.nat_deg_exists_lem z) ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ nat_deg_lt_fld_2)
    have hvu : v.nat_deg_exists_lem (z * v.deriv_norm_eventually_lem ^ (-v.nat_deg_exists_lem z)) = 0 := by
      rw [v.artin_galois_ne_zero_lem_4 hz (zpow_ne_zero _ nat_deg_lt_fld_2), Place.artin_galois_eq_zero_lem_668, h_val_ne_zero_hyp_6]; ring
    have hwu := h0 _ hu hvu
    rw [w.artin_galois_ne_zero_lem_4 hz (zpow_ne_zero _ nat_deg_lt_fld_2), Place.artin_galois_eq_zero_lem_668] at hwu
    linarith
  obtain ⟨z, hz⟩ := w.surj (WithZero.exp (-1))
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact WithZero.exp_ne_zero hz.symm
  have hwz : w.nat_deg_exists_lem z = 1 := by simp [Place.nat_deg_exists_lem, hz]
  have hpos : 0 ≤ w.nat_deg_exists_lem v.deriv_norm_eventually_lem := H v.deriv_norm_eventually_lem nat_deg_lt_fld_2 (by omega)
  have h1 : v.nat_deg_exists_lem z * w.nat_deg_exists_lem v.deriv_norm_eventually_lem = 1 := by rw [← he z h_step_hyp_21172, hwz]
  have h_val_hyp_266 : w.nat_deg_exists_lem v.deriv_norm_eventually_lem = 1 := Int.eq_one_of_mul_eq_one_left hpos h1
  apply Place.ext
  refine Valuation.ext fun u => ?_
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.matrix_linear_eq_lem_226 hu, w.matrix_linear_eq_lem_226 hu, he u hu, h_val_hyp_266, mul_one]

theorem artin_galois_ne_zero_lem_306 (v w : Place k K) (h : v ≠ w) :
    ∃ z : K, z ≠ 0 ∧ 0 < v.nat_deg_exists_lem z ∧ w.nat_deg_exists_lem z < 0 := by
  obtain ⟨a, ha, hva, hwa⟩ := artin_galois_ne_zero_lem_66 v w h
  obtain ⟨b, hb, hwb, hvb⟩ := artin_galois_ne_zero_lem_66 w v (Ne.symm h)
  refine ⟨a / b, div_ne_zero ha hb, ?_, ?_⟩
  · rw [v.sum_prod_ne_zero_lem_10 ha hb]; omega
  · rw [w.sum_prod_ne_zero_lem_10 ha hb]; omega

theorem artin_galois_ne_zero_lem_190 (v : Place k K) (T : Finset (Place k K)) (hT : ∀ w ∈ T, w ≠ v) :
    ∃ z : K, z ≠ 0 ∧ 0 < v.nat_deg_exists_lem z ∧ ∀ w ∈ T, w.nat_deg_exists_lem z < 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨v.deriv_norm_eventually_lem, v.artin_galois_ne_zero_lem_320, by simp, by simp⟩
  | insert w' T hw' ih =>
    obtain ⟨z, hz, h_step_hyp_30824, h_step_hyp_17190⟩ := ih fun w hw => hT w (Finset.mem_insert_of_mem hw)
    obtain ⟨y, hy, hvy, h_step_hyp_22610⟩ :=
      artin_galois_ne_zero_lem_306 v w' (Ne.symm (hT w' (Finset.mem_insert_self _ _)))
    have h_step_hyp_29554 : ∀ w ∈ T, ((w.nat_deg_exists_lem y).natAbs : ℤ) + 1 ≤ ((1 + ∑ u ∈ T, ((u.nat_deg_exists_lem y).natAbs + 1) : ℕ) : ℤ) := by
      intro w hw
      have := Finset.single_le_sum (f := fun u : Place k K => (u.nat_deg_exists_lem y).natAbs + 1)
        (fun _ _ => Nat.zero_le _) hw
      have h' : (w.nat_deg_exists_lem y).natAbs + 1 ≤ 1 + ∑ u ∈ T, ((u.nat_deg_exists_lem y).natAbs + 1) := by omega
      exact_mod_cast h'
    set M : ℕ := 1 + ∑ u ∈ T, ((u.nat_deg_exists_lem y).natAbs + 1) with hM
    have hM1 : (1 : ℤ) ≤ M := by rw [hM]; exact_mod_cast Nat.le_add_right 1 _
    have h_step_hyp_58938 : z ^ M ≠ 0 := pow_ne_zero _ hz
    rcases lt_trichotomy (w'.nat_deg_exists_lem z) 0 with hneg | witt_subspace_eq_zero_lem_174 | hpos
    · refine ⟨z, hz, h_step_hyp_30824, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hneg
      · exact h_step_hyp_17190 w hw
    · refine ⟨z ^ M * y, mul_ne_zero h_step_hyp_58938 hy, ?_, fun w hw => ?_⟩
      · rw [v.artin_galois_ne_zero_lem_4 h_step_hyp_58938 hy, Place.artin_galois_eq_lem_18]; nlinarith
      · rw [w.artin_galois_ne_zero_lem_4 h_step_hyp_58938 hy, Place.artin_galois_eq_lem_18]
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [witt_subspace_eq_zero_lem_174]; simpa using h_step_hyp_22610
        · have h1 := h_step_hyp_29554 w hw
          have h2 := h_step_hyp_17190 w hw
          have h3 : w.nat_deg_exists_lem y ≤ ((w.nat_deg_exists_lem y).natAbs : ℤ) := Int.le_natAbs
          nlinarith
    · have h_step_hyp_30152 : ∀ w ∈ T, (M : ℤ) * w.nat_deg_exists_lem z < w.nat_deg_exists_lem y := by
        intro w hw
        have h1 := h_step_hyp_29554 w hw
        have h2 := h_step_hyp_17190 w hw
        have h3 : -((w.nat_deg_exists_lem y).natAbs : ℤ) ≤ w.nat_deg_exists_lem y := by
          have := Int.natAbs_neg (w.nat_deg_exists_lem y) ▸ Int.le_natAbs (a := -w.nat_deg_exists_lem y); omega
        nlinarith
      have h_lt_hyp_208 : w'.nat_deg_exists_lem y < w'.nat_deg_exists_lem (z ^ M) := by rw [Place.artin_galois_eq_lem_18]; nlinarith
      obtain ⟨coeff_ne_zero_of_val_lem, h_mem_hyp_3690⟩ := artin_galois_ne_zero_lem_28 w' hy h_step_hyp_58938 h_lt_hyp_208
      refine ⟨y + z ^ M, coeff_ne_zero_of_val_lem, ?_, fun w hw => ?_⟩
      · have hg : v.ArtinGaloisNs3068 (y + z ^ M) 1 := by
          refine Place.ArtinGaloisNs3068.add ((v.artin_galois_iff_lem_16 hy).2 (by omega)) ((v.artin_galois_iff_lem_16 h_step_hyp_58938).2 ?_)
          rw [Place.artin_galois_eq_lem_18]; nlinarith
        rw [v.artin_galois_iff_lem_16 coeff_ne_zero_of_val_lem] at hg
        omega
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [h_mem_hyp_3690]; exact h_step_hyp_22610
        · have h4 : w.nat_deg_exists_lem (z ^ M) < w.nat_deg_exists_lem y := by rw [Place.artin_galois_eq_lem_18]; exact h_step_hyp_30152 w hw
          obtain ⟨_, hwe⟩ := artin_galois_ne_zero_lem_28                       w h_step_hyp_58938 hy h4
          rw [add_comm, hwe, Place.artin_galois_eq_lem_18]
          have h2 := h_step_hyp_17190 w hw
          nlinarith

theorem artin_galois_ne_lem_174 (s : Finset (Place k K)) (v : Place k K) (core_arithmetic_eq_lem_15176 : v ∈ s) :
    ∃ e : K, v.val (e - 1) < 1 ∧ ∀ w ∈ s, w ≠ v → w.val e < 1 := by
  classical
  obtain ⟨z, hz, h_step_hyp_30824, h_step_hyp_17190⟩ :=
    artin_galois_ne_zero_lem_190 v (s.erase v) (fun w hw => Finset.ne_of_mem_erase hw)
  have h1 := artin_galois_ne_zero_lem_28 v one_ne_zero hz (by simpa using h_step_hyp_30824)
  refine ⟨(1 + z)⁻¹, ?_, fun w hw hwv => ?_⟩
  · have he : (1 + z)⁻¹ - 1 = -z * (1 + z)⁻¹ := by
      calc (1 + z)⁻¹ - 1 = (1 - (1 + z)) * (1 + z)⁻¹ := by rw [sub_mul, one_mul, mul_inv_cancel₀ h1.1]
        _ = -z * (1 + z)⁻¹ := by ring
    have hn : -z * (1 + z)⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.2 hz) (inv_ne_zero h1.1)
    rw [he, artin_galois_iff_lem_178 v hn, v.artin_galois_ne_zero_lem_4 (neg_ne_zero.2 hz) (inv_ne_zero h1.1),
      Place.artin_galois_eq_lem_102, Place.artin_galois_eq_lem_9850, h1.2, Place.artin_galois_eq_zero_lem_10]
    omega
  · have hwz := h_step_hyp_17190 w (Finset.mem_erase.2 ⟨hwv, hw⟩)
    have h2 := artin_galois_ne_zero_lem_28 w hz one_ne_zero (by simpa using hwz)
    rw [add_comm] at h2
    rw [artin_galois_iff_lem_178 w (inv_ne_zero h2.1), Place.artin_galois_eq_lem_9850, h2.2]
    omega
theorem finrank_card_le_lem_60 (F : IntermediateField k K) [FiniteDimensional F K] (S : Set (Place k K))
    (h : ∀ v ∈ S, ∀ w ∈ S, ∀ c ∈ F, v.val c ≤ 1 → w.val c ≤ 1) (s : Finset (Place k K)) (hs : ↑s ⊆ S) :
    s.card ≤ Module.finrank F K := by
  classical
  choose e he using fun v : s => artin_galois_ne_lem_174 s v.1 v.2
  have hli : LinearIndependent F (fun v : s => e v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨ideal_zmod_eventually_lem, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j : s => i0.1.val ((g j : F) : K))
      ⟨i0, Finset.mem_univ _⟩
    have h_norm_le_hyp_164 : ((g i0 : F) : K) ≠ 0 := by simpa using matrix_linear_eq_zero_lem_1390
    have h_ne_zero_hyp_322 : ((g ideal_zmod_eventually_lem : F) : K) ≠ 0 := by
      intro hz
      have := hj0 i0 (Finset.mem_univ _)
      rw [hz, map_zero] at this
      exact h_norm_le_hyp_164 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
    set d : s → K := fun j => ((g j : F) : K) / ((g ideal_zmod_eventually_lem : F) : K) with hd
    have h_eq_hyp_4166 : ∀ j, d j ∈ F := fun j => div_mem (g j).2 (g ideal_zmod_eventually_lem).2
    have h_step_hyp_42908 : ∀ j, ideal_zmod_eventually_lem.1.val (d j) ≤ 1 := by
      intro j
      apply h i0.1 (hs i0.2) ideal_zmod_eventually_lem.1 (hs ideal_zmod_eventually_lem.2) _ (h_eq_hyp_4166 j)
      rw [hd]; dsimp only
      rw [map_div₀]
      exact div_le_one_of_le₀ (hj0 j (Finset.mem_univ _)) zero_le
    have hsum : ∑ j, d j * e j = 0 := by
      have : ∑ j, ((g j : F) : K) * e j = 0 := by
        simpa [Algebra.smul_def] using hg
      rw [hd]; dsimp only
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, this, zero_div]
    have h_step_hyp_38498 : d ideal_zmod_eventually_lem = 1 := div_self h_ne_zero_hyp_322
    have hlt : ideal_zmod_eventually_lem.1.val (∑ j, d j * e j - 1) < 1 := by
      have heq : ∑ j, d j * e j - 1 = ∑ j, (d j * e j - if j = ideal_zmod_eventually_lem then 1 else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ ideal_zmod_eventually_lem]; simp
      rw [heq]
      apply Valuation.map_sum_lt _ one_ne_zero
      intro j _
      by_cases hj : j = ideal_zmod_eventually_lem
      · subst hj; simpa [h_step_hyp_38498] using (he j).1
      · simp only [hj, ite_false, sub_zero, map_mul]
        have h2 := (he j).2 ideal_zmod_eventually_lem.1 ideal_zmod_eventually_lem.2 (fun hh => hj (Subtype.ext hh.symm))
        calc ideal_zmod_eventually_lem.1.val (d j) * ideal_zmod_eventually_lem.1.val (e j) ≤ 1 * ideal_zmod_eventually_lem.1.val (e j) :=
              mul_le_mul_of_nonneg_right (h_step_hyp_42908 j) zero_le
          _ < 1 := by rw [one_mul]; exact h2
    rw [hsum, zero_sub, Valuation.map_neg, map_one] at hlt
    exact lt_irrefl _ hlt
  have := hli.fintype_card_le_finrank
  simpa using this

theorem artin_galois_finite_lem_76 (F : IntermediateField k K) [FiniteDimensional F K] (S : Set (Place k K))
    (h : ∀ v ∈ S, ∀ w ∈ S, ∀ c ∈ F, v.val c ≤ 1 → w.val c ≤ 1) : S.Finite := by
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank F K + 1)
  have := finrank_card_le_lem_60 F S h s hs
  omega
theorem artin_galois_ne_lem_96 {E : Type} [Field E] [Algebra k E] {n : ℕ} (r : Fin n → E)
    [Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) E]
    (matrix_linear_mem_lem_1702 : (n : Cardinal) ≤ Algebra.trdeg k E + 1) (h_lin_indep_not_hyp : ¬ AlgebraicIndependent k r) :
    ∃ i : Fin n, AlgebraicIndependent k fun x : {j // j ≠ i} => r x := by
  classical
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range r)
  have hcard : Cardinal.mk t = Algebra.trdeg k E := ht.cardinalMk_eq_trdeg
  choose g hg using fun x : t => primeSpectrumIdealPrimeDef x.2
  have hginj : Function.Injective g := fun x y hxy =>
    Subtype.ext (by rw [← hg x, ← hg y, hxy])
  have hmem : ∀ j ∈ Set.range g, r j ∈ t := by
    rintro j ⟨x, rfl⟩
    rw [hg]
    exact x.2
  have key : ∀ P : Fin n → Prop, (∀ j, P j → j ∈ Set.range g) →
      AlgebraicIndependent k fun x : {j // P j} => r x := by
    intro P hP
    let ψ : {j // P j} → t := fun x => ⟨r x, hmem x (hP x x.2)⟩
    have hψ : Function.Injective ψ := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      obtain ⟨x, rfl⟩ := hP a ha
      obtain ⟨y, rfl⟩ := hP b hb
      have hxy : x = y := by
        apply Subtype.ext
        have := congrArg Subtype.val hab
        simpa [ψ, hg] using this
      subst hxy
      rfl
    exact ht.1.comp ψ hψ
  have tfin : t.Finite := (Set.finite_range r).subset primeSpectrumIdealPrimeDef
  have := tfin.to_subtype
  have hn : n ≤ Nat.card t + 1 := by
    have h1 : ((n : ℕ) : Cardinal) ≤ ((Nat.card t + 1 : ℕ) : Cardinal) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_card, hcard]
      exact matrix_linear_mem_lem_1702
    exact_mod_cast h1
  have h_step_hyp_53530 : Nat.card (Set.range g) = Nat.card t := Nat.card_range_of_injective hginj
  obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range g := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    apply h_lin_indep_not_hyp
    exact (key (fun j => j ∈ Set.range g) fun j hj => hj).comp (fun j => ⟨j, core_arithmetic_eq_lem_7230 j⟩)
      (fun a b h => congrArg Subtype.val h)
  refine ⟨i, key _ ?_⟩
  intro j hji
  by_contra hj
  have hsub : Set.range g ⊆ ({i, j}ᶜ : Set (Fin n)) := by
    intro x hx hx'
    rcases hx' with rfl | hx'
    · exact hi hx
    · rw [Set.mem_singleton_iff] at hx'
      subst hx'
      exact hj hx
  have hle : Nat.card (Set.range g) ≤ Nat.card ({i, j}ᶜ : Set (Fin n)) :=
    Nat.card_mono (Set.toFinite _) hsub
  have hc := Set.ncard_add_ncard_compl ({i, j} : Set (Fin n))
  rw [Set.ncard_pair (Ne.symm hji), Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  rw [← Nat.card_coe_set_eq ({i, j}ᶜ : Set (Fin n))] at hc
  omega
theorem artin_galois_dvd_of_mvpoly_poly_lem_2 {E : Type} [Field E] [Algebra k E] {n : ℕ}
    (f h : MvPolynomial (Fin n) k) (hf : Irreducible f) (r : Fin n → E) (hr : aeval r f = 0)
    (hh : aeval r h = 0) (i : Fin n) (hi : AlgebraicIndependent k fun x : {j // j ≠ i} => r x) :
    f ∣ h := by
  classical
  let e : MvPolynomial (Fin n) k ≃ₐ[k] Polynomial (MvPolynomial {j // j ≠ i} k) :=
    (renameEquiv k (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft k {j // j ≠ i})
  let φ : MvPolynomial {j // j ≠ i} k →+* E := (aeval fun x : {j // j ≠ i} => r x).toRingHom
  have hφ : Function.Injective φ := hi
  have heX : ∀ j, Polynomial.eval₂ φ (r i) (e (X j)) = r j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp [e, Equiv.optionSubtypeNe_symm_self, optionEquivLeft_X_none]
    · simp [e, Equiv.optionSubtypeNe_symm_of_ne hj, optionEquivLeft_X_some, φ]
  have heval : ∀ P, Polynomial.eval₂ φ (r i) (e P) = aeval r P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [e, φ, optionEquivLeft_C]
    | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, Polynomial.eval₂_mul, hp, heX, aeval_X]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : FractionRing (MvPolynomial {j // j ≠ i} k) →+* E,
      Φ.comp (algebraMap _ _) = φ :=
    ⟨IsFractionRing.lift hφ, RingHom.ext fun x => by
      rw [RingHom.comp_apply]; exact IsFractionRing.lift_algebraMap hφ x⟩
  have h_poly_hyp_92 : ∀ P, Polynomial.eval₂ Φ (r i)
      ((e P).map (algebraMap _ (FractionRing (MvPolynomial {j // j ≠ i} k)))) = aeval r P := by
    intro P
    rw [Polynomial.eval₂_map, hΦ, heval]
  have h_irred_hyp_84 : Irreducible (e f) := hf.map e
  have h_le_hyp_9360 : (e f).natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.natDegree_eq_zero] at h0
    obtain ⟨c, hc⟩ := h0
    have h1 : φ c = 0 := by rw [← hr, ← heval, ← hc, Polynomial.eval₂_C]
    have hc0 : c = 0 := hφ (by rw [h1, map_zero])
    apply hf.ne_zero
    apply e.injective
    rw [map_zero, ← hc, hc0, map_zero]
  have h_eq_hyp_1906 : (e f).IsPrimitive := h_irred_hyp_84.isPrimitive h_le_hyp_9360
  have h_eq_hyp_3014 := (h_eq_hyp_1906.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing (MvPolynomial {j // j ≠ i} k))).mp h_irred_hyp_84
  have hdvd : (e f).map (algebraMap _ (FractionRing (MvPolynomial {j // j ≠ i} k))) ∣
      (e h).map (algebraMap _ (FractionRing (MvPolynomial {j // j ≠ i} k))) := by
    by_contra hnd
    obtain ⟨a, b, hab⟩ := h_eq_hyp_3014.coprime_iff_not_dvd.mpr hnd
    have h2 := congrArg (Polynomial.eval₂ Φ (r i)) hab
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, h_poly_hyp_92, h_poly_hyp_92, hr, hh,
      Polynomial.eval₂_one] at h2
    simp at h2
  have h3 := h_eq_hyp_1906.dvd_of_fraction_map_dvd_fraction_map hdvd
  simpa using map_dvd e.symm h3
theorem artin_galois_dvd_of_mvpoly_poly_lem_4 {n : ℕ} (f : MvPolynomial (Fin n) k) (hf : Irreducible f) [Algebra k L]
    (r : Fin n → L) (hr : aeval r f = 0)
    (matrix_linear_mem_lem_1702 : (n : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range r)) + 1)
    (h : MvPolynomial (Fin n) k) (hh : aeval r h = 0) : f ∣ h := by
  classical
  let r' : Fin n → adjoin k (Set.range r) := fun j => ⟨r j, subset_adjoin k _ ⟨j, rfl⟩⟩
  have zmodDef_48 : ∀ P : MvPolynomial (Fin n) k, ((aeval r' P : adjoin k (Set.range r)) : L) = aeval r P := by
    intro P
    change (adjoin k (Set.range r)).val (aeval r' P) = aeval r P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hr' : aeval r' f = 0 := Subtype.ext (by rw [zmodDef_48, hr]; rfl)
  have hh' : aeval r' h = 0 := Subtype.ext (by rw [zmodDef_48, hh]; rfl)
  have hmem : ∀ P : MvPolynomial (Fin n) k, aeval r' P ∈ Algebra.adjoin k (Set.range r') := by
    intro P
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r')) (adjoin k (Set.range r)) := by
    constructor
    intro x
    obtain ⟨a, ha, b, hb, hab⟩ := mem_adjoin_iff_div.mp x.2
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    have hx : x = aeval r' P * (aeval r' Q)⁻¹ := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, IntermediateField.coe_inv, zmodDef_48, zmodDef_48, ← div_eq_mul_inv]
      exact hab
    rw [hx]
    exact (isAlgebraic_algebraMap (⟨_, hmem P⟩ : Algebra.adjoin k (Set.range r'))).mul
      (isAlgebraic_algebraMap (⟨_, hmem Q⟩ : Algebra.adjoin k (Set.range r'))).inv
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent k r' := by
    intro hind
    apply hf.ne_zero
    apply hind
    rw [hr', map_zero]
  obtain ⟨i, hi⟩ := artin_galois_ne_lem_96 r' matrix_linear_mem_lem_1702 h_lin_indep_not_hyp
  exact artin_galois_dvd_of_mvpoly_poly_lem_2 f h hf r' hr' hh' i hi

theorem artin_galois_prop_of_mvpoly_poly_lem_320 {s : ℕ} (A : Subalgebra k K) (g : MvPolynomial (Fin s) k →ₐ[k] A)
    (hint : g.IsIntegral) (S : Type) [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K]
    (φ : MvPolynomial (Fin s) k →ₐ[k] S) (hφ : ∀ i, algebraMap S K (φ (X i)) = g (X i)) (a : A) :
    IsIntegral S (a : K) := by
  obtain ⟨p, hp, he⟩ := hint a
  refine ⟨p.map φ.toRingHom, hp.map _, ?_⟩
  have hc : (algebraMap S K).comp φ.toRingHom = A.val.toRingHom.comp g.toRingHom := by
    have : (IsScalarTower.toAlgHom k S K).comp φ = A.val.comp g := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using hφ i
    exact congrArg AlgHom.toRingHom this
  rw [Polynomial.eval₂_map, hc]
  have := Polynomial.hom_eval₂ p g.toRingHom A.val.toRingHom a
  simp only [AlgHom.toRingHom_eq_coe] at this he ⊢
  exact this.symm.trans (by rw [he, map_zero])

theorem artin_galois_exists_lem_756 (t : ι → K) [FiniteDimensional (adjoin k (Set.range t)) K] :
    ∃ (n : ℕ) (x : Fin n → K), AlgebraicIndependent k x ∧ (∀ i, x i ∈ Algebra.adjoin k (Set.range t)) ∧
      (∀ i, IsIntegral (Algebra.adjoin k (Set.range x)) (t i)) ∧ FiniteDimensional (adjoin k (Set.range x)) K := by
  classical
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range t)) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range t)
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg k (Algebra.adjoin k (Set.range t))
  set x : Fin s → K := fun i => (g (X i) : K) with hx
  have htA : ∀ i, t i ∈ Algebra.adjoin k (Set.range t) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have h_step_hyp_58316 : ∀ i, IsIntegral (Algebra.adjoin k (Set.range x)) (t i) := by
    intro i
    have := artin_galois_prop_of_mvpoly_poly_lem_320 (Algebra.adjoin k (Set.range t)) g hint
      (Algebra.adjoin k (Set.range x))
      (MvPolynomial.aeval fun j => (⟨x j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin k (Set.range x)))
      (fun j => by simp [hx]) ⟨t i, htA i⟩
    simpa using this
  have h_step_hyp_57042 : ∀ i, IsIntegral (adjoin k (Set.range x)) (t i) := by
    intro i
    have := artin_galois_prop_of_mvpoly_poly_lem_320 (Algebra.adjoin k (Set.range t)) g hint
      (adjoin k (Set.range x))
      (MvPolynomial.aeval fun j => (⟨x j, subset_adjoin k _ ⟨j, rfl⟩⟩ : adjoin k (Set.range x)))
      (fun j => by simp [hx]) ⟨t i, htA i⟩
    simpa using this
  refine ⟨s, x, ?_, fun i => (g (X i)).2, h_step_hyp_58316, ?_⟩
  · have := (MvPolynomial.algebraicIndependent_X (Fin s) k).map'
      (f := (Algebra.adjoin k (Set.range t)).val.comp g) (by simpa using Subtype.val_injective.comp hg)
    simpa [hx, Function.comp_def] using this
  · set E := adjoin k (Set.range x)
    set E' := IntermediateField.adjoin E (Set.range t)
    have : FiniteDimensional E E' :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact h_step_hyp_57042 i)
    have hle : ∀ y ∈ adjoin k (Set.range t), y ∈ E' := by
      intro y hy
      have h2 : adjoin k (Set.range t) ≤ E'.restrictScalars k := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
      exact h2 hy
    let ψ : adjoin k (Set.range t) →+* E' :=
      { toFun := fun a => ⟨a, hle a a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let _ : Algebra (adjoin k (Set.range t)) E' := ψ.toAlgebra
    have : IsScalarTower (adjoin k (Set.range t)) E' K :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Module.Finite E' K := Module.Finite.of_restrictScalars_finite (adjoin k (Set.range t)) E' K
    exact Module.Finite.trans E' K

theorem artin_galois_le_lem_3448 (v : Place k K) (core_arithmetic_eq_lem_15176 : ∀ i, v.ArtinGaloisNs3068 (t i) 0) (z : K)
    (hz : IsIntegral (Algebra.adjoin k (Set.range t)) z) : v.val z ≤ 1 := by
  let S' : Subalgebra k K := { (valDef_28 v).toSubring with algebraMap_mem' := artin_galois_mem_lem_718 v }
  have hle : Algebra.adjoin k (Set.range t) ≤ S' := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show v.val (t i) ≤ 1
    exact v.artin_galois_iff_lem_30.mp (core_arithmetic_eq_lem_15176 i)
  let φ : Algebra.adjoin k (Set.range t) →+* valDef_28 v :=
    (algebraMap (Algebra.adjoin k (Set.range t)) K).codRestrict (valDef_28 v) (fun a => hle a.2)
  have hz' : IsIntegral (valDef_28 v) z := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id K) (RingHom.ext fun a => rfl) hz
    simpa using this
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz'
  have : z ∈ valDef_28 v := hy ▸ y.2
  exact this

theorem abs_lt_lem_202 (a : K) (ha : a ∈ Algebra.adjoin k (Set.range t)) (ha0 : a ≠ 0) :
    {v : Place k K | IsArtinGaloisMemPred50 t v ∧ v.val a < 1}.Finite := by
  classical
  obtain ⟨n, x, hind, hxA, hint, hfin⟩ := artin_galois_exists_lem_756 (k := k) t
  have hAB : Algebra.adjoin k (Set.range t) ≤
      (integralClosure (Algebra.adjoin k (Set.range x)) K).restrictScalars k := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hint i
  have h_step_hyp_15194 : IsIntegral (Algebra.adjoin k (Set.range x)) a := hAB ha
  obtain ⟨y, hy0, hyi⟩ := (h_step_hyp_15194.isAlgebraic.inv).exists_integral_multiple
  obtain ⟨c, hc⟩ : ∃ c : MvPolynomial (Fin n) k, aeval x c = (y : K) := by
    have h : ∀ z ∈ Algebra.adjoin k (Set.range x), ∃ c : MvPolynomial (Fin n) k, aeval x c = z := by
      intro z hz
      rw [Algebra.adjoin_range_eq_range_aeval] at hz
      exact hz
    exact h _ y.2
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hy0 (Subtype.ext (by simpa using hc.symm))
  have hxv : ∀ v : Place k K, IsArtinGaloisMemPred50 t v → ∀ i, v.ArtinGaloisNs3068 (x i) 0 := fun v core_arithmetic_eq_lem_15176 i =>
    v.artin_galois_iff_lem_30.mpr (artin_galois_le_lem_3448 t v core_arithmetic_eq_lem_15176.1 _ (isIntegral_algebraMap (x := (⟨x i, hxA i⟩ :
      Algebra.adjoin k (Set.range t)))))
  have hle : ∀ v : Place k K, IsArtinGaloisMemPred50 t v → ∀ h : MvPolynomial (Fin n) k, v.val (aeval x h) ≤ 1 :=
    fun v core_arithmetic_eq_lem_15176 h => v.artin_galois_iff_lem_30.mp (PolynomialRingsNs.Place.ArtinGaloisNs3068.aeval (hxv v core_arithmetic_eq_lem_15176) h)
  have h_exp_le_hyp_16 : ∀ v : Place k K, IsArtinGaloisMemPred50 t v → v.val a < 1 → v.val (aeval x c) < 1 := by
    intro v core_arithmetic_eq_lem_15176 hva
    have := hfin
    have hz := artin_galois_le_lem_3448 x v (hxv v core_arithmetic_eq_lem_15176) _ hyi
    rw [hc]
    have e : (y : K) = a * (y • a⁻¹) := by
      rw [Subalgebra.smul_def, smul_eq_mul]; field_simp
    rw [e, map_mul]
    calc v.val a * v.val (y • a⁻¹) ≤ v.val a * 1 := mul_le_mul' le_rfl hz
      _ < 1 := by simpa using hva
  have hfac : ∀ v : Place k K, IsArtinGaloisMemPred50 t v → v.val (aeval x c) < 1 →
      ∃ f ∈ UniqueFactorizationMonoid.factors c, v.val (aeval x f) < 1 := by
    intro v core_arithmetic_eq_lem_15176 hlt
    by_contra hno
    push Not at hno
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Multiset (MvPolynomial (Fin n) k), (∀ f ∈ s, 1 ≤ v.val (aeval x f)) →
        v.val (aeval x s.prod) = 1 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons f s ih =>
        intro hs
        rw [Multiset.prod_cons, map_mul, map_mul, ih fun g hg => hs g (Multiset.mem_cons_of_mem hg),
          mul_one]
        exact le_antisymm (hle v core_arithmetic_eq_lem_15176 f) (hs f (Multiset.mem_cons_self f s))
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hc0
    have hu1 : v.val (aeval x (u : MvPolynomial (Fin n) k)) = 1 := by
      have h1 := hle v core_arithmetic_eq_lem_15176 (u : MvPolynomial (Fin n) k)
      have h2 := hle v core_arithmetic_eq_lem_15176 (↑u⁻¹ : MvPolynomial (Fin n) k)
      have h3 : v.val (aeval x (u : MvPolynomial (Fin n) k)) * v.val (aeval x (↑u⁻¹ : MvPolynomial (Fin n) k)) = 1 := by
        rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
      by_contra coeff_ne_zero_of_val_lem
      have := lt_of_le_of_ne h1 coeff_ne_zero_of_val_lem
      have := mul_lt_one_of_lt_of_le this h2
      rw [h3] at this
      exact lt_irrefl _ this
    rw [← hu, map_mul, map_mul, mvpoly_poly_tot_deg_le_lem_206 _ hno, hu1, one_mul] at hlt
    exact lt_irrefl _ hlt
  have hS : ∀ f ∈ UniqueFactorizationMonoid.factors c,
      {v : Place k K | IsArtinGaloisMemPred50 t v ∧ v.val (aeval x f) < 1}.Finite := by
    intro f hf
    have hirr : Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor f hf
    have det_exists_lem_30 : ∀ v : Place k K, IsArtinGaloisMemPred50 t v → v.val (aeval x f) < 1 →
        ∀ h : MvPolynomial (Fin n) k, v.val (aeval x h) < 1 ↔ f ∣ h := by
      intro v core_arithmetic_eq_lem_15176 hvf h
      constructor
      · intro hh
        have hr : ∀ g : MvPolynomial (Fin n) k, v.val (aeval x g) < 1 →
            aeval (fun i => zmodZmodDef v (x i)) g = 0 := fun g hg => by
          rw [← artin_galois_eq_of_mvpoly_poly_lem_244 v x (hxv v core_arithmetic_eq_lem_15176) g,
            artin_galois_iff_lem_478 v _ (PolynomialRingsNs.Place.ArtinGaloisNs3068.aeval (hxv v core_arithmetic_eq_lem_15176) g)]
          exact hg
        refine artin_galois_dvd_of_mvpoly_poly_lem_4 f hirr (fun i => zmodZmodDef v (x i)) (hr f hvf) ?_ h (hr h hh)
        have h1 : (n : Cardinal) ≤ Algebra.trdeg k K := by
          simpa using hind.cardinalMk_le_trdeg
        have h2 := artin_galois_le_lem_2938 t x v (hxv v core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.1 hint
        rw [← core_arithmetic_eq_lem_15176.2] at h1
        exact h1.trans (by rw [add_comm, add_comm _ 1]; exact add_le_add_right h2 1)
      · rintro ⟨q, rfl⟩
        rw [map_mul, map_mul]
        calc v.val (aeval x f) * v.val (aeval x q) ≤ v.val (aeval x f) * 1 :=
              mul_le_mul' le_rfl (hle v core_arithmetic_eq_lem_15176 q)
          _ < 1 := by simpa using hvf
    have := hfin
    refine artin_galois_finite_lem_76 (adjoin k (Set.range x)) _ ?_
    rintro v ⟨core_arithmetic_eq_lem_15176, hvf⟩ w ⟨hw, hwf⟩ c' hc' h1
    exact artin_galois_le_of_mvpoly_poly_lem_56 x f hirr v w (hxv v core_arithmetic_eq_lem_15176) (hxv w hw) (det_exists_lem_30 v core_arithmetic_eq_lem_15176 hvf)
      (det_exists_lem_30 w hw hwf) c' hc' h1
  refine (Set.Finite.biUnion (UniqueFactorizationMonoid.factors c).toFinset.finite_toSet
    fun f hf => hS f (Multiset.mem_toFinset.mp hf)).subset ?_
  rintro v ⟨core_arithmetic_eq_lem_15176, hva⟩
  obtain ⟨f, hf, hvf⟩ := hfac v core_arithmetic_eq_lem_15176 (h_exp_le_hyp_16 v core_arithmetic_eq_lem_15176 hva)
  exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hf) ⟨core_arithmetic_eq_lem_15176, hvf⟩

theorem abs_ne_zero_lem_288 {g : K} (hg : g ≠ 0) : {v : Place k K | IsArtinGaloisMemPred50 t v ∧ v.nat_deg_exists_lem g ≠ 0}.Finite := by
  have halg : ∀ z : K, IsAlgebraic (Algebra.adjoin k (Set.range t)) z := fun z =>
    isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨core_arithmetic_le_lem_1694, hy1, hi1⟩ := (halg g).exists_integral_multiple
  obtain ⟨y2, hy2, norm_le_lem_352⟩ := (halg g⁻¹).exists_integral_multiple
  have n1 : (core_arithmetic_le_lem_1694 : K) ≠ 0 := fun h => hy1 (Subtype.ext h)
  have polynomial_rings_not_lem_24 : (y2 : K) ≠ 0 := fun h => hy2 (Subtype.ext h)
  refine ((abs_lt_lem_202 t (core_arithmetic_le_lem_1694 : K) core_arithmetic_le_lem_1694.2 n1).union
    (abs_lt_lem_202 t (y2 : K) y2.2 polynomial_rings_not_lem_24)).subset ?_
  rintro v ⟨core_arithmetic_eq_lem_15176, h_step_hyp_30152⟩
  have core_arithmetic_le_lem_4728 := artin_galois_le_lem_3448 t v core_arithmetic_eq_lem_15176.1 _ hi1
  have core_arithmetic_le_lem_2850 := artin_galois_le_lem_3448 t v core_arithmetic_eq_lem_15176.1 _ norm_le_lem_352
  rw [Subalgebra.smul_def, smul_eq_mul, map_mul] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  have abs_sum_le_lem_246 : v.val g ≠ 0 := by simpa using hg
  rcases lt_or_gt_of_ne h_step_hyp_30152 with h | h
  · left
    refine ⟨core_arithmetic_eq_lem_15176, ?_⟩
    have : 1 < v.val g := by
      rw [v.matrix_linear_eq_lem_226 hg, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le (one_lt_mul_of_le_of_lt hc this) core_arithmetic_le_lem_4728) (lt_irrefl _)
  · right
    refine ⟨core_arithmetic_eq_lem_15176, ?_⟩
    have : 1 < v.val g⁻¹ := by
      rw [map_inv₀, v.matrix_linear_eq_lem_226 hg]
      rw [← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le (one_lt_mul_of_le_of_lt hc this) core_arithmetic_le_lem_2850) (lt_irrefl _)
open Classical WithZero in
theorem artin_galois_ne_zero_of_prime_lem_14 {R : Type} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    (p : R) (hp : Prime p) :
    ∃ w : Valuation R ℤᵐ⁰, ∀ a : R, a ≠ 0 → w a = exp (-(multiplicity p a : ℤ)) := by
  have fin : ∀ a : R, a ≠ 0 → FiniteMultiplicity p a := fun a ha => FiniteMultiplicity.of_prime_left hp ha
  refine ⟨{ toFun := fun a => if a = 0 then 0 else exp (-(multiplicity p a : ℤ))
            map_zero' := by simp
            map_one' := by simp [multiplicity_one_right]
            map_mul' := ?_
            map_add_le_max' := ?_ }, fun a ha => ite_eq_right ha⟩
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy]
    rw [multiplicity_mul hp (fin _ (mul_ne_zero hx hy)), ← exp_add]
    congr 1
    push_cast
    ring
  · intro x y
    by_cases hxy : x + y = 0
    · simp [hxy]
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [ite_eq_right hxy, ite_eq_right hx, ite_eq_right hy]
    rcases le_total (multiplicity p x) (multiplicity p y) with h | h
    · apply le_max_of_le_left
      rw [exp_le_exp, neg_le_neg_iff, Nat.cast_le]
      apply (fin _ hxy).le_multiplicity_of_pow_dvd
      exact dvd_add (pow_multiplicity_dvd p x) ((pow_dvd_pow p h).trans (pow_multiplicity_dvd p y))
    · apply le_max_of_le_right
      rw [exp_le_exp, neg_le_neg_iff, Nat.cast_le]
      apply (fin _ hxy).le_multiplicity_of_pow_dvd
      exact dvd_add ((pow_dvd_pow p h).trans (pow_multiplicity_dvd p x)) (pow_multiplicity_dvd p y)

open WithZero in
theorem mvpoly_poly_iff_lem_20 {m : ℕ} (p : MvPolynomial (Fin m) k) (hp : Irreducible p) :
    ∃ v : Place k (FractionRing (MvPolynomial (Fin m) k)), ∀ a : MvPolynomial (Fin m) k,
      v.val (algebraMap _ _ a) ≤ 1 ∧ (v.val (algebraMap _ _ a) < 1 ↔ p ∣ a) := by
  have hpr : Prime p := hp.prime
  have fin : ∀ a : MvPolynomial (Fin m) k, a ≠ 0 → FiniteMultiplicity p a :=
    fun a ha => FiniteMultiplicity.of_prime_left hpr ha
  obtain ⟨w, hw⟩ := artin_galois_ne_zero_of_prime_lem_14 p hpr
  have hS : nonZeroDivisors (MvPolynomial (Fin m) k) ≤ w.supp.primeCompl := fun a ha => by
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, hw a (nonZeroDivisors.ne_zero ha)]
    exact exp_ne_zero
  set zmodDef_206 := w.extendToLocalization hS (FractionRing (MvPolynomial (Fin m) k)) with h_step_hyp_16782
  have key : ∀ a, zmodDef_206 (algebraMap _ _ a) = w a := fun a =>
    Valuation.extendToLocalization_apply_map_apply _ _ _ _
  have hmp : multiplicity p p = 1 := by
    have h1 := (fin p hpr.ne_zero).pow_dvd_iff_le_multiplicity (k := 1)
    have h2 := (fin p hpr.ne_zero).pow_dvd_iff_le_multiplicity (k := 2)
    rw [pow_one] at h1
    have a1 : 1 ≤ multiplicity p p := h1.1 dvd_rfl
    have a2 : ¬ 2 ≤ multiplicity p p := fun h => by
      obtain ⟨c, hc⟩ := h2.2 h
      have : p * (p * c - 1) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← pow_two, ← hc, sub_self]
      rcases mul_eq_zero.1 this with h0 | h0
      · exact hpr.ne_zero h0
      · exact hpr.not_isUnit (isUnit_iff_exists_inv.2 ⟨_, sub_eq_zero.1 h0⟩)
    omega
  have hu : zmodDef_206 (algebraMap _ _ p) = exp (-1) := by
    rw [key, hw p hpr.ne_zero, hmp]; rfl
  have hu0 : algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) p ≠ 0 :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hpr.ne_zero))
  have hui : zmodDef_206 (algebraMap _ _ p)⁻¹ = exp 1 := by
    rw [map_inv₀, hu]
    apply inv_eq_of_mul_eq_one_left
    rw [← exp_add]; rfl
  refine ⟨⟨zmodDef_206, ?_, ?_⟩, fun a => ?_⟩
  · intro x
    induction x using WithZero.expRecOn with
    | zero => exact ⟨0, map_zero _⟩
    | exp n =>
      obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · refine ⟨(algebraMap _ _ p)⁻¹ ^ j, ?_⟩
        rw [map_pow, hui, ← exp_nsmul, nsmul_one]
      · refine ⟨(algebraMap _ _ p) ^ j, ?_⟩
        rw [map_pow, hu, ← exp_nsmul]
        congr 1
        simp
  · intro c hc
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin m) k), key, MvPolynomial.algebraMap_eq,
      hw _ (by simpa using hc), multiplicity_of_isUnit_right ((Ne.isUnit hc).map (MvPolynomial.C : k →+* MvPolynomial (Fin m) k))]
    rfl
  · by_cases ha : a = 0
    · subst ha
      simp
    rw [key, hw a ha, ← exp_zero, exp_le_exp, exp_lt_exp]
    refine ⟨by omega, ?_⟩
    have h1 := (fin a ha).pow_dvd_iff_le_multiplicity (k := 1)
    rw [pow_one] at h1
    rw [h1]
    omega

theorem mvpoly_poly_iff_lem_48 {m : ℕ} (c : FractionRing (MvPolynomial (Fin m) k))
    (hc : c ∉ Set.range (algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)))) :
    ∃ p : MvPolynomial (Fin m) k, Irreducible p ∧ ∀ v : Place k (FractionRing (MvPolynomial (Fin m) k)),
      (∀ a : MvPolynomial (Fin m) k, v.val (algebraMap _ _ a) ≤ 1 ∧ (v.val (algebraMap _ _ a) < 1 ↔ p ∣ a)) →
      ¬ v.ArtinGaloisNs3068 c 0 := by
  have hd : ¬ IsUnit ((IsFractionRing.den (MvPolynomial (Fin m) k) c : MvPolynomial (Fin m) k)) := by
    rw [IsFractionRing.isUnit_den_iff]
    rintro ⟨a, ha⟩
    exact hc ⟨a, ha⟩
  have core_arithmetic_exists_lem_828 : ((IsFractionRing.den (MvPolynomial (Fin m) k) c : MvPolynomial (Fin m) k)) ≠ 0 :=
    nonZeroDivisors.ne_zero (IsFractionRing.den (MvPolynomial (Fin m) k) c).2
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hd core_arithmetic_exists_lem_828
  refine ⟨p, hp, fun v core_arithmetic_eq_lem_15176 hvc => ?_⟩
  have hpn : ¬ p ∣ IsFractionRing.num (MvPolynomial (Fin m) k) c := fun h =>
    hp.not_isUnit ((IsFractionRing.num_den_reduced (MvPolynomial (Fin m) k) c) h hpd)
  have h1 := (core_arithmetic_eq_lem_15176 (IsFractionRing.den (MvPolynomial (Fin m) k) c)).2.2 hpd
  have h2 : v.val (algebraMap _ (FractionRing (MvPolynomial (Fin m) k))
      (IsFractionRing.num (MvPolynomial (Fin m) k) c)) = 1 :=
    le_antisymm (core_arithmetic_eq_lem_15176 _).1 (not_lt.1 fun h => hpn ((core_arithmetic_eq_lem_15176 _).2.1 h))
  have h3 := IsFractionRing.mk'_num_den' (MvPolynomial (Fin m) k) c
  rw [Place.artin_galois_iff_lem_30] at hvc
  have h4 : v.val c * v.val (algebraMap _ (FractionRing (MvPolynomial (Fin m) k))
      (IsFractionRing.den (MvPolynomial (Fin m) k) c : MvPolynomial (Fin m) k)) = 1 := by
    rw [← h2, ← map_mul, IsFractionRing.num_mul_den_eq_num_iff_eq.2 rfl]
  have h5 : v.val c * v.val (algebraMap _ (FractionRing (MvPolynomial (Fin m) k))
      (IsFractionRing.den (MvPolynomial (Fin m) k) c : MvPolynomial (Fin m) k)) < 1 :=
    (mul_le_mul_of_nonneg_right hvc zero_le').trans_lt (by rw [one_mul]; exact h1)
  rw [h4] at h5
  exact lt_irrefl _ h5

theorem artin_galois_eq_lem_8406 {Ω : Type} [Field Ω] [Algebra k Ω] (S : Set Ω) :
    mvpoly_poly_eq_lem_4 k S = Algebra.trdeg k (Algebra.adjoin k S) := by
  open scoped algebraAdjoinAdjoin in
  have h1 := trdeg_add_eq (A := adjoin k S) k (Algebra.adjoin k S)
  open scoped algebraAdjoinAdjoin in
  rw [trdeg_eq_zero (R := Algebra.adjoin k S) (A := adjoin k S), add_zero] at h1
  exact h1.symm

theorem artin_galois_eq_lem_6266 {Ω ι : Type} [Field Ω] [Algebra k Ω] (f : ι → Ω)
    (hf : AlgebraicIndependent k f) : Algebra.trdeg k (Algebra.adjoin k (Set.range f)) = Cardinal.mk ι := by
  rw [← hf.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]

theorem artin_galois_le_lem_2434 {Ω : Type} [Field Ω] [Algebra k Ω] {E₁ E₂ : IntermediateField k Ω}
    (h : E₁ ≤ E₂) : Algebra.trdeg k E₁ ≤ Algebra.trdeg k E₂ :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective
theorem artin_galois_eq_of_mvpoly_poly_lem_198 {Ω : Type} [Field Ω] [Algebra k Ω] {m : ℕ} (x : Fin m → Ω)
    (p : MvPolynomial (Fin m) k) (hp : Irreducible p) (hx : ∀ a, aeval x a = 0 ↔ p ∣ a) :
    mvpoly_poly_eq_lem_4 k (Set.range x) + 1 = m := by
  classical
  have hpx : aeval x p = 0 := (hx p).2 dvd_rfl
  obtain ⟨j, hj⟩ : ∃ j, j ∈ p.vars := by
    by_contra hno
    push Not at hno
    have core_arithmetic_eq_lem_15176 : p.vars = ∅ := Finset.eq_empty_of_forall_notMem hno
    obtain ⟨c, hc⟩ : ∃ c, p = C c := ⟨_, vars_eq_empty_iff_eq_C.1 core_arithmetic_eq_lem_15176⟩
    rw [hc, aeval_C, map_eq_zero_iff _ (algebraMap k Ω).injective] at hpx
    exact hp.ne_zero (by rw [hc, hpx, map_zero])
  have H : AlgebraicIndependent k fun i : {i | i ≠ j} => x i := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    by_contra h_ne_zero_hyp_604
    have h1 : aeval x (rename Subtype.val Q) = 0 := by rw [aeval_rename]; exact hQ
    obtain ⟨h, hh⟩ := (hx _).1 h1
    have h_step_hyp_14068 : rename Subtype.val Q ≠ 0 := fun e =>
      h_ne_zero_hyp_604 ((map_eq_zero_iff _ (rename_injective _ Subtype.val_injective)).1 e)
    have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; rw [mul_zero] at hh; exact h_step_hyp_14068 hh
    have hd : degreeOf j (rename (Subtype.val : {i | i ≠ j} → Fin m) Q) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have := vars_rename (Subtype.val : {i | i ≠ j} → Fin m) Q ((mem_vars_iff_degreeOf_ne_zero).2 coeff_ne_zero_of_val_lem)
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
      exact i.2 hi
    rw [hh, degreeOf_mul_eq hp.ne_zero infPlaceFinPlaceDiscrDef] at hd
    exact (mem_vars_iff_degreeOf_ne_zero.1 hj) (by omega)
  have halg : IsAlgebraic (Algebra.adjoin k (x '' {j}ᶜ)) (x j) :=
    ⟨toPolynomialAdjoinImageCompl p x j, (irreducible_toPolynomialAdjoinImageCompl hp j H).ne_zero,
      aeval_toPolynomialAdjoinImageCompl_eq_zero hpx j⟩
  have h_step_hyp_6472 : x '' {j}ᶜ = Set.range fun i : {i | i ≠ j} => x i := by ext; simp
  set artinGaloisDef_144 := adjoin k (x '' {j}ᶜ) with hF0
  have h_step_hyp_5230 : Algebra.trdeg k artinGaloisDef_144 = Cardinal.mk {i | i ≠ j} := by
    have := artin_galois_eq_lem_8406 (k := k) (x '' {j}ᶜ)
    rw [mvpoly_poly_eq_lem_4] at this
    rw [this, h_step_hyp_6472, artin_galois_eq_lem_6266 _ H]
  have h_step_hyp_22614 : adjoin k (Set.range x) ≤ (algebraicClosure artinGaloisDef_144 Ω).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show x i ∈ algebraicClosure artinGaloisDef_144 Ω
    rw [mem_algebraicClosure_iff]
    by_cases hi : i = j
    · subst hi
      exact isAlgebraic_adjoin_iff.2 halg
    · have : x i ∈ artinGaloisDef_144 := subset_adjoin k _ ⟨i, hi, rfl⟩
      exact isAlgebraic_algebraMap (⟨x i, this⟩ : artinGaloisDef_144)
  have h_le_hyp_604 : Algebra.trdeg k ((algebraicClosure artinGaloisDef_144 Ω).restrictScalars k) = Algebra.trdeg k artinGaloisDef_144 := by
    have : FaithfulSMul artinGaloisDef_144 (algebraicClosure artinGaloisDef_144 Ω) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap artinGaloisDef_144 _).injective
    have h1 := trdeg_add_eq k artinGaloisDef_144 (A := algebraicClosure artinGaloisDef_144 Ω)
    rw [trdeg_eq_zero (R := artinGaloisDef_144) (A := algebraicClosure artinGaloisDef_144 Ω), add_zero] at h1
    exact h1.symm
  have h_val_hyp_138 := artin_galois_le_lem_2434 h_step_hyp_22614
  have h_sum_hyp_116 : artinGaloisDef_144 ≤ adjoin k (Set.range x) := adjoin_le_iff.2 (by rintro _ ⟨i, -, rfl⟩; exact subset_adjoin k _ ⟨i, rfl⟩)
  have h_eq_hyp_6772 := artin_galois_le_lem_2434 h_sum_hyp_116
  have heq : mvpoly_poly_eq_lem_4 k (Set.range x) = Cardinal.mk {i | i ≠ j} := by
    rw [mvpoly_poly_eq_lem_4, ← h_step_hyp_5230]
    exact le_antisymm (h_val_hyp_138.trans h_le_hyp_604.le) h_eq_hyp_6772
  rw [heq, Cardinal.mk_fintype]
  have hc : Fintype.card {i | i ≠ j} = m - 1 := by
    simp [Fintype.card_subtype_compl, Finset.filter_ne', Finset.card_erase_of_mem]
  rw [hc]
  have := j.pos
  norm_cast
  omega
theorem mvpoly_poly_eq_lem_898 {m : ℕ} (v : Place k (FractionRing (MvPolynomial (Fin m) k)))
    (core_arithmetic_eq_lem_15176 : ∀ a : MvPolynomial (Fin m) k, v.val (algebraMap _ (FractionRing (MvPolynomial (Fin m) k)) a) ≤ 1)
    (a : MvPolynomial (Fin m) k) :
    aeval (fun i => zmodZmodDef v (algebraMap (MvPolynomial (Fin m) k) _ (X i))) a =
      zmodZmodDef v (algebraMap (MvPolynomial (Fin m) k) _ a) := by
  let φ : MvPolynomial (Fin m) k →+* valDef_28 v :=
    (algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k))).codRestrict (valDef_28 v)
      (fun a => (Valuation.mem_valuationSubring_iff _ _).2 (core_arithmetic_eq_lem_15176 a))
  have h_step_hyp_26672 : ∀ b, zmodZmodDef v (algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) b) =
      IsLocalRing.residue (valDef_28 v) (φ b) := fun b => dite_eq_left _
  have : (aeval (fun i => zmodZmodDef v (algebraMap (MvPolynomial (Fin m) k) _ (X i)))).toRingHom =
      (IsLocalRing.residue (valDef_28 v)).comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.coe_comp, Function.comp_apply]
      rfl
    · intro i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, RingHom.coe_comp, Function.comp_apply]
      exact h_step_hyp_26672 _
  rw [h_step_hyp_26672, ← RingHom.comp_apply, ← this]
  rfl

theorem mvpoly_poly_eq_lem_750 {m : ℕ} (p : MvPolynomial (Fin m) k) (hp : Irreducible p)
    (v : Place k (FractionRing (MvPolynomial (Fin m) k)))
    (core_arithmetic_eq_lem_15176 : ∀ a : MvPolynomial (Fin m) k, v.val (algebraMap _ _ a) ≤ 1 ∧ (v.val (algebraMap _ _ a) < 1 ↔ p ∣ a)) :
    mvpoly_poly_eq_lem_4 k (Set.range fun i => zmodZmodDef v (algebraMap (MvPolynomial (Fin m) k) _ (X i))) + 1 = m := by
  apply artin_galois_eq_of_mvpoly_poly_lem_198 _ p hp
  intro a
  rw [mvpoly_poly_eq_lem_898 v (fun a => (core_arithmetic_eq_lem_15176 a).1) a, ← (core_arithmetic_eq_lem_15176 a).2]
  have hm : algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) a ∈ valDef_28 v :=
    (Valuation.mem_valuationSubring_iff _ _).2 (core_arithmetic_eq_lem_15176 a).1
  rw [zmodZmodDef, dite_eq_left hm, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_iff_val_lt_one.1 (Valuation.isEquiv_valuation_valuationSubring v.val)).symm

theorem artin_galois_eq_lem_1742 {A B : Type} [Field A] [Field B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (v : Place k A) (w : Place k B) (hmem : ∀ a, φ a ∈ valDef_28 w ↔ a ∈ valDef_28 v) :
    ∃ ψ : TensorRestricts v →ₐ[k] TensorRestricts w, ∀ a, ψ (zmodZmodDef v a) = zmodZmodDef w (φ a) := by
  let f : valDef_28 v →+* valDef_28 w := φ.toRingHom.restrict (valDef_28 v) (valDef_28 w) fun a ha => (hmem a).2 ha
  have hloc : IsLocalHom f := by
    constructor
    intro a ha
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 ha
    have hb' : φ (a : A) * (b : B) = 1 := congrArg Subtype.val hb
    have ha0 : (a : A) ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at hb'
      exact zero_ne_one hb'
    have hinv : (a : A)⁻¹ ∈ valDef_28 v := by
      rw [← hmem, map_inv₀, inv_eq_of_mul_eq_one_right hb']
      exact b.2
    exact isUnit_iff_exists_inv.2 ⟨⟨(a : A)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
  refine ⟨{ IsLocalRing.ResidueField.map f with commutes' := fun c => ?_ }, fun a => ?_⟩
  · change IsLocalRing.ResidueField.map f (IsLocalRing.residue _ _) = IsLocalRing.residue _ _
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    exact Subtype.ext (φ.commutes c)
  · change IsLocalRing.ResidueField.map f (zmodZmodDef v a) = zmodZmodDef w (φ a)
    by_cases ha : a ∈ valDef_28 v
    · have hb : φ a ∈ valDef_28 w := (hmem a).2 ha
      simp only [zmodZmodDef, ha, hb, dite_true, IsLocalRing.ResidueField.map_residue]
      rfl
    · have hb : φ a ∉ valDef_28 w := fun hb => ha ((hmem a).1 hb)
      simp only [zmodZmodDef, ha, hb, dite_false, map_zero]

theorem artin_galois_eq_lem_4862 {A B : Type} [Field A] [Field B] [Algebra k A] [Algebra k B]
    (ψ : A →ₐ[k] B) (S : Set A) : mvpoly_poly_eq_lem_4 k (ψ '' S) = mvpoly_poly_eq_lem_4 k S := by
  unfold mvpoly_poly_eq_lem_4
  rw [← IntermediateField.adjoin_map]
  exact ((IntermediateField.adjoin k S).equivMap ψ).trdeg_eq.symm

theorem artin_galois_eq_lem_5384 (F : IntermediateField k K) (v : Place k F) (w : Place k K)
    (hw : (valDef_28 w).comap (algebraMap F K) = valDef_28 v) {ι : Type} (x : ι → F) :
    mvpoly_poly_eq_lem_4 k (Set.range fun i => zmodZmodDef w (x i : K)) = mvpoly_poly_eq_lem_4 k (Set.range fun i => zmodZmodDef v (x i)) := by
  obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_1742 F.val v w (fun a => by
    rw [← hw]; rfl)
  have hs : (Set.range fun i => zmodZmodDef w (x i : K)) = ψ '' Set.range (fun i => zmodZmodDef v (x i)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i => (hψ (x i)).symm)
  rw [hs, artin_galois_eq_lem_4862]

theorem artin_galois_eq_lem_7618 {m : ℕ} (s : Fin m → K) (hs : AlgebraicIndependent k s) (c : adjoin k (Set.range s))
    (hc : (c : K) ∉ Algebra.adjoin k (Set.range s)) :
    ∃ v : Place k (adjoin k (Set.range s)), (∀ i, v.ArtinGaloisNs3068 ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ 0) ∧ ¬ v.ArtinGaloisNs3068 c 0 ∧
      mvpoly_poly_eq_lem_4 k (Set.range fun i => zmodZmodDef v ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩) + 1 = m := by
  set e := hs.aevalEquivField with he
  have hX : ∀ i, e.symm ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ =
      algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) (X i) := by
    intro i
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [he, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, aeval_X]
  have hc' : e.symm c ∉ Set.range (algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k))) := by
    rintro ⟨a, ha⟩
    apply hc
    have : c = e (algebraMap _ _ a) := by rw [ha, AlgEquiv.apply_symm_apply]
    rw [this, he, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨a, rfl⟩
  obtain ⟨p, hp, hden⟩ := mvpoly_poly_iff_lem_48 (e.symm c) hc'
  obtain ⟨v0, abs_sum_le_lem_246⟩ := mvpoly_poly_iff_lem_20 (k := k) p hp
  obtain ⟨v, h_eq_hyp_9068⟩ : ∃ v : Place k (adjoin k (Set.range s)), ∀ a, v.val a = v0.val (e.symm a) := ⟨
    { val := v0.val.comap e.symm.toAlgHom.toRingHom
      surj := fun x => by
        obtain ⟨y, hy⟩ := v0.surj x
        exact ⟨e y, by simp [hy]⟩
      const := fun a ha => by
        simp only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toAlgHom,
          AlgEquiv.commutes]
        exact v0.const a ha }, fun a => rfl⟩
  have hmem : ∀ a, e.symm.toAlgHom a ∈ valDef_28 v0 ↔ a ∈ valDef_28 v := by
    intro a
    simp only [Valuation.mem_valuationSubring_iff, h_eq_hyp_9068]
    rfl
  obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_1742 e.symm.toAlgHom v v0 hmem
  refine ⟨v, fun i => ?_, ?_, ?_⟩
  · rw [Place.artin_galois_iff_lem_30, h_eq_hyp_9068, hX]
    exact (abs_sum_le_lem_246 (X i)).1
  · intro h
    apply hden v0 abs_sum_le_lem_246
    rw [Place.artin_galois_iff_lem_30] at h ⊢
    rw [h_eq_hyp_9068] at h
    exact h
  · rw [← artin_galois_eq_lem_4862 ψ, ← Set.range_comp]
    have : (ψ ∘ fun i => zmodZmodDef v ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩) =
        fun i => zmodZmodDef v0 (algebraMap (MvPolynomial (Fin m) k) _ (X i)) := by
      funext i
      simp only [Function.comp_apply, hψ]
      rw [← hX i]
      rfl
    rw [this]
    exact mvpoly_poly_eq_lem_750 p hp v0 abs_sum_le_lem_246

theorem artin_galois_eq_lem_7094 {m : ℕ} (s : Fin m → K) (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] : Algebra.trdeg k K = m := by
  have h1 : Algebra.IsAlgebraic (adjoin k (Set.range s)) K := Algebra.IsAlgebraic.of_finite _ _
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range s)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h1
  have hb : IsTranscendenceBasis k s := hs.isTranscendenceBasis_iff_isAlgebraic.mpr h2
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fin]

theorem artin_galois_exists_lem_402 {ι : Type} [Fintype ι] (t : ι → K) : ∃ (m : ℕ) (s : Fin m → K),
    AlgebraicIndependent k s ∧ (∀ j, s j ∈ Algebra.adjoin k (Set.range t)) ∧
    ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (t i) := by
  set A := Algebra.adjoin k (Set.range t) with hA
  have : Algebra.FiniteType k A := by
    classical
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨Finset.univ.image t, by simp [hA]⟩
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  set s : Fin n → K := fun j => (g (X j) : K) with h_step_hyp_2560
  have h_le_hyp_8424 : (aeval s : MvPolynomial (Fin n) k →ₐ[k] K) = A.val.comp g := by
    ext j; simp [h_step_hyp_2560]
  refine ⟨n, s, ?_, fun j => (g (X j)).2, fun i => ?_⟩
  · rw [algebraicIndependent_iff_injective_aeval, h_le_hyp_8424, AlgHom.coe_comp]
    exact Subtype.val_injective.comp hinj
  · set S := Algebra.adjoin k (Set.range s) with hS
    let φ : MvPolynomial (Fin n) k →+* S :=
      (aeval (fun j => (⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S))).toRingHom
    let _ : Algebra (MvPolynomial (Fin n) k) A := g.toRingHom.toAlgebra
    have ha : IsIntegral (MvPolynomial (Fin n) k) (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : A) := hint _
    have h : (algebraMap S K).comp φ = A.val.toRingHom.comp (algebraMap (MvPolynomial (Fin n) k) A) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [φ, RingHom.algebraMap_toAlgebra]
      · intro j
        simp [φ, RingHom.algebraMap_toAlgebra, h_step_hyp_2560]
    exact IsIntegral.map_of_comp_eq φ A.val.toRingHom h ha
theorem artin_galois_finite_lem_88 {ι : Type} [Fintype ι] (t : ι → K) [FiniteDimensional (adjoin k (Set.range t)) K]
    {m : ℕ} (s : Fin m → K) (hs : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (t i)) :
    FiniteDimensional (adjoin k (Set.range s)) K := by
  set E := adjoin k (Set.range s) with hE
  set T := adjoin k (Set.range t) with hT
  have hint : ∀ x ∈ Set.range t, IsIntegral E x := by
    rintro _ ⟨i, rfl⟩
    let φ : Algebra.adjoin k (Set.range s) →+* E :=
      (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range s))).toRingHom
    have h : (algebraMap E K).comp φ = (RingHom.id K).comp (algebraMap (Algebra.adjoin k (Set.range s)) K) := by
      ext x; rfl
    exact IsIntegral.map_of_comp_eq φ (RingHom.id K) h (hs i)
  let L : IntermediateField E K := IntermediateField.adjoin E (Set.range t)
  have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin hint
  have h_mem_hyp_3310 : T ≤ L.restrictScalars k :=
    IntermediateField.adjoin_le_iff.mpr (fun x hx => IntermediateField.subset_adjoin E _ hx)
  let φ : T →+* L :=
    { toFun := fun x => ⟨x, h_mem_hyp_3310 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra T L := φ.toAlgebra
  have : IsScalarTower T L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite L K := Module.Finite.of_restrictScalars_finite T L K
  exact Module.Finite.trans L K

theorem artin_galois_eq_lem_9014 {Φ : Type} [Field Φ] [Algebra k Φ] (v : Place k Φ)
    (O' : ValuationSubring Φ) (h : valDef_28 v ≤ O') (coeff_ne_zero_of_val_lem : O' ≠ ⊤) : O' = valDef_28 v := by
  refine le_antisymm ?_ h
  intro a ha
  by_contra hav
  apply coeff_ne_zero_of_val_lem
  refine top_unique fun b _ => ?_
  have ha' : ¬ v.ArtinGaloisNs3068 a 0 := fun h' => hav ((Place.artin_galois_iff_lem_30 _).1 h')
  have ha0 : a ≠ 0 := fun e => ha' (by simp [e])
  have h_step_hyp_30152 : v.nat_deg_exists_lem a < 0 := by
    by_contra hc
    exact ha' ((v.artin_galois_iff_lem_16 ha0).2 (by omega))
  by_cases hb : b = 0
  · rw [hb]; exact O'.zero_mem
  set n := (-(v.nat_deg_exists_lem b)).toNat with hn
  have han : a ^ n ≠ 0 := pow_ne_zero _ ha0
  have hq : v.ArtinGaloisNs3068 (b / a ^ n) 0 := by
    rw [v.artin_galois_iff_lem_16 (div_ne_zero hb han), v.sum_prod_ne_zero_lem_10 hb han, Place.artin_galois_eq_lem_18]
    have h1 : (n : ℤ) ≥ -(v.nat_deg_exists_lem b) := by rw [hn]; exact Int.self_le_toNat _
    nlinarith
  have hq' : b / a ^ n ∈ O' := h ((Place.artin_galois_iff_lem_30 _).1 hq)
  have : b = b / a ^ n * a ^ n := by field_simp
  rw [this]
  exact mul_mem hq' (pow_mem ha n)

theorem artin_galois_prop_of_poly_coeff_lem_2 {R : Type} [CommRing R] [Algebra R K] (p : Polynomial K)
    (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ Set.range (algebraMap R K)) (x : K) (hx : p.eval x = 0) :
    IsIntegral R x := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts p).2 hc) hp
  exact ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hx]⟩

theorem coeff_mem_lem_36 (F : IntermediateField k K) [FiniteDimensional F K] (v : Place k F) (g : K)
    (hg : ∀ w : Place k K, (valDef_28 w).comap (algebraMap F K) = valDef_28 v → w.ArtinGaloisNs3068 g 0) :
    ∀ i, (minpoly F g).coeff i ∈ valDef_28 v := by
  intro i
  let : Algebra (valDef_28 v) K := ((algebraMap F K).comp (algebraMap (valDef_28 v) F)).toAlgebra
  have : IsScalarTower (valDef_28 v) F K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have constantH : IsIntegral F g := IsIntegral.of_finite F g
  have hV : ∀ V : ValuationSubring K, Set.range (algebraMap (valDef_28 v) K) ⊆ V.toSubring → g ∈ V := by
    intro V h_mem_hyp_4116
    have hle : valDef_28 v ≤ V.comap (algebraMap F K) := fun a ha => h_mem_hyp_4116 ⟨⟨a, ha⟩, rfl⟩
    by_cases htop : V.comap (algebraMap F K) = ⊤
    · have hint : IsIntegral V g := by
        refine artin_galois_prop_of_poly_coeff_lem_2 ((minpoly F g).map (algebraMap F K))
          ((minpoly.monic constantH).map _) (fun n => ?_) g ?_
        · rw [Polynomial.coeff_map]
          have hmem : ((minpoly F g).coeff n) ∈ V.comap (algebraMap F K) := by rw [htop]; trivial
          exact ⟨⟨_, hmem⟩, rfl⟩
        · rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
      rw [← hy]
      exact y.2
    · have hO := artin_galois_eq_lem_9014 v _ hle htop
      have hrk : 0 < artinGaloisDef_56 (IsScalarTower.toAlgHom k F K) := by
        have e : (IsScalarTower.toAlgHom k F K).fieldRange = F := by
          exact IntermediateField.fieldRange_val F
        unfold artinGaloisDef_56
        have : FiniteDimensional (IsScalarTower.toAlgHom k F K).fieldRange K := by
          rw [e]; infer_instance
        exact Module.finrank_pos
      obtain ⟨w, hw⟩ := artin_galois_eq_lem_340 (IsScalarTower.toAlgHom k F K) hrk v V hO
      have := hg w (by rw [hw]; exact hO)
      rw [← hw]
      exact (Place.artin_galois_iff_lem_30 _).1 this
  have hmem : g ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap (valDef_28 v) K) ⊆ V.toSubring},
      V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, h_mem_hyp_4116⟩
    exact hV V h_mem_hyp_4116
  rw [iInf_valuationSubring_superset, ← RingHom.coe_range, Subring.closure_eq] at hmem
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hmem
  have hint : IsIntegral (valDef_28 v) g := by
    refine artin_galois_prop_of_poly_coeff_lem_2 (p.map (algebraMap _ K)) (matrix_linear_eq_lem_7668.map _) (fun n => ?_) g ?_
    · rw [Polynomial.coeff_map]
      exact (p.coeff n).2
    · rw [Polynomial.eval_map]
      exact hp
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hint, Polynomial.coeff_map]
  exact ((minpoly (valDef_28 v) g).coeff i).2

theorem val_iff_lem_88 (v : Place k K) (a : K) : a ∈ valDef_28 v ↔ v.ArtinGaloisNs3068 a 0 := by
  rw [Place.artin_galois_iff_lem_30]
  exact Valuation.mem_valuationSubring_iff _ _

theorem artin_galois_eq_lem_4008 (v : Place k K) {a b : K} (ha : a ∈ valDef_28 v) (hb : b ∈ valDef_28 v) :
    zmodZmodDef v (a + b) = zmodZmodDef v a + zmodZmodDef v b := by
  rw [zmodZmodDef, zmodZmodDef, zmodZmodDef, dif_pos (add_mem ha hb), dif_pos ha, dif_pos hb]
  exact map_add (IsLocalRing.residue (valDef_28 v)) ⟨a, ha⟩ ⟨b, hb⟩

theorem artin_galois_eq_lem_5646 (v : Place k K) {a b : K} (ha : a ∈ valDef_28 v) (hb : b ∈ valDef_28 v) :
    zmodZmodDef v (a * b) = zmodZmodDef v a * zmodZmodDef v b := by
  rw [zmodZmodDef, zmodZmodDef, zmodZmodDef, dif_pos (mul_mem ha hb), dif_pos ha, dif_pos hb]
  exact map_mul (IsLocalRing.residue (valDef_28 v)) ⟨a, ha⟩ ⟨b, hb⟩

theorem artin_galois_eq_lem_9814 (v : Place k K) (c : k) :
    zmodZmodDef v (algebraMap k K c) = algebraMap k (TensorRestricts v) c := by
  rw [zmodZmodDef, dif_pos (artin_galois_mem_lem_718 v c)]
  rfl

theorem artin_galois_mem_of_mvpoly_poly_lem_124 (v : Place k K) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ valDef_28 v)
    (P : MvPolynomial σ k) : aeval x P ∈ valDef_28 v ∧ zmodZmodDef v (aeval x P) = aeval (fun i => zmodZmodDef v (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ⟨artin_galois_mem_lem_718 v a, artin_galois_eq_lem_9814 v a⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [artin_galois_eq_lem_4008 v hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [artin_galois_eq_lem_5646 v hp.1 (hx i), hp.2]⟩

theorem artin_galois_mem_lem_1030 (v : Place k K) (A : Subalgebra k K) (hA : ∀ a ∈ A, a ∈ valDef_28 v)
    {x : K} (hx : IsIntegral A x) : x ∈ valDef_28 v := by
  let f : A →+* v.val.integer := (algebraMap A K).codRestrict v.val.integer (fun a => by
    have := (val_iff_lem_88 v a).1 (hA a a.2)
    rw [Place.artin_galois_iff_lem_30] at this
    exact this)
  letI : Algebra A v.val.integer := f.toAlgebra
  haveI : IsScalarTower A v.val.integer K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have := (Valuation.integer.integers v.val).mem_of_integral hx.tower_top
  rw [val_iff_lem_88, Place.artin_galois_iff_lem_30]
  exact this

theorem artin_galois_eq_lem_6480 {L : Type} [Field L] [Algebra k L] (CoreArithmeticNs3744 : IntermediateField k L)
    (T : Set L) (h : CoreArithmeticNs3744 ≤ adjoin k T) (halg : ∀ x ∈ T, IsIntegral CoreArithmeticNs3744 x) :
    Algebra.trdeg k CoreArithmeticNs3744 = Algebra.trdeg k (adjoin k T) := by
  haveI : Algebra.IsAlgebraic CoreArithmeticNs3744 (adjoin CoreArithmeticNs3744 T) := isAlgebraic_adjoin halg
  have h0 : Algebra.trdeg CoreArithmeticNs3744 (adjoin CoreArithmeticNs3744 T) = 0 := trdeg_eq_zero
  haveI : FaithfulSMul k CoreArithmeticNs3744 := (faithfulSMul_iff_algebraMap_injective k CoreArithmeticNs3744).2 (algebraMap k CoreArithmeticNs3744).injective
  haveI : FaithfulSMul CoreArithmeticNs3744 (adjoin CoreArithmeticNs3744 T) :=
    (faithfulSMul_iff_algebraMap_injective CoreArithmeticNs3744 (adjoin CoreArithmeticNs3744 T)).2 (algebraMap CoreArithmeticNs3744 (adjoin CoreArithmeticNs3744 T)).injective
  have matrix_linear_le_lem_250 := trdeg_add_eq k CoreArithmeticNs3744 (A := adjoin CoreArithmeticNs3744 T)
  have h_val_hyp_138 : Algebra.trdeg k CoreArithmeticNs3744 ≤ Algebra.trdeg k (adjoin k T) :=
    trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h)
  have hsub : ∀ x ∈ adjoin k T, x ∈ adjoin CoreArithmeticNs3744 T := by
    intro x hx
    have hle : adjoin k T ≤ (adjoin CoreArithmeticNs3744 T).restrictScalars k :=
      adjoin_le_iff.2 (fun y hy => subset_adjoin CoreArithmeticNs3744 T hy)
    exact hle hx
  let f : adjoin k T →ₐ[k] adjoin CoreArithmeticNs3744 T :=
    { toFun := fun x => ⟨x, hsub x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hf : Function.Injective f := fun a b hab => Subtype.ext (show (a : L) = b from congrArg (fun z : adjoin CoreArithmeticNs3744 T => (z : L)) hab)
  refine le_antisymm h_val_hyp_138 ((trdeg_le_of_injective f hf).trans ?_)
  rw [← matrix_linear_le_lem_250, h0, add_zero]

theorem artin_galois_eq_lem_3818 (v : Place k K) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ valDef_28 v)
    {y : K} (hy : IsIntegral (Algebra.adjoin k (Set.range x)) y) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => zmodZmodDef v (x i))) (zmodZmodDef v y) := by
  set A := Algebra.adjoin k (Set.range x) with h_step_hyp_60346
  set B := Algebra.adjoin k (Set.range fun i => zmodZmodDef v (x i)) with h_step_hyp_21066
  have hAB : ∀ a ∈ A, a ∈ valDef_28 v ∧ zmodZmodDef v a ∈ B := by
    intro a ha
    rw [h_step_hyp_60346, Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, hP⟩ := ha
    have hP' : aeval x P = a := hP
    subst hP'
    obtain ⟨h1, h2⟩ := artin_galois_mem_of_mvpoly_poly_lem_124 v x hx P
    refine ⟨h1, ?_⟩
    rw [h2, h_step_hyp_21066, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have h_mem_hyp_2612 : y ∈ valDef_28 v := artin_galois_mem_lem_1030 v A (fun a ha => (hAB a ha).1) hy
  let g : A →+* valDef_28 v := (algebraMap A K).codRestrict (valDef_28 v) (fun a => (hAB a a.2).1)
  let ρ : valDef_28 v →+* TensorRestricts v := IsLocalRing.residue (valDef_28 v)
  let φ : A →+* B :=
    { toFun := fun a => ⟨zmodZmodDef v a, (hAB a a.2).2⟩
      map_one' := Subtype.ext (by simpa using artin_galois_eq_lem_9814 v 1)
      map_mul' := fun a b => Subtype.ext (artin_galois_eq_lem_5646 v (hAB a a.2).1 (hAB b b.2).1)
      map_zero' := Subtype.ext (by simpa using artin_galois_eq_lem_9814 v 0)
      map_add' := fun a b => Subtype.ext (artin_galois_eq_lem_4008 v (hAB a a.2).1 (hAB b b.2).1) }
  letI : Algebra A (valDef_28 v) := g.toAlgebra
  letI : Algebra A (TensorRestricts v) := (ρ.comp g).toAlgebra
  letI : Algebra A B := φ.toAlgebra
  haveI : IsScalarTower A (valDef_28 v) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral A (⟨y, h_mem_hyp_2612⟩ : valDef_28 v) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A (valDef_28 v) K) Subtype.val_injective).1 hy
  let h_step_hyp_45304 : valDef_28 v →ₐ[A] TensorRestricts v := { ρ with commutes' := fun _ => rfl }
  haveI : IsScalarTower A A (TensorRestricts v) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A A (valDef_28 v) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h2 : IsIntegral A (ρ ⟨y, h_mem_hyp_2612⟩) := h1.map h_step_hyp_45304
  haveI : IsScalarTower A B (TensorRestricts v) := IsScalarTower.of_algebraMap_eq (fun a => by
    change ρ (g a) = zmodZmodDef v a
    rw [zmodZmodDef, dif_pos (hAB a a.2).1]
    rfl)
  have h3 : IsIntegral B (ρ ⟨y, h_mem_hyp_2612⟩) := IsIntegral.tower_top (R := A) (A := B) h2
  have : zmodZmodDef v y = ρ ⟨y, h_mem_hyp_2612⟩ := by rw [zmodZmodDef, dif_pos h_mem_hyp_2612]
  rw [this]
  exact h3

theorem artin_galois_prop_lem_56 {ι : Type} [Fintype ι] (t : ι → K) {m : ℕ} (s : Fin m → K)
    (hst : ∀ j, s j ∈ Algebra.adjoin k (Set.range t)) (primeSpectrumIdealPrimeDef : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (t i))
    (v : Place k K) (core_arithmetic_eq_lem_15176 : IsArtinGaloisMemPred50 (k := k) s v) : IsArtinGaloisMemPred50 (k := k) t v := by
  obtain ⟨hs0, h_eq_hyp_5870⟩ := core_arithmetic_eq_lem_15176
  have h_eq_hyp_2826 : ∀ j, s j ∈ valDef_28 v := fun j => (val_iff_lem_88 v _).2 (hs0 j)
  have h_step_hyp_18290 : ∀ a ∈ Algebra.adjoin k (Set.range s), a ∈ valDef_28 v := by
    intro a ha
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact (artin_galois_mem_of_mvpoly_poly_lem_124 v s h_eq_hyp_2826 P).1
  have h_mem_hyp_2992 : ∀ i, t i ∈ valDef_28 v := fun i => artin_galois_mem_lem_1030 v _ h_step_hyp_18290 (primeSpectrumIdealPrimeDef i)
  refine ⟨fun i => (val_iff_lem_88 v _).1 (h_mem_hyp_2992 i), ?_⟩
  rw [← h_eq_hyp_5870]
  congr 1
  unfold mvpoly_poly_eq_lem_4
  have hle : adjoin k (Set.range fun j => zmodZmodDef v (s j)) ≤ adjoin k (Set.range fun i => zmodZmodDef v (t i)) := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hsj := hst j
    rw [Algebra.adjoin_range_eq_range_aeval] at hsj
    obtain ⟨P, hP⟩ := hsj
    have h2 := (artin_galois_mem_of_mvpoly_poly_lem_124 v t h_mem_hyp_2992 P).2
    have hP' : aeval t P = s j := hP
    rw [hP'] at h2
    show zmodZmodDef v (s j) ∈ _
    rw [h2]
    apply algebra_adjoin_le_adjoin k _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine (artin_galois_eq_lem_6480 _ _ hle (fun x hx => ?_)).symm
  obtain ⟨i, rfl⟩ := hx
  have hint := artin_galois_eq_lem_3818 v s h_eq_hyp_2826 (primeSpectrumIdealPrimeDef i)
  have h_step_hyp_35208 := algebra_adjoin_le_adjoin k (Set.range fun j => zmodZmodDef v (s j))
  letI : Algebra (Algebra.adjoin k (Set.range fun j => zmodZmodDef v (s j))) (adjoin k (Set.range fun j => zmodZmodDef v (s j))) :=
    (Subalgebra.inclusion h_step_hyp_35208).toRingHom.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k (Set.range fun j => zmodZmodDef v (s j)))
      (adjoin k (Set.range fun j => zmodZmodDef v (s j))) (TensorRestricts v) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsIntegral.tower_top (R := Algebra.adjoin k (Set.range fun j => zmodZmodDef v (s j)))
    (A := adjoin k (Set.range fun j => zmodZmodDef v (s j))) hint

theorem artin_galois_prop_lem_2212 {m : ℕ} (s : Fin m → K) (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {g : K}
    (hg : ¬ IsIntegral (Algebra.adjoin k (Set.range s)) g) : ∃ v : Place k K, IsArtinGaloisMemPred50 (k := k) s v ∧ ¬ v.ArtinGaloisNs3068 g 0 := by
  set F := adjoin k (Set.range s) with hF
  have hsF : ∀ i, s i ∈ F := fun i => subset_adjoin k _ ⟨i, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, ((minpoly F g).coeff i : K) ∉ Algebra.adjoin k (Set.range s) := by
    by_contra hno
    push Not at hno
    apply hg
    have constantH : IsIntegral F g := Algebra.IsIntegral.isIntegral g
    have hl : (minpoly F g).map (algebraMap F K) ∈ Polynomial.lifts (algebraMap (Algebra.adjoin k (Set.range s)) K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, hno n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((minpoly.monic constantH).map _)
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval F g
  obtain ⟨v, hvs, hvc, h_step_hyp_23604⟩ := artin_galois_eq_lem_7618 (k := k) s hs _ hi
  have : ¬ ∀ w : Place k K, (valDef_28 w).comap (algebraMap F K) = valDef_28 v → w.ArtinGaloisNs3068 g 0 := by
    intro core_arithmetic_eq_lem_7230
    apply hvc
    have := coeff_mem_lem_36 (k := k) F v g core_arithmetic_eq_lem_7230 i
    rw [Place.artin_galois_iff_lem_30]
    exact this
  push Not at this
  obtain ⟨w, hw, h_step_hyp_20044⟩ := this
  refine ⟨w, ⟨fun j => ?_, ?_⟩, h_step_hyp_20044⟩
  · have h1 : (⟨s j, hsF j⟩ : F) ∈ valDef_28 v := (Place.artin_galois_iff_lem_30 _).1 (hvs j)
    rw [← hw] at h1
    exact (Place.artin_galois_iff_lem_30 _).2 h1
  · rw [artin_galois_eq_lem_7094 (k := k) s hs, ← h_step_hyp_23604]
    congr 1
    exact artin_galois_eq_lem_5384 (k := k) F v w hw (fun j => ⟨s j, hsF j⟩)

theorem artin_galois_prop_lem_306 {g : K} (h : ∀ v : Place k K, IsArtinGaloisMemPred50 t v → v.ArtinGaloisNs3068 g 0) :
    IsIntegral (Algebra.adjoin k (Set.range t)) g := by
  obtain ⟨m, s, hs, hst, primeSpectrumIdealPrimeDef⟩ := artin_galois_exists_lem_402 (k := k) t
  have := artin_galois_finite_lem_88 (k := k) t s primeSpectrumIdealPrimeDef
  have hle : Algebra.adjoin k (Set.range s) ≤ Algebra.adjoin k (Set.range t) :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hst j)
  by_contra hg
  have hg' : ¬ IsIntegral (Algebra.adjoin k (Set.range s)) g := by
    intro hi
    apply hg
    letI : Algebra (Algebra.adjoin k (Set.range s)) (Algebra.adjoin k (Set.range t)) :=
      (Subalgebra.inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower (Algebra.adjoin k (Set.range s)) (Algebra.adjoin k (Set.range t)) K :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact hi.tower_top
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_15664⟩ := artin_galois_prop_lem_2212 (k := k) s hs hg'
  exact h_step_hyp_15664 (h v (artin_galois_prop_lem_56 (k := k) t s hst primeSpectrumIdealPrimeDef v core_arithmetic_eq_lem_15176))
theorem artin_galois_mem_of_mvpoly_poly_lem_122 (O : ValuationSubring K) (hO : Over k O) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ O) (P : MvPolynomial σ k) : aeval s P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hs i)

theorem artin_galois_eq_of_poly_nat_deg_lem_2 {L F Γ : Type} [Field L] [Field F] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ) (g : Γ) (hg : g ≠ 0) (M N : ℕ)
    (hF : ∀ c : F, c ≠ 0 → ∃ m : ℤ, w (algebraMap F L c) ^ M = g ^ m) (p : Polynomial F) (hp : p ≠ 0)
    (hN : p.natDegree ≤ N) (a : L) (ha : a ≠ 0) (hr : Polynomial.aeval a p = 0) :
    ∃ m : ℤ, w a ^ (N.factorial * M) = g ^ m := by
  classical
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hr
  set f : ℕ → L := fun i => algebraMap F L (p.coeff i) * a ^ i with h_step_hyp_24744
  have core_arithmetic_eq_zero_lem_46 : ∀ i ∈ p.support, w (f i) ≠ 0 := by
    intro i hi
    simp only [h_step_hyp_24744, map_mul, map_pow, ne_eq, mul_eq_zero, map_eq_zero, pow_eq_zero_iff', not_or]
    refine ⟨?_, fun h => ha h.1⟩
    exact Polynomial.mem_support_iff.mp hi
  have hex : ∃ i ∈ p.support, ∃ j ∈ p.support, i < j ∧ w (f i) = w (f j) := by
    by_contra hcon
    push Not at hcon
    have coeff_ne_zero_of_val_lem : p.support.Nonempty := Polynomial.nonempty_support_iff.mpr hp
    obtain ⟨j, hj, h_step_hyp_54116⟩ := Finset.exists_max_image p.support (fun i => w (f i)) coeff_ne_zero_of_val_lem
    have hlt : ∀ i ∈ p.support \ {j}, w (f i) < w (f j) := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      refine lt_of_le_of_ne (h_step_hyp_54116 i hi.1) ?_
      rcases lt_or_gt_of_ne hi.2 with h | h
      · exact hcon i hi.1 j hj h
      · exact fun e => hcon j hj i hi.1 h e.symm
    have := w.map_sum_eq_of_lt hj hlt
    rw [hr, map_zero] at this
    exact core_arithmetic_eq_zero_lem_46 j hj this.symm
  obtain ⟨i, hi, j, hj, hij, heq⟩ := hex
  have hci : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hcj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  obtain ⟨polynomial_rings_eq_lem, hmi⟩ := hF _ hci
  obtain ⟨matrix_linear_mem_of_norm_lem_8, h_le_hyp_3750⟩ := hF _ hcj
  set x := w a with hx
  have hx0 : x ≠ 0 := by simpa [hx] using ha
  set d := j - i with hd
  have h_lt_hyp_170 : j = i + d := by omega
  have h_step_hyp_28784 : w (algebraMap F L (p.coeff j)) ≠ 0 := by
    rw [ne_eq, map_eq_zero, map_eq_zero_iff _ (algebraMap F L).injective]; exact hcj
  have key : w (algebraMap F L (p.coeff i)) = w (algebraMap F L (p.coeff j)) * x ^ d := by
    have h1 : w (algebraMap F L (p.coeff i)) * x ^ i = (w (algebraMap F L (p.coeff j)) * x ^ d) * x ^ i := by
      have := heq
      simp only [h_step_hyp_24744, map_mul, map_pow] at this
      rw [← hx] at this
      rw [this, show x ^ j = x ^ i * x ^ d by rw [← pow_add, ← h_lt_hyp_170]]; ac_rfl
    exact mul_right_cancel₀ (pow_ne_zero _ hx0) h1
  have core_arithmetic_eq_of_matrix_lem_356 : x ^ (d * M) = g ^ (polynomial_rings_eq_lem - matrix_linear_mem_of_norm_lem_8) := by
    rw [zpow_sub₀ hg, ← hmi, ← h_le_hyp_3750, key, mul_pow, pow_mul]
    field_simp
  have core_arithmetic_exists_lem_828 : 0 < d := by omega
  have h_le_hyp_7720 : d ≤ N := by
    have := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  obtain ⟨q, hq⟩ := Nat.dvd_factorial core_arithmetic_exists_lem_828 h_le_hyp_7720
  refine ⟨(polynomial_rings_eq_lem - matrix_linear_mem_of_norm_lem_8) * q, ?_⟩
  rw [hq, show d * q * M = d * M * q by ring, pow_mul, core_arithmetic_eq_of_matrix_lem_356, zpow_mul, zpow_natCast]

theorem mvpoly_poly_eq_lem_2338 {σ : Type} (s : σ → K) (z : K) (P : MvPolynomial (Option σ) k) :
    aeval (fun o : Option σ => Option.elim o z s) P =
      (optionEquivLeft k σ P).eval₂ (aeval s : MvPolynomial σ k →ₐ[k] K).toRingHom z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : optionEquivLeft k σ (C a) = Polynomial.C (C a) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
    rw [this]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p i hp =>
    cases i with
    | none => simp [hp, optionEquivLeft_X_none, Polynomial.eval₂_mul]
    | some j => simp [hp, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem artin_galois_eq_of_mvpoly_poly_lem_402 {σ Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (s : σ → K) (hs : ∀ P : MvPolynomial σ k, P ≠ 0 → w (aeval s P) = 1) (z : K) (h_step_hyp_21172 : z ≠ 0)
    (hz : w z < 1) (P : MvPolynomial (Option σ) k) (hP : P ≠ 0) :
    ∃ m : ℕ, w (aeval (fun o : Option σ => Option.elim o z s) P) = w z ^ m := by
  classical
  set Q := optionEquivLeft k σ P with h_step_hyp_55996
  have hQ : Q ≠ 0 := by
    intro h; apply hP; exact (optionEquivLeft k σ).injective (by rw [← h_step_hyp_55996, h, map_zero])
  have h_abs_hyp_36 : ∀ n ∈ Q.support,
      w ((aeval s : MvPolynomial σ k →ₐ[k] K).toRingHom (Q.coeff n) * z ^ n) = w z ^ n := by
    intro n hn
    rw [map_mul, map_pow]
    have : w ((aeval s : MvPolynomial σ k →ₐ[k] K).toRingHom (Q.coeff n)) = 1 :=
      hs _ (Polynomial.mem_support_iff.mp hn)
    rw [this, one_mul]
  refine ⟨Q.natTrailingDegree, ?_⟩
  rw [mvpoly_poly_eq_lem_2338, ← h_step_hyp_55996, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hm : Q.natTrailingDegree ∈ Q.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hQ
  rw [Valuation.map_sum_eq_of_lt w hm, h_abs_hyp_36 _ hm]
  intro n hn
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hn
  rw [h_abs_hyp_36 _ hn.1, h_abs_hyp_36 _ hm]
  have hlt : Q.natTrailingDegree < n :=
    lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp n hn.1) (Ne.symm hn.2)
  exact pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero w).mpr h_step_hyp_21172)) hz hlt

theorem artin_galois_eq_of_mvpoly_poly_lem_232 {σ Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (s : σ → K) (hs : ∀ P : MvPolynomial σ k, P ≠ 0 → w (aeval s P) = 1) (z : K) (h_step_hyp_21172 : z ≠ 0)
    (hz : w z < 1) : AlgebraicIndependent k (fun o : Option σ => Option.elim o z s) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨m, hm⟩ := artin_galois_eq_of_mvpoly_poly_lem_402 w s hs z h_step_hyp_21172 hz P coeff_ne_zero_of_val_lem
  rw [hP, map_zero] at hm
  exact (pow_ne_zero m ((map_ne_zero w).mpr h_step_hyp_21172)) hm.symm

theorem artin_galois_eq_of_mvpoly_poly_lem_348 {σ Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (s : σ → K) (hs : ∀ P : MvPolynomial σ k, P ≠ 0 → w (aeval s P) = 1) (z : K) (h_step_hyp_21172 : z ≠ 0)
    (hz : w z < 1) (c : K) (hc : c ∈ adjoin k (Set.range fun o : Option σ => Option.elim o z s))
    (hc0 : c ≠ 0) : ∃ m : ℤ, w c = w z ^ m := by
  rw [mem_adjoin_iff_div] at hc
  obtain ⟨r, hr, q, hq, rfl⟩ := hc
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨R, rfl⟩ := hr
  obtain ⟨S, rfl⟩ := hq
  have hR : R ≠ 0 := by rintro rfl; simp at hc0
  have hS : S ≠ 0 := by rintro rfl; simp at hc0
  obtain ⟨a, ha⟩ := artin_galois_eq_of_mvpoly_poly_lem_402 w s hs z h_step_hyp_21172 hz R hR
  obtain ⟨b, hb⟩ := artin_galois_eq_of_mvpoly_poly_lem_402 w s hs z h_step_hyp_21172 hz S hS
  refine ⟨(a : ℤ) - b, ?_⟩
  change w (aeval _ R / aeval _ S) = _
  rw [map_div₀, ha, hb, zpow_sub₀ ((map_ne_zero w).mpr h_step_hyp_21172), zpow_natCast, zpow_natCast]

theorem artin_galois_iff_lem_494 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (g : Γ) (hg0 : g ≠ 0)
    (hg1 : g < 1) (m n : ℤ) : g ^ m ≤ g ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hg0) hg1

theorem artin_galois_eq_of_val_lem_10 (O : ValuationSubring K) (hO : Over k O) (z : K) (h_step_hyp_21172 : z ≠ 0)
    (hz : O.valuation z < 1) (Q : ℕ) (hQ : 0 < Q)
    (h : ∀ a : K, a ≠ 0 → ∃ m : ℤ, O.valuation a ^ Q = O.valuation z ^ m) :
    ∃ v : Place k K, valDef_28 v = O := by
  classical
  have hg0 : O.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_21172
  have hmono : ∀ m n : ℤ, O.valuation z ^ m ≤ O.valuation z ^ n ↔ n ≤ m :=
    artin_galois_iff_lem_494 _ hg0 hz
  have hinj : ∀ m n : ℤ, O.valuation z ^ m = O.valuation z ^ n → m = n := fun m n e =>
    le_antisymm ((hmono n m).1 e.ge) ((hmono m n).1 e.le)
  have h' : ∀ a : K, ∃ m : ℤ, a ≠ 0 → O.valuation a ^ Q = O.valuation z ^ m := fun a => by
    by_cases ha : a = 0
    · exact ⟨0, fun h => (h ha).elim⟩
    · obtain ⟨m, hm⟩ := h a ha
      exact ⟨m, fun _ => hm⟩
  choose e he using h'
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a b : K, a ≠ 0 → b ≠ 0 → (O.valuation a ≤ O.valuation b ↔ e b ≤ e a) := by
    intro a b ha hb
    rw [← pow_le_pow_iff_left₀ (zero_le) (zero_le) hQ.ne', he a ha, he b hb, hmono]
  have hmul : ∀ a b : K, a ≠ 0 → b ≠ 0 → e (a * b) = e a + e b := fun a b ha hb => by
    apply hinj
    rw [← he _ (mul_ne_zero ha hb), zpow_add₀ hg0, ← he a ha, ← he b hb, map_mul, mul_pow]
  have h_norm_lt_hyp_2 : ∀ (b : K) (q : ℤ), b ≠ 0 → e (b ^ q) = q * e b := fun b q hb => by
    apply hinj
    rw [← he _ (zpow_ne_zero q hb), mul_comm, zpow_mul, ← he b hb, map_zpow₀, ← zpow_natCast,
      ← zpow_natCast (O.valuation b), ← zpow_mul, ← zpow_mul, mul_comm]
  have he1 : e 1 = 0 := by
    apply hinj
    rw [← he 1 one_ne_zero]
    simp
  have h_norm_hyp_18 : e z = Q := by
    apply hinj
    rw [← he z h_step_hyp_21172]
    simp
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ a : K, a ≠ 0 ∧ e a = n := ⟨Q, hQ, z, h_step_hyp_21172, h_norm_hyp_18⟩
  obtain ⟨core_arithmetic_exists_lem_828, b, polynomial_rings_eq_lem_496, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := Nat.find_spec hex
  have h_norm_lt_hyp_44 : (0 : ℤ) < (Nat.find hex : ℤ) := by exact_mod_cast core_arithmetic_exists_lem_828
  have hdvd : ∀ a : K, a ≠ 0 → (Nat.find hex : ℤ) ∣ e a := by
    intro a ha
    have hr0 : 0 ≤ e a % (Nat.find hex : ℤ) := Int.emod_nonneg _ h_norm_lt_hyp_44.ne'
    have hr1 : e a % (Nat.find hex : ℤ) < Nat.find hex := Int.emod_lt_of_pos _ h_norm_lt_hyp_44
    have hc : e (a * b ^ (-(e a / (Nat.find hex : ℤ)))) = e a % (Nat.find hex : ℤ) := by
      rw [hmul _ _ ha (zpow_ne_zero _ polynomial_rings_eq_lem_496), h_norm_lt_hyp_2 _ _ polynomial_rings_eq_lem_496, supp_coeff_le_of_mvpoly_poly_lem_80]
      have := Int.emod_add_ediv_mul (e a) (Nat.find hex : ℤ)
      linarith
    by_contra hnd
    have hpos : 0 < e a % (Nat.find hex : ℤ) :=
      lt_of_le_of_ne hr0 (fun h0 => hnd (Int.dvd_of_emod_eq_zero h0.symm))
    have artin_galois_exists_of_submodule_matrix_lem := Nat.find_min hex (m := (e a % (Nat.find hex : ℤ)).toNat) (by omega)
    apply artin_galois_exists_of_submodule_matrix_lem
    refine ⟨by omega, a * b ^ (-(e a / (Nat.find hex : ℤ))), mul_ne_zero ha (zpow_ne_zero _ polynomial_rings_eq_lem_496), ?_⟩
    rw [hc]
    omega
  let f : K → WithZero (Multiplicative ℤ) := fun a => if a = 0 then 0 else WithZero.exp (-(e a / (Nat.find hex : ℤ)))
  have core_arithmetic_eq_zero_lem_46 : ∀ a : K, a ≠ 0 → f a = WithZero.exp (-(e a / (Nat.find hex : ℤ))) := fun a ha => by
    simp [f, ha]
  let val : Valuation K (WithZero (Multiplicative ℤ)) :=
    { toFun := f
      map_zero' := by simp [f]
      map_one' := by rw [core_arithmetic_eq_zero_lem_46 1 one_ne_zero, he1]; simp
      map_mul' := by
        intro a b
        by_cases ha : a = 0
        · simp [f, ha]
        by_cases hb : b = 0
        · simp [f, hb]
        rw [core_arithmetic_eq_zero_lem_46 _ (mul_ne_zero ha hb), core_arithmetic_eq_zero_lem_46 a ha, core_arithmetic_eq_zero_lem_46 b hb, hmul a b ha hb,
          Int.add_ediv_of_dvd_left (hdvd a ha), neg_add, WithZero.exp_add]
      map_add_le_max' := by
        intro a b
        by_cases hab : a + b = 0
        · simp [f, hab]
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        rcases le_total (O.valuation a) (O.valuation b) with hle | hle
        · have h1 : O.valuation (a + b) ≤ O.valuation b :=
            (O.valuation.map_add a b).trans (max_le hle le_rfl)
          rw [deriv_coeff_nat_deg_le_lem_6 _ _ hab hb] at h1
          refine le_trans ?_ (le_max_right _ _)
          rw [core_arithmetic_eq_zero_lem_46 _ hab, core_arithmetic_eq_zero_lem_46 _ hb, WithZero.exp_le_exp, neg_le_neg_iff]
          exact Int.ediv_le_ediv h_norm_lt_hyp_44 h1
        · have h1 : O.valuation (a + b) ≤ O.valuation a :=
            (O.valuation.map_add a b).trans (max_le le_rfl hle)
          rw [deriv_coeff_nat_deg_le_lem_6 _ _ hab ha] at h1
          refine le_trans ?_ (le_max_left _ _)
          rw [core_arithmetic_eq_zero_lem_46 _ hab, core_arithmetic_eq_zero_lem_46 _ ha, WithZero.exp_le_exp, neg_le_neg_iff]
          exact Int.ediv_le_ediv h_norm_lt_hyp_44 h1 }
  have zmodDef_48 : ∀ a : K, val a = f a := fun a => rfl
  have hsurj : Function.Surjective val := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx]; exact val.map_zero⟩
    refine ⟨b ^ (-WithZero.log x), ?_⟩
    rw [zmodDef_48, core_arithmetic_eq_zero_lem_46 _ (zpow_ne_zero _ polynomial_rings_eq_lem_496), h_norm_lt_hyp_2 _ _ polynomial_rings_eq_lem_496, supp_coeff_le_of_mvpoly_poly_lem_80,
      Int.mul_ediv_cancel _ h_norm_lt_hyp_44.ne', neg_neg, WithZero.exp_log hx]
  have h_val_hyp_138 : ∀ a : K, a ≠ 0 → (O.valuation a ≤ 1 ↔ 0 ≤ e a) := fun a ha => by
    rw [← map_one O.valuation, deriv_coeff_nat_deg_le_lem_6 a 1 ha one_ne_zero, he1]
  have hconst : ∀ c : k, c ≠ 0 → val (algebraMap k K c) = 1 := by
    intro c hc
    have hc' : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc
    have h1 : 0 ≤ e (algebraMap k K c) := (h_val_hyp_138 _ hc').1 ((O.valuation_le_one_iff _).2 (hO c))
    have h2 : 0 ≤ e ((algebraMap k K c) ^ (-1 : ℤ)) := by
      refine (h_val_hyp_138 _ (zpow_ne_zero _ hc')).1 ((O.valuation_le_one_iff _).2 ?_)
      rw [zpow_neg_one, ← map_inv₀]
      exact hO c⁻¹
    rw [h_norm_lt_hyp_2 _ _ hc'] at h2
    have h3 : e (algebraMap k K c) = 0 := by omega
    rw [zmodDef_48, core_arithmetic_eq_zero_lem_46 _ hc', h3]
    simp
  refine ⟨⟨val, hsurj, hconst⟩, ?_⟩
  ext a
  show val a ≤ 1 ↔ a ∈ O
  rw [← O.valuation_le_one_iff]
  by_cases ha : a = 0
  · simp [ha]
  rw [h_val_hyp_138 a ha, zmodDef_48, core_arithmetic_eq_zero_lem_46 a ha, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos,
    Int.ediv_nonneg_iff_of_pos h_norm_lt_hyp_44]

theorem artin_galois_eq_lem_4706 (v : Place k K) (x : K) (hx : x ∈ valDef_28 v) :
    zmodZmodDef v x = IsLocalRing.residue (valDef_28 v) ⟨x, hx⟩ := by
  simp [zmodZmodDef, hx]

theorem artin_galois_eq_of_mvpoly_poly_lem_386 (v : Place k K) {σ : Type} (s : σ → K) (hs : ∀ i, s i ∈ valDef_28 v)
    (P : MvPolynomial σ k) :
    aeval (fun i => zmodZmodDef v (s i)) P = zmodZmodDef v (aeval s P) := by
  have hO : Over k (valDef_28 v) := fun c => artin_galois_mem_lem_718 v c
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, artin_galois_eq_lem_4706 v _ (artin_galois_mem_lem_718 v a)]
    rfl
  | add p q hp hq =>
    have hmp := artin_galois_mem_of_mvpoly_poly_lem_122 (valDef_28 v) hO s hs p
    have matrix_linear_iff_lem_194 := artin_galois_mem_of_mvpoly_poly_lem_122 (valDef_28 v) hO s hs q
    rw [map_add, map_add, hp, hq, artin_galois_eq_lem_4706 v _ hmp, artin_galois_eq_lem_4706 v _ matrix_linear_iff_lem_194,
      artin_galois_eq_lem_4706 v _ ((valDef_28 v).add_mem _ _ hmp matrix_linear_iff_lem_194), ← map_add]
    rfl
  | mul_X p i hp =>
    have hmp := artin_galois_mem_of_mvpoly_poly_lem_122 (valDef_28 v) hO s hs p
    rw [map_mul, map_mul, hp, aeval_X, aeval_X, artin_galois_eq_lem_4706 v _ hmp,
      artin_galois_eq_lem_4706 v _ (hs i),
      artin_galois_eq_lem_4706 v _ ((valDef_28 v).mul_mem _ _ hmp (hs i)), ← map_mul]
    rfl

open IntermediateField.algebraAdjoinAdjoin in
theorem mvpoly_poly_eq_lem_540 {R : Type} [Field R] [Algebra k R] (f : ι → R) :
    Algebra.trdeg k (adjoin k (Set.range f)) =
      Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (aeval f : MvPolynomial ι k →ₐ[k] R)) := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range f)) k (Algebra.adjoin k (Set.range f))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range f)) (A := adjoin k (Set.range f)), add_zero] at h1
  rw [← h1, ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial ι k →ₐ[k] R)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq]

theorem mvpoly_poly_eq_lem_1364 (v : Place k K) (D : Ideal (MvPolynomial ι k)) (h : IsMvpolyPolyPropPred34 (valDef_28 v) t D) :
    RingHom.ker (aeval (fun i => zmodZmodDef v (t i)) : MvPolynomial ι k →ₐ[k] TensorRestricts v) = D := by
  ext P
  rw [RingHom.mem_ker, h.2.2 P, artin_galois_eq_of_mvpoly_poly_lem_386 v t h.2.1 P,
    artin_galois_eq_lem_4706 v _ (artin_galois_mem_of_mvpoly_poly_lem_122 (valDef_28 v) h.1 t h.2.1 P),
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem mvpoly_poly_eq_zero_lem_112 (D : Ideal (MvPolynomial ι k)) (hD : D.IsPrime) :
    ∃ J : Set ι, Algebra.trdeg k (MvPolynomial ι k ⧸ D) = Cardinal.mk J ∧
      ∀ P : MvPolynomial J k, rename Subtype.val P ∈ D → P = 0 := by
  have h_step_hyp_23158 : FaithfulSMul k (MvPolynomial ι k ⧸ D) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  set s : Set (MvPolynomial ι k ⧸ D) := Set.range fun i => Ideal.Quotient.mk D (X i) with hs
  have htop : ∀ x : MvPolynomial ι k ⧸ D, x ∈ Algebra.adjoin k s := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk D (C a) = algebraMap k _ a := rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]; exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k s) (MvPolynomial ι k ⧸ D) := by
    refine ⟨fun x => ?_⟩
    have : x = algebraMap (Algebra.adjoin k s) _ ⟨x, htop x⟩ := rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  obtain ⟨T, hTs, hT⟩ := exists_isTranscendenceBasis_subset (R := k) s
  have hch : ∀ x : T, ∃ i, Ideal.Quotient.mk D (X i) = (x : MvPolynomial ι k ⧸ D) := fun x => hTs x.2
  choose g hg using hch
  have ginj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    rw [← hg a, ← hg b, hab]
  let e : T ≃ Set.range g := Equiv.ofInjective g ginj
  refine ⟨Set.range g, ?_, ?_⟩
  · rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_range_eq g ginj]
  · have hind : AlgebraicIndependent k (fun j : Set.range g => Ideal.Quotient.mk D (X (j : ι))) := by
      have h1 := hT.1.comp e.symm e.symm.injective
      convert h1 using 1
      funext j
      simp only [Function.comp_apply]
      have hj : g (e.symm j) = (j : ι) := by
        have := congrArg Subtype.val (e.apply_symm_apply j)
        simpa [e, Equiv.ofInjective] using this
      rw [← hj, hg]
    have hcomp : (Ideal.Quotient.mkₐ k D).comp (rename (Subtype.val : Set.range g → ι)) =
        aeval (fun j : Set.range g => Ideal.Quotient.mk D (X (j : ι))) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp
    intro P hP
    have h0 : aeval (fun j : Set.range g => Ideal.Quotient.mk D (X (j : ι))) P = 0 := by
      rw [← hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hP
    exact (algebraicIndependent_iff_injective_aeval.mp hind) (h0.trans (map_zero _).symm)

theorem artin_galois_eq_lem_2360 : Algebra.trdeg k (adjoin k (Set.range t)) = Algebra.trdeg k K := by
  have := trdeg_add_eq k (adjoin k (Set.range t)) (A := K)
  rw [trdeg_eq_zero (R := adjoin k (Set.range t)) (A := K), add_zero] at this
  exact this

theorem artin_galois_lt_lem_624 (t : ι → K) [FiniteDimensional (adjoin k (Set.range t)) K] :
    Algebra.trdeg k K < Cardinal.aleph0 := by
  rw [← artin_galois_eq_lem_2360 t, mvpoly_poly_eq_lem_540]
  exact trdeg_lt_aleph0_of_finiteType

theorem artin_galois_exists_of_mvpoly_poly_lem_56 (D : Ideal (MvPolynomial ι k))
    (det_exists_lem_30 : RingHom.ker (aeval t : MvPolynomial ι k →ₐ[k] K) ≤ D)
    (hD : Algebra.trdeg k (MvPolynomial ι k ⧸ D) + 1 = Algebra.trdeg k K) :
    ∃ P ∈ D, aeval t P ≠ 0 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have h_eq_hyp_7178 : D = RingHom.ker (aeval t : MvPolynomial ι k →ₐ[k] K) :=
    le_antisymm (fun P hP => RingHom.mem_ker.mpr (coeff_ne_zero_of_val_lem P hP)) det_exists_lem_30
  rw [h_eq_hyp_7178, ← mvpoly_poly_eq_lem_540, artin_galois_eq_lem_2360 t] at hD
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (artin_galois_lt_lem_624 (k := k) t)
  rw [hn] at hD
  norm_cast at hD
  omega

theorem artin_galois_eq_of_mvpoly_poly_lem_84 {σ Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (s : σ → K) (hs : ∀ P : MvPolynomial σ k, P ≠ 0 → w (aeval s P) = 1) (z : K) (h_step_hyp_21172 : z ≠ 0)
    (hz : w z < 1)
    (halg : ∀ i, IsIntegral (adjoin k (Set.range fun o : Option σ => Option.elim o z s)) (t i)) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ a : K, a ≠ 0 → ∃ m : ℤ, w a ^ Q = w z ^ m := by
  classical
  have hwz : w z ≠ 0 := by simpa using h_step_hyp_21172
  have hE : ∀ c : adjoin k (Set.range fun o : Option σ => Option.elim o z s), c ≠ 0 →
      ∃ m : ℤ, w (algebraMap _ K c) ^ 1 = w z ^ m := by
    intro c hc
    obtain ⟨m, hm⟩ := artin_galois_eq_of_mvpoly_poly_lem_348 w s hs z h_step_hyp_21172 hz c c.2 (by simpa using hc)
    exact ⟨m, by simpa using hm⟩
  let E := adjoin k (Set.range fun o : Option σ => Option.elim o z s)
  let L₁ := IntermediateField.adjoin E (Set.range t)
  have : FiniteDimensional E L₁ := IntermediateField.finiteDimensional_adjoin (fun x hx => by
    obtain ⟨i, rfl⟩ := hx; exact halg i)
  have : Module.Free E L₁ := Module.Free.of_divisionRing _ _
  have h1 : ∀ a ∈ adjoin k (Set.range t), a ≠ 0 →
      ∃ m : ℤ, w a ^ ((Module.finrank E L₁).factorial * 1) = w z ^ m := by
    intro a ha ha0
    have hle : adjoin k (Set.range t) ≤ L₁.restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      exact fun x hx => IntermediateField.subset_adjoin E _ hx
    have h_lt_hyp_154 : a ∈ L₁ := hle ha
    let x : L₁ := ⟨a, h_lt_hyp_154⟩
    have h_step_hyp_19872 : IsIntegral E x := IsIntegral.of_finite E x
    refine artin_galois_eq_of_poly_nat_deg_lem_2 w (w z) hwz 1 (Module.finrank E L₁) hE (minpoly E x)
      (minpoly.ne_zero h_step_hyp_19872) (minpoly.natDegree_le x) a ha0 ?_
    have h2 : Polynomial.aeval (algebraMap L₁ K x) (minpoly E x) = 0 := by
      rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
    exact h2
  have h_step_hyp_40588 : ∀ c : adjoin k (Set.range t), c ≠ 0 →
      ∃ m : ℤ, w (algebraMap _ K c) ^ ((Module.finrank E L₁).factorial * 1) = w z ^ m :=
    fun c hc => h1 c c.2 (by simpa using hc)
  refine ⟨(Module.finrank (adjoin k (Set.range t)) K).factorial *
    ((Module.finrank E L₁).factorial * 1), by positivity, fun a ha => ?_⟩
  have hint : IsIntegral (adjoin k (Set.range t)) a := IsIntegral.of_finite _ a
  exact artin_galois_eq_of_poly_nat_deg_lem_2 w (w z) hwz _ _ h_step_hyp_40588 (minpoly _ a) (minpoly.ne_zero hint)
    (minpoly.natDegree_le a) a ha (minpoly.aeval _ a)

theorem artin_galois_eq_of_mvpoly_poly_lem_384 (O : ValuationSubring K) (D : Ideal (MvPolynomial ι k)) (h : IsMvpolyPolyPropPred34 O t D)
    (hD : Algebra.trdeg k (MvPolynomial ι k ⧸ D) + 1 = Algebra.trdeg k K) : ∃ v : Place k K, valDef_28 v = O ∧ IsArtinGaloisMemPred50 t v := by
  classical
  obtain ⟨hO, ht, h_step_hyp_3686⟩ := h
  have hmem : ∀ P, aeval t P ∈ O := artin_galois_mem_of_mvpoly_poly_lem_122 O hO t ht
  have hle : ∀ P, O.valuation (aeval t P) ≤ 1 := fun P => (O.valuation_le_one_iff _).2 (hmem P)
  have hprime : D.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one, h_step_hyp_3686]; simp
    · intro P Q hPQ
      rw [h_step_hyp_3686, map_mul, map_mul] at hPQ
      rw [h_step_hyp_3686, h_step_hyp_3686]
      by_contra hc
      push Not at hc
      have h1 : O.valuation (aeval t P) = 1 := le_antisymm (hle P) hc.1
      have h2 : O.valuation (aeval t Q) = 1 := le_antisymm (hle Q) hc.2
      rw [h1, h2, one_mul] at hPQ
      exact lt_irrefl _ hPQ
  obtain ⟨J, h_mem_hyp_1720, matrix_eq_zero_lem_168⟩ := mvpoly_poly_eq_zero_lem_112 D hprime
  let s : J → K := fun j => t j
  have hs : ∀ P : MvPolynomial J k, P ≠ 0 → O.valuation (aeval s P) = 1 := by
    intro P hP
    have e : aeval s P = aeval t (rename Subtype.val P) := by
      rw [MvPolynomial.aeval_rename]; rfl
    rw [e]
    refine le_antisymm (hle _) ?_
    by_contra hc
    push Not at hc
    exact hP (matrix_eq_zero_lem_168 P ((h_step_hyp_3686 _).2 hc))
  have det_exists_lem_30 : RingHom.ker (aeval t : MvPolynomial ι k →ₐ[k] K) ≤ D := by
    intro P hP
    rw [RingHom.mem_ker] at hP
    rw [h_step_hyp_3686]; simp [hP]
  obtain ⟨P₀, h_step_hyp_50850, hP₀⟩ := artin_galois_exists_of_mvpoly_poly_lem_56 t D det_exists_lem_30 hD
  have hz : O.valuation (aeval t P₀) < 1 := (h_step_hyp_3686 P₀).1 h_step_hyp_50850
  have hind := artin_galois_eq_of_mvpoly_poly_lem_232 O.valuation s hs (aeval t P₀) hP₀ hz
  have hbasis : IsTranscendenceBasis k (fun o : Option J => Option.elim o (aeval t P₀) s) := by
    refine hind.isTranscendenceBasis_of_trdeg_le_of_finite ?_
    rw [← hD, h_mem_hyp_1720, Cardinal.mk_option]
  have halg : ∀ i, IsIntegral (adjoin k (Set.range fun o : Option J => Option.elim o (aeval t P₀) s))
      (t i) := by
    have := hbasis.isAlgebraic_field
    intro i
    exact (Algebra.IsAlgebraic.isAlgebraic (t i)).isIntegral
  obtain ⟨Q, hQ, zmodDef_48⟩ := artin_galois_eq_of_mvpoly_poly_lem_84 t O.valuation s hs (aeval t P₀) hP₀ hz halg
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := artin_galois_eq_of_val_lem_10 O hO (aeval t P₀) hP₀ hz Q hQ zmodDef_48
  refine ⟨v, core_arithmetic_eq_lem_15176, ?_, ?_⟩
  · intro i
    rw [Place.artin_galois_iff_lem_30]
    have : t i ∈ valDef_28 v := core_arithmetic_eq_lem_15176 ▸ ht i
    exact (Valuation.mem_valuationSubring_iff _ _).1 this
  · have hc : IsMvpolyPolyPropPred34 (valDef_28 v) t D := core_arithmetic_eq_lem_15176 ▸ ⟨hO, ht, h_step_hyp_3686⟩
    rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_540, mvpoly_poly_eq_lem_1364 t v D hc, hD]
theorem artin_galois_le_of_poly_coeff_lem (u : Place k K) (p : Polynomial K) (hp : p.Monic)
    (hc : ∀ i, u.val (p.coeff i) ≤ 1) {x : K} (hx : p.eval x = 0) : u.val x ≤ 1 := by
  by_contra h
  push Not at h
  have hx0 : u.val x ≠ 0 := (lt_trans zero_lt_one h).ne'
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hx
  have hlt : u.val (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < u.val (x ^ p.natDegree) := by
    apply Valuation.map_sum_lt _ (by simpa using pow_ne_zero _ hx0)
    intro i hi
    rw [map_mul, map_pow, map_pow]
    calc u.val (p.coeff i) * u.val x ^ i ≤ 1 * u.val x ^ i := mul_le_mul' (hc i) le_rfl
      _ = u.val x ^ i := one_mul _
      _ < u.val x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have := Valuation.map_add_eq_of_lt_left u.val hlt
  rw [add_comm, hx, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this.symm

theorem artin_galois_le_lem_980 (u : Place k K) (ht : ∀ i, u.ArtinGaloisNs3068 (t i) 0) {a : K}
    (ha : a ∈ Algebra.adjoin k (Set.range t)) : u.val a ≤ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact u.artin_galois_iff_lem_30.1 (ht i)
  | algebraMap c => exact u.artin_galois_iff_lem_30.1 (u.artin_galois_eq_lem_1500 c)
  | add x y _ _ hx hy => exact u.val.map_add_le hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy

theorem artin_galois_le_lem_970 (u : Place k K) (ht : ∀ i, u.ArtinGaloisNs3068 (t i) 0) {a : K}
    (ha : IsIntegral (Algebra.adjoin k (Set.range t)) a) : u.val a ≤ 1 := by
  obtain ⟨p, hp, hpa⟩ := ha
  refine artin_galois_le_of_poly_coeff_lem u (p.map (algebraMap _ K)) (hp.map _) (fun i => ?_) (by rwa [Polynomial.eval_map])
  rw [Polynomial.coeff_map]
  exact artin_galois_le_lem_980 t u ht (p.coeff i).2

theorem artin_galois_ne_zero_lem_442 (u : Place k K) (ht : ∀ i, u.ArtinGaloisNs3068 (t i) 0) :
    ∃ c : K, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k (Set.range t)) c ∧ u.val c < 1 := by
  by_contra H
  push Not at H
  have hA : ∀ a ∈ Algebra.adjoin k (Set.range t), a ≠ 0 → u.val a = 1 := fun a ha ha0 =>
    le_antisymm (artin_galois_le_lem_980 t u ht ha)
      (H a ha0 (by simpa using isIntegral_algebraMap (R := Algebra.adjoin k (Set.range t)) (A := K) (x := ⟨a, ha⟩)))
  have hF : ∀ x ∈ adjoin k (Set.range t), u.val x ≤ 1 := by
    intro x hx
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hx
    by_cases hr0 : r = 0
    · simp [hr0]
    by_cases hs0 : s = 0
    · simp [hs0]
    rw [map_div₀, hA r hr hr0, hA s hs hs0, div_one]
  have hint : IsIntegral (adjoin k (Set.range t)) u.deriv_norm_eventually_lem⁻¹ := IsIntegral.of_finite _ _
  obtain ⟨p, hp, hpa⟩ := hint
  have hle := artin_galois_le_of_poly_coeff_lem u (p.map (algebraMap _ K)) (hp.map _) (fun i => by
    rw [Polynomial.coeff_map]; exact hF _ (p.coeff i).2) (x := u.deriv_norm_eventually_lem⁻¹) (by rwa [Polynomial.eval_map])
  rw [map_inv₀, u.artin_galois_ne_zero_lem_228] at hle
  have h1 : 1 < (WithZero.exp (-1 : ℤ))⁻¹ := by
    rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  exact absurd hle (not_le.2 h1)

theorem artin_galois_iff_lem_174 (u : Place k K) {y : K} (hy : y ≠ 0) : u.val y < 1 ↔ 0 < u.nat_deg_exists_lem y := by
  rw [u.matrix_linear_eq_lem_226 hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem artin_galois_iff_lem_234 (u : Place k K) {y : K} (hy : y ≠ 0) : 1 < u.val y ↔ u.nat_deg_exists_lem y < 0 := by
  rw [u.matrix_linear_eq_lem_226 hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem artin_galois_iff_lem_50 (u : Place k K) {y : K} (hy : y ≠ 0) : u.val y ≤ 1 ↔ 0 ≤ u.nat_deg_exists_lem y := by
  rw [u.matrix_linear_eq_lem_226 hy, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem artin_galois_ne_zero_lem_260 (u : Place k K) {a b : K} (ha : a ≠ 0)
    (h : b = 0 ∨ u.nat_deg_exists_lem a < u.nat_deg_exists_lem b) : a + b ≠ 0 ∧ u.nat_deg_exists_lem (a + b) = u.nat_deg_exists_lem a := by
  have hlt : u.val b < u.val a := by
    by_cases hb : b = 0
    · rw [hb, map_zero]
      exact (zero_lt_iff).2 (by simpa using ha)
    · rcases h with h | h
      · exact absurd h hb
      · rw [u.matrix_linear_eq_lem_226 ha, u.matrix_linear_eq_lem_226 hb, WithZero.exp_lt_exp]; omega
  have core_arithmetic_eq_lem_15176 : u.val (a + b) = u.val a := Valuation.map_add_eq_of_lt_left _ hlt
  refine ⟨fun e => ?_, ?_⟩
  · rw [e, map_zero] at core_arithmetic_eq_lem_15176
    exact ha (by simpa using core_arithmetic_eq_lem_15176.symm)
  · simp only [Place.nat_deg_exists_lem, core_arithmetic_eq_lem_15176]

theorem artin_galois_ne_zero_lem_188 (u w : Place k K) (h : u ≠ w) : ∃ a : K, u.val a ≤ 1 ∧ 1 < w.val a := by
  by_contra hc
  push Not at hc
  apply h
  have key : ∀ e : K, e ≠ 0 → 0 ≤ u.nat_deg_exists_lem e → 0 ≤ w.nat_deg_exists_lem e := fun e he h0 =>
    (artin_galois_iff_lem_50 w he).1 (hc e ((artin_galois_iff_lem_50 u he).2 h0))
  have unit : ∀ e : K, e ≠ 0 → u.nat_deg_exists_lem e = 0 → w.nat_deg_exists_lem e = 0 := by
    intro e he h0
    have h1 := key e he (by omega)
    have h2 := key e⁻¹ (inv_ne_zero he) (by rw [Place.artin_galois_eq_lem_9850]; omega)
    rw [Place.artin_galois_eq_lem_9850] at h2
    omega
  set π := u.deriv_norm_eventually_lem with hπ
  have nat_deg_lt_fld_2 : π ≠ 0 := u.artin_galois_ne_zero_lem_320
  have h_step_hyp_15080 : u.nat_deg_exists_lem π = 1 := u.artin_galois_eq_zero_lem_734
  have lin : ∀ a : K, a ≠ 0 → w.nat_deg_exists_lem a = u.nat_deg_exists_lem a * w.nat_deg_exists_lem π := by
    intro a ha
    have hp : π ^ (-(u.nat_deg_exists_lem a)) ≠ 0 := zpow_ne_zero _ nat_deg_lt_fld_2
    have he : a * π ^ (-(u.nat_deg_exists_lem a)) ≠ 0 := mul_ne_zero ha hp
    have hu : u.nat_deg_exists_lem (a * π ^ (-(u.nat_deg_exists_lem a))) = 0 := by
      rw [u.artin_galois_ne_zero_lem_4 ha hp, Place.artin_galois_eq_zero_lem_668, h_step_hyp_15080]; ring
    have hw := unit _ he hu
    rw [w.artin_galois_ne_zero_lem_4 ha hp, Place.artin_galois_eq_zero_lem_668] at hw
    linarith
  have hm : 0 ≤ w.nat_deg_exists_lem π := key π nat_deg_lt_fld_2 (by omega)
  have hρ := lin w.deriv_norm_eventually_lem w.artin_galois_ne_zero_lem_320
  rw [Place.artin_galois_eq_zero_lem_734] at hρ
  have m1 : w.nat_deg_exists_lem π = 1 := Int.eq_one_of_dvd_one hm (Dvd.intro_left _ hρ.symm)
  apply Place.ext
  apply Valuation.ext
  intro a
  by_cases ha : a = 0
  · simp [ha]
  · rw [u.matrix_linear_eq_lem_226 ha, w.matrix_linear_eq_lem_226 ha, lin a ha, m1, mul_one]

theorem artin_galois_ne_zero_lem_276 (v u : Place k K) (h : v ≠ u) :
    ∃ z : K, z ≠ 0 ∧ v.nat_deg_exists_lem z < 0 ∧ 0 < u.nat_deg_exists_lem z := by
  obtain ⟨a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := artin_galois_ne_zero_lem_188 u v (Ne.symm h)
  obtain ⟨b, hb1, hb2⟩ := artin_galois_ne_zero_lem_188 v u h
  have ha0 : a ≠ 0 := by rintro rfl; simp at matrix_linear_eq_lem_2406
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; simp at hb2
  refine ⟨a / b, div_ne_zero ha0 polynomial_rings_eq_lem_496, ?_, ?_⟩
  · rw [v.sum_prod_ne_zero_lem_10 ha0 polynomial_rings_eq_lem_496]
    have := (artin_galois_iff_lem_234 v ha0).1 matrix_linear_eq_lem_2406
    have := (artin_galois_iff_lem_50 v polynomial_rings_eq_lem_496).1 hb1
    omega
  · rw [u.sum_prod_ne_zero_lem_10 ha0 polynomial_rings_eq_lem_496]
    have := (artin_galois_iff_lem_50 u ha0).1 polynomial_rings_lt_lem_106
    have := (artin_galois_iff_lem_234 u polynomial_rings_eq_lem_496).1 hb2
    omega

theorem artin_galois_ne_zero_lem_576 (v : Place k K) (s : Finset (Place k K)) (hs : v ∉ s) :
    ∃ y : K, y ≠ 0 ∧ v.nat_deg_exists_lem y < 0 ∧ ∀ u ∈ s, 0 < u.nat_deg_exists_lem y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v.deriv_norm_eventually_lem⁻¹, inv_ne_zero v.artin_galois_ne_zero_lem_320, by simp, by simp⟩
  | insert u' s hu' ih =>
    have hvu : v ≠ u' := fun e => hs (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨y, hy0, hyv, core_arithmetic_eq_lem_9086⟩ := ih (fun e => hs (Finset.mem_insert_of_mem e))
    obtain ⟨z, h_step_hyp_21172, witt_subspace_prop_lem_538, hzu⟩ := artin_galois_ne_zero_lem_276 v u' hvu
    obtain ⟨m, hm1, h_norm_le_hyp_160⟩ : ∃ m : ℕ, 1 ≤ m ∧ ∀ u ∈ s, 0 < (m : ℤ) * u.nat_deg_exists_lem y + u.nat_deg_exists_lem z := by
      refine ⟨s.sup (fun u => (u.nat_deg_exists_lem z).natAbs) + 1, by omega, ?_⟩
      intro u hu
      have h1 : (u.nat_deg_exists_lem z).natAbs ≤ s.sup (fun u => (u.nat_deg_exists_lem z).natAbs) :=
        Finset.le_sup (f := fun u => (u.nat_deg_exists_lem z).natAbs) hu
      have h2 := core_arithmetic_eq_lem_9086 u hu
      have h4 : -(u.nat_deg_exists_lem z) ≤ ((u.nat_deg_exists_lem z).natAbs : ℤ) := by omega
      have h5 : ((s.sup (fun u => (u.nat_deg_exists_lem z).natAbs) : ℕ) : ℤ) ≥ ((u.nat_deg_exists_lem z).natAbs : ℤ) := by exact_mod_cast h1
      push_cast
      nlinarith
    have h_mem_hyp_2608 : y ^ m ≠ 0 := pow_ne_zero _ hy0
    by_cases hA : 0 ≤ u'.nat_deg_exists_lem y
    · refine ⟨y ^ m * z, mul_ne_zero h_mem_hyp_2608 h_step_hyp_21172, ?_, ?_⟩
      · rw [v.artin_galois_ne_zero_lem_4 h_mem_hyp_2608 h_step_hyp_21172, Place.artin_galois_eq_lem_18]
        nlinarith
      · intro u hu
        rw [u.artin_galois_ne_zero_lem_4 h_mem_hyp_2608 h_step_hyp_21172, Place.artin_galois_eq_lem_18]
        rcases Finset.mem_insert.1 hu with rfl | hu
        · nlinarith
        · exact h_norm_le_hyp_160 u hu
    · push Not at hA
      have hv1 := artin_galois_ne_zero_lem_260 v (a := y ^ m) (b := 1) h_mem_hyp_2608
        (Or.inr (by rw [Place.artin_galois_eq_lem_18, Place.artin_galois_eq_zero_lem_10]; nlinarith))
      have hu1 := artin_galois_ne_zero_lem_260 u' (a := y ^ m) (b := 1) h_mem_hyp_2608
        (Or.inr (by rw [Place.artin_galois_eq_lem_18, Place.artin_galois_eq_zero_lem_10]; nlinarith))
      have hw0 : 1 + y ^ m ≠ 0 := by rw [add_comm]; exact hv1.1
      have h_lt_hyp_340 : z * y ^ m ≠ 0 := mul_ne_zero h_step_hyp_21172 h_mem_hyp_2608
      refine ⟨z * y ^ m / (1 + y ^ m), div_ne_zero h_lt_hyp_340 hw0, ?_, ?_⟩
      · rw [v.sum_prod_ne_zero_lem_10 h_lt_hyp_340 hw0, v.artin_galois_ne_zero_lem_4 h_step_hyp_21172 h_mem_hyp_2608, add_comm (1 : K), hv1.2]
        omega
      · intro u hu
        rw [u.sum_prod_ne_zero_lem_10 h_lt_hyp_340 hw0, u.artin_galois_ne_zero_lem_4 h_step_hyp_21172 h_mem_hyp_2608]
        rcases Finset.mem_insert.1 hu with rfl | hu
        · rw [add_comm (1 : K), hu1.2]
          omega
        · have hs1 := artin_galois_ne_zero_lem_260 u (a := (1 : K)) (b := y ^ m) one_ne_zero
            (Or.inr (by rw [Place.artin_galois_eq_lem_18, Place.artin_galois_eq_zero_lem_10]; have := core_arithmetic_eq_lem_9086 u hu; nlinarith))
          rw [hs1.2, Place.artin_galois_eq_zero_lem_10, Place.artin_galois_eq_lem_18]
          have := h_norm_le_hyp_160 u hu
          omega

theorem artin_galois_lt_lem_420 (v : Place k K) (s : Finset (Place k K)) (hs : v ∉ s) :
    ∃ y : K, 1 < v.val y ∧ ∀ u ∈ s, u.val y < 1 := by
  obtain ⟨y, hy0, core_arithmetic_eq_lem_15176, hu⟩ := artin_galois_ne_zero_lem_576 v s hs
  exact ⟨y, (artin_galois_iff_lem_234 v hy0).2 core_arithmetic_eq_lem_15176, fun u h => (artin_galois_iff_lem_174 u hy0).2 (hu u h)⟩

theorem artin_galois_eq_lem_9154 (u : Place k K) {a : K} (h : a ∈ valDef_28 u) :
    zmodZmodDef u a = IsLocalRing.residue (valDef_28 u) ⟨a, h⟩ := by
  simp [zmodZmodDef, h]

theorem artin_galois_eq_lem_1172 (u : Place k K) {a b : K} (ha : a ∈ valDef_28 u) (hb : b ∈ valDef_28 u) :
    zmodZmodDef u (a + b) = zmodZmodDef u a + zmodZmodDef u b := by
  rw [artin_galois_eq_lem_9154 u ha, artin_galois_eq_lem_9154 u hb,
    artin_galois_eq_lem_9154 u (add_mem ha hb), ← map_add]
  rfl

theorem artin_galois_eq_lem_1190 (u : Place k K) {a b : K} (ha : a ∈ valDef_28 u) (hb : b ∈ valDef_28 u) :
    zmodZmodDef u (a * b) = zmodZmodDef u a * zmodZmodDef u b := by
  rw [artin_galois_eq_lem_9154 u ha, artin_galois_eq_lem_9154 u hb,
    artin_galois_eq_lem_9154 u (mul_mem ha hb), ← map_mul]
  rfl

theorem mvpoly_poly_mem_lem_256 (u : Place k K) (ht : ∀ i, u.ArtinGaloisNs3068 (t i) 0) (P : MvPolynomial ι k) :
    MvPolynomial.aeval t P ∈ valDef_28 u :=
  (u.artin_galois_iff_lem_30).1 (Place.ArtinGaloisNs3068.aeval ht P)

theorem mvpoly_poly_eq_lem_1568 (u : Place k K) (ht : ∀ i, u.ArtinGaloisNs3068 (t i) 0) (P : MvPolynomial ι k) :
    MvPolynomial.aeval (fun i => zmodZmodDef u (t i)) P = zmodZmodDef u (MvPolynomial.aeval t P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, artin_galois_eq_lem_9154 u (artin_galois_mem_lem_718 u a)]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, artin_galois_eq_lem_1172 u (mvpoly_poly_mem_lem_256 t u ht p)
      (mvpoly_poly_mem_lem_256 t u ht q)]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      artin_galois_eq_lem_1190 u (mvpoly_poly_mem_lem_256 t u ht p) ((u.artin_galois_iff_lem_30).1 (ht i))]

theorem mvpoly_poly_mem_lem_132 (u : Place k K) (ht : ∀ i, u.ArtinGaloisNs3068 (t i) 0) (P : MvPolynomial ι k) :
    P ∈ RingHom.ker (MvPolynomial.aeval (R := k) fun i => zmodZmodDef u (t i)) ↔ u.val (MvPolynomial.aeval t P) < 1 := by
  rw [RingHom.mem_ker, mvpoly_poly_eq_lem_1568 t u ht P,
    artin_galois_eq_lem_9154 u (mvpoly_poly_mem_lem_256 t u ht P),
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    (Valuation.isEquiv_valuation_valuationSubring u.val).lt_one_iff_lt_one]

open IntermediateField.algebraAdjoinAdjoin in
theorem mvpoly_poly_prop_lem_126 {M : Type} [Field M] [Algebra k M] (y : ι → M) :
    Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (MvPolynomial.aeval (R := k) y)) = mvpoly_poly_eq_lem_4 k (Set.range y) := by
  rw [(Ideal.quotientKerEquivRange (MvPolynomial.aeval (R := k) y)).trdeg_eq, MvPolynomial.aeval_range, mvpoly_poly_eq_lem_4,
    ← trdeg_add_eq (A := ↥(adjoin k (Set.range y))) k (Algebra.adjoin k (Set.range y)),
    trdeg_eq_zero (R := ↥(Algebra.adjoin k (Set.range y))) (A := ↥(adjoin k (Set.range y))), add_zero]

theorem ideal_prime_iff_lem_2 (v : Place k K) (ht : ∀ i, v.ArtinGaloisNs3068 (t i) 0) :
    ∃ P : Ideal (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring, P.IsPrime ∧
      ∀ b, b ∈ P ↔ v.val (b : K) < 1 := by
  have hle : ∀ b : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring, v.val (b : K) ≤ 1 :=
    fun b => artin_galois_le_lem_970 t v ht b.2
  let P : Ideal (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring :=
    { carrier := {b | v.val (b : K) < 1}
      add_mem' := fun {a b} ha hb => by
        show v.val ((a : K) + (b : K)) < 1
        exact v.val.map_add_lt ha hb
      zero_mem' := by
        show v.val (0 : K) < 1
        simp
      smul_mem' := fun c b hb => by
        show v.val ((c : K) * (b : K)) < 1
        rw [map_mul]
        calc v.val (c : K) * v.val (b : K) ≤ 1 * v.val (b : K) := by gcongr; exact hle c
          _ < 1 := by rw [one_mul]; exact hb }
  refine ⟨P, ⟨?_, ?_⟩, fun b => Iff.rfl⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    show ¬ v.val ((1 : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) : K) < 1
    simp
  · intro a b hab
    by_contra hcon
    push Not at hcon
    have ha : ¬ v.val (a : K) < 1 := hcon.1
    have hb : ¬ v.val (b : K) < 1 := hcon.2
    have polynomial_rings_lt_lem_106 : v.val (a : K) = 1 := le_antisymm (hle a) (not_lt.mp ha)
    have hb1 : v.val (b : K) = 1 := le_antisymm (hle b) (not_lt.mp hb)
    have : v.val ((a : K) * (b : K)) < 1 := hab
    rw [map_mul, polynomial_rings_lt_lem_106, hb1, one_mul] at this
    exact lt_irrefl _ this

theorem val_iff_lem_174 (v : Place k K) (ht : ∀ i, v.ArtinGaloisNs3068 (t i) 0) : ∃ R : LocalSubring K,
    IsIntegrallyClosedIn R.toSubring K ∧
    (∀ x ∈ R.toSubring, ∃ b s : K, IsIntegral (Algebra.adjoin k (Set.range t)) b ∧
        IsIntegral (Algebra.adjoin k (Set.range t)) s ∧ v.val s = 1 ∧ x * s = b) ∧
    (∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → b ∈ R.toSubring) ∧
    (∀ V : ValuationSubring K, R ≤ V.toLocalSubring → ∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b →
        (V.valuation b < 1 ↔ v.val b < 1)) := by
  obtain ⟨P, hP, h_step_hyp_1450⟩ := ideal_prime_iff_lem_2 t v ht
  have hle : ∀ b : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring, v.val (b : K) ≤ 1 :=
    fun b => artin_galois_le_lem_970 t v ht b.2
  refine ⟨LocalSubring.ofPrime _ P, ?_, ?_, ?_, ?_⟩
  · rw [Subring.isIntegrallyClosedIn_iff]
    intro x hx
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization P.primeCompl x hx
    have h_abs_le_hyp_60 : m • x ∈ (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring :=
      Subring.isIntegrallyClosedIn_iff.mp inferInstance hm
    have hm0 : ((m : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) : K) ≠ 0 := by
      intro h0
      exact m.2 ((h_step_hyp_1450 _).2 (by rw [h0]; simp))
    obtain ⟨z, hz⟩ : ∃ z : (LocalSubring.ofPrime _ P).toSubring, (z : K) * (m : K) = m • x := by
      refine ⟨IsLocalization.mk' (LocalSubring.ofPrime _ P).toSubring
        (⟨m • x, h_abs_le_hyp_60⟩ : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) m, ?_⟩
      have key := IsLocalization.mk'_spec (LocalSubring.ofPrime _ P).toSubring
        (⟨m • x, h_abs_le_hyp_60⟩ : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) m
      exact congrArg (fun z : (LocalSubring.ofPrime _ P).toSubring => (z : K)) key
    rw [Submonoid.smul_def, Algebra.smul_def] at hz
    have matrix_linear_eq_lem_9940 : algebraMap (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring K (m : _) = (m : K) := rfl
    rw [matrix_linear_eq_lem_9940, mul_comm (m : K) x] at hz
    have hxz : x = (z : K) := (mul_right_cancel₀ hm0 hz).symm
    rw [hxz]
    exact z.2
  · intro x hx
    obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.mk'_surjective P.primeCompl
      (⟨x, hx⟩ : (LocalSubring.ofPrime _ P).toSubring)
    have e' : IsLocalization.mk' (LocalSubring.ofPrime _ P).toSubring b s = ⟨x, hx⟩ := e
    have key := IsLocalization.mk'_spec (LocalSubring.ofPrime _ P).toSubring b s
    rw [e'] at key
    have artin_galois_eq_lem_4406 := congrArg (fun z : (LocalSubring.ofPrime _ P).toSubring => (z : K)) key
    simp only [Subring.coe_mul] at artin_galois_eq_lem_4406
    refine ⟨(b : K), ((s : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) : K),
      b.2, (s : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring).2, ?_, artin_galois_eq_lem_4406⟩
    have hs : ¬ v.val ((s : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) : K) < 1 := by
      rw [← h_step_hyp_1450]; exact s.2
    exact le_antisymm (hle _) (not_lt.mp hs)
  · intro b hb
    exact LocalSubring.le_ofPrime _ P hb
  · rintro V ⟨h, hloc⟩ b hb
    have h_step_hyp_29220 : b ∈ (LocalSubring.ofPrime _ P).toSubring := LocalSubring.le_ofPrime _ P hb
    have h_step_hyp_40382 : b ∈ V := h h_step_hyp_29220
    have h1 : V.valuation b < 1 ↔ ¬ IsUnit (⟨b, h_step_hyp_40382⟩ : V) := by
      rw [ValuationSubring.valuation_eq_one_iff]
      constructor
      · intro hl he; rw [he] at hl; exact lt_irrefl _ hl
      · intro coeff_ne_zero_of_val_lem; exact lt_of_le_of_ne (V.valuation_le_one ⟨b, h_step_hyp_40382⟩) coeff_ne_zero_of_val_lem
    have h2 : IsUnit (⟨b, h_step_hyp_40382⟩ : V) ↔ IsUnit (⟨b, h_step_hyp_29220⟩ : (LocalSubring.ofPrime _ P).toSubring) := by
      constructor
      · intro hu
        exact hloc.map_nonunit _ hu
      · intro hu
        exact hu.map (Subring.inclusion h)
    have h3 : IsUnit (⟨b, h_step_hyp_29220⟩ : (LocalSubring.ofPrime _ P).toSubring) ↔
        (⟨b, hb⟩ : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) ∈ P.primeCompl :=
      IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime _ P).toSubring P ⟨b, hb⟩
    rw [h1, h2, h3]
    show ¬ (_ ∉ P) ↔ _
    rw [not_not, h_step_hyp_1450]

theorem artin_galois_iff_of_val_lem (v : Place k K) (core_arithmetic_eq_lem_15176 : IsArtinGaloisMemPred50 t v) (V : ValuationSubring K)
    (hB : ∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → b ∈ V)
    (hc : ∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → (V.valuation b < 1 ↔ v.val b < 1)) :
    ∃ w : Place k K, valDef_28 w = V ∧ IsArtinGaloisMemPred50 t w ∧
      ∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → (w.val b < 1 ↔ v.val b < 1) := by
  have hA : ∀ a ∈ Algebra.adjoin k (Set.range t), IsIntegral (Algebra.adjoin k (Set.range t)) a :=
    fun a ha => isIntegral_algebraMap (R := Algebra.adjoin k (Set.range t)) (A := K) (x := ⟨a, ha⟩)
  have hP : ∀ P : MvPolynomial ι k, MvPolynomial.aeval t P ∈ Algebra.adjoin k (Set.range t) := by
    intro P
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have h_mem_hyp_3636 : IsMvpolyPolyPropPred34 V t (RingHom.ker (MvPolynomial.aeval (R := k) fun i => zmodZmodDef v (t i))) := by
    refine ⟨fun c => hB _ (hA _ (Subalgebra.algebraMap_mem _ c)),
      fun i => hB _ (hA _ (Algebra.subset_adjoin ⟨i, rfl⟩)), fun P => ?_⟩
    rw [mvpoly_poly_mem_lem_132 t v core_arithmetic_eq_lem_15176.1 P]
    exact (hc _ (hA _ (hP P))).symm
  have hD : Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (MvPolynomial.aeval (R := k) fun i => zmodZmodDef v (t i)))
      + 1 = Algebra.trdeg k K := by
    rw [mvpoly_poly_prop_lem_126]
    exact core_arithmetic_eq_lem_15176.2
  obtain ⟨w, hw, h_step_hyp_18508⟩ := artin_galois_eq_of_mvpoly_poly_lem_384 t V _ h_mem_hyp_3636 hD
  refine ⟨w, hw, h_step_hyp_18508, fun b hb => ?_⟩
  rw [← hc b hb, ← hw]
  have he := Valuation.isEquiv_valuation_valuationSubring w.val
  have := he.lt_iff_lt (x := b) (y := 1)
  simpa using this

theorem artin_galois_exists_lem_176 {v : Place k K} (core_arithmetic_eq_lem_15176 : IsArtinGaloisMemPred50 t v) {g : K} (hg : v.ArtinGaloisNs3068 g 0) : ∃ s, v.val s = 1 ∧
    IsIntegral (Algebra.adjoin k (Set.range t)) s ∧ IsIntegral (Algebra.adjoin k (Set.range t)) (s * g) := by
  classical
  obtain ⟨R, h_step_hyp_54978, h_step_hyp_43842, h_le_hyp_8554, h_step_hyp_31642⟩ := val_iff_lem_174 t v core_arithmetic_eq_lem_15176.1
  have := h_step_hyp_54978
  have key : ∀ x : K, x ∉ R.toSubring → ∃ w : Place k K, IsArtinGaloisMemPred50 t w ∧
      (∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → (w.val b < 1 ↔ v.val b < 1)) ∧ 1 < w.val x := by
    intro x hx
    obtain ⟨V, h_step_hyp_47260, hxV⟩ := LocalSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
    obtain ⟨w, hwV, hw, hwc⟩ := artin_galois_iff_of_val_lem t v core_arithmetic_eq_lem_15176 V (fun b hb => h_step_hyp_47260.1 (h_le_hyp_8554 b hb)) (h_step_hyp_31642 V h_step_hyp_47260)
    refine ⟨w, hw, hwc, ?_⟩
    rw [← hwV] at hxV
    simpa [valDef_28, Valuation.mem_valuationSubring_iff] using hxV
  obtain ⟨c, hc0, h_step_hyp_49822, h_exp_le_hyp_16⟩ := artin_galois_ne_zero_lem_442 t v core_arithmetic_eq_lem_15176.1
  have hfin := abs_ne_zero_lem_288 (k := k) t hc0
  have h_step_hyp_44484 : ∀ w : Place k K, IsArtinGaloisMemPred50 t w →
      (∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → (w.val b < 1 ↔ v.val b < 1)) → w ∈ hfin.toFinset := by
    intro w hw hwc
    rw [Set.Finite.mem_toFinset]
    refine ⟨hw, fun h0 => ?_⟩
    have h1 : w.val c < 1 := (hwc c h_step_hyp_49822).2 h_exp_le_hyp_16
    rw [w.matrix_linear_eq_lem_226 hc0, h0] at h1
    simp at h1
  obtain ⟨y, hyv, core_arithmetic_eq_lem_9086⟩ := artin_galois_lt_lem_420 v (hfin.toFinset.erase v) (by simp)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyv
  have hvx : v.val (y / (1 + y)) = 1 := by
    have h : v.val (1 + y) = v.val y := Valuation.map_add_eq_of_lt_right _ (by simpa using hyv)
    rw [map_div₀, h, div_self (by simpa using hy0)]
  have h_step_hyp_61118 : ∀ u ∈ hfin.toFinset.erase v, u.val (y / (1 + y)) < 1 := by
    intro u hu
    have h : u.val (1 + y) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by simpa using core_arithmetic_eq_lem_9086 u hu)]
      simp
    rw [map_div₀, h, div_one]
    exact core_arithmetic_eq_lem_9086 u hu
  have hxR : y / (1 + y) ∈ R.toSubring := by
    by_contra hx
    obtain ⟨w, hw, hwc, hwx⟩ := key _ hx
    by_cases hwv : w = v
    · subst hwv
      rw [hvx] at hwx
      exact lt_irrefl _ hwx
    · exact lt_irrefl _ (hwx.trans (h_step_hyp_61118 w (Finset.mem_erase.2 ⟨hwv, h_step_hyp_44484 w hw hwc⟩)))
  obtain ⟨b, s, hb, hs, artin_galois_eq_lem_4258, hxs⟩ := h_step_hyp_43842 _ hxR
  have h_eq_hyp_9244 : g ∈ R.toSubring := by
    by_contra h_eq_hyp_9244
    obtain ⟨w, hw, hwc, h_step_hyp_20044⟩ := key g h_eq_hyp_9244
    have hwv : w ≠ v := by
      intro h
      rw [h] at h_step_hyp_20044
      exact absurd ((Place.artin_galois_iff_lem_30 v).1 hg) (not_le.2 h_step_hyp_20044)
    have hwx := h_step_hyp_61118 w (Finset.mem_erase.2 ⟨hwv, h_step_hyp_44484 w hw hwc⟩)
    have hws : w.val s ≤ 1 := artin_galois_le_lem_970 t w hw.1 hs
    have hwb : w.val b < 1 := by
      calc w.val b = w.val (y / (1 + y)) * w.val s := by rw [← hxs, map_mul]
        _ ≤ w.val (y / (1 + y)) := mul_le_of_le_one_right' hws
        _ < 1 := hwx
    have hvb := (hwc b hb).1 hwb
    rw [← hxs, map_mul, hvx, artin_galois_eq_lem_4258, one_mul] at hvb
    exact lt_irrefl _ hvb
  obtain ⟨b', s', hb', hs', h_step_hyp_40524, hgs⟩ := h_step_hyp_43842 g h_eq_hyp_9244
  exact ⟨s', h_step_hyp_40524, hs', by rw [mul_comm, hgs]; exact hb'⟩
theorem artin_galois_le_lem_2562 (w : Place k K) (ht : ∀ i, w.ArtinGaloisNs3068 (t i) 0) {x : K}
    (hx : IsIntegral (Algebra.adjoin k (Set.range t)) x) : w.val x ≤ 1 := by
  have hA : ∀ a : Algebra.adjoin k (Set.range t), w.val (algebraMap _ K a) ≤ 1 := by
    intro a
    obtain ⟨P, hP⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) t).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    have h1 := Place.ArtinGaloisNs3068.aeval ht P
    rw [Place.artin_galois_iff_lem_30] at h1
    show w.val (a : K) ≤ 1
    rw [← hP]; exact h1
  obtain ⟨f, hm, hf⟩ := hx
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by rw [Polynomial.Monic, Polynomial.leadingCoeff_C] at hm; exact hm
    simp [hc] at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
      one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun w.val at hf
  simp only [Valuation.map_neg, map_pow] at hf
  contrapose! hf
  refine ne_of_lt (w.val.map_sum_lt ?_ ?_)
  · simp [hn, (hf.trans' (zero_lt_one)).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro _ hi
    exact mul_lt_of_le_one_of_lt (hA _) <| pow_lt_pow_right₀ hf hi

theorem artin_galois_ne_zero_lem_372 (v w : Place k K) (H : ∀ g, v.val g ≤ 1 → w.val g ≤ 1) : v = w := by
  have H0 : ∀ g : K, g ≠ 0 → 0 ≤ v.nat_deg_exists_lem g → 0 ≤ w.nat_deg_exists_lem g := by
    intro g hg h0
    have h1 := H g (by rw [← v.artin_galois_iff_lem_30, v.artin_galois_iff_lem_16 hg]; exact h0)
    rwa [← w.artin_galois_iff_lem_30, w.artin_galois_iff_lem_16 hg] at h1
  have H1 : ∀ g : K, g ≠ 0 → 0 < v.nat_deg_exists_lem g → 0 < w.nat_deg_exists_lem g := by
    intro g hg hpos
    by_contra hc
    have hw0 : w.nat_deg_exists_lem g = 0 := by have := H0 g hg hpos.le; omega
    obtain ⟨h, hh⟩ : ∃ h : K, h = w.deriv_norm_eventually_lem⁻¹ := ⟨_, rfl⟩
    have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rw [hh]; exact inv_ne_zero w.artin_galois_ne_zero_lem_320
    have h_step_hyp_18508 : w.nat_deg_exists_lem h = -1 := by rw [hh, Place.artin_galois_eq_lem_9850, Place.artin_galois_eq_zero_lem_734]
    have h_step_hyp_46954 : v.nat_deg_exists_lem h < 0 := by
      by_contra hc'
      have := H0 h infPlaceFinPlaceDiscrDef (by omega)
      omega
    have hz := zpow_ne_zero (-v.nat_deg_exists_lem h) hg
    have e1 := v.artin_galois_ne_zero_lem_4 hz infPlaceFinPlaceDiscrDef
    have e2 := w.artin_galois_ne_zero_lem_4 hz infPlaceFinPlaceDiscrDef
    rw [Place.artin_galois_eq_zero_lem_668] at e1 e2
    have h2 := H0 _ (mul_ne_zero hz infPlaceFinPlaceDiscrDef) (by rw [e1]; nlinarith)
    rw [e2, hw0, h_step_hyp_18508] at h2
    omega
  have H2 : ∀ g : K, g ≠ 0 → v.nat_deg_exists_lem g = 0 → w.nat_deg_exists_lem g = 0 := by
    intro g hg h0
    have a1 := H0 g hg h0.ge
    have a2 := H0 g⁻¹ (inv_ne_zero hg) (by rw [Place.artin_galois_eq_lem_9850]; omega)
    rw [Place.artin_galois_eq_lem_9850] at a2
    omega
  have key : ∀ g : K, g ≠ 0 → w.nat_deg_exists_lem g = v.nat_deg_exists_lem g * w.nat_deg_exists_lem v.deriv_norm_eventually_lem := by
    intro g hg
    have hu := zpow_ne_zero (-v.nat_deg_exists_lem g) v.artin_galois_ne_zero_lem_320
    have e1 := v.artin_galois_ne_zero_lem_4 hg hu
    have e2 := w.artin_galois_ne_zero_lem_4 hg hu
    rw [Place.artin_galois_eq_zero_lem_668, Place.artin_galois_eq_zero_lem_734] at e1
    rw [Place.artin_galois_eq_zero_lem_668] at e2
    have h3 := H2 _ (mul_ne_zero hg hu) (by rw [e1]; ring)
    rw [e2] at h3
    linear_combination h3
  have ha : w.nat_deg_exists_lem v.deriv_norm_eventually_lem = 1 := by
    have hpos := H1 _ v.artin_galois_ne_zero_lem_320 (by simp)
    have h4 := key _ w.artin_galois_ne_zero_lem_320
    rw [Place.artin_galois_eq_zero_lem_734] at h4
    exact Int.eq_one_of_mul_eq_one_left hpos.le h4.symm
  have h_step_hyp_30152 : ∀ g, w.nat_deg_exists_lem g = v.nat_deg_exists_lem g := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    · rw [key g hg, ha, mul_one]
  apply Place.ext
  ext g
  by_cases hg : g = 0
  · simp [hg]
  · rw [v.matrix_linear_eq_lem_226 hg, w.matrix_linear_eq_lem_226 hg, h_step_hyp_30152]

theorem artin_galois_exists_lem_282 {v w : Place k K} (core_arithmetic_eq_lem_15176 : IsArtinGaloisMemPred50 t v) (hw : IsArtinGaloisMemPred50 t w) (h : v ≠ w) :
    ∃ s, IsIntegral (Algebra.adjoin k (Set.range t)) s ∧ v.val s = 1 ∧ w.val s < 1 := by
  have hn : ¬ ∀ g, v.val g ≤ 1 → w.val g ≤ 1 := fun H => h (artin_galois_ne_zero_lem_372 v w H)
  push Not at hn
  obtain ⟨g, h_step_hyp_11082, h_step_hyp_20044⟩ := hn
  obtain ⟨s, hs1, hsi, h_step_hyp_2384⟩ := artin_galois_exists_lem_176 t core_arithmetic_eq_lem_15176 (v.artin_galois_iff_lem_30.2 h_step_hyp_11082)
  refine ⟨s, hsi, hs1, ?_⟩
  have hle := artin_galois_le_lem_2562 t w hw.1 h_step_hyp_2384
  rw [map_mul] at hle
  by_contra hc
  push Not at hc
  have h5 : w.val g ≤ w.val s * w.val g := le_mul_of_one_le_left' hc
  exact absurd (h5.trans hle) (not_le.2 h_step_hyp_20044)
theorem artin_galois_prop_lem_522 (P A : Type) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [IsNoetherianRing P] [CommRing A] [Algebra P A] [Algebra A K] [Algebra P K] [IsScalarTower P A K]
    [Algebra.IsIntegral P A] [FaithfulSMul P K] [CharZero K]
    (hfin : letI := FractionRing.liftAlgebra P K; FiniteDimensional (FractionRing P) K) :
    ∃ Z : Finset K, ∀ g, IsIntegral A g ↔ g ∈ Submodule.span A (Z : Set K) := by
  let _ := FractionRing.liftAlgebra P K
  have : CharZero (FractionRing P) :=
    (algebraMap (FractionRing P) K).charZero
  have : Algebra.IsIntegral (FractionRing P) K := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable (FractionRing P) K := Algebra.IsSeparable.of_integral _ _
  have : Module.Finite P (integralClosure P K) :=
    IsIntegralClosure.finite P (FractionRing P) K (integralClosure P K)
  obtain ⟨MatrixLinearNs332, hZc⟩ := Module.Finite.fg_top (R := P) (M := integralClosure P K)
  classical
  refine ⟨MatrixLinearNs332.image Subtype.val, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · have h_step_hyp_13988 : IsIntegral P g := isIntegral_trans g hg
    have h1 : (⟨g, h_step_hyp_13988⟩ : integralClosure P K) ∈ Submodule.span P (MatrixLinearNs332 : Set _) := by
      rw [hZc]; exact Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := (integralClosure P K).val.toLinearMap) h1
    rw [Submodule.map_span] at h2
    have h3 := Submodule.span_le_restrictScalars P A _ h2
    simpa [Finset.coe_image] using h3
  · have hsub : Submodule.span A ((MatrixLinearNs332.image Subtype.val : Finset K) : Set K) ≤
        Subalgebra.toSubmodule (integralClosure A K) := by
      rw [Submodule.span_le]
      intro z hz
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz
      exact c.2.tower_top
    exact hsub hg

theorem submodule_iff_of_separable_lem [CharZero k] : ∃ Z : Finset K, ∀ g, IsIntegral (Algebra.adjoin k (Set.range t)) g ↔
    g ∈ Submodule.span (Algebra.adjoin k (Set.range t)) (Z : Set K) := by
  have hft : Algebra.FiniteType k (Algebra.adjoin k (Set.range t)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range t, rfl⟩)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k (Algebra.adjoin k (Set.range t))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _ : Algebra (MvPolynomial (Fin s) k) (Algebra.adjoin k (Set.range t)) := g.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin s) k) K :=
    ((Algebra.adjoin k (Set.range t)).val.toRingHom.comp g.toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin s) k) (Algebra.adjoin k (Set.range t)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) (Algebra.adjoin k (Set.range t)) := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subtype.val_injective.comp hinj)
  refine artin_galois_prop_lem_522 (MvPolynomial (Fin s) k) (Algebra.adjoin k (Set.range t)) ?_
  let _ := FractionRing.liftAlgebra (MvPolynomial (Fin s) k) K
  have hti : ∀ i, IsIntegral (FractionRing (MvPolynomial (Fin s) k)) (t i) := by
    intro i
    have h0 : IsIntegral (Algebra.adjoin k (Set.range t))
        (algebraMap (Algebra.adjoin k (Set.range t)) K ⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩) :=
      isIntegral_algebraMap
    exact (isIntegral_trans (R := MvPolynomial (Fin s) k) _ h0).tower_top
  have hM : FiniteDimensional (FractionRing (MvPolynomial (Fin s) k))
      (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hti i)
  have hle : ∀ x ∈ IntermediateField.adjoin k (Set.range t),
      x ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t) := by
    intro x hx
    have hs : (IntermediateField.adjoin k (Set.range t)).toSubfield ≤
        (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.mpr
      rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · have hc : algebraMap k K c = algebraMap (FractionRing (MvPolynomial (Fin s) k)) K
            (algebraMap (MvPolynomial (Fin s) k) _ (MvPolynomial.C c)) := by
          rw [← IsScalarTower.algebraMap_apply]
          show _ = ((Algebra.adjoin k (Set.range t)).val (g (MvPolynomial.C c)))
          rw [← MvPolynomial.algebraMap_eq, g.commutes, AlgHom.commutes]
        rw [hc]
        exact IntermediateField.algebraMap_mem _ _
      · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    exact hs hx
  let _ : Algebra (IntermediateField.adjoin k (Set.range t))
      (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)) :=
    RingHom.toAlgebra
      { toFun := fun e => ⟨e, hle e e.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  have : IsScalarTower (IntermediateField.adjoin k (Set.range t))
      (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)) K :=
    Module.Finite.of_restrictScalars_finite (IntermediateField.adjoin k (Set.range t)) _ K
  exact Module.Finite.trans
    (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)) K
end h_step_hyp_39384


theorem val_ne_zero_lem_96 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922)
    (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (core_arithmetic_eq_lem_15176 : ∀ x, O'.valuation (σ x) = O'.valuation x)
    (hw : ∀ x, x ≠ 0 → O'.valuation (σ x - x) < O'.valuation x) (i : ℕ) :
    ∀ x, x ≠ 0 → O'.valuation ((σ ^ i) x - x) < O'.valuation x := by
  induction i with
  | zero =>
    intro x hx
    simpa [zero_lt_iff] using hx
  | succ i ih =>
    intro x hx
    have e : (σ ^ (i + 1)) x - x = σ ((σ ^ i) x - x) + (σ x - x) := by
      rw [pow_succ', AlgEquiv.mul_apply, map_sub]; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ (hw x hx)
    rw [core_arithmetic_eq_lem_15176]; exact ih x hx

theorem artin_galois_eq_lem_3734 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922]
    (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (a : SchemesCurvesNs922) (ha : σ a = a) (i : ℕ) : (σ ^ i) a = a := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, ha]

theorem artin_galois_eq_of_galois_finrank_lem_2 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [FiniteDimensional ArtinGaloisNs1484 SchemesCurvesNs922]
    [IsGalois ArtinGaloisNs1484 SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922)
    (hn : ∀ m : ℕ, m ∣ Module.finrank ArtinGaloisNs1484 SchemesCurvesNs922 → O'.valuation (m : SchemesCurvesNs922) = 1) (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922)
    (core_arithmetic_eq_lem_15176 : ∀ x, O'.valuation (σ x) = O'.valuation x)
    (hw : ∀ x, x ≠ 0 → O'.valuation (σ x - x) < O'.valuation x) : σ = 1 := by
  classical
  set m := orderOf σ with hm
  have h_finrank_le_hyp_74 : m ∣ Module.finrank ArtinGaloisNs1484 SchemesCurvesNs922 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact orderOf_dvd_natCard σ
  have hvm : O'.valuation (m : SchemesCurvesNs922) = 1 := hn m h_finrank_le_hyp_74
  have hm0 : (m : SchemesCurvesNs922) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvm; exact zero_ne_one hvm
  have h_step_hyp_47972 : σ ^ m = 1 := pow_orderOf_eq_one σ
  have key : ∀ z : SchemesCurvesNs922, z ≠ 0 →
      O'.valuation (∑ i ∈ Finset.range m, ((σ ^ i) z - z)) < O'.valuation z := by
    intro z hz
    exact Valuation.map_sum_lt _ (by simpa using hz) fun i _ => val_ne_zero_lem_96 ArtinGaloisNs1484 SchemesCurvesNs922 O' σ core_arithmetic_eq_lem_15176 hw i z hz
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    exact coeff_ne_zero_of_val_lem (AlgEquiv.ext fun x => by simpa using core_arithmetic_eq_lem_7230 x)
  set S := ∑ i ∈ Finset.range m, (σ ^ i) x with hS
  have h_log_height_hyp_40 : σ S = S := by
    rw [hS, map_sum]
    have : ∀ i ∈ Finset.range m, σ ((σ ^ i) x) = (σ ^ (i + 1)) x := fun i _ => by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl this]
    have h1 := Finset.sum_range_succ (fun i => (σ ^ i) x) m
    have h2 := Finset.sum_range_succ' (fun i => (σ ^ i) x) m
    rw [h_step_hyp_47972] at h1
    simp only [pow_zero, AlgEquiv.one_apply] at h1 h2
    linear_combination h1 - h2
  set P := (m : SchemesCurvesNs922)⁻¹ * S with hP
  have h_step_hyp_49362 : σ P = P := by
    rw [hP, map_mul, h_log_height_hyp_40, map_inv₀, map_natCast]
  have hPi : ∀ i, (σ ^ i) P = P := artin_galois_eq_lem_3734 ArtinGaloisNs1484 SchemesCurvesNs922 σ P h_step_hyp_49362
  set y := x - P with hy
  have hy0 : y ≠ 0 := by
    intro h0
    apply hx
    have : x = P := sub_eq_zero.1 h0
    rw [this, h_step_hyp_49362]
  have hsum : ∑ i ∈ Finset.range m, (σ ^ i) y = 0 := by
    simp only [hy, map_sub, Finset.sum_sub_distrib, hPi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hS, hP]
    field_simp
    ring
  have e2 : ∑ i ∈ Finset.range m, ((σ ^ i) y - y) = -((m : SchemesCurvesNs922) * y) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have := key y hy0
  rw [e2, Valuation.map_neg, map_mul, hvm, one_mul] at this
  exact lt_irrefl _ this

theorem artin_galois_lt_lem_882 (Γ₀ : Type) [LinearOrderedCommGroupWithZero Γ₀] (a t : Γ₀) (ha : a ≠ 0)
    (ht : t < 1) : a * t < a := by
  by_contra hc
  push Not at hc
  have : a⁻¹ * a ≤ a⁻¹ * (a * t) := by gcongr
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  exact absurd this (not_le.2 ht)

theorem val_lt_lem_170 (SchemesCurvesNs922 : Type) [Field SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922) (c : SchemesCurvesNs922)
    (hc : O'.valuation (c - 1) < 1) (j : ℤ) : O'.valuation (c ^ j - 1) < 1 := by
  have hc1 : O'.valuation c = 1 := by
    have e : c = 1 + (c - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hc]
  have log_height_abs_le_lem : ∀ n : ℕ, O'.valuation (c ^ n - 1) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : c ^ (n + 1) - 1 = c ^ n * (c - 1) + (c ^ n - 1) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ih
      rw [map_mul, map_pow, hc1, one_pow, one_mul]; exact hc
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc1; exact zero_ne_one hc1
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using log_height_abs_le_lem n
  · have core_arithmetic_mem_lem_832 : c ^ n ≠ 0 := pow_ne_zero _ hc0
    have e : c ^ (-(n : ℤ)) - 1 = -(c ^ n - 1) / c ^ n := by
      rw [zpow_neg, zpow_natCast]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, map_pow, hc1, one_pow, div_one]
    exact log_height_abs_le_lem n

theorem val_ne_zero_lem_62 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922)
    (π : SchemesCurvesNs922) (hπ : ∀ y : SchemesCurvesNs922, y ≠ 0 → ∃ j : ℤ, O'.valuation y = O'.valuation π ^ j) (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922)
    (hT : (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)))
    (h : O'.valuation (σ π - π) < O'.valuation π) : ∀ y, y ≠ 0 → O'.valuation (σ y - y) < O'.valuation y := by
  intro y hy
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    intro h0; rw [h0, map_zero, sub_zero, map_zero] at h; exact lt_irrefl _ h
  have h_val_ne_zero_hyp_6 : O'.valuation π ≠ 0 := by simpa using nat_deg_lt_fld_2
  obtain ⟨j, hj⟩ := hπ y hy
  set c := σ π / π with h_step_hyp_53444
  have h_step_hyp_13188 : σ π = c * π := by rw [h_step_hyp_53444, div_mul_cancel₀ _ nat_deg_lt_fld_2]
  have hc : O'.valuation (c - 1) < 1 := by
    by_contra hc
    push Not at hc
    have e : (c - 1) * π = σ π - π := by rw [h_step_hyp_13188]; ring
    have : 1 * O'.valuation π ≤ O'.valuation (c - 1) * O'.valuation π := by gcongr
    rw [one_mul, ← map_mul, e] at this
    exact absurd h (not_lt.2 this)
  have hc1 : O'.valuation c = 1 := by
    have e : c = 1 + (c - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hc]
  set u := y / π ^ j with hu
  have hvu : O'.valuation u = 1 := by
    rw [hu, map_div₀, map_zpow₀, hj, div_self (zpow_ne_zero _ h_val_ne_zero_hyp_6)]
  have h_step_hyp_306 : y = π ^ j * u := by
    rw [hu, mul_div_cancel₀ _ (zpow_ne_zero _ nat_deg_lt_fld_2)]
  have h_step_hyp_11542 : σ y = c ^ j * π ^ j * σ u := by
    rw [h_step_hyp_306, map_mul, map_zpow₀, h_step_hyp_13188, mul_zpow]
  have e : σ y - y = π ^ j * (c ^ j * (σ u - u) + (c ^ j - 1) * u) := by
    rw [h_step_hyp_11542]; linear_combination (-1 : SchemesCurvesNs922) * h_step_hyp_306
  rw [e, map_mul]
  have hlt : O'.valuation (c ^ j * (σ u - u) + (c ^ j - 1) * u) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, map_zpow₀, hc1, one_zpow, one_mul]
      exact (hT u).2 hvu.le
    · rw [map_mul, hvu, mul_one]
      exact val_lt_lem_170 SchemesCurvesNs922 O' c hc j
  have hyv : O'.valuation (π ^ j) = O'.valuation y := by rw [map_zpow₀, hj]
  rw [hyv]
  exact artin_galois_lt_lem_882 _ _ _ (by simpa using hy) hlt

theorem poly_card_le_lem (R : Type) [CommRing R] [IsDomain R] (d : ℕ) :
    (Polynomial.nthRootsFinset d (1 : R)).card ≤ d := by
  classical
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

theorem val_iff_lem_442 (SchemesCurvesNs922 : Type) [Field SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922) (a b : O') :
    IsLocalRing.residue O' a = IsLocalRing.residue O' b ↔ O'.valuation ((a : SchemesCurvesNs922) - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  simp

theorem val_le_lem_120 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922)
    (π : SchemesCurvesNs922) (σ τ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922)
    (hσ : (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)))
    (hτ : (∀ x, O'.valuation (τ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (τ x - x) < 1)))
    (h : O'.valuation (σ π - τ π) < O'.valuation π) :
    (∀ x, O'.valuation ((τ⁻¹ * σ) x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation ((τ⁻¹ * σ) x - x) < 1)) ∧ O'.valuation ((τ⁻¹ * σ) π - π) < O'.valuation π := by
  have hs : ∀ y, O'.valuation (τ.symm y) = O'.valuation y := fun y => by
    have := (hτ (τ.symm y)).1
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have hr : ∀ x, (τ⁻¹ * σ) x - x = τ.symm (σ x - τ x) := fun x => by
    rw [map_sub, AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨fun x => ⟨?_, fun hx => ?_⟩, ?_⟩
  · show O'.valuation (τ.symm (σ x)) = _
    rw [hs, (hσ x).1]
  · rw [hr, hs]
    have e : σ x - τ x = (σ x - x) - (τ x - x) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ ((hσ x).2 hx) ((hτ x).2 hx)
  · rw [hr, hs]
    exact h

open Classical in
theorem artin_galois_prop_of_galois_finrank_lem_4 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [FiniteDimensional ArtinGaloisNs1484 SchemesCurvesNs922]
    [IsGalois ArtinGaloisNs1484 SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922)
    (hn : ∀ m : ℕ, m ∣ Module.finrank ArtinGaloisNs1484 SchemesCurvesNs922 → O'.valuation (m : SchemesCurvesNs922) = 1)
    (π : SchemesCurvesNs922) (nat_deg_lt_fld_2 : π ≠ 0) (hπ : ∀ y : SchemesCurvesNs922, y ≠ 0 → ∃ j : ℤ, O'.valuation y = O'.valuation π ^ j)
    (S : Set SchemesCurvesNs922) (d : ℕ) (hd : 0 < d) (hS : ∃ b ∈ S, O'.valuation (π ^ d) = O'.valuation b) :
    (Finset.univ.filter fun σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922 => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)) ∧
      ∀ x, x ≠ 0 → (∃ b ∈ S, O'.valuation x = O'.valuation b) → O'.valuation (σ x - x) < O'.valuation x).card
      ≤ d := by
  classical
  obtain ⟨b, h_le_hyp_6578, hb⟩ := hS
  have abs_sum_le_lem_246 : O'.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2
  have hq : ∀ σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922, O'.valuation (σ π) = O'.valuation π → σ π / π ∈ O' := fun σ hσ => by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, hσ, div_self abs_sum_le_lem_246]
  let θ : (SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) → IsLocalRing.ResidueField O' := fun σ =>
    if h : σ π / π ∈ O' then IsLocalRing.residue O' ⟨σ π / π, h⟩ else 0
  refine le_trans (Finset.card_le_card_of_injOn θ ?_ ?_) (poly_card_le_lem _ d)
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hσ
    have hm := hq σ (hσ.1 π).1
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset hd]
    simp only [θ, dite_eq_left hm]
    rw [← map_pow, ← map_one (IsLocalRing.residue O'), val_iff_lem_442]
    have hx := hσ.2 (π ^ d) (pow_ne_zero _ nat_deg_lt_fld_2) ⟨b, h_le_hyp_6578, hb⟩
    have e : ((⟨σ π / π, hm⟩ ^ d : O') : SchemesCurvesNs922) - ((1 : O') : SchemesCurvesNs922) = (σ (π ^ d) - π ^ d) / π ^ d := by
      push_cast
      rw [map_pow, div_pow, sub_div, div_self (pow_ne_zero _ nat_deg_lt_fld_2)]
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ nat_deg_lt_fld_2)))).2 hx
  · intro σ hσ τ hτ hστ
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hσ hτ
    have h_eq_hyp_9184 := hq σ (hσ.1 π).1
    have h_le_hyp_2224 := hq τ (hτ.1 π).1
    simp only [θ, dite_eq_left h_eq_hyp_9184, dite_eq_left h_le_hyp_2224] at hστ
    rw [val_iff_lem_442] at hστ
    have hlt : O'.valuation (σ π - τ π) < O'.valuation π := by
      have e : σ π - τ π = (σ π / π - τ π / π) * π := by
        field_simp
      rw [e, map_mul]
      simpa using mul_lt_mul_of_pos_right hστ (zero_lt_iff.2 abs_sum_le_lem_246)
    obtain ⟨h_le_hyp_4874, h_le_hyp_8574⟩ := val_le_lem_120 ArtinGaloisNs1484 SchemesCurvesNs922 O' π σ τ hσ.1 hτ.1 hlt
    have h_step_hyp_47996 := val_ne_zero_lem_62 ArtinGaloisNs1484 SchemesCurvesNs922 O' π hπ (τ⁻¹ * σ) h_le_hyp_4874 h_le_hyp_8574
    have h1 := artin_galois_eq_of_galois_finrank_lem_2 ArtinGaloisNs1484 SchemesCurvesNs922 O' hn (τ⁻¹ * σ) (fun x => (h_le_hyp_4874 x).1) h_step_hyp_47996
    exact (inv_mul_eq_one.1 h1).symm

theorem val_lt_lem_254 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922)
    (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (hT : (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)))
    (b x : SchemesCurvesNs922) (hb : σ b = b) (hx : x ≠ 0) (hxb : O'.valuation x = O'.valuation b) :
    O'.valuation (σ x - x) < O'.valuation x := by
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hxb
    exact hx ((Valuation.zero_iff _).1 hxb)
  have hxu : x = b * (x / b) := by field_simp
  have hvu : O'.valuation (x / b) = 1 := by
    rw [map_div₀, hxb, div_self]
    exact (Valuation.ne_zero_iff _).2 polynomial_rings_eq_lem_496
  have h1 : O'.valuation (σ (x / b) - x / b) < 1 := (hT (x / b)).2 hvu.le
  have e : σ x - x = b * (σ (x / b) - x / b) := by
    conv_lhs => rw [hxu]
    rw [map_mul, hb]; ring
  rw [e, map_mul, hxb]
  have hb' : 0 < O'.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 polynomial_rings_eq_lem_496)
  calc O'.valuation b * O'.valuation (σ (x / b) - x / b) < O'.valuation b * 1 :=
        mul_lt_mul_of_pos_left h1 hb'
    _ = O'.valuation b := mul_one _

open Classical in
theorem artin_galois_prop_of_galois_finrank_lem_2 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [FiniteDimensional ArtinGaloisNs1484 SchemesCurvesNs922]
    [IsGalois ArtinGaloisNs1484 SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922)
    (hn : ∀ m : ℕ, m ∣ Module.finrank ArtinGaloisNs1484 SchemesCurvesNs922 → O'.valuation (m : SchemesCurvesNs922) = 1)
    (π : SchemesCurvesNs922) (nat_deg_lt_fld_2 : π ≠ 0) (hπ : ∀ y : SchemesCurvesNs922, y ≠ 0 → ∃ j : ℤ, O'.valuation y = O'.valuation π ^ j)
    (F₁ F₂ : IntermediateField ArtinGaloisNs1484 SchemesCurvesNs922)
    (hc₁ : ∃ d, 0 < d ∧ (∃ b ∈ F₁, O'.valuation (π ^ d) = O'.valuation b) ∧
      d ≤ (Finset.univ.filter fun σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922 => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)) ∧ ∀ x ∈ F₁, σ x = x).card)
    (hc₂ : ∃ d, 0 < d ∧ (∃ b ∈ F₂, O'.valuation (π ^ d) = O'.valuation b) ∧
      d ≤ (Finset.univ.filter fun σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922 => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)) ∧ ∀ x ∈ F₂, σ x = x).card)
    (h : ∀ a ∈ F₂, ∃ b ∈ F₁, O'.valuation a = O'.valuation b) (x : SchemesCurvesNs922)
    (hx : ∀ σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922, (∀ y ∈ F₁, σ y = y) → (∀ y ∈ F₂, σ y = y) → σ x = x) :
    ∃ b ∈ F₁, O'.valuation x = O'.valuation b := by
  classical
  obtain ⟨d₁, hd₁, ⟨b₁, h_step_hyp_20338, hb₁⟩, hA₁⟩ := hc₁
  obtain ⟨d₂, hd₂, ⟨b₂, h_step_hyp_60474, hb₂⟩, hA₂⟩ := hc₂
  let MatrixLinearNs1090 : (SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) → Prop := fun σ => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1))
  let h_step_hyp_30282 : Set SchemesCurvesNs922 → Finset (SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) := fun S => Finset.univ.filter fun σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922 => MatrixLinearNs1090 σ ∧
      ∀ x, x ≠ 0 → (∃ b ∈ S, O'.valuation x = O'.valuation b) → O'.valuation (σ x - x) < O'.valuation x
  let A : Finset (SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) := Finset.univ.filter fun σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922 => MatrixLinearNs1090 σ ∧ ∀ x ∈ F₁, σ x = x
  let B : Finset (SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) := Finset.univ.filter fun σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922 => MatrixLinearNs1090 σ ∧ ∀ x ∈ F₂, σ x = x
  have hcard : ∀ (S : Set SchemesCurvesNs922) (d : ℕ), 0 < d → (∃ b ∈ S, O'.valuation (π ^ d) = O'.valuation b) →
      (h_step_hyp_30282 S).card ≤ d := fun S d hd hS => artin_galois_prop_of_galois_finrank_lem_4 ArtinGaloisNs1484 SchemesCurvesNs922 O' hn π nat_deg_lt_fld_2 hπ S d hd hS
  have h_le_hyp_4726 : ∀ (S : Set SchemesCurvesNs922) (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922), MatrixLinearNs1090 σ → (∀ y ∈ S, σ y = y) → σ ∈ h_step_hyp_30282 S := by
    intro S σ hT hS
    simp only [h_step_hyp_30282, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hT, fun x hx ⟨b, h_le_hyp_6578, hxb⟩ => ?_⟩
    exact val_lt_lem_254 ArtinGaloisNs1484 SchemesCurvesNs922 O' σ hT b x (hS b h_le_hyp_6578) hx hxb
  have hA1 : A = h_step_hyp_30282 (F₁ : Set SchemesCurvesNs922) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro σ hσ
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact h_le_hyp_4726 _ σ hσ.1 (fun y hy => hσ.2 y hy)
    · exact (hcard _ d₁ hd₁ ⟨b₁, h_step_hyp_20338, hb₁⟩).trans hA₁
  have val_fld_2436 : B = h_step_hyp_30282 (F₂ : Set SchemesCurvesNs922) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro σ hσ
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact h_le_hyp_4726 _ σ hσ.1 (fun y hy => hσ.2 y hy)
    · exact (hcard _ d₂ hd₂ ⟨b₂, h_step_hyp_60474, hb₂⟩).trans hA₂
  have hmono : h_step_hyp_30282 (F₁ : Set SchemesCurvesNs922) ⊆ h_step_hyp_30282 (F₂ : Set SchemesCurvesNs922) := by
    intro σ hσ
    simp only [h_step_hyp_30282, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨hσ.1, fun x hx ⟨a, haS, hxa⟩ => ?_⟩
    obtain ⟨b, h_le_hyp_6578, hab⟩ := h a haS
    exact hσ.2 x hx ⟨b, h_le_hyp_6578, hxa.trans hab⟩
  have hAB : ∀ σ ∈ A, (∀ y ∈ F₁, σ y = y) ∧ ∀ y ∈ F₂, σ y = y := by
    intro σ hσ
    have h_ne_zero_hyp_1136 : σ ∈ B := by rw [val_fld_2436]; exact hmono (hA1 ▸ hσ)
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ h_ne_zero_hyp_1136
    exact ⟨hσ.2, h_ne_zero_hyp_1136.2⟩
  by_cases hx0 : x = 0
  · exact ⟨0, F₁.zero_mem, by rw [hx0]⟩
  obtain ⟨j, hj⟩ := hπ x hx0
  let S : Set SchemesCurvesNs922 := {y | ∀ σ ∈ A, σ y = y}
  have hxS : x ∈ S := fun σ hσ => hx σ (hAB σ hσ).1 (hAB σ hσ).2
  have h_mem_hyp_778 : b₁ ∈ S := fun σ hσ => (hAB σ hσ).1 b₁ h_step_hyp_20338
  set g := Int.gcd j (d₁ : ℤ) with hg
  have h_lt_hyp_1018 : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hd₁.ne')
  have h_le_hyp_2466 : (g : ℤ) = j * Int.gcdA j d₁ + d₁ * Int.gcdB j d₁ := Int.gcd_eq_gcd_ab j d₁
  have h_step_hyp_3496 : x ^ Int.gcdA j d₁ * b₁ ^ Int.gcdB j d₁ ∈ S := by
    intro σ hσ
    rw [map_mul, map_zpow₀, map_zpow₀, hxS σ hσ, h_mem_hyp_778 σ hσ]
  have hz : O'.valuation (π ^ g) = O'.valuation (x ^ Int.gcdA j d₁ * b₁ ^ Int.gcdB j d₁) := by
    rw [map_mul, map_zpow₀, map_zpow₀, hj, ← hb₁, map_pow, map_pow, ← zpow_natCast (O'.valuation π) d₁,
      ← zpow_natCast (O'.valuation π) g, ← zpow_mul, ← zpow_mul, ← zpow_add₀ ((Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2), h_le_hyp_2466]
  have h_subset_hyp_56 : A ⊆ h_step_hyp_30282 S := fun σ hσ => h_le_hyp_4726 S σ (by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ; exact hσ.1) (fun y hy => hy σ hσ)
  have hle : d₁ ≤ g := hA₁.trans ((Finset.card_le_card h_subset_hyp_56).trans (hcard S g h_lt_hyp_1018 ⟨_, h_step_hyp_3496, hz⟩))
  have hgd : g ∣ d₁ := by
    have := Int.gcd_dvd_right j (d₁ : ℤ)
    rw [← hg] at this
    exact_mod_cast this
  have h_norm_hyp_92 : g = d₁ := le_antisymm (Nat.le_of_dvd hd₁ hgd) hle
  have hdj : (d₁ : ℤ) ∣ j := by
    have := Int.gcd_dvd_left j (d₁ : ℤ)
    rw [← hg, h_norm_hyp_92] at this
    exact this
  obtain ⟨q, hq⟩ := hdj
  refine ⟨b₁ ^ q, zpow_mem h_step_hyp_20338 q, ?_⟩
  rw [hj, hq, map_zpow₀, ← hb₁, map_pow, zpow_mul, zpow_natCast]


theorem val_eq_lem_328 (SchemesCurvesNs922 : Type) [Field SchemesCurvesNs922] [Algebra k SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922) (w : Place k SchemesCurvesNs922)
    (hw : valDef_28 w = O') : ∀ y : SchemesCurvesNs922, y ≠ 0 → ∃ j : ℤ, O'.valuation y = O'.valuation w.deriv_norm_eventually_lem ^ j := by
  intro y hy
  refine ⟨w.nat_deg_exists_lem y, ?_⟩
  have hu0 : w.deriv_norm_eventually_lem ≠ 0 := w.artin_galois_ne_zero_lem_320
  set u : SchemesCurvesNs922 := y / w.deriv_norm_eventually_lem ^ (w.nat_deg_exists_lem y) with hu
  have h_ne_zero_hyp_446 : u ≠ 0 := div_ne_zero hy (zpow_ne_zero _ hu0)
  have hwu : w.val u = 1 := by
    rw [hu, map_div₀, map_zpow₀, w.artin_galois_ne_zero_lem_228, w.matrix_linear_eq_lem_226 hy, ← WithZero.exp_zsmul]
    simp
  have h1 : u ∈ O' := by
    rw [← hw]; exact (Valuation.mem_valuationSubring_iff _ _).2 hwu.le
  have h2 : u⁻¹ ∈ O' := by
    rw [← hw]; exact (Valuation.mem_valuationSubring_iff _ _).2 (by rw [map_inv₀, hwu, inv_one])
  have hv1 : O'.valuation u ≤ 1 := (O'.valuation_le_one_iff u).2 h1
  have matrix_linear_eq_lem_4296 : O'.valuation u⁻¹ ≤ 1 := (O'.valuation_le_one_iff _).2 h2
  have hm : O'.valuation u * O'.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h_ne_zero_hyp_446, map_one]
  have zmodDef_48 : O'.valuation u = 1 := by
    apply le_antisymm hv1
    calc (1 : O'.ValueGroup) = O'.valuation u * O'.valuation u⁻¹ := hm.symm
      _ ≤ O'.valuation u * 1 := by gcongr
      _ = O'.valuation u := mul_one _
  have hy' : y = u * w.deriv_norm_eventually_lem ^ (w.nat_deg_exists_lem y) := by
    rw [hu, div_mul_cancel₀]; exact zpow_ne_zero _ hu0
  calc O'.valuation y = O'.valuation (u * w.deriv_norm_eventually_lem ^ (w.nat_deg_exists_lem y)) := by rw [← hy']
    _ = O'.valuation w.deriv_norm_eventually_lem ^ (w.nat_deg_exists_lem y) := by rw [map_mul, zmodDef_48, one_mul, map_zpow₀]

theorem artin_galois_finite_lem_62 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922]
    [FiniteDimensional ArtinGaloisNs1484 SchemesCurvesNs922] (S : IntermediateField k SchemesCurvesNs922) (hS : ∀ b : ArtinGaloisNs1484, algebraMap ArtinGaloisNs1484 SchemesCurvesNs922 b ∈ S) :
    Module.Finite S SchemesCurvesNs922 := by
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule ArtinGaloisNs1484 SchemesCurvesNs922).FG)
  refine ⟨⟨t, ?_⟩⟩
  rw [eq_top_iff]
  intro x hx0
  clear hx0
  have hx : x ∈ Submodule.span ArtinGaloisNs1484 (t : Set SchemesCurvesNs922) := by rw [ht]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul b y _ hy =>
    have : b • y = (⟨algebraMap ArtinGaloisNs1484 SchemesCurvesNs922 b, hS b⟩ : S) • y := by
      rw [Algebra.smul_def]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hy

theorem artin_galois_eq_lem_3702 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922]
    [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] [FiniteDimensional ArtinGaloisNs1484 SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922) (v : Place k ArtinGaloisNs1484)
    (core_arithmetic_eq_lem_15176 : O'.comap (algebraMap ArtinGaloisNs1484 SchemesCurvesNs922) = valDef_28 v) : ∃ w : Place k SchemesCurvesNs922, valDef_28 w = O' := by
  have hfin : Module.Finite (IsScalarTower.toAlgHom k ArtinGaloisNs1484 SchemesCurvesNs922).fieldRange SchemesCurvesNs922 :=
    artin_galois_finite_lem_62 ArtinGaloisNs1484 SchemesCurvesNs922 _ (fun b => ⟨b, rfl⟩)
  have hφ : 0 < artinGaloisDef_56 (IsScalarTower.toAlgHom k ArtinGaloisNs1484 SchemesCurvesNs922) := Module.finrank_pos
  exact artin_galois_eq_lem_340 (IsScalarTower.toAlgHom k ArtinGaloisNs1484 SchemesCurvesNs922) hφ v O' core_arithmetic_eq_lem_15176

theorem val_prop_lem_20 (SchemesCurvesNs922 : Type) [Field SchemesCurvesNs922] [Algebra k SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922)
    (w : Place k SchemesCurvesNs922) (hw : valDef_28 w = O') : w.val.IsEquiv O'.valuation := by
  subst hw; exact Valuation.isEquiv_valuation_valuationSubring _

theorem artin_galois_eq_lem_9978 (MatrixLinearNs2412 SchemesCurvesNs922 : Type) [Field MatrixLinearNs2412] [Field SchemesCurvesNs922] [Algebra k MatrixLinearNs2412] [Algebra k SchemesCurvesNs922]
    (φ : MatrixLinearNs2412 →ₐ[k] SchemesCurvesNs922) (w : Place k SchemesCurvesNs922) (v : Place k MatrixLinearNs2412) (h : (valDef_28 w).comap φ.toRingHom = valDef_28 v) :
    ∃ e : ℕ, IsArtinGaloisPropPred20 φ w v e ∧ (e : ℤ) = w.nat_deg_exists_lem (φ v.deriv_norm_eventually_lem) := by
  have hmem : ∀ a, φ a ∈ valDef_28 w ↔ a ∈ valDef_28 v := fun a => by rw [← h]; rfl
  have IsSumExistsPred28 : ∀ {M : Type} [Field M] [Algebra k M] (u : Place k M) (x : M), x ≠ 0 →
      (x ∈ valDef_28 u ↔ 0 ≤ u.nat_deg_exists_lem x) := by
    intro M _ _ u x hx
    rw [Valuation.mem_valuationSubring_iff, ← u.artin_galois_iff_lem_30, u.artin_galois_iff_lem_16 hx]
  have matrix_linear_exists_lem_1318 : v.deriv_norm_eventually_lem ≠ 0 := v.artin_galois_ne_zero_lem_320
  have hpos : 0 < w.nat_deg_exists_lem (φ v.deriv_norm_eventually_lem) := by
    have h1 : v.deriv_norm_eventually_lem⁻¹ ∉ valDef_28 v := by
      rw [IsSumExistsPred28 v _ (inv_ne_zero matrix_linear_exists_lem_1318), Place.artin_galois_eq_lem_9850, Place.artin_galois_eq_zero_lem_734]; norm_num
    have h2 : φ v.deriv_norm_eventually_lem⁻¹ ∉ valDef_28 w := fun hh => h1 ((hmem _).1 hh)
    rw [IsSumExistsPred28 w _ ((map_ne_zero φ).2 (inv_ne_zero matrix_linear_exists_lem_1318)), map_inv₀, Place.artin_galois_eq_lem_9850] at h2
    omega
  have key : ∀ a, w.nat_deg_exists_lem (φ a) = w.nat_deg_exists_lem (φ v.deriv_norm_eventually_lem) * v.nat_deg_exists_lem a := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    have core_arithmetic_eq_lem_4152 : v.deriv_norm_eventually_lem ^ v.nat_deg_exists_lem a ≠ 0 := zpow_ne_zero _ matrix_linear_exists_lem_1318
    have hu0 : a / v.deriv_norm_eventually_lem ^ v.nat_deg_exists_lem a ≠ 0 := div_ne_zero ha core_arithmetic_eq_lem_4152
    have hvu : v.nat_deg_exists_lem (a / v.deriv_norm_eventually_lem ^ v.nat_deg_exists_lem a) = 0 := by
      rw [v.sum_prod_ne_zero_lem_10 ha core_arithmetic_eq_lem_4152, Place.artin_galois_eq_zero_lem_668, Place.artin_galois_eq_zero_lem_734]; ring
    have h1 : φ (a / v.deriv_norm_eventually_lem ^ v.nat_deg_exists_lem a) ∈ valDef_28 w := (hmem _).2 ((IsSumExistsPred28 v _ hu0).2 hvu.ge)
    have h2 : φ (a / v.deriv_norm_eventually_lem ^ v.nat_deg_exists_lem a)⁻¹ ∈ valDef_28 w :=
      (hmem _).2 ((IsSumExistsPred28 v _ (inv_ne_zero hu0)).2 (by rw [Place.artin_galois_eq_lem_9850, hvu]; simp))
    rw [IsSumExistsPred28 w _ ((map_ne_zero φ).2 hu0)] at h1
    rw [IsSumExistsPred28 w _ ((map_ne_zero φ).2 (inv_ne_zero hu0)), map_inv₀, Place.artin_galois_eq_lem_9850] at h2
    have hwu : w.nat_deg_exists_lem (φ (a / v.deriv_norm_eventually_lem ^ v.nat_deg_exists_lem a)) = 0 := by omega
    have hau : φ a = φ (a / v.deriv_norm_eventually_lem ^ v.nat_deg_exists_lem a) * φ v.deriv_norm_eventually_lem ^ v.nat_deg_exists_lem a := by
      rw [← map_zpow₀, ← map_mul, div_mul_cancel₀ _ core_arithmetic_eq_lem_4152]
    rw [hau, w.artin_galois_ne_zero_lem_4 ((map_ne_zero φ).2 hu0) (zpow_ne_zero _ ((map_ne_zero φ).2 matrix_linear_exists_lem_1318)), Place.artin_galois_eq_zero_lem_668, hwu]
    ring
  refine ⟨(w.nat_deg_exists_lem (φ v.deriv_norm_eventually_lem)).toNat, ⟨by omega, fun a => ?_⟩, by omega⟩
  rw [key a, Int.toNat_of_nonneg hpos.le]

def artinGaloisDef_1420 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922]
    [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (w : Place k SchemesCurvesNs922) : Place k SchemesCurvesNs922 where
  val := w.val.comap (σ.symm : SchemesCurvesNs922 →+* SchemesCurvesNs922)
  surj := fun g => by
    obtain ⟨x, hx⟩ := w.surj g
    exact ⟨σ x, by simpa using hx⟩
  const := fun c hc => by
    have : σ.symm (algebraMap k SchemesCurvesNs922 c) = algebraMap k SchemesCurvesNs922 c := by
      rw [IsScalarTower.algebraMap_apply k ArtinGaloisNs1484 SchemesCurvesNs922, AlgEquiv.commutes]
    show w.val (σ.symm (algebraMap k SchemesCurvesNs922 c)) = 1
    rw [this]
    exact w.const c hc

theorem artin_galois_eq_lem_2230 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922]
    [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (w : Place k SchemesCurvesNs922) (x : SchemesCurvesNs922) :
    (artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w).val x = w.val (σ.symm x) := rfl

theorem artin_galois_eq_lem_4120 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922]
    [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (w : Place k SchemesCurvesNs922) (x : SchemesCurvesNs922) :
    (artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w).nat_deg_exists_lem x = w.nat_deg_exists_lem (σ.symm x) := rfl

def artinGaloisDef_1392 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922]
    (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (w w' : Place k SchemesCurvesNs922) (h : ∀ x, w'.val (σ x) = w.val x) : valDef_28 w ≃+* valDef_28 w' where
  toFun x := ⟨σ x, by rw [Valuation.mem_valuationSubring_iff, h]; exact x.2⟩
  invFun y := ⟨σ.symm y, by
    rw [Valuation.mem_valuationSubring_iff, ← h, AlgEquiv.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv y := Subtype.ext (σ.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul σ (x : SchemesCurvesNs922) (y : SchemesCurvesNs922))
  map_add' x y := Subtype.ext (map_add σ (x : SchemesCurvesNs922) (y : SchemesCurvesNs922))

def artinGaloisDef_128 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922]
    [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (w w' : Place k SchemesCurvesNs922) (h : ∀ x, w'.val (σ x) = w.val x) :
    TensorRestricts w ≃ₐ[k] TensorRestricts w' :=
  AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv (artinGaloisDef_1392 ArtinGaloisNs1484 SchemesCurvesNs922 σ w w' h))
    (fun c => by
      change IsLocalRing.ResidueField.map ((artinGaloisDef_1392 ArtinGaloisNs1484 SchemesCurvesNs922 σ w w' h) : valDef_28 w →+* valDef_28 w')
        (IsLocalRing.residue _ ⟨algebraMap k SchemesCurvesNs922 c, artin_galois_mem_lem_718 w c⟩) =
          IsLocalRing.residue _ ⟨algebraMap k SchemesCurvesNs922 c, artin_galois_mem_lem_718 w' c⟩
      rw [IsLocalRing.ResidueField.map_residue]
      congr 1
      apply Subtype.ext
      show σ (algebraMap k SchemesCurvesNs922 c) = algebraMap k SchemesCurvesNs922 c
      rw [IsScalarTower.algebraMap_apply k ArtinGaloisNs1484 SchemesCurvesNs922, AlgEquiv.commutes])

theorem artin_galois_eq_lem_7894 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922]
    [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (w w' : Place k SchemesCurvesNs922)
    (h : ∀ x, w'.val (σ x) = w.val x) (x : SchemesCurvesNs922) :
    artinGaloisDef_128 ArtinGaloisNs1484 SchemesCurvesNs922 σ w w' h (zmodZmodDef w x) = zmodZmodDef w' (σ x) := by
  by_cases hx : x ∈ valDef_28 w
  · have hx' : σ x ∈ valDef_28 w' := by rw [Valuation.mem_valuationSubring_iff, h]; exact hx
    simp only [zmodZmodDef, hx, hx', dite_true]
    change IsLocalRing.ResidueField.map ((artinGaloisDef_1392 ArtinGaloisNs1484 SchemesCurvesNs922 σ w w' h) : valDef_28 w →+* valDef_28 w')
      (IsLocalRing.residue _ ⟨x, hx⟩)  = _
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  · have hx' : σ x ∉ valDef_28 w' := by rw [Valuation.mem_valuationSubring_iff, h]; exact hx
    simp only [zmodZmodDef, hx, hx', dite_false, map_zero]

theorem artin_galois_eq_lem_3134 (ArtinGaloisNs1484 SchemesCurvesNs922 MatrixLinearNs2412 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Field MatrixLinearNs2412] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922]
    [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] [Algebra k MatrixLinearNs2412] (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (w w' : Place k SchemesCurvesNs922)
    (h : ∀ x, w'.val (σ x) = w.val x) (v : Place k MatrixLinearNs2412) (ψ : TensorRestricts v →ₐ[k] TensorRestricts w) :
    artinGaloisDef_56 ((artinGaloisDef_128 ArtinGaloisNs1484 SchemesCurvesNs922 σ w w' h).toAlgHom.comp ψ) = artinGaloisDef_56 ψ := by
  set E := artinGaloisDef_128 ArtinGaloisNs1484 SchemesCurvesNs922 σ w w' h
  let i : ψ.fieldRange ≃+* (E.toAlgHom.comp ψ).fieldRange :=
    { toFun := fun x => ⟨E x, by
        obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 x.2
        exact AlgHom.mem_fieldRange.2 ⟨y, by rw [AlgHom.comp_apply, hy]; rfl⟩⟩
      invFun := fun x => ⟨E.symm x, by
        obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 x.2
        refine AlgHom.mem_fieldRange.2 ⟨y, ?_⟩
        rw [← hy, AlgHom.comp_apply]
        exact (E.symm_apply_apply _).symm⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (E.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul E _ _)
      map_add' := fun x y => Subtype.ext (map_add E _ _) }
  exact (Algebra.finrank_eq_of_equiv_equiv i E.toRingEquiv (by ext x; rfl)).symm

theorem finrank_separable_eq_of_galois_lem (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922]
    [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] [FiniteDimensional ArtinGaloisNs1484 SchemesCurvesNs922] [IsGalois ArtinGaloisNs1484 SchemesCurvesNs922]
    (F : IntermediateField ArtinGaloisNs1484 SchemesCurvesNs922) [IsScalarTower k F SchemesCurvesNs922] :
    artinGaloisDef_56 (IsScalarTower.toAlgHom k F SchemesCurvesNs922) = Module.finrank F SchemesCurvesNs922 ∧
      Algebra.IsSeparable (IsScalarTower.toAlgHom k F SchemesCurvesNs922).fieldRange SchemesCurvesNs922 := by
  have : IsGalois F SchemesCurvesNs922 := IsGalois.tower_top_of_isGalois ArtinGaloisNs1484 F SchemesCurvesNs922
  let i : F ≃+* (IsScalarTower.toAlgHom k F SchemesCurvesNs922).fieldRange :=
    { toFun := fun x => ⟨(x : SchemesCurvesNs922), AlgHom.mem_fieldRange.2 ⟨x, rfl⟩⟩
      invFun := fun y => ⟨(y : SchemesCurvesNs922), by
        obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
        rw [← hx]
        exact x.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      map_mul' := fun x y => rfl
      map_add' := fun x y => rfl }
  refine ⟨(Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl SchemesCurvesNs922) (by ext x; rfl)).symm, ?_⟩
  exact Algebra.IsSeparable.of_equiv_equiv i (RingEquiv.refl SchemesCurvesNs922) (by ext x; rfl)

open Classical in
theorem finrank_card_mem_of_galois_lem (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [FiniteDimensional ArtinGaloisNs1484 SchemesCurvesNs922]
    [IsGalois ArtinGaloisNs1484 SchemesCurvesNs922] (F : IntermediateField ArtinGaloisNs1484 SchemesCurvesNs922) :
    (Finset.univ.filter fun σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922 => ∀ x ∈ F, σ x = x).card = Module.finrank F SchemesCurvesNs922 := by
  rw [← IsGalois.card_fixingSubgroup_eq_finrank F, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun σ => (mem_fixingSubgroup_iff F σ).symm))

theorem artin_galois_prop_lem_1696 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922]
    [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] (F : IntermediateField ArtinGaloisNs1484 SchemesCurvesNs922) : IsScalarTower k F SchemesCurvesNs922 :=
  IsScalarTower.of_algebraMap_eq (fun c => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one c]
    rw [IntermediateField.algebraMap_apply, IntermediateField.coe_smul, IntermediateField.coe_one])

theorem artin_galois_iff_lem_388 (SchemesCurvesNs922 : Type) [Field SchemesCurvesNs922] (Γ₁ Γ₂ : Type) [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂] (v₁ : Valuation SchemesCurvesNs922 Γ₁) (v₂ : Valuation SchemesCurvesNs922 Γ₂) (h : v₁.IsEquiv v₂)
    (a b : SchemesCurvesNs922) : v₁ a < v₁ b ↔ v₂ a < v₂ b := by
  rw [lt_iff_not_ge, lt_iff_not_ge, h b a]

theorem artin_galois_lt_lem_408 (SchemesCurvesNs922 : Type) [Field SchemesCurvesNs922] [Algebra k SchemesCurvesNs922] (w : Place k SchemesCurvesNs922) (a b : SchemesCurvesNs922)
    (ha : a ∈ valDef_28 w) (hb : b ∈ valDef_28 w) (h : zmodZmodDef w a = zmodZmodDef w b) : w.val (a - b) < 1 := by
  simp only [zmodZmodDef, ha, hb, dite_true] at h
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at h
  have h2 := (ValuationSubring.valuation_lt_one_iff (valDef_28 w) _).1 h
  have h3 := (artin_galois_iff_lem_388 SchemesCurvesNs922 _ _ w.val (valDef_28 w).valuation
    (Valuation.isEquiv_valuation_valuationSubring w.val) (a - b) 1).2
  rw [map_one, map_one] at h3
  exact h3 (by simpa using h2)

theorem artin_galois_prop_lem_144 (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922]
    [Algebra ArtinGaloisNs1484 SchemesCurvesNs922] [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] (F : IntermediateField ArtinGaloisNs1484 SchemesCurvesNs922) [IsScalarTower k F SchemesCurvesNs922]
    (σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) (w : Place k SchemesCurvesNs922) (h : ∀ x, w.val (σ x) = w.val x) (hF : ∀ x ∈ F, σ x = x)
    (zmodDef_286 : Place k F) (ψ : TensorRestricts zmodDef_286 →ₐ[k] TensorRestricts w)
    (hψ : ∀ a, ψ (zmodZmodDef zmodDef_286 a) = zmodZmodDef w (IsScalarTower.toAlgHom k F SchemesCurvesNs922 a)) (y : TensorRestricts zmodDef_286) :
    artinGaloisDef_128 ArtinGaloisNs1484 SchemesCurvesNs922 σ w w h (ψ y) = ψ y := by
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  have hr : IsLocalRing.residue _ r = zmodZmodDef zmodDef_286 (r : F) := by simp [zmodZmodDef, r.2]
  rw [hr, hψ, artin_galois_eq_lem_7894]
  congr 1
  exact hF _ (r : F).2

open Classical in
theorem val_exists_of_galois_lem (ArtinGaloisNs1484 SchemesCurvesNs922 : Type) [Field ArtinGaloisNs1484] [Field SchemesCurvesNs922] [Algebra k ArtinGaloisNs1484] [Algebra k SchemesCurvesNs922] [Algebra ArtinGaloisNs1484 SchemesCurvesNs922]
    [IsScalarTower k ArtinGaloisNs1484 SchemesCurvesNs922] [FiniteDimensional ArtinGaloisNs1484 SchemesCurvesNs922] [IsGalois ArtinGaloisNs1484 SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922)
    (v : Place k ArtinGaloisNs1484) (core_arithmetic_eq_lem_15176 : O'.comap (algebraMap ArtinGaloisNs1484 SchemesCurvesNs922) = valDef_28 v) (w : Place k SchemesCurvesNs922) (hw : valDef_28 w = O')
    (F : IntermediateField ArtinGaloisNs1484 SchemesCurvesNs922) :
    ∃ d, 0 < d ∧ (∃ b ∈ F, O'.valuation (w.deriv_norm_eventually_lem ^ d) = O'.valuation b) ∧
      d ≤ (Finset.univ.filter fun σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922 => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)) ∧ ∀ x ∈ F, σ x = x).card := by
  classical
  have := artin_galois_prop_lem_1696 (k := k) ArtinGaloisNs1484 SchemesCurvesNs922 F
  have : IsScalarTower k ArtinGaloisNs1484 F := IsScalarTower.of_algebraMap_eq (fun c => by
    apply Subtype.ext
    rw [Algebra.algebraMap_eq_smul_one c, IntermediateField.coe_smul, IntermediateField.coe_one,
      ← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply k ArtinGaloisNs1484 SchemesCurvesNs922]
    rfl)
  obtain ⟨zmodDef_286, h_step_hyp_31844⟩ := artin_galois_eq_lem_3702 ArtinGaloisNs1484 F (O'.comap (algebraMap F SchemesCurvesNs922)) v (by
    rw [← core_arithmetic_eq_lem_15176]
    ext x
    simp only [ValuationSubring.mem_comap]
    rw [← IsScalarTower.algebraMap_apply])
  set φ := IsScalarTower.toAlgHom k F SchemesCurvesNs922 with h_step_hyp_7710
  have h_zmod_eq_hyp_14 := val_prop_lem_20 SchemesCurvesNs922 O' w hw
  obtain ⟨e, h_step_hyp_40070, he⟩ := artin_galois_eq_lem_9978 F SchemesCurvesNs922 φ w zmodDef_286 (by rw [hw, h_step_hyp_31844]; rfl)
  obtain ⟨hrk, hsep⟩ := finrank_separable_eq_of_galois_lem (k := k) ArtinGaloisNs1484 SchemesCurvesNs922 F
  have h_lt_hyp_1222 : 0 < artinGaloisDef_56 φ := by rw [hrk]; exact Module.finrank_pos
  obtain ⟨s, e', f, hs1, det_eq_lem_132, h_le_hyp_13608, h_le_hyp_1842⟩ := sum_iff_of_separable_lem φ h_lt_hyp_1222 zmodDef_286
  obtain ⟨hws, hee⟩ := (hs1 w e).1 h_step_hyp_40070
  obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_8590 φ h_step_hyp_40070
  have hfw : artinGaloisDef_56 ψ = f w := det_eq_lem_132 w hws ψ hψ
  have core_arithmetic_eq_zero_lem_46 : 0 < f w := h_le_hyp_13608 w hws
  set H := Finset.univ.filter fun σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922 => ∀ x ∈ F, σ x = x with hH
  set D := H.filter fun σ => ∀ x, w.val (σ x) = w.val x with hD
  set I := Finset.univ.filter fun σ : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922 => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)) ∧ ∀ x ∈ F, σ x = x with hI
  refine ⟨e, h_step_hyp_40070.1, ⟨φ zmodDef_286.deriv_norm_eventually_lem, zmodDef_286.deriv_norm_eventually_lem.2, ?_⟩, ?_⟩

  · have h0 : φ zmodDef_286.deriv_norm_eventually_lem ≠ 0 := (map_ne_zero φ).2 zmodDef_286.artin_galois_ne_zero_lem_320
    apply h_zmod_eq_hyp_14.eq_iff.1
    rw [w.matrix_linear_eq_lem_226 h0, w.matrix_linear_eq_lem_226 (pow_ne_zero _ w.artin_galois_ne_zero_lem_320), Place.artin_galois_eq_lem_18, Place.artin_galois_eq_zero_lem_734, ← he, mul_one]
  have hact : ∀ σ ∈ H, artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w ∈ s ∧ e' (artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w) = e ∧
      f (artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w) = f w := by
    intro σ hσ
    have h_le_hyp_18 : ∀ x ∈ F, σ x = x := (Finset.mem_filter.1 hσ).2
    have hfix : ∀ a : F, σ (φ a) = φ a := fun a => h_le_hyp_18 _ a.2
    have h_val_hyp_268 : ∀ a : F, σ.symm (φ a) = φ a := fun a => by
      rw [AlgEquiv.symm_apply_eq]; exact (hfix a).symm
    have hL : IsArtinGaloisPropPred20 φ (artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w) zmodDef_286 e := ⟨h_step_hyp_40070.1, fun a => by
      rw [← h_step_hyp_40070.2 a, artin_galois_eq_lem_4120, h_val_hyp_268]⟩
    obtain ⟨hm, hem⟩ := (hs1 _ e).1 hL
    refine ⟨hm, hem.symm, ?_⟩
    have hh : ∀ x, (artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w).val (σ x) = w.val x := fun x => by
      rw [artin_galois_eq_lem_2230, AlgEquiv.symm_apply_apply]
    rw [← hfw, ← artin_galois_eq_lem_3134 ArtinGaloisNs1484 SchemesCurvesNs922 F σ w _ hh zmodDef_286 ψ]
    refine (det_eq_lem_132 _ hm _ (fun a => ?_)).symm
    rw [AlgHom.comp_apply, hψ]
    exact (artin_galois_eq_lem_7894 ArtinGaloisNs1484 SchemesCurvesNs922 σ w _ hh (φ a)).trans (by rw [hfix])
  have h_step_hyp_26934 : ∀ τ ∈ H.image (fun σ => artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w),
      (H.filter fun σ => artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w = τ).card ≤ D.card := by
    intro τ hτ
    obtain ⟨τ₀, h_step_hyp_15398, rfl⟩ := Finset.mem_image.1 hτ
    have h_mem_hyp_1220 : ∀ x ∈ F, τ₀ x = x := (Finset.mem_filter.1 h_step_hyp_15398).2
    apply Finset.card_le_card_of_injOn (fun σ => τ₀⁻¹ * σ)
    · intro σ hσ
      obtain ⟨h_mem_hyp_1098, h_zmod_eq_hyp_50⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hσ)
      have h_le_hyp_18 : ∀ x ∈ F, σ x = x := (Finset.mem_filter.1 h_mem_hyp_1098).2
      rw [Finset.mem_coe, hD, Finset.mem_filter, hH, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun x hx => ?_⟩, fun x => ?_⟩
      · rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, h_le_hyp_18 x hx, AlgEquiv.symm_apply_eq]
        exact (h_mem_hyp_1220 x hx).symm
      · rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
        have h1 := congrArg (fun p : Place k SchemesCurvesNs922 => p.val (σ x)) h_zmod_eq_hyp_50
        simp only [artin_galois_eq_lem_2230, AlgEquiv.symm_apply_apply] at h1
        exact h1.symm
    · intro a _ b _ hab
      exact mul_left_cancel hab
  have h_le_hyp_196 := Finset.card_le_mul_card_image H D.card h_step_hyp_26934
  have hsum : (H.image (fun σ => artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w)).card * (e * f w) ≤ H.card := by
    have h1 : ∑ x ∈ H.image (fun σ => artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w), e' x * f x =
        (H.image (fun σ => artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w)).card * (e * f w) := by
      rw [Finset.sum_congr rfl (g := fun _ => e * f w), Finset.sum_const, smul_eq_mul]
      intro x hx
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨_, h2, h3⟩ := hact σ hσ
      rw [h2, h3]
    have h2 : ∑ x ∈ H.image (fun σ => artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w), e' x * f x ≤ ∑ x ∈ s, e' x * f x :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx
        exact (hact σ hσ).1) (fun _ _ _ => Nat.zero_le _)
    rw [← h1]
    refine h2.trans ?_
    rw [h_le_hyp_1842, hrk]
    exact (finrank_card_mem_of_galois_lem ArtinGaloisNs1484 SchemesCurvesNs922 F).ge
  have h_mem_hyp_1742 : (1 : SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) ∈ H := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x _ => rfl⟩
  have h_step_hyp_6472 : 0 < (H.image (fun σ => artinGaloisDef_1420 ArtinGaloisNs1484 SchemesCurvesNs922 σ w)).card :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ h_mem_hyp_1742⟩
  have h_le_hyp_2940 : e * f w ≤ D.card := by
    have := hsum.trans h_le_hyp_196
    rw [mul_comm D.card] at this
    exact Nat.le_of_mul_le_mul_left this h_step_hyp_6472
  have h_eq_hyp_4562 : D.card ≤ I.card * f w := by
    have hfin : FiniteDimensional ψ.fieldRange (TensorRestricts w) :=
      Module.finite_of_finrank_pos (by rw [← hfw] at core_arithmetic_eq_zero_lem_46; exact core_arithmetic_eq_zero_lem_46)
    let A : (SchemesCurvesNs922 ≃ₐ[ArtinGaloisNs1484] SchemesCurvesNs922) → (TensorRestricts w ≃ₐ[ψ.fieldRange] TensorRestricts w) := fun σ =>
      if h : (∀ x, w.val (σ x) = w.val x) ∧ (∀ x ∈ F, σ x = x) then
        AlgEquiv.ofRingEquiv (f := (artinGaloisDef_128 ArtinGaloisNs1484 SchemesCurvesNs922 σ w w h.1).toRingEquiv) (fun y => by
          show (artinGaloisDef_128 ArtinGaloisNs1484 SchemesCurvesNs922 σ w w h.1) (y : TensorRestricts w) = (y : TensorRestricts w)
          obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.1 y.2
          rw [← hz]
          exact artin_galois_prop_lem_144 ArtinGaloisNs1484 SchemesCurvesNs922 F σ w h.1 h.2 zmodDef_286 ψ hψ z)
      else 1
    have hA : ∀ σ ∈ D, ∀ x, A σ (zmodZmodDef w x) = zmodZmodDef w (σ x) := by
      intro σ hσ x
      have h : (∀ x, w.val (σ x) = w.val x) ∧ (∀ x ∈ F, σ x = x) :=
        ⟨(Finset.mem_filter.1 hσ).2, (Finset.mem_filter.1 (Finset.mem_filter.1 hσ).1).2⟩
      simp only [A, dif_pos h]
      exact artin_galois_eq_lem_7894 ArtinGaloisNs1484 SchemesCurvesNs922 σ w w h.1 x
    have h_mem_hyp_1584 : ∀ τ ∈ D.image A, (D.filter fun σ => A σ = τ).card ≤ I.card := by
      intro τ hτ
      obtain ⟨τ₀, h_step_hyp_15398, rfl⟩ := Finset.mem_image.1 hτ
      have h_step_hyp_32584 : ∀ x, w.val (τ₀ x) = w.val x := (Finset.mem_filter.1 h_step_hyp_15398).2
      have h_mem_hyp_1220 : ∀ x ∈ F, τ₀ x = x := (Finset.mem_filter.1 (Finset.mem_filter.1 h_step_hyp_15398).1).2
      have h_step_hyp_11934 : ∀ x, w.val (τ₀.symm x) = w.val x := fun x => by
        have := h_step_hyp_32584 (τ₀.symm x)
        rw [AlgEquiv.apply_symm_apply] at this
        exact this.symm
      apply Finset.card_le_card_of_injOn (fun σ => τ₀⁻¹ * σ)
      · intro σ hσ
        obtain ⟨h_eq_hyp_4036, h_zmod_eq_hyp_50⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hσ)
        have h_step_hyp_22064 : ∀ x, w.val (σ x) = w.val x := (Finset.mem_filter.1 h_eq_hyp_4036).2
        have h_le_hyp_18 : ∀ x ∈ F, σ x = x := (Finset.mem_filter.1 (Finset.mem_filter.1 h_eq_hyp_4036).1).2
        have h_step_hyp_26672 : ∀ x, zmodZmodDef w (σ x) = zmodZmodDef w (τ₀ x) := fun x => by
          rw [← hA σ h_eq_hyp_4036, ← hA τ₀ h_step_hyp_15398, h_zmod_eq_hyp_50]
        rw [Finset.mem_coe, hI, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x => ⟨?_, fun hx => ?_⟩, fun x hx => ?_⟩
        · rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
          apply h_zmod_eq_hyp_14.eq_iff.1
          rw [h_step_hyp_11934, h_step_hyp_22064]
        · rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
          have hxw : x ∈ valDef_28 w := by rw [hw]; exact (ValuationSubring.valuation_le_one_iff _ _).1 hx
          have hyw : τ₀.symm (σ x) ∈ valDef_28 w := by
            rw [Valuation.mem_valuationSubring_iff, h_step_hyp_11934, h_step_hyp_22064]
            exact hxw
          have hr : zmodZmodDef w (τ₀.symm (σ x)) = zmodZmodDef w x := by
            rw [← artin_galois_eq_lem_7894 ArtinGaloisNs1484 SchemesCurvesNs922 τ₀.symm w w h_step_hyp_11934, h_step_hyp_26672, artin_galois_eq_lem_7894,
              AlgEquiv.symm_apply_apply]
          have h3 := artin_galois_lt_lem_408 SchemesCurvesNs922 w _ _ hyw hxw hr
          have h4 := (artin_galois_iff_lem_388 SchemesCurvesNs922 _ _ w.val O'.valuation h_zmod_eq_hyp_14 (τ₀.symm (σ x) - x) 1).1
            (by rwa [map_one])
          rwa [map_one] at h4
        · rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, h_le_hyp_18 x hx, AlgEquiv.symm_apply_eq]
          exact (h_mem_hyp_1220 x hx).symm
      · intro a _ b _ hab
        exact mul_left_cancel hab
    have h1 := Finset.card_le_mul_card_image D I.card h_mem_hyp_1584
    have h2 : (D.image A).card ≤ f w := by
      rw [← hfw]
      exact (Finset.card_le_univ _).trans AlgEquiv.card_le
    calc D.card ≤ I.card * (D.image A).card := h1
      _ ≤ I.card * f w := Nat.mul_le_mul_left _ h2
  have := h_le_hyp_2940.trans h_eq_hyp_4562
  exact Nat.le_of_mul_le_mul_right this core_arithmetic_eq_zero_lem_46

theorem val_iff_lem_106 (A B : Type) [Field A] [Field B] (f : A →+* B) (O : ValuationSubring B)
    (x y : A) : (O.comap f).valuation x = (O.comap f).valuation y ↔ O.valuation (f x) = O.valuation (f y) := by
  have he : (O.comap f).valuation.IsEquiv (O.valuation.comap f) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro z
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    rfl
  exact he.eq_iff

theorem val_eq_lem_410 (SchemesCurvesNs922 : Type) [Field SchemesCurvesNs922] [Algebra k SchemesCurvesNs922] (O' : ValuationSubring SchemesCurvesNs922)
    (hk : ∀ c : k, algebraMap k SchemesCurvesNs922 c ∈ O') (c : k) (hc : c ≠ 0) : O'.valuation (algebraMap k SchemesCurvesNs922 c) = 1 := by
  have h1 : O'.valuation (algebraMap k SchemesCurvesNs922 c) ≤ 1 := (O'.valuation_le_one_iff _).2 (hk c)
  have h2 : O'.valuation (algebraMap k SchemesCurvesNs922 c⁻¹) ≤ 1 := (O'.valuation_le_one_iff _).2 (hk c⁻¹)
  have h3 : O'.valuation (algebraMap k SchemesCurvesNs922 c) * O'.valuation (algebraMap k SchemesCurvesNs922 c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = O'.valuation (algebraMap k SchemesCurvesNs922 c) * O'.valuation (algebraMap k SchemesCurvesNs922 c⁻¹) := h3.symm
    _ ≤ O'.valuation (algebraMap k SchemesCurvesNs922 c) * 1 := mul_le_mul_of_nonneg_left h2 zero_le'
    _ = O'.valuation (algebraMap k SchemesCurvesNs922 c) := mul_one _

theorem artin_galois_prop_of_galois_finrank_lem [Algebra k Ω] (O : ValuationSubring Ω) (hO : Over k O) (E E₁ E₂ G : IntermediateField k Ω)
    (h₁ : E ≤ E₁) (h₂ : E ≤ E₂) (h₁' : E₁ ≤ G) (h₂' : E₂ ≤ G) [IsGalois E (extendScalars (h₁.trans h₁'))]
    (hp : ((E.relfinrank G : ℕ) : k) ≠ 0) (v : Place k E) (core_arithmetic_eq_lem_15176 : O.comap (algebraMap E Ω) = valDef_28 v)
    (h : IsValExistsPred116 O E₂ E₁) : IsValExistsPred116 O (E₁ ⊔ E₂ : IntermediateField k Ω) E₁ := by
  classical
  set G' := extendScalars (h₁.trans h₁') with hG'
  have hfr : E.relfinrank G = Module.finrank E G' := relfinrank_eq_finrank_of_le _
  have hpos : 0 < Module.finrank E G' := by
    rw [← hfr]; exact Nat.pos_of_ne_zero (fun h0 => hp (by rw [h0]; simp))
  have : FiniteDimensional E G' := Module.finite_of_finrank_pos hpos
  set O' : ValuationSubring G' := O.comap (algebraMap G' Ω) with h_eq_hyp_4800
  have hk : ∀ c : k, algebraMap k G' c ∈ O' := fun c => by
    show algebraMap G' Ω (algebraMap k G' c) ∈ O
    exact hO c
  have hn : ∀ m : ℕ, m ∣ Module.finrank E G' → O'.valuation (m : G') = 1 := by
    intro m hm
    have hm0 : (m : k) ≠ 0 := by
      obtain ⟨q, hq⟩ := hm
      intro h0; apply hp; rw [hfr, hq]; push_cast; rw [h0, zero_mul]
    have := val_eq_lem_410 G' O' hk (m : k) hm0
    simpa using this
  have hv' : O'.comap (algebraMap E G') = valDef_28 v := by
    rw [← core_arithmetic_eq_lem_15176]; rfl
  obtain ⟨w, hw⟩ := artin_galois_eq_lem_3702 E G' O' v hv'
  have hπ := val_eq_lem_328 G' O' w hw
  set F₁ : IntermediateField E G' := (extendScalars h₁).comap G'.val with hF₁
  set F₂ : IntermediateField E G' := (extendScalars h₂).comap G'.val with hF₂
  intro a ha
  have haG : a ∈ G := (sup_le h₁' h₂') ha
  have key := artin_galois_prop_of_galois_finrank_lem_2 E G' O' hn w.deriv_norm_eventually_lem w.artin_galois_ne_zero_lem_320 hπ F₁ F₂
    (val_exists_of_galois_lem E G' O' v hv' w hw F₁) (val_exists_of_galois_lem E G' O' v hv' w hw F₂)
    (by
      intro y hy
      obtain ⟨b, hb, hyb⟩ := h (y : Ω) hy
      refine ⟨⟨b, h₁' hb⟩, hb, ?_⟩
      exact (val_iff_lem_106 G' Ω (algebraMap G' Ω) O y ⟨b, h₁' hb⟩).2 hyb)
    ⟨a, haG⟩
    (by
      intro σ h_step_hyp_15786 h_lt_hyp_2044
      have hle : F₁ ⊔ F₂ ≤ fixedField (Subgroup.zpowers σ) := by
        apply sup_le
        · rw [le_iff_le, Subgroup.zpowers_le]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 h_step_hyp_15786
        · rw [le_iff_le, Subgroup.zpowers_le]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 h_lt_hyp_2044
      have hM : E₁ ⊔ E₂ ≤ ((F₁ ⊔ F₂).map G'.val).restrictScalars k := by
        apply sup_le
        · intro y hy
          exact ⟨⟨y, h₁' hy⟩, (le_sup_left : F₁ ≤ F₁ ⊔ F₂) hy, rfl⟩
        · intro y hy
          exact ⟨⟨y, h₂' hy⟩, (le_sup_right : F₂ ≤ F₁ ⊔ F₂) hy, rfl⟩
      obtain ⟨y, hy, hya⟩ := hM ha
      have hyx : y = ⟨a, haG⟩ := Subtype.ext hya
      rw [← hyx]
      exact ((mem_fixedField_iff _ _).1 (hle hy)) σ (Subgroup.mem_zpowers σ))
  obtain ⟨b, hb, hxb⟩ := key
  exact ⟨b, hb, (val_iff_lem_106 G' Ω (algebraMap G' Ω) O _ b).1 hxb⟩
theorem artin_galois_mem_of_poly_coeff_lem_10 (O : ValuationSubring Ω) (χ : Polynomial Ω) (hm : χ.Monic)
    (hc : ∀ i, χ.coeff i ∈ O) (θ : Ω) (h0 : χ.eval θ = 0) : θ ∈ O := by
  have hs : (↑χ.coeffs : Set Ω) ⊆ ↑O.toSubring := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
    exact hc n
  have hint : IsIntegral O θ := by
    refine ⟨χ.toSubring O.toSubring hs, (Polynomial.monic_toSubring _ _ _).mpr hm, ?_⟩
    rw [← Polynomial.eval_map]
    convert h0
    exact Polynomial.map_toSubring χ O.toSubring hs
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]; exact y.2

theorem artin_galois_iff_lem_602 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω)
    (v : Place k E) (core_arithmetic_eq_lem_15176 : O.comap (algebraMap E Ω) = valDef_28 v) (a : E) : (a : Ω) ∈ O ↔ v.val a ≤ 1 := by
  rw [← Valuation.mem_valuationSubring_iff]
  change _ ↔ a ∈ valDef_28 v
  rw [← core_arithmetic_eq_lem_15176, ValuationSubring.mem_comap]
  rfl

theorem val_iff_lem_266 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω)
    (v : Place k E) (core_arithmetic_eq_lem_15176 : O.comap (algebraMap E Ω) = valDef_28 v) (a : E) : O.valuation (a : Ω) < 1 ↔ v.val a < 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  have ha' : (a : Ω) ≠ 0 := by exact_mod_cast ha
  rw [← not_le, ← not_le, O.valuation.one_le_val_iff ha', v.val.one_le_val_iff ha, O.valuation_le_one_iff,
    ← artin_galois_iff_lem_602 O E v core_arithmetic_eq_lem_15176 a⁻¹]
  norm_cast

theorem val_exists_lem_124 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω)
    (v : Place k E) (core_arithmetic_eq_lem_15176 : O.comap (algebraMap E Ω) = valDef_28 v) : ∃ π : Ω, π ∈ E ∧ π ≠ 0 ∧ O.valuation π < 1 ∧
    (∀ a ∈ E, a ∈ O → O.valuation a < 1 → a / π ∈ O) ∧ (∀ a ∈ E, ∃ j : ℕ, π ^ j * a ∈ O) := by
  have hmem := artin_galois_iff_lem_602 O E v core_arithmetic_eq_lem_15176
  have hlt := val_iff_lem_266 O E v core_arithmetic_eq_lem_15176
  refine ⟨(v.deriv_norm_eventually_lem : Ω), v.deriv_norm_eventually_lem.2, by exact_mod_cast v.artin_galois_ne_zero_lem_320, ?_, ?_, ?_⟩
  · rw [hlt, v.artin_galois_ne_zero_lem_228, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  · intro a h_mem_hyp_4078 h_mem_hyp_1278 h_lt_hyp_516
    set a' : E := ⟨a, h_mem_hyp_4078⟩ with ha'
    have e1 : (a : Ω) = (a' : Ω) := rfl
    rw [e1] at h_mem_hyp_1278 h_lt_hyp_516 ⊢
    rw [hlt] at h_lt_hyp_516
    by_cases h0 : a' = 0
    · rw [h0]; simp
    have e2 : ((a' : Ω) / (v.deriv_norm_eventually_lem : Ω)) = ((a' / v.deriv_norm_eventually_lem : E) : Ω) := by norm_cast
    rw [e2, hmem, ← v.artin_galois_iff_lem_30, v.artin_galois_iff_lem_16 (div_ne_zero h0 v.artin_galois_ne_zero_lem_320), v.sum_prod_ne_zero_lem_10 h0 v.artin_galois_ne_zero_lem_320,
      v.artin_galois_eq_zero_lem_734]
    have h3 := (v.artin_galois_iff_lem_208 (u := a')).mpr h_lt_hyp_516
    rw [v.artin_galois_iff_lem_16 h0] at h3
    omega
  · intro a h_mem_hyp_4078
    set a' : E := ⟨a, h_mem_hyp_4078⟩ with ha'
    have e1 : (a : Ω) = (a' : Ω) := rfl
    by_cases h0 : a' = 0
    · refine ⟨0, ?_⟩
      rw [e1, h0]; simp
    refine ⟨(-(v.nat_deg_exists_lem a')).toNat, ?_⟩
    have e2 : (v.deriv_norm_eventually_lem : Ω) ^ (-(v.nat_deg_exists_lem a')).toNat * a = ((v.deriv_norm_eventually_lem ^ (-(v.nat_deg_exists_lem a')).toNat * a' : E) : Ω) := by
      rw [e1]; norm_cast
    rw [e2, hmem, ← v.artin_galois_iff_lem_30, v.artin_galois_iff_lem_16 (mul_ne_zero (pow_ne_zero _ v.artin_galois_ne_zero_lem_320) h0),
      v.artin_galois_ne_zero_lem_4 (pow_ne_zero _ v.artin_galois_ne_zero_lem_320) h0, v.artin_galois_eq_lem_18, v.artin_galois_eq_zero_lem_734]
    omega

theorem val_lt_lem_304 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω) (π : Ω)
    (h_mem_hyp_1564 : π ∈ E) (nat_deg_lt_fld_2 : π ≠ 0) (h_step_hyp_15080 : O.valuation π < 1) (h_mem_hyp_368 : ∀ a ∈ E, ∃ j : ℕ, π ^ j * a ∈ O)
    (y : Ω) (hy : y ≠ 0) (halg : IsAlgebraic E y) : ∃ n : ℕ, O.valuation π ^ (n + 1) < O.valuation y := by
  by_contra hcon
  push Not at hcon
  set v := O.valuation with h_step_hyp_52626
  have hint : IsIntegral E y := halg.isIntegral
  set f := minpoly E y with hf
  set d := f.natDegree with hd
  set c : ℕ → Ω := fun i => algebraMap E Ω (f.coeff i) with h_step_hyp_53444
  have h_step_hyp_39136 : ∀ i, c i ∈ E := fun i => (f.coeff i).2
  have hc0 : c 0 ≠ 0 := by
    simp only [h_step_hyp_53444, ne_eq, map_eq_zero]
    exact minpoly.coeff_zero_ne_zero hint hy
  have hsum : ∑ i ∈ Finset.range (d + 1), c i * y ^ i = 0 := by
    have h := minpoly.aeval E y
    rw [Polynomial.aeval_eq_sum_range] at h
    simpa [Algebra.smul_def, h_step_hyp_53444] using h
  have hj : ∀ i, ∃ j : ℕ, π ^ j * c i ∈ O := fun i => h_mem_hyp_368 _ (h_step_hyp_39136 i)
  choose j hj using hj
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := h_mem_hyp_368 (c 0)⁻¹ (inv_mem (h_step_hyp_39136 0))
  set J := ∑ i ∈ Finset.range (d + 1), j i with matrix_eq_zero_lem_168
  set p := v π with h_step_hyp_13888
  have hp1 : p < 1 := h_step_hyp_15080
  have hp0 : p ≠ 0 := (Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2
  have h_step_hyp_45372 : v (c 0) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hci : ∀ i ∈ Finset.range (d + 1), p ^ J * v (c i) ≤ 1 := by
    intro i hi
    have h1 : p ^ J ≤ p ^ (j i) := pow_le_pow_right_of_le_one' hp1.le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have h2 : v (π ^ j i * c i) ≤ 1 := (O.valuation_le_one_iff _).2 (hj i)
    rw [map_mul, map_pow] at h2
    exact (mul_le_mul_left h1 _).trans h2
  have h_deriv_hyp_28 : p ^ ideal_zmod_eventually_lem ≤ v (c 0) := by
    have h2 : v (π ^ ideal_zmod_eventually_lem * (c 0)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 hj0
    rw [map_mul, map_pow, map_inv₀] at h2
    calc p ^ ideal_zmod_eventually_lem = p ^ ideal_zmod_eventually_lem * (v (c 0))⁻¹ * v (c 0) := by rw [inv_mul_cancel_right₀ h_step_hyp_45372]
      _ ≤ 1 * v (c 0) := mul_le_mul_left h2 _
      _ = v (c 0) := one_mul _
  have hy1 : v y ≤ 1 := (hcon 0).trans (by simpa using hp1.le)
  have hstrict : p ^ (ideal_zmod_eventually_lem + 1) < v (c 0) := by
    refine lt_of_lt_of_le ?_ h_deriv_hyp_28
    rw [pow_succ]
    have hpos : 0 < p ^ ideal_zmod_eventually_lem := by
      rw [pos_iff_ne_zero]; exact pow_ne_zero _ hp0
    calc p ^ ideal_zmod_eventually_lem * p < p ^ ideal_zmod_eventually_lem * 1 := mul_lt_mul_of_pos_left hp1 hpos
      _ = p ^ ideal_zmod_eventually_lem := mul_one _
  have h_abs_hyp_36 : ∀ i ∈ Finset.range d, v (c (i + 1) * y ^ (i + 1)) < v (c 0 * y ^ 0) := by
    intro i hi
    rw [pow_zero, mul_one, map_mul, map_pow]
    have hi' : i + 1 ∈ Finset.range (d + 1) := by
      simp only [Finset.mem_range] at hi ⊢; omega
    have e1 : v y ^ (i + 1) ≤ v y := by
      rw [pow_succ]
      calc v y ^ i * v y ≤ 1 * v y := mul_le_mul_left (pow_le_one' hy1 _) _
        _ = v y := one_mul _
    calc v (c (i + 1)) * v y ^ (i + 1) ≤ v (c (i + 1)) * p ^ (J + ideal_zmod_eventually_lem + 1) :=
          mul_le_mul_right (e1.trans (hcon _)) _
      _ = (p ^ J * v (c (i + 1))) * p ^ (ideal_zmod_eventually_lem + 1) := by
        rw [show J + ideal_zmod_eventually_lem + 1 = J + (ideal_zmod_eventually_lem + 1) by omega, pow_add, mul_left_comm, ← mul_assoc]
      _ ≤ 1 * p ^ (ideal_zmod_eventually_lem + 1) := mul_le_mul_left (hci _ hi') _
      _ = p ^ (ideal_zmod_eventually_lem + 1) := one_mul _
      _ < v (c 0) := hstrict
  rw [Finset.sum_range_succ'] at hsum
  have hlt : v (∑ i ∈ Finset.range d, c (i + 1) * y ^ (i + 1)) < v (c 0 * y ^ 0) :=
    Valuation.map_sum_lt _ (by simpa using h_step_hyp_45372) h_abs_hyp_36
  have := Valuation.map_add_eq_of_lt_right _ hlt
  rw [hsum, map_zero] at this
  exact h_step_hyp_45372 (by simpa using this.symm)

theorem poly_ne_zero_of_deriv_lem (F K : Type) [Field F] [Field K] (ρ : F →+* K) (x : K)
    (c p : Polynomial F) (hc : c.eval₂ ρ x = 0) (hd : c.derivative.eval₂ ρ x ≠ 0) (hp : p.eval₂ ρ x = 0) :
    ∃ s r : Polynomial F, s.eval₂ ρ x ≠ 0 ∧ s * p = r * c := by
  classical
  obtain ⟨s, hs⟩ := EuclideanDomain.gcd_dvd_left c p
  obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_right c p
  have hg : (EuclideanDomain.gcd c p).eval₂ ρ x = 0 := by
    rw [EuclideanDomain.gcd_eq_gcd_ab, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hc, hp]
    ring
  refine ⟨s, r, ?_, ?_⟩
  · intro h
    apply hd
    rw [hs, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hg, h]
    ring
  · calc s * p = s * (EuclideanDomain.gcd c p * r) := by rw [← hr]
      _ = r * (EuclideanDomain.gcd c p * s) := by ring
      _ = r * c := by rw [← hs]

theorem artin_galois_prop_of_poly_deriv_lem [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω) (π : Ω)
    (h_mem_hyp_1564 : π ∈ E) (nat_deg_lt_fld_2 : π ≠ 0) (h_step_hyp_15080 : O.valuation π < 1)
    (log_height_le_lem_26 : ∀ a ∈ E, a ∈ O → O.valuation a < 1 → a / π ∈ O) (χ : Polynomial Ω) (hm : χ.Monic)
    (hc : ∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) (θ : Ω) (hθ : θ ∈ O) (h0 : χ.eval θ = 0)
    (h1 : O.valuation (χ.derivative.eval θ) = 1) (p : Polynomial Ω) (hp : ∀ i, p.coeff i ∈ E ∧ p.coeff i ∈ O)
    (hlt : O.valuation (p.eval θ) < 1) : ∃ s t : Polynomial Ω, (∀ i, s.coeff i ∈ E ∧ s.coeff i ∈ O) ∧
    (∀ i, t.coeff i ∈ E ∧ t.coeff i ∈ O) ∧ O.valuation (s.eval θ) = 1 ∧ s.eval θ * p.eval θ = π * t.eval θ := by
  classical
  have val_fld_6744 : π ∈ O := (O.valuation_le_one_iff π).1 h_step_hyp_15080.le
  let T : Subring Ω := E.toSubalgebra.toSubring ⊓ O.toSubring
  have matrix_linear_mem_lem_1450 : ∀ {a : Ω}, a ∈ T ↔ a ∈ E ∧ a ∈ O := Iff.rfl
  have h_step_hyp_44680 : ∀ a : T, O.valuation (a : Ω) = 1 → IsUnit a := by
    intro a ha
    have ha0 : (a : Ω) ≠ 0 := by
      intro h
      rw [h, map_zero] at ha
      exact zero_ne_one ha
    have hinv : (a : Ω)⁻¹ ∈ T := matrix_linear_mem_lem_1450.2 ⟨inv_mem (matrix_linear_mem_lem_1450.1 a.2).1,
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, ha, inv_one])⟩
    exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : T) (Subtype.ext (mul_inv_cancel₀ ha0))
  have h_step_hyp_61784 : ∀ a : T, O.valuation (a : Ω) ≤ 1 := fun a => (O.valuation_le_one_iff _).2 (matrix_linear_mem_lem_1450.1 a.2).2
  have : IsLocalRing T := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases (h_step_hyp_61784 a).lt_or_eq with h | h
    · right
      apply h_step_hyp_44680
      have := Valuation.map_one_sub_of_lt O.valuation h
      push_cast
      exact this
    · left
      exact h_step_hyp_44680 a h
  have artin_galois_exists_lem_1018 : ∀ a : T, a ∈ IsLocalRing.maximalIdeal T ↔ O.valuation (a : Ω) < 1 := by
    intro a
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h
      exact (h_step_hyp_61784 a).lt_of_ne (fun he => h (h_step_hyp_44680 a he))
    · intro h hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have h2 : O.valuation ((a * b : T) : Ω) = 1 := by rw [hb]; simp
      have h3 : O.valuation ((a * b : T) : Ω) < 1 := by
        push_cast
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (h_step_hyp_61784 b)) h
      rw [h2] at h3
      exact lt_irrefl _ h3
  let π₀ : T := ⟨π, matrix_linear_mem_lem_1450.2 ⟨h_mem_hyp_1564, val_fld_6744⟩⟩
  have det_exists_lem_30 : ∀ a : T, a ∈ IsLocalRing.maximalIdeal T → π₀ ∣ a := by
    intro a ha
    rw [artin_galois_exists_lem_1018] at ha
    refine ⟨⟨(a : Ω) / π, matrix_linear_mem_lem_1450.2 ⟨div_mem (matrix_linear_mem_lem_1450.1 a.2).1 h_mem_hyp_1564, log_height_le_lem_26 _ (matrix_linear_mem_lem_1450.1 a.2).1 (matrix_linear_mem_lem_1450.1 a.2).2 ha⟩⟩, ?_⟩
    apply Subtype.ext
    show (a : Ω) = π * ((a : Ω) / π)
    field_simp
  let θ' : O := ⟨θ, hθ⟩
  let incl : T →+* O :=
    { toFun := fun a => ⟨a, (matrix_linear_mem_lem_1450.1 a.2).2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let h_step_hyp_61546 : O →+* Ω :=
    { toFun := fun a => a, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let ψ : T →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp incl
  have v1 : ∀ x : O, O.valuation (x : Ω) = 1 ↔ IsLocalRing.residue O x ≠ 0 := by
    intro x
    rw [Ne, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    constructor
    · intro h h'
      rw [h] at h'
      exact lt_irrefl _ h'
    · intro h
      exact le_antisymm (O.valuation_le_one x) (not_lt.1 h)
  have : IsLocalHom ψ := ⟨fun a ha => by
    apply h_step_hyp_44680
    exact (v1 (incl a)).2 ha.ne_zero⟩
  let ρ : IsLocalRing.ResidueField T →+* IsLocalRing.ResidueField O := IsLocalRing.ResidueField.lift ψ
  have hρ : ρ.comp (IsLocalRing.residue T) = (IsLocalRing.residue O).comp incl :=
    IsLocalRing.ResidueField.lift_comp_residue ψ
  have h_step_hyp_30552 : ∀ S : Polynomial T, (S.map T.subtype).eval θ = ((S.eval₂ incl θ' : O) : Ω) := by
    intro S
    have e1 : h_step_hyp_61546.comp incl = T.subtype := RingHom.ext fun _ => rfl
    rw [Polynomial.eval_map, ← e1]
    exact (Polynomial.hom_eval₂ S incl h_step_hyp_61546 θ').symm
  have matrix_linear_eq_of_mvpoly_poly_lem_588 : ∀ S : Polynomial T, IsLocalRing.residue O (S.eval₂ incl θ') =
      (S.map (IsLocalRing.residue T)).eval₂ ρ (IsLocalRing.residue O θ') := by
    intro S
    rw [Polynomial.eval₂_map, hρ, Polynomial.hom_eval₂]
  have convexMeasureDef_830 : ∀ q : Polynomial Ω, (∀ i, q.coeff i ∈ E ∧ q.coeff i ∈ O) → (↑q.coeffs : Set Ω) ⊆ T := by
    intro q hq a ha
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
    exact matrix_linear_mem_lem_1450.2 (hq n)
  let C := χ.toSubring T (convexMeasureDef_830 χ hc)
  let P := p.toSubring T (convexMeasureDef_830 p hp)
  have hC : C.map T.subtype = χ := Polynomial.map_toSubring _ _ _
  have hP : P.map T.subtype = p := Polynomial.map_toSubring _ _ _
  have hc0 : (C.map (IsLocalRing.residue T)).eval₂ ρ (IsLocalRing.residue O θ') = 0 := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_588]
    have : ((C.eval₂ incl θ' : O) : Ω) = 0 := by rw [← h_step_hyp_30552, hC, h0]
    have : C.eval₂ incl θ' = 0 := Subtype.ext this
    rw [this, map_zero]
  have core_arithmetic_exists_lem_828 : (C.map (IsLocalRing.residue T)).derivative.eval₂ ρ (IsLocalRing.residue O θ') ≠ 0 := by
    rw [Polynomial.derivative_map, ← matrix_linear_eq_of_mvpoly_poly_lem_588, ← v1, ← h_step_hyp_30552, ← Polynomial.derivative_map, hC]
    exact h1
  have hp0 : (P.map (IsLocalRing.residue T)).eval₂ ρ (IsLocalRing.residue O θ') = 0 := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_588, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, ← h_step_hyp_30552, hP]
    exact hlt
  obtain ⟨s, r, hs, hsr⟩ := poly_ne_zero_of_deriv_lem _ _ ρ _ _ _ hc0 core_arithmetic_exists_lem_828 hp0
  obtain ⟨S, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective s
  obtain ⟨R, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective r
  have hdvd : Polynomial.C π₀ ∣ S * P - R * C := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    apply det_exists_lem_30
    rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, hsr, sub_self, Polynomial.coeff_zero]
  obtain ⟨U, hU⟩ := hdvd
  have hQ : S * P = R * C + Polynomial.C π₀ * U := by rw [← hU]; ring
  have co : ∀ Z : Polynomial T, ∀ i, (Z.map T.subtype).coeff i ∈ E ∧ (Z.map T.subtype).coeff i ∈ O := by
    intro Z i
    rw [Polynomial.coeff_map]
    exact matrix_linear_mem_lem_1450.1 (Z.coeff i).2
  refine ⟨S.map T.subtype, U.map T.subtype, co S, co U, ?_, ?_⟩
  · rw [h_step_hyp_30552, v1, matrix_linear_eq_of_mvpoly_poly_lem_588]
    exact hs
  · have := congrArg (fun Z : Polynomial T => (Z.map T.subtype).eval θ) hQ
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.eval_mul, Polynomial.eval_add, hC, hP, h0,
      mul_zero, zero_add, Polynomial.map_C, Polynomial.eval_C] at this
    exact this

theorem artin_galois_mem_of_poly_coeff_lem_14 (O : ValuationSubring Ω) (p : Polynomial Ω) (hp : ∀ i, p.coeff i ∈ O)
    (θ : Ω) (hθ : θ ∈ O) : p.eval θ ∈ O := by
  rw [Polynomial.eval_eq_sum_range]
  exact O.toSubring.sum_mem fun i _ => O.toSubring.mul_mem (hp i) (O.toSubring.pow_mem hθ i)

theorem poly_coeff_lt_of_deriv_lem [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω) (π : Ω)
    (h_mem_hyp_1564 : π ∈ E) (nat_deg_lt_fld_2 : π ≠ 0) (h_step_hyp_15080 : O.valuation π < 1)
    (log_height_le_lem_26 : ∀ a ∈ E, a ∈ O → O.valuation a < 1 → a / π ∈ O) (χ : Polynomial Ω) (hm : χ.Monic)
    (hc : ∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) (θ : Ω) (hθ : θ ∈ O) (h0 : χ.eval θ = 0)
    (h1 : O.valuation (χ.derivative.eval θ) = 1) (n : ℕ) : ∀ p : Polynomial Ω,
    (∀ i, p.coeff i ∈ E ∧ p.coeff i ∈ O) → O.valuation π ^ (n + 1) < O.valuation (p.eval θ) →
    ∃ m : ℕ, O.valuation (p.eval θ) = O.valuation π ^ m := by
  induction n with
  | zero =>
    intro p hp hlt
    have hle : O.valuation (p.eval θ) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (artin_galois_mem_of_poly_coeff_lem_14 O p (fun i => (hp i).2) θ hθ)
    rcases hle.lt_or_eq with h | h
    · obtain ⟨s, t, hs, ht, hs1, hst⟩ := artin_galois_prop_of_poly_deriv_lem O E π h_mem_hyp_1564 nat_deg_lt_fld_2 h_step_hyp_15080 log_height_le_lem_26 χ hm hc θ hθ h0 h1 p hp h
      have h_norm_le_hyp_118 : O.valuation (t.eval θ) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (artin_galois_mem_of_poly_coeff_lem_14 O t (fun i => (ht i).2) θ hθ)
      have := congrArg O.valuation hst
      rw [map_mul, map_mul, hs1, one_mul] at this
      rw [this, zero_add, pow_one] at hlt
      exact absurd hlt (not_lt.2 (mul_le_of_le_one_right' h_norm_le_hyp_118))
    · exact ⟨0, by rw [h, pow_zero]⟩
  | succ n ih =>
    intro p hp hlt
    have hle : O.valuation (p.eval θ) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (artin_galois_mem_of_poly_coeff_lem_14 O p (fun i => (hp i).2) θ hθ)
    rcases hle.lt_or_eq with h | h
    · obtain ⟨s, t, hs, ht, hs1, hst⟩ := artin_galois_prop_of_poly_deriv_lem O E π h_mem_hyp_1564 nat_deg_lt_fld_2 h_step_hyp_15080 log_height_le_lem_26 χ hm hc θ hθ h0 h1 p hp h
      have := congrArg O.valuation hst
      rw [map_mul, map_mul, hs1, one_mul] at this
      rw [this, pow_succ'] at hlt
      have prop_fld_54 : O.valuation π ≠ 0 := by simpa using nat_deg_lt_fld_2
      have hlt' : O.valuation π ^ (n + 1) < O.valuation (t.eval θ) := by
        by_contra hc'
        have h2 := not_lt.1 hc'
        exact absurd hlt (not_lt.2 (by gcongr))
      obtain ⟨m, hm'⟩ := ih t ht hlt'
      exact ⟨m + 1, by rw [this, hm', pow_succ']⟩
    · exact ⟨0, by rw [h, pow_zero]⟩

theorem poly_prop_of_deriv_lem [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω) (π : Ω)
    (h_mem_hyp_1564 : π ∈ E) (nat_deg_lt_fld_2 : π ≠ 0) (h_step_hyp_15080 : O.valuation π < 1)
    (log_height_le_lem_26 : ∀ a ∈ E, a ∈ O → O.valuation a < 1 → a / π ∈ O) (h_mem_hyp_368 : ∀ a ∈ E, ∃ j : ℕ, π ^ j * a ∈ O)
    (χ : Polynomial Ω) (hm : χ.Monic)
    (hc : ∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) (θ : Ω) (hθ : θ ∈ O) (h0 : χ.eval θ = 0)
    (h1 : O.valuation (χ.derivative.eval θ) = 1) (hint : IsIntegral E θ) (r : Polynomial E) :
    Polynomial.aeval θ r = 0 ∨ ∃ b ∈ E, O.valuation (Polynomial.aeval θ r) = O.valuation b := by
  classical
  set q := r.map (algebraMap E Ω) with h_step_hyp_4582
  have hq : Polynomial.aeval θ r = q.eval θ := by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have h_ne_zero_hyp_1862 : ∀ i, q.coeff i ∈ E := fun i => by rw [h_step_hyp_4582, Polynomial.coeff_map]; exact (r.coeff i).2
  choose j hj using fun i => h_mem_hyp_368 (q.coeff i) (h_ne_zero_hyp_1862 i)
  set J := ∑ i ∈ Finset.range (q.natDegree + 1), j i with h_log_height_sum_hyp_2
  have val_fld_6744 : π ∈ O := (O.valuation_le_one_iff π).1 h_step_hyp_15080.le
  have matrix_eq_zero_lem_168 : ∀ i, π ^ J * q.coeff i ∈ O := by
    intro i
    by_cases hi : i ≤ q.natDegree
    · have hji : j i ≤ J := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      rw [← Nat.sub_add_cancel hji, pow_add, mul_assoc]
      exact mul_mem (pow_mem val_fld_6744 _) (hj i)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi), mul_zero]; exact O.zero_mem
  set p := Polynomial.C (π ^ J) * q with h_step_hyp_13888
  have hpc : ∀ i, p.coeff i ∈ E ∧ p.coeff i ∈ O := fun i => by
    rw [h_step_hyp_13888, Polynomial.coeff_C_mul]; exact ⟨mul_mem (pow_mem h_mem_hyp_1564 _) (h_ne_zero_hyp_1862 i), matrix_eq_zero_lem_168 i⟩
  have hpe : p.eval θ = π ^ J * q.eval θ := by rw [h_step_hyp_13888, Polynomial.eval_mul, Polynomial.eval_C]
  by_cases hz : q.eval θ = 0
  · left; rw [hq, hz]
  right
  have hy : p.eval θ ≠ 0 := by rw [hpe]; exact mul_ne_zero (pow_ne_zero _ nat_deg_lt_fld_2) hz
  have halg : IsAlgebraic E (p.eval θ) := by
    have h_eq_hyp_8490 : Polynomial.aeval θ r ∈ E⟮θ⟯ := (mem_adjoin_simple_iff E _).2 ⟨r, 1, by simp⟩
    have h2' : π ∈ E⟮θ⟯ := by simpa using (E⟮θ⟯).algebraMap_mem (⟨π, h_mem_hyp_1564⟩ : E)
    have hmem : p.eval θ ∈ E⟮θ⟯ := by rw [hpe, ← hq]; exact mul_mem (pow_mem h2' _) h_eq_hyp_8490
    have := isAlgebraic_adjoin_simple hint
    exact (IntermediateField.isAlgebraic_iff (x := (⟨_, hmem⟩ : E⟮θ⟯))).1 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨n, hn⟩ := val_lt_lem_304 O E π h_mem_hyp_1564 nat_deg_lt_fld_2 h_step_hyp_15080 h_mem_hyp_368 _ hy halg
  obtain ⟨m, hm'⟩ := poly_coeff_lt_of_deriv_lem O E π h_mem_hyp_1564 nat_deg_lt_fld_2 h_step_hyp_15080 log_height_le_lem_26 χ hm hc θ hθ h0 h1 n p hpc hn
  refine ⟨π ^ m / π ^ J, div_mem (pow_mem h_mem_hyp_1564 _) (pow_mem h_mem_hyp_1564 _), ?_⟩
  have prop_fld_54 : O.valuation π ≠ 0 := by simpa using nat_deg_lt_fld_2
  rw [hq, map_div₀, map_pow, map_pow, ← hm', hpe, map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ prop_fld_54)]

theorem artin_galois_prop_of_poly_deriv_lem_2 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω) (v : Place k E)
    (core_arithmetic_eq_lem_15176 : O.comap (algebraMap E Ω) = valDef_28 v) (χ : Polynomial Ω)
    (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) {θ : Ω} (h0 : χ.eval θ = 0)
    (h1 : O.valuation (χ.derivative.eval θ) = 1) : IsValExistsPred116 O (E ⊔ k⟮θ⟯ : IntermediateField k Ω) E := by
  intro a ha
  obtain ⟨π, h_mem_hyp_1564, nat_deg_lt_fld_2, h_step_hyp_15080, log_height_le_lem_26, h_mem_hyp_368⟩ := val_exists_lem_124 O E v core_arithmetic_eq_lem_15176
  have hθ : θ ∈ O := artin_galois_mem_of_poly_coeff_lem_10 O χ hm (fun i => (hc i).2) θ h0
  have hint : IsIntegral E θ := by
    have hl : χ ∈ Polynomial.lifts (algebraMap E Ω) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, (hc n).1⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
    exact ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, h0]⟩
  have hle : (E ⊔ k⟮θ⟯ : IntermediateField k Ω) ≤ (E⟮θ⟯).restrictScalars k := by
    refine sup_le (fun x hx => ?_) ?_
    · rw [IntermediateField.mem_restrictScalars]; simpa using (E⟮θ⟯).algebraMap_mem (⟨x, hx⟩ : E)
    · rw [adjoin_simple_le_iff, IntermediateField.mem_restrictScalars]; exact mem_adjoin_simple_self E θ
  have ha' : a ∈ E⟮θ⟯ := (IntermediateField.mem_restrictScalars _).1 (hle ha)
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff E a).1 ha'
  rcases poly_prop_of_deriv_lem O E π h_mem_hyp_1564 nat_deg_lt_fld_2 h_step_hyp_15080 log_height_le_lem_26 h_mem_hyp_368 χ hm hc θ hθ h0 h1 hint r with h | ⟨b₁, hb₁, e₁⟩
  · exact ⟨0, E.zero_mem, by rw [h, zero_div]⟩
  rcases poly_prop_of_deriv_lem O E π h_mem_hyp_1564 nat_deg_lt_fld_2 h_step_hyp_15080 log_height_le_lem_26 h_mem_hyp_368 χ hm hc θ hθ h0 h1 hint s with h' | ⟨b₂, hb₂, e₂⟩
  · exact ⟨0, E.zero_mem, by rw [h', div_zero]⟩
  exact ⟨b₁ / b₂, E.div_mem hb₁ hb₂, by rw [map_div₀, map_div₀, e₁, e₂]⟩

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_28 [Infinite k] [Algebra k Ω] {σ : Type} (P : MvPolynomial σ Ω) (hP : P ≠ 0) :
    ∃ c : σ → k, eval (fun a => algebraMap k Ω (c a)) P ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hP
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap k Ω))
    (fun _ => Set.infinite_range_of_injective (algebraMap k Ω).injective)
  intro x hx
  choose c hc' using fun i => hx i (Set.mem_univ i)
  have : x = fun a => algebraMap k Ω (c a) := funext fun a => (hc' a).symm
  rw [this, hc c, map_zero]

theorem mvpoly_poly_ne_zero_of_inj_lem {α σ : Type} [Fintype α] [DecidableEq α] (f : α × α → σ) (hf : Function.Injective f) :
    (Matrix.of fun a a' : α => (X (f (a, a')) : MvPolynomial σ Ω)).det ≠ 0 := by
  have h : (Matrix.of fun a a' : α => (X (f (a, a')) : MvPolynomial σ Ω)) =
      (rename f : MvPolynomial (α × α) Ω →ₐ[Ω] MvPolynomial σ Ω).mapMatrix (Matrix.mvPolynomialX α α Ω) := by
    ext a a'
    simp [Matrix.mvPolynomialX]
  rw [h, ← AlgHom.map_det]
  intro h0
  apply Matrix.det_mvPolynomialX_ne_zero α Ω
  apply rename_injective f hf
  rw [h0, map_zero]

theorem mvpoly_poly_ne_zero_of_card_lem_4 [Algebra K Ω] [Fintype ι] (y : ι → Ω) (m : ℕ) (hm : mvpoly_poly_eq_lem_4 K (Set.range y) ≤ m)
    (h : m < Fintype.card ι) : ∃ F : MvPolynomial ι K, F ≠ 0 ∧ aeval y F = 0 := by
  by_contra hc
  push Not at hc
  have hind : AlgebraicIndependent K y := by
    rw [algebraicIndependent_iff]
    intro F hF
    by_contra h0
    exact hc F h0 hF
  let y' : ι → adjoin K (Set.range y) := fun i => ⟨y i, subset_adjoin K _ ⟨i, rfl⟩⟩
  have h_inj_hyp_40 : AlgebraicIndependent K y' := by
    apply AlgebraicIndependent.of_comp (adjoin K (Set.range y)).val
    exact hind
  have h1 := h_inj_hyp_40.cardinalMk_le_trdeg
  have h2 : (Fintype.card ι : Cardinal) ≤ m := by
    rw [← Cardinal.mk_fintype]
    exact h1.trans hm
  exact absurd (Nat.cast_le.mp h2) (not_le.mpr h)

theorem artin_galois_le_lem_544 [Algebra K Ω] (s t : Set Ω) (h : s ⊆ adjoin K t) : mvpoly_poly_eq_lem_4 K s ≤ mvpoly_poly_eq_lem_4 K t := by
  have hle : adjoin K s ≤ adjoin K t := adjoin_le_iff.mpr h
  exact trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)

theorem artin_galois_prop_lem_1882 [Algebra K Ω] (s t : Set Ω) (x : Ω) (hs : ∀ a ∈ s, IsIntegral (Algebra.adjoin K t) a)
    (hx : IsIntegral (Algebra.adjoin K s) x) : IsIntegral (Algebra.adjoin K t) x := by
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hx
  have hle : ∀ a ∈ Algebra.adjoin K s, a ∈ Algebra.adjoin (Algebra.adjoin K t) s := by
    intro a ha
    exact (Algebra.adjoin_le (R := K) (show s ⊆ ((Algebra.adjoin (Algebra.adjoin K t) s).restrictScalars K : Set Ω)
      from Algebra.subset_adjoin)) ha
  let φ := (algebraMap (Algebra.adjoin K s) Ω).codRestrict (Algebra.adjoin (Algebra.adjoin K t) s)
    (fun a => hle a.1 a.2)
  have hB : IsIntegral (Algebra.adjoin (Algebra.adjoin K t) s) x :=
    ⟨p.map φ, matrix_linear_eq_lem_7668.map φ, by rw [Polynomial.eval₂_map]; exact hp⟩
  have : Algebra.IsIntegral (Algebra.adjoin K t) (Algebra.adjoin (Algebra.adjoin K t) s) :=
    Algebra.IsIntegral.adjoin hs
  exact isIntegral_trans x hB

theorem sum_ne_zero_of_mvpoly_poly_lem_12 [Infinite k] [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Fintype ι]
    [DecidableEq ι] (y : ι → Ω) (m : ℕ) (e : ι ↪ Fin m) (P : MvPolynomial (Fin m × ι) Ω) (hP : P ≠ 0) :
    ∃ c : Fin m × ι → k, eval (fun a => algebraMap k Ω (c a)) P ≠ 0 ∧
      ∀ j, IsIntegral (Algebra.adjoin K (Set.range fun a => ∑ i, c (a, i) • y i)) (y j) := by
  set D : MvPolynomial (Fin m × ι) Ω := (Matrix.of fun j j' : ι => (X (e j, j') : MvPolynomial (Fin m × ι) Ω)).det
    with hD
  have hD0 : D ≠ 0 := mvpoly_poly_ne_zero_of_inj_lem (fun p : ι × ι => (e p.1, p.2))
    (fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.injective h.1) h.2)
  obtain ⟨c, hc⟩ := artin_galois_ne_zero_of_mvpoly_poly_lem_28 (k := k) (P * D) (mul_ne_zero hP hD0)
  rw [map_mul] at hc
  refine ⟨c, left_ne_zero_of_mul hc, ?_⟩
  have h_step_hyp_3686 := right_ne_zero_of_mul hc
  set M : Matrix ι ι k := Matrix.of fun j j' => c (e j, j') with hM
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := by
    intro h0
    apply h_step_hyp_3686
    rw [hD, RingHom.map_det]
    have : (RingHom.mapMatrix (MvPolynomial.eval fun a => algebraMap k Ω (c a)))
        (Matrix.of fun j j' : ι => (X (e j, j') : MvPolynomial (Fin m × ι) Ω)) = (algebraMap k Ω).mapMatrix M := by
      ext j j'
      simp [hM]
    rw [this, ← RingHom.map_det, h0, map_zero]
  have h_step_hyp_13844 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6)
  intro j
  set A := Algebra.adjoin K (Set.range fun a => ∑ i, c (a, i) • y i) with hA
  have hmem : y j ∈ A := by
    have hy : y j = ∑ j'', M⁻¹ j j'' • ∑ i, c (e j'', i) • y i := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      have h1 : ∀ i, (∑ j'', M⁻¹ j j'' * c (e j'', i)) = (1 : Matrix ι ι k) j i := by
        intro i
        rw [← h_step_hyp_13844, Matrix.mul_apply]
        rfl
      simp_rw [h1, Matrix.one_apply, ite_smul, one_smul, zero_smul]
      simp
    rw [hy]
    refine Subalgebra.sum_mem _ fun j'' _ => ?_
    rw [← IsScalarTower.algebraMap_smul K]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun a => ∑ i, c (a, i) • y i) (e j''))) _
  exact isIntegral_algebraMap (R := A) (x := (⟨y j, hmem⟩ : A))

theorem coeff_nat_deg_le_of_poly_lem_50 (R σ : Type) [CommRing R] (g : σ → Polynomial R) (hg : ∀ i, (g i).natDegree ≤ 1)
    (α : σ → ℕ) (s : Finset σ) :
    (∏ i ∈ s, g i ^ α i).natDegree ≤ ∑ i ∈ s, α i ∧
      (∏ i ∈ s, g i ^ α i).coeff (∑ i ∈ s, α i) = ∏ i ∈ s, ((g i).coeff 1) ^ α i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hp : (g a ^ α a).natDegree ≤ α a := by
      simpa using Polynomial.natDegree_pow_le_of_le (α a) (hg a)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    have := Polynomial.coeff_pow_of_natDegree_le (m := α a) (hg a)
    simp only [mul_one] at this
    rw [this]

theorem tot_deg_ne_zero_of_mvpoly_poly_lem_6 {σ : Type} (F : MvPolynomial σ K) (hF : F ≠ 0) :
    homogeneousComponent F.totalDegree F ≠ 0 := by
  classical
  have coeff_ne_zero_of_val_lem : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; exact hF (support_eq_empty.mp h)
  obtain ⟨α, hα, hmax⟩ := F.support.exists_max_image (fun s : σ →₀ ℕ => s.sum fun _ e => e) coeff_ne_zero_of_val_lem
  have hd : (α.sum fun _ e => e) = F.totalDegree :=
    le_antisymm (le_totalDegree hα) (Finset.sup_le fun s hs => hmax s hs)
  intro h
  have := congrArg (fun p : MvPolynomial σ K => p.coeff α) h
  simp only [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at this
  split_ifs at this with IsPolyCoeffNatDegLePred6
  · exact (mem_support_iff.mp hα) this
  · exact IsPolyCoeffNatDegLePred6 (by rw [← hd, Finsupp.degree_apply]; rfl)

theorem artin_galois_ne_of_mvpoly_poly_lem_2 [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Fintype ι] [DecidableEq ι]
    (y : ι → Ω) (ideal_zmod_eventually_lem : ι) (F : MvPolynomial ι K) (hF : aeval y F = 0) (b : ι → k) (polynomial_rings_eq_lem_496 : b ideal_zmod_eventually_lem ≠ 0)
    (hb : eval (fun i => algebraMap k K (b i)) (homogeneousComponent F.totalDegree F) ≠ 0) (j : ι) :
    IsIntegral (Algebra.adjoin K (Set.range fun i : {i // i ≠ ideal_zmod_eventually_lem} => b ideal_zmod_eventually_lem • y i - b i • y ideal_zmod_eventually_lem)) (y j) := by
  classical
  set A := Algebra.adjoin K (Set.range fun i : {i // i ≠ ideal_zmod_eventually_lem} => b ideal_zmod_eventually_lem • y i - b i • y ideal_zmod_eventually_lem) with hA
  have hw : ∀ i, b ideal_zmod_eventually_lem • y i - b i • y ideal_zmod_eventually_lem ∈ A := by
    intro i
    by_cases h : i = ideal_zmod_eventually_lem
    · subst h; simp
    · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
  have hAK : ∀ c : K, algebraMap A Ω (algebraMap K A c) = algebraMap K Ω c := fun c =>
    (IsScalarTower.algebraMap_apply K A Ω c).symm
  have h_le_hyp_14978 : ∀ c : k, algebraMap K Ω (algebraMap k K c) = algebraMap k Ω c := fun c =>
    (IsScalarTower.algebraMap_apply k K Ω c).symm
  have hk : ∀ c : k, IsIntegral A (algebraMap k Ω c) := by
    intro c; rw [← h_le_hyp_14978, ← hAK]; exact isIntegral_algebraMap
  set d := F.totalDegree with hd
  set h_step_hyp_62784 := algebraMap k K (b ideal_zmod_eventually_lem) with h_eq_hyp_1922
  set l := algebraMap k Ω (b ideal_zmod_eventually_lem) with hl
  let g : ι → Polynomial A := fun i =>
    Polynomial.C ⟨_, hw i⟩ + Polynomial.C (algebraMap K A (algebraMap k K (b i))) * Polynomial.X
  have hg1 : ∀ i, (g i).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have matrix_linear_mem_lem_2216 : ∀ i, (g i).coeff 1 = algebraMap K A (algebraMap k K (b i)) := by
    intro i; simp [g]
  have h_step_hyp_15664 : ∀ i, Polynomial.aeval (y ideal_zmod_eventually_lem) (g i) = l * y i := by
    intro i
    simp only [g, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hAK, h_le_hyp_14978, hl]
    simp only [Algebra.smul_def]
    change algebraMap k Ω (b ideal_zmod_eventually_lem) * y i - algebraMap k Ω (b i) * y ideal_zmod_eventually_lem + _ = _
    rw [Subalgebra.algebraMap_eq] at *
    ring
  let r : (ι →₀ ℕ) → A := fun α => algebraMap K A (F.coeff α * h_step_hyp_62784 ^ (d - ∑ i, α i))
  let G : Polynomial A := ∑ α ∈ F.support, Polynomial.C (r α) * ∏ i, g i ^ α i
  have hle : ∀ α ∈ F.support, ∑ i, α i ≤ d := by
    intro α hα
    have := le_totalDegree hα
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have IsPolyCoeffNatDegLePred6 : G.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (coeff_nat_deg_le_of_poly_lem_50 A ι g hg1 α Finset.univ).1.trans (hle α hα)
  have hcoeff : G.coeff d = algebraMap K A (eval (fun i => algebraMap k K (b i)) (homogeneousComponent d F)) := by
    rw [homogeneousComponent_apply, map_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Polynomial.coeff_C_mul, Finsupp.degree_eq_sum]
    split_ifs with hα'
    · have h2 := (coeff_nat_deg_le_of_poly_lem_50 A ι g hg1 α Finset.univ).2
      rw [hα'] at h2
      rw [h2, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [r, hα', Nat.sub_self, pow_zero, mul_one, matrix_linear_mem_lem_2216, map_mul, map_prod, map_pow]
    · have hlt : ∑ i, α i < d := lt_of_le_of_ne (hle α hα) hα'
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((coeff_nat_deg_le_of_poly_lem_50 A ι g hg1 α Finset.univ).1.trans_lt hlt), mul_zero]
  have hF' : ∑ α ∈ F.support, algebraMap K Ω (F.coeff α) * ∏ i, y i ^ α i = 0 := by
    rw [← hF, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  have heval : Polynomial.aeval (y ideal_zmod_eventually_lem) G = 0 := by
    have : Polynomial.aeval (y ideal_zmod_eventually_lem) G = l ^ d * ∑ α ∈ F.support, algebraMap K Ω (F.coeff α) * ∏ i, y i ^ α i := by
      simp only [G, map_sum, map_mul, map_prod, map_pow, Polynomial.aeval_C, h_step_hyp_15664, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have deriv_coeff_nat_deg_le_lem_6 : l ^ d = l ^ (d - ∑ i, α i) * l ^ (∑ i, α i) := by
        rw [← pow_add, Nat.sub_add_cancel (hle α hα)]
      simp only [r, hAK, map_mul, map_pow, h_eq_hyp_1922, h_le_hyp_14978, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, deriv_coeff_nat_deg_le_lem_6]
      ring
    rw [this, hF', mul_zero]
  set u := eval (fun i => algebraMap k K (b i)) (homogeneousComponent d F) with hu
  have hunit : IsUnit (algebraMap K A u) := (IsUnit.mk0 u hb).map (algebraMap K A)
  have h0 : IsIntegral A (y ideal_zmod_eventually_lem) := by
    refine ⟨Polynomial.C ((hunit.unit⁻¹ : Aˣ) : A) * G, ?_, ?_⟩
    · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
        ((Polynomial.natDegree_C_mul_le _ _).trans IsPolyCoeffNatDegLePred6) ?_
      rw [Polynomial.coeff_C_mul, hcoeff]
      exact hunit.val_inv_mul
    · rw [← Polynomial.aeval_def, map_mul, heval, mul_zero]
  have hj : y j = algebraMap k Ω (b ideal_zmod_eventually_lem)⁻¹ * ((b ideal_zmod_eventually_lem • y j - b j • y ideal_zmod_eventually_lem) + algebraMap k Ω (b j) * y ideal_zmod_eventually_lem) := by
    rw [Algebra.smul_def, Algebra.smul_def, sub_add_cancel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ polynomial_rings_eq_lem_496, map_one,
      one_mul]
  rw [hj]
  exact (hk _).mul ((isIntegral_algebraMap (x := (⟨_, hw j⟩ : A))).add ((hk _).mul h0))

theorem mvpoly_poly_sum_ne_lem [Algebra k Ω] [Fintype ι] [DecidableEq ι] (m : ℕ) (ideal_zmod_eventually_lem : ι)
    (P : MvPolynomial (Fin m × ι) Ω) (w : (Fin m × {i // i ≠ ideal_zmod_eventually_lem}) ⊕ ι → k) :
    eval (fun x => algebraMap k Ω (w x)) (bind₁ (fun v : Fin m × ι =>
      if h : v.2 = ideal_zmod_eventually_lem then -∑ i' : {i // i ≠ ideal_zmod_eventually_lem}, X (Sum.inl (v.1, i')) * X (Sum.inr (i' : ι))
      else (X (Sum.inr ideal_zmod_eventually_lem) * X (Sum.inl (v.1, ⟨v.2, h⟩)) :
        MvPolynomial ((Fin m × {i // i ≠ ideal_zmod_eventually_lem}) ⊕ ι) Ω)) P) =
    eval (fun v : Fin m × ι => algebraMap k Ω
        (if h : v.2 = ideal_zmod_eventually_lem then -∑ i', w (Sum.inl (v.1, i')) * w (Sum.inr (i' : ι))
          else w (Sum.inr ideal_zmod_eventually_lem) * w (Sum.inl (v.1, ⟨v.2, h⟩)))) P := by
  rw [eval, eval₂Hom_bind₁, eval]
  congr 2
  funext v
  by_cases h : v.2 = ideal_zmod_eventually_lem
  · simp [h]
  · simp [h]

theorem sum_ne_of_mvpoly_poly_lem [Infinite k] [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Fintype ι]
    [DecidableEq ι] (m : ℕ) (ideal_zmod_eventually_lem : ι) (e : Fin m ↪ {i // i ≠ ideal_zmod_eventually_lem}) (P : MvPolynomial (Fin m × ι) Ω) (hP : P ≠ 0)
    (G : MvPolynomial ι K) (hG : G ≠ 0) : ∃ b : ι → k, b ideal_zmod_eventually_lem ≠ 0 ∧ eval (fun i => algebraMap k K (b i)) G ≠ 0 ∧
      ∃ c' : Fin m × {i // i ≠ ideal_zmod_eventually_lem} → k, eval (fun v : Fin m × ι => algebraMap k Ω
        (if h : v.2 = ideal_zmod_eventually_lem then -∑ i', c' (v.1, i') * b i' else b ideal_zmod_eventually_lem * c' (v.1, ⟨v.2, h⟩))) P ≠ 0 := by
  classical
  let f : Fin m × Fin m → Fin m × ι := fun p => (p.1, (e p.2).1)
  have hfi : Function.Injective f := by
    rintro ⟨a, a'⟩ ⟨a₁, a₁'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [e.injective (Subtype.ext h2)]
  let D : MvPolynomial (Fin m × ι) Ω := (Matrix.of fun a a' : Fin m => (X (f (a, a')) : MvPolynomial (Fin m × ι) Ω)).det
  have hD : D ≠ 0 := mvpoly_poly_ne_zero_of_inj_lem f hfi
  obtain ⟨c, hc⟩ := artin_galois_ne_zero_of_mvpoly_poly_lem_28 (k := k) (P * D) (mul_ne_zero hP hD)
  rw [map_mul] at hc
  have hPc := left_ne_zero_of_mul hc
  have h_step_hyp_3686 := right_ne_zero_of_mul hc
  let M : Matrix (Fin m) (Fin m) k := Matrix.of fun a a' => c (a, (e a').1)
  have h_step_hyp_44440 : (eval fun a => algebraMap k Ω (c a)) D = algebraMap k Ω M.det := by
    simp only [D]
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext a a'
    simp [M, f]
  have hM : M.det ≠ 0 := by
    intro h0
    apply h_step_hyp_3686
    rw [h_step_hyp_44440, h0, map_zero]
  let s : Fin m → k := Matrix.mulVec M⁻¹ (fun a => -c (a, ideal_zmod_eventually_lem))
  have hs : Matrix.mulVec M s = fun a => -c (a, ideal_zmod_eventually_lem) := by
    simp only [s, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
      Matrix.one_mulVec]
  let matrix_linear_eq_lem_4104 : ι → k := fun i => if i = ideal_zmod_eventually_lem then 1 else ∑ a', if (e a').1 = i then s a' else 0
  have key : ∀ a, ∑ i' : {i // i ≠ ideal_zmod_eventually_lem}, c (a, ↑i') * matrix_linear_eq_lem_4104 ↑i' = -c (a, ideal_zmod_eventually_lem) := by
    intro a
    have hb : ∀ i' : {i // i ≠ ideal_zmod_eventually_lem}, matrix_linear_eq_lem_4104 ↑i' = ∑ a', if (e a').1 = ↑i' then s a' else 0 := by
      intro i'
      simp [matrix_linear_eq_lem_4104, i'.2]
    simp_rw [hb]
    rw [← congrFun hs a]
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp_rw [← Subtype.ext_iff]
    rw [Finset.sum_ite_eq]
    simp
  let ψ : Fin m × ι → MvPolynomial ((Fin m × {i // i ≠ ideal_zmod_eventually_lem}) ⊕ ι) Ω := fun v =>
    if h : v.2 = ideal_zmod_eventually_lem then -∑ i' : {i // i ≠ ideal_zmod_eventually_lem}, X (Sum.inl (v.1, i')) * X (Sum.inr (i' : ι))
    else X (Sum.inr ideal_zmod_eventually_lem) * X (Sum.inl (v.1, ⟨v.2, h⟩))
  let R := bind₁ ψ P
  have hR : R ≠ 0 := by
    intro h0
    have h1 := mvpoly_poly_sum_ne_lem m ideal_zmod_eventually_lem P (Sum.elim (fun p => c (p.1, p.2.1)) matrix_linear_eq_lem_4104)
    change (eval _) R = _ at h1
    rw [h0, map_zero] at h1
    apply hPc
    rw [h1]
    congr 2
    funext v
    obtain ⟨a, i⟩ := v
    congr 1
    by_cases h : i = ideal_zmod_eventually_lem
    · subst h
      simp only [↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
      rw [key a, neg_neg]
    · simp [h, matrix_linear_eq_lem_4104]
  let G' : MvPolynomial ((Fin m × {i // i ≠ ideal_zmod_eventually_lem}) ⊕ ι) Ω := rename Sum.inr (map (algebraMap K Ω) G)
  have hG' : G' ≠ 0 := by
    intro h0
    apply hG
    apply map_injective (algebraMap K Ω) (algebraMap K Ω).injective
    apply rename_injective Sum.inr Sum.inr_injective
    simpa [G'] using h0
  obtain ⟨w, hw⟩ := artin_galois_ne_zero_of_mvpoly_poly_lem_28 (k := k) (R * G' * X (Sum.inr ideal_zmod_eventually_lem))
    (mul_ne_zero (mul_ne_zero hR hG') (X_ne_zero _))
  rw [map_mul, map_mul] at hw
  have h_step_hyp_28538 := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hwG := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have h_ideal_mem_hyp_12 := right_ne_zero_of_mul hw
  refine ⟨fun i => w (Sum.inr i), ?_, ?_, fun p => w (Sum.inl p), ?_⟩
  · intro h0
    apply h_ideal_mem_hyp_12
    simp [h0]
  · intro h0
    apply hwG
    simp only [G', eval_rename, eval_map]
    have := congrArg (algebraMap K Ω) h0
    rw [map_zero, eval, coe_eval₂Hom, eval₂_comp_left] at this
    rw [← this, RingHom.comp_id]
    congr 1
    funext i
    simp [IsScalarTower.algebraMap_apply k K Ω]
  · have h1 := mvpoly_poly_sum_ne_lem m ideal_zmod_eventually_lem P w
    rw [← h1]
    exact h_step_hyp_28538

theorem sum_ne_zero_of_mvpoly_poly_lem_8 [Infinite k] [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] (n : ℕ) :
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = n → ∀ (y : κ → Ω) (m : ℕ),
      mvpoly_poly_eq_lem_4 K (Set.range y) ≤ m → ∀ P : MvPolynomial (Fin m × κ) Ω, P ≠ 0 →
      ∃ c : Fin m × κ → k, eval (fun a => algebraMap k Ω (c a)) P ≠ 0 ∧
        ∀ j, IsIntegral (Algebra.adjoin K (Set.range fun a => ∑ i, c (a, i) • y i)) (y j) := by
  induction n with
  | zero =>
    intro κ _ _ hκ y m hm P hP
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin m) (by simp [hκ])
    exact sum_ne_zero_of_mvpoly_poly_lem_12 y m e P hP
  | succ n ih =>
    intro κ _ _ hκ y m hm P hP
    by_cases hle : Fintype.card κ ≤ m
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin m) (by simpa using hle)
      exact sum_ne_zero_of_mvpoly_poly_lem_12 y m e P hP
    push Not at hle
    obtain ⟨F, hF0, hF⟩ := mvpoly_poly_ne_zero_of_card_lem_4 y m hm hle
    have coeff_ne_zero_of_val_lem : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨ideal_zmod_eventually_lem⟩ := coeff_ne_zero_of_val_lem
    have hcard : Fintype.card {i // i ≠ ideal_zmod_eventually_lem} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := {i // i ≠ ideal_zmod_eventually_lem})
      (by rw [hcard, Fintype.card_fin]; omega)
    obtain ⟨b, polynomial_rings_eq_lem_496, hbG, c0, hc0⟩ := sum_ne_of_mvpoly_poly_lem (k := k) (K := K) m ideal_zmod_eventually_lem e' P hP _ (tot_deg_ne_zero_of_mvpoly_poly_lem_6 F hF0)
    let y' : {i // i ≠ ideal_zmod_eventually_lem} → Ω := fun i => b ideal_zmod_eventually_lem • y i - b i • y ideal_zmod_eventually_lem
    have hy' : mvpoly_poly_eq_lem_4 K (Set.range y') ≤ m := by
      refine le_trans (artin_galois_le_lem_544 _ _ ?_) hm
      rintro _ ⟨i, rfl⟩
      have h1 : y i ∈ adjoin K (Set.range y) := subset_adjoin K _ ⟨i, rfl⟩
      have h2 : y ideal_zmod_eventually_lem ∈ adjoin K (Set.range y) := subset_adjoin K _ ⟨ideal_zmod_eventually_lem, rfl⟩
      show b ideal_zmod_eventually_lem • y i - b i • y ideal_zmod_eventually_lem ∈ _
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k K Ω,
        IsScalarTower.algebraMap_apply k K Ω]
      exact sub_mem (mul_mem (IntermediateField.algebraMap_mem _ _) h1) (mul_mem (IntermediateField.algebraMap_mem _ _) h2)
    let PolynomialRingsNs1260 : MvPolynomial (Fin m × {i // i ≠ ideal_zmod_eventually_lem}) Ω := bind₁ (fun v : Fin m × κ =>
      (if h : v.2 = ideal_zmod_eventually_lem then -∑ i' : {i // i ≠ ideal_zmod_eventually_lem}, C (algebraMap k Ω (b i'.1)) * X (v.1, i')
      else C (algebraMap k Ω (b ideal_zmod_eventually_lem)) * X (v.1, ⟨v.2, h⟩) : MvPolynomial (Fin m × {i // i ≠ ideal_zmod_eventually_lem}) Ω)) P
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ c' : Fin m × {i // i ≠ ideal_zmod_eventually_lem} → k, eval (fun a => algebraMap k Ω (c' a)) PolynomialRingsNs1260 =
        eval (fun v : Fin m × κ => algebraMap k Ω
          (if h : v.2 = ideal_zmod_eventually_lem then -∑ i', c' (v.1, i') * b i' else b ideal_zmod_eventually_lem * c' (v.1, ⟨v.2, h⟩))) P := by
      intro c'
      simp only [PolynomialRingsNs1260, eval, eval₂Hom_bind₁]
      congr 1
      congr 1
      funext v
      split_ifs with h
      · simp [map_sum, mul_comm]
      · simp [mul_comm]
    have hPb : PolynomialRingsNs1260 ≠ 0 := fun h => hc0 (by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, h, map_zero])
    obtain ⟨c', h_step_hyp_62324, h_step_hyp_55382⟩ := ih {i // i ≠ ideal_zmod_eventually_lem} hcard y' m hy' PolynomialRingsNs1260 hPb
    refine ⟨fun v => if h : v.2 = ideal_zmod_eventually_lem then -∑ i', c' (v.1, i') * b i' else b ideal_zmod_eventually_lem * c' (v.1, ⟨v.2, h⟩),
      by rwa [← matrix_linear_eq_of_mvpoly_poly_lem_12], ?_⟩
    have hz : (Set.range fun a => ∑ i, (fun v : Fin m × κ =>
        if h : v.2 = ideal_zmod_eventually_lem then -∑ i', c' (v.1, i') * b i' else b ideal_zmod_eventually_lem * c' (v.1, ⟨v.2, h⟩)) (a, i) • y i) =
        Set.range fun a => ∑ i', c' (a, i') • y' i' := by
      congr 1
      funext a
      rw [Fintype.sum_eq_add_sum_subtype_ne _ ideal_zmod_eventually_lem]
      simp only [y']
      simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul, mul_comm]
      rw [Finset.sum_congr rfl (fun x _ => ite_eq_right x.2)]
      abel
    intro j
    rw [hz]
    exact artin_galois_prop_lem_1882 (Set.range y') _ (y j) (by rintro _ ⟨i, rfl⟩; exact h_step_hyp_55382 i)
      (artin_galois_ne_of_mvpoly_poly_lem_2 y ideal_zmod_eventually_lem F hF b polynomial_rings_eq_lem_496 hbG j)

theorem mvpoly_poly_exists_lem_94 [Infinite k] [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Fintype ι] (y : ι → Ω)
    (m : ℕ) (hm : mvpoly_poly_eq_lem_4 K (Set.range y) = m) (P : MvPolynomial (Fin m × ι) Ω) (hP : P ≠ 0) :
    ∃ c : Fin m × ι → k, eval (fun a => algebraMap k Ω (c a)) P ≠ 0 ∧
      ∀ j, IsIntegral (Algebra.adjoin K (Set.range fun a => ∑ i, c (a, i) • y i)) (y j) := by
  classical
  exact sum_ne_zero_of_mvpoly_poly_lem_8 (k := k) (Fintype.card ι) ι rfl y m (le_of_eq hm) P hP

theorem tendsto_ncard_le_lem (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) (hyperfilter ℕ) (nhds 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat c).mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

theorem artin_galois_prop_of_ncard_lem (s s' : Set ℕ) (c : ℕ) (h : ArtinGaloisNs1422 s')
    (hle : ∀ n, (s ∩ Set.Iio n).ncard ≤ (s' ∩ Set.Iio n).ncard + c) : ArtinGaloisNs1422 s := by
  unfold ArtinGaloisNs1422 at *
  have h2 := h.add (tendsto_ncard_le_lem (c : ℝ))
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
  show _ ≤ _ / _ + _ / _
  rw [← add_div]
  gcongr
  rw [← Nat.cast_add]
  exact (Nat.cast_le (α := ℝ)).mpr (hle n)

theorem ncard_abs_le_lem_42 : ArtinGaloisNs1422 (∅ : Set ℕ) := by
  unfold ArtinGaloisNs1422
  simp

theorem ncard_abs_le_lem_12 (s : Set ℕ) (b n : ℕ) :
    ({m | m + b ∈ s} ∩ Set.Iio n).ncard ≤ (s ∩ Set.Iio n).ncard + b := by
  have hinj : Function.Injective (fun m : ℕ => m + b) := add_left_injective b
  rw [← Set.ncard_image_of_injective ({m | m + b ∈ s} ∩ Set.Iio n) hinj]
  calc ((fun m : ℕ => m + b) '' ({m | m + b ∈ s} ∩ Set.Iio n)).ncard
      ≤ ((s ∩ Set.Iio n) ∪ ↑(Finset.Ico n (n + b))).ncard := by
        apply Set.ncard_le_ncard
        · rintro _ ⟨m, ⟨hm1, matrix_linear_eq_zero_lem_508⟩, rfl⟩
          simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hm1 matrix_linear_eq_zero_lem_508
          by_cases hmn : m + b < n
          · exact Or.inl ⟨hm1, hmn⟩
          · right
            simp only [Finset.coe_Ico, Set.mem_Ico]
            omega
        · exact ((Set.finite_Iio n).inter_of_right s).union (Finset.finite_toSet _)
    _ ≤ (s ∩ Set.Iio n).ncard + (↑(Finset.Ico n (n + b)) : Set ℕ).ncard := Set.ncard_union_le _ _
    _ = (s ∩ Set.Iio n).ncard + b := by rw [Set.ncard_coe_finset, Nat.card_Ico]; omega

theorem ncard_abs_le_lem_6 (s : Set ℕ) (b n : ℕ) :
    (s ∩ Set.Iio n).ncard ≤ ({m | m + b ∈ s} ∩ Set.Iio n).ncard + b := by
  have hinj : Function.Injective (fun m : ℕ => m + b) := add_left_injective b
  calc (s ∩ Set.Iio n).ncard
      ≤ ((fun m : ℕ => m + b) '' ({m | m + b ∈ s} ∩ Set.Iio n) ∪ ↑(Finset.range b)).ncard := by
        apply Set.ncard_le_ncard
        · rintro x ⟨hx1, hx2⟩
          simp only [Set.mem_Iio] at hx2
          by_cases hxb : x < b
          · right
            simpa using hxb
          · left
            refine ⟨x - b, ⟨?_, ?_⟩, ?_⟩
            · show x - b + b ∈ s
              rwa [Nat.sub_add_cancel (by omega)]
            · show x - b < n
              omega
            · show x - b + b = x
              omega
        · exact (((Set.finite_Iio n).inter_of_right _).image _).union (Finset.finite_toSet _)
    _ ≤ ((fun m : ℕ => m + b) '' ({m | m + b ∈ s} ∩ Set.Iio n)).ncard
          + (↑(Finset.range b) : Set ℕ).ncard := Set.ncard_union_le _ _
    _ = ({m | m + b ∈ s} ∩ Set.Iio n).ncard + b := by
        rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]

theorem ArtinGaloisNs1422.mono {s s' : Set ℕ} (h : ArtinGaloisNs1422 s') (hs : s ⊆ s') : ArtinGaloisNs1422 s :=
  artin_galois_prop_of_ncard_lem s s' 0 h (fun n => by
    simpa using Set.ncard_le_ncard (Set.inter_subset_inter_left _ hs) ((Set.finite_Iio n).inter_of_right s'))
theorem ArtinGaloisNs1422.convex_measure_prop_of_measurable_lem {s s' : Set ℕ} (h : ArtinGaloisNs1422 s) (h' : ArtinGaloisNs1422 s') : ArtinGaloisNs1422 (s ∪ s') := by
  unfold ArtinGaloisNs1422 at *
  have h2 := h.add h'
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
  show _ ≤ _ / _ + _ / _
  rw [← add_div]
  gcongr
  rw [Set.union_inter_distrib_right]
  rw [← Nat.cast_add]
  exact (Nat.cast_le (α := ℝ)).mpr (Set.ncard_union_le _ _)
theorem ArtinGaloisNs1422.ncard_eq_lem_2 {s : Set ℕ} (h : s.Finite) : ArtinGaloisNs1422 s :=
  artin_galois_prop_of_ncard_lem s ∅ s.ncard ncard_abs_le_lem_42 (fun n => by
    simpa using Set.ncard_le_ncard Set.inter_subset_left h)
theorem tendsto_ncard_eq_lem : ¬ ArtinGaloisNs1422 Set.univ := by
  intro h
  unfold ArtinGaloisNs1422 at h
  have h1 : Tendsto (fun n : ℕ => ((Set.univ ∩ Set.Iio n).ncard : ℝ) / n) (hyperfilter ℕ) (nhds 1) := by
    apply tendsto_const_nhds.congr'
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), 1 ≤ n :=
      Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
        (eventually_ge_atTop 1)
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with n hn
    rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm
  exact zero_ne_one (tendsto_nhds_unique h h1)
theorem ncard_abs_sum_iff_lem (s : Set ℕ) (b : ℕ) : ArtinGaloisNs1422 {n | n + b ∈ s} ↔ ArtinGaloisNs1422 s :=
  ⟨fun h => artin_galois_prop_of_ncard_lem s _ b h (ncard_abs_le_lem_6 s b),
   fun h => artin_galois_prop_of_ncard_lem _ s b h (ncard_abs_le_lem_12 s b)⟩
open Classical in
theorem ncard_sum_mem_lem (t : Set ℕ) (N : ℕ) :
    (t ∩ Set.Iio N).ncard = ∑ n ∈ Finset.range N, if n ∈ t then 1 else 0 := by
  have e : t ∩ Set.Iio N = ↑((Finset.range N).filter (· ∈ t)) := by
    ext n; simp [and_comm]
  rw [e, Set.ncard_coe_finset, Finset.card_filter]

open Classical in
theorem sum_le_lem_1566 (s : Set ℕ) (M n : ℕ) :
    (∑ i ∈ Finset.range M, if n + i ∈ s then 1 else 0) ≤
      1 + ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j, if n + i ∈ s ∧ n + j ∈ s then 1 else 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases hM : n + M ∈ s
    · have e : (∑ i ∈ Finset.range M, if n + i ∈ s ∧ n + M ∈ s then 1 else 0) =
          ∑ i ∈ Finset.range M, if n + i ∈ s then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hM]
      rw [e, if_pos hM]
      omega
    · have e : (∑ i ∈ Finset.range M, if n + i ∈ s ∧ n + M ∈ s then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hM]
      rw [e, if_neg hM]
      omega

open Classical in
theorem sum_le_lem_1374 (s : Set ℕ) (i N : ℕ) :
    (∑ n ∈ Finset.range N, if n ∈ s then 1 else 0) ≤ i + ∑ n ∈ Finset.range N, if n + i ∈ s then 1 else 0 := by
  calc (∑ n ∈ Finset.range N, if n ∈ s then 1 else 0)
      ≤ ∑ n ∈ Finset.range (i + N), if n ∈ s then 1 else 0 :=
        Finset.sum_le_sum_of_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
    _ = (∑ n ∈ Finset.range i, if n ∈ s then 1 else 0) + ∑ n ∈ Finset.range N, if i + n ∈ s then 1 else 0 :=
        Finset.sum_range_add _ _ _
    _ ≤ i + ∑ n ∈ Finset.range N, if n + i ∈ s then 1 else 0 := by
        gcongr
        · calc (∑ n ∈ Finset.range i, if n ∈ s then 1 else 0) ≤ ∑ n ∈ Finset.range i, 1 :=
                Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
            _ = i := by simp
        · simp [add_comm]

theorem ncard_abs_sum_le_lem_10 (s : Set ℕ) (M N : ℕ) :
    M * (s ∩ Set.Iio N).ncard ≤ M * M + N +
      ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j, ({n | n + i ∈ s ∧ n + j ∈ s} ∩ Set.Iio N).ncard := by
  classical
  simp only [ncard_sum_mem_lem, Set.mem_setOf_eq]
  have h2 : (∑ i ∈ Finset.range M, ∑ n ∈ Finset.range N, if n + i ∈ s then 1 else 0) ≤ N +
      ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j, ∑ n ∈ Finset.range N,
        if n + i ∈ s ∧ n + j ∈ s then 1 else 0 := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ n ∈ Finset.range N, (1 + ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j,
          if n + i ∈ s ∧ n + j ∈ s then 1 else 0) := Finset.sum_le_sum fun n _ => sum_le_lem_1566 s M n
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have h3 : ∑ i ∈ Finset.range M, i ≤ M * M :=
    (Finset.sum_le_sum fun i hi => (Finset.mem_range.1 hi).le).trans (by simp)
  calc M * (∑ n ∈ Finset.range N, if n ∈ s then 1 else 0)
      = ∑ i ∈ Finset.range M, (∑ n ∈ Finset.range N, if n ∈ s then 1 else 0) := by simp
    _ ≤ ∑ i ∈ Finset.range M, (i + ∑ n ∈ Finset.range N, if n + i ∈ s then 1 else 0) :=
        Finset.sum_le_sum fun i _ => sum_le_lem_1374 s i N
    _ = (∑ i ∈ Finset.range M, i) + ∑ i ∈ Finset.range M, ∑ n ∈ Finset.range N, if n + i ∈ s then 1 else 0 :=
        Finset.sum_add_distrib
    _ ≤ M * M + (N + ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j, ∑ n ∈ Finset.range N,
          if n + i ∈ s ∧ n + j ∈ s then 1 else 0) := add_le_add h3 h2
    _ = _ := by ring

theorem ncard_abs_eventually_lem {s : Set ℕ} (h : ¬ ArtinGaloisNs1422 s) : ∃ b, 0 < b ∧ ¬ ArtinGaloisNs1422 {n | n ∈ s ∧ n + b ∈ s} := by
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_exists, not_and, not_not] at coeff_ne_zero_of_val_lem
  unfold ArtinGaloisNs1422 at h
  rw [Metric.tendsto_nhds] at h
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ¬ ∀ᶠ N in (hyperfilter ℕ : Filter ℕ),
      dist (((s ∩ Set.Iio N).ncard : ℝ) / N) 0 < ε := by
    simpa only [not_forall, exists_prop] using h
  have hs : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ε ≤ ((s ∩ Set.Iio N).ncard : ℝ) / N := by
    rw [← Ultrafilter.eventually_not] at hε'
    refine hε'.mono fun N hN => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
    exact not_lt.1 hN
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
  have h_le_hyp_2612 : 3 ≤ (M : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hM; linarith
  have h_le_hyp_6800 : (0 : ℝ) < (M : ℝ) * M + 1 := by positivity
  set δ : ℝ := 1 / ((M : ℝ) * M + 1) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have h_le_hyp_9014 : (M : ℝ) * M * δ ≤ 1 := by
    have e : ((M : ℝ) * M + 1) * δ = 1 := by rw [h_step_hyp_59250]; field_simp
    nlinarith
  have h_step_hyp_18170 : ∀ i j, i < j → ArtinGaloisNs1422 {n | n + i ∈ s ∧ n + j ∈ s} := fun i j hij => by
    have := (ncard_abs_sum_iff_lem {n | n ∈ s ∧ n + (j - i) ∈ s} i).2 (coeff_ne_zero_of_val_lem (j - i) (by omega))
    have e : {n | n + i ∈ {n | n ∈ s ∧ n + (j - i) ∈ s}} = {n | n + i ∈ s ∧ n + j ∈ s} := by
      ext n
      simp only [Set.mem_setOf_eq]
      rw [show n + i + (j - i) = n + j by omega]
    rwa [e] at this
  have hP : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∀ j ∈ Finset.range M, ∀ i ∈ Finset.range j,
      (({n | n + i ∈ s ∧ n + j ∈ s} ∩ Set.Iio N).ncard : ℝ) / N < δ := by
    rw [Filter.eventually_all_finset]
    intro j _
    rw [Filter.eventually_all_finset]
    intro i hi
    refine ((Metric.tendsto_nhds.1 (h_step_hyp_18170 i j (Finset.mem_range.1 hi))) δ hδ).mono fun N hN => ?_
    rw [Real.dist_eq, sub_zero] at hN
    exact (abs_lt.1 hN).2
  have h_eq_hyp_6070 : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), M * M < N :=
    hyperfilter_le_cofinite (by rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop _)
  obtain ⟨N, hsN, hPN, h_not_hyp_78⟩ := (hs.and (hP.and h_eq_hyp_6070)).exists
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h_le_hyp_4398 : (M : ℝ) * M < N := by exact_mod_cast h_not_hyp_78
  have key : (M : ℝ) * (s ∩ Set.Iio N).ncard ≤ M * M + N + ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j,
      (({n | n + i ∈ s ∧ n + j ∈ s} ∩ Set.Iio N).ncard : ℝ) := by
    exact_mod_cast ncard_abs_sum_le_lem_10 s M N
  have hsum : (∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j,
      (({n | n + i ∈ s ∧ n + j ∈ s} ∩ Set.Iio N).ncard : ℝ)) ≤ N := by
    calc _ ≤ ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j, δ * N :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => by
            have := hPN j hj i hi
            rw [div_lt_iff₀ hN] at this
            linarith
      _ ≤ ∑ j ∈ Finset.range M, (M : ℝ) * (δ * N) := Finset.sum_le_sum fun j hj => by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.mem_range.1 hj).le
      _ = (M : ℝ) * M * δ * N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 1 * N := by gcongr
      _ = N := one_mul _
  have hc : ε * N ≤ ((s ∩ Set.Iio N).ncard : ℝ) := by rwa [le_div_iff₀ hN] at hsN
  have h1 : 3 * (N : ℝ) ≤ M * ε * N := by nlinarith
  have h2 : (M : ℝ) * ε * N ≤ M * (s ∩ Set.Iio N).ncard := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M)
  linarith
theorem ConvexMeasureStruct94 {s : Set ℕ} (h : ¬ ArtinGaloisNs1422 s) : ∃ W : Ultrafilter ℕ, s ∈ W ∧ ∀ s', ArtinGaloisNs1422 s' → s' ∉ W := by
  let G : Filter ℕ :=
    { sets := {t | ArtinGaloisNs1422 (s \ t)}
      univ_sets := by
        show ArtinGaloisNs1422 (s \ Set.univ)
        rw [Set.sdiff_univ]
        exact ArtinGaloisNs1422.ncard_eq_lem_2 Set.finite_empty
      sets_of_superset := by
        intro a b ha hab
        exact ArtinGaloisNs1422.mono ha (Set.sdiff_subset_sdiff_right hab)
      inter_sets := by
        intro a b ha hb
        show ArtinGaloisNs1422 (s \ (a ∩ b))
        rw [Set.sdiff_inter]
        exact ArtinGaloisNs1422.convex_measure_prop_of_measurable_lem ha hb }
  have hG : G.NeBot := by
    rw [Filter.neBot_iff]
    intro he
    have : (∅ : Set ℕ) ∈ G := Filter.empty_mem_iff_bot.mpr he
    apply h
    have h2 : ArtinGaloisNs1422 (s \ ∅) := this
    rwa [Set.sdiff_empty] at h2
  refine ⟨Ultrafilter.of G, ?_, ?_⟩
  · apply Ultrafilter.of_le G
    show ArtinGaloisNs1422 (s \ s)
    rw [Set.sdiff_self]
    exact ArtinGaloisNs1422.ncard_eq_lem_2 Set.finite_empty
  · intro s' hs' hW
    have hc : s'ᶜ ∉ Ultrafilter.of G := fun hc => (Ultrafilter.compl_mem_iff_notMem.mp hc) hW
    apply hc
    apply Ultrafilter.of_le G
    show ArtinGaloisNs1422 (s \ s'ᶜ)
    rw [Set.sdiff_compl]
    exact ArtinGaloisNs1422.mono hs' Set.inter_subset_right
theorem ideal_prime_abs_le_lem_2 {R : Type} [CommRing R] [IsNoetherianRing R] (p : ℕ → Ideal R) (hp : ∀ u, (p u).IsPrime)
    (s : Set ℕ) (hs : ¬ ArtinGaloisNs1422 s) : ∃ Y : Ideal R, Y.IsPrime ∧ ¬ ArtinGaloisNs1422 {u | u ∈ s ∧ Y ≤ p u} ∧
      ∀ g ∉ Y, ArtinGaloisNs1422 {u | u ∈ s ∧ Y ≤ p u ∧ g ∈ p u} := by
  classical
  obtain ⟨Y, hY, hmax⟩ := set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
    {I : Ideal R | ¬ ArtinGaloisNs1422 {u | u ∈ s ∧ I ≤ p u}} ⟨⊥, fun h => hs (h.mono fun u hu => ⟨hu, bot_le⟩)⟩
  have hY' : ¬ ArtinGaloisNs1422 {u | u ∈ s ∧ Y ≤ p u} := hY
  have key : ∀ g ∉ Y, ArtinGaloisNs1422 {u | u ∈ s ∧ Y ≤ p u ∧ g ∈ p u} := by
    intro g hg
    by_contra hn
    have hmem : Y ⊔ Ideal.span {g} ∈ {I : Ideal R | ¬ ArtinGaloisNs1422 {u | u ∈ s ∧ I ≤ p u}} := by
      intro h
      apply hn
      refine h.mono ?_
      rintro u ⟨hu, h_mem_hyp_1758, hgu⟩
      exact ⟨hu, sup_le h_mem_hyp_1758 ((Ideal.span_singleton_le_iff_mem _).mpr hgu)⟩
    have hlt : Y < Y ⊔ Ideal.span {g} := by
      refine lt_of_le_of_ne le_sup_left fun h => hg ?_
      rw [h]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)
    exact hmax _ hmem hlt
  refine ⟨Y, ⟨?_, ?_⟩, hY', key⟩
  · rintro rfl
    apply hY'
    apply ArtinGaloisNs1422.ncard_eq_lem_2
    convert Set.finite_empty
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, top_le_iff, not_and]
    intro _ h
    exact (hp u).ne_top h
  · intro a b hab
    by_contra hn
    obtain ⟨ha, hb⟩ := not_or.mp hn
    apply hY'
    refine (ArtinGaloisNs1422.convex_measure_prop_of_measurable_lem (key a ha) (key b hb)).mono ?_
    rintro u ⟨hu, h_mem_hyp_1758⟩
    rcases (hp u).mem_or_mem (h_mem_hyp_1758 hab) with h | h
    · exact Or.inl ⟨hu, h_mem_hyp_1758, h⟩
    · exact Or.inr ⟨hu, h_mem_hyp_1758, h⟩
theorem artin_galois_mem_of_ideal_lem_36 {R : Type} [CommRing R] (φ : R →+* R) (p : ℕ → Ideal R)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) (g : R) (u b : ℕ) (hg : g ∈ p u) : φ^[b] g ∈ p (u + b) := by
  induction b with
  | zero => simpa using hg
  | succ b ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    have h : φ^[b] g ∈ (p (u + b + 1)).comap φ := by rw [hφ]; exact ih
    exact Ideal.mem_comap.mp h
theorem ideal_prime_abs_exists_lem {R : Type} [CommRing R] [IsNoetherianRing R] (φ : R →+* R) (p : ℕ → Ideal R)
    (hp : ∀ u, (p u).IsPrime) (hφ : ∀ u, (p (u + 1)).comap φ = p u) : ∃ (Y : Ideal R) (b : ℕ), Y.IsPrime ∧ 0 < b ∧
      (∀ g ∈ Y, φ^[b] g ∈ Y) ∧ ¬ ArtinGaloisNs1422 {u | Y ≤ p u} ∧ ∀ g ∉ Y, ArtinGaloisNs1422 {u | Y ≤ p u ∧ g ∈ p u} := by
  obtain ⟨Y, hY, h_eq_hyp_6426, h_step_hyp_47216⟩ := ideal_prime_abs_le_lem_2 p hp Set.univ tendsto_ncard_eq_lem
  have h_not_hyp_6 : ¬ ArtinGaloisNs1422 {u | Y ≤ p u} := by simpa using h_eq_hyp_6426
  have h_le_hyp_6196 : ∀ g ∉ Y, ArtinGaloisNs1422 {u | Y ≤ p u ∧ g ∈ p u} := fun g hg => by simpa using h_step_hyp_47216 g hg
  obtain ⟨b, hb, hrec⟩ := ncard_abs_eventually_lem h_not_hyp_6
  refine ⟨Y, b, hY, hb, ?_, h_not_hyp_6, h_le_hyp_6196⟩
  intro g hg
  by_contra hng
  apply hrec
  have hT := (ncard_abs_sum_iff_lem {v | Y ≤ p v ∧ φ^[b] g ∈ p v} b).mpr (h_le_hyp_6196 _ hng)
  refine ArtinGaloisNs1422.mono hT ?_
  rintro u ⟨hu, combinatoricsGraphDef_132⟩
  exact ⟨combinatoricsGraphDef_132, artin_galois_mem_of_ideal_lem_36 φ p hφ g u b (hu hg)⟩

end
end ArtinGaloisNs3042
