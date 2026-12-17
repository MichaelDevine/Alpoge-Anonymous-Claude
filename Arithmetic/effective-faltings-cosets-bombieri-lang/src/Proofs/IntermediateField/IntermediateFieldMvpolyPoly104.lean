module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace46

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2500
open MvPolynomial

private lemma of_poly_eval_lem {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {p : Polynomial R} {y : S} (hp : p.eval₂ (algebraMap R S) y = 0) (hu : IsUnit p.leadingCoeff) :
    IsIntegral R y := by
  have h1 : IsIntegral R (algebraMap R S p.leadingCoeff * y) :=
    (algebraMap R S).isIntegralElem_leadingCoeff_mul p y hp
  obtain ⟨u, hu⟩ := hu
  have h2 : y = algebraMap R S ↑u⁻¹ * (algebraMap R S p.leadingCoeff * y) := by
    rw [← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]
  rw [h2]
  exact isIntegral_algebraMap.mul h1

private lemma alg_hom_eq_of_poly_aeval_lem_5 {E K : Type} [Field E] [IsAlgClosed E] [Field K]
    [Algebra E K] {q : Polynomial E} (hq : q ≠ 0) {y : K} (hy : Polynomial.aeval y q = 0) :
    ∃ r, algebraMap E K r = y := by
  have hi : IsIntegral E y := (show IsAlgebraic E y from ⟨q, hq, hy⟩).isIntegral
  exact RingHom.mem_range.mp (minpoly.mem_range_of_degree_eq_one E y
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hi)))

private lemma localization_alg_hom_of_ring_hom_lem_2 {R P : Type} [CommRing R] [CommRing P] (f : R →+* P) (r x : R) :
    Localization.awayMap f r (algebraMap R (Localization.Away r) x) =
      algebraMap P (Localization.Away (f r)) (f x) :=
  IsLocalization.map_eq _ _

section
variable (E : Type) {Ω γ ι : Type} [Field E] [Field Ω] [Algebra E Ω] (W : γ ⊕ ι → Ω) (U : Finset γ)
  (T : Finset ι)

private abbrev AuxStruct9 := MvPolynomial (γ ⊕ ι) E ⧸ RingHom.ker (aeval (R := E) W)

private abbrev mvpolyIdealRingHomDef_22 : MvPolynomial (U ⊕ T) E →+* AuxStruct9 E W :=
  (Ideal.Quotient.mk _).comp
    (rename (Sum.map Subtype.val Subtype.val) : MvPolynomial (U ⊕ T) E →ₐ[E] MvPolynomial (γ ⊕ ι) E).toRingHom

private abbrev Loc (a : MvPolynomial (U ⊕ T) E) := Localization.Away (mvpolyIdealRingHomDef_22 E W U T a)

end

private lemma mvpoly_alg_hom_iff_of_poly_lem {E Ω γ ι : Type} [Field E] [Field Ω] [Algebra E Ω]
    [Fintype γ] [Fintype ι] (W : γ ⊕ ι → Ω) (c : γ → E) (x : ι → E) (U : Finset γ) (T : Finset ι)
    (aux_sym_6589 : AlgebraicIndependent E (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t)))
    (aux_sym_2720 : AuxNs2546 E W (Sum.elim c x))
    (hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W (.inl u)).toRingHom (W (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0)
    (hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom (W (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra E D) (Θ : MvPolynomial (γ ⊕ ι) E →ₐ[E] D)
      (s : MvPolynomial (γ ⊕ ι) E), Θ s ≠ 0 ∧ (∀ y, ∃ t n, y * Θ s ^ n = Θ t) ∧
      (∀ t, aeval W t = 0 → Θ t = 0) ∧ (∀ t, Θ t = 0 → aeval (Sum.elim c x) t = 0) ∧
      (∀ r : MvPolynomial (U ⊕ T) E, Θ (rename (Sum.map Subtype.val Subtype.val) r) = 0 ↔
        aeval (Sum.elim (fun u : U => C (c u)) (X : T → MvPolynomial T E)) r = 0) := by
  classical
  choose aux_sym_5374 hPL h_step_28573 using hinl
  choose aux_sym_2937 hPR h_step_23759 using hinr
  have h_step_10076 : W ∘ Sum.map Subtype.val Subtype.val =
      Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t) := by
    funext k; cases k <;> rfl
  have hce : Sum.elim c x ∘ Sum.map (Subtype.val : U → γ) (Subtype.val : T → ι) =
      Sum.elim (fun u : U => c u) fun t : T => x t := by
    funext k; cases k <;> rfl
  obtain ⟨a, hacx, h_step_40507, hdR⟩ : ∃ a : MvPolynomial (U ⊕ T) E,
      aeval (Sum.elim (fun u : U => c u) fun t : T => x t) a ≠ 0 ∧
      (∀ j, rename (Sum.inl : U → U ⊕ T) (aux_sym_5374 j).leadingCoeff ∣ a) ∧ ∀ i, (aux_sym_2937 i).leadingCoeff ∣ a := by
    refine ⟨(∏ j, rename (Sum.inl : U → U ⊕ T) (aux_sym_5374 j).leadingCoeff) * ∏ i, (aux_sym_2937 i).leadingCoeff, ?_,
      fun j => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _,
      fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _⟩
    rw [map_mul, map_prod, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun i _ => h_step_23759 i)
    rw [aeval_rename]
    exact h_step_28573 j
  have ha : a ≠ 0 := by rintro rfl; exact hacx (map_zero _)
  obtain ⟨κ, hκ, h_step_39479⟩ : ∃ κ : AuxStruct9 E W →ₐ[E] Ω, Function.Injective κ ∧
      ∀ t, κ (Ideal.Quotient.mk _ t) = aeval W t :=
    ⟨Ideal.kerLiftAlg (aeval (R := E) W), Ideal.kerLiftAlg_injective _, fun t => Ideal.kerLiftAlg_mk _ _⟩
  have h_step_21145 : ∀ q, κ (mvpolyIdealRingHomDef_22 E W U T q) =
      aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t)) q := by
    intro q
    rw [mvpolyIdealRingHomDef_22, RingHom.comp_apply]
    rw [h_step_39479]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [aeval_rename, h_step_10076]
  have hg0 : Function.Injective (mvpolyIdealRingHomDef_22 E W U T) := by
    intro q₁ q₂ h
    have h' := congrArg κ h
    rw [h_step_21145, h_step_21145] at h'
    exact aux_sym_6589 h'
  haveI : (RingHom.ker (aeval (R := E) W)).IsPrime := RingHom.ker_isPrime _
  haveI : IsDomain (AuxStruct9 E W) := Ideal.Quotient.isDomain _
  have hga : mvpolyIdealRingHomDef_22 E W U T a ≠ 0 := (map_ne_zero_iff _ hg0).mpr ha
  haveI : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  haveI : IsDomain (Loc E W U T a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hga)
  haveI : IsIntegrallyClosed (Localization.Away a) :=
    isIntegrallyClosed_of_isLocalization (R := MvPolynomial (U ⊕ T) E) (S := Localization.Away a)
      (M := Submonoid.powers a) (hM := powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  letI : Algebra (Localization.Away a) (Loc E W U T a) :=
    (Localization.awayMap (mvpolyIdealRingHomDef_22 E W U T) a).toAlgebra
  have hcomm : ∀ r, algebraMap (Localization.Away a) (Loc E W U T a) (algebraMap _ _ r) =
      algebraMap (AuxStruct9 E W) (Loc E W U T a) (mvpolyIdealRingHomDef_22 E W U T r) := fun r => by
    rw [RingHom.algebraMap_toAlgebra]
    exact localization_alg_hom_of_ring_hom_lem_2 _ _ _
  have hgB : Function.Injective (algebraMap (Localization.Away a) (Loc E W U T a)) :=
    Localization.awayMap_injective_iff.mpr fun z hz =>
      ⟨0, by rw [pow_zero, one_mul]; exact hg0 (hz.trans (map_zero _).symm)⟩
  haveI : FaithfulSMul (Localization.Away a) (Loc E W U T a) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hgB
  have aux_sym_5102 : ∀ (p : Polynomial (MvPolynomial (U ⊕ T) E)) (k : γ ⊕ ι),
      p.eval₂ (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom (W k) = 0 →
      p.eval₂ (mvpolyIdealRingHomDef_22 E W U T) (Ideal.Quotient.mk _ (X k)) = 0 := by
    intro p k hp
    apply hκ
    have h := Polynomial.hom_eval₂ p (mvpolyIdealRingHomDef_22 E W U T) (κ : AuxStruct9 E W →+* Ω) (Ideal.Quotient.mk _ (X k))
    have h1 : (κ : AuxStruct9 E W →+* Ω).comp (mvpolyIdealRingHomDef_22 E W U T) =
        (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom :=
      RingHom.ext fun q => h_step_21145 q
    have h2 : (κ : AuxStruct9 E W →+* Ω) (Ideal.Quotient.mk _ (X k)) = W k := by
      rw [RingHom.coe_coe, h_step_39479, aeval_X]
    rw [h1, h2, hp] at h
    rw [map_zero]
    exact h
  have h_step_53873 : ∀ i, (aux_sym_2937 i).eval₂ (mvpolyIdealRingHomDef_22 E W U T) (Ideal.Quotient.mk _ (X (.inr i))) = 0 :=
    fun i => aux_sym_5102 _ _ (hPR i)
  have h_step_6557 : ∀ j, ((aux_sym_5374 j).map (rename (Sum.inl : U → U ⊕ T)).toRingHom).eval₂ (mvpolyIdealRingHomDef_22 E W U T)
      (Ideal.Quotient.mk _ (X (.inl j))) = 0 := by
    intro j
    refine aux_sym_5102 _ _ ?_
    rw [Polynomial.eval₂_map]
    have h : (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom.comp
        (rename (Sum.inl : U → U ⊕ T)).toRingHom = (aeval fun u : U => W (.inl u)).toRingHom :=
      RingHom.ext fun q => by
        rw [RingHom.comp_apply]
        exact aeval_rename (R := E) _ _ _
    rw [h]
    exact hPL j
  have h_step_24416 : ∀ j, (aux_sym_5374 j).leadingCoeff ≠ 0 := fun j h => h_step_28573 j (by rw [h, map_zero])
  have hunit : ∀ r : MvPolynomial (U ⊕ T) E, r ∣ a → IsUnit (algebraMap _ (Localization.Away a) r) :=
    fun r hr => isUnit_of_dvd_unit (map_dvd _ hr) (IsLocalization.Away.algebraMap_isUnit a)
  have h_step_39360 : ∀ (p : Polynomial (MvPolynomial (U ⊕ T) E)) (k : γ ⊕ ι),
      p.eval₂ (mvpolyIdealRingHomDef_22 E W U T) (Ideal.Quotient.mk _ (X k)) = 0 → p.leadingCoeff ∣ a →
      IsIntegral (Localization.Away a)
        (algebraMap (AuxStruct9 E W) (Loc E W U T a) (Ideal.Quotient.mk _ (X k))) := by
    intro p k hp hd
    have hu := hunit _ hd
    refine of_poly_eval_lem (p := p.map (algebraMap _ (Localization.Away a))) ?_ ?_
    · rw [Polynomial.eval₂_map]
      have h : (algebraMap (Localization.Away a) (Loc E W U T a)).comp (algebraMap _ _) =
          (algebraMap (AuxStruct9 E W) (Loc E W U T a)).comp (mvpolyIdealRingHomDef_22 E W U T) := RingHom.ext hcomm
      rw [h, ← Polynomial.hom_eval₂, hp, map_zero]
    · rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hu.ne_zero]
  have h_step_49556 : ∀ b : AuxStruct9 E W,
      IsIntegral (Localization.Away a) (algebraMap (AuxStruct9 E W) (Loc E W U T a) b) := by
    intro b
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction t using MvPolynomial.induction_on with
    | C r =>
      have h : (Ideal.Quotient.mk _ (C r) : AuxStruct9 E W) = mvpolyIdealRingHomDef_22 E W U T (C r) := by
        simp [mvpolyIdealRingHomDef_22]
      rw [h, ← hcomm]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
    | mul_X p k hp =>
      rw [map_mul, map_mul]
      refine hp.mul ?_
      cases k with
      | inl j =>
        refine h_step_39360 _ _ (h_step_6557 j) ?_
        rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero]
        · exact h_step_40507 j
        · exact (map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).mpr (h_step_24416 j)
      | inr i => exact h_step_39360 _ _ (h_step_53873 i) (hdR i)
  haveI : Algebra.IsIntegral (Localization.Away a) (Loc E W U T a) := ⟨fun w => by
    obtain ⟨⟨b, s, n, rfl⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (mvpolyIdealRingHomDef_22 E W U T a)) w
    dsimp only
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    refine (h_step_49556 b).mul ?_
    have h : IsLocalization.mk' (Loc E W U T a) (1 : AuxStruct9 E W)
        (⟨mvpolyIdealRingHomDef_22 E W U T a ^ n, n, rfl⟩ : Submonoid.powers (mvpolyIdealRingHomDef_22 E W U T a)) =
        algebraMap (Localization.Away a) (Loc E W U T a)
          (IsLocalization.mk' _ (1 : MvPolynomial (U ⊕ T) E)
            (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)) := by
      rw [IsLocalization.mk'_eq_iff_eq_mul]
      change algebraMap (AuxStruct9 E W) (Loc E W U T a) 1 =
        _ * algebraMap (AuxStruct9 E W) (Loc E W U T a) (mvpolyIdealRingHomDef_22 E W U T a ^ n)
      rw [map_one, ← map_pow, ← hcomm, ← map_mul]
      erw [IsLocalization.mk'_spec]
      rw [map_one, map_one]
    rw [h]
    exact isIntegral_algebraMap⟩
  let aux_sym_2052 : AuxStruct9 E W →ₐ[E] E :=
    Ideal.Quotient.liftₐ _ (aeval (R := E) (Sum.elim c x)) fun q hq => aux_sym_2720 q (RingHom.mem_ker.mp hq)
  have h_step_43690 : ∀ t, aux_sym_2052 (Ideal.Quotient.mk _ t) = aeval (Sum.elim c x) t := fun t => rfl
  have h_step_55898 : ∀ r, aux_sym_2052 (mvpolyIdealRingHomDef_22 E W U T r) = aeval (Sum.elim (fun u : U => c u) fun t : T => x t) r := by
    intro r
    rw [mvpolyIdealRingHomDef_22, RingHom.comp_apply, h_step_43690]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [aeval_rename, hce]
  have h_step_16479 : IsUnit ((aux_sym_2052 : AuxStruct9 E W →+* E) (mvpolyIdealRingHomDef_22 E W U T a)) := by
    rw [isUnit_iff_ne_zero, RingHom.coe_coe, h_step_55898]
    exact hacx
  let ψ : Loc E W U T a →+* E := IsLocalization.Away.lift (mvpolyIdealRingHomDef_22 E W U T a) h_step_16479
  have hψ : ∀ b, ψ (algebraMap (AuxStruct9 E W) (Loc E W U T a) b) = aux_sym_2052 b := fun b =>
    IsLocalization.Away.lift_eq _ h_step_16479 b
  have h_step_13476 : ∀ r : MvPolynomial (U ⊕ T) E, ψ (algebraMap (Localization.Away a) (Loc E W U T a) (algebraMap _ _ r)) =
      aeval (Sum.elim (fun u : U => c u) fun t : T => x t) r := by
    intro r
    rw [hcomm, hψ, h_step_55898]
  haveI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  let ev : MvPolynomial (U ⊕ T) E →ₐ[E] MvPolynomial T E :=
    aeval (Sum.elim (fun u : U => C (c u)) X)
  have aux_sym_398 : ∀ r, aeval (fun t : T => x t) (ev r) =
      aeval (Sum.elim (fun u : U => c u) fun t : T => x t) r := by
    intro r
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext k
    cases k <;> simp
  let aux_sym_551 : MvPolynomial (U ⊕ T) E →+* FractionRing (MvPolynomial T E) :=
    (algebraMap _ _).comp ev.toRingHom
  have h_step_30991 : ∀ r, aux_sym_551 r = 0 ↔ ev r = 0 := fun r =>
    map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial T E) (FractionRing (MvPolynomial T E)))
  have h_step_48452 : IsUnit (aux_sym_551 a) := by
    rw [isUnit_iff_ne_zero, Ne, h_step_30991]
    intro h
    apply hacx
    rw [← aux_sym_398, h, map_zero]
  let χ : Localization.Away a →+* FractionRing (MvPolynomial T E) := IsLocalization.Away.lift a h_step_48452
  have hχ : ∀ r : MvPolynomial (U ⊕ T) E, χ (algebraMap _ _ r) = aux_sym_551 r := fun r => IsLocalization.Away.lift_eq _ h_step_48452 r
  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  have hle : RingHom.ker χ ≤ (RingHom.ker ψ).under (Localization.Away a) := by
    intro z hz
    rw [RingHom.mem_ker] at hz
    show ψ (algebraMap (Localization.Away a) (Loc E W U T a) z) = 0
    obtain ⟨⟨y, s, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) z
    dsimp only at hz ⊢
    have h1 := IsLocalization.mk'_spec (Localization.Away a) y (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)
    have h2 : aux_sym_551 y = 0 := by
      have h := congrArg χ h1
      rw [map_mul, hz, zero_mul, hχ] at h
      exact h.symm
    have h3 : aeval (Sum.elim (fun u : U => c u) fun t : T => x t) y = 0 := by
      rw [← aux_sym_398, (h_step_30991 y).mp h2, map_zero]
    have h4 := congrArg (fun w => ψ (algebraMap (Localization.Away a) (Loc E W U T a) w)) h1
    simp only [map_mul, h_step_13476, h3, map_pow] at h4
    exact (mul_eq_zero.mp h4).resolve_right (pow_ne_zero _ hacx)
  obtain ⟨P, hPQ, hP, h_step_24241⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := RingHom.ker χ)
    (q := (RingHom.ker ψ).under (Localization.Away a)) (RingHom.ker ψ) hle
  haveI := hP
  let Θ : MvPolynomial (γ ⊕ ι) E →ₐ[E] Loc E W U T a ⧸ P :=
    (Ideal.Quotient.mkₐ E P).comp
      ((IsScalarTower.toAlgHom E (AuxStruct9 E W) (Loc E W U T a)).comp (Ideal.Quotient.mkₐ E _))
  have hΘ : ∀ t, Θ t = 0 ↔
      algebraMap (AuxStruct9 E W) (Loc E W U T a) (Ideal.Quotient.mk _ t) ∈ P := fun t =>
    Ideal.Quotient.eq_zero_iff_mem
  have h_step_34539 : ∀ r, Θ (rename (Sum.map Subtype.val Subtype.val) r) = 0 ↔
      aeval (Sum.elim (fun u : U => C (c u)) (X : T → MvPolynomial T E)) r = 0 := by
    intro r
    rw [hΘ]
    change algebraMap (AuxStruct9 E W) (Loc E W U T a) (mvpolyIdealRingHomDef_22 E W U T r) ∈ P ↔ _
    rw [← hcomm, ← h_step_30991, ← hχ r, ← RingHom.mem_ker, h_step_24241.over]
    rfl
  have aux_sym_5181 : ∀ t, aeval W t = 0 → Θ t = 0 := by
    intro t ht
    rw [hΘ, Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ht), map_zero]
    exact P.zero_mem
  have hspec : ∀ t, Θ t = 0 → aeval (Sum.elim c x) t = 0 := by
    intro t ht
    have h := RingHom.mem_ker.mp (hPQ ((hΘ t).mp ht))
    rw [hψ, h_step_43690] at h
    exact h
  have hs : Θ (rename (Sum.map Subtype.val Subtype.val) a) ≠ 0 := by
    rw [Ne, h_step_34539, ← h_step_30991]
    exact h_step_48452.ne_zero
  have hgen : ∀ y, ∃ t n, y * Θ (rename (Sum.map Subtype.val Subtype.val) a) ^ n = Θ t := by
    intro y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨b, s, n, rfl⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (mvpolyIdealRingHomDef_22 E W U T a)) w
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨t, n, ?_⟩
    have h1 := IsLocalization.mk'_spec (Loc E W U T a) (Ideal.Quotient.mk _ t)
      (⟨mvpolyIdealRingHomDef_22 E W U T a ^ n, n, rfl⟩ : Submonoid.powers (mvpolyIdealRingHomDef_22 E W U T a))
    have h2 := congrArg (Ideal.Quotient.mk P) h1
    rw [map_mul] at h2
    have h3 : Θ (rename (Sum.map Subtype.val Subtype.val) a) ^ n =
        Ideal.Quotient.mk P (algebraMap (AuxStruct9 E W) (Loc E W U T a) (mvpolyIdealRingHomDef_22 E W U T a ^ n)) := by
      rw [map_pow, map_pow]
      rfl
    dsimp only
    rw [h3]
    exact h2
  exact ⟨_, inferInstance, inferInstance, inferInstance, Θ, _, hs, hgen, aux_sym_5181, hspec, h_step_34539⟩

private lemma intermediate_field_localization_eq_of_mvpoly_lem {E Ω γ ι D : Type} [Field E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    [CommRing D] [IsDomain D] [Algebra E D] (W : γ ⊕ ι → Ω) (c : γ → E) (x : ι → E) (U : Finset γ)
    (T : Finset ι)
    (hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W (.inl u)).toRingHom (W (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0)
    (hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom (W (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0)
    (h_step_11630 : MvPolynomial (γ ⊕ ι) E →ₐ[E] D) (s : MvPolynomial (γ ⊕ ι) E) (hs : h_step_11630 s ≠ 0)
    (hgen : ∀ y, ∃ t n, y * h_step_11630 s ^ n = h_step_11630 t) (aux_sym_5181 : ∀ t, aeval W t = 0 → h_step_11630 t = 0)
    (hspec : ∀ t, h_step_11630 t = 0 → aeval (Sum.elim c x) t = 0)
    (h_step_34539 : ∀ r : MvPolynomial (U ⊕ T) E, h_step_11630 (rename (Sum.map Subtype.val Subtype.val) r) = 0 ↔
      aeval (Sum.elim (fun u : U => C (c u)) (X : T → MvPolynomial T E)) r = 0) :
    ∃ h_step_30717 : ι → FractionRing D,
      AuxNs2546 E W (Sum.elim (fun j => algebraMap E (FractionRing D) (c j)) h_step_30717) ∧
        IntermediateField.adjoin E (Set.range h_step_30717) = ⊤ ∧ IsTranscendenceBasis E (fun t : T => h_step_30717 t) ∧
        AuxNs2546 E h_step_30717 x := by
  classical
  choose aux_sym_5374 hPL h_step_28573 using hinl
  choose aux_sym_2937 hPR h_step_23759 using hinr
  have h_step_10076 : W ∘ Sum.map Subtype.val Subtype.val =
      Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t) := by
    funext k; cases k <;> rfl
  let Θ : MvPolynomial (γ ⊕ ι) E →ₐ[E] FractionRing D :=
    (IsScalarTower.toAlgHom E D (FractionRing D)).comp h_step_11630
  have h0 : ∀ t, Θ t = 0 ↔ h_step_11630 t = 0 := fun t =>
    map_eq_zero_iff (algebraMap D (FractionRing D)) (IsFractionRing.injective D _)
  have hC : ∀ r, Θ (C r) = algebraMap E (FractionRing D) r := fun r => Θ.commutes r
  have aux_sym_398 : ∀ r : MvPolynomial (U ⊕ T) E,
      aeval (fun t : T => x t) (aeval (Sum.elim (fun u : U => C (c u)) (X : T → MvPolynomial T E)) r) =
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) r := by
    intro r
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext k
    cases k <;> simp
  have aux_sym_5102 : ∀ {σ : Type} (p : Polynomial (MvPolynomial σ E))
      (f : MvPolynomial σ E →ₐ[E] MvPolynomial (γ ⊕ ι) E) (k : γ ⊕ ι),
      p.eval₂ ((aeval (R := E) W).toRingHom.comp f.toRingHom) (W k) = 0 →
        p.eval₂ (Θ.toRingHom.comp f.toRingHom) (Θ (X k)) = 0 := by
    intro σ p f k hp
    have h := Polynomial.hom_eval₂ p f.toRingHom (aeval (R := E) W).toRingHom (X k)
    have hX : (aeval (R := E) W).toRingHom (X k) = W k := aeval_X _ _
    rw [hX, hp] at h
    have h' := Polynomial.hom_eval₂ p f.toRingHom Θ.toRingHom (X k)
    exact h'.symm.trans ((h0 _).mpr (aux_sym_5181 _ h))
  have hU : ∀ u : U, Θ (X (.inl u)) = algebraMap E _ (c u) := by
    intro u
    have h := (h_step_34539 (X (.inl u) - C (c u))).mpr (by simp)
    rw [map_sub, rename_X, rename_C] at h
    have h' := (h0 _).mpr h
    rw [map_sub, hC, sub_eq_zero] at h'
    exact h'
  have hL : ∀ j, Θ (X (.inl j)) = algebraMap E _ (c j) := by
    intro j
    have h_step_35653 : Θ.comp (rename fun u : U => (Sum.inl (u : γ) : γ ⊕ ι)) =
        (Algebra.ofId E (FractionRing D)).comp (aeval fun u : U => c u) := by
      apply MvPolynomial.algHom_ext
      intro u
      show Θ (rename _ (X u)) = Algebra.ofId E _ (aeval (R := E) (fun u : U => c u) (X u))
      rw [rename_X, aeval_X, Algebra.ofId_apply]
      exact hU u
    have hcomp : (aeval (R := E) W).toRingHom.comp
        (rename fun u : U => (Sum.inl (u : γ) : γ ⊕ ι)).toRingHom =
          (aeval fun u : U => W (.inl u)).toRingHom :=
      RingHom.ext fun q => by
        rw [RingHom.comp_apply]
        exact aeval_rename (R := E) _ _ _
    have h1 := aux_sym_5102 (aux_sym_5374 j) (rename fun u : U => (Sum.inl (u : γ) : γ ⊕ ι)) (.inl j)
      (by rw [hcomp]; exact hPL j)
    have e1 : Θ.toRingHom.comp (rename fun u : U => (Sum.inl (u : γ) : γ ⊕ ι)).toRingHom =
        (algebraMap E (FractionRing D)).comp (aeval (R := E) fun u : U => c u).toRingHom :=
      congrArg AlgHom.toRingHom h_step_35653
    rw [e1] at h1
    have h2 : Polynomial.aeval (Θ (X (.inl j)))
        ((aux_sym_5374 j).map (aeval (R := E) fun u : U => c u).toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact h1
    have hq : (aux_sym_5374 j).map (aeval (R := E) fun u : U => c u).toRingHom ≠ 0 := by
      intro h
      apply h_step_28573 j
      have h' := congrArg (fun q => Polynomial.coeff q (aux_sym_5374 j).natDegree) h
      simpa [Polynomial.coeff_map] using h'
    obtain ⟨r, hr⟩ := alg_hom_eq_of_poly_aeval_lem_5 hq h2
    have h3 : h_step_11630 (X (.inl j) - C r) = 0 := by
      rw [← h0, map_sub, hC, hr, sub_self]
    have h4 := hspec _ h3
    rw [map_sub, aeval_X, aeval_C, Sum.elim_inl, Algebra.algebraMap_self, RingHom.id_apply,
      sub_eq_zero] at h4
    rw [← hr, h4]
  let h_step_30717 : ι → FractionRing D := fun i => Θ (X (.inr i))
  have h_step_783 : ∀ t, Θ t = aeval (Sum.elim (fun j => algebraMap E _ (c j)) h_step_30717) t := by
    intro t
    have h := DFunLike.congr_fun (MvPolynomial.aeval_unique Θ) t
    have h_step_55675 : (⇑Θ ∘ X) = Sum.elim (fun j => algebraMap E _ (c j)) h_step_30717 := by
      funext k
      cases k with
      | inl j => exact hL j
      | inr i => rfl
    rw [h_step_55675] at h
    exact h
  have hadj : IntermediateField.adjoin E (Set.range h_step_30717) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have h_step_4596 : ∀ t, Θ t ∈ IntermediateField.adjoin E (Set.range h_step_30717) := by
      intro t
      rw [h_step_783]
      induction t using MvPolynomial.induction_on with
      | C r => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ r
      | add p q hp hq => rw [map_add]; exact IntermediateField.add_mem _ hp hq
      | mul_X p k hp =>
        rw [map_mul, aeval_X]
        refine IntermediateField.mul_mem _ hp ?_
        cases k with
        | inl j => exact IntermediateField.algebraMap_mem _ _
        | inr i => exact IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
    have hs' : Θ s ≠ 0 := fun h => hs ((h0 s).mp h)
    have hD : ∀ y : D, algebraMap D (FractionRing D) y ∈ IntermediateField.adjoin E (Set.range h_step_30717) := by
      intro y
      obtain ⟨t, n, h⟩ := hgen y
      have h1 : algebraMap D (FractionRing D) y * Θ s ^ n = Θ t := by
        have h' := congrArg (algebraMap D (FractionRing D)) h
        rw [map_mul, map_pow] at h'
        exact h'
      have h2 : algebraMap D (FractionRing D) y = Θ t / Θ s ^ n := by
        rw [eq_div_iff (pow_ne_zero _ hs'), h1]
      rw [h2]
      exact IntermediateField.div_mem _ (h_step_4596 t) (IntermediateField.pow_mem _ (h_step_4596 s) n)
    obtain ⟨y, y', -, rfl⟩ := IsFractionRing.div_surjective (A := D) z
    exact IntermediateField.div_mem _ (hD y) (hD y')
  have hind : AlgebraicIndependent E (fun t : T => h_step_30717 t) := by
    rw [algebraicIndependent_iff]
    intro q hq
    have h : Θ (rename (Sum.map Subtype.val Subtype.val) (rename (Sum.inr : T → U ⊕ T) q)) = 0 := by
      rw [h_step_783, aeval_rename, aeval_rename]
      exact hq
    have h2 := (h_step_34539 _).mp ((h0 _).mp h)
    rw [aeval_rename] at h2
    simpa using h2
  have hS : ∀ i, IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => h_step_30717 t)) (h_step_30717 i) := by
    intro i
    let m : MvPolynomial (U ⊕ T) E →ₐ[E] Algebra.adjoin E (Set.range fun t : T => h_step_30717 t) :=
      aeval (Sum.elim (fun u : U => algebraMap E (Algebra.adjoin E (Set.range fun t : T => h_step_30717 t)) (c u))
        fun t : T => (⟨h_step_30717 t, Algebra.subset_adjoin ⟨t, rfl⟩⟩ : Algebra.adjoin E (Set.range fun t : T => h_step_30717 t)))
    have hm : (IsScalarTower.toAlgHom E (Algebra.adjoin E (Set.range fun t : T => h_step_30717 t)) (FractionRing D)).comp m =
        Θ.comp (rename (Sum.map Subtype.val Subtype.val)) := by
      apply MvPolynomial.algHom_ext
      intro k
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, IsScalarTower.coe_toAlgHom', aeval_X]
      cases k with
      | inl u =>
        rw [Sum.elim_inl, ← IsScalarTower.algebraMap_apply]
        exact (hU u).symm
      | inr t => rfl
    refine ⟨(aux_sym_2937 i).map m.toRingHom, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun q => Polynomial.coeff q (aux_sym_2937 i).natDegree) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
      have h2 : Θ (rename (Sum.map Subtype.val Subtype.val) (aux_sym_2937 i).leadingCoeff) = 0 := by
        rw [← AlgHom.comp_apply, ← hm, AlgHom.comp_apply]
        change algebraMap _ _ (m.toRingHom (aux_sym_2937 i).leadingCoeff) = 0
        rw [h1, map_zero]
      apply h_step_23759 i
      rw [← aux_sym_398, (h_step_34539 _).mp ((h0 _).mp h2), map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have e1 : (algebraMap (Algebra.adjoin E (Set.range fun t : T => h_step_30717 t)) (FractionRing D)).comp m.toRingHom =
          Θ.toRingHom.comp (rename (Sum.map Subtype.val Subtype.val)).toRingHom :=
        congrArg AlgHom.toRingHom hm
      rw [e1]
      refine aux_sym_5102 (aux_sym_2937 i) (rename (Sum.map Subtype.val Subtype.val)) (.inr i) ?_
      have hcomp : (aeval (R := E) W).toRingHom.comp (rename (Sum.map Subtype.val Subtype.val)).toRingHom =
          (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom :=
        RingHom.ext fun q => by
          rw [RingHom.comp_apply]
          exact (aeval_rename (R := E) _ _ _).trans (congrArg (fun f => aeval f q) h_step_10076)
      rw [hcomp]
      exact hPR i
  have halg : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => h_step_30717 t)) (FractionRing D) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    have htop : (⊤ : IntermediateField E (FractionRing D)) ≤
        (algebraicClosure (IntermediateField.adjoin E (Set.range fun t : T => h_step_30717 t))
          (FractionRing D)).restrictScalars E := by
      rw [← hadj, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact mem_algebraicClosure_iff.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr (hS i))
    exact ⟨fun z => mem_algebraicClosure_iff.mp (htop (IntermediateField.mem_top (x := z)))⟩
  refine ⟨h_step_30717, fun q hq => ?_, hadj, hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg, fun q hq => ?_⟩
  · rw [← h_step_783]
    exact (h0 q).mpr (aux_sym_5181 q hq)
  · have h : Θ (rename Sum.inr q) = 0 := by
      rw [h_step_783, aeval_rename, Sum.elim_comp_inr]
      exact hq
    have h2 := hspec _ ((h0 _).mp h)
    rwa [aeval_rename, Sum.elim_comp_inr] at h2

theorem intermediate_field_alg_hom_eq_of_mvpoly_lem {E Ω γ ι : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field Ω] [Algebra E Ω]
    [Fintype γ] [Fintype ι] (W : γ ⊕ ι → Ω) (c : γ → E) (x : ι → E) (U : Finset γ) (T : Finset ι)
    (aux_sym_6589 : AlgebraicIndependent E (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t)))
    (aux_sym_2720 : AuxNs2546 E W (Sum.elim c x))
    (hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W (.inl u)).toRingHom (W (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0)
    (hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom (W (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra E K₀) (h_step_30717 : ι → K₀),
      AuxNs2546 E W (Sum.elim (fun j => algebraMap E K₀ (c j)) h_step_30717) ∧
        IntermediateField.adjoin E (Set.range h_step_30717) = ⊤ ∧ IsTranscendenceBasis E (fun t : T => h_step_30717 t) ∧
        AuxNs2546 E h_step_30717 x := by
  obtain ⟨D, _, _, _, Θ, s, hs, hgen, aux_sym_5181, hspec, h_step_34539⟩ :=
    mvpoly_alg_hom_iff_of_poly_lem W c x U T aux_sym_6589 aux_sym_2720 hinl hinr
  obtain ⟨h_step_30717, h⟩ := intermediate_field_localization_eq_of_mvpoly_lem W c x U T hinl hinr Θ s hs hgen aux_sym_5181 hspec h_step_34539
  exact ⟨FractionRing D, inferInstance, inferInstance, h_step_30717, h⟩

end AuxNs3019.AuxNs3294.AuxNs2500
