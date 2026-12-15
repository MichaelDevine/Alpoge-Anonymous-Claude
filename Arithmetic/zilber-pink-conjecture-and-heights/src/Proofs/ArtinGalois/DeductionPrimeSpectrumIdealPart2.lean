import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.ArtinGalois.DeductionIdealIdeal60
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart12
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2
import Proofs.ArtinGalois.DeductionIdealDvd
import Proofs.WittSubspace.DeductionWittSubspaceEqPart5
import Proofs.CoreArithmetic.DeductionCoreArithmeticNonempty
import Proofs.CoreArithmetic.DeductionCardIff16

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField NumberField.InfinitePlace CoreArithmeticNs1882 IsDedekindDomain
open scoped Pointwise

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma prime_spectrum_ideal_ne_lem (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : Q ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)

private noncomputable def primeSpectrumIdealPrimeDef (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, prime_spectrum_ideal_ne_lem Q hQ⟩

private lemma val_eq_of_prime_spectrum_ideal_lem_20 (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ)
    (hx : x ∈ IsAbsIdealExistsPred M v.asIdeal 0) : v.valuationOfNeZero x = 1 := by
  have := v.isPrime
  rw [artin_galois_mem_of_ideal_prime_lem_12] at hx
  obtain ⟨a, b, ha, hb, he, -⟩ := hx
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]
  have h1 : v.valuation M (algebraMap (𝓞 M) M a) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 ha
  have h2 : v.valuation M (algebraMap (𝓞 M) M b) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 hb
  have h3 := congrArg (v.valuation M) he
  rw [map_mul] at h3
  change _ * v.valuation M (algebraMap (𝓞 M) M b) = v.valuation M (algebraMap (𝓞 M) M a) at h3
  rw [h1, h2, mul_one] at h3
  exact h3

private lemma artin_galois_mem_of_prime_spectrum_val_lem (x : Mˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 M), v.valuationOfNeZero x = 1) : x ∈ infPlaceDef_28 M := by
  have core_arithmetic_eq_lem_15176 : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (x : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, h v, WithZero.coe_one]
  have hv' : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M ((x⁻¹ : Mˣ) : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, map_inv, h v, inv_one, WithZero.coe_one]
  obtain ⟨a, ha⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M (x : M) fun v => (core_arithmetic_eq_lem_15176 v).le
  obtain ⟨b, hb⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M ((x⁻¹ : Mˣ) : M) fun v => (hv' v).le
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ?_⟩
  ext
  exact ha

private lemma val_eq_of_prime_spectrum_lem_44 (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ) (hx : x ∈ infPlaceDef_28 M) :
    v.valuationOfNeZero x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  exact HeightOneSpectrum.valuation_of_unit_eq v u

omit [NumberField K] [IsGalois K M] in
private lemma artin_galois_eq_of_prime_spectrum_ideal_lem_14 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (r : 𝓞 M) :
    w.intValuation (σ • r) = v.intValuation r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hr' : σ • r ≠ 0 := (smul_eq_zero_iff_eq σ).not.mpr hr
  have key : ∀ n : ℕ, w.intValuation (σ • r) ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
      hw, ← smul_pow', Ideal.smul_mem_pointwise_smul_iff]
  rw [w.intValuation_eq_exp_neg_multiplicity hr', v.intValuation_eq_exp_neg_multiplicity hr] at key ⊢
  have h1 := (key (multiplicity v.asIdeal (Ideal.span {r}))).2 le_rfl
  have h2 := (key (multiplicity w.asIdeal (Ideal.span {σ • r}))).1 le_rfl
  rw [WithZero.exp_le_exp] at h1 h2
  rw [le_antisymm h1 h2]

omit [NumberField K] [IsGalois K M] in
private lemma val_eq_of_prime_spectrum_ideal_lem (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (x : Mˣ) :
    w.valuationOfNeZero (IsArtinGaloisMemPred34 K M σ x) = v.valuationOfNeZero x := by
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq,
    HeightOneSpectrum.valuationOfNeZero_eq]
  obtain ⟨a, b, -, he⟩ := IsFractionRing.div_surjective (𝓞 M) (x : M)
  have hσ : ((IsArtinGaloisMemPred34 K M σ x : Mˣ) : M) =
      algebraMap (𝓞 M) M (σ • a) / algebraMap (𝓞 M) M (σ • b) := by
    change σ (x : M) = _
    rw [← he, map_div₀]
    rfl
  rw [hσ, ← he, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, artin_galois_eq_of_prime_spectrum_ideal_lem_14 σ v w hw a, artin_galois_eq_of_prime_spectrum_ideal_lem_14 σ v w hw b]

private lemma artin_galois_finite_lem_72 {X : Type*} [Fintype X] [DecidableEq X]
    (R : AddSubgroup (X → ℤ)) (c : X → ℤ) (hc : ∀ x, c x ≠ 0)
    (hR : ∀ x, (Pi.single x (c x) : X → ℤ) ∈ R) : R.FiniteIndex := by
  set N : ℤ := ∏ x, c x with hN
  have val_fld_4070 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hc x
  have hmem : ∀ f : X → ℤ, (fun x => N * f x) ∈ R := by
    intro f
    have he : (fun x => N * f x) = ∑ x, (Pi.single x (N * f x) : X → ℤ) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine AddSubgroup.sum_mem _ fun x _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ x)
    have hs : (Pi.single x (N * f x) : X → ℤ) = (k * f x) • (Pi.single x (c x) : X → ℤ) := by
      rw [hN, hk]
      ext y
      by_cases hy : y = x
      · subst hy; simp; ring
      · simp [Pi.single_apply, hy]
    rw [hs]
    exact AddSubgroup.zsmul_mem _ (hR x) _
  have hsurj : Function.Surjective
      (fun g : X → Fin N.natAbs => (QuotientAddGroup.mk (fun x => ((g x : ℕ) : ℤ)) :
        (X → ℤ) ⧸ R)) := by
    intro q
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨fun x => ⟨(f x % N).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (f x) val_fld_4070
      have h2 := Int.emod_lt (f x) val_fld_4070
      omega
    · rw [QuotientAddGroup.eq]
      have he : -(fun x => (((f x % N).toNat : ℕ) : ℤ)) + f = fun x => N * (f x / N) := by
        ext x
        have h1 := Int.emod_nonneg (f x) val_fld_4070
        have h2 := Int.emod_def (f x) N
        simp only [Pi.add_apply, Pi.neg_apply, Int.toNat_of_nonneg h1]
        linarith
      rw [he]
      exact hmem _
  have : Finite ((X → ℤ) ⧸ R) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

private lemma artin_galois_iff_lem_78 {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (σA : AddMonoid.End A) (h_step_hyp_53762 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B)
    (he : ∀ a, e (σA a) = h_step_hyp_53762 (e a)) :
    (IsCoreArithmeticEqPred2728 σA n ↔ IsCoreArithmeticEqPred2728 h_step_hyp_53762 n) ∧ cardDef_8 σA n = cardDef_8 h_step_hyp_53762 n := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := core_arithmetic_nonempty_lem_6 σA h_step_hyp_53762 n e he
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, ?_⟩
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv.symm
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv.symm
  · unfold cardDef_8
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private lemma prod_eq_zero_of_coeff_lem (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    ∃ a : 𝓞 M, a ≠ 0 ∧ a ∈ Q ∧ ∀ Q' : Ideal (𝓞 M), Q'.IsPrime → Q' ≠ Q → a ∉ Q' := by
  have h_ne_zero_hyp_604 : Q ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero (prime_spectrum_ideal_ne_lem Q hQ)
  obtain ⟨k, hk, deriv_coeff_nat_deg_le_lem_6⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨Q, h_ne_zero_hyp_604⟩)).exists_pow_eq_one
  have h_coeff_mem_hyp_6 : Q ^ k ≠ ⊥ := pow_ne_zero k (prime_spectrum_ideal_ne_lem Q hQ)
  have h_mem_hyp_3578 : Q ^ k ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero h_coeff_mem_hyp_6
  have matrix_eq_zero_lem_168 : (⟨Q ^ k, h_mem_hyp_3578⟩ : nonZeroDivisors (Ideal (𝓞 M))) = ⟨Q, h_ne_zero_hyp_604⟩ ^ k :=
    Subtype.ext (by simp)
  have artin_galois_eq_lem_782 : ClassGroup.mk0 (⟨Q ^ k, h_mem_hyp_3578⟩ : nonZeroDivisors (Ideal (𝓞 M))) = 1 := by
    rw [matrix_eq_zero_lem_168, map_pow, deriv_coeff_nat_deg_le_lem_6]
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff h_mem_hyp_3578).1 artin_galois_eq_lem_782).principal
  have ha' : Q ^ k = Ideal.span {a} := ha
  refine ⟨a, ?_, ?_, ?_⟩
  · rintro rfl
    apply h_coeff_mem_hyp_6
    rw [ha', Ideal.span_singleton_eq_bot]
  · have : a ∈ Q ^ k := by rw [ha']; exact Ideal.mem_span_singleton_self a
    exact Ideal.pow_le_self hk.ne' this
  · intro Q' hQ' coeff_ne_zero_of_val_lem hmem
    have hle : Q ^ k ≤ Q' := by rw [ha', Ideal.span_le, Set.singleton_subset_iff]; exact hmem
    exact coeff_ne_zero_of_val_lem (hQ.eq_of_le hQ'.ne_top (hQ'.le_of_pow_le hle)).symm

private abbrev IdealStruct72 (K M : Type) [Field K] [Field M] [NumberField M] [Algebra K M]
    (S : Finset (Ideal (𝓞 K))) : Type :=
  {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S}

omit [NumberField K] [NumberField M] [IsGalois K M] in
private lemma artin_galois_prop_of_ideal_lem (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (σ • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

private lemma artin_galois_eq_of_ideal_lem_78 (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) :
    (σ • Q).under (𝓞 K) = Q.under (𝓞 K) := by
  ext r
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]

omit [NumberField K] [IsGalois K M] in
private lemma artin_galois_finite_of_ideal_lem_2 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    Finite (IdealStruct72 K M S) := by
  have hsub : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S} ⊆
      ⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M) := by
    rintro Q ⟨hQ, h_lt_hyp_898⟩
    exact Set.mem_biUnion (x := Q.under (𝓞 K)) h_lt_hyp_898 ⟨hQ.isPrime, ⟨rfl⟩⟩
  have hfin : (⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M)).Finite :=
    S.finite_toSet.biUnion fun p hp => by
      have := hS p hp
      exact IsDedekindDomain.primesOver_finite p (𝓞 M)
  exact (hfin.subset hsub).to_subtype

private lemma finrank_dvd_of_ideal_lem (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    idealCardIdealDef K M p ∣ Module.finrank K M := by
  have h_closed_hyp_32 : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : idealCardIdealDef K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [idealCardIdealDef, ← h_closed_hyp_32, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum, ← IsGalois.card_aut_eq_finrank,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)]
  exact Dvd.intro _ rfl

private noncomputable def idealDef_210 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    Equiv.Perm (IdealStruct72 K M S) where
  toFun Q := ⟨σ⁻¹ • Q.1, artin_galois_prop_of_ideal_lem σ⁻¹ Q.1 Q.2.1, by rw [artin_galois_eq_of_ideal_lem_78]; exact Q.2.2⟩
  invFun Q := ⟨σ • Q.1, artin_galois_prop_of_ideal_lem σ Q.1 Q.2.1, by rw [artin_galois_eq_of_ideal_lem_78]; exact Q.2.2⟩
  left_inv Q := Subtype.ext (smul_inv_smul σ Q.1)
  right_inv Q := Subtype.ext (inv_smul_smul σ Q.1)

private lemma artin_galois_eq_of_ideal_lem_32 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) (i : ℕ) (Q : IdealStruct72 K M S) :
    ((idealDef_210 S σ ^ i) Q).1 = (σ⁻¹ ^ i) • Q.1 := by
  induction i generalizing Q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

theorem finrank_prod_mem_of_ideal_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) :
    IsCoreArithmeticEqPred2728 (artinGaloisDef_1492 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (infPlaceDef_28 M) (artin_galois_mem_of_ideal_lem_42 S σ)
        (ideal_mem_lem_186 σ)) (Module.finrank K M) ∧
      cardDef_8 (artinGaloisDef_1492 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (infPlaceDef_28 M) (artin_galois_mem_of_ideal_lem_42 S σ)
        (ideal_mem_lem_186 σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / idealCardIdealDef K M p : ℕ) : ℚ) := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have : Finite (IdealStruct72 K M S) := artin_galois_finite_of_ideal_lem_2 S hS
  have : Fintype (IdealStruct72 K M S) := Fintype.ofFinite _
  have det_exists_lem_30 : ∀ Q : IdealStruct72 K M S, (infPlaceDef_28 M).subgroupOf (idealIdealDef_60 K M S) ≤
      ((primeSpectrumIdealPrimeDef Q.1 Q.2.1).valuationOfNeZero.comp (idealIdealDef_60 K M S).subtype).ker := by
    intro Q x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact val_eq_of_prime_spectrum_lem_44 _ _ (Subgroup.mem_subgroupOf.1 hx)
  let L : IdealStruct72 K M S → (idealIdealDef_60 K M S ⧸ (infPlaceDef_28 M).subgroupOf (idealIdealDef_60 K M S) →*
      Multiplicative ℤ) := fun Q => QuotientGroup.lift _ _ (det_exists_lem_30 Q)
  let F : Additive (idealIdealDef_60 K M S ⧸ (infPlaceDef_28 M).subgroupOf (idealIdealDef_60 K M S)) →+
      (IdealStruct72 K M S → ℤ) :=
    { toFun := fun q Q => Multiplicative.toAdd (L Q (Additive.toMul q))
      map_zero' := by funext Q; simp
      map_add' := by intro a b; funext Q; simp [toMul_add] }
  have h_step_hyp_27160 : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    rw [← ofMul_one]
    congr 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    apply artin_galois_mem_of_prime_spectrum_val_lem
    intro v
    by_cases h_mem_hyp_2832 : v.asIdeal.under (𝓞 K) ∈ S
    · have h0 := congrFun hq ⟨v.asIdeal, v.isMaximal, h_mem_hyp_2832⟩
      exact toAdd_eq_zero.1 h0
    · have hy2 := y.2
      simp only [idealIdealDef_60, Subgroup.mem_iInf] at hy2
      exact val_eq_of_prime_spectrum_ideal_lem_20 v _ (hy2 v.asIdeal ⟨v.isMaximal, h_mem_hyp_2832⟩)
  have hequiv : ∀ q, F (artinGaloisDef_1492 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (infPlaceDef_28 M)
      (artin_galois_mem_of_ideal_lem_42 S σ) (ideal_mem_lem_186 σ) q) = artinGaloisDef_362 (idealDef_210 S σ) (F q) := by
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    funext Q
    exact congrArg Multiplicative.toAdd (val_eq_of_prime_spectrum_ideal_lem σ (primeSpectrumIdealPrimeDef (σ⁻¹ • Q.1) (artin_galois_prop_of_ideal_lem σ⁻¹ Q.1 Q.2.1))
      (primeSpectrumIdealPrimeDef Q.1 Q.2.1) (smul_inv_smul σ Q.1).symm (y : Mˣ))
  have hR : ∀ f ∈ F.range, artinGaloisDef_362 (idealDef_210 S σ) f ∈ F.range := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, hequiv q⟩
  let e := AddMonoidHom.ofInjective h_step_hyp_27160
  have he : ∀ a, e (artinGaloisDef_1492 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (infPlaceDef_28 M)
      (artin_galois_mem_of_ideal_lem_42 S σ) (ideal_mem_lem_186 σ) a) =
        artinGaloisDef_230 (artinGaloisDef_362 (idealDef_210 S σ)) F.range hR (e a) := fun a =>
    Subtype.ext (hequiv a)
  have hfi : F.range.FiniteIndex := by
    choose a ha0 h_le_hyp_7376 h_step_hyp_46552 using fun Q : IdealStruct72 K M S => prod_eq_zero_of_coeff_lem Q.1 Q.2.1
    have coeff_ne_zero_of_val_lem : ∀ Q, algebraMap (𝓞 M) M (a Q) ≠ 0 := fun Q =>
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 M) M)).2 (ha0 Q)
    let u : IdealStruct72 K M S → Mˣ := fun Q => Units.mk0 _ (coeff_ne_zero_of_val_lem Q)
    have h_eq_hyp_5626 : ∀ (Q : IdealStruct72 K M S) (v : HeightOneSpectrum (𝓞 M)), v.asIdeal ≠ Q.1 →
        v.valuationOfNeZero (u Q) = 1 := by
      intro Q v core_arithmetic_eq_lem_15176
      rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
        WithZero.coe_one]
      exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 (h_step_hyp_46552 Q v.asIdeal v.isPrime core_arithmetic_eq_lem_15176)
    have h_step_hyp_22702 : ∀ Q : IdealStruct72 K M S, (primeSpectrumIdealPrimeDef Q.1 Q.2.1).valuationOfNeZero (u Q) ≠ 1 := by
      intro Q h
      have h' := congrArg (fun t : Multiplicative ℤ => (t : WithZero (Multiplicative ℤ))) h
      simp only [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, WithZero.coe_one, u] at h'
      have hlt : (primeSpectrumIdealPrimeDef Q.1 Q.2.1).valuation M (algebraMap (𝓞 M) M (a Q)) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 (h_le_hyp_7376 Q)
      rw [h'] at hlt
      exact lt_irrefl _ hlt
    have h_mem_hyp_228 : ∀ Q, u Q ∈ idealIdealDef_60 K M S := by
      intro Q
      simp only [idealIdealDef_60, Subgroup.mem_iInf]
      rintro Q' ⟨h_mvpoly_poly_eq_hyp_22, h_mem_hyp_2936⟩
      have hne' : Q' ≠ Q.1 := fun h => h_mem_hyp_2936 (h ▸ Q.2.2)
      exact Subgroup.subset_closure ⟨a Q, 1, h_step_hyp_46552 Q Q' h_mvpoly_poly_eq_hyp_22.isPrime hne',
        (Ideal.ne_top_iff_one _).1 h_mvpoly_poly_eq_hyp_22.ne_top, by simp [u], by simp⟩
    let c : IdealStruct72 K M S → ℤ := fun Q =>
      Multiplicative.toAdd ((primeSpectrumIdealPrimeDef Q.1 Q.2.1).valuationOfNeZero (u Q))
    refine artin_galois_finite_lem_72 F.range c (fun Q h => h_step_hyp_22702 Q (toAdd_eq_zero.1 h)) fun Q => ?_
    refine ⟨Additive.ofMul (QuotientGroup.mk ⟨u Q, h_mem_hyp_228 Q⟩), ?_⟩
    funext Q'
    by_cases h : Q' = Q
    · subst h
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h]
      exact toAdd_eq_zero.2 (h_eq_hyp_5626 Q (primeSpectrumIdealPrimeDef Q'.1 Q'.2.1) fun e => h (Subtype.ext e))
  let c' : IdealStruct72 K M S → S := fun Q => ⟨Q.1.under (𝓞 K), Q.2.2⟩
  have hc' : ∀ Q, c' (idealDef_210 S σ Q) = c' Q := fun Q => Subtype.ext (artin_galois_eq_of_ideal_lem_78 σ⁻¹ Q.1)
  have h_ne_zero_hyp_852 : idealDef_210 S σ ^ Module.finrank K M = 1 := by
    have h_step_hyp_12912 : σ ^ Module.finrank K M = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    ext Q
    rw [artin_galois_eq_of_ideal_lem_32, inv_pow, h_step_hyp_12912, inv_one, one_smul]
    rfl
  have hsurj : Function.Surjective c' := by
    intro p
    have := hS p.1 p.2
    obtain ⟨P, h_step_hyp_1450, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p.1
    exact ⟨⟨P, h_step_hyp_1450, by rw [← hPl.over]; exact p.2⟩, Subtype.ext hPl.over.symm⟩
  have h_not_hyp_46 : ∀ Q Q', c' Q = c' Q' → ∃ i : ℕ, (idealDef_210 S σ ^ i) Q = Q' := by
    intro Q Q' hQQ'
    have hu : Q.1.under (𝓞 K) = Q'.1.under (𝓞 K) := congrArg Subtype.val hQQ'
    have := Q.2.1.isPrime
    have := Q'.2.1.isPrime
    have : Q.1.LiesOver (Q.1.under (𝓞 K)) := ⟨rfl⟩
    have : Q'.1.LiesOver (Q.1.under (𝓞 K)) := ⟨hu⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.1.under (𝓞 K)) Q.1 Q'.1 Gal(M/K)
    have h_eq_hyp_4402 : τ ∈ Subgroup.zpowers σ⁻¹ := by rw [Subgroup.zpowers_inv]; exact hσ τ
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 h_eq_hyp_4402)
    exact ⟨i, Subtype.ext (by rw [artin_galois_eq_of_ideal_lem_32, hi, hτ])⟩
  have h_step_hyp_26934 : ∀ p : S, Nat.card {Q : IdealStruct72 K M S // c' Q = p} = idealCardIdealDef K M p.1 := by
    intro p
    rw [idealCardIdealDef]
    exact Nat.card_congr
      { toFun := fun Q => ⟨Q.1.1, Q.1.2.1, congrArg Subtype.val Q.2⟩
        invFun := fun Q => ⟨⟨Q.1, Q.2.1, by rw [Q.2.2]; exact p.2⟩, Subtype.ext Q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨h_step_hyp_45410, h_finite_hyp_170, h_eq_hyp_190⟩ := card_eq_of_surj_prod_lem (idealDef_210 S σ) (Module.finrank K M) hn h_ne_zero_hyp_852 c' hc'
    hsurj h_not_hyp_46
  have h_finrank_eq_hyp_12 := core_arithmetic_iff_lem_316 (artinGaloisDef_362 (idealDef_210 S σ)) (Module.finrank K M) h_step_hyp_45410 F.range
    (artinGaloisDef_230 (artinGaloisDef_362 (idealDef_210 S σ)) F.range hR) (fun _ => rfl)
  have hcong := artin_galois_iff_lem_78 _ _ (Module.finrank K M) e he
  refine ⟨hcong.1.2 (h_finrank_eq_hyp_12.1.2 h_finite_hyp_170), ?_⟩
  rw [hcong.2, h_finrank_eq_hyp_12.2, h_eq_hyp_190, Nat.cast_prod, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := hS p.1 p.2
  rw [h_step_hyp_26934 p, Nat.cast_div (finrank_dvd_of_ideal_lem p.1 hp)]
  exact_mod_cast (Nat.pos_of_ne_zero (by have := (finrank_le_of_ideal_lem_2 (M := M) p.1 hp).1; omega)).ne'

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
