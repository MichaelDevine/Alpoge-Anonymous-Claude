module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

namespace AuxNs3019
namespace WeierstrassGaloisNs
open IsDedekindDomain NumberField WeierstrassCurve Module Polynomial
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

attribute [local instance] Valued.toNontriviallyNormedField

private theorem aux_le_lem_4850 {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (aux_sym_6589 : IsNonarchimedean v) (z : L) (hz : v z = 1) (k : ℕ) : v (1 - z ^ k) ≤ v (1 - z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 1 - z ^ (k + 1) = (1 - z ^ k) + z ^ k * (1 - z) := by ring
    rw [h]
    refine (aux_sym_6589 _ _).trans (max_le ih ?_)
    rw [map_mul, map_pow, hz, one_pow, one_mul]

private theorem eq_of_prime_lem_82 {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (aux_sym_6589 : IsNonarchimedean v) {p : ℕ} [Fact p.Prime] {z μ : L} (hz : IsPrimitiveRoot z p)
    (hμ : IsPrimitiveRoot μ p) : v (1 - μ) = v (1 - z) := by
  have h1 : ∀ a : L, a ^ p = 1 → v a = 1 := fun a ha => by
    have h : v a ^ p = 1 := by rw [← map_pow, ha, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg a) (Fact.out : p.Prime).ne_zero).mp h
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hz.pow_eq_one
  apply le_antisymm
  · rw [← hi]
    exact aux_le_lem_4850 v aux_sym_6589 z (h1 z hz.pow_eq_one) i
  · rw [← hj]
    exact aux_le_lem_4850 v aux_sym_6589 μ (h1 μ hμ.pow_eq_one) j

private theorem eq_of_prime_lem_151 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (aux_sym_6589 : IsNonarchimedean v)
    {p : ℕ} [Fact p.Prime] {z : L} (hz : IsPrimitiveRoot z p) :
    v (p : L) = v (1 - z) ^ (p - 1) := by
  have he : ((p : ℕ) : L) = ∏ μ ∈ primitiveRoots p L, (1 - μ) := by
    rw [← Polynomial.eval_one_cyclotomic_prime (R := L) (p := p),
      Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hz, Polynomial.eval_prod]
    simp
  rw [he, map_prod, Finset.prod_congr rfl (fun μ hμ => eq_of_prime_lem_82 v aux_sym_6589 hz
      ((mem_primitiveRoots (Fact.out : p.Prime).pos).mp hμ)), Finset.prod_const,
    hz.card_primitiveRoots, Nat.totient_prime Fact.out]

section Local

variable (w : HeightOneSpectrum (𝓞 F))

private theorem ideal_norm_eq_lem (a : w.adicCompletion F) (ha : a ≠ 0) :
    ∃ k : ℤ, ‖a‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ k := by
  rw [FinitePlace.norm_def]
  have h : Valued.v a ≠ 0 := by simpa using ha
  rw [WithZeroMulInt.toNNReal_neg_apply _ h]
  exact ⟨_, by rw [NNReal.coe_zpow, NNReal.coe_natCast]⟩

private theorem ideal_alg_hom_eq_lem_8 (x : F) (hx : x ≠ 0) :
    ‖(algebraMap F (w.adicCompletion F) x)‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ (-aux_sym_7900 w x) := by
  have h := FinitePlace.norm_embedding w x
  rw [FinitePlace.embedding_apply] at h
  rw [show algebraMap F (w.adicCompletion F) x = (x : w.adicCompletion F) from rfl, h,
    NumberField.HeightOneSpectrum.adicAbv_def]
  have aux_sym_6589 : w.valuation F x ≠ 0 := by simpa using hx
  rw [WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589, aux_sym_7900, neg_neg, NNReal.coe_zpow, NNReal.coe_natCast,
    WithZero.toAdd_unzero_eq_log]

private noncomputable def auxDef_8663 : AbsoluteValue (AlgebraicClosure (w.adicCompletion F)) ℝ where
  toFun := spectralMulAlgNorm (w.adicCompletion F) (AlgebraicClosure (w.adicCompletion F))
  map_mul' := map_mul _
  nonneg' := apply_nonneg _
  eq_zero' := fun _ => map_eq_zero_iff_eq_zero _
  add_le' := map_add_le_add _

private theorem aux_eq_lem_5253 (x : AlgebraicClosure (w.adicCompletion F)) :
    auxDef_8663 w x = spectralNorm (w.adicCompletion F) (AlgebraicClosure (w.adicCompletion F)) x := rfl

private theorem aux_lem_1160 : IsNonarchimedean (auxDef_8663 w) := fun x y => by
  simpa only [aux_eq_lem_5253] using isNonarchimedean_spectralNorm x y

private noncomputable def algHomDef_91 :
    AlgebraicClosure F →ₐ[F] AlgebraicClosure (w.adicCompletion F) :=
  IsAlgClosed.lift

end Local

theorem ideal_alg_hom_ne_zero_of_prime_lem (w : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hp : p.Prime)
    (hw : w.valuation F (p : F) < 1) :
    ∃ v : AbsoluteValue (AlgebraicClosure F) ℝ, IsNonarchimedean v ∧
      (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-aux_sym_7900 w x)) ∧
      ∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → ζ ≠ 1 →
        (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
          σ ζ = ζ ∨ σ ζ * ζ = 1) → (p : ℤ) - 1 ≤ 2 * aux_sym_7900 w (p : F) := by
  have : Fact p.Prime := ⟨hp⟩
  let K := w.adicCompletion F
  let Ω := AlgebraicClosure K
  let ι := algHomDef_91 w
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have h_step_27311 : ∀ y, (auxDef_8663 w).comp (f := ι.toRingHom) hinj y = auxDef_8663 w (ι y) := fun _ => rfl
  refine ⟨(auxDef_8663 w).comp (f := ι.toRingHom) hinj, fun x y => ?_, fun x hx => ?_, ?_⟩
  · simp only [h_step_27311, map_add]
    exact aux_lem_1160 w _ _
  · rw [h_step_27311, ι.commutes, IsScalarTower.algebraMap_apply F K Ω, aux_eq_lem_5253, spectralNorm_extends,
      ideal_alg_hom_eq_lem_8 w x hx]
  intro ζ h_step_35904 hζ1 hD
  let _ : Algebra (AlgebraicClosure F) Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) Ω :=
    IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set z := ι ζ with h_step_4499
  have aux_sym_10234 : z ≠ 1 := fun h => hζ1 (hinj (by rw [← h_step_4499, h, map_one]))
  have hz : IsPrimitiveRoot z p := by
    have h_step_2415 : z ^ p = 1 := by rw [h_step_4499, ← map_pow, h_step_35904, map_one]
    have := IsPrimitiveRoot.orderOf z
    rwa [orderOf_eq_prime h_step_2415 aux_sym_10234] at this
  have hconj : ∀ τ : Gal(Ω/K), τ z = z ∨ τ z * z = 1 := by
    intro τ
    let σ := (τ.restrictScalars F).restrictNormal (AlgebraicClosure F)
    have hσ : ∀ y, ι (σ y) = τ (ι y) := fun y => AlgEquiv.restrictNormal_commutes _ _ y
    have aux_sym_6589 : ∀ y, (auxDef_8663 w).comp (f := ι.toRingHom) hinj (σ y) =
        (auxDef_8663 w).comp (f := ι.toRingHom) hinj y := fun y => by
      rw [h_step_27311, h_step_27311, hσ, aux_eq_lem_5253, aux_eq_lem_5253]
      exact (spectralNorm_eq_of_equiv τ _).symm
    rcases hD σ aux_sym_6589 with h | h
    · left
      rw [h_step_4499, ← hσ, h]
    · right
      rw [h_step_4499, ← hσ, ← map_mul, h, map_one]
  set x := z - 1 with h_step_5469
  have hx0 : x ≠ 0 := sub_ne_zero.mpr aux_sym_10234
  have h_step_17582 : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hroots : ∀ y ∈ (minpoly K x).rootSet Ω, y = x ∨ y = z⁻¹ - 1 := by
    intro y hy
    rw [Polynomial.mem_rootSet] at hy
    have hm : minpoly K y = minpoly K x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h_step_17582) hy.2
        (minpoly.monic h_step_17582)).symm
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).mp hm
    have hτ' : τ z - 1 = y := by simpa [AlgEquiv.smul_def, h_step_5469] using hτ
    rcases hconj τ with h | h
    · left
      rw [← hτ', h]
    · right
      rw [← hτ', eq_inv_of_mul_eq_one_left h]
  have aux_sym_8921 : (minpoly K x).natDegree ≤ 2 := by
    rw [← Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K x)
      (IsAlgClosed.splits ((minpoly K x).map (algebraMap K Ω)))]
    calc Fintype.card ((minpoly K x).rootSet Ω)
        ≤ Fintype.card (({x, z⁻¹ - 1} : Finset Ω) : Set Ω) := by
          apply Set.card_le_card
          intro y hy
          rcases hroots y hy with h | h <;> simp [h]
      _ ≤ 2 := by
          simpa using (Finset.card_le_two (a := x) (b := z⁻¹ - 1))
  have h_step_40436 : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos h_step_17582
  have ha0 := minpoly.coeff_zero_ne_zero h_step_17582 hx0
  obtain ⟨k, hk⟩ := ideal_norm_eq_lem w _ ha0
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with hN
  have hN1 : 1 < N := by
    rw [hN]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  set s := spectralNorm K Ω x with hs
  have hsn : s ^ (minpoly K x).natDegree = N ^ k := by
    rw [hs, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, hk, one_div,
      Real.rpow_inv_natCast_pow (zpow_nonneg (by linarith) _) h_step_40436.ne']
  obtain ⟨m, hm⟩ : ∃ m : ℤ, s ^ 2 = N ^ m := by
    interval_cases h : (minpoly K x).natDegree
    · exact ⟨2 * k, by rw [zpow_mul', zpow_ofNat, ← hsn, pow_one]⟩
    · exact ⟨k, hsn⟩
  have hpz : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcyc : s ^ (p - 1) = N ^ (-aux_sym_7900 w (p : F)) := by
    have h := eq_of_prime_lem_151 (auxDef_8663 w) (aux_lem_1160 w) hz
    have h2 : auxDef_8663 w (1 - z) = s := by rw [AbsoluteValue.map_sub, aux_eq_lem_5253]
    rw [h2] at h
    rw [← h, aux_eq_lem_5253, ← map_natCast (algebraMap K Ω), spectralNorm_extends,
      ← map_natCast (algebraMap F K), ideal_alg_hom_eq_lem_8 w _ hpz]
  have he1 : 0 < aux_sym_7900 w (p : F) := by
    have aux_sym_10642 : w.valuation F (p : F) ≠ 0 := by simpa using hpz
    have h : WithZero.log (w.valuation F (p : F)) < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log aux_sym_10642, WithZero.exp_zero]
      exact hw
    unfold aux_sym_7900
    linarith
  have h1 : (s ^ 2) ^ (p - 1) = (s ^ (p - 1)) ^ 2 := by ring
  rw [hm, hcyc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h1
  have h2 := zpow_right_injective₀ (by linarith : 0 < N) hN1.ne' h1
  push_cast [Nat.cast_sub hp.one_le] at h2
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hm0 : m < 0 := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  nlinarith

theorem finrank_le_of_prime_lem_3 (w : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hp : p.Prime) :
    aux_sym_7900 w (p : F) ≤ finrank ℚ F := by
  rcases le_or_gt (aux_sym_7900 w (p : F)) 0 with h0 | h0
  · exact h0.trans (Nat.cast_nonneg _)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, aux_sym_7900 w (p : F) = m :=
    ⟨(aux_sym_7900 w (p : F)).toNat, (Int.toNat_of_nonneg h0.le).symm⟩
  have h_step_9840 : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcast : (p : F) = ((p : 𝓞 F) : F) := by simp
  have h1 : w.valuation F (p : F) ≠ 0 := by
    rw [hcast, HeightOneSpectrum.valuation_of_algebraMap]
    exact w.intValuation_ne_zero _ h_step_9840
  have aux_sym_1515 : w.valuation F (p : F) = WithZero.exp (-(m : ℤ)) := by
    rw [← WithZero.exp_log h1]
    congr 1
    have : aux_sym_7900 w (p : F) = -WithZero.log (w.valuation F (p : F)) := rfl
    omega
  have hdvd : w.asIdeal ^ m ∣ Ideal.span {(p : 𝓞 F)} := by
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
    convert aux_sym_1515.le using 2
    simp
  have hnorm : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ finrank ℚ F := by
    rw [Ideal.absNorm_span_singleton, show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp [Int.natAbs_pow]
  have h2 : Ideal.absNorm w.asIdeal ^ m ∣ p ^ finrank ℚ F := by
    rw [← hnorm, ← map_pow]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  have hm1 : 1 ≤ m := by omega
  have h3 : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℚ F := (dvd_pow_self _ (by omega)).trans h2
  obtain ⟨f, -, hfe⟩ := (Nat.dvd_prime_pow hp).1 h3
  have hlt := HeightOneSpectrum.one_lt_absNorm w
  have hf1 : f ≠ 0 := by
    rintro rfl
    simp [hfe] at hlt
  have hle : p ^ m ≤ p ^ finrank ℚ F :=
    calc p ^ m ≤ Ideal.absNorm w.asIdeal ^ m :=
          Nat.pow_le_pow_left (by rw [hfe]; exact Nat.le_self_pow hf1 p) m
      _ ≤ p ^ finrank ℚ F := Nat.le_of_dvd (pow_pos hp.pos _) h2
  have := (Nat.pow_le_pow_iff_right hp.one_lt).1 hle
  omega

theorem galois_intermediate_field_ne_zero_of_prime_lem (w : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hp : p.Prime)
    (hw : w.valuation F (p : F) < 1) :
    ∃ v : AbsoluteValue (AlgebraicClosure F) ℝ, IsNonarchimedean v ∧
      (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-aux_sym_7900 w x)) ∧
      ∀ (K : IntermediateField F (AlgebraicClosure F)), FiniteDimensional F K →
        ∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → ζ ≠ 1 →
          (∀ σ ∈ K.fixingSubgroup, (∀ y, v (σ y) = v y) → σ ζ = ζ) →
            (p : ℤ) - 1 ≤ finrank F K * aux_sym_7900 w (p : F) := by
  have : Fact p.Prime := ⟨hp⟩
  let aux_sym_1660 := w.adicCompletion F
  let Ω := AlgebraicClosure aux_sym_1660
  let ι := algHomDef_91 w
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have h_step_27311 : ∀ y, (auxDef_8663 w).comp (f := ι.toRingHom) hinj y = auxDef_8663 w (ι y) := fun _ => rfl
  refine ⟨(auxDef_8663 w).comp (f := ι.toRingHom) hinj, fun x y => ?_, fun x hx => ?_, ?_⟩
  · simp only [h_step_27311, map_add]
    exact aux_lem_1160 w _ _
  · rw [h_step_27311, ι.commutes, IsScalarTower.algebraMap_apply F aux_sym_1660 Ω, aux_eq_lem_5253, spectralNorm_extends,
      ideal_alg_hom_eq_lem_8 w x hx]
  intro L hL ζ h_step_35904 hζ1 hD
  let _ : Algebra (AlgebraicClosure F) Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) Ω :=
    IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  have : CharZero aux_sym_1660 := charZero_of_injective_algebraMap (algebraMap F aux_sym_1660).injective
  set z := ι ζ with h_step_4499
  have aux_sym_10234 : z ≠ 1 := fun h => hζ1 (hinj (by rw [← h_step_4499, h, map_one]))
  have hz : IsPrimitiveRoot z p := by
    have h_step_2415 : z ^ p = 1 := by rw [h_step_4499, ← map_pow, h_step_35904, map_one]
    have := IsPrimitiveRoot.orderOf z
    rwa [orderOf_eq_prime h_step_2415 aux_sym_10234] at this
  let σ : Gal(Ω/aux_sym_1660) → (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    fun τ => (τ.restrictScalars F).restrictNormal (AlgebraicClosure F)
  have hσ : ∀ τ y, ι (σ τ y) = τ (ι y) := fun τ y => AlgEquiv.restrictNormal_commutes _ _ y
  have h_step_18722 : ∀ τ y, (auxDef_8663 w).comp (f := ι.toRingHom) hinj (σ τ y) =
      (auxDef_8663 w).comp (f := ι.toRingHom) hinj y := fun τ y => by
    rw [h_step_27311, h_step_27311, hσ, aux_eq_lem_5253, aux_eq_lem_5253]
    exact (spectralNorm_eq_of_equiv τ _).symm
  have h_step_43093 : ∀ τ τ' : Gal(Ω/aux_sym_1660), (∀ a ∈ L, σ τ a = σ τ' a) → τ z = τ' z := by
    intro τ τ' h
    have hmem : (σ τ)⁻¹ * σ τ' ∈ L.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      rw [AlgEquiv.mul_apply, ← h x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have hpres : ∀ y, (auxDef_8663 w).comp (f := ι.toRingHom) hinj (((σ τ)⁻¹ * σ τ') y) =
        (auxDef_8663 w).comp (f := ι.toRingHom) hinj y := by
      intro y
      rw [AlgEquiv.mul_apply, ← h_step_18722 τ, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, h_step_18722 τ']
    have h1 := hD _ hmem hpres
    rw [AlgEquiv.mul_apply] at h1
    have h2 : σ τ' ζ = σ τ ζ := by
      have := congrArg (σ τ) h1
      rwa [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
    rw [h_step_4499, ← hσ, ← hσ, h2]
  set x := z - 1 with h_step_5469
  have hx0 : x ≠ 0 := sub_ne_zero.mpr aux_sym_10234
  have h_step_17582 : IsIntegral aux_sym_1660 x := Algebra.IsIntegral.isIntegral x
  have := hL
  let Φ : (L →ₐ[F] AlgebraicClosure F) → Ω := fun φ =>
    if h : ∃ τ : Gal(Ω/aux_sym_1660), ((σ τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp L.val) = φ
    then h.choose z - 1 else 0
  have hroots : ∀ y ∈ (minpoly aux_sym_1660 x).rootSet Ω, y ∈ Finset.univ.image Φ := by
    intro y hy
    rw [Polynomial.mem_rootSet] at hy
    have hm : minpoly aux_sym_1660 y = minpoly aux_sym_1660 x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h_step_17582) hy.2
        (minpoly.monic h_step_17582)).symm
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).mp hm
    have hτ' : τ z - 1 = y := by simpa [AlgEquiv.smul_def, h_step_5469] using hτ
    have hex : ∃ τ' : Gal(Ω/aux_sym_1660), ((σ τ' : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp
        L.val) = (σ τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp L.val := ⟨τ, rfl⟩
    refine Finset.mem_image.mpr
      ⟨(σ τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp L.val, Finset.mem_univ _, ?_⟩
    simp only [Φ, hex, ↓reduceDIte]
    rw [← hτ', h_step_43093 _ τ]
    intro a ha
    have := AlgHom.congr_fun hex.choose_spec ⟨a, ha⟩
    simpa using this
  have aux_sym_8921 : (minpoly aux_sym_1660 x).natDegree ≤ finrank F L := by
    rw [← Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable aux_sym_1660 x)
      (IsAlgClosed.splits ((minpoly aux_sym_1660 x).map (algebraMap aux_sym_1660 Ω)))]
    calc Fintype.card ((minpoly aux_sym_1660 x).rootSet Ω)
        = ((minpoly aux_sym_1660 x).rootSet Ω).toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image Φ).card := by
          apply Finset.card_le_card
          intro y hy
          rw [Set.mem_toFinset] at hy
          exact hroots y hy
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Nat.card (L →ₐ[F] AlgebraicClosure F) := by
          rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ ≤ finrank F L := card_algHom_le_finrank _ _ _
  have h_step_40436 : 0 < (minpoly aux_sym_1660 x).natDegree := minpoly.natDegree_pos h_step_17582
  have ha0 := minpoly.coeff_zero_ne_zero h_step_17582 hx0
  obtain ⟨k, hk⟩ := ideal_norm_eq_lem w _ ha0
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with hN
  have hN1 : 1 < N := by
    rw [hN]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  set s := spectralNorm aux_sym_1660 Ω x with hs
  set D := (minpoly aux_sym_1660 x).natDegree with h_step_7547
  have hsn : s ^ D = N ^ k := by
    rw [hs, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, hk, one_div,
      Real.rpow_inv_natCast_pow (zpow_nonneg (by linarith) _) h_step_40436.ne']
  have hpz : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcyc : s ^ (p - 1) = N ^ (-aux_sym_7900 w (p : F)) := by
    have h := eq_of_prime_lem_151 (auxDef_8663 w) (aux_lem_1160 w) hz
    have h2 : auxDef_8663 w (1 - z) = s := by rw [AbsoluteValue.map_sub, aux_eq_lem_5253]
    rw [h2] at h
    rw [← h, aux_eq_lem_5253, ← map_natCast (algebraMap aux_sym_1660 Ω), spectralNorm_extends,
      ← map_natCast (algebraMap F aux_sym_1660), ideal_alg_hom_eq_lem_8 w _ hpz]
  have he1 : 0 < aux_sym_7900 w (p : F) := by
    have aux_sym_10642 : w.valuation F (p : F) ≠ 0 := by simpa using hpz
    have h : WithZero.log (w.valuation F (p : F)) < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log aux_sym_10642, WithZero.exp_zero]
      exact hw
    unfold aux_sym_7900
    linarith
  have h1 : (s ^ D) ^ (p - 1) = (s ^ (p - 1)) ^ D := by ring
  rw [hsn, hcyc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h1
  have h2 := zpow_right_injective₀ (by linarith : 0 < N) hN1.ne' h1
  push_cast [Nat.cast_sub hp.one_le] at h2
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hD1 : (1 : ℤ) ≤ D := by exact_mod_cast h_step_40436
  have h_step_48837 : (D : ℤ) ≤ finrank F L := by exact_mod_cast aux_sym_8921
  have aux_sym_6142 : k ≤ -1 := by
    by_contra hc
    have hc' : 0 ≤ k := by omega
    nlinarith
  nlinarith

end WeierstrassGaloisNs
end AuxNs3019
