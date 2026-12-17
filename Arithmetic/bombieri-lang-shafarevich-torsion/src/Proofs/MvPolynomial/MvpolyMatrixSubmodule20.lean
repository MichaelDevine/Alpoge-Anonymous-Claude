module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule27
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapInjective
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial AuxNs5437 MvpolySubmoduleNs

variable {ι B : Type*} [CommRing B]

section Ring

variable [DecidableEq ι] [Fintype ι]

private def finsetFinsuppDef_13 (J : Finset ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private def finsetDef_394 (J : Finset ι) : MvPolynomial ι B := monomial (finsetFinsuppDef_13 J) 1

private theorem mvpoly_eq_of_finset_lem_4 (J : Finset ι) (N : ℕ) :
    (finsetDef_394 J : MvPolynomial ι B) ^ N = monomial (N • finsetFinsuppDef_13 J) 1 := by
  rw [finsetDef_394, monomial_pow, one_pow]

private theorem eq_of_finset_lem_343 (J : Finset ι) (N : ℕ) :
    mvpolyRingHomDef_11 ι B (finsetDef_394 J ^ N) = AddMonoidAlgebra.single (finsetDef_73 J N) 1 := by
  rw [mvpoly_eq_of_finset_lem_4, aux_eq_lem_2123]
  congr 1
  funext i
  by_cases hi : i ∈ J <;> simp [auxDef_4238, finsetFinsuppDef_13, finsetDef_73, hi]

private theorem mvpoly_of_finset_lem_2 {J : Finset ι} {i : ι} (hi : i ∈ J) :
    X i ∣ (finsetDef_394 J : MvPolynomial ι B) :=
  X_dvd_monomial.2 (Or.inr (by simp [finsetFinsuppDef_13, hi]))

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) (J : Finset ι)

private abbrev idealLocalizationDef_2 := Localization.Away (Ideal.Quotient.mk 𝔞 (X c))

private abbrev auxDef_6737 := Localization.Away
  (algebraMap (MvPolynomial ι B ⧸ 𝔞) (idealLocalizationDef_2 𝔞 c) (Ideal.Quotient.mk 𝔞 (finsetDef_394 J)))

private def mvpolyIdealAlgHomDef_18 : MvPolynomial ι B →ₐ[B] auxDef_6737 𝔞 c J :=
  (IsScalarTower.toAlgHom B (idealLocalizationDef_2 𝔞 c) (auxDef_6737 𝔞 c J)).comp
    ((IsScalarTower.toAlgHom B (MvPolynomial ι B ⧸ 𝔞) (idealLocalizationDef_2 𝔞 c)).comp
      (Ideal.Quotient.mkₐ B 𝔞))

private theorem mvpoly_ideal_eq_lem (p : MvPolynomial ι B) :
    mvpolyIdealAlgHomDef_18 𝔞 c J p = algebraMap (idealLocalizationDef_2 𝔞 c) (auxDef_6737 𝔞 c J)
      (algebraMap (MvPolynomial ι B ⧸ 𝔞) (idealLocalizationDef_2 𝔞 c) (Ideal.Quotient.mk 𝔞 p)) :=
  rfl

variable {J} in
private theorem aux_lem_17241 {i : ι} (hi : i ∈ J) : IsUnit (mvpolyIdealAlgHomDef_18 𝔞 c J (X i)) := by
  refine isUnit_of_dvd_unit (map_dvd _ (mvpoly_of_finset_lem_2 hi)) ?_
  rw [mvpoly_ideal_eq_lem]
  exact IsLocalization.Away.algebraMap_isUnit _

private def prodDef_29 (a : ι → ℤ) : auxDef_6737 𝔞 c J :=
  ∏ i, if h : i ∈ J then ↑((aux_lem_17241 𝔞 c h).unit ^ a i)
    else mvpolyIdealAlgHomDef_18 𝔞 c J (X i) ^ (a i).toNat

private theorem aux_eq_lem_12766 : prodDef_29 𝔞 c J 0 = 1 := by
  simp [prodDef_29]

variable {J} in
private theorem aux_eq_lem_8652 {a b : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (hb : ∀ i ∉ J, 0 ≤ b i) :
    prodDef_29 𝔞 c J (a + b) = prodDef_29 𝔞 c J a * prodDef_29 𝔞 c J b := by
  rw [prodDef_29, prodDef_29, prodDef_29, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, zpow_add]
  · simp only [h, dite_false, Pi.add_apply, Int.toNat_add (ha i h) (hb i h), pow_add]

variable {J} in
private theorem aux_eq_lem_4442 {a : ι → ℤ} (ha : ∀ i ∉ J, a i = 0) :
    prodDef_29 𝔞 c J (-a) * prodDef_29 𝔞 c J a = 1 := by
  rw [← aux_eq_lem_8652 _ _ (fun i hi => by simp [ha i hi]) (fun i hi => (ha i hi).ge),
    neg_add_cancel, aux_eq_lem_12766]

private theorem aux_eq_lem_3964 (d : ι →₀ ℕ) :
    prodDef_29 𝔞 c J (auxDef_4238 ι d) = mvpolyIdealAlgHomDef_18 𝔞 c J (monomial d 1) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    prodDef_29]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, auxDef_4238]
  · simp [h, auxDef_4238]

private def linearMapFinsuppDef : auxDef_7772 ι B →ₗ[B] auxDef_6737 𝔞 c J :=
  Finsupp.linearCombination B (prodDef_29 𝔞 c J) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv B).toLinearMap

private theorem coeff_sum_eq_lem_10 (f : auxDef_7772 ι B) :
    linearMapFinsuppDef 𝔞 c J f = f.coeff.sum fun a r => r • prodDef_29 𝔞 c J a := by
  simp [linearMapFinsuppDef, Finsupp.linearCombination_apply]

private theorem aux_eq_lem_10319 (a : ι → ℤ) (r : B) :
    linearMapFinsuppDef 𝔞 c J (AddMonoidAlgebra.single a r) = r • prodDef_29 𝔞 c J a := by
  simp [linearMapFinsuppDef]

variable {J} in
private theorem aux_eq_lem_5787 {f g : auxDef_7772 ι B} (hf : AuxNs6681 J f) (hg : AuxNs6681 J g) :
    linearMapFinsuppDef 𝔞 c J (f * g) = linearMapFinsuppDef 𝔞 c J f * linearMapFinsuppDef 𝔞 c J g := by
  rw [AddMonoidAlgebra.mul_def, map_finsuppSum, coeff_sum_eq_lem_10, coeff_sum_eq_lem_10,
    Finsupp.sum_mul]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun b hb => ?_
  rw [aux_eq_lem_10319, aux_eq_lem_8652 _ _ (fun i hi => hf a ha i hi)
    (fun i hi => hg b hb i hi), smul_mul_smul_comm]

private theorem eq_of_mvpoly_lem_250 (p : MvPolynomial ι B) :
    linearMapFinsuppDef 𝔞 c J (mvpolyRingHomDef_11 ι B p) = mvpolyIdealAlgHomDef_18 𝔞 c J p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [aux_eq_lem_2123, aux_eq_lem_10319, aux_eq_lem_3964, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {J} in
private theorem of_mvpoly_lem_262 {a : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (p : MvPolynomial ι B) :
    linearMapFinsuppDef 𝔞 c J (AddMonoidAlgebra.single a 1 * mvpolyRingHomDef_11 ι B p) =
      prodDef_29 𝔞 c J a * mvpolyIdealAlgHomDef_18 𝔞 c J p := by
  rw [aux_eq_lem_5787 _ _ (of_finset_lem_276 ha 1) (of_mvpoly_finset_lem_16 J p), aux_eq_lem_10319,
    one_smul, eq_of_mvpoly_lem_250]

end Ring

section AuxStruct121

variable [DecidableEq ι] [Fintype ι] (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) {J : Finset ι}

private theorem aux_sym_7359 (hc : c ∈ J) {q : MvPolynomial ι B}
    (hq : mvpolyIdealAlgHomDef_18 𝔞 c J q = 0) : ∃ K : ℕ, finsetDef_394 J ^ K * q ∈ 𝔞 := by
  rw [mvpoly_ideal_eq_lem, IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap
    (MvPolynomial ι B ⧸ 𝔞) (idealLocalizationDef_2 𝔞 c) (Ideal.Quotient.mk 𝔞 (finsetDef_394 J))))] at hq
  obtain ⟨⟨_, hm⟩, aux_sym_1714⟩ := hq
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  have hn : algebraMap (MvPolynomial ι B ⧸ 𝔞) (idealLocalizationDef_2 𝔞 c)
      (Ideal.Quotient.mk 𝔞 (finsetDef_394 J ^ n * q)) = 0 := by
    rwa [map_mul, map_pow, map_mul, map_pow]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk 𝔞 (X c)))] at hn
  obtain ⟨⟨_, hk⟩, h_step_36560⟩ := hn
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hk
  have h_step_27636 : X c ^ k * (finsetDef_394 J ^ n * q) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact h_step_36560
  obtain ⟨t, ht⟩ := pow_dvd_pow_of_dvd (mvpoly_of_finset_lem_2 (B := B) hc) k
  refine ⟨k + n, ?_⟩
  have : finsetDef_394 J ^ (k + n) * q = t * (X c ^ k * (finsetDef_394 J ^ n * q)) := by
    rw [pow_add, ht]
    ring
  rw [this]
  exact 𝔞.mul_mem_left t h_step_27636

private theorem aux_eq_lem_13387 (hc : c ∈ J) (y : auxDef_6737 𝔞 c J) :
    ∃ f, AuxNs6681 J f ∧ linearMapFinsuppDef 𝔞 c J f = y := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap (MvPolynomial ι B ⧸ 𝔞)
    (idealLocalizationDef_2 𝔞 c) (Ideal.Quotient.mk 𝔞 (finsetDef_394 J))) y
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk 𝔞 (X c)) a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  set b : ι →₀ ℕ := n • finsetFinsuppDef_13 J + Finsupp.single c m
  have hb : ∀ i ∉ J, auxDef_4238 ι b i = 0 := fun i hi => by
    have hci : c ≠ i := fun h => hi (h ▸ hc)
    simp [auxDef_4238, b, finsetFinsuppDef_13, hi, hci]
  have h_step_16576 : (monomial b 1 : MvPolynomial ι B) = finsetDef_394 J ^ n * X c ^ m := by
    rw [mvpoly_eq_of_finset_lem_4, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have hy : y * mvpolyIdealAlgHomDef_18 𝔞 c J (monomial b 1) = mvpolyIdealAlgHomDef_18 𝔞 c J q := by
    rw [h_step_16576, map_mul, map_pow, map_pow, mvpoly_ideal_eq_lem, mvpoly_ideal_eq_lem, ← mul_assoc, ha,
      ← map_pow, ← map_mul, hr, mvpoly_ideal_eq_lem]
  refine ⟨AddMonoidAlgebra.single (-auxDef_4238 ι b) 1 * mvpolyRingHomDef_11 ι B q,
    of_finset_lem_327 (fun i hi => by simp [hb i hi]) (of_mvpoly_finset_lem_16 J q), ?_⟩
  rw [of_mvpoly_lem_262 _ _ (fun i hi => by simp [hb i hi]), ← hy,
    ← aux_eq_lem_3964, mul_left_comm, aux_eq_lem_4442 _ _ hb, mul_one]

end AuxStruct121

section Complex

variable [DecidableEq ι] [Fintype ι] (C : AuxNs5437 ι B) (J : Finset ι)

private def submoduleDef_106 (n : ℕ) : Submodule B (Fin n → auxDef_7772 ι B) :=
  Submodule.pi Set.univ fun _ => submoduleFinsetDef_10 J

omit [DecidableEq ι] [Fintype ι] in
private theorem iff_of_finset_lem_4 {J : Finset ι} {n : ℕ} {v : Fin n → auxDef_7772 ι B} :
    v ∈ submoduleDef_106 J n ↔ ∀ l, AuxNs6681 J (v l) := by
  simp [submoduleDef_106, Submodule.mem_pi, iff_of_finset_lem_26]

private abbrev matrixLinearMapDef_22 :
    (Fin (C.rank 1) → auxDef_7772 ι B) →ₗ[B] (Fin (C.rank 0) → auxDef_7772 ι B) :=
  (Matrix.mulVecLin ((C.diff 0).map (mvpolyRingHomDef_11 ι B))).restrictScalars B

private abbrev submoduleComapDef_9 :=
  submoduleDef_106 J (C.rank 0) ⧸ (Submodule.map (matrixLinearMapDef_22 C) (submoduleDef_106 J (C.rank 1))).comap
    (submoduleDef_106 J (C.rank 0)).subtype

omit [DecidableEq ι] [Fintype ι] in
private theorem matrix_eq_of_mvpoly_lem (s : auxDef_7772 ι B)
    (p : Fin (C.rank 1) → MvPolynomial ι B) :
    matrixLinearMapDef_22 C (s • (mvpolyRingHomDef_11 ι B ∘ p)) = s • (mvpolyRingHomDef_11 ι B ∘ (C.diff 0).mulVec p) := by
  funext k
  simp [RingHom.map_mulVec]

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι)

private abbrev linearMapDef_127 :
    (Fin (C.rank 0) → auxDef_7772 ι B) →ₗ[B] (Fin (C.rank 0) → auxDef_6737 𝔞 c J) :=
  LinearMap.compLeft (linearMapFinsuppDef 𝔞 c J) _

variable {C J 𝔞 c}

private theorem eq_zero_of_mvpoly_matrix_lem
    (h_step_5657 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {w : Fin (C.rank 1) → auxDef_7772 ι B} (hw : ∀ l, AuxNs6681 J (w l)) :
    linearMapDef_127 C J 𝔞 c (matrixLinearMapDef_22 C w) = 0 := by
  obtain ⟨N, p, rfl⟩ := mvpoly_eq_of_finset_lem_13 w hw
  have hmem := (h_step_5657 _).1 ⟨p, rfl⟩
  funext k
  rw [matrix_eq_of_mvpoly_lem]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  rw [of_mvpoly_lem_262 _ _ (le_of_finset_lem_21 _), mvpoly_ideal_eq_lem,
    Ideal.Quotient.eq_zero_iff_mem.2 (hmem k), map_zero, map_zero, mul_zero]

private theorem eq_of_mvpoly_matrix_lem_15 (hc : c ∈ J)
    (h_step_5657 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {v : Fin (C.rank 0) → auxDef_7772 ι B} (aux_sym_6589 : ∀ k, AuxNs6681 J (v k))
    (h0 : linearMapDef_127 C J 𝔞 c v = 0) : ∃ w, (∀ l, AuxNs6681 J (w l)) ∧ matrixLinearMapDef_22 C w = v := by
  obtain ⟨N, p, rfl⟩ := mvpoly_eq_of_finset_lem_13 v aux_sym_6589
  have hp : ∀ k, mvpolyIdealAlgHomDef_18 𝔞 c J (p k) = 0 := fun k => by
    have h := congrFun h0 k
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    rw [of_mvpoly_lem_262 _ _ (le_of_finset_lem_21 _)] at h
    have hu := aux_eq_lem_4442 𝔞 c (J := J) (a := finsetDef_73 J N)
      (fun i hi => by simp [finsetDef_73, hi])
    calc mvpolyIdealAlgHomDef_18 𝔞 c J (p k)
        = prodDef_29 𝔞 c J (finsetDef_73 J N) *
          (prodDef_29 𝔞 c J (-finsetDef_73 J N) * mvpolyIdealAlgHomDef_18 𝔞 c J (p k)) := by
          rw [← mul_assoc, mul_comm (prodDef_29 _ _ _ (finsetDef_73 J N)), hu, one_mul]
      _ = 0 := by rw [h, mul_zero]
  choose K hK using fun k => aux_sym_7359 𝔞 c hc (hp k)
  set K' := ∑ k, K k
  have hK' : ∀ k, ((finsetDef_394 J : MvPolynomial ι B) ^ K' • p) k ∈ 𝔞 := fun k => by
    have hle : K k ≤ K' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [Pi.smul_apply, smul_eq_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact 𝔞.mul_mem_left _ (hK k)
  obtain ⟨u, hu⟩ := (h_step_5657 _).2 hK'
  refine ⟨AddMonoidAlgebra.single (-finsetDef_73 J ↑(N + K')) (1 : B) • (mvpolyRingHomDef_11 ι B ∘ u),
    fun l => of_finset_lem_327 (le_of_finset_lem_21 _) (of_mvpoly_finset_lem_16 J _), ?_⟩
  have he : -finsetDef_73 J ↑(N + K') + finsetDef_73 J ↑K' = -finsetDef_73 J N := by
    funext i
    simp only [finsetDef_73, Pi.add_apply, Pi.neg_apply]
    split_ifs <;> push_cast; ring
  rw [matrix_eq_of_mvpoly_lem, hu]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul,
    eq_of_finset_lem_343, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, he]

private def mvpolyDef_248
    (h_step_5657 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    submoduleComapDef_9 C J →ₗ[B] (Fin (C.rank 0) → auxDef_6737 𝔞 c J) :=
  Submodule.liftQ _ (linearMapDef_127 C J 𝔞 c ∘ₗ (submoduleDef_106 J (C.rank 0)).subtype) (by
    rintro ⟨v, aux_sym_6589⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change matrixLinearMapDef_22 C w = v at hwv
    rw [LinearMap.mem_ker]
    change linearMapDef_127 C J 𝔞 c v = 0
    rw [← hwv]
    exact eq_zero_of_mvpoly_matrix_lem h_step_5657 (iff_of_finset_lem_4.1 hw))

private theorem bijective_of_mvpoly_matrix_lem (hc : c ∈ J)
    (h_step_5657 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    Function.Bijective (mvpolyDef_248 (J := J) (c := c) h_step_5657) := by
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ?_), fun y => ?_⟩
  · rintro ⟨v, aux_sym_6589⟩ h0
    obtain ⟨w, hw, hwv⟩ :=
      eq_of_mvpoly_matrix_lem_15 hc h_step_5657 (iff_of_finset_lem_4.1 aux_sym_6589) (LinearMap.mem_ker.1 h0)
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨w, iff_of_finset_lem_4.2 hw, hwv⟩)
  · choose f hf using fun k => aux_eq_lem_13387 𝔞 c hc (y k)
    refine ⟨Submodule.Quotient.mk ⟨f, iff_of_finset_lem_4.2 fun k => (hf k).1⟩, ?_⟩
    funext k
    exact (hf k).2

omit [DecidableEq ι] [Fintype ι] in
private theorem of_mvpoly_matrix_lem_19 [Finite ι] (hc : c ∈ J)
    (h_step_5657 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    [Module.Flat B (idealLocalizationDef_2 𝔞 c)] : Module.Flat B (submoduleComapDef_9 C J) := by
  classical
  have := Fintype.ofFinite ι
  have : Module.Flat B (Fin (C.rank 0) → auxDef_6737 𝔞 c J) := Module.Flat.of_linearEquiv
    (DirectSum.linearEquivFunOnFintype B (Fin (C.rank 0)) fun _ => auxDef_6737 𝔞 c J).symm
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ (bijective_of_mvpoly_matrix_lem hc h_step_5657))

end Complex

section Retract

variable [Fintype ι] (C : AuxNs5437 ι B) (J : Finset ι) (d : ℤ)

private def linearMapDef_9 (k : ℕ) :
    (Fin (C.rank k) → auxDef_7772 ι B) →ₗ[B] (Fin (C.rank k) → auxDef_7772 ι B) :=
  LinearMap.pi fun l => linearMapDef_98 (d - C.twist k l) ∘ₗ LinearMap.proj l

private theorem aux_mem_lem_603 {k : ℕ} {v : Fin (C.rank k) → auxDef_7772 ι B}
    (aux_sym_6589 : ∀ l, AuxNs6681 J (v l)) : linearMapDef_9 C d k v ∈ C.submoduleFinsetFinsuppDef k J d :=
  fun l => ⟨of_finset_lem_297 _ (aux_sym_6589 l), aux_iff_lem_1304.2 (aux_mem_lem_840 _ _)⟩

private theorem aux_eq_lem_8123 {k : ℕ} {v : Fin (C.rank k) → auxDef_7772 ι B}
    (aux_sym_6589 : v ∈ C.submoduleFinsetFinsuppDef k J d) : linearMapDef_9 C d k v = v :=
  funext fun l => aux_eq_lem_10820 (aux_iff_lem_1304.1 (aux_sym_6589 l).2)

private theorem aux_le_lem_1942 (k : ℕ) :
    C.submoduleFinsetFinsuppDef k J d ≤ submoduleDef_106 J (C.rank k) :=
  fun _ aux_sym_6589 => iff_of_finset_lem_4.2 fun l => (aux_sym_6589 l).1

private theorem aux_eq_lem_7148 (w : Fin (C.rank 1) → auxDef_7772 ι B) :
    linearMapDef_9 C d 0 (matrixLinearMapDef_22 C w) = matrixLinearMapDef_22 C (linearMapDef_9 C d 1 w) := by
  funext k
  simp only [linearMapDef_9, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : C.diff 0 k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := C.homogeneous 0 k l h
  have h1 : C.twist (0 + 1) l = C.twist 1 l := rfl
  have h2 : d - C.twist 0 k = n + (d - C.twist 1 l) := by omega
  rw [h2, aux_eq_lem_13204 _ (mem_of_mvpoly_lem_120 hh)]

private def submoduleLinearMapDef_6 : C.matrixSubmoduleFinsetDef_2 J d →ₗ[B] submoduleComapDef_9 C J :=
  Submodule.mapQ _ _ (Submodule.inclusion (aux_le_lem_1942 C J d 0)) (by
    rintro ⟨v, aux_sym_6589⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    exact Submodule.mem_comap.2 (Submodule.mem_comap.2
      (Submodule.mem_map.2 ⟨w, aux_le_lem_1942 C J d 1 hw, hwv⟩)))

private def submoduleLinearMapDef_15 : submoduleComapDef_9 C J →ₗ[B] C.matrixSubmoduleFinsetDef_2 J d :=
  Submodule.mapQ _ _ ((linearMapDef_9 C d 0 ∘ₗ (submoduleDef_106 J (C.rank 0)).subtype).codRestrict
    (C.submoduleFinsetFinsuppDef 0 J d) fun v => aux_mem_lem_603 C J d (iff_of_finset_lem_4.1 v.2)) (by
    rintro ⟨v, aux_sym_6589⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change matrixLinearMapDef_22 C w = v at hwv
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨linearMapDef_9 C d 1 w, aux_mem_lem_603 C J d (iff_of_finset_lem_4.1 hw), ?_⟩))
    rw [← aux_eq_lem_7148, hwv]
    rfl)

private theorem linear_map_eq_lem_44 :
    submoduleLinearMapDef_15 C J d ∘ₗ submoduleLinearMapDef_6 C J d = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
  exact congrArg _ (Subtype.ext (aux_eq_lem_8123 C J d v.2))

end Retract

theorem aux_lem_16689 : mvpolyMatrixIdealDef_2 := by
  intro ι B _ _ C 𝔞 _ h_step_5657 aux_sym_10493 J aux_sym_5952 d
  classical
  obtain ⟨c, hc⟩ := aux_sym_5952
  have := aux_sym_10493 c
  have := of_mvpoly_matrix_lem_19 hc h_step_5657 (C := C) (𝔞 := 𝔞)
  exact Module.Flat.of_retract (submoduleLinearMapDef_6 C J d) (submoduleLinearMapDef_15 C J d)
    (linear_map_eq_lem_44 C J d)

end aux_sym_5167.aux_sym_6953.AuxNs41
