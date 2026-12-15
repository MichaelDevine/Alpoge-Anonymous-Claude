module
public import Proofs.MatrixLinear.MatrixLinearNs8Submodule34
public import Proofs.MatrixLinear.MatrixLinearLaurentNsLaurentInjEq106
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial MatrixLinearNs2248 MatrixLinearLaurentNs

variable {ι B : Type*} [CommRing B]

section Ring

variable [DecidableEq ι] [Fintype ι]

private def mvpolyPolyDef_1428 (J : Finset ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private def mvpolyPolyDef_1264 (J : Finset ι) : MvPolynomial ι B := monomial (mvpolyPolyDef_1428 J) 1

private theorem mvpoly_poly_eq_lem_318 (J : Finset ι) (N : ℕ) :
    (mvpolyPolyDef_1264 J : MvPolynomial ι B) ^ N = monomial (N • mvpolyPolyDef_1428 J) 1 := by
  rw [mvpolyPolyDef_1264, monomial_pow, one_pow]

private theorem matrix_linear_eq_lem_11034 (J : Finset ι) (N : ℕ) :
    mvpolyPolyDef_992 ι B (mvpolyPolyDef_1264 J ^ N) = AddMonoidAlgebra.single (IsMatrixLinearLePred22 J N) 1 := by
  rw [mvpoly_poly_eq_lem_318, matrix_linear_eq_lem_1688]
  congr 1
  funext i
  by_cases hi : i ∈ J <;> simp [matrixLinearDef_472, mvpolyPolyDef_1428, IsMatrixLinearLePred22, hi]

private theorem mvpoly_poly_dvd_lem_6 {J : Finset ι} {i : ι} (hi : i ∈ J) :
    X i ∣ (mvpolyPolyDef_1264 J : MvPolynomial ι B) :=
  X_dvd_monomial.2 (Or.inr (by simp [mvpolyPolyDef_1428, hi]))

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) (J : Finset ι)

private abbrev idealDef_302 := Localization.Away (Ideal.Quotient.mk 𝔞 (X c))

private abbrev IsAbsExistsPred186 := Localization.Away
  (algebraMap (MvPolynomial ι B ⧸ 𝔞) (idealDef_302 𝔞 c) (Ideal.Quotient.mk 𝔞 (mvpolyPolyDef_1264 J)))

private def mvpolyPolyIdealDef_140 : MvPolynomial ι B →ₐ[B] IsAbsExistsPred186 𝔞 c J :=
  (IsScalarTower.toAlgHom B (idealDef_302 𝔞 c) (IsAbsExistsPred186 𝔞 c J)).comp
    ((IsScalarTower.toAlgHom B (MvPolynomial ι B ⧸ 𝔞) (idealDef_302 𝔞 c)).comp
      (Ideal.Quotient.mkₐ B 𝔞))

private theorem mvpoly_poly_ideal_eq_lem_4 (p : MvPolynomial ι B) :
    mvpolyPolyIdealDef_140 𝔞 c J p = algebraMap (idealDef_302 𝔞 c) (IsAbsExistsPred186 𝔞 c J)
      (algebraMap (MvPolynomial ι B ⧸ 𝔞) (idealDef_302 𝔞 c) (Ideal.Quotient.mk 𝔞 p)) :=
  rfl

variable {J} in
private theorem matrix_linear_eq_lem_7348 {i : ι} (hi : i ∈ J) : IsUnit (mvpolyPolyIdealDef_140 𝔞 c J (X i)) := by
  refine isUnit_of_dvd_unit (map_dvd _ (mvpoly_poly_dvd_lem_6 hi)) ?_
  rw [mvpoly_poly_ideal_eq_lem_4]
  exact IsLocalization.Away.algebraMap_isUnit _

private def prodDef_64 (a : ι → ℤ) : IsAbsExistsPred186 𝔞 c J :=
  ∏ i, if h : i ∈ J then ↑((matrix_linear_eq_lem_7348 𝔞 c h).unit ^ a i)
    else mvpolyPolyIdealDef_140 𝔞 c J (X i) ^ (a i).toNat

private theorem matrix_linear_le_lem_1918 : prodDef_64 𝔞 c J 0 = 1 := by
  simp [prodDef_64]

variable {J} in
private theorem matrix_linear_eq_lem_7430 {a b : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (hb : ∀ i ∉ J, 0 ≤ b i) :
    prodDef_64 𝔞 c J (a + b) = prodDef_64 𝔞 c J a * prodDef_64 𝔞 c J b := by
  rw [prodDef_64, prodDef_64, prodDef_64, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, zpow_add]
  · simp only [h, dite_false, Pi.add_apply, Int.toNat_add (ha i h) (hb i h), pow_add]

variable {J} in
private theorem matrix_linear_eq_lem_3670 {a : ι → ℤ} (ha : ∀ i ∉ J, a i = 0) :
    prodDef_64 𝔞 c J (-a) * prodDef_64 𝔞 c J a = 1 := by
  rw [← matrix_linear_eq_lem_7430 _ _ (fun i hi => by simp [ha i hi]) (fun i hi => (ha i hi).ge),
    neg_add_cancel, matrix_linear_le_lem_1918]

private theorem matrix_linear_eq_lem_3256 (d : ι →₀ ℕ) :
    prodDef_64 𝔞 c J (matrixLinearDef_472 ι d) = mvpolyPolyIdealDef_140 𝔞 c J (monomial d 1) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    prodDef_64]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp [h, matrixLinearDef_472]
  · simp [h, matrixLinearDef_472]

private def coeffDef_16 : matrixLinearDef_856 ι B →ₗ[B] IsAbsExistsPred186 𝔞 c J :=
  Finsupp.linearCombination B (prodDef_64 𝔞 c J) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv B).toLinearMap

private theorem coeff_eq_lem_212 (f : matrixLinearDef_856 ι B) :
    coeffDef_16 𝔞 c J f = f.coeff.sum fun a r => r • prodDef_64 𝔞 c J a := by
  simp [coeffDef_16, Finsupp.linearCombination_apply]

private theorem matrix_linear_eq_lem_8792 (a : ι → ℤ) (r : B) :
    coeffDef_16 𝔞 c J (AddMonoidAlgebra.single a r) = r • prodDef_64 𝔞 c J a := by
  simp [coeffDef_16]

variable {J} in
private theorem matrix_linear_eq_lem_4880 {f g : matrixLinearDef_856 ι B} (hf : ConvexMeasureConeNs26 J f) (hg : ConvexMeasureConeNs26 J g) :
    coeffDef_16 𝔞 c J (f * g) = coeffDef_16 𝔞 c J f * coeffDef_16 𝔞 c J g := by
  rw [AddMonoidAlgebra.mul_def, map_finsuppSum, coeff_eq_lem_212, coeff_eq_lem_212,
    Finsupp.sum_mul]
  refine Finsupp.sum_congr fun a ha => ?_
  rw [map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun b hb => ?_
  rw [matrix_linear_eq_lem_8792, matrix_linear_eq_lem_7430 _ _ (fun i hi => hf a ha i hi)
    (fun i hi => hg b hb i hi), smul_mul_smul_comm]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_504 (p : MvPolynomial ι B) :
    coeffDef_16 𝔞 c J (mvpolyPolyDef_992 ι B p) = mvpolyPolyIdealDef_140 𝔞 c J p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [matrix_linear_eq_lem_1688, matrix_linear_eq_lem_8792, matrix_linear_eq_lem_3256, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq => simp only [map_add, hp, hq]

variable {J} in
private theorem matrix_linear_eq_of_mvpoly_poly_lem_378 {a : ι → ℤ} (ha : ∀ i ∉ J, 0 ≤ a i)
    (p : MvPolynomial ι B) :
    coeffDef_16 𝔞 c J (AddMonoidAlgebra.single a 1 * mvpolyPolyDef_992 ι B p) =
      prodDef_64 𝔞 c J a * mvpolyPolyIdealDef_140 𝔞 c J p := by
  rw [matrix_linear_eq_lem_4880 _ _ (matrix_linear_prop_lem_1770 ha 1) (matrix_linear_prop_of_mvpoly_poly_lem_372 J p), matrix_linear_eq_lem_8792,
    one_smul, matrix_linear_eq_of_mvpoly_poly_lem_504]

end Ring

section ComplexAnalyticNs64

variable [DecidableEq ι] [Fintype ι] (𝔞 : Ideal (MvPolynomial ι B)) (c : ι) {J : Finset ι}

private theorem polynomial_rings_exists_lem_564 (hc : c ∈ J) {q : MvPolynomial ι B}
    (hq : mvpolyPolyIdealDef_140 𝔞 c J q = 0) : ∃ K : ℕ, mvpolyPolyDef_1264 J ^ K * q ∈ 𝔞 := by
  rw [mvpoly_poly_ideal_eq_lem_4, IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap
    (MvPolynomial ι B ⧸ 𝔞) (idealDef_302 𝔞 c) (Ideal.Quotient.mk 𝔞 (mvpolyPolyDef_1264 J))))] at hq
  obtain ⟨⟨_, hm⟩, matrix_linear_iff_lem_194⟩ := hq
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  have hn : algebraMap (MvPolynomial ι B ⧸ 𝔞) (idealDef_302 𝔞 c)
      (Ideal.Quotient.mk 𝔞 (mvpolyPolyDef_1264 J ^ n * q)) = 0 := by
    rwa [map_mul, map_pow, map_mul, map_pow]
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk 𝔞 (X c)))] at hn
  obtain ⟨⟨_, hk⟩, h_le_hyp_10258⟩ := hn
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hk
  have h_step_hyp_31320 : X c ^ k * (mvpolyPolyDef_1264 J ^ n * q) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact h_le_hyp_10258
  obtain ⟨t, ht⟩ := pow_dvd_pow_of_dvd (mvpoly_poly_dvd_lem_6 (B := B) hc) k
  refine ⟨k + n, ?_⟩
  have : mvpolyPolyDef_1264 J ^ (k + n) * q = t * (X c ^ k * (mvpolyPolyDef_1264 J ^ n * q)) := by
    rw [pow_add, ht]
    ring
  rw [this]
  exact 𝔞.mul_mem_left t h_step_hyp_31320

private theorem matrix_linear_exists_lem_1230 (hc : c ∈ J) (y : IsAbsExistsPred186 𝔞 c J) :
    ∃ f, ConvexMeasureConeNs26 J f ∧ coeffDef_16 𝔞 c J f = y := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap (MvPolynomial ι B ⧸ 𝔞)
    (idealDef_302 𝔞 c) (Ideal.Quotient.mk 𝔞 (mvpolyPolyDef_1264 J))) y
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk 𝔞 (X c)) a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
  set b : ι →₀ ℕ := n • mvpolyPolyDef_1428 J + Finsupp.single c m
  have hb : ∀ i ∉ J, matrixLinearDef_472 ι b i = 0 := fun i hi => by
    have hci : c ≠ i := fun h => hi (h ▸ hc)
    simp [matrixLinearDef_472, b, mvpolyPolyDef_1428, hi, hci]
  have h_step_hyp_18768 : (monomial b 1 : MvPolynomial ι B) = mvpolyPolyDef_1264 J ^ n * X c ^ m := by
    rw [mvpoly_poly_eq_lem_318, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have hy : y * mvpolyPolyIdealDef_140 𝔞 c J (monomial b 1) = mvpolyPolyIdealDef_140 𝔞 c J q := by
    rw [h_step_hyp_18768, map_mul, map_pow, map_pow, mvpoly_poly_ideal_eq_lem_4, mvpoly_poly_ideal_eq_lem_4, ← mul_assoc, ha,
      ← map_pow, ← map_mul, hr, mvpoly_poly_ideal_eq_lem_4]
  refine ⟨AddMonoidAlgebra.single (-matrixLinearDef_472 ι b) 1 * mvpolyPolyDef_992 ι B q,
    matrix_linear_prop_lem_2036 (fun i hi => by simp [hb i hi]) (matrix_linear_prop_of_mvpoly_poly_lem_372 J q), ?_⟩
  rw [matrix_linear_eq_of_mvpoly_poly_lem_378 _ _ (fun i hi => by simp [hb i hi]), ← hy,
    ← matrix_linear_eq_lem_3256, mul_left_comm, matrix_linear_eq_lem_3670 _ _ hb, mul_one]

end ComplexAnalyticNs64

section Complex

variable [DecidableEq ι] [Fintype ι] (C : MatrixLinearNs2248 ι B) (J : Finset ι)

private def IsSubmoduleIffPred46 (n : ℕ) : Submodule B (Fin n → matrixLinearDef_856 ι B) :=
  Submodule.pi Set.univ fun _ => IsSubmoduleSuppAbsIffPred J

omit [DecidableEq ι] [Fintype ι] in
private theorem matrix_linear_iff_lem_80 {J : Finset ι} {n : ℕ} {v : Fin n → matrixLinearDef_856 ι B} :
    v ∈ IsSubmoduleIffPred46 J n ↔ ∀ l, ConvexMeasureConeNs26 J (v l) := by
  simp [IsSubmoduleIffPred46, Submodule.mem_pi, matrix_linear_iff_lem_460]

private abbrev matrixLinearDef_996 :
    (Fin (C.rank 1) → matrixLinearDef_856 ι B) →ₗ[B] (Fin (C.rank 0) → matrixLinearDef_856 ι B) :=
  (Matrix.mulVecLin ((C.diff 0).map (mvpolyPolyDef_992 ι B))).restrictScalars B

private abbrev mvpolyPolyDef_1292 :=
  IsSubmoduleIffPred46 J (C.rank 0) ⧸ (Submodule.map (matrixLinearDef_996 C) (IsSubmoduleIffPred46 J (C.rank 1))).comap
    (IsSubmoduleIffPred46 J (C.rank 0)).subtype

omit [DecidableEq ι] [Fintype ι] in
private theorem matrix_linear_eq_of_mvpoly_poly_lem_122 (s : matrixLinearDef_856 ι B)
    (p : Fin (C.rank 1) → MvPolynomial ι B) :
    matrixLinearDef_996 C (s • (mvpolyPolyDef_992 ι B ∘ p)) = s • (mvpolyPolyDef_992 ι B ∘ (C.diff 0).mulVec p) := by
  funext k
  simp [RingHom.map_mulVec]

variable (𝔞 : Ideal (MvPolynomial ι B)) (c : ι)

private abbrev matrixLinearDef_1614 :
    (Fin (C.rank 0) → matrixLinearDef_856 ι B) →ₗ[B] (Fin (C.rank 0) → IsAbsExistsPred186 𝔞 c J) :=
  LinearMap.compLeft (coeffDef_16 𝔞 c J) _

variable {C J 𝔞 c}

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_6
    (h_step_hyp_6472 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {w : Fin (C.rank 1) → matrixLinearDef_856 ι B} (hw : ∀ l, ConvexMeasureConeNs26 J (w l)) :
    matrixLinearDef_1614 C J 𝔞 c (matrixLinearDef_996 C w) = 0 := by
  obtain ⟨N, p, rfl⟩ := mvpoly_poly_exists_lem_268 w hw
  have hmem := (h_step_hyp_6472 _).1 ⟨p, rfl⟩
  funext k
  rw [matrix_linear_eq_of_mvpoly_poly_lem_122]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_378 _ _ (supp_coeff_exists_lem_2 _), mvpoly_poly_ideal_eq_lem_4,
    Ideal.Quotient.eq_zero_iff_mem.2 (hmem k), map_zero, map_zero, mul_zero]

private theorem matrix_linear_exists_of_mvpoly_poly_lem_40 (hc : c ∈ J)
    (h_step_hyp_6472 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    {v : Fin (C.rank 0) → matrixLinearDef_856 ι B} (core_arithmetic_eq_lem_15176 : ∀ k, ConvexMeasureConeNs26 J (v k))
    (h0 : matrixLinearDef_1614 C J 𝔞 c v = 0) : ∃ w, (∀ l, ConvexMeasureConeNs26 J (w l)) ∧ matrixLinearDef_996 C w = v := by
  obtain ⟨N, p, rfl⟩ := mvpoly_poly_exists_lem_268 v core_arithmetic_eq_lem_15176
  have hp : ∀ k, mvpolyPolyIdealDef_140 𝔞 c J (p k) = 0 := fun k => by
    have h := congrFun h0 k
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    rw [matrix_linear_eq_of_mvpoly_poly_lem_378 _ _ (supp_coeff_exists_lem_2 _)] at h
    have hu := matrix_linear_eq_lem_3670 𝔞 c (J := J) (a := IsMatrixLinearLePred22 J N)
      (fun i hi => by simp [IsMatrixLinearLePred22, hi])
    calc mvpolyPolyIdealDef_140 𝔞 c J (p k)
        = prodDef_64 𝔞 c J (IsMatrixLinearLePred22 J N) *
          (prodDef_64 𝔞 c J (-IsMatrixLinearLePred22 J N) * mvpolyPolyIdealDef_140 𝔞 c J (p k)) := by
          rw [← mul_assoc, mul_comm (prodDef_64 _ _ _ (IsMatrixLinearLePred22 J N)), hu, one_mul]
      _ = 0 := by rw [h, mul_zero]
  choose K hK using fun k => polynomial_rings_exists_lem_564 𝔞 c hc (hp k)
  set K' := ∑ k, K k
  have hK' : ∀ k, ((mvpolyPolyDef_1264 J : MvPolynomial ι B) ^ K' • p) k ∈ 𝔞 := fun k => by
    have hle : K k ≤ K' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [Pi.smul_apply, smul_eq_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact 𝔞.mul_mem_left _ (hK k)
  obtain ⟨u, hu⟩ := (h_step_hyp_6472 _).2 hK'
  refine ⟨AddMonoidAlgebra.single (-IsMatrixLinearLePred22 J ↑(N + K')) (1 : B) • (mvpolyPolyDef_992 ι B ∘ u),
    fun l => matrix_linear_prop_lem_2036 (supp_coeff_exists_lem_2 _) (matrix_linear_prop_of_mvpoly_poly_lem_372 J _), ?_⟩
  have he : -IsMatrixLinearLePred22 J ↑(N + K') + IsMatrixLinearLePred22 J ↑K' = -IsMatrixLinearLePred22 J N := by
    funext i
    simp only [IsMatrixLinearLePred22, Pi.add_apply, Pi.neg_apply]
    split_ifs <;> push_cast; ring
  rw [matrix_linear_eq_of_mvpoly_poly_lem_122, hu]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul,
    matrix_linear_eq_lem_11034, ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, he]

private def mvpolyPolyDef_1050
    (h_step_hyp_6472 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    mvpolyPolyDef_1292 C J →ₗ[B] (Fin (C.rank 0) → IsAbsExistsPred186 𝔞 c J) :=
  Submodule.liftQ _ (matrixLinearDef_1614 C J 𝔞 c ∘ₗ (IsSubmoduleIffPred46 J (C.rank 0)).subtype) (by
    rintro ⟨v, core_arithmetic_eq_lem_15176⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change matrixLinearDef_996 C w = v at hwv
    rw [LinearMap.mem_ker]
    change matrixLinearDef_1614 C J 𝔞 c v = 0
    rw [← hwv]
    exact matrix_linear_eq_zero_of_mvpoly_poly_lem_6 h_step_hyp_6472 (matrix_linear_iff_lem_80.1 hw))

private theorem bij_prop_of_mvpoly_poly_lem (hc : c ∈ J)
    (h_step_hyp_6472 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) :
    Function.Bijective (mvpolyPolyDef_1050 (J := J) (c := c) h_step_hyp_6472) := by
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ?_), fun y => ?_⟩
  · rintro ⟨v, core_arithmetic_eq_lem_15176⟩ h0
    obtain ⟨w, hw, hwv⟩ :=
      matrix_linear_exists_of_mvpoly_poly_lem_40 hc h_step_hyp_6472 (matrix_linear_iff_lem_80.1 core_arithmetic_eq_lem_15176) (LinearMap.mem_ker.1 h0)
    exact Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨w, matrix_linear_iff_lem_80.2 hw, hwv⟩)
  · choose f hf using fun k => matrix_linear_exists_lem_1230 𝔞 c hc (y k)
    refine ⟨Submodule.Quotient.mk ⟨f, matrix_linear_iff_lem_80.2 fun k => (hf k).1⟩, ?_⟩
    funext k
    exact (hf k).2

omit [DecidableEq ι] [Fintype ι] in
private theorem matrix_linear_prop_of_mvpoly_poly_lem_254 [Finite ι] (hc : c ∈ J)
    (h_step_hyp_6472 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
      (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞)
    [Module.Flat B (idealDef_302 𝔞 c)] : Module.Flat B (mvpolyPolyDef_1292 C J) := by
  classical
  have := Fintype.ofFinite ι
  have : Module.Flat B (Fin (C.rank 0) → IsAbsExistsPred186 𝔞 c J) := Module.Flat.of_linearEquiv
    (DirectSum.linearEquivFunOnFintype B (Fin (C.rank 0)) fun _ => IsAbsExistsPred186 𝔞 c J).symm
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective _ (bij_prop_of_mvpoly_poly_lem hc h_step_hyp_6472))

end Complex

section Retract

variable [Fintype ι] (C : MatrixLinearNs2248 ι B) (J : Finset ι) (d : ℤ)

private def matrixLinearDef_132 (k : ℕ) :
    (Fin (C.rank k) → matrixLinearDef_856 ι B) →ₗ[B] (Fin (C.rank k) → matrixLinearDef_856 ι B) :=
  LinearMap.pi fun l => matrixLinearDef_1184 (d - C.twist k l) ∘ₗ LinearMap.proj l

private theorem matrix_linear_mem_lem_594 {k : ℕ} {v : Fin (C.rank k) → matrixLinearDef_856 ι B}
    (core_arithmetic_eq_lem_15176 : ∀ l, ConvexMeasureConeNs26 J (v l)) : matrixLinearDef_132 C d k v ∈ C.submoduleDef_34 k J d :=
  fun l => ⟨matrix_linear_prop_lem_1880 _ (core_arithmetic_eq_lem_15176 l), matrix_linear_iff_lem_800.2 (matrix_linear_mem_lem_852 _ _)⟩

private theorem matrix_linear_eq_lem_6986 {k : ℕ} {v : Fin (C.rank k) → matrixLinearDef_856 ι B}
    (core_arithmetic_eq_lem_15176 : v ∈ C.submoduleDef_34 k J d) : matrixLinearDef_132 C d k v = v :=
  funext fun l => matrix_linear_eq_lem_9218 (matrix_linear_iff_lem_800.1 (core_arithmetic_eq_lem_15176 l).2)

private theorem matrix_linear_le_lem_490 (k : ℕ) :
    C.submoduleDef_34 k J d ≤ IsSubmoduleIffPred46 J (C.rank k) :=
  fun _ core_arithmetic_eq_lem_15176 => matrix_linear_iff_lem_80.2 fun l => (core_arithmetic_eq_lem_15176 l).1

private theorem matrix_linear_eq_lem_6114 (w : Fin (C.rank 1) → matrixLinearDef_856 ι B) :
    matrixLinearDef_132 C d 0 (matrixLinearDef_996 C w) = matrixLinearDef_996 C (matrixLinearDef_132 C d 1 w) := by
  funext k
  simp only [matrixLinearDef_132, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : C.diff 0 k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := C.homogeneous 0 k l h
  have h1 : C.twist (0 + 1) l = C.twist 1 l := rfl
  have h2 : d - C.twist 0 k = n + (d - C.twist 1 l) := by omega
  rw [h2, matrix_linear_eq_lem_11234 _ (matrix_linear_mem_of_mvpoly_poly_lem_230 hh)]

private def submoduleDef_104 : C.MatrixLinearStruct270 J d →ₗ[B] mvpolyPolyDef_1292 C J :=
  Submodule.mapQ _ _ (Submodule.inclusion (matrix_linear_le_lem_490 C J d 0)) (by
    rintro ⟨v, core_arithmetic_eq_lem_15176⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    exact Submodule.mem_comap.2 (Submodule.mem_comap.2
      (Submodule.mem_map.2 ⟨w, matrix_linear_le_lem_490 C J d 1 hw, hwv⟩)))

private def submoduleDef_310 : mvpolyPolyDef_1292 C J →ₗ[B] C.MatrixLinearStruct270 J d :=
  Submodule.mapQ _ _ ((matrixLinearDef_132 C d 0 ∘ₗ (IsSubmoduleIffPred46 J (C.rank 0)).subtype).codRestrict
    (C.submoduleDef_34 0 J d) fun v => matrix_linear_mem_lem_594 C J d (matrix_linear_iff_lem_80.1 v.2)) (by
    rintro ⟨v, core_arithmetic_eq_lem_15176⟩ hmem
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hmem)
    change matrixLinearDef_996 C w = v at hwv
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨matrixLinearDef_132 C d 1 w, matrix_linear_mem_lem_594 C J d (matrix_linear_iff_lem_80.1 hw), ?_⟩))
    rw [← matrix_linear_eq_lem_6114, hwv]
    rfl)

private theorem matrix_linear_eq_lem_9374 :
    submoduleDef_310 C J d ∘ₗ submoduleDef_104 C J d = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk v
  exact congrArg _ (Subtype.ext (matrix_linear_eq_lem_6986 C J d v.2))

end Retract

theorem matrix_linear_eq_lem_7134 : MvpolyPolyIdealStruct22 := by
  intro ι B _ _ C 𝔞 _ h_step_hyp_6472 matrix_linear_exists_of_mvpoly_poly_lem_80 J matrix_eq_zero_lem_168 d
  classical
  obtain ⟨c, hc⟩ := matrix_eq_zero_lem_168
  have := matrix_linear_exists_of_mvpoly_poly_lem_80 c
  have := matrix_linear_prop_of_mvpoly_poly_lem_254 hc h_step_hyp_6472 (C := C) (𝔞 := 𝔞)
  exact Module.Flat.of_retract (submoduleDef_104 C J d) (submoduleDef_310 C J d)
    (matrix_linear_eq_lem_9374 C J d)

end Arithmetic2.AbelianHeights.MatrixLinearNs8
