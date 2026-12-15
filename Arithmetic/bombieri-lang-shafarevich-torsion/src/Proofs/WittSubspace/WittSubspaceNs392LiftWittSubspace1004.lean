import Proofs.WittSubspace.WittSubspaceNs392DefsWittSubspace748

open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

noncomputable section
namespace Arithmetic2.WittSubspaceNs392
namespace WittSubspaceLiftNs

section Lift
variable (p m : ℕ)

def wittSubspaceDef_1004 : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) := ⟨(2, 0), Nat.succ_pos m⟩

def wittSubspaceDef_296 (l : Fin 3) (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) : ℕ :=
  if v.1.1 = l ∧ v.1.2 ≠ 0 then p ^ v.1.2 else 0

def lift : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1)) →+ CombinatoricsGraphNs4 (primeDef_54 3 (m + 1)) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom (submoduleDef_8 m)).comp (Finsupp.weight (wittSubspaceDef_296 p m 1)) +
    (Finsupp.singleAddHom (wittSubspaceDef_1004 m)).comp (Finsupp.weight (wittSubspaceDef_296 p m 2))

theorem witt_subspace_eq_lem_16 (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))) :
    lift p m a = a + Finsupp.single (submoduleDef_8 m) (Finsupp.weight (wittSubspaceDef_296 p m 1) a) +
      Finsupp.single (wittSubspaceDef_1004 m) (Finsupp.weight (wittSubspaceDef_296 p m 2) a) := rfl

theorem witt_subspace_eq_zero_lem_88 (l : Fin 3) : wittSubspaceDef_296 p m l (submoduleDef_8 m) = 0 := by simp [wittSubspaceDef_296, submoduleDef_8]

theorem witt_subspace_eq_zero_lem_160 (l : Fin 3) : wittSubspaceDef_296 p m l (wittSubspaceDef_1004 m) = 0 := by simp [wittSubspaceDef_296, wittSubspaceDef_1004]

theorem witt_subspace_ne_lem_28 : submoduleDef_8 m ≠ wittSubspaceDef_1004 m := by
  intro h
  have := congrArg (fun v : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) => v.1.1) h
  simp [submoduleDef_8, wittSubspaceDef_1004] at this

theorem witt_subspace_eq_lem_56 (l : Fin 3) (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))) :
    Finsupp.weight (wittSubspaceDef_296 p m l) (lift p m a) = Finsupp.weight (wittSubspaceDef_296 p m l) a := by
  simp [witt_subspace_eq_lem_16, Finsupp.weight_single, witt_subspace_eq_zero_lem_88, witt_subspace_eq_zero_lem_160]

theorem inj_eq_lem_8 : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b - Finsupp.single (wittSubspaceDef_1004 m)
    (Finsupp.weight (wittSubspaceDef_296 p m 2) b) - Finsupp.single (submoduleDef_8 m) (Finsupp.weight (wittSubspaceDef_296 p m 1) b)) ?_
  intro a
  simp only [witt_subspace_eq_lem_56]
  rw [witt_subspace_eq_lem_16, add_tsub_cancel_right, add_tsub_cancel_right]

variable (K : Type) [Field K]

def wittSubspaceDef_526 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem witt_subspace_eq_lem_1858 (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))) (c : K) :
    wittSubspaceDef_526 p m K (monomial a c) = monomial (lift p m a) c := by
  simp [MvPolynomial, wittSubspaceDef_526, monomial]

theorem coeff_eq_lem_856 (F : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))) :
    (wittSubspaceDef_526 p m K F).coeff (lift p m a) = F.coeff a := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [witt_subspace_eq_lem_1858, coeff_monomial, coeff_monomial]
    simp only [(inj_eq_lem_8 p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem witt_subspace_eq_lem_52 (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) : wittSubspaceDef_526 p m K (X v) =
    X v * X (submoduleDef_8 m) ^ wittSubspaceDef_296 p m 1 v * X (wittSubspaceDef_1004 m) ^ wittSubspaceDef_296 p m 2 v := by
  rw [X, witt_subspace_eq_lem_1858, witt_subspace_eq_lem_16, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

end Lift

section Witt
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
theorem witt_coeff_le_lem_6 {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (threeSiteGhzOrWittVar p dep K l).coeff j = (if h : j < dep l then X (σ := ConvexMeasureNs106 dep) ⟨(l, j), h⟩ else 0 : CoreArithmeticNs16 K dep) := rfl

theorem witt_eq_lem_136 : WittVector.map (wittSubspaceDef_526 p m K : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))
    (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0) = threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0 := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, witt_coeff_le_lem_6]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    erw [witt_subspace_eq_lem_52]
    simp [wittSubspaceDef_296]
  · simp [h]

theorem witt_teichmuller_coeff_eq_lem : WittVector.map (wittSubspaceDef_526 p m K : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))
    (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (submoduleDef_8 m)) * WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
  simp only [witt_coeff_le_lem_6, WittJetPolynomials.core_arithmetic_eq_lem_7168, WittVector.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dite_true, Nat.succ_pos, ite_true, RingHom.coe_coe]
    erw [witt_subspace_eq_lem_52]
    simp [wittSubspaceDef_296, submoduleDef_8]
  · by_cases h : j < m + 1
    · simp only [h, dite_true, hj.ne', ite_false, RingHom.coe_coe]
      erw [witt_subspace_eq_lem_52]
      simp [wittSubspaceDef_296, hj.ne', mul_comm]
    · simp [h, hj.ne']

theorem witt_teichmuller_coeff_eq_lem_44 : WittVector.map (wittSubspaceDef_526 p m K : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))
    (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (wittSubspaceDef_1004 m)) * WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
  simp only [witt_coeff_le_lem_6, WittJetPolynomials.core_arithmetic_eq_lem_7168, WittVector.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dite_true, Nat.succ_pos, ite_true, RingHom.coe_coe]
    erw [witt_subspace_eq_lem_52]
    simp [wittSubspaceDef_296, wittSubspaceDef_1004]
  · by_cases h : j < m + 1
    · simp only [h, dite_true, hj.ne', ite_false, RingHom.coe_coe]
      erw [witt_subspace_eq_lem_52]
      simp [wittSubspaceDef_296, hj.ne', mul_comm]
    · simp [h, hj.ne']

end Witt

section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

def wittCoeffDef_16 (f : ℕ) : WittVector p (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) :=
  WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff * WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff ^ f

def coeffDef_6 (e f : ℕ) (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) :=
  if v.1.1 = 0 then (if v.1.2 = 0 then X (submoduleDef_8 m) ^ e * X (wittSubspaceDef_1004 m) else (wittCoeffDef_16 p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem witt_coeff_eq_lem_70 (f : ℕ) : (wittCoeffDef_16 p m K f).coeff 0 = 1 := by
  simp [wittCoeffDef_16, WittVector.mul_coeff_zero, WittJetPolynomials.WittSubspaceNs1080.coeff_eq_of_witt_lem_10, WittJetPolynomials.core_arithmetic_eq_lem_7168]

theorem witt_coeff_eq_lem_48 (e f : ℕ) :
    WittVector.truncate (m + 1) (WittJetPolynomials.core_arithmetic_eq_lem_7168 p fun i =>
      aeval (coeffDef_6 p m K e f) ((threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (wittCoeffDef_16 p m K f) := by
  refine WittJetPolynomials.witt_coeff_iff_lem_8.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | matrix_linear_eq_zero_lem_1390
  · simp [WittJetPolynomials.core_arithmetic_eq_lem_7168, witt_coeff_eq_lem_70]
  · have core_arithmetic_eq_of_has_deriv_lem : i < m + 1 := by omega
    simp only [WittJetPolynomials.core_arithmetic_eq_lem_7168, WittVector.coeff_mk, matrix_linear_eq_zero_lem_1390.ne', ite_false, witt_coeff_le_lem_6, core_arithmetic_eq_of_has_deriv_lem, dite_true]
    erw [aeval_X]
    simp [coeffDef_6, matrix_linear_eq_zero_lem_1390.ne']

theorem witt_teichmuller_coeff_eq_lem_40 [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (submoduleDef_8 m)) *
      WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff) ^ e * (WittVector.teichmuller p (X (wittSubspaceDef_1004 m)) *
        WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (submoduleDef_8 m) ^ e * X (wittSubspaceDef_1004 m)) *
        wittCoeffDef_16 p m K f ^ e) := by
  set a := WittVector.truncate (m + 1) (WittVector.teichmuller p (X (submoduleDef_8 m) : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))))
  set b := WittVector.truncate (m + 1) (WittVector.teichmuller p (X (wittSubspaceDef_1004 m) : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff)
  have h1 : (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by simp [WittJetPolynomials.core_arithmetic_eq_lem_7168]
  have h2 : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [WittJetPolynomials.WittSubspaceNs1080.witt_eq_of_coeff_lem_10 h1, hef, ← WittJetPolynomials.WittSubspaceNs1080.witt_eq_of_coeff_lem_10 h1 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [h2]
    _ = _ := by simp only [a, b, c, d, wittCoeffDef_16, map_mul, map_pow]; ring

theorem witt_subspace_eq_lem_2028 [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    (wittSubspaceDef_526 p m K).comp (ev K _ (abelianHeightsDef_224 p K m e)) =
      (aeval (coeffDef_6 p m K e f)).comp (artin_galois_eq_lem_7100 p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, ev, artin_galois_eq_lem_7100, abelianHeightsDef_224, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm : j < m + 1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have e1 := WittVector.map_coeff (wittSubspaceDef_526 p m K : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))
      (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1 ^ e * threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2) j
    have e2 := WittVector.map_coeff ((aeval (coeffDef_6 p m K e f) : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) →ₐ[K] CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) :
      CoreArithmeticNs16 K (primeDef_54 2 (m + 1)) →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))
      (WittVector.teichmuller p ((threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff 0) *
        WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff ^ e) j
    have h0 : aeval (coeffDef_6 p m K e f) ((threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff 0) = X (submoduleDef_8 m) ^ e * X (wittSubspaceDef_1004 m) := by
      rw [witt_coeff_le_lem_6]
      simp only [show 0 < primeDef_54 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      erw [aeval_X]
      simp [coeffDef_6]
    simp only [RingHom.coe_coe] at e1 e2
    rw [← e1, ← e2, map_mul, map_pow, witt_teichmuller_coeff_eq_lem, witt_teichmuller_coeff_eq_lem_44, map_mul, map_pow, WittVector.map_teichmuller,
      WittJetPolynomials.witt_eq_lem_6]
    refine WittJetPolynomials.witt_coeff_iff_lem_8.1 ?_ j (Nat.lt_succ_iff.mp hjm)
    rw [witt_teichmuller_coeff_eq_lem_40 p m K e f hef]
    simp only [RingHom.coe_coe, h0]
    simp only [map_mul, map_pow, witt_coeff_eq_lem_48]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, witt_coeff_le_lem_6]
    simp only [show j < primeDef_54 3 (m + 1) 0 from hjm, dite_true]
    erw [witt_subspace_eq_lem_52, aeval_X]
    simp [wittSubspaceDef_296, coeffDef_6]

end Locus

section Weight
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_2444 {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a = (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

def primeDef_260 : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) → ℤ := fun v => (wittSubspaceDef_296 p m 1 v : ℤ) - if v = submoduleDef_8 m then 1 else 0

omit [Fact p.Prime] in
theorem witt_subspace_eq_zero_lem_72 (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) :
    primeDef_260 p m v = if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have key : v = submoduleDef_8 m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [primeDef_260, wittSubspaceDef_296, key]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_1104 (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))) :
    Finsupp.weight (primeDef_260 p m) (lift p m a) = -(a (submoduleDef_8 m) : ℤ) := by
  unfold primeDef_260
  rw [witt_subspace_eq_lem_2444, witt_subspace_eq_lem_56, witt_subspace_eq_lem_16]
  simp [(witt_subspace_ne_lem_28 m).symm]

def wittSubspaceDef_490 : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

def IsWittPrimeMonoLePred (e : ℕ) : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = wittSubspaceDef_490 m then (e + 1 : ℤ) else 0

omit [Fact p.Prime] in
theorem witt_subspace_eq_zero_lem_16 (e : ℕ) (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) :
    IsWittPrimeMonoLePred p m e v = if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have key : v = wittSubspaceDef_490 m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [IsWittPrimeMonoLePred, key]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_1124 (e : ℕ) (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    Finsupp.weight (IsWittPrimeMonoLePred p m e) a = (absDef_436 p a 0 : ℤ) - a (wittSubspaceDef_490 m) * (e + 1) := by
  unfold IsWittPrimeMonoLePred
  rw [witt_subspace_eq_lem_2444]
  rfl

theorem coeff_eq_lem_1004 (f : ℕ) : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)) 1 m (wittCoeffDef_16 p m K f) := by
  have hA : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)) 1 m (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [WittJetPolynomials.core_arithmetic_eq_lem_7168, WittVector.coeff_mk, ite_true]
      exact WittJetPolynomials.mono_mem_lem_14 _ (by norm_num) (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)).one
    · have hjm : j < m + 1 := by omega
      simp only [WittJetPolynomials.core_arithmetic_eq_lem_7168, WittVector.coeff_mk, hj0.ne', ite_false, witt_coeff_le_lem_6,
        show j < primeDef_54 3 (m + 1) 1 from hjm, dite_true]
      convert WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (primeDef_260 p m) (⟨(1, j), hjm⟩ : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) using 2
      rw [witt_subspace_eq_zero_lem_72 p m ⟨(1,        j), hjm⟩]
      simp [hj0.ne']
  have hB : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)) 0 m (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [WittJetPolynomials.core_arithmetic_eq_lem_7168] using (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)).one
    · have hjm : j < m + 1 := by omega
      simp only [WittJetPolynomials.core_arithmetic_eq_lem_7168, WittVector.coeff_mk, hj0.ne', ite_false, witt_coeff_le_lem_6,
        show j < primeDef_54 3 (m + 1) 2 from hjm, dite_true]
      convert WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (primeDef_260 p m) (⟨(2, j), hjm⟩ : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) using 2
      rw [witt_subspace_eq_zero_lem_72 p m ⟨(2,        j), hjm⟩]
      simp
  exact (hA.mul (hB.pow f)).core_arithmetic_eq_lem_216 (by ring)

theorem witt_subspace_mem_lem_140 (e f : ℕ) (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) :
    coeffDef_6 p m K e f v ∈ (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)).F (IsWittPrimeMonoLePred p m e v) := by
  rw [witt_subspace_eq_zero_lem_16]
  by_cases h0 : v.1.1 = 0
  · by_cases hj : v.1.2 = 0
    · have h := (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)).mul
        (WittJetPolynomials.FilteredRingGrading.pow _ (WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (primeDef_260 p m) (submoduleDef_8 m)) e)
        (WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (primeDef_260 p m) (wittSubspaceDef_1004 m))
      convert h using 2
      · rw [witt_subspace_eq_zero_lem_72 p m (submoduleDef_8 m), witt_subspace_eq_zero_lem_72 p m (wittSubspaceDef_1004 m)]
        simp [h0, hj, submoduleDef_8, wittSubspaceDef_1004]
      · simp [coeffDef_6, h0, hj]
    · convert coeff_eq_lem_1004 p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [coeffDef_6, h0, hj]
  · convert WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (primeDef_260 p m) (⟨(0, v.1.2), v.2⟩ : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) using 2
    · rw [witt_subspace_eq_zero_lem_72 p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [coeffDef_6, h0]

theorem witt_subspace_mem_lem_586 (e f g : ℕ) (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (hQ : IsSuppLePred p K m e g Q) :
    aeval (coeffDef_6 p m K e f) (artin_galois_eq_lem_7100 p K m e Q) ∈ (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)).F (-(g : ℤ)) := by
  refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ (WittJetPolynomials.mono_mem_lem_14 _) (fun c => ?_) (IsWittPrimeMonoLePred p m e) _ _ _
    (fun v _ => witt_subspace_mem_lem_140 p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using WittJetPolynomials.polynomial_rings_mem_lem_514 (R := K) (primeDef_260 p m) c
  · have h := hQ a ha
    rw [witt_subspace_eq_lem_1124]
    change g + absDef_436 p a 0 ≤ (e + 1) * a (wittSubspaceDef_490 m) at h
    zify at h
    linarith

end Weight

end WittSubspaceLiftNs

open WittSubspaceLiftNs in
theorem prime_eq_lem_112 : IsPrimeDvdPred18 := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hef : e * ((e : ZMod (p ^ m))⁻¹).val % p ^ m = 1 % p ^ m := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one e hcop
  set F := ev K _ (abelianHeightsDef_224 p K m e) Q with hF
  have hmem : wittSubspaceDef_526 p m K F ∈ (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (witt_subspace_eq_lem_2028 p m K e _ hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact witt_subspace_mem_lem_586 p m K e _ g Q hQ
  have IsSumExistsPred28 : ∀ a ∈ F.support, g ≤ a (submoduleDef_8 m) := by
    intro a ha
    have h1 : lift p m a ∈ (wittSubspaceDef_526 p m K F).support := by
      rw [mem_support_iff, coeff_eq_lem_856]
      exact mem_support_iff.1 ha
    have h2 := (WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 hmem) _ h1
    rw [witt_subspace_eq_lem_1104] at h2
    omega
  rw [as_sum F]
  refine Finset.dvd_sum fun a ha => ⟨monomial (a - Finsupp.single (submoduleDef_8 m) g) (F.coeff a), ?_⟩
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (IsSumExistsPred28 a ha))]

end Arithmetic2.WittSubspaceNs392
