import Proofs.WittSubspace.WittSubspaceNs392WittSubspaceEqPart4
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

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

theorem witt_subspace_eq_zero_lem_160 (l : Fin 3) : wittSubspaceDef_296 p m l (wittSubspaceDef_1004 m) = 0 := by
  simp [wittSubspaceDef_296, wittSubspaceDef_1004]

theorem witt_subspace_ne_lem_28 : submoduleDef_8 m ≠ wittSubspaceDef_1004 m := by
  intro h
  have := congrArg (fun v : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) => v.1.1) h
  simp [submoduleDef_8, wittSubspaceDef_1004] at this

theorem witt_subspace_eq_lem_56 (l : Fin 3) (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))) :
    Finsupp.weight (wittSubspaceDef_296 p m l) (lift p m a) = Finsupp.weight (wittSubspaceDef_296 p m l) a := by
  simp [witt_subspace_eq_lem_16, Finsupp.weight_single, witt_subspace_eq_zero_lem_88, witt_subspace_eq_zero_lem_160]

theorem inj_eq_lem_8 : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b -
    Finsupp.single (wittSubspaceDef_1004 m) (Finsupp.weight (wittSubspaceDef_296 p m 2) b) -
      Finsupp.single (submoduleDef_8 m) (Finsupp.weight (wittSubspaceDef_296 p m 1) b)) ?_
  intro a
  simp only [witt_subspace_eq_lem_56]
  rw [witt_subspace_eq_lem_16, add_tsub_cancel_right, add_tsub_cancel_right]

variable (K : Type) [Field K]

def wittSubspaceDef_526 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem witt_subspace_eq_lem_1858 (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))) (c : K) :
    wittSubspaceDef_526 p m K (monomial a c) = monomial (lift p m a) c :=
  AddMonoidAlgebra.mapDomain_single

theorem coeff_eq_lem_856 (F : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))) :
    (wittSubspaceDef_526 p m K F).coeff (lift p m a) = F.coeff a := by
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [witt_subspace_eq_lem_1858, coeff_monomial, coeff_monomial]
    simp only [(inj_eq_lem_8 p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem witt_subspace_eq_lem_52 (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) : wittSubspaceDef_526 p m K (X v) =
    X v * X (submoduleDef_8 m) ^ wittSubspaceDef_296 p m 1 v * X (wittSubspaceDef_1004 m) ^ wittSubspaceDef_296 p m 2 v := by
  rw [X, witt_subspace_eq_lem_1858, witt_subspace_eq_lem_16, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem witt_coeff_le_lem_6 {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (threeSiteGhzOrWittVar p dep K l).coeff j =
      (if h : j < dep l then X (σ := ConvexMeasureNs106 dep) ⟨(l, j), h⟩ else 0 : CoreArithmeticNs16 K dep) := rfl

end Lift

section Weight
variable (p m : ℕ)

theorem witt_subspace_eq_lem_2444 {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ)
    (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a =
      (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

def primeDef_260 : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) → ℤ := fun v =>
  (wittSubspaceDef_296 p m 1 v : ℤ) - if v = submoduleDef_8 m then 1 else 0

theorem witt_subspace_eq_zero_lem_72 (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) :
    primeDef_260 p m v =
      if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have core_arithmetic_eq_lem_15176 : v = submoduleDef_8 m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [primeDef_260, wittSubspaceDef_296, core_arithmetic_eq_lem_15176]
  split_ifs <;> simp_all

theorem witt_subspace_eq_lem_1104 (a : CombinatoricsGraphNs4 (primeDef_54 3 (m + 1))) :
    Finsupp.weight (primeDef_260 p m) (lift p m a) = -(a (submoduleDef_8 m) : ℤ) := by
  unfold primeDef_260
  rw [witt_subspace_eq_lem_2444, witt_subspace_eq_lem_56, witt_subspace_eq_lem_16]
  simp [(witt_subspace_ne_lem_28 m).symm]

def wittSubspaceDef_490 : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

def IsWittPrimeMonoLePred (e : ℕ) : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = wittSubspaceDef_490 m then (e + 1 : ℤ) else 0

theorem witt_subspace_eq_zero_lem_16 (e : ℕ) (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) :
    IsWittPrimeMonoLePred p m e v =
      if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have core_arithmetic_eq_lem_15176 : v = wittSubspaceDef_490 m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [IsWittPrimeMonoLePred, core_arithmetic_eq_lem_15176]
  split_ifs <;> simp_all

theorem witt_subspace_eq_lem_1124 (e : ℕ) (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    Finsupp.weight (IsWittPrimeMonoLePred p m e) a = (absDef_436 p a 0 : ℤ) - a (wittSubspaceDef_490 m) * (e + 1) := by
  unfold IsWittPrimeMonoLePred
  rw [witt_subspace_eq_lem_2444]
  rfl

end Weight

section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem witt_teichmuller_eq_lem_4 (l : Fin 3) (v : ConvexMeasureNs106 (primeDef_54 3 (m + 1)))
    (core_arithmetic_eq_lem_15176 : v = ⟨(l, 0), Nat.succ_pos m⟩)
    (hX : ∀ j (hj : j < m + 1), wittSubspaceDef_526 p m K (X (WittSubspaceNs882.wittSubspaceDef_22 l j hj)) =
      X v ^ (if j = 0 then 0 else p ^ j) * X (WittSubspaceNs882.wittSubspaceDef_22 l j hj)) :
    WittVector.map (wittSubspaceDef_526 p m K : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))
      (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K l) =
      WittVector.teichmuller p (X v) * WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K l).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
  simp only [witt_coeff_le_lem_6, WittJetPolynomials.core_arithmetic_eq_lem_7168, WittVector.coeff_mk]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    refine (hX j h).trans ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · subst core_arithmetic_eq_lem_15176
      simp [WittSubspaceNs882.wittSubspaceDef_22]
    · simp [WittSubspaceNs882.wittSubspaceDef_22, hj.ne']
  · simp [h, show j ≠ 0 by omega]

theorem witt_teichmuller_coeff_eq_lem :
    WittVector.map (wittSubspaceDef_526 p m K : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))
      (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (submoduleDef_8 m)) * WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff :=
  witt_teichmuller_eq_lem_4 p m K 1 (submoduleDef_8 m) rfl fun j hj => by
    rw [witt_subspace_eq_lem_52]
    split_ifs with h0 <;> simp [wittSubspaceDef_296, WittSubspaceNs882.wittSubspaceDef_22, h0, submoduleDef_8, mul_comm]

theorem witt_teichmuller_coeff_eq_lem_44 :
    WittVector.map (wittSubspaceDef_526 p m K : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))
      (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (wittSubspaceDef_1004 m)) *
        WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff :=
  witt_teichmuller_eq_lem_4 p m K 2 (wittSubspaceDef_1004 m) rfl fun j hj => by
    rw [witt_subspace_eq_lem_52]
    split_ifs with h0 <;> simp [wittSubspaceDef_296, WittSubspaceNs882.wittSubspaceDef_22, h0, wittSubspaceDef_1004, mul_comm]

def wittCoeffDef_16 (f : ℕ) : WittVector p (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) :=
  WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff *
    WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff ^ f

def coeffDef_6 (e f : ℕ) (v : ConvexMeasureNs106 (primeDef_54 2 (m + 1))) : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) :=
  if v.1.1 = 0 then
    (if v.1.2 = 0 then X (submoduleDef_8 m) ^ e * X (wittSubspaceDef_1004 m) else (wittCoeffDef_16 p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem witt_coeff_eq_lem_70 (f : ℕ) : (wittCoeffDef_16 p m K f).coeff 0 = 1 := by
  simp [wittCoeffDef_16, WittVector.mul_coeff_zero, WittJetPolynomials.WittSubspaceNs1080.coeff_eq_of_witt_lem_10, WittJetPolynomials.core_arithmetic_eq_lem_7168]

theorem witt_coeff_eq_lem_48 (e f : ℕ) :
    WittVector.truncate (m + 1) (WittJetPolynomials.core_arithmetic_eq_lem_7168 p fun i =>
      aeval (coeffDef_6 p m K e f) ((threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (wittCoeffDef_16 p m K f) := by
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | matrix_linear_eq_zero_lem_1390
  · simp [WittJetPolynomials.core_arithmetic_eq_lem_7168, witt_coeff_eq_lem_70]
  · simp only [WittJetPolynomials.core_arithmetic_eq_lem_7168, WittVector.coeff_mk, matrix_linear_eq_zero_lem_1390.ne', ite_false, witt_coeff_le_lem_6, hi, dite_true]
    refine (aeval_X _ _).trans ?_
    simp [coeffDef_6, matrix_linear_eq_zero_lem_1390.ne']

theorem witt_teichmuller_coeff_eq_lem_40 [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (submoduleDef_8 m)) *
      WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff) ^ e *
        (WittVector.teichmuller p (X (wittSubspaceDef_1004 m)) *
          WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (submoduleDef_8 m) ^ e * X (wittSubspaceDef_1004 m)) *
        wittCoeffDef_16 p m K f ^ e) := by
  set a := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (submoduleDef_8 m) : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))))
  set b := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (wittSubspaceDef_1004 m) : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff)
  have hcoeff : (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by
    simp [WittJetPolynomials.core_arithmetic_eq_lem_7168]
  have deriv_coeff_nat_deg_le_lem_6 : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [WittJetPolynomials.WittSubspaceNs1080.witt_eq_of_coeff_lem_10 hcoeff, hef, ← WittJetPolynomials.WittSubspaceNs1080.witt_eq_of_coeff_lem_10 hcoeff 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [deriv_coeff_nat_deg_le_lem_6]
    _ = _ := by simp only [a, b, c, d, wittCoeffDef_16, map_mul, map_pow]; ring

private theorem witt_coeff_eq_lem_52 {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (x : WittVector p R) (j : ℕ) :
    φ (x.coeff j) = (WittVector.map (φ : R →+* S) x).coeff j :=
  (WittVector.map_coeff _ _ _).symm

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
    have witt_subspace_eq_zero_lem_174 : aeval (coeffDef_6 p m K e f) ((threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff 0) =
        X (submoduleDef_8 m) ^ e * X (wittSubspaceDef_1004 m) := by
      simp only [witt_coeff_le_lem_6, show 0 < primeDef_54 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      refine (aeval_X _ _).trans ?_
      simp [coeffDef_6]
    rw [witt_coeff_eq_lem_52, witt_coeff_eq_lem_52, map_mul, map_pow, witt_teichmuller_coeff_eq_lem, witt_teichmuller_coeff_eq_lem_44, map_mul, map_pow,
      WittVector.map_teichmuller, WittJetPolynomials.witt_eq_lem_6]
    refine WittSubspaceNs882.witt_coeff_iff_lem_8.1 ?_ j hjm
    rw [witt_teichmuller_coeff_eq_lem_40 p m K e f hef]
    simp only [RingHom.coe_coe, witt_subspace_eq_zero_lem_174, map_mul, map_pow, witt_coeff_eq_lem_48]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, witt_coeff_le_lem_6,
      show j < primeDef_54 3 (m + 1) 0 from hjm, dite_true]
    refine (witt_subspace_eq_lem_52 p m K _).trans (Eq.trans ?_ (aeval_X _ _).symm)
    simp [wittSubspaceDef_296, coeffDef_6]

theorem coeff_eq_lem_1004 (f : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)) 1 m (wittCoeffDef_16 p m K f) := by
  have hu : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)) 1 m
      (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff) := fun j _ =>
    coeff_mem_lem_168 (dep := primeDef_54 3 (m + 1)) 1 (c := fun j => 1 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj hj0 => by rw [witt_subspace_eq_zero_lem_72 p m ⟨(1, j), hj⟩]; simp [hj0.ne']) j
  have hu' : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)) 0 m
      (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2).coeff) := fun j _ =>
    coeff_mem_lem_168 (dep := primeDef_54 3 (m + 1)) 2 (c := fun j => 0 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj _ => by rw [witt_subspace_eq_zero_lem_72 p m ⟨(2, j), hj⟩]; simp) j
  exact (hu.mul (hu'.pow f)).core_arithmetic_eq_lem_216 (by ring)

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
  · convert WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (primeDef_260 p m)
      (⟨(0, v.1.2), v.2⟩ : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) using 2
    · rw [witt_subspace_eq_zero_lem_72 p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [coeffDef_6, h0]

theorem witt_subspace_mem_lem_586 (e f g : ℕ) (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (hQ : IsSuppLePred p K m e g Q) :
    aeval (coeffDef_6 p m K e f) (artin_galois_eq_lem_7100 p K m e Q) ∈
      (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)).F (-(g : ℤ)) := by
  refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ (WittJetPolynomials.mono_mem_lem_14 _) (fun c => ?_) (IsWittPrimeMonoLePred p m e) _ _ _
    (fun v _ => witt_subspace_mem_lem_140 p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using WittJetPolynomials.polynomial_rings_mem_lem_514 (R := K) (primeDef_260 p m) c
  · have h := hQ a ha
    rw [witt_subspace_eq_lem_1124, wittSubspaceDef_490]
    zify at h
    linarith

end Locus

end WittSubspaceLiftNs

open WittSubspaceLiftNs in
theorem prime_eq_lem_112 : IsPrimeDvdPred18 := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  obtain ⟨f, -, hef⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop (pow_ne_zero _ hp.ne_zero)
  set F := ev K _ (abelianHeightsDef_224 p K m e) Q
  have hmem : wittSubspaceDef_526 p m K F ∈ (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_260 p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (witt_subspace_eq_lem_2028 p m K e f hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact witt_subspace_mem_lem_586 p m K e f g Q hQ
  refine WittSubspaceNs372.witt_subspace_dvd_of_mvpoly_poly_lem_2 fun a ha => ?_
  have hlift : lift p m a ∈ (wittSubspaceDef_526 p m K F).support := by
    rwa [mem_support_iff, coeff_eq_lem_856, ← mem_support_iff]
  have h_step_hyp_44462 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 hmem _ hlift
  rw [witt_subspace_eq_lem_1104] at h_step_hyp_44462
  omega

end Arithmetic2.WittSubspaceNs392
