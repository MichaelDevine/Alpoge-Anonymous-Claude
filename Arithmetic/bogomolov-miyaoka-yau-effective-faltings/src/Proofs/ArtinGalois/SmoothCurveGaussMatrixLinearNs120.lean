import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisGaussNs4

open Module IntermediateField NumberField Polynomial IsLocalRing
open Arithmetic2.MilnorWood.Field (IsArtinGaloisExistsPred56 ArtinGaloisStruct466)
open scoped LaurentSeries

section Gauss
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

def MatrixLinearNs120 (q : O[X]) : Prop := q.map (IsLocalRing.residue O) ≠ 0

theorem poly_eq_lem_96 {p q : O[X]} (hp : MatrixLinearNs120 O p) (hq : MatrixLinearNs120 O q) : MatrixLinearNs120 O (p * q) := by
  unfold MatrixLinearNs120 at *; rw [Polynomial.map_mul]; exact mul_ne_zero hp hq

theorem matrix_eq_lem_898 : MatrixLinearNs120 O 1 := by unfold MatrixLinearNs120; simp

theorem artin_galois_exists_lem_548 {q : O[X]} (hq : MatrixLinearNs120 O q) : q ≠ 0 := by
  rintro rfl; exact hq (by simp)

theorem sqrtNormDef (r : F[X]) (hr : r ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ r' : O[X],
    MatrixLinearNs120 O r' ∧ r = C c * r'.map (algebraMap O F) := by
  obtain ⟨n, hn, hmax⟩ := r.support.exists_max_image (fun m => O.valuation (r.coeff m))
    (Polynomial.support_nonempty.mpr hr)
  have hc : r.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  have hcoeff : ∀ m, (C (r.coeff n)⁻¹ * r).coeff m ∈ O := by
    intro m
    rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hm : m ∈ r.support
    · have h0 : (0 : _) < O.valuation (r.coeff n) := by
        rw [zero_lt_iff, Ne, map_eq_zero]; exact hc
      exact (inv_mul_le_one₀ h0).mpr (hmax m hm)
    · rw [Polynomial.notMem_support_iff.mp hm]; simp
  have hl : C (r.coeff n)⁻¹ * r ∈ Polynomial.lifts (algebraMap O F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m; exact ⟨⟨_, hcoeff m⟩, rfl⟩
  obtain ⟨r', hr'⟩ := Polynomial.mem_lifts _ |>.mp hl
  refine ⟨r.coeff n, hc, r', ?_, ?_⟩
  · intro h
    have h1 : r'.coeff n = 1 := by
      apply Subtype.ext
      have := congrArg (fun p => p.coeff n) hr'
      simp only [Polynomial.coeff_map, coeff_C_mul] at this
      simpa [inv_mul_cancel₀ hc] using this
    have := congrArg (fun p => p.coeff n) h
    simp [h1] at this
  · rw [hr', ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end Gauss


section h_step_hyp_47590
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (y : K)

theorem artin_galois_eq_lem_5788 (q : O[X]) : aeval y (q.map (algebraMap O F)) = aeval y q :=
  Polynomial.aeval_map_algebraMap F y q

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 (hy : Transcendental F y) {q : O[X]} (hq : q ≠ 0) : aeval y q ≠ 0 := by
  rw [← artin_galois_eq_lem_5788]
  intro h
  apply hq
  have h2 := (transcendental_iff.mp hy) _ h
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h2)

def IsAbsExistsPred160 : Set K := {f | ∃ p q : O[X], MatrixLinearNs120 O q ∧ aeval y q * f = aeval y p}

def artinGaloisDef_518 : Subring K where
  carrier := IsAbsExistsPred160 O y
  zero_mem' := ⟨0, 1, matrix_eq_lem_898 O, by simp⟩
  one_mem' := ⟨1, 1, matrix_eq_lem_898 O, by simp⟩
  add_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * q' + p' * q, q * q', poly_eq_lem_96 O hq hq', ?_⟩
    simp only [map_mul, map_add]; rw [← ha, ← hb]; ring
  mul_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * p', q * q', poly_eq_lem_96 O hq hq', ?_⟩
    simp only [map_mul]; rw [← ha, ← hb]; ring
  neg_mem' := by
    rintro a ⟨p, q, hq, ha⟩
    exact ⟨-p, q, hq, by simp [← ha]⟩

variable {y}

def matrix_linear_dvd_of_ideal_prime_lem (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤) : ValuationSubring K where
  toSubring := artinGaloisDef_518 O y
  mem_or_inv_mem' := by
    intro f
    have hf : f ∈ F⟮y⟯ := by rw [htop]; trivial
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F _).mp hf
    by_cases hr : r = 0
    · left; exact ⟨0, 1, matrix_eq_lem_898 O, by simp [hr]⟩
    by_cases hs : s = 0
    · left; exact ⟨0, 1, matrix_eq_lem_898 O, by simp [hs]⟩
    obtain ⟨c, hc, r', hr', rfl⟩ := sqrtNormDef O r hr
    obtain ⟨d, hd, s', hs', rfl⟩ := sqrtNormDef O s hs
    have hr0 : aeval y r' ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 O y hy (artin_galois_exists_lem_548 O hr')
    have hs0 : aeval y s' ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 O y hy (artin_galois_exists_lem_548 O hs')
    have core_arithmetic_exists_lem_828 : algebraMap F K d ≠ 0 := by simpa using hd
    have hc0 : algebraMap F K c ≠ 0 := by simpa using hc
    simp only [map_mul, aeval_C, artin_galois_eq_lem_5788]
    rcases O.mem_or_inv_mem (c / d) with h | h
    · left
      refine ⟨C ⟨c / d, h⟩ * r', s', hs', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨c / d, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (c / d) * _
      rw [map_div₀]
      field_simp
    · right
      rw [inv_div] at h
      refine ⟨C ⟨d / c, h⟩ * s', r', hr', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨d / c, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (d / c) * _
      rw [map_div₀, inv_div]
      field_simp

end h_step_hyp_47590

section h_step_hyp_58018
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem artin_galois_mem_of_mvpoly_poly_lem_90 (p : O[X]) : aeval y p ∈ matrix_linear_dvd_of_ideal_prime_lem O hy htop := ⟨p, 1, matrix_eq_lem_898 O, by simp⟩

include hy htop in
theorem convex_measure_mem_lem_6 {p : O[X]} (hp : MatrixLinearNs120 O p) : (aeval y p)⁻¹ ∈ matrix_linear_dvd_of_ideal_prime_lem O hy htop :=
  ⟨1, p, hp, by rw [mul_inv_cancel₀ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 O y hy (artin_galois_exists_lem_548 O hp))]; simp⟩

theorem artin_galois_ne_zero_lem {q : O[X]} (hq : MatrixLinearNs120 O q) : ∃ n, IsUnit (q.coeff n) := by
  by_contra h
  push Not at h
  apply hq
  ext n
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (h n))

include hy in
theorem schemes_curves_eq_zero_lem_68 {r s : F[X]} (h : aeval y r = aeval y s) : r = s := by
  have := (transcendental_iff.mp hy) (r - s) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

include hy htop in
theorem artin_galois_mem_lem_718 (a : F) : algebraMap F K a ∈ matrix_linear_dvd_of_ideal_prime_lem O hy htop ↔ a ∈ O := by
  constructor
  · rintro ⟨p, q, hq, h⟩
    obtain ⟨n, hn⟩ := artin_galois_ne_zero_lem hq
    have h2 : C a * q.map (algebraMap O F) = p.map (algebraMap O F) := by
      apply schemes_curves_eq_zero_lem_68 hy
      rw [map_mul, aeval_C, artin_galois_eq_lem_5788, artin_galois_eq_lem_5788, ← h, mul_comm]
    have h3 := congrArg (fun r => r.coeff n) h2
    simp only [coeff_C_mul, Polynomial.coeff_map] at h3
    have core_arithmetic_eq_lem_15176 : O.valuation ((q.coeff n : O) : F) = 1 := (O.valuation_eq_one_iff _).mp hn
    rw [← O.valuation_le_one_iff]
    have h4 : O.valuation a * O.valuation ((q.coeff n : O) : F) ≤ 1 := by
      rw [← map_mul]; exact (O.valuation_le_one_iff _).mpr (by
        change a * algebraMap O F (q.coeff n) ∈ O
        rw [h3]; exact (p.coeff n).2)
    rwa [core_arithmetic_eq_lem_15176, mul_one] at h4
  · intro ha
    exact ⟨C ⟨a, ha⟩, 1, matrix_eq_lem_898 O, by
      simp only [map_one, one_mul, aeval_C]; rfl⟩

include hy htop in
theorem poly_mem_lem_22 {r : F[X]} (hr : aeval y r ∈ matrix_linear_dvd_of_ideal_prime_lem O hy htop) :
    r ∈ Polynomial.lifts (algebraMap O F) := by
  by_cases h0 : r = 0
  · rw [h0]; exact (Polynomial.lifts _).zero_mem
  obtain ⟨c, hc, r', hr', rfl⟩ := sqrtNormDef O r h0
  have hc' : c ∈ O := by
    rw [← artin_galois_mem_lem_718 hy htop]
    have := (matrix_linear_dvd_of_ideal_prime_lem O hy htop).mul_mem _ _ hr (convex_measure_mem_lem_6 hy htop hr')
    rwa [map_mul, aeval_C, artin_galois_eq_lem_5788, mul_assoc,
      mul_inv_cancel₀ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 O y hy (artin_galois_exists_lem_548 O hr')), mul_one] at this
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  refine ⟨⟨c, hc'⟩ * r'.coeff n, ?_⟩
  simp [coeff_C_mul]

end h_step_hyp_58018

section h_step_hyp_52028
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}

def IsTensorLiouvilleEqPred10 {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) : A →+* B where
  toFun a := ⟨a.1, h a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem matrix_linear_prop_lem_1936 {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) {f : K} (hf : IsIntegral A f) :
    IsIntegral B f :=
  IsIntegral.map_of_comp_eq (IsTensorLiouvilleEqPred10 h) (RingHom.id K) (RingHom.ext fun _ => rfl) hf

variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem artin_galois_eq_lem_32 (polynomial_rings_eq_lem_148 : convex_measure_eq_lem_122 F y = Algebra.adjoin F {y}) :
    convex_measure_eq_lem_122 O y = Algebra.adjoin O {y} := by
  apply le_antisymm
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin O {y}).toSubring f := hf
    have h_mem_hyp_940 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (Algebra.adjoin F {y}).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      change aeval y q ∈ Algebra.adjoin F {y}
      rw [← artin_galois_eq_lem_5788, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    have h_step_hyp_31830 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (matrix_linear_dvd_of_ideal_prime_lem O hy htop).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      exact artin_galois_mem_of_mvpoly_poly_lem_90 hy htop q
    have hF : f ∈ convex_measure_eq_lem_122 F y := matrix_linear_prop_lem_1936 h_mem_hyp_940 hi
    have hV : IsIntegral (matrix_linear_dvd_of_ideal_prime_lem O hy htop) f := matrix_linear_prop_lem_1936 h_step_hyp_31830 hi
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := IsIntegrallyClosed.isIntegral_iff.mp hV
    have h_cont_hyp_40 : f ∈ matrix_linear_dvd_of_ideal_prime_lem O hy htop := by rw [← core_arithmetic_eq_lem_15176]; exact v.2
    rw [polynomial_rings_eq_lem_148, Algebra.adjoin_singleton_eq_range_aeval] at hF
    obtain ⟨r, rfl⟩ := hF
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).mp (poly_mem_lem_22 hy htop h_cont_hyp_40)
    change aeval y (q.map (algebraMap O F)) ∈ _
    rw [artin_galois_eq_lem_5788, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  · intro f hf
    show IsIntegral (Algebra.adjoin O {y}) f
    exact isIntegral_algebraMap (x := (⟨f, hf⟩ : Algebra.adjoin O {y}))

end h_step_hyp_52028

section CoreArithmeticNs2216
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

def logPrimeSumDef : O →+* matrix_linear_dvd_of_ideal_prime_lem O hy htop where
  toFun a := ⟨algebraMap O K a, by
    rw [IsScalarTower.algebraMap_apply O F K]; exact (artin_galois_mem_lem_718 hy htop _).mpr a.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem artin_galois_eq_lem_10504 (a : O) : (logPrimeSumDef O hy htop a).1 = algebraMap F K (a : F) := by
  change algebraMap O K a = _; rw [IsScalarTower.algebraMap_apply O F K]; rfl

theorem artin_galois_ne_zero_lem_496 : IsLocalHom (logPrimeSumDef O hy htop) := by
  constructor
  intro a ha
  have coeff_ne_zero_of_val_lem : (a : F) ≠ 0 := by
    intro h0
    have : logPrimeSumDef O hy htop a = 0 := by
      ext; rw [artin_galois_eq_lem_10504, h0]; simp
    rw [this] at ha; exact not_isUnit_zero ha
  obtain ⟨u, hu⟩ := ha
  have hinv : algebraMap F K (a : F)⁻¹ ∈ matrix_linear_dvd_of_ideal_prime_lem O hy htop := by
    have h1 : ((u⁻¹ : (matrix_linear_dvd_of_ideal_prime_lem O hy htop)ˣ) : matrix_linear_dvd_of_ideal_prime_lem O hy htop).1 * (logPrimeSumDef O hy htop a).1 = 1 := by
      rw [← hu]; exact congrArg Subtype.val (Units.inv_mul u)
    rw [artin_galois_eq_lem_10504] at h1
    rw [map_inv₀, inv_eq_of_mul_eq_one_left h1]
    exact ((u⁻¹ : (matrix_linear_dvd_of_ideal_prime_lem O hy htop)ˣ) : matrix_linear_dvd_of_ideal_prime_lem O hy htop).2
  have ha' := (artin_galois_mem_lem_718 hy htop _).mp hinv
  exact IsUnit.of_mul_eq_one (⟨_, ha'⟩ : O) (Subtype.ext (mul_inv_cancel₀ coeff_ne_zero_of_val_lem))

def zmodMatrixDef : IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField (matrix_linear_dvd_of_ideal_prime_lem O hy htop) :=
  @IsLocalRing.ResidueField.map _ _ _ _ _ _ (logPrimeSumDef O hy htop) (artin_galois_ne_zero_lem_496 O hy htop)

theorem artin_galois_eq_lem_8830 (a : O) : zmodMatrixDef O hy htop (IsLocalRing.residue O a) =
    IsLocalRing.residue _ (logPrimeSumDef O hy htop a) := by
  have := artin_galois_ne_zero_lem_496 O hy htop
  exact IsLocalRing.ResidueField.map_residue _ a

def gen : matrix_linear_dvd_of_ideal_prime_lem O hy htop := ⟨y, by simpa using artin_galois_mem_of_mvpoly_poly_lem_90 hy htop (Polynomial.X : O[X])⟩

def IsSuppAbsLePred : O[X] →+* matrix_linear_dvd_of_ideal_prime_lem O hy htop := Polynomial.eval₂RingHom (logPrimeSumDef O hy htop) (gen O hy htop)

theorem artin_galois_eq_lem_10358 (p : O[X]) : (IsSuppAbsLePred O hy htop p).1 = aeval y p := by
  have : (matrix_linear_dvd_of_ideal_prime_lem O hy htop).subtype.comp (IsSuppAbsLePred O hy htop) = (aeval y).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, IsSuppAbsLePred, Polynomial.coe_eval₂RingHom, eval₂_C]
      change (logPrimeSumDef O hy htop a).1 = _
      rw [artin_galois_eq_lem_10504]; simp [IsScalarTower.algebraMap_apply O F K]
    · simp [IsSuppAbsLePred, gen]
  exact congrArg (fun φ => φ p) this

theorem artin_galois_eq_lem_3176 (p : O[X]) : IsLocalRing.residue _ (IsSuppAbsLePred O hy htop p) =
    (p.map (IsLocalRing.residue O)).eval₂ (zmodMatrixDef O hy htop)
      (IsLocalRing.residue _ (gen O hy htop)) := by
  have : (zmodMatrixDef O hy htop).comp (IsLocalRing.residue O) =
      (IsLocalRing.residue _).comp (logPrimeSumDef O hy htop) := RingHom.ext (artin_galois_eq_lem_8830 O hy htop)
  rw [Polynomial.eval₂_map, this, IsSuppAbsLePred, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]

theorem artin_galois_ne_zero_lem_472 {p : O[X]} (hp : MatrixLinearNs120 O p) :
    IsLocalRing.residue _ (IsSuppAbsLePred O hy htop p) ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  refine IsUnit.of_mul_eq_one (⟨_, convex_measure_mem_lem_6 hy htop hp⟩ : matrix_linear_dvd_of_ideal_prime_lem O hy htop) (Subtype.ext ?_)
  change (IsSuppAbsLePred O hy htop p).1 * (aeval y p)⁻¹ = 1
  rw [artin_galois_eq_lem_10358]; exact mul_inv_cancel₀ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 O y hy (artin_galois_exists_lem_548 O hp))

end CoreArithmeticNs2216

section WittSubspacePointsNs4
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

theorem abs_eq_lem_450 (h_eq_hyp_4060 : SchemesCurvesStruct136) (h_step_hyp_35818 : PerfectField (IsLocalRing.ResidueField O))
    (w : AbsoluteValue F ℝ) (hw : ∀ a, a ∈ O ↔ w a ≤ 1) : IsMatrixLinearEqPred1266 0 w (gen O hy htop) := by
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (matrix_linear_dvd_of_ideal_prime_lem O hy htop)) :=
    (zmodMatrixDef O hy htop).toAlgebra
  have hx : Transcendental (IsLocalRing.ResidueField O)
      (IsLocalRing.residue _ (gen O hy htop)) := by
    rw [transcendental_iff]
    intro p hp
    by_contra h0
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective p
    apply artin_galois_ne_zero_lem_472 O hy htop h0
    rw [artin_galois_eq_lem_3176]; rw [Polynomial.aeval_def] at hp; exact hp
  have h_mem_hyp_2526 : (IsLocalRing.ResidueField O)⟮IsLocalRing.residue _ (gen O hy htop)⟯ = ⊤ := by
    rw [eq_top_iff]; rintro ℓ -
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective ℓ
    obtain ⟨p, q, hq, h⟩ : ∃ p q : O[X], MatrixLinearNs120 O q ∧ aeval y q * f.1 = aeval y p := f.2
    have h1 : IsSuppAbsLePred O hy htop q * f = IsSuppAbsLePred O hy htop p := Subtype.ext (by
      change (IsSuppAbsLePred O hy htop q).1 * f.1 = (IsSuppAbsLePred O hy htop p).1
      rw [artin_galois_eq_lem_10358, artin_galois_eq_lem_10358, h])
    have h2 := congrArg (IsLocalRing.residue _) h1
    have coeff_ne_zero_of_val_lem := artin_galois_ne_zero_lem_472 O hy htop hq
    rw [map_mul, artin_galois_eq_lem_3176, artin_galois_eq_lem_3176] at h2
    rw [artin_galois_eq_lem_3176] at coeff_ne_zero_of_val_lem
    refine (IntermediateField.mem_adjoin_simple_iff _ _).mpr
      ⟨p.map (IsLocalRing.residue O), q.map (IsLocalRing.residue O), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact eq_div_of_mul_eq coeff_ne_zero_of_val_lem (by rw [mul_comm]; exact h2)
  refine ⟨IsLocalRing.ResidueField O, IsLocalRing.ResidueField (matrix_linear_dvd_of_ideal_prime_lem O hy htop), inferInstance,
    inferInstance, inferInstance, IsLocalRing.residue _, ?_, IsLocalRing.residue_surjective,
    ?_, ?_, ?_, ?_⟩
  · intro a; rw [artin_galois_mem_lem_718 hy htop, hw]
  · ext ℓ; constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have h_mem_hyp_1278 : a ∈ O := (artin_galois_mem_lem_718 hy htop a).mp (by rw [ha]; exact f.2)
      refine ⟨IsLocalRing.residue O ⟨a, h_mem_hyp_1278⟩, ?_⟩
      change zmodMatrixDef O hy htop _ = _
      rw [artin_galois_eq_lem_8830]; congr 1; ext; rw [artin_galois_eq_lem_10504]; exact ha
    · rintro ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨logPrimeSumDef O hy htop a, ⟨a, (artin_galois_eq_lem_10504 O hy htop a).symm⟩, ?_⟩
      change _ = zmodMatrixDef O hy htop _; rw [artin_galois_eq_lem_8830]
  · have := h_step_hyp_35818
    exact ((h_eq_hyp_4060 _ _).1 _ hx h_mem_hyp_2526).1
  · rintro ⟨c, hc⟩
    exact hx (hc ▸ isAlgebraic_algebraMap c)
  · rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr h_mem_hyp_2526,
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (show F⟮(gen O hy htop).1⟯ = ⊤ from htop)]

end WittSubspacePointsNs4

section WittSubspaceNs1140
variable {F : Type} [Field F]

theorem coeff_ne_zero_lem_14 {z : F⸨X⸩} (hz : z ≠ 0) : z.coeff z.order ≠ 0 :=
  fun h => hz (HahnSeries.coeff_order_eq_zero.mp h)

theorem deriv_eq_lem_10 (c : F) : algebraMap F F⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C]; rfl

theorem artin_galois_le_lem_3392 (z : F⸨X⸩) (h : ∀ m < 0, z.coeff m = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have hz : z ≠ 0 := by rintro rfl; simp at hlt
  exact coeff_ne_zero_lem_14 hz (h _ hlt)

theorem coeff_eq_lem_652 (c : F) (z : F⸨X⸩) (m : ℤ) :
    (algebraMap F F⸨X⸩ c * z).coeff m = c * z.coeff m := by
  rw [deriv_eq_lem_10, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem artin_galois_eq_lem_1636 {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hΦ : Genus.IsCoeffEqZeroPred6 μ Φ) {z : F⸨X⸩}
    (h : (Φ z).order = -1) : z.order = -1 := by
  have h_eq_hyp_240 : Φ z ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h; norm_num at h
  have hz : z ≠ 0 := by rintro rfl; exact h_eq_hyp_240 (map_zero Φ)
  rcases lt_trichotomy z.order (-1) with hlt | heq | hgt
  · have h1 := (hΦ z.order z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)).2
    have h2 : (Φ z).coeff z.order ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (Units.ne_zero _) (coeff_ne_zero_lem_14 hz)
    have := HahnSeries.order_le_of_coeff_ne_zero h2
    omega
  · exact heq
  · have h1 := (hΦ 0 z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega))).1
    have h3 := coeff_ne_zero_lem_14 h_eq_hyp_240
    rw [h] at h3
    exact absurd (h1 _ (by omega)) h3

end WittSubspaceNs1140

section Generate
variable {F K : Type} [Field F] [PerfectField F] [Field K] [Algebra F K]

theorem polynomial_rings_eq_lem_6746 (hPL : Field.WittSubspaceNs188) (hPl : WittSubspaceNs360) {j : K →ₐ[F] F⸨X⸩} (hg : IsFinrankEventuallyPred F K 0)
    (ht : ∃ t, (j t).order = 1) {u f : K} (hu : F⟮u⟯ = ⊤) (finrank_le_lem_38 : IsArtinGaloisExistsPred56 j u) (h_step_hyp_53842 : (j u).order = -1)
    (h_step_hyp_24966 : IsArtinGaloisExistsPred56 j f) (core_arithmetic_lt_lem_364 : (j f).order = -1) : F⟮f⟯ = ⊤ := by
  have h_step_hyp_34690 : j f ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at core_arithmetic_lt_lem_364; norm_num at core_arithmetic_lt_lem_364
  have h_ne_zero_hyp_1838 : j u ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h_step_hyp_53842; norm_num at h_step_hyp_53842
  have cf : (j f).coeff (-1) ≠ 0 := core_arithmetic_lt_lem_364 ▸ coeff_ne_zero_lem_14 h_step_hyp_34690
  have matrix_linear_eq_lem_2250 : (j u).coeff (-1) ≠ 0 := h_step_hyp_53842 ▸ coeff_ne_zero_lem_14 h_ne_zero_hyp_1838
  set a := (j f).coeff (-1) / (j u).coeff (-1) with ha
  have ha0 : a ≠ 0 := div_ne_zero cf matrix_linear_eq_lem_2250
  set g := f - algebraMap F K a * u with h_step_hyp_50890
  have h_mem_hyp_4124 : 0 ≤ (j g).order := by
    apply artin_galois_le_lem_3392
    intro m hm
    rw [h_step_hyp_50890, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, coeff_eq_lem_652]
    rcases lt_or_eq_of_le (show m ≤ -1 by omega) with hm' | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (core_arithmetic_lt_lem_364 ▸ hm'),
        HahnSeries.coeff_eq_zero_of_lt_order (h_step_hyp_53842 ▸ hm')]; simp
    · rw [ha]; field_simp; ring
  have core_arithmetic_eq_lem_7230 : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → g ∈ W := by
    intro W hW
    by_cases hp : ∃ y ∈ W, (j y).order < 0
    · exact sub_mem (h_step_hyp_24966 W hW hp) (mul_mem (hW a) (finrank_le_lem_38 W hW hp))
    · push Not at hp
      exact (hPL F K 0 j hg ht).2 W hW hp g h_mem_hyp_4124
  have h_step_hyp_31830 : IsArtinGaloisExistsPred16 F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have h_step_hyp_2632 : IsAlgebraic F g := ((hPl F K h_step_hyp_31830).2.1 g).mp core_arithmetic_eq_lem_7230
  obtain ⟨b, hb⟩ : g ∈ (algebraMap F K).range := by
    by_contra hn
    exact (hg.2 g hn).1 h_step_hyp_2632
  have h_step_hyp_13926 : u = (algebraMap F K a)⁻¹ * (f - algebraMap F K b) := by
    have hak : algebraMap F K a ≠ 0 := by simpa using ha0
    rw [hb, h_step_hyp_50890]; field_simp; ring
  rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, h_step_hyp_13926]
  exact mul_mem (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
    (sub_mem (IntermediateField.mem_adjoin_simple_self F f) (IntermediateField.algebraMap_mem _ _))

end Generate

section Main
open NumberField

theorem artin_galois_ne_lem_114 {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) {y : K}
    (h : (j y).order < 0) : y ∉ (algebraMap F K).range := by
  rintro ⟨c, rfl⟩
  rw [AlgHom.commutes, deriv_eq_lem_10, HahnSeries.order_C] at h
  exact lt_irrefl _ h

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred2968 := by
  intro b h_eq_hyp_4060 hA h_step_hyp_46990 F K _ _ _ _ g w O j hO hg ht hg0
  subst hg0
  have h_step_hyp_9514 := (b.val_fld_908 F K w O ∅ 0 hO).1
  have h_step_hyp_35818 : PerfectField (IsLocalRing.ResidueField O) := by
    have := h_step_hyp_9514.2; exact PerfectField.ofFinite
  have finrank_card_le_lem_54 : ∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 → ∃ (V : ValuationSubring K) (φ : V),
      φ.1 = y ∧ IsSchemesCurvesLtPred 0 w.1 j φ ∧ convex_measure_eq_lem_122 O y = Algebra.adjoin O {y} := by
    intro y htop h_step_hyp_30152
    have hy : Transcendental F y := (hg.2 y (artin_galois_ne_lem_114 j h_step_hyp_30152)).1
    have polynomial_rings_eq_lem_148 := ((h_eq_hyp_4060 F K).1 y hy htop).2
    have hoff := (((h_eq_hyp_4060 F K).2 j hg ht).2 y htop h_step_hyp_30152).1
    exact ⟨matrix_linear_dvd_of_ideal_prime_lem O hy htop, gen O hy htop, rfl,
      ⟨abs_eq_lem_450 O hy htop h_eq_hyp_4060 h_step_hyp_35818 w.1 hO, hoff, h_step_hyp_30152⟩, artin_galois_eq_lem_32 hy htop polynomial_rings_eq_lem_148⟩
  refine ⟨finrank_card_le_lem_54, ?_⟩
  intro V φ hφ
  obtain ⟨μ, Φ, hΦ, -, hex⟩ := hA F K 0 w O j hO hg ht V φ hφ.1
  obtain ⟨f, hfo, h_mem_hyp_4212, -, h_mem_hyp_1680⟩ := hex 1 (by norm_num)
  have h_mem_hyp_1680 := h_mem_hyp_1680 one_pos
  have core_arithmetic_lt_lem_364 : (j f.1).order = -1 := artin_galois_eq_lem_1636 hΦ (by rw [h_mem_hyp_4212]; rfl)
  obtain ⟨u, hu, h_step_hyp_53842⟩ := ((h_eq_hyp_4060 F K).2 j hg ht).1
  obtain ⟨finrank_le_lem_38, h_step_hyp_37030⟩ := ((h_eq_hyp_4060 F K).2 j hg ht).2 u hu h_step_hyp_53842
  have hftop : F⟮f.1⟯ = ⊤ := polynomial_rings_eq_lem_6746 b.prime_abs_eq_lem b.val_fld_6026 hg ht hu finrank_le_lem_38 h_step_hyp_37030 hfo core_arithmetic_lt_lem_364
  have h_lt_hyp_68 : (j f.1).order < 0 := by rw [core_arithmetic_lt_lem_364]; norm_num
  obtain ⟨-, -, -, -, polynomial_rings_eq_lem_148⟩ := finrank_card_le_lem_54 f.1 hftop h_lt_hyp_68
  refine ⟨f.1, hftop, h_lt_hyp_68, ?_⟩
  have e1 := (h_step_hyp_46990 F K 0 w O j hO hg ht V φ hφ).1
  have e2 := (h_step_hyp_46990 F K 0 w O j hO hg ht V f h_mem_hyp_1680).1
  have : convex_measure_eq_lem_122 O φ.1 = convex_measure_eq_lem_122 O f.1 := by
    ext x; rw [e1, e2]
  rw [this, polynomial_rings_eq_lem_148]

end Main

end ArtinGaloisGaussNs4

theorem ArtinGaloisGaussNs4 : IsCoreArithmeticEqPred2968 := by
  exact _root_.Arithmetic2.SmoothCurve.ArtinGaloisGaussNs4.ideal_exists_of_prime_lem

end Arithmetic2.SmoothCurve
