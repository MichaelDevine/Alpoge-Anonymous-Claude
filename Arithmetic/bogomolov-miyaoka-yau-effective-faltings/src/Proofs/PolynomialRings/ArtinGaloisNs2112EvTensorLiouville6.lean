import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace PolynomialRingsEvNs2

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem tensorLiouvilleDef_6 {N : ℕ} {S : Type} [CommRing S] [Algebra L S] {G : MvPolynomial (Fin N) L} {e : ℕ}
    (hG : G.IsHomogeneous e) (c : S) (v : Fin N → S) :
    aeval (fun i => c * v i) G = c ^ e * aeval v G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hG (mem_support_iff.mp hd)
    rw [← this]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem mvpoly_poly_ideal_mem_lem_10 {N : ℕ} (g : Fin N → L) (P : MvPolynomial (Fin N) L) :
    P - C (aeval g P) ∈
      Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L)) := by
  set I := Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L))
  rw [← Ideal.Quotient.eq]
  have h : Ideal.Quotient.mkₐ L I =
      (Ideal.Quotient.mkₐ L I).comp ((Algebra.ofId L _).comp (aeval g)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, aeval_X, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      MvPolynomial.algebraMap_eq]
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  have := DFunLike.congr_fun h P
  simpa [MvPolynomial.algebraMap_eq] using this

def wittSubspaceDef_320 (V : ArtinGaloisNs80 L K) (b : Fin (V.M + 1)) : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] V.artin_galois_eq_lem_7100 b :=
  aeval fun a => ⟨V.x a / V.x b, polynomial_rings_mem_lem_478 V b a⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1138 (V : ArtinGaloisNs80 L K) (b : Fin (V.M + 1)) (P : MvPolynomial (Fin (V.M + 1)) L) :
    (wittSubspaceDef_320 V b P : K) = aeval (fun a => V.x a / V.x b) P := by
  rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, wittSubspaceDef_320, comp_aeval]
  rfl

theorem polynomial_rings_exists_lem_804 (V : ArtinGaloisNs80 L K) (b : Fin (V.M + 1)) (c : V.artin_galois_eq_lem_7100 b) : ∃ P, wittSubspaceDef_320 V b P = c := by
  have h := c.2
  change (c : K) ∈ Algebra.adjoin L (Set.range fun i => V.x i / V.x b) at h
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, hP⟩ := h
  exact ⟨P, Subtype.ext (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1138]; exact hP)⟩

section ev

variable {V : ArtinGaloisNs80 L K} {b : Fin (V.M + 1)} {y : Fin (V.M + 1) → L}
  (hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
    aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0)

variable (y) in
def coreArithmeticDef_2586 (c : V.artin_galois_eq_lem_7100 b) : L := aeval (fun a => y a / y b) (polynomial_rings_exists_lem_804 V b c).choose

include hcp in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_594 (P : MvPolynomial (Fin (V.M + 1)) L) :
    coreArithmeticDef_2586 y (wittSubspaceDef_320 V b P) = aeval (fun a => y a / y b) P := by
  have hQ := (polynomial_rings_exists_lem_804 V b (wittSubspaceDef_320 V b P)).choose_spec
  have h := hcp ((polynomial_rings_exists_lem_804 V b (wittSubspaceDef_320 V b P)).choose - P) (by
    rw [map_sub, ← polynomial_rings_eq_of_mvpoly_poly_lem_1138, ← polynomial_rings_eq_of_mvpoly_poly_lem_1138, hQ, sub_self])
  rw [map_sub, sub_eq_zero] at h
  exact h

def polynomialRingsDef_1188 : V.artin_galois_eq_lem_7100 b →ₐ[L] L where
  toFun := coreArithmeticDef_2586 y
  map_one' := by rw [← map_one (wittSubspaceDef_320 V b), polynomial_rings_eq_of_mvpoly_poly_lem_594 hcp, map_one]
  map_mul' c d := by
    obtain ⟨P, rfl⟩ := polynomial_rings_exists_lem_804 V b c
    obtain ⟨Q, rfl⟩ := polynomial_rings_exists_lem_804 V b d
    rw [← map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_594 hcp, polynomial_rings_eq_of_mvpoly_poly_lem_594 hcp, polynomial_rings_eq_of_mvpoly_poly_lem_594 hcp, map_mul]
  map_zero' := by rw [← map_zero (wittSubspaceDef_320 V b), polynomial_rings_eq_of_mvpoly_poly_lem_594 hcp, map_zero]
  map_add' c d := by
    obtain ⟨P, rfl⟩ := polynomial_rings_exists_lem_804 V b c
    obtain ⟨Q, rfl⟩ := polynomial_rings_exists_lem_804 V b d
    rw [← map_add, polynomial_rings_eq_of_mvpoly_poly_lem_594 hcp, polynomial_rings_eq_of_mvpoly_poly_lem_594 hcp, polynomial_rings_eq_of_mvpoly_poly_lem_594 hcp, map_add]
  commutes' r := by
    rw [← AlgHom.commutes (wittSubspaceDef_320 V b) r, polynomial_rings_eq_of_mvpoly_poly_lem_594 hcp, AlgHom.commutes]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_538 (P : MvPolynomial (Fin (V.M + 1)) L) :
    polynomialRingsDef_1188 hcp (wittSubspaceDef_320 V b P) = aeval (fun a => y a / y b) P :=
  polynomial_rings_eq_of_mvpoly_poly_lem_594 hcp P

def primeDef : PrimeSpectrum (V.artin_galois_eq_lem_7100 b) := ⟨RingHom.ker (polynomialRingsDef_1188 hcp), RingHom.ker_isPrime _⟩

theorem ideal_prime_iff_lem_4 (c : V.artin_galois_eq_lem_7100 b) : c ∈ (primeDef hcp).asIdeal ↔ polynomialRingsDef_1188 hcp c = 0 := RingHom.mem_ker

end ev

section loc

variable {V : ArtinGaloisNs80 L K} {b : Fin (V.M + 1)} (q : PrimeSpectrum (V.artin_galois_eq_lem_7100 b))

theorem artin_galois_le_lem_702 : V.artin_galois_eq_lem_7100 b ≤ core_arithmetic_eq_lem_236 q := fun _ h => ideal_prime_mem_lem_18 q h

def polynomialRingsDef_306 : Algebra (V.artin_galois_eq_lem_7100 b) (core_arithmetic_eq_lem_236 q) := (Subalgebra.inclusion (artin_galois_le_lem_702 q)).toRingHom.toAlgebra

attribute [local instance] polynomialRingsDef_306

theorem tower : IsScalarTower L (V.artin_galois_eq_lem_7100 b) (core_arithmetic_eq_lem_236 q) := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem ideal_eq_lem_232 : IsLocalization q.asIdeal.primeCompl (core_arithmetic_eq_lem_236 q) := by
  refine (isLocalization_iff _ _).2 ⟨fun s => ?_, fun r => ?_, fun {a c} h => ?_⟩
  · exact isUnit_iff_exists_inv.2 ⟨⟨((s : V.artin_galois_eq_lem_7100 b) : K)⁻¹, artin_galois_mem_of_ideal_prime_lem_4 s.2⟩,
      Subtype.ext (mul_inv_cancel₀ (zmod_exists_lem_38 s.2))⟩
  · obtain ⟨s, hs, h⟩ := val_iff_lem_444.1 r.2
    exact ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext (by
      change (r : K) * (s : K) = (s : K) * r
      ring)⟩
  · have h0 := congrArg (fun r : core_arithmetic_eq_lem_236 q => (r : K)) h
    have h' : a = c := Subtype.ext h0
    exact ⟨1, by rw [h']⟩

end loc

attribute [local instance] polynomialRingsDef_306

theorem ideal_exists_of_prime_lem (h_eq_hyp_8192 : SchemesCurvesNs798) (h_step_hyp_12104 : IsIdealIffPred2) (h_le_hyp_1434 : IsPolynomialRingsExistsPred88) : MvpolyPolyStruct226 := by
  intro L K _ _ _ _ V n y hn hy hs
  obtain ⟨b, σ, hyb, hrel⟩ := hs
  have hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
      aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0 :=
    fun P => h_le_hyp_1434 L K V y b P hy hyb
  set f : Fin (V.M + 1) → K := fun a => V.x a / V.x b with hf
  set g : Fin (V.M + 1) → L := fun a => y a / y b with hg
  set q := primeDef hcp with hq
  have := ideal_eq_lem_232 q
  have := tower q
  have hU : ∀ s : q.asIdeal.primeCompl, IsUnit (polynomialRingsDef_1188 hcp (s : V.artin_galois_eq_lem_7100 b)) := fun s =>
    isUnit_iff_ne_zero.2 fun h => s.2 ((ideal_prime_iff_lem_4 hcp _).2 h)
  let matrix_linear_eq_of_mvpoly_poly_lem_588 : core_arithmetic_eq_lem_236 q →ₐ[L] L := IsLocalization.liftAlgHom (M := q.asIdeal.primeCompl) hU
  have h_eq_hyp_6288 : ∀ c, matrix_linear_eq_of_mvpoly_poly_lem_588 (algebraMap (V.artin_galois_eq_lem_7100 b) (core_arithmetic_eq_lem_236 q) c) = polynomialRingsDef_1188 hcp c := fun c =>
    IsLocalization.lift_eq hU c
  have hmul : ∀ (r : core_arithmetic_eq_lem_236 q) (s c : V.artin_galois_eq_lem_7100 b), (s : K) * r = c → matrix_linear_eq_of_mvpoly_poly_lem_588 r * polynomialRingsDef_1188 hcp s = polynomialRingsDef_1188 hcp c := by
    intro r s c h
    have h' : r * algebraMap _ (core_arithmetic_eq_lem_236 q) s = algebraMap _ _ c :=
      Subtype.ext (by change (r : K) * s = c; rw [mul_comm, h])
    rw [← h_eq_hyp_6288, ← h_eq_hyp_6288, ← map_mul, h']
  let h_mvpoly_poly_hyp_158 : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] core_arithmetic_eq_lem_236 q :=
    (IsScalarTower.toAlgHom L (V.artin_galois_eq_lem_7100 b) (core_arithmetic_eq_lem_236 q)).comp (wittSubspaceDef_320 V b)
  have h_step_hyp_2638 : ∀ P, (h_mvpoly_poly_hyp_158 P : K) = aeval f P := fun P => polynomial_rings_eq_of_mvpoly_poly_lem_1138 V b P
  have h_step_hyp_59660 : ∀ P, matrix_linear_eq_of_mvpoly_poly_lem_588 (h_mvpoly_poly_hyp_158 P) = aeval g P := fun P => (h_eq_hyp_6288 _).trans (polynomial_rings_eq_of_mvpoly_poly_lem_538 hcp P)
  have hunit : ∀ r : core_arithmetic_eq_lem_236 q, matrix_linear_eq_of_mvpoly_poly_lem_588 r ≠ 0 → IsUnit r := by
    intro r h
    obtain ⟨s, hs, hsr⟩ := val_iff_lem_444.1 r.2
    have hs' : polynomialRingsDef_1188 hcp s ≠ 0 := fun h' => hs ((ideal_prime_iff_lem_4 hcp _).2 h')
    have hc : polynomialRingsDef_1188 hcp ⟨_, hsr⟩ ≠ 0 := by rw [← hmul r s ⟨_, hsr⟩ rfl]; exact mul_ne_zero h hs'
    have h_le_hyp_2628 : (⟨_, hsr⟩ : V.artin_galois_eq_lem_7100 b) ∉ q.asIdeal := fun h' => hc ((ideal_prime_iff_lem_4 hcp _).1 h')
    have hr0 : (r : K) ≠ 0 := fun h' => zmod_exists_lem_38 h_le_hyp_2628 (by simp [h'])
    refine isUnit_iff_exists_inv.2 ⟨⟨(r : K)⁻¹, val_iff_lem_444.2 ⟨⟨_, hsr⟩, h_le_hyp_2628, ?_⟩⟩,
      Subtype.ext (mul_inv_cancel₀ hr0)⟩
    change (s : K) * r * (r : K)⁻¹ ∈ V.artin_galois_eq_lem_7100 b
    rw [mul_inv_cancel_right₀ hr0]
    exact s.2
  let t : Fin n → core_arithmetic_eq_lem_236 q := fun j => h_mvpoly_poly_hyp_158 (X (σ j) - C (g (σ j)))
  let z : Fin n → K := fun j => (t j : K)
  have h_ideal_hyp_56 : ∀ r : core_arithmetic_eq_lem_236 q, matrix_linear_eq_of_mvpoly_poly_lem_588 r = 0 ↔ r ∈ Ideal.span (Set.range t) := by
    intro r
    constructor
    · intro h0
      obtain ⟨s, hs, hsr⟩ := val_iff_lem_444.1 r.2
      obtain ⟨P, hP⟩ := polynomial_rings_exists_lem_804 V b ⟨_, hsr⟩
      have hPz : aeval g P = 0 := by
        have h1 := hmul r s ⟨_, hsr⟩ rfl
        rw [h0, zero_mul, ← hP, polynomial_rings_eq_of_mvpoly_poly_lem_538] at h1
        exact h1.symm
      have h_step_hyp_8946 := mvpoly_poly_ideal_mem_lem_10 g P
      rw [hPz, map_zero, sub_zero] at h_step_hyp_8946
      have h1 : h_mvpoly_poly_hyp_158 P ∈ Ideal.span (Set.range t) := by
        have h2 := Ideal.mem_map_of_mem h_mvpoly_poly_hyp_158 h_step_hyp_8946
        rw [Ideal.map_span] at h2
        refine (Ideal.span_le.2 ?_) h2
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        obtain ⟨artinGaloisDef_1286, h_eq_hyp_1870, hsP, h_sum_hyp_324⟩ := hrel i
        have hQ : h_mvpoly_poly_hyp_158 (artinGaloisDef_1286 * (X i - C (y i / y b)) - ∑ j, h_eq_hyp_1870 j * (X (σ j) - C (y (σ j) / y b)))
            = 0 := Subtype.ext (by rw [h_step_hyp_2638]; exact h_sum_hyp_324)
        rw [map_sub, map_mul, map_sum, sub_eq_zero] at hQ
        simp only [map_mul] at hQ
        obtain ⟨w, hw⟩ := (hunit (h_mvpoly_poly_hyp_158 artinGaloisDef_1286) (by rw [h_step_hyp_59660]; exact hsP)).exists_left_inv
        have h3 : h_mvpoly_poly_hyp_158 (X i - C (g i)) = w * ∑ j, h_mvpoly_poly_hyp_158 (h_eq_hyp_1870 j) * t j := by
          rw [← hQ, ← mul_assoc, hw, one_mul]
        rw [SetLike.mem_coe, h3]
        exact Ideal.mul_mem_left _ _
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
      have h2 : r * algebraMap _ (core_arithmetic_eq_lem_236 q) s = h_mvpoly_poly_hyp_158 P := Subtype.ext (by
        rw [h_step_hyp_2638, ← polynomial_rings_eq_of_mvpoly_poly_lem_1138, hP]
        change (r : K) * s = s * r
        ring)
      obtain ⟨w, hw⟩ := (IsLocalization.map_units (core_arithmetic_eq_lem_236 q)
        (⟨s, hs⟩ : q.asIdeal.primeCompl)).exists_right_inv
      have h3 : r = h_mvpoly_poly_hyp_158 P * w := by rw [← h2, mul_assoc, hw, mul_one]
      rw [h3]
      exact Ideal.mul_mem_right _ _ h1
    · intro h
      have hle : Ideal.span (Set.range t) ≤ RingHom.ker matrix_linear_eq_of_mvpoly_poly_lem_588 := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        simp [t, h_step_hyp_59660]
      exact hle h
  have witt_subspace_eq_zero_lem_174 : ∀ r : core_arithmetic_eq_lem_236 q, (r : K) ∈ polynomial_rings_eq_lem_76 V b q ↔ matrix_linear_eq_of_mvpoly_poly_lem_588 r = 0 := by
    intro r
    constructor
    · rintro ⟨s, a, hs, ha, h⟩
      have h1 := hmul r s a h
      rw [(ideal_prime_iff_lem_4 hcp a).1 ha] at h1
      exact (mul_eq_zero.1 h1).resolve_right fun h' => hs ((ideal_prime_iff_lem_4 hcp _).2 h')
    · intro h0
      obtain ⟨s, hs, hsr⟩ := val_iff_lem_444.1 r.2
      refine ⟨s, ⟨_, hsr⟩, hs, (ideal_prime_iff_lem_4 hcp _).2 ?_, rfl⟩
      rw [← hmul r s ⟨_, hsr⟩ rfl, h0, zero_mul]
  have h_mem_hyp_2074 : submodule_abs_le_of_matrix_lem (V.localRing b q) z = polynomial_rings_eq_lem_76 V b q := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      let cr : Fin n → core_arithmetic_eq_lem_236 q := fun i => ⟨c i, val_iff_lem_444.2 (hc i)⟩
      have h1 : (∑ i, c i * z i) = ((∑ i, cr i * t i : core_arithmetic_eq_lem_236 q) : K) := by
        simp [cr, z]
      rw [h1, witt_subspace_eq_zero_lem_174]
      exact (h_ideal_hyp_56 _).2 (Ideal.mem_span_range_iff_exists_fun.2 ⟨cr, rfl⟩)
    · intro hw
      have h_step_hyp_28538 : w ∈ core_arithmetic_eq_lem_236 q := prime_mem_lem_10 q hw
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
        ((h_ideal_hyp_56 ⟨w, h_step_hyp_28538⟩).1 ((witt_subspace_eq_zero_lem_174 ⟨w, h_step_hyp_28538⟩).1 hw))
      refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
      have h1 := congrArg Subtype.val hc
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at h1
      exact h1.symm
  have hmax : q.asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (polynomialRingsDef_1188 hcp) fun a => ⟨algebraMap L _ a, by simp⟩
  obtain ⟨D, h_sum_hyp_218, hpres⟩ := h_eq_hyp_8192 L K V n b q z hn hmax h_mem_hyp_2074
  let MatrixLinearRingNs4 : Fin n → Derivation L (core_arithmetic_eq_lem_236 q) (core_arithmetic_eq_lem_236 q) := fun i => Derivation.mk'
    { toFun := fun r => ⟨D i r, val_iff_lem_444.2 (hpres q le_rfl i r (val_iff_lem_444.1 r.2))⟩
      map_add' := fun r s => Subtype.ext (by simp)
      map_smul' := fun c r => Subtype.ext (by simp) }
    (fun r s => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul]))
  have h_le_hyp_5952 : ∀ a i, MatrixLinearRingNs4 a (t i) = if a = i then 1 else 0 := by
    intro a i
    apply Subtype.ext
    change D a (z i) = ((if a = i then (1 : core_arithmetic_eq_lem_236 q) else 0 : core_arithmetic_eq_lem_236 q) : K)
    rw [h_sum_hyp_218.1 a i]
    split_ifs <;> rfl
  have h_step_hyp_18930 : IsNoetherianRing (V.artin_galois_eq_lem_7100 b) := by
    classical
    exact isNoetherianRing_of_fg (R := L) ⟨Finset.univ.image f, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  have : IsNoetherianRing (core_arithmetic_eq_lem_236 q) :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl (core_arithmetic_eq_lem_236 q) h_step_hyp_18930
  obtain ⟨-, hK⟩ := h_step_hyp_12104 n L (core_arithmetic_eq_lem_236 q) matrix_linear_eq_of_mvpoly_poly_lem_588 t MatrixLinearRingNs4 hunit h_ideal_hyp_56 h_le_hyp_5952
  have : IsFractionRing (core_arithmetic_eq_lem_236 q) K := IsFractionRing.of_field (R := core_arithmetic_eq_lem_236 q) (K := K) fun w => by
    obtain ⟨a, s, ha, hs, -, rfl⟩ := polynomial_rings_exists_of_ideal_prime_lem_8 V b w
    exact ⟨⟨a, artin_galois_le_lem_702 q ha⟩, ⟨s, artin_galois_le_lem_702 q hs⟩, rfl⟩
  obtain ⟨A, φ, zmodDef_48, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hK K
  refine ⟨A, φ, zmodDef_48, fun G H e hG hH h_matrix_mem_hyp_2 => ?_⟩
  have hxb : V.x b ≠ 0 := V.x_ne b
  have hX : V.x = fun a => V.x b * f a := funext fun a => (mul_div_cancel₀ _ hxb).symm
  have hY : y = fun a => y b * g a := funext fun a => (mul_div_cancel₀ _ hyb).symm
  have h_ne_zero_hyp_1812 : aeval V.x G = V.x b ^ e * aeval f G := by
    conv_lhs => rw [hX]
    exact tensorLiouvilleDef_6 hG _ _
  have h_step_hyp_45232 : aeval V.x H = V.x b ^ e * aeval f H := by
    conv_lhs => rw [hX]
    exact tensorLiouvilleDef_6 hH _ _
  have h_tendsto_hyp_40 : aeval y G = y b ^ e * aeval g G := by
    conv_lhs => rw [hY]
    exact tensorLiouvilleDef_6 hG _ _
  have h_step_hyp_30082 : aeval y H = y b ^ e * aeval g H := by
    conv_lhs => rw [hY]
    exact tensorLiouvilleDef_6 hH _ _
  have h_eq_hyp_7700 : aeval g H ≠ 0 := by
    rw [h_step_hyp_30082] at h_matrix_mem_hyp_2
    exact right_ne_zero_of_mul h_matrix_mem_hyp_2
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (hunit (h_mvpoly_poly_hyp_158 H) (by rw [h_step_hyp_59660]; exact h_eq_hyp_7700)).exists_right_inv
  have hv' : aeval f H * (v : K) = 1 := by
    rw [← h_step_hyp_2638]
    exact congrArg Subtype.val core_arithmetic_eq_lem_15176
  have hfH : aeval f H ≠ 0 := left_ne_zero_of_mul_eq_one hv'
  have h_step_hyp_7498 : (v : K) = (aeval f H)⁻¹ := eq_inv_of_mul_eq_one_right hv'
  have hr : ((h_mvpoly_poly_hyp_158 G * v : core_arithmetic_eq_lem_236 q) : K) = aeval V.x G / aeval V.x H := by
    rw [Subalgebra.coe_mul, h_step_hyp_2638, h_step_hyp_7498, h_ne_zero_hyp_1812, h_step_hyp_45232]
    field_simp [pow_ne_zero e hxb]
  have h_step_hyp_48806 : matrix_linear_eq_of_mvpoly_poly_lem_588 (h_mvpoly_poly_hyp_158 H) * matrix_linear_eq_of_mvpoly_poly_lem_588 v = 1 := by rw [← map_mul, core_arithmetic_eq_lem_15176, map_one]
  rw [h_step_hyp_59660] at h_step_hyp_48806
  have h_step_hyp_46894 : matrix_linear_eq_of_mvpoly_poly_lem_588 (h_mvpoly_poly_hyp_158 G * v) = aeval y G / aeval y H := by
    rw [map_mul, h_step_hyp_59660, eq_inv_of_mul_eq_one_right h_step_hyp_48806, h_tendsto_hyp_40, h_step_hyp_30082]
    field_simp [pow_ne_zero e hyb]
  obtain ⟨h, hφ⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 (h_mvpoly_poly_hyp_158 G * v)
  rw [← hr]
  exact ⟨h, hφ.trans h_step_hyp_46894⟩

end PolynomialRingsEvNs2

theorem PolynomialRingsEvNs2 : IsArtinGaloisEqPred500 := fun h_eq_hyp_8192 h_step_hyp_12104 h_le_hyp_1434 =>
  PolynomialRingsEvNs2.ideal_exists_of_prime_lem h_eq_hyp_8192 h_step_hyp_12104 h_le_hyp_1434

end Arithmetic2.ArtinGaloisNs2112
