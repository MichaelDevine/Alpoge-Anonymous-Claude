import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.ArtinGalois.ConeConvexMeasureNs108

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

namespace ArtinGaloisNs1856

theorem val_norm_iff_lem_6 {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x y : K) : (O.comap φ).valuation x ≤ (O.comap φ).valuation y ↔
      O.valuation (φ x) ≤ O.valuation (φ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨φ a, ValuationSubring.mem_comap.1 a.2⟩, by simp [← ha]⟩
  · rintro ⟨b, hb⟩
    by_cases hy : y = 0
    · subst hy
      have h0 : φ x = 0 := by rw [← hb]; simp
      have hx : x = 0 := (map_eq_zero φ).1 h0
      exact ⟨0, by simp [hx]⟩
    · have h_step_hyp_10300 : φ y ≠ 0 := (map_ne_zero φ).2 hy
      have hxy : φ (x / y) = b := by rw [map_div₀, ← hb, mul_div_cancel_right₀ _ h_step_hyp_10300]
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 (hxy ▸ b.2)⟩, ?_⟩
      exact div_mul_cancel₀ x hy

theorem tensor_liouville_eq_zero_lem_2 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) (hx : x ≠ 0) : O.valuation x = 1 := by
  have hu : IsUnit (⟨x, h1⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, h2⟩ : O) (Subtype.ext (by simp [hx]))
  simpa using (ValuationSubring.valuation_eq_one_iff O ⟨x, h1⟩).1 hu

theorem schemes_curves_eq_of_mvpoly_poly_lem {L L' : Type} [CommRing L] [CommRing L'] (φ : L →+* L') {N : ℕ}
    (y : Fin N → L) (p : MvPolynomial (Fin N) ℤ) : aeval (φ ∘ y) p = φ (aeval y p) := by
  have h := MvPolynomial.comp_aeval_apply y φ.toIntAlgHom p
  simpa [Function.comp_def] using h.symm

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {K : Type} [Field K] (O : ValuationSubring K) {N : ℕ}
    (p : MvPolynomial (Fin N) ℤ) {y : Fin N → K} (hy : ∀ i, y i ∈ O) : aeval y p ∈ O := by
  have h := schemes_curves_eq_of_mvpoly_poly_lem O.toSubring.subtype (fun i => (⟨y i, hy i⟩ : O.toSubring)) p
  have h2 : (O.toSubring.subtype ∘ fun i => (⟨y i, hy i⟩ : O.toSubring)) = y := rfl
  rw [h2] at h
  rw [h]
  exact (aeval (fun i => (⟨y i, hy i⟩ : O.toSubring)) p).2

theorem core_arithmetic_eq_lem_11424 (Q : System) {L : Type} [Field L] (μ ν : L) (y : Fin Q.N → L) :
    Q.tensorLiouvilleDef_6 μ (Q.tensorLiouvilleDef_6 ν y) = Q.tensorLiouvilleDef_6 (μ * ν) y := by
  funext p
  simp only [System.tensorLiouvilleDef_6, mul_zpow]
  ring

theorem artin_galois_eq_lem_7684 (Q : System) {K L : Type} [Field K] [Field L] (φ : K →+* L) (μ : K)
    (y : Fin Q.N → K) : φ ∘ Q.tensorLiouvilleDef_6 μ y = Q.tensorLiouvilleDef_6 (φ μ) (φ ∘ y) := by
  funext p
  simp [System.tensorLiouvilleDef_6, map_zpow₀]

theorem convex_measure_eq_lem_7410 (Q : System) {L : Type} [Field L] (y : Fin Q.N → L) :
    Q.tensorLiouvilleDef_6 (1 : L) y = y := by
  funext p
  simp [System.tensorLiouvilleDef_6]

theorem artin_galois_prop_of_val_lem_12 (h_step_hyp_21286 : PolynomialRingsStruct76) {Q : System} (h_eq_hyp_746 : Q.CoreArithmeticNs134) {n : ℕ} {X : CoreArithmeticNs2252 n}
    (R : ConvexMeasureNs108 X) {x : Fin Q.N → X.K} (matrix_linear_exists_lem_288 : Q.IsWittSubspacePropPred52 x) (h_step_hyp_47738 : Q.CombinatoricsGraphNs2 x)
    (O : ValuationSubring R.Ω) (hQ : ∀ q : ℚ, (q : R.Ω) ∈ O) {a : X.K} (ha : a ≠ 0)
    (hw : O.valuation (R.u * algebraMap X.K R.Ω a) = 1) {z : Fin Q.r × (Fin Q.N → X.K)}
    (hz : z ∈ Q.forms x) (hint : ∀ p, algebraMap X.K R.Ω (Q.tensorLiouvilleDef_6 a⁻¹ z.2 p) ∈ O) {l : Fin Q.q}
    (hδ : O.valuation (algebraMap X.K R.Ω (aeval (Q.tensorLiouvilleDef_6 a⁻¹ z.2) (Q.δ z.1 l))) = 1) :
    Q.CoreArithmeticNs3170 (Q.cone_2 R x) O := by
  set ρ := algebraMap X.K R.Ω with hρ
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hμ : ρ a⁻¹ ≠ 0 := by simp [ha]
  obtain ⟨h_eq_hyp_1756, -, h3⟩ := h_step_hyp_21286 Q X.K R.Ω ρ x (ρ a⁻¹) h_eq_hyp_746 matrix_linear_exists_lem_288 hμ
  obtain ⟨-, h_step_hyp_50396, -⟩ := h3 h_step_hyp_47738
  have heq1 : Q.tensorLiouvilleDef_6 (ρ a⁻¹) (ρ ∘ z.2) = ρ ∘ Q.tensorLiouvilleDef_6 a⁻¹ z.2 := (artin_galois_eq_lem_7684 Q ρ a⁻¹ z.2).symm
  have matrix_linear_eq_lem_13028 : (z.1, ρ ∘ Q.tensorLiouvilleDef_6 a⁻¹ z.2) ∈ Q.forms (Q.tensorLiouvilleDef_6 (ρ a⁻¹) (ρ ∘ x)) := by
    rw [h_step_hyp_50396, ← heq1]
    exact ⟨z, hz, rfl⟩
  have val_fld_3716 : O.valuation (Q.W : R.Ω) = 1 := by
    have h_prod_ne_zero_hyp_6 : (Q.W : R.Ω) ≠ 0 := by exact_mod_cast h_eq_hyp_746.weights.1.ne'
    apply tensor_liouville_eq_zero_lem_2 O _ _ h_prod_ne_zero_hyp_6
    · exact_mod_cast hQ (Q.W : ℚ)
    · simpa using hQ ((Q.W : ℚ)⁻¹)
  obtain ⟨-, hunit⟩ := h_eq_hyp_746.unit R.Ω _ O h_eq_hyp_1756 val_fld_3716 _ matrix_linear_eq_lem_13028 (fun p => hint p)
    ⟨l, by simpa [schemes_curves_eq_of_mvpoly_poly_lem] using hδ⟩
  obtain ⟨l', hl'⟩ := hunit _ hw
  obtain ⟨-, -, h_eq_hyp_9622⟩ := h_step_hyp_21286 Q X.K R.Ω ρ x R.u h_eq_hyp_746 matrix_linear_exists_lem_288 hu0
  obtain ⟨-, h_step_hyp_23064, -⟩ := h_eq_hyp_9622 h_step_hyp_47738
  have mvpoly_poly_supp_mem_lem_114 : Q.tensorLiouvilleDef_6 (R.u * ρ a) (ρ ∘ Q.tensorLiouvilleDef_6 a⁻¹ z.2) = Q.tensorLiouvilleDef_6 R.u (ρ ∘ z.2) := by
    rw [← heq1, core_arithmetic_eq_lem_11424, mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  refine ⟨(z.1, Q.tensorLiouvilleDef_6 R.u (ρ ∘ z.2)), ?_, ?_, l', ?_⟩
  · show _ ∈ Q.forms (Q.tensorLiouvilleDef_6 R.u (ρ ∘ x))
    rw [h_step_hyp_23064]
    exact ⟨z, hz, rfl⟩
  · intro p
    show Q.tensorLiouvilleDef_6 R.u (ρ ∘ z.2) p ∈ O
    rw [← mvpoly_poly_supp_mem_lem_114, ← ValuationSubring.valuation_le_one_iff]
    simp only [System.tensorLiouvilleDef_6]
    rw [map_mul, map_zpow₀, hw, one_zpow, one_mul, ValuationSubring.valuation_le_one_iff]
    exact hint p
  · show O.valuation (aeval (Q.tensorLiouvilleDef_6 R.u (ρ ∘ z.2)) (Q.δ z.1 l')) = 1
    rw [← mvpoly_poly_supp_mem_lem_114]
    exact hl'

theorem artin_galois_mem_lem_1062 {Q : System} {n : ℕ} {X : CoreArithmeticNs2252 n} (R : ConvexMeasureNs108 X) (x : Fin Q.N → X.K) {a : X.K}
    (ha : a ≠ 0) (S : Set X.K) (hS : ∀ p, Q.tensorLiouvilleDef_6 a⁻¹ x p ∈ S) : ∀ y ∈ gen (Q.cone_2 R x),
      y ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S)) := by
  intro y hy
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hy
  refine (Subfield.closure_le.2 ?_) hy
  have ha' : algebraMap X.K R.Ω a ≠ 0 := by simpa using ha
  rintro _ (⟨q, rfl⟩ | ⟨p, rfl⟩)
  · rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  · set T := insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S) with hT
    have hmem := Subfield.mul_mem (Subfield.closure T)
      (Subfield.zpow_mem (Subfield.closure T)
        (Subfield.subset_closure (Set.mem_insert _ _)) (Q.wt p))
      (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hS p))))
    rw [SetLike.mem_coe]
    convert hmem using 1
    simp only [System.cone_2, System.tensorLiouvilleDef_6, Function.comp_apply, map_mul, map_zpow₀, map_inv₀,
      mul_zpow, inv_zpow]
    field_simp

end ArtinGaloisNs1856

theorem ArtinGaloisNs1856 : IsArtinGaloisEqPred918 := by
  intro h_step_hyp_26678 h_step_hyp_24362 h_step_hyp_13586 h_step_hyp_48474 h_step_hyp_61058 h_step_hyp_19490 h_step_hyp_21286 h_step_hyp_47220 Q n c j X x h_eq_hyp_746 h_eq_hyp_862 h_step_hyp_18910
  obtain ⟨R⟩ := h_step_hyp_24362 n X
  have h_step_hyp_18126 := h_step_hyp_18910
  obtain ⟨matrix_linear_exists_lem_288, h_step_hyp_47738, -, ⟨p₀, h_step_hyp_2742, h_step_hyp_18960⟩, -⟩ := h_step_hyp_18126
  set ρ := algebraMap X.K R.Ω with hρ
  set J := j * Q.artinGaloisDef_40 c with matrix_eq_zero_lem_168
  set M := j * Q.artinGaloisDef_40 c + (n + 5) * Q.E + 1 with hM
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  obtain ⟨h_prod_ne_zero_hyp_6, h_dvd_hyp_156, hdisc⟩ := h_eq_hyp_746.weights
  obtain ⟨f, h_step_hyp_17624, core_arithmetic_eq_zero_lem_46, h_mem_hyp_1946⟩ := h_step_hyp_47220 Q n c j (n + 5) X R x h_eq_hyp_746 h_eq_hyp_862 h_step_hyp_18910
  obtain ⟨h_step_hyp_24902, h_step_hyp_8952, h_step_hyp_19020⟩ := h_step_hyp_21286 Q X.K R.Ω ρ x R.u h_eq_hyp_746 matrix_linear_exists_lem_288 hu0
  obtain ⟨-, -, h_step_hyp_60196⟩ := h_step_hyp_19020 h_step_hyp_47738
  have hcone : Q.cone_2 R x = Q.tensorLiouvilleDef_6 R.u (ρ ∘ x) := rfl
  have h_le_hyp_3686 : Q.pow x p₀ = 1 := by simp [System.pow, h_step_hyp_2742, h_step_hyp_18960]
  set g := R.u ^ (J + (n + 5) * Q.W) * f with hg
  have h_le_hyp_5712 : ∀ O : ValuationSubring R.Ω, (∀ a, ρ a ∈ O) →
      (R.u ∈ O → g ∈ O) ∧ (R.u ∉ O → g / R.u ^ ((n + 3) * Q.W) ∈ O) := by
    intro O hO
    have hQ : ∀ q : ℚ, (q : R.Ω) ∈ O := fun q => by simpa using hO q
    obtain ⟨ξ, -, h_step_hyp_60898, hξ⟩ := h_mem_hyp_1946 O hQ
    obtain ⟨l, hl⟩ := matrix_linear_exists_lem_288.2
    have hbase := (h_eq_hyp_746.point X.K x matrix_linear_exists_lem_288).1
    have hδ1 : O.valuation (ρ (aeval x (Q.δ Q.base l))) = 1 :=
      ArtinGaloisNs1856.tensor_liouville_eq_zero_lem_2 O (hO _) (by rw [← map_inv₀]; exact hO _) ((map_ne_zero ρ).2 hl)
    have h_step_hyp_53104 : matrixLinearDef_1496 R.D ξ ∈ O := by
      refine h_step_hyp_61058 n X R O ξ hO (fun hu1 => h_step_hyp_60898 ?_)
      refine ArtinGaloisNs1856.artin_galois_prop_of_val_lem_12 h_step_hyp_21286 h_eq_hyp_746 R matrix_linear_exists_lem_288 h_step_hyp_47738 O hQ one_ne_zero (by simp [hu1]) hbase
        (fun p => hO _) (l := l) ?_
      rw [inv_one, ArtinGaloisNs1856.convex_measure_eq_lem_7410]
      exact hδ1
    have h_ne_zero_hyp_872 : Q.Below x (O.comap ρ) 1 := by
      refine h_eq_hyp_746.below X.K x _ matrix_linear_exists_lem_288 (fun q => ValuationSubring.mem_comap.2 (hO _))
        ⟨(Q.base, x), hbase, fun p => ValuationSubring.mem_comap.2 (hO _), l, ?_⟩
      exact ArtinGaloisNs1856.tensor_liouville_eq_zero_lem_2 _ (ValuationSubring.mem_comap.2 (hO _))
        (ValuationSubring.mem_comap.2 (hO _)) hl
    have h_ne_zero_hyp_2002 : Q.Below (Q.cone_2 R x) O R.u := by
      have h := h_step_hyp_60196 O 1 h_ne_zero_hyp_872
      rw [map_one, mul_one] at h
      exact h
    have hΛ : O.valuation (matrixLinearDef_1496 R.D ξ) ≤ 1 := (O.valuation_le_one_iff _).2 h_step_hyp_53104
    have hpc : ∀ q, O.valuation (Q.pow (Q.cone_2 R x) q) ≤ O.valuation R.u ^ Q.W := by
      intro q
      rw [hcone, h_step_hyp_8952, map_mul, map_pow]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hO _))
    have hg1 : ∀ B, 1 ≤ B → (∀ q, O.valuation (Q.pow (Q.cone_2 R x) q) ≤ B) →
        O.valuation g ≤ B ^ (n + 3) := by
      intro B hB1 h_step_hyp_6368
      have h := hξ R.u h_ne_zero_hyp_2002 B hB1 h_step_hyp_6368 p₀
      have coreArithmeticDef_2274 : R.u ^ J * (Q.pow (Q.cone_2 R x) p₀ ^ (n + 5) * f) = g := by
        rw [hcone, h_step_hyp_8952, h_le_hyp_3686, map_one, mul_one, hg]
        ring
      rw [coreArithmeticDef_2274] at h
      exact le_trans h (mul_le_of_le_one_right' (pow_le_one' hΛ _))
    constructor
    · intro hu
      have hu1 : O.valuation R.u ≤ 1 := (O.valuation_le_one_iff _).2 hu
      have h := hg1 1 le_rfl (fun q => le_trans (hpc q) (pow_le_one' hu1 _))
      rw [one_pow] at h
      exact (O.valuation_le_one_iff _).1 h
    · intro hu
      have hu1 : 1 ≤ O.valuation R.u :=
        le_of_lt (lt_of_not_ge (fun h => hu ((O.valuation_le_one_iff _).1 h)))
      have h := hg1 (O.valuation R.u ^ Q.W) (one_le_pow_of_one_le' hu1 _) hpc
      rw [← pow_mul, ← map_pow, mul_comm Q.W (n + 3)] at h
      obtain ⟨t, ht⟩ := (ValuationSubring.valuation_le_iff O _ _).1 h
      rw [← ht, mul_div_cancel_right₀ _ (pow_ne_zero _ hu0)]
      exact t.2
  obtain ⟨P, hPdeg, h_tot_deg_le_hyp_60⟩ := (h_step_hyp_19490 X.K R.Ω R.u R.free).2 R.top g ((n + 3) * Q.W) h_le_hyp_5712
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) core_arithmetic_eq_zero_lem_46
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at h_tot_deg_le_hyp_60
    exact hg0 h_tot_deg_le_hyp_60.symm
  set i' := P.natDegree with hi'
  set cc := P.leadingCoeff with hcc
  have h_step_hyp_42596 : cc ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  have h_le_hyp_14340 : i' ≤ (n + 3) * Q.W := hPdeg
  set i := (n + 3) * Q.W - i' with hi
  have hii : i + i' = (n + 3) * Q.W := Nat.sub_add_cancel h_le_hyp_14340
  have matrix_linear_mem_lem_1702 : ∀ a : X.K, a ≠ 0 → Transcendental X.K (R.u * ρ a) := by
    intro a ha
    have h := R.free.aeval (Polynomial.C a * Polynomial.X)
      (by rw [Polynomial.natDegree_C_mul_X a ha]; norm_num)
      (by rw [Polynomial.leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero ha)
    have he : Polynomial.aeval R.u (Polynomial.C a * Polynomial.X) = R.u * ρ a := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm]
    rwa [he] at h
  have hres : ∀ a : X.K, a ≠ 0 →
      Polynomial.aeval (R.u * ρ a) (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) = g := by
    intro a ha
    have ha' : ρ a ≠ 0 := (map_ne_zero ρ).2 ha
    rw [Polynomial.aeval_comp]
    have h : Polynomial.aeval (R.u * ρ a) (Polynomial.C a⁻¹ * Polynomial.X) = R.u := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show ρ a⁻¹ * (R.u * ρ a) = R.u
      rw [map_inv₀]
      field_simp
    rw [h, h_tot_deg_le_hyp_60]
  have core : ∀ (a : X.K) (O' : ValuationSubring R.Ω), a ≠ 0 → (∀ q : ℚ, (q : R.Ω) ∈ O') →
      ArtinGaloisNs1820 X.K O' (R.u * ρ a) → Q.Below (Q.cone_2 R x) O' (R.u * ρ a) → ∀ p p',
      ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.cone_2 R x)) ∧
        (Q.CoreArithmeticNs3170 (Q.cone_2 R x) O' → ∀ i, O'.valuation (ξ i) = 1) ∧
        O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
          O'.valuation (matrixLinearDef_1496 R.D ξ) ^ (M * Q.W) := by
    intro a O' ha hQ' hG hB p p'
    obtain ⟨ξ, h_supp_mem_hyp_46, h_step_hyp_60898, hξ⟩ := h_mem_hyp_1946 O' hQ'
    refine ⟨ξ, h_supp_mem_hyp_46, h_step_hyp_60898, ?_⟩
    have : Nonempty (Fin Q.N) := ⟨p₀⟩
    obtain ⟨mvpolyPolyIdealDef_138, hps⟩ := Finite.exists_max (fun p => O'.valuation (ρ (Q.pow x p)))
    set Y := O'.valuation (ρ (Q.pow x mvpolyPolyIdealDef_138)) with hY
    have h_le_hyp_11368 : 1 ≤ Y := by
      have h := hps p₀
      rw [h_le_hyp_3686, map_one, map_one] at h
      exact h
    have hw1 : O'.valuation (R.u * ρ a) = 1 := hG.1
    set B := O'.valuation (Q.pow (Q.cone_2 R x) mvpolyPolyIdealDef_138) with h_step_hyp_16512
    have h_eq_hyp_9552 : O'.valuation (ρ (a ^ Q.W)) * B = Y := by
      rw [h_step_hyp_16512, hcone, h_step_hyp_8952, ← map_mul]
      have he : ρ (a ^ Q.W) * (R.u ^ Q.W * ρ (Q.pow x mvpolyPolyIdealDef_138)) =
          (R.u * ρ a) ^ Q.W * ρ (Q.pow x mvpolyPolyIdealDef_138) := by
        rw [map_pow]
        ring
      rw [he, map_mul, map_pow, hw1, one_pow, one_mul]
    have h_step_hyp_6368 : ∀ q, O'.valuation (Q.pow (Q.cone_2 R x) q) ≤ B := by
      intro q
      rw [h_step_hyp_16512, hcone, h_step_hyp_8952, h_step_hyp_8952, map_mul, map_mul]
      exact mul_le_mul_right (hps q) _
    have hB1 : 1 ≤ B := by
      obtain ⟨q, h_step_hyp_9328, hq⟩ := hB _ (h_eq_hyp_746.point R.Ω _ h_step_hyp_24902).1
      rw [map_zpow₀, hw1, one_zpow] at hq
      refine le_trans ?_ (h_step_hyp_6368 q)
      have polynomial_rings_eq_lem_1442 := hdisc q h_step_hyp_9328
      simp only [System.pow, polynomial_rings_eq_lem_1442, ↓reduceIte, map_pow]
      exact one_le_pow_of_one_le' hq _
    have h1 := hξ _ hB B hB1 h_step_hyp_6368 mvpolyPolyIdealDef_138
    set Λ := O'.valuation (matrixLinearDef_1496 R.D ξ) with hΛ
    have h_le_hyp_4510 := hG.2 (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) i'
    rw [hres a ha, Polynomial.comp_C_mul_X_coeff] at h_le_hyp_4510
    have h_step_hyp_41728 : (R.u * ρ a) ^ J * (Q.pow (Q.cone_2 R x) mvpolyPolyIdealDef_138 ^ (n + 5) * f) =
        ρ (a ^ J * Q.pow x mvpolyPolyIdealDef_138 ^ (n + 5)) * g := by
      rw [hcone, h_step_hyp_8952, hg, map_mul, map_pow, map_pow]
      ring
    rw [h_step_hyp_41728, map_mul] at h1
    have h2 : O'.valuation (ρ (a ^ J * Q.pow x mvpolyPolyIdealDef_138 ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i')) ≤ B ^ (n + 3) * Λ ^ M :=
      le_trans (mul_le_mul_right h_le_hyp_4510 _) h1
    have h3 := mul_le_mul_right h2 (O'.valuation (ρ (a ^ Q.W)) ^ (n + 3))
    set T := O'.valuation (ρ (a ^ (J + i) * cc)) with hT
    have h_eq_hyp_322 : (a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i' = a ^ i := by
      rw [← pow_mul, show Q.W * (n + 3) = i + i' by rw [hii]; ring, pow_add, mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
    have h_le_hyp_4608 : (a ^ Q.W) ^ (n + 3) * ((a ^ J * Q.pow x mvpolyPolyIdealDef_138 ^ (n + 5)) * (P.coeff i' * a⁻¹ ^ i')) =
        Q.pow x mvpolyPolyIdealDef_138 ^ (n + 3) * (Q.pow x mvpolyPolyIdealDef_138 ^ 2 * (a ^ (J + i) * cc)) := by
      calc _ = Q.pow x mvpolyPolyIdealDef_138 ^ (n + 5) * a ^ J * P.coeff i' * ((a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i') := by
            ring
        _ = _ := by
            rw [h_eq_hyp_322, hcc, Polynomial.leadingCoeff]
            ring
    have hL : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) *
        (O'.valuation (ρ (a ^ J * Q.pow x mvpolyPolyIdealDef_138 ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i'))) = Y ^ (n + 3) * (Y ^ 2 * T) := by
      have h := congrArg (fun t => O'.valuation (ρ t)) h_le_hyp_4608
      simp only [map_mul, map_pow] at h
      simp only [hY, hT, map_mul, map_pow]
      exact h
    have hR : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) * (B ^ (n + 3) * Λ ^ M) =
        Y ^ (n + 3) * Λ ^ M := by
      rw [← mul_assoc, ← mul_pow, h_eq_hyp_9552]
    rw [hL, hR] at h3
    have h_lt_hyp_2004 : 0 < Y ^ (n + 3) := pow_pos (lt_of_lt_of_le zero_lt_one h_le_hyp_11368) _
    have h4 : Y ^ 2 * T ≤ Λ ^ M := (mul_le_mul_iff_of_pos_left h_lt_hyp_2004).1 h3
    have val_fld_1524 : T ≤ Λ ^ M := le_trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' h_le_hyp_11368 2)) h4
    have h_step_hyp_42632 : Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W =
        Q.pow x p * Q.pow x p' * (a ^ (J + i) * cc) * (a ^ (J + i) * cc) ^ (Q.W - 1) := by
      rw [mul_assoc _ (a ^ (J + i) * cc), mul_pow_sub_one h_prod_ne_zero_hyp_6.ne', mul_pow, ← pow_mul, mul_assoc]
    rw [h_step_hyp_42632, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, map_mul, map_pow, ← hT]
    calc _ ≤ (Y * Y * T) * (Λ ^ M) ^ (Q.W - 1) :=
          mul_le_mul' (mul_le_mul_left (mul_le_mul' (hps p) (hps p')) _) (pow_le_pow_left' val_fld_1524 _)
      _ ≤ Λ ^ M * (Λ ^ M) ^ (Q.W - 1) := by
          refine mul_le_mul_left ?_ _
          exact (by rw [sq] : Y * Y * T = Y ^ 2 * T).trans_le h4
      _ = Λ ^ (M * Q.W) := by rw [mul_pow_sub_one h_prod_ne_zero_hyp_6.ne', ← pow_mul]
  refine ⟨i, cc ^ Q.W, Nat.sub_le _ _, pow_ne_zero _ h_step_hyp_42596, ?_, ?_⟩
  · intro a ha
    set K0 := gen (Q.tensorLiouvilleDef_6 a⁻¹ x) with hK0
    have hmem : ∀ p, Q.tensorLiouvilleDef_6 a⁻¹ x p ∈ (K0.toSubfield : Set X.K) :=
      fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
    have hd : ((Q.wt p₀).toNat : ℤ) = Q.wt p₀ := Int.toNat_of_nonneg h_step_hyp_2742.le
    set d := (Q.wt p₀).toNat with h_diff_on_diff_hyp_6
    have h_tot_deg_le_hyp_12 : d ∣ Q.W := by
      have h := h_dvd_hyp_156 p₀ h_step_hyp_2742.ne'
      rw [← hd] at h
      exact Int.natCast_dvd_natCast.1 h
    have h_le_hyp_8676 : Q.W ∣ J := dvd_mul_of_dvd_right (by unfold System.artinGaloisDef_40; exact dvd_mul_right _ _) j
    have polynomial_rings_eq_lem_148 := ArtinGaloisNs1856.artin_galois_mem_lem_1062 R x ha _ hmem
    have hud : R.u ^ d ∈ gen (Q.cone_2 R x) := by
      have h : Q.cone_2 R x p₀ = R.u ^ d := by
        rw [hcone]
        simp only [System.tensorLiouvilleDef_6, Function.comp_apply, h_step_hyp_18960, map_one, mul_one]
        rw [← hd, zpow_natCast]
      rw [← h]
      exact IntermediateField.subset_adjoin _ _ ⟨p₀, rfl⟩
    have h_step_hyp_37632 : R.u ^ (J + (n + 5) * Q.W) ∈ gen (Q.cone_2 R x) := by
      obtain ⟨m, hm⟩ : d ∣ J + (n + 5) * Q.W :=
        dvd_add (h_tot_deg_le_hyp_12.trans h_le_hyp_8676) (dvd_mul_of_dvd_right h_tot_deg_le_hyp_12 _)
      rw [hm, pow_mul]
      exact pow_mem hud _
    have hg' : g ∈ Subfield.closure (insert (R.u * ρ a) (ρ '' (K0.toSubfield : Set X.K))) :=
      Subfield.mul_mem _ (polynomial_rings_eq_lem_148 _ h_step_hyp_37632) (polynomial_rings_eq_lem_148 _ h_step_hyp_17624)
    have matrix_linear_eq_lem_10524 := (h_step_hyp_19490 X.K R.Ω _ (matrix_linear_mem_lem_1702 a ha)).1 K0.toSubfield _
      (by rw [hres a ha]; exact hg') i'
    rw [Polynomial.comp_C_mul_X_coeff, IntermediateField.mem_toSubfield] at matrix_linear_eq_lem_10524
    have matrix_det_le_of_cont_lem : a ^ d ∈ K0 := by
      have h : (a ^ d)⁻¹ ∈ K0 := by
        have h := hmem p₀
        simp only [System.tensorLiouvilleDef_6, h_step_hyp_18960, mul_one, ← hd, zpow_natCast, inv_pow] at h
        exact h
      have h2 := K0.inv_mem h
      rwa [inv_inv] at h2
    have h_step_hyp_27878 : a ^ Q.W ∈ K0 := by
      obtain ⟨m, hm⟩ := h_tot_deg_le_hyp_12
      rw [hm, pow_mul]
      exact pow_mem matrix_det_le_of_cont_lem _
    have he : cc ^ Q.W = (P.coeff i' * a⁻¹ ^ i') ^ Q.W * (a ^ Q.W) ^ i' := by
      rw [hcc, Polynomial.leadingCoeff, mul_pow, mul_assoc, ← pow_mul, ← pow_mul, inv_pow,
        mul_comm i' Q.W, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [he]
    exact mul_mem (pow_mem matrix_linear_eq_lem_10524 _) (pow_mem h_step_hyp_27878 _)
  intro p p'
  refine ⟨?_, ?_⟩
  · intro O a ha h_step_hyp_55274 h_eq_hyp_6066
    obtain ⟨O', hc, hG⟩ := h_step_hyp_13586 X.K R.Ω (R.u * ρ a) O (matrix_linear_mem_lem_1702 a ha)
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := by
      intro q
      have h : (q : X.K) ∈ O'.comap ρ := by
        rw [hc]
        simpa using h_step_hyp_55274.1 q
      simpa using ValuationSubring.mem_comap.1 h
    have hB : Q.Below (Q.cone_2 R x) O' (R.u * ρ a) := h_step_hyp_60196 O' a (by rw [hc]; exact h_eq_hyp_6066)
    obtain ⟨ξ, h_supp_mem_hyp_46, -, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u'', -, hF⟩ := h_step_hyp_48474 n X X (RingHom.id _) R a O' (by simp) ha hG
      (by rw [RingHom.comp_id, hc]; exact h_step_hyp_55274)
    have h_step_hyp_53104 := (hF ξ (fun k => by
      have h := ArtinGaloisNs1856.artin_galois_mem_lem_1062 R x ha Set.univ (fun _ => trivial) _ (h_supp_mem_hyp_46 k)
      simpa [Set.image_univ] using h)).1
    refine ⟨u, ?_⟩
    have h : O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
        O'.valuation (ρ (matrixLinearDef_1496 X.D u)) ^ (M * Q.W) :=
      le_trans hξ (pow_le_pow_left' (by simpa using h_step_hyp_53104) _)
    show O.valuation _ ≤ O.valuation _ ^ _
    rw [← hc, ← map_pow, ArtinGaloisNs1856.val_norm_iff_lem_6]
    simpa [map_pow] using h
  · intro Y ι a z l x' z' b val_fld_656 hb O h_step_hyp_55274 h_step_hyp_50426
    obtain ⟨h_step_hyp_34036, ha, hz, hx', hz', prop_fld_1244⟩ := val_fld_656
    obtain ⟨IsMvpolyPolyIdealExistsPred44, h_step_hyp_37896⟩ := ((h_step_hyp_26678 n X).1 Y ι h_step_hyp_34036).2.2.2 O
    obtain ⟨O', hc, hG⟩ := h_step_hyp_13586 X.K R.Ω (R.u * ρ a) IsMvpolyPolyIdealExistsPred44 (matrix_linear_mem_lem_1702 a ha)
    have hcomp : O'.comap (ρ.comp ι) = O := by rw [← ValuationSubring.comap_comap, hc, h_step_hyp_37896]
    have h_step_hyp_55358 : ∀ y : Y.K, y ∈ O → ρ (ι y) ∈ O' := by
      intro y hy
      rw [← hcomp] at hy
      exact ValuationSubring.mem_comap.1 hy
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := fun q => by simpa using h_step_hyp_55358 _ (h_step_hyp_50426.1 q)
    have h_mem_hyp_1706 : ∀ p, z' p ∈ O := fun p => by simpa using h_step_hyp_50426.2 p.succ
    have h_mem_hyp_2402 : (aeval z' (Q.δ z.1 l))⁻¹ ∈ O := by simpa using h_step_hyp_50426.2 0
    have h_step_hyp_9342 : aeval z' (Q.δ z.1 l) ∈ O := ArtinGaloisNs1856.artin_galois_mem_of_mvpoly_poly_lem_90 O (Q.δ z.1 l) h_mem_hyp_1706
    have h_step_hyp_49044 : Q.tensorLiouvilleDef_6 a⁻¹ z.2 = ι ∘ z' := hz'.symm
    have val_fld_2938 : Q.CoreArithmeticNs3170 (Q.cone_2 R x) O' := by
      refine ArtinGaloisNs1856.artin_galois_prop_of_val_lem_12 h_step_hyp_21286 h_eq_hyp_746 R matrix_linear_exists_lem_288 h_step_hyp_47738 O' hQ' ha hG.1 hz (l := l) ?_ ?_
      · intro q
        rw [h_step_hyp_49044]
        exact h_step_hyp_55358 _ (h_mem_hyp_1706 q)
      · rw [h_step_hyp_49044, ArtinGaloisNs1856.schemes_curves_eq_of_mvpoly_poly_lem]
        refine ArtinGaloisNs1856.tensor_liouville_eq_zero_lem_2 O' (h_step_hyp_55358 _ h_step_hyp_9342) ?_ ?_
        · rw [← map_inv₀, ← map_inv₀]
          exact h_step_hyp_55358 _ h_mem_hyp_2402
        · exact (map_ne_zero _).2 ((map_ne_zero _).2 prop_fld_1244)
    have hB1 := h_eq_hyp_746.below R.Ω _ O' h_step_hyp_24902 hQ' val_fld_2938
    have hB : Q.Below (Q.cone_2 R x) O' (R.u * ρ a) := by
      intro w hw
      obtain ⟨q, hq, h⟩ := hB1 w hw
      refine ⟨q, hq, ?_⟩
      rw [map_zpow₀, hG.1]
      rw [map_zpow₀, map_one] at h
      exact h
    obtain ⟨ξ, h_supp_mem_hyp_46, h_step_hyp_60898, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u', hu', hF⟩ := h_step_hyp_48474 n X Y ι R a O' h_step_hyp_34036 ha hG (by rw [hcomp]; exact h_step_hyp_55274)
    have h_step_hyp_53104 := (hF ξ (fun k => by
      have h := ArtinGaloisNs1856.artin_galois_mem_lem_1062 R x ha (Set.range ι)
        (fun q => ⟨x' q, congrFun hx' q⟩) _ (h_supp_mem_hyp_46 k)
      rwa [← Set.range_comp] at h)).2 (h_step_hyp_60898 val_fld_2938)
    refine ⟨u', fun k => ?_, ?_⟩
    · have h := hu' k
      rw [← hcomp]
      apply le_antisymm
      · rw [← (ValuationSubring.valuation _).map_one, ArtinGaloisNs1856.val_norm_iff_lem_6]
        simpa using h.le
      · rw [← (ValuationSubring.valuation _).map_one, ArtinGaloisNs1856.val_norm_iff_lem_6]
        simpa using h.ge
    · have h : O'.valuation (ρ (ι b)) ≤ O'.valuation (ρ (ι (matrixLinearDef_1496 Y.D u'))) ^ (M * Q.W) := by
        rw [hb]
        exact le_trans hξ (pow_le_pow_left' h_step_hyp_53104 _)
      show O.valuation _ ≤ O.valuation _ ^ _
      rw [← hcomp, ← map_pow, ArtinGaloisNs1856.val_norm_iff_lem_6]
      simpa [map_pow] using h

end Arithmetic2.MilnorWood.Cone
