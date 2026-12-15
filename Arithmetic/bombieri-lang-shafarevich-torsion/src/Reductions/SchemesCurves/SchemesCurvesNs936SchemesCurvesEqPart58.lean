import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves836

namespace SchemesCurvesNs936
namespace SchemesCurvesNs228

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem schemes_curves_eq_lem_2392
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (i : ι) (h_mem_hyp_4128 : i ∈ T) (his : i ≠ s) (f : S) :
    schemesCurvesDef_188 k ι S₁ i (φ f)
      = artinGaloisDef_50 k ι S₁ s * φ (schemesCurvesDef_188 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show algebraMap k S₁ x = φ (algebraMap k S x)
    exact (φ.commutes x).symm
  have supp_deg_mem_lem : ∀ (a : S) (z : S₁), a • z = φ a * z := fun _ _ => rfl
  let L₁ : S →ₗ[k] S₁ := (schemesCurvesDef_188 k ι S₁ i).toLinearMap.comp φ.toLinearMap
  let L₂ : S →ₗ[k] S₁ :=
    (LinearMap.mulLeft k (artinGaloisDef_50 k ι S₁ s)).comp
      (φ.toLinearMap.comp (schemesCurvesDef_188 k ι S i).toLinearMap)
  have h₁ : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show schemesCurvesDef_188 k ι S₁ i (φ (a * b))
        = a • schemesCurvesDef_188 k ι S₁ i (φ b) + b • schemesCurvesDef_188 k ι S₁ i (φ a)
    simp only [supp_deg_mem_lem, map_mul, (schemesCurvesDef_188 k ι S₁ i).leibniz, smul_eq_mul]
  have h₂ : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show artinGaloisDef_50 k ι S₁ s * φ (schemesCurvesDef_188 k ι S i (a * b))
        = a • (artinGaloisDef_50 k ι S₁ s * φ (schemesCurvesDef_188 k ι S i b))
          + b • (artinGaloisDef_50 k ι S₁ s * φ (schemesCurvesDef_188 k ι S i a))
    simp only [supp_deg_mem_lem, (schemesCurvesDef_188 k ι S i).leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hD : Derivation.mk' L₁ h₁ = Derivation.mk' L₂ h₂ := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_126 k ι S S₁ _ _ ?_
    intro j
    show schemesCurvesDef_188 k ι S₁ i (φ (artinGaloisDef_50 k ι S j))
        = artinGaloisDef_50 k ι S₁ s * φ (schemesCurvesDef_188 k ι S i (artinGaloisDef_50 k ι S j))
    by_cases h_step_hyp_26426 : j ∈ T
    · by_cases hjs : j = s
      · subst hjs
        rw [hs]
        simp only [schemes_curves_eq_lem_1696, if_neg his, map_zero, mul_zero]
      · rw [core_arithmetic_prop_lem_2620 j h_step_hyp_26426 hjs, (schemesCurvesDef_188 k ι S₁ i).leibniz]
        simp only [smul_eq_mul, schemes_curves_eq_lem_1696, if_neg his, mul_zero, zero_add]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
    · rw [hout j h_step_hyp_26426]
      have hij : i ≠ j := by rintro rfl; exact h_step_hyp_26426 h_mem_hyp_4128
      simp only [schemes_curves_eq_lem_1696, if_neg hij, map_zero, mul_zero]
  exact DFunLike.congr_fun hD f

theorem schemes_curves_eq_lem_1680
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (h_sum_hyp_338 : s ∈ T) (i : ι) (h_mem_hyp_4128 : i ∉ T) (f : S) :
    schemesCurvesDef_188 k ι S₁ i (φ f) = φ (schemesCurvesDef_188 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have halg : ∀ x : S, algebraMap S S₁ x = φ x := fun x => rfl
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun x => by rw [halg]; exact (φ.commutes x).symm
  have supp_deg_mem_lem : ∀ (a : S) (x : S₁), a • x = φ a * x := by
    intro a x
    rw [Algebra.smul_def, halg]
  have his : i ≠ s := fun h => h_mem_hyp_4128 (by rw [h]; exact h_sum_hyp_338)
  have h₁ : ∀ a b : S,
      ((schemesCurvesDef_188 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) (a * b)
        = a • ((schemesCurvesDef_188 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) b
          + b • ((schemesCurvesDef_188 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) a := by
    intro a b
    show schemesCurvesDef_188 k ι S₁ i (φ (a * b))
        = a • schemesCurvesDef_188 k ι S₁ i (φ b) + b • schemesCurvesDef_188 k ι S₁ i (φ a)
    rw [map_mul, Derivation.leibniz]
    simp only [supp_deg_mem_lem, smul_eq_mul]
  have h₂ : ∀ a b : S,
      ((φ.toLinearMap : S →ₗ[k] S₁).comp (schemesCurvesDef_188 k ι S i).toLinearMap) (a * b)
        = a • ((φ.toLinearMap : S →ₗ[k] S₁).comp (schemesCurvesDef_188 k ι S i).toLinearMap) b
          + b • ((φ.toLinearMap : S →ₗ[k] S₁).comp (schemesCurvesDef_188 k ι S i).toLinearMap) a := by
    intro a b
    show φ (schemesCurvesDef_188 k ι S i (a * b))
        = a • φ (schemesCurvesDef_188 k ι S i b) + b • φ (schemesCurvesDef_188 k ι S i a)
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, supp_deg_mem_lem]
  have key :
      Derivation.mk' ((schemesCurvesDef_188 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) h₁
        = Derivation.mk' ((φ.toLinearMap : S →ₗ[k] S₁).comp
            (schemesCurvesDef_188 k ι S i).toLinearMap) h₂ := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_126 k ι S S₁ _ _ ?_
    intro j
    show schemesCurvesDef_188 k ι S₁ i (φ (artinGaloisDef_50 k ι S j)) = φ (schemesCurvesDef_188 k ι S i (artinGaloisDef_50 k ι S j))
    by_cases hj : j ∈ T
    · by_cases hjs : j = s
      · rw [hjs, hs, schemes_curves_eq_zero_lem_90 k ι S₁ i s his,
          schemes_curves_eq_zero_lem_90 k ι S i s his, map_zero]
      · have hij : i ≠ j := fun h => h_mem_hyp_4128 (by rw [h]; exact hj)
        rw [core_arithmetic_prop_lem_2620 j hj hjs, Derivation.leibniz, schemes_curves_eq_zero_lem_90 k ι S₁ i s his,
          schemes_curves_eq_zero_lem_90 k ι S₁ i j hij, schemes_curves_eq_zero_lem_90 k ι S i j hij,
          smul_zero, smul_zero, add_zero, map_zero]
    · rw [hout j hj, schemes_curves_eq_lem_1696, schemes_curves_eq_lem_1696]
      split_ifs with h
      · exact (map_one φ).symm
      · exact (map_zero φ).symm
  exact DFunLike.congr_fun key f

theorem sum_mem_lem_62
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (h_sum_hyp_338 : s ∈ T) (f : S) :
    artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ f)
      = φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have supp_deg_mem_lem : ∀ (a : S) (z : S₁), a • z = φ a * z := fun a z => Algebra.smul_def a z
  have matrix_linear_eq_lem_9630 : ∀ x y : S,
      (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i (x + y))
        = (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i x)
          + (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i y) := by
    intro x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, mul_add]
  have matrix_linear_eq_lem_4136 : ∀ (c : k) (x : S),
      (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i (c • x))
        = c • (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i x) := by
    intro c x
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, mul_smul_comm]
  have h_step_hyp_20622 : ∀ a b : S,
      (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i (a * b))
        = a * (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i b)
          + b * (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i a) := by
    intro a b
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  let L₁ : S →ₗ[k] S₁ :=
    { toFun := fun x => artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ x)
      map_add' := by
        intro x y
        show artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ (x + y))
          = artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ x)
            + artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ y)
        rw [map_add, map_add, mul_add]
      map_smul' := by
        intro c x
        show artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ (c • x))
          = c • (artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ x))
        rw [map_smul, Derivation.map_smul, mul_smul_comm] }
  let L₂ : S →ₗ[k] S₁ :=
    { toFun := fun x => φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i x)
      map_add' := by
        intro x y
        show φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i (x + y))
          = φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i x)
            + φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i y)
        rw [matrix_linear_eq_lem_9630, map_add]
      map_smul' := by
        intro c x
        show φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i (c • x))
          = c • φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i x)
        rw [matrix_linear_eq_lem_4136, map_smul] }
  have h_step_hyp_19114 : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ (a * b))
      = a • (artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ b))
        + b • (artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ a))
    rw [map_mul, Derivation.leibniz, supp_deg_mem_lem a, supp_deg_mem_lem b]
    simp only [smul_eq_mul]
    ring
  have h_step_hyp_6776 : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i (a * b))
      = a • φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i b)
        + b • φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i a)
    rw [h_step_hyp_20622, map_add, map_mul, map_mul, supp_deg_mem_lem a, supp_deg_mem_lem b]
  have hD : Derivation.mk' L₁ h_step_hyp_19114 = Derivation.mk' L₂ h_step_hyp_6776 := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_126 k ι S S₁ _ _ fun j => ?_
    show artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ (artinGaloisDef_50 k ι S j))
      = φ (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i (artinGaloisDef_50 k ι S j))
    have hsum : (∑ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i (artinGaloisDef_50 k ι S j))
        = if j ∈ T then artinGaloisDef_50 k ι S j else 0 := by
      have h_abs_hyp_36 : ∀ i ∈ T, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i (artinGaloisDef_50 k ι S j)
          = if i = j then artinGaloisDef_50 k ι S j else 0 := by
        intro i _
        rw [schemes_curves_eq_lem_1696]
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
      rw [Finset.sum_congr rfl h_abs_hyp_36]
      by_cases hj : j ∈ T
      · rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro i _ hij
          rw [if_neg hij]
        · intro h
          exact absurd hj h
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i ≠ j := by
          rintro rfl
          exact hj hi
        rw [if_neg hij]
    rw [hsum]
    by_cases hjs : j = s
    · subst hjs
      rw [hs, if_pos h_sum_hyp_338, hs, schemes_curves_eq_lem_2056, mul_one]
    · by_cases h_step_hyp_26426 : j ∈ T
      · have h1 : schemesCurvesDef_188 k ι S₁ s (artinGaloisDef_50 k ι S₁ s) = 1 :=
          schemes_curves_eq_lem_2056 k ι S₁ s
        have h2 : schemesCurvesDef_188 k ι S₁ s (artinGaloisDef_50 k ι S₁ j) = 0 :=
          schemes_curves_eq_zero_lem_90 k ι S₁ s j (Ne.symm hjs)
        rw [if_pos h_step_hyp_26426, core_arithmetic_prop_lem_2620 j h_step_hyp_26426 hjs, Derivation.leibniz, h1, h2]
        simp only [smul_eq_mul]
        ring
      · have coeff_ne_zero_of_val_lem : s ≠ j := by
          rintro rfl
          exact h_step_hyp_26426 h_sum_hyp_338
        rw [if_neg h_step_hyp_26426, map_zero, hout j h_step_hyp_26426,
          schemes_curves_eq_zero_lem_90 k ι S₁ s j coeff_ne_zero_of_val_lem, mul_zero]
  exact DFunLike.congr_fun hD f

theorem sum_mem_lem_416
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (h_sum_hyp_338 : s ∈ T) (f : S) :
    artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ f)
      = φ (artinGaloisDef_50 k ι S s * schemesCurvesDef_188 k ι S s f
          + ∑ i ∈ T.erase s, artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i f) := by
  rw [sum_mem_lem_62 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout h_sum_hyp_338 f]
  refine congrArg φ ?_
  exact (Finset.add_sum_erase T (fun i => artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i f) h_sum_hyp_338).symm

theorem schemes_curves_eq_lem_1130
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (hnzd : artinGaloisDef_50 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_mem_hyp_4128 : i ∈ T) (his : i ≠ s)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = artinGaloisDef_50 k ι S₁ s ^ (e + 1) * g) :
    φ (schemesCurvesDef_188 k ι S i f) = artinGaloisDef_50 k ι S₁ s ^ e * schemesCurvesDef_188 k ι S₁ i g := by
  have h1 : schemesCurvesDef_188 k ι S₁ i (φ f)
      = artinGaloisDef_50 k ι S₁ s * φ (schemesCurvesDef_188 k ι S i f) :=
    schemes_curves_eq_lem_2392 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout i h_mem_hyp_4128 his f
  have hy : schemesCurvesDef_188 k ι S₁ i (artinGaloisDef_50 k ι S₁ s) = 0 :=
    schemes_curves_eq_zero_lem_90 k ι S₁ i s his
  have deriv_coeff_nat_deg_le_lem_6 : schemesCurvesDef_188 k ι S₁ i (artinGaloisDef_50 k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hy, smul_zero, smul_zero]
  rw [hfg, Derivation.leibniz, deriv_coeff_nat_deg_le_lem_6, smul_zero, add_zero, smul_eq_mul] at h1
  have key : (φ (schemesCurvesDef_188 k ι S i f)
      - artinGaloisDef_50 k ι S₁ s ^ e * schemesCurvesDef_188 k ι S₁ i g) * artinGaloisDef_50 k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 : φ (schemesCurvesDef_188 k ι S i f)
      - artinGaloisDef_50 k ι S₁ s ^ e * schemesCurvesDef_188 k ι S₁ i g = 0 :=
    (mem_nonZeroDivisors_iff.mp hnzd).2 _ key
  linear_combination h3

theorem schemes_curves_eq_lem_442
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (h_sum_hyp_338 : s ∈ T) (i : ι) (h_mem_hyp_4128 : i ∉ T)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = artinGaloisDef_50 k ι S₁ s ^ (e + 1) * g) :
    φ (schemesCurvesDef_188 k ι S i f) = artinGaloisDef_50 k ι S₁ s ^ (e + 1) * schemesCurvesDef_188 k ι S₁ i g := by
  have his : i ≠ s := fun h => h_mem_hyp_4128 (by rw [h]; exact h_sum_hyp_338)
  have hz : schemesCurvesDef_188 k ι S₁ i (artinGaloisDef_50 k ι S₁ s) = 0 :=
    schemes_curves_eq_zero_lem_90 k ι S₁ i s his
  have deriv_coeff_nat_deg_le_lem_6 : schemesCurvesDef_188 k ι S₁ i (artinGaloisDef_50 k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  rw [← schemes_curves_eq_lem_1680 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout h_sum_hyp_338 i h_mem_hyp_4128 f, hfg,
    Derivation.leibniz, deriv_coeff_nat_deg_le_lem_6, smul_zero, add_zero, smul_eq_mul]

theorem schemes_curves_eq_lem_3676
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (h_sum_hyp_338 : s ∈ T) (hnzd : artinGaloisDef_50 k ι S₁ s ∈ nonZeroDivisors S₁)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = artinGaloisDef_50 k ι S₁ s ^ (e + 1) * g) :
    φ (schemesCurvesDef_188 k ι S s f)
      = artinGaloisDef_50 k ι S₁ s ^ e
        * (artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, artinGaloisDef_50 k ι S₁ i * schemesCurvesDef_188 k ι S₁ i g) := by
  have deriv_coeff_nat_deg_le_lem_6 : schemesCurvesDef_188 k ι S₁ s (artinGaloisDef_50 k ι S₁ s ^ (e + 1))
      = ((e + 1 : ℕ) : S₁) * artinGaloisDef_50 k ι S₁ s ^ e := by
    rw [Derivation.leibniz_pow, schemes_curves_eq_lem_2056, Nat.add_sub_cancel]
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul]
  have h2 : schemesCurvesDef_188 k ι S₁ s (φ f)
      = artinGaloisDef_50 k ι S₁ s ^ (e + 1) * schemesCurvesDef_188 k ι S₁ s g
        + ((e + 1 : ℕ) : S₁) * artinGaloisDef_50 k ι S₁ s ^ e * g := by
    rw [hfg, Derivation.leibniz, deriv_coeff_nat_deg_le_lem_6]
    simp only [smul_eq_mul]
    ring
  have h_eq_hyp_1790 : ∑ i ∈ T.erase s, φ (artinGaloisDef_50 k ι S i * schemesCurvesDef_188 k ι S i f)
      = artinGaloisDef_50 k ι S₁ s ^ (e + 1)
        * ∑ i ∈ T.erase s, artinGaloisDef_50 k ι S₁ i * schemesCurvesDef_188 k ι S₁ i g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h_mem_hyp_4128 : i ∈ T := Finset.mem_of_mem_erase hi
    have his : i ≠ s := Finset.ne_of_mem_erase hi
    rw [map_mul, core_arithmetic_prop_lem_2620 i h_mem_hyp_4128 his,
      schemes_curves_eq_lem_1130 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout hnzd i h_mem_hyp_4128 his f g e hfg]
    ring
  have h1 : artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s (φ f)
      = artinGaloisDef_50 k ι S₁ s * φ (schemesCurvesDef_188 k ι S s f)
        + artinGaloisDef_50 k ι S₁ s ^ (e + 1)
          * ∑ i ∈ T.erase s, artinGaloisDef_50 k ι S₁ i * schemesCurvesDef_188 k ι S₁ i g := by
    rw [sum_mem_lem_416 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout h_sum_hyp_338 f, map_add, map_mul, hs, map_sum, h_eq_hyp_1790]
  rw [h2] at h1
  have h0 : (φ (schemesCurvesDef_188 k ι S s f)
      - artinGaloisDef_50 k ι S₁ s ^ e
        * (artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, artinGaloisDef_50 k ι S₁ i * schemesCurvesDef_188 k ι S₁ i g))
      * artinGaloisDef_50 k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  linear_combination h3

private theorem submodule_mem_lem_10 {R : Type*} [CommRing R] (a : R) (I : Ideal R)
    {g : R} (hg : g ∈ I) : a * g ∈ Ideal.span ({a} : Set R) * I :=
  Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)) hg

private theorem sum_eq_lem_1534 {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {ι : Type*} (t : Finset ι) (c : ι → S) (D : ι → Derivation k S S) (x : S) :
    (∑ i ∈ t, c i • D i) x = ∑ i ∈ t, c i * D i x := by
  refine Finset.cons_induction_on t ?_ ?_
  · simp
  · intro a u ha ih
    rw [Finset.sum_cons, Finset.sum_cons]
    simp [ih]

theorem ideal_prop_lem_92 [Fintype ι]
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (h_sum_hyp_338 : s ∈ T) (hnzd : artinGaloisDef_50 k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (matrix_eq_zero_lem_168 : Ideal.map φ J ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (idealIdealDef_28 k J)
      ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ (m - 1)} * idealIdealDef_28 k J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmem : ∀ x ∈ J, ∃ g ∈ J₁, φ x = artinGaloisDef_50 k ι S₁ s ^ (e + 1) * g := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := Ideal.mem_span_singleton_mul.1 (matrix_eq_zero_lem_168 (Ideal.mem_map_of_mem φ hx))
    exact ⟨g, hg, hgx.symm⟩
  have h_eq_hyp_322 : ∀ x ∈ J, ∀ i : ι,
      φ (schemesCurvesDef_188 k ι S i x) ∈ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ e} * idealIdealDef_28 k J₁ := by
    intro x hx i
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    by_cases h_mem_hyp_4128 : i ∈ T
    · by_cases his : i = s
      · have h_step_hyp_47926 : artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ j ∈ T.erase s, artinGaloisDef_50 k ι S₁ j * schemesCurvesDef_188 k ι S₁ j g
              ∈ idealIdealDef_28 k J₁ := by
          refine sub_mem (add_mem ?_ ?_) ?_
          · exact Ideal.mul_mem_left _ _
              (schemes_curves_mem_of_ideal_lem_52 k J₁ (schemesCurvesDef_188 k ι S₁ s) hg)
          · exact Ideal.mul_mem_left _ _ (schemes_curves_le_of_ideal_lem_54 k J₁ hg)
          · refine sum_mem fun j _ => ?_
            exact Ideal.mul_mem_left _ _
              (schemes_curves_mem_of_ideal_lem_52 k J₁ (schemesCurvesDef_188 k ι S₁ j) hg)
        rw [his, schemes_curves_eq_lem_3676 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout h_sum_hyp_338 hnzd x g e hgx]
        exact submodule_mem_lem_10 _ _ h_step_hyp_47926
      · rw [schemes_curves_eq_lem_1130 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout hnzd i h_mem_hyp_4128 his x g e hgx]
        exact submodule_mem_lem_10 _ _
          (schemes_curves_mem_of_ideal_lem_52 k J₁ (schemesCurvesDef_188 k ι S₁ i) hg)
    · rw [schemes_curves_eq_lem_442 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout h_sum_hyp_338 i h_mem_hyp_4128 x g e hgx,
        pow_succ, mul_assoc]
      exact submodule_mem_lem_10 _ _
        (Ideal.mul_mem_left _ _
          (schemes_curves_mem_of_ideal_lem_52 k J₁ (schemesCurvesDef_188 k ι S₁ i) hg))
  rw [Ideal.map_le_iff_le_comap, schemes_curves_mem_of_ideal_lem_114]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    refine Ideal.mem_comap.mpr ?_
    rw [hgx, pow_succ, mul_assoc]
    exact submodule_mem_lem_10 _ _
      (Ideal.mul_mem_left _ _ (schemes_curves_le_of_ideal_lem_54 k J₁ hg))
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h1 : D x = (∑ i : ι, D (artinGaloisDef_50 k ι S i) • schemesCurvesDef_188 k ι S i) x :=
      congrArg (fun E : Derivation k S S => E x) (schemes_curves_prop_of_sum_lem_6 k ι S D)
    have h_coeff_ne_zero_hyp_14 : D x = ∑ i : ι, D (artinGaloisDef_50 k ι S i) * schemesCurvesDef_188 k ι S i x := by
      rw [h1]
      exact sum_eq_lem_1534 Finset.univ (fun i => D (artinGaloisDef_50 k ι S i))
        (fun i => schemesCurvesDef_188 k ι S i) x
    rw [h_coeff_ne_zero_hyp_14, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (h_eq_hyp_322 x hx i)

theorem schemes_curves_prop_of_ideal_lem_28 [Fintype ι]
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (h_sum_hyp_338 : s ∈ T) (hnzd : artinGaloisDef_50 k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (matrix_eq_zero_lem_168 : Ideal.map φ J ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (idealAbsDef_12 k j J)
      ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ (m - j)} * idealAbsDef_12 k j J₁ := by
  have key : ∀ r : ℕ, r ≤ m → Ideal.map φ (idealAbsDef_12 k r J)
      ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ (m - r)} * idealAbsDef_12 k r J₁ := by
    intro r
    induction r with
    | zero =>
        intro _
        rw [schemes_curves_eq_of_ideal_lem_372 k J, schemes_curves_eq_of_ideal_lem_372 k J₁, Nat.sub_zero]
        exact matrix_eq_zero_lem_168
    | succ r ih =>
        intro hr
        have hrm : r ≤ m := Nat.le_of_succ_le hr
        have h1 : 1 ≤ m - r := by omega
        have core_arithmetic_exists_lem_630 := ideal_prop_lem_92 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout h_sum_hyp_338 hnzd
          (idealAbsDef_12 k r J) (idealAbsDef_12 k r J₁) (m - r) h1 (ih hrm)
        have hmm : m - r - 1 = m - (r + 1) := by omega
        rw [hmm] at core_arithmetic_exists_lem_630
        rw [schemes_curves_eq_of_ideal_lem_148 k r J, schemes_curves_eq_of_ideal_lem_148 k r J₁]
        exact core_arithmetic_exists_lem_630
  exact key j hj

end SchemesCurvesNs228
end SchemesCurvesNs936
