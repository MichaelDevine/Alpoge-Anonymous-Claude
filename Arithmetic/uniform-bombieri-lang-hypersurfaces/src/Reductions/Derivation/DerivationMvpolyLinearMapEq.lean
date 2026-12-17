import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Derivation.DerivationMvpolySubmodule

namespace AuxNs6572
namespace AuxNs1605

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem aux_eq_lem_9614
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (i : ι) (h_step_53039 : i ∈ T) (his : i ≠ s) (f : S) :
    derivationDef_29 k ι S₁ i (φ f)
      = aux_sym_271 k ι S₁ s * φ (derivationDef_29 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show algebraMap k S₁ x = φ (algebraMap k S x)
    exact (φ.commutes x).symm
  have aux_sym_2955 : ∀ (a : S) (z : S₁), a • z = φ a * z := fun _ _ => rfl
  let L₁ : S →ₗ[k] S₁ := (derivationDef_29 k ι S₁ i).toLinearMap.comp φ.toLinearMap
  let L₂ : S →ₗ[k] S₁ :=
    (LinearMap.mulLeft k (aux_sym_271 k ι S₁ s)).comp
      (φ.toLinearMap.comp (derivationDef_29 k ι S i).toLinearMap)
  have h₁ : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show derivationDef_29 k ι S₁ i (φ (a * b))
        = a • derivationDef_29 k ι S₁ i (φ b) + b • derivationDef_29 k ι S₁ i (φ a)
    simp only [aux_sym_2955, map_mul, (derivationDef_29 k ι S₁ i).leibniz, smul_eq_mul]
  have h₂ : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show aux_sym_271 k ι S₁ s * φ (derivationDef_29 k ι S i (a * b))
        = a • (aux_sym_271 k ι S₁ s * φ (derivationDef_29 k ι S i b))
          + b • (aux_sym_271 k ι S₁ s * φ (derivationDef_29 k ι S i a))
    simp only [aux_sym_2955, (derivationDef_29 k ι S i).leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hD : Derivation.mk' L₁ h₁ = Derivation.mk' L₂ h₂ := by
    refine eq_of_derivation_mvpoly_lem_13 k ι S S₁ _ _ ?_
    intro j
    show derivationDef_29 k ι S₁ i (φ (aux_sym_271 k ι S j))
        = aux_sym_271 k ι S₁ s * φ (derivationDef_29 k ι S i (aux_sym_271 k ι S j))
    by_cases h_step_23378 : j ∈ T
    · by_cases hjs : j = s
      · subst hjs
        rw [hs]
        simp only [aux_eq_lem_6856, if_neg his, map_zero, mul_zero]
      · rw [aux_sym_7472 j h_step_23378 hjs, (derivationDef_29 k ι S₁ i).leibniz]
        simp only [smul_eq_mul, aux_eq_lem_6856, if_neg his, mul_zero, zero_add]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
    · rw [hout j h_step_23378]
      have hij : i ≠ j := by rintro rfl; exact h_step_23378 h_step_53039
      simp only [aux_eq_lem_6856, if_neg hij, map_zero, mul_zero]
  exact DFunLike.congr_fun hD f

theorem aux_eq_lem_6802
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (h_step_53037 : s ∈ T) (i : ι) (h_step_53039 : i ∉ T) (f : S) :
    derivationDef_29 k ι S₁ i (φ f) = φ (derivationDef_29 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have halg : ∀ x : S, algebraMap S S₁ x = φ x := fun x => rfl
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun x => by rw [halg]; exact (φ.commutes x).symm
  have aux_sym_2955 : ∀ (a : S) (x : S₁), a • x = φ a * x := by
    intro a x
    rw [Algebra.smul_def, halg]
  have his : i ≠ s := fun h => h_step_53039 (by rw [h]; exact h_step_53037)
  have h₁ : ∀ a b : S,
      ((derivationDef_29 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) (a * b)
        = a • ((derivationDef_29 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) b
          + b • ((derivationDef_29 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) a := by
    intro a b
    show derivationDef_29 k ι S₁ i (φ (a * b))
        = a • derivationDef_29 k ι S₁ i (φ b) + b • derivationDef_29 k ι S₁ i (φ a)
    rw [map_mul, Derivation.leibniz]
    simp only [aux_sym_2955, smul_eq_mul]
  have h₂ : ∀ a b : S,
      ((φ.toLinearMap : S →ₗ[k] S₁).comp (derivationDef_29 k ι S i).toLinearMap) (a * b)
        = a • ((φ.toLinearMap : S →ₗ[k] S₁).comp (derivationDef_29 k ι S i).toLinearMap) b
          + b • ((φ.toLinearMap : S →ₗ[k] S₁).comp (derivationDef_29 k ι S i).toLinearMap) a := by
    intro a b
    show φ (derivationDef_29 k ι S i (a * b))
        = a • φ (derivationDef_29 k ι S i b) + b • φ (derivationDef_29 k ι S i a)
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, aux_sym_2955]
  have key :
      Derivation.mk' ((derivationDef_29 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) h₁
        = Derivation.mk' ((φ.toLinearMap : S →ₗ[k] S₁).comp
            (derivationDef_29 k ι S i).toLinearMap) h₂ := by
    refine eq_of_derivation_mvpoly_lem_13 k ι S S₁ _ _ ?_
    intro j
    show derivationDef_29 k ι S₁ i (φ (aux_sym_271 k ι S j)) = φ (derivationDef_29 k ι S i (aux_sym_271 k ι S j))
    by_cases hj : j ∈ T
    · by_cases hjs : j = s
      · rw [hjs, hs, aux_eq_zero_lem_1106 k ι S₁ i s his,
          aux_eq_zero_lem_1106 k ι S i s his, map_zero]
      · have hij : i ≠ j := fun h => h_step_53039 (by rw [h]; exact hj)
        rw [aux_sym_7472 j hj hjs, Derivation.leibniz, aux_eq_zero_lem_1106 k ι S₁ i s his,
          aux_eq_zero_lem_1106 k ι S₁ i j hij, aux_eq_zero_lem_1106 k ι S i j hij,
          smul_zero, smul_zero, add_zero, map_zero]
    · rw [hout j hj, aux_eq_lem_6856, aux_eq_lem_6856]
      split_ifs with h
      · exact (map_one φ).symm
      · exact (map_zero φ).symm
  exact DFunLike.congr_fun key f

theorem sum_eq_lem_26
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (h_step_53037 : s ∈ T) (f : S) :
    aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ f)
      = φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have aux_sym_2955 : ∀ (a : S) (z : S₁), a • z = φ a * z := fun a z => Algebra.smul_def a z
  have aux_sym_7569 : ∀ x y : S,
      (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i (x + y))
        = (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i x)
          + (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i y) := by
    intro x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, mul_add]
  have aux_sym_3411 : ∀ (c : k) (x : S),
      (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i (c • x))
        = c • (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i x) := by
    intro c x
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, mul_smul_comm]
  have h_step_18243 : ∀ a b : S,
      (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i (a * b))
        = a * (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i b)
          + b * (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i a) := by
    intro a b
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  let L₁ : S →ₗ[k] S₁ :=
    { toFun := fun x => aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ x)
      map_add' := by
        intro x y
        show aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ (x + y))
          = aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ x)
            + aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ y)
        rw [map_add, map_add, mul_add]
      map_smul' := by
        intro c x
        show aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ (c • x))
          = c • (aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ x))
        rw [map_smul, Derivation.map_smul, mul_smul_comm] }
  let L₂ : S →ₗ[k] S₁ :=
    { toFun := fun x => φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i x)
      map_add' := by
        intro x y
        show φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i (x + y))
          = φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i x)
            + φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i y)
        rw [aux_sym_7569, map_add]
      map_smul' := by
        intro c x
        show φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i (c • x))
          = c • φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i x)
        rw [aux_sym_3411, map_smul] }
  have h_step_16905 : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ (a * b))
      = a • (aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ b))
        + b • (aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ a))
    rw [map_mul, Derivation.leibniz, aux_sym_2955 a, aux_sym_2955 b]
    simp only [smul_eq_mul]
    ring
  have h_step_5928 : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i (a * b))
      = a • φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i b)
        + b • φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i a)
    rw [h_step_18243, map_add, map_mul, map_mul, aux_sym_2955 a, aux_sym_2955 b]
  have hD : Derivation.mk' L₁ h_step_16905 = Derivation.mk' L₂ h_step_5928 := by
    refine eq_of_derivation_mvpoly_lem_13 k ι S S₁ _ _ fun j => ?_
    show aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ (aux_sym_271 k ι S j))
      = φ (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i (aux_sym_271 k ι S j))
    have hsum : (∑ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i (aux_sym_271 k ι S j))
        = if j ∈ T then aux_sym_271 k ι S j else 0 := by
      have h_step_12338 : ∀ i ∈ T, aux_sym_271 k ι S i * derivationDef_29 k ι S i (aux_sym_271 k ι S j)
          = if i = j then aux_sym_271 k ι S j else 0 := by
        intro i _
        rw [aux_eq_lem_6856]
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
      rw [Finset.sum_congr rfl h_step_12338]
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
      rw [hs, if_pos h_step_53037, hs, aux_eq_lem_8308, mul_one]
    · by_cases h_step_23378 : j ∈ T
      · have h1 : derivationDef_29 k ι S₁ s (aux_sym_271 k ι S₁ s) = 1 :=
          aux_eq_lem_8308 k ι S₁ s
        have h2 : derivationDef_29 k ι S₁ s (aux_sym_271 k ι S₁ j) = 0 :=
          aux_eq_zero_lem_1106 k ι S₁ s j (Ne.symm hjs)
        rw [if_pos h_step_23378, aux_sym_7472 j h_step_23378 hjs, Derivation.leibniz, h1, h2]
        simp only [smul_eq_mul]
        ring
      · have aux_sym_8036 : s ≠ j := by
          rintro rfl
          exact h_step_23378 h_step_53037
        rw [if_neg h_step_23378, map_zero, hout j h_step_23378,
          aux_eq_zero_lem_1106 k ι S₁ s j aux_sym_8036, mul_zero]
  exact DFunLike.congr_fun hD f

theorem sum_eq_lem_165
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (h_step_53037 : s ∈ T) (f : S) :
    aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ f)
      = φ (aux_sym_271 k ι S s * derivationDef_29 k ι S s f
          + ∑ i ∈ T.erase s, aux_sym_271 k ι S i * derivationDef_29 k ι S i f) := by
  rw [sum_eq_lem_26 k ι S S₁ φ T s aux_sym_7472 hs hout h_step_53037 f]
  refine congrArg φ ?_
  exact (Finset.add_sum_erase T (fun i => aux_sym_271 k ι S i * derivationDef_29 k ι S i f) h_step_53037).symm

theorem aux_eq_lem_4744
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (hnzd : aux_sym_271 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_step_53039 : i ∈ T) (his : i ≠ s)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = aux_sym_271 k ι S₁ s ^ (e + 1) * g) :
    φ (derivationDef_29 k ι S i f) = aux_sym_271 k ι S₁ s ^ e * derivationDef_29 k ι S₁ i g := by
  have h1 : derivationDef_29 k ι S₁ i (φ f)
      = aux_sym_271 k ι S₁ s * φ (derivationDef_29 k ι S i f) :=
    aux_eq_lem_9614 k ι S S₁ φ T s aux_sym_7472 hs hout i h_step_53039 his f
  have hy : derivationDef_29 k ι S₁ i (aux_sym_271 k ι S₁ s) = 0 :=
    aux_eq_zero_lem_1106 k ι S₁ i s his
  have aux_sym_5406 : derivationDef_29 k ι S₁ i (aux_sym_271 k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hy, smul_zero, smul_zero]
  rw [hfg, Derivation.leibniz, aux_sym_5406, smul_zero, add_zero, smul_eq_mul] at h1
  have key : (φ (derivationDef_29 k ι S i f)
      - aux_sym_271 k ι S₁ s ^ e * derivationDef_29 k ι S₁ i g) * aux_sym_271 k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 : φ (derivationDef_29 k ι S i f)
      - aux_sym_271 k ι S₁ s ^ e * derivationDef_29 k ι S₁ i g = 0 :=
    (mem_nonZeroDivisors_iff.mp hnzd).2 _ key
  linear_combination h3

theorem aux_eq_lem_1968
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (h_step_53037 : s ∈ T) (i : ι) (h_step_53039 : i ∉ T)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = aux_sym_271 k ι S₁ s ^ (e + 1) * g) :
    φ (derivationDef_29 k ι S i f) = aux_sym_271 k ι S₁ s ^ (e + 1) * derivationDef_29 k ι S₁ i g := by
  have his : i ≠ s := fun h => h_step_53039 (by rw [h]; exact h_step_53037)
  have hz : derivationDef_29 k ι S₁ i (aux_sym_271 k ι S₁ s) = 0 :=
    aux_eq_zero_lem_1106 k ι S₁ i s his
  have aux_sym_5406 : derivationDef_29 k ι S₁ i (aux_sym_271 k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  rw [← aux_eq_lem_6802 k ι S S₁ φ T s aux_sym_7472 hs hout h_step_53037 i h_step_53039 f, hfg,
    Derivation.leibniz, aux_sym_5406, smul_zero, add_zero, smul_eq_mul]

theorem sum_eq_lem_832
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (h_step_53037 : s ∈ T) (hnzd : aux_sym_271 k ι S₁ s ∈ nonZeroDivisors S₁)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = aux_sym_271 k ι S₁ s ^ (e + 1) * g) :
    φ (derivationDef_29 k ι S s f)
      = aux_sym_271 k ι S₁ s ^ e
        * (aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, aux_sym_271 k ι S₁ i * derivationDef_29 k ι S₁ i g) := by
  have aux_sym_5406 : derivationDef_29 k ι S₁ s (aux_sym_271 k ι S₁ s ^ (e + 1))
      = ((e + 1 : ℕ) : S₁) * aux_sym_271 k ι S₁ s ^ e := by
    rw [Derivation.leibniz_pow, aux_eq_lem_8308, Nat.add_sub_cancel]
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul]
  have h2 : derivationDef_29 k ι S₁ s (φ f)
      = aux_sym_271 k ι S₁ s ^ (e + 1) * derivationDef_29 k ι S₁ s g
        + ((e + 1 : ℕ) : S₁) * aux_sym_271 k ι S₁ s ^ e * g := by
    rw [hfg, Derivation.leibniz, aux_sym_5406]
    simp only [smul_eq_mul]
    ring
  have h_step_10244 : ∑ i ∈ T.erase s, φ (aux_sym_271 k ι S i * derivationDef_29 k ι S i f)
      = aux_sym_271 k ι S₁ s ^ (e + 1)
        * ∑ i ∈ T.erase s, aux_sym_271 k ι S₁ i * derivationDef_29 k ι S₁ i g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h_step_53039 : i ∈ T := Finset.mem_of_mem_erase hi
    have his : i ≠ s := Finset.ne_of_mem_erase hi
    rw [map_mul, aux_sym_7472 i h_step_53039 his,
      aux_eq_lem_4744 k ι S S₁ φ T s aux_sym_7472 hs hout hnzd i h_step_53039 his f g e hfg]
    ring
  have h1 : aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s (φ f)
      = aux_sym_271 k ι S₁ s * φ (derivationDef_29 k ι S s f)
        + aux_sym_271 k ι S₁ s ^ (e + 1)
          * ∑ i ∈ T.erase s, aux_sym_271 k ι S₁ i * derivationDef_29 k ι S₁ i g := by
    rw [sum_eq_lem_165 k ι S S₁ φ T s aux_sym_7472 hs hout h_step_53037 f, map_add, map_mul, hs, map_sum, h_step_10244]
  rw [h2] at h1
  have h0 : (φ (derivationDef_29 k ι S s f)
      - aux_sym_271 k ι S₁ s ^ e
        * (aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, aux_sym_271 k ι S₁ i * derivationDef_29 k ι S₁ i g))
      * aux_sym_271 k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  linear_combination h3

private theorem aux_mem_lem_53 {R : Type*} [CommRing R] (a : R) (I : Ideal R)
    {g : R} (hg : g ∈ I) : a * g ∈ Ideal.span ({a} : Set R) * I :=
  Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)) hg

private theorem sum_eq_of_derivation_lem_17 {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {ι : Type*} (t : Finset ι) (c : ι → S) (D : ι → Derivation k S S) (x : S) :
    (∑ i ∈ t, c i • D i) x = ∑ i ∈ t, c i * D i x := by
  refine Finset.cons_induction_on t ?_ ?_
  · simp
  · intro a u ha ih
    rw [Finset.sum_cons, Finset.sum_cons]
    simp [ih]

theorem ideal_le_lem_47 [Fintype ι]
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (h_step_53037 : s ∈ T) (hnzd : aux_sym_271 k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (aux_sym_5952 : Ideal.map φ J ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (idealDef_67 k J)
      ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ (m - 1)} * idealDef_67 k J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmem : ∀ x ∈ J, ∃ g ∈ J₁, φ x = aux_sym_271 k ι S₁ s ^ (e + 1) * g := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := Ideal.mem_span_singleton_mul.1 (aux_sym_5952 (Ideal.mem_map_of_mem φ hx))
    exact ⟨g, hg, hgx.symm⟩
  have h_step_2030 : ∀ x ∈ J, ∀ i : ι,
      φ (derivationDef_29 k ι S i x) ∈ Ideal.span {aux_sym_271 k ι S₁ s ^ e} * idealDef_67 k J₁ := by
    intro x hx i
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    by_cases h_step_53039 : i ∈ T
    · by_cases his : i = s
      · have h_step_42392 : aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ j ∈ T.erase s, aux_sym_271 k ι S₁ j * derivationDef_29 k ι S₁ j g
              ∈ idealDef_67 k J₁ := by
          refine sub_mem (add_mem ?_ ?_) ?_
          · exact Ideal.mul_mem_left _ _
              (mem_of_derivation_ideal_lem_9 k J₁ (derivationDef_29 k ι S₁ s) hg)
          · exact Ideal.mul_mem_left _ _ (le_of_ideal_lem_43 k J₁ hg)
          · refine sum_mem fun j _ => ?_
            exact Ideal.mul_mem_left _ _
              (mem_of_derivation_ideal_lem_9 k J₁ (derivationDef_29 k ι S₁ j) hg)
        rw [his, sum_eq_lem_832 k ι S S₁ φ T s aux_sym_7472 hs hout h_step_53037 hnzd x g e hgx]
        exact aux_mem_lem_53 _ _ h_step_42392
      · rw [aux_eq_lem_4744 k ι S S₁ φ T s aux_sym_7472 hs hout hnzd i h_step_53039 his x g e hgx]
        exact aux_mem_lem_53 _ _
          (mem_of_derivation_ideal_lem_9 k J₁ (derivationDef_29 k ι S₁ i) hg)
    · rw [aux_eq_lem_1968 k ι S S₁ φ T s aux_sym_7472 hs hout h_step_53037 i h_step_53039 x g e hgx,
        pow_succ, mul_assoc]
      exact aux_mem_lem_53 _ _
        (Ideal.mul_mem_left _ _
          (mem_of_derivation_ideal_lem_9 k J₁ (derivationDef_29 k ι S₁ i) hg))
  rw [Ideal.map_le_iff_le_comap, derivation_iff_of_ideal_lem]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    refine Ideal.mem_comap.mpr ?_
    rw [hgx, pow_succ, mul_assoc]
    exact aux_mem_lem_53 _ _
      (Ideal.mul_mem_left _ _ (le_of_ideal_lem_43 k J₁ hg))
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h1 : D x = (∑ i : ι, D (aux_sym_271 k ι S i) • derivationDef_29 k ι S i) x :=
      congrArg (fun E : Derivation k S S => E x) (sum_eq_of_derivation_lem_4 k ι S D)
    have h_step_14152 : D x = ∑ i : ι, D (aux_sym_271 k ι S i) * derivationDef_29 k ι S i x := by
      rw [h1]
      exact sum_eq_of_derivation_lem_17 Finset.univ (fun i => D (aux_sym_271 k ι S i))
        (fun i => derivationDef_29 k ι S i) x
    rw [h_step_14152, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (h_step_2030 x hx i)

theorem ideal_le_lem_3 [Fintype ι]
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (h_step_53037 : s ∈ T) (hnzd : aux_sym_271 k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (aux_sym_5952 : Ideal.map φ J ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (idealDef_43 k j J)
      ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ (m - j)} * idealDef_43 k j J₁ := by
  have key : ∀ r : ℕ, r ≤ m → Ideal.map φ (idealDef_43 k r J)
      ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ (m - r)} * idealDef_43 k r J₁ := by
    intro r
    induction r with
    | zero =>
        intro _
        rw [eq_of_ideal_lem_76 k J, eq_of_ideal_lem_76 k J₁, Nat.sub_zero]
        exact aux_sym_5952
    | succ r ih =>
        intro hr
        have hrm : r ≤ m := Nat.le_of_succ_le hr
        have h1 : 1 ≤ m - r := by omega
        have aux_sym_5024 := ideal_le_lem_47 k ι S S₁ φ T s aux_sym_7472 hs hout h_step_53037 hnzd
          (idealDef_43 k r J) (idealDef_43 k r J₁) (m - r) h1 (ih hrm)
        have hmm : m - r - 1 = m - (r + 1) := by omega
        rw [hmm] at aux_sym_5024
        rw [eq_of_ideal_lem_29 k r J, eq_of_ideal_lem_29 k r J₁]
        exact aux_sym_5024
  exact key j hj

end AuxNs1605
end AuxNs6572
