module
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsIff
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsExistsPart2
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62CardNatDeg
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticLePart2
import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq
import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart43
import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart9

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section CoreArithmeticNs2216

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

private noncomputable def tensor_liouville_le_lem_2 (x : K) : IsLocalRing.ResidueField v.valuationSubring :=
  if h : x ∈ v.valuationSubring then IsLocalRing.residue _ ⟨x, h⟩ else 0

private lemma polynomial_rings_mem_lem_294 {x : K} (h : x ∈ v.valuationSubring) :
    tensor_liouville_le_lem_2 v x = IsLocalRing.residue _ ⟨x, h⟩ := by
  simp only [tensor_liouville_le_lem_2, h, ↓reduceDIte]

private lemma polynomial_rings_mem_lem_566 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    tensor_liouville_le_lem_2 v (x + y) = tensor_liouville_le_lem_2 v x + tensor_liouville_le_lem_2 v y := by
  rw [polynomial_rings_mem_lem_294 v (add_mem hx hy), polynomial_rings_mem_lem_294 v hx, polynomial_rings_mem_lem_294 v hy, ← map_add]; rfl

private lemma abelian_heights_eq_of_val_lem_10 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    tensor_liouville_le_lem_2 v (x - y) = tensor_liouville_le_lem_2 v x - tensor_liouville_le_lem_2 v y := by
  rw [polynomial_rings_mem_lem_294 v (sub_mem hx hy), polynomial_rings_mem_lem_294 v hx, polynomial_rings_mem_lem_294 v hy, ← map_sub]; rfl

private lemma polynomial_rings_eq_lem_4188 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    tensor_liouville_le_lem_2 v (x * y) = tensor_liouville_le_lem_2 v x * tensor_liouville_le_lem_2 v y := by
  rw [polynomial_rings_mem_lem_294 v (mul_mem hx hy), polynomial_rings_mem_lem_294 v hx, polynomial_rings_mem_lem_294 v hy, ← map_mul]; rfl

private lemma coeff_eq_lem_654 {x : K} (hx : x ∈ v.valuationSubring) (n : ℕ) :
    tensor_liouville_le_lem_2 v (x ^ n) = tensor_liouville_le_lem_2 v x ^ n := by
  rw [polynomial_rings_mem_lem_294 v (pow_mem hx n), polynomial_rings_mem_lem_294 v hx, ← map_pow]; rfl

private lemma surj_eq_lem_66 : tensor_liouville_le_lem_2 v (1 : K) = 1 := by
  rw [polynomial_rings_mem_lem_294 v (one_mem _), ← map_one (IsLocalRing.residue v.valuationSubring)]; rfl

private lemma sum_mem_lem_152 {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ t ∈ s, f t ∈ v.valuationSubring) : tensor_liouville_le_lem_2 v (∑ t ∈ s, f t) = ∑ t ∈ s, tensor_liouville_le_lem_2 v (f t) := by
  rw [polynomial_rings_mem_lem_294 v (sum_mem hf)]
  have : (⟨∑ t ∈ s, f t, sum_mem hf⟩ : v.valuationSubring) =
      ∑ t ∈ s.attach, ⟨f t, hf t t.2⟩ := Subtype.ext (by simp [Finset.sum_attach s f])
  rw [this, map_sum, ← Finset.sum_attach s (fun t ↦ tensor_liouville_le_lem_2 v (f t))]
  exact Finset.sum_congr rfl fun t _ ↦ (polynomial_rings_mem_lem_294 v (hf t t.2)).symm

private lemma val_prop_lem {x : K} (h : v x = 1) :
    IsUnit (⟨x, (v.mem_valuationSubring_iff x).2 h.le⟩ : v.valuationSubring) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (Units.mkOfMulEqOne _ ⟨x⁻¹, (v.mem_valuationSubring_iff _).2 (by simp [h])⟩
    (Subtype.ext (mul_inv_cancel₀ hx0))).isUnit

private lemma polynomial_rings_ne_zero_of_prime_lem_8 {x : K} (h : v x = 1) : tensor_liouville_le_lem_2 v x ≠ 0 := by
  rw [polynomial_rings_mem_lem_294 v ((v.mem_valuationSubring_iff x).2 h.le)]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (val_prop_lem v h)

private lemma core_arithmetic_eq_zero_lem_50 {x : K} (h : v x < 1) : tensor_liouville_le_lem_2 v x = 0 := by
  rw [polynomial_rings_mem_lem_294 v ((v.mem_valuationSubring_iff x).2 h.le)]
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨u, hu⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 coeff_ne_zero_of_val_lem).exists_right_inv
  have h1 : v x * v (u : K) = 1 := by
    simpa using congrArg (fun y : v.valuationSubring ↦ v (y : K)) hu
  have hu1 : v (u : K) ≤ 1 := u.2
  exact absurd h1 ((mul_le_of_le_one_right zero_le hu1).trans_lt h).ne

private lemma abelian_heights_eq_of_val_lem_6 {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    tensor_liouville_le_lem_2 v (x / y) = tensor_liouville_le_lem_2 v x / tensor_liouville_le_lem_2 v y := by
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have hxy : x / y ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx
  rw [eq_div_iff (polynomial_rings_ne_zero_of_prime_lem_8 v hy), ← polynomial_rings_eq_lem_4188 v hxy ((v.mem_valuationSubring_iff y).2 hy.le),
    div_mul_cancel₀ x hy0]

private lemma val_mem_lem_54 {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    x / y ∈ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx

private lemma val_mem_lem_72 {ι : Type*} (a c d : ι → K) (s : Finset ι) (x : K)
    (ha : ∀ t ∈ s, a t ∈ v.valuationSubring) (hc : ∀ t ∈ s, c t ∈ v.valuationSubring)
    (hd : ∀ t ∈ s, d t ∈ v.valuationSubring) (hx : x ∈ v.valuationSubring)
    (hxa : ∀ t ∈ s, v (x - a t) = 1) :
    sumDef_532 a c d s x ∈ v.valuationSubring ∧
      tensor_liouville_le_lem_2 v (sumDef_532 a c d s x) = sumDef_532 (fun t ↦ tensor_liouville_le_lem_2 v (a t)) (fun t ↦ tensor_liouville_le_lem_2 v (c t))
        (fun t ↦ tensor_liouville_le_lem_2 v (d t)) s (tensor_liouville_le_lem_2 v x) := by
  have hT : ∀ t ∈ s, c t / (x - a t) ^ 2 + d t / (x - a t) ∈ v.valuationSubring ∧
      tensor_liouville_le_lem_2 v (c t / (x - a t) ^ 2 + d t / (x - a t)) =
        tensor_liouville_le_lem_2 v (c t) / (tensor_liouville_le_lem_2 v x - tensor_liouville_le_lem_2 v (a t)) ^ 2 + tensor_liouville_le_lem_2 v (d t) / (tensor_liouville_le_lem_2 v x - tensor_liouville_le_lem_2 v (a t)) := by
    intro t ht
    have h1 := hxa t ht
    have h2 : v ((x - a t) ^ 2) = 1 := by rw [map_pow, h1, one_pow]
    have m1 := val_mem_lem_54 v (hc t ht) h2
    have log_sum_prod_exists_lem := val_mem_lem_54 v (hd t ht) h1
    refine ⟨add_mem m1 log_sum_prod_exists_lem, ?_⟩
    rw [polynomial_rings_mem_lem_566 v m1 log_sum_prod_exists_lem, abelian_heights_eq_of_val_lem_6 v (hc t ht) h2, abelian_heights_eq_of_val_lem_6 v (hd t ht) h1,
      coeff_eq_lem_654 v (sub_mem hx (ha t ht)), abelian_heights_eq_of_val_lem_10 v hx (ha t ht)]
  have hS := sum_mem fun t ht ↦ (hT t ht).1
  simp only [sumDef_532]
  refine ⟨add_mem hx hS, ?_⟩
  rw [polynomial_rings_mem_lem_566 v hx hS, sum_mem_lem_152 v s _ fun t ht ↦ (hT t ht).1]
  exact congrArg _ (Finset.sum_congr rfl fun t ht ↦ (hT t ht).2)

end CoreArithmeticNs2216

private noncomputable def toK (K : Subfield ℂ) (w : ℂ) : K := if h : w ∈ K then ⟨w, h⟩ else 0

private lemma abelian_heights_eq_lem_3040 {K : Subfield ℂ} (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : K) : ℂ) = OfNat.ofNat n := rfl

private lemma abelian_heights_mem_lem_136 {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : toK K w = ⟨w, h⟩ := by
  simp [toK, h]

private lemma abelian_heights_eq_lem_260 {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : (toK K w : ℂ) = w := by
  simp [toK, h]

private lemma abelian_heights_eq_lem_2550 {K : Subfield ℂ} (a c d : ℂ → K) (s : Finset ℂ) (x : K) :
    ((sumDef_532 a c d s x : K) : ℂ) = sumDef_532 (fun t ↦ (a t : ℂ)) (fun t ↦ (c t : ℂ))
      (fun t ↦ (d t : ℂ)) s x := by
  simp [sumDef_532]

private lemma abelian_heights_eq_lem_2832 {ι k : Type*} [Field k] {a c d a' c' d' : ι → k} {s : Finset ι} (x : k)
    (h : ∀ t ∈ s, a t = a' t ∧ c t = c' t ∧ d t = d' t) :
    sumDef_532 a c d s x = sumDef_532 a' c' d' s x := by
  simp only [sumDef_532]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨h1, h2, h3⟩ := h t ht
  rw [h1, h2, h3]

private lemma abelian_heights_eq_lem_2382 (M : PeriodPair) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : M.weierstrassP t = M.weierstrassP u := by
  rcases h with h | h
  · have e : M.weierstrassP (u + (t - u)) = M.weierstrassP u := M.weierstrassP_add_coe u ⟨t - u, h⟩
    rwa [add_sub_cancel] at e
  · have e : M.weierstrassP (-u + (t + u)) = M.weierstrassP (-u) :=
      M.weierstrassP_add_coe (-u) ⟨t + u, h⟩
    rwa [show -u + (t + u) = t by ring, M.weierstrassP_neg] at e


private structure WittSubspaceNs820 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (m : ℕ) :
    Prop where
  h2 : v 2 = 1
  h3 : v 3 = 1
  hg₂ : M.g₂ ∈ K
  hg₃ : M.g₃ ∈ K
  hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1
  val_fld_5076 : v ⟨M.g₃, hg₃⟩ ≤ 1
  hΔ : abelianHeightsDef_48 M = 1
  hm0 : 0 < m
  hm : v (m : K) = 1
  hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
    M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K

private noncomputable def mvpolyPolyIdealDef_20 (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  toK K (M.weierstrassP t)

private noncomputable def abelianHeightsDef_792 (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (4 * mvpolyPolyIdealDef_20 M K t ^ 3 - toK K M.g₂ * mvpolyPolyIdealDef_20 M K t - toK K M.g₃) / 2

private noncomputable def coeffDef_22 (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (12 * mvpolyPolyIdealDef_20 M K t ^ 2 - toK K M.g₂) / 4

section Torsion

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ}

private lemma abelian_heights_eq_lem_1598 (H : WittSubspaceNs820 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : (mvpolyPolyIdealDef_20 M K t : ℂ) = M.weierstrassP t :=
  abelian_heights_eq_lem_260 (H.hK t htm ht).1

private lemma val_mem_lem_36 (H : WittSubspaceNs820 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : mvpolyPolyIdealDef_20 M K t ∈ v.valuationSubring :=
  abelian_heights_le_of_deriv_lem M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.val_fld_5076 H.hm H.hK
    (a := ⟨t, htm⟩) ht

private lemma abelian_heights_eq_lem_198 (H : WittSubspaceNs820 M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice)
    (h₁ : t - u ∉ M.lattice) (h₂ : t + u ∉ M.lattice) : v (mvpolyPolyIdealDef_20 M K t - mvpolyPolyIdealDef_20 M K u) = 1 :=
  abelian_heights_prop_of_deriv_lem_8 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.val_fld_5076 H.hΔ H.hm H.hK
    (a := ⟨t, htm⟩) (b := ⟨u, hum⟩) ht hu h₁ h₂

private lemma abelian_heights_eq_lem_1116 (M : PeriodPair) (K : Subfield ℂ) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : mvpolyPolyIdealDef_20 M K t = mvpolyPolyIdealDef_20 M K u := by
  simp only [mvpolyPolyIdealDef_20, abelian_heights_eq_lem_2382 M h]

private lemma abelian_heights_iff_lem_50 (H : WittSubspaceNs820 M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice) :
    tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K t) = tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K u) ↔ t - u ∈ M.lattice ∨ t + u ∈ M.lattice := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [abelian_heights_eq_lem_1116 M K h]⟩
  by_contra hn
  push Not at hn
  apply polynomial_rings_ne_zero_of_prime_lem_8 v (abelian_heights_eq_lem_198 H htm ht hum hu hn.1 hn.2)
  rw [abelian_heights_eq_of_val_lem_10 v (val_mem_lem_36 H htm ht) (val_mem_lem_36 H hum hu), h, sub_self]

private lemma val_mem_lem_56 (H : WittSubspaceNs820 M K v m) : toK K M.g₂ ∈ v.valuationSubring := by
  rw [abelian_heights_mem_lem_136 H.hg₂]; exact H.hv₂

private lemma val_mem_lem_62 (H : WittSubspaceNs820 M K v m) : toK K M.g₃ ∈ v.valuationSubring := by
  rw [abelian_heights_mem_lem_136 H.hg₃]; exact H.val_fld_5076

private lemma val_mem_lem_38 (H : WittSubspaceNs820 M K v m) : v (4 : K) = 1 := by
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, H.h2, one_mul]

private lemma val_mem_lem_10 (H : WittSubspaceNs820 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : abelianHeightsDef_792 M K t ∈ v.valuationSubring := by
  have hx := val_mem_lem_36 H htm ht
  refine val_mem_lem_54 v (sub_mem (sub_mem (mul_mem (ofNat_mem _ 4) (pow_mem hx 3))
    (mul_mem (val_mem_lem_56 H) hx)) (val_mem_lem_62 H)) H.h2

private lemma val_mem_lem_92 (H : WittSubspaceNs820 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : coeffDef_22 M K t ∈ v.valuationSubring := by
  have hx := val_mem_lem_36 H htm ht
  exact val_mem_lem_54 v (sub_mem (mul_mem (ofNat_mem _ 12) (pow_mem hx 2)) (val_mem_lem_56 H))
    (val_mem_lem_38 H)

private lemma abelian_heights_ne_zero_lem_168 (H : WittSubspaceNs820 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : tensor_liouville_le_lem_2 v (abelianHeightsDef_792 M K t) ≠ 0 ∨ tensor_liouville_le_lem_2 v (coeffDef_22 M K t) ≠ 0 := by
  by_cases h2t : 2 * t ∈ M.lattice
  · right
    apply polynomial_rings_ne_zero_of_prime_lem_8 v
    have h := abelian_heights_eq_of_deriv_lem_16 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.val_fld_5076 H.hΔ H.hK
      (a := ⟨t, htm⟩) ht h2t
    rw [coeffDef_22, map_div₀, val_mem_lem_38 H, div_one, abelian_heights_mem_lem_136 H.hg₂]
    exact h
  · left
    apply polynomial_rings_ne_zero_of_prime_lem_8 v
    have hY := abelian_heights_eq_of_deriv_lem_8 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.val_fld_5076 H.hΔ H.hm
      H.hK (a := ⟨t, htm⟩) ht h2t
    have h_exists_hyp_348 : (derivDef_124 M K m ⟨t, htm⟩ : ℂ) = M.derivWeierstrassP t := by
      simp [derivDef_124, (H.hK t htm ht).2]
    have hnum : 4 * mvpolyPolyIdealDef_20 M K t ^ 3 - toK K M.g₂ * mvpolyPolyIdealDef_20 M K t - toK K M.g₃ =
        derivDef_124 M K m ⟨t, htm⟩ ^ 2 := by
      apply Subtype.ext
      push_cast
      rw [h_exists_hyp_348, abelian_heights_eq_lem_1598 H htm ht, abelian_heights_eq_lem_260 H.hg₂, abelian_heights_eq_lem_260 H.hg₃, M.derivWeierstrassP_sq t ht]
      rfl
    rw [abelianHeightsDef_792, map_div₀, H.h2, div_one, hnum, map_pow, hY, one_pow]

end Torsion

section h_step_hyp_33480

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ} {Λ : PeriodPair}
  {s : Finset ℂ}

private lemma abelian_heights_mem_of_card_lem (hs : IsAbelianHeightsExistsPred136 M Λ s) (hms : s.card + 1 ∣ m) {t : ℂ}
    (ht : t ∈ s) : (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := by
  refine ⟨?_, (hs.2.1 t ht).2⟩
  obtain ⟨q, hq⟩ := hms
  have h := M.lattice.smul_mem (q : ℤ) (matrix_linear_eq_lem_6234 M Λ s hs t (hs.2.1 t ht).1)
  rw [zsmul_eq_mul] at h
  convert h using 1
  rw [hq]
  push_cast
  ring

private noncomputable def sumDef_438 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₂ + ∑ t ∈ s, (60 * mvpolyPolyIdealDef_20 M K t ^ 2 - 5 * toK K M.g₂)

private noncomputable def cardSumDef_2 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₃ + ∑ t ∈ s, (140 * mvpolyPolyIdealDef_20 M K t ^ 3 - 21 * toK K M.g₂ * mvpolyPolyIdealDef_20 M K t - 14 * toK K M.g₃)

private lemma abelian_heights_eq_of_card_lem_8 (H : WittSubspaceNs820 M K v m) (hs : IsAbelianHeightsExistsPred136 M Λ s) (hms : s.card + 1 ∣ m) :
    (sumDef_438 M K s : ℂ) = Λ.g₂ := by
  rw [sum_mem_lem_284 hs, sumDef_438]
  push_cast
  rw [abelian_heights_eq_lem_260 H.hg₂]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := abelian_heights_mem_of_card_lem hs hms ht
  rw [abelian_heights_eq_lem_1598 H htm ht']
  rfl

private lemma abelian_heights_eq_of_card_lem_4 (H : WittSubspaceNs820 M K v m) (hs : IsAbelianHeightsExistsPred136 M Λ s)
    (hms : s.card + 1 ∣ m) : (cardSumDef_2 M K s : ℂ) = Λ.g₃ := by
  rw [sum_mem_lem_354 hs, cardSumDef_2]
  push_cast
  rw [abelian_heights_eq_lem_260 H.hg₃]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := abelian_heights_mem_of_card_lem hs hms ht
  rw [abelian_heights_eq_lem_1598 H htm ht', abelian_heights_eq_lem_260 H.hg₂]
  rfl

private lemma val_mem_of_card_lem_4 (H : WittSubspaceNs820 M K v m) (hs : IsAbelianHeightsExistsPred136 M Λ s) (hms : s.card + 1 ∣ m) :
    sumDef_438 M K s ∈ v.valuationSubring := by
  refine add_mem (val_mem_lem_56 H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := abelian_heights_mem_of_card_lem hs hms ht
  exact sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (val_mem_lem_36 H htm ht') 2))
    (mul_mem (ofNat_mem _ 5) (val_mem_lem_56 H))

private lemma val_mem_of_card_lem_2 (H : WittSubspaceNs820 M K v m) (hs : IsAbelianHeightsExistsPred136 M Λ s)
    (hms : s.card + 1 ∣ m) : cardSumDef_2 M K s ∈ v.valuationSubring := by
  refine add_mem (val_mem_lem_62 H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := abelian_heights_mem_of_card_lem hs hms ht
  have hx := val_mem_lem_36 H htm ht'
  exact sub_mem (sub_mem (mul_mem (ofNat_mem _ 140) (pow_mem hx 3))
    (mul_mem (mul_mem (ofNat_mem _ 21) (val_mem_lem_56 H)) hx)) (mul_mem (ofNat_mem _ 14) (val_mem_lem_62 H))

private noncomputable def cardDef_16 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) (z : ℂ) : K :=
  sumDef_532 (mvpolyPolyIdealDef_20 M K) (abelianHeightsDef_792 M K) (coeffDef_22 M K) s (mvpolyPolyIdealDef_20 M K z)

private lemma abelian_heights_eq_of_card_lem_6 (H : WittSubspaceNs820 M K v m) (hs : IsAbelianHeightsExistsPred136 M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (h_norm_sum_le_hyp_2 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) {t : ℂ}
    (ht : t ∈ s) : v (mvpolyPolyIdealDef_20 M K z - mvpolyPolyIdealDef_20 M K t) = 1 := by
  obtain ⟨htm, ht'⟩ := abelian_heights_mem_of_card_lem hs hms ht
  have h_step_hyp_13198 := (hs.2.1 t ht).1
  exact abelian_heights_eq_lem_198 H h_norm_sum_le_hyp_2 (fun h ↦ hz (hs.1 h)) htm ht'
    (fun h ↦ hz (by simpa using add_mem (hs.1 h) h_step_hyp_13198))
    (fun h ↦ hz (by simpa using sub_mem (hs.1 h) h_step_hyp_13198))

private lemma abelian_heights_eq_of_card_lem (H : WittSubspaceNs820 M K v m) (hs : IsAbelianHeightsExistsPred136 M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (h_norm_sum_le_hyp_2 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    (cardDef_16 M K s z : ℂ) = Λ.weierstrassP z := by
  have h_step_hyp_58938 : z ∉ M.lattice := fun h ↦ hz (hs.1 h)
  have coeff_ne_zero_of_val_lem : ∀ t ∈ s, M.weierstrassP z ≠ M.weierstrassP t := fun t ht h ↦ by
    have core_arithmetic_eq_lem_15176 := abelian_heights_eq_of_card_lem_6 H hs hms h_norm_sum_le_hyp_2 hz ht
    rw [show mvpolyPolyIdealDef_20 M K z = mvpolyPolyIdealDef_20 M K t by simp only [mvpolyPolyIdealDef_20, h], sub_self, map_zero] at core_arithmetic_eq_lem_15176
    exact zero_ne_one core_arithmetic_eq_lem_15176
  rw [abelian_heights_eq_lem_1594 hs h_step_hyp_58938 coeff_ne_zero_of_val_lem, cardDef_16, abelian_heights_eq_lem_2550, abelian_heights_eq_lem_1598 H h_norm_sum_le_hyp_2 h_step_hyp_58938]
  refine abelian_heights_eq_lem_2832 _ fun t ht ↦ ?_
  obtain ⟨htm, ht'⟩ := abelian_heights_mem_of_card_lem hs hms ht
  refine ⟨abelian_heights_eq_lem_1598 H htm ht', ?_, ?_⟩
  · rw [abelianHeightsDef_792]
    push_cast
    rw [abelian_heights_eq_lem_1598 H htm ht', abelian_heights_eq_lem_260 H.hg₂, abelian_heights_eq_lem_260 H.hg₃]
    rfl
  · rw [coeffDef_22]
    push_cast
    rw [abelian_heights_eq_lem_1598 H htm ht', abelian_heights_eq_lem_260 H.hg₂]
    rfl

private lemma val_mem_of_card_lem (H : WittSubspaceNs820 M K v m) (hs : IsAbelianHeightsExistsPred136 M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (h_norm_sum_le_hyp_2 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    cardDef_16 M K s z ∈ v.valuationSubring ∧ tensor_liouville_le_lem_2 v (cardDef_16 M K s z) =
      sumDef_532 (fun t ↦ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K t)) (fun t ↦ tensor_liouville_le_lem_2 v (abelianHeightsDef_792 M K t)) (fun t ↦ tensor_liouville_le_lem_2 v (coeffDef_22 M K t)) s
        (tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K z)) :=
  val_mem_lem_72 v _ _ _ s _
    (fun _ ht ↦ val_mem_lem_36 H (abelian_heights_mem_of_card_lem hs hms ht).1 (abelian_heights_mem_of_card_lem hs hms ht).2)
    (fun _ ht ↦ val_mem_lem_10 H (abelian_heights_mem_of_card_lem hs hms ht).1 (abelian_heights_mem_of_card_lem hs hms ht).2)
    (fun _ ht ↦ val_mem_lem_92 H (abelian_heights_mem_of_card_lem hs hms ht).1 (abelian_heights_mem_of_card_lem hs hms ht).2)
    (val_mem_lem_36 H h_norm_sum_le_hyp_2 fun h ↦ hz (hs.1 h)) fun _ ht ↦ abelian_heights_eq_of_card_lem_6 H hs hms h_norm_sum_le_hyp_2 hz ht

end h_step_hyp_33480

private lemma abelian_heights_ne_zero_lem_40 {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) {x : k}
    (hx : ∀ t ∈ s, x ≠ a t) : (prodDef_124 a s).eval x ≠ 0 ∧
      sumDef_532 a c d s x = (sumProdDef_10 a c d s).eval x / (prodDef_124 a s).eval x := by
  have hD : (prodDef_124 a s).eval x ≠ 0 := by
    simp only [prodDef_124, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun t ht ↦ pow_ne_zero _ (sub_ne_zero.2 (hx t ht))
  exact ⟨hD, by rw [combinatorics_graph_eq_lem_486 a c d s hx, mul_div_cancel_left₀ _ hD]⟩

private lemma abelian_heights_exists_lem_50 {K : Subfield ℂ} (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (h3 : v 3 = 1) {G₂ G₃ : K} (hG₂ : v G₂ ≤ 1) (h_le_hyp_9182 : v G₃ ≤ 1) (hD : G₂ ^ 3 - 27 * G₃ ^ 2 ≠ 0) :
    ∃ (k₀ : Fin 3) (e : ℕ) (C : K → K → K), 0 < e ∧ e ≤ 3 ∧ 1 ≤ v (C G₂ G₃) ∧
      ∀ (Λ : PeriodPair) (g₂ g₃ w : K) (z : ℂ), (g₂ : ℂ) = Λ.g₂ → (g₃ : ℂ) = Λ.g₃ →
        (w : ℂ) = Λ.weierstrassP z → absZmodDef_22 k₀ Λ z = ((C g₂ g₃ * w ^ e : K) : ℂ) := by
  rcases core_arithmetic_le_lem_524 v h2 h3 hG₂ h_le_hyp_9182 hD with h | h
  · refine ⟨1, 2, fun g₂ g₃ ↦ (12 * g₂) ^ 2 / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      by norm_num, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [absZmodDef_22]
    push_cast [abelian_heights_eq_lem_3040]
    rw [hg₂, hg₃, hw]
    ring
  · refine ⟨2, 3, fun g₂ g₃ ↦ 216 * g₃ / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      le_rfl, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [absZmodDef_22]
    push_cast [abelian_heights_eq_lem_3040]
    rw [hg₂, hg₃, hw]
    ring

private lemma card_le_of_submodule_lem {β : Type*} [DecidableEq β] {Z : Finset ℂ}
    {L : Submodule ℤ ℂ} (f : ℂ → β) (h_diff_on_diff_hyp_30 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ L → z = z')
    (hf : ∀ z ∈ Z, ∀ z' ∈ Z, f z = f z' → z - z' ∈ L ∨ z + z' ∈ L) :
    Z.card ≤ 2 * (Z.image f).card := by
  refine Finset.card_le_mul_card_image Z 2 fun b hb ↦ ?_
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hb
  have hsub : Z.filter (fun x ↦ f x = f z₀) ⊆ {z₀} ∪ Z.filter (fun x ↦ x + z₀ ∈ L) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hf x hx.1 z₀ hz₀ hx.2 with h | h
    · simp [h_diff_on_diff_hyp_30 x hx.1 z₀ hz₀ h]
    · simp [hx.1, h]
  have h1 : (Z.filter (fun x ↦ x + z₀ ∈ L)).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy ↦ by
    rw [Finset.mem_filter] at hx hy
    exact h_diff_on_diff_hyp_30 x hx.1 y hy.1 (by simpa using sub_mem hx.2 hy.2)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ({z₀} : Finset ℂ).card + _ := Finset.card_union_le _ _
    _ ≤ 2 := by rw [Finset.card_singleton]; omega

theorem abelian_heights_prop_of_deriv_card_lem (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (val_fld_5076 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : abelianHeightsDef_48 M = 1) {m : ℕ} (hm0 : 0 < m) (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : IsAbelianHeightsExistsPred136 M Λ₁ s₁) (hs₂ : IsAbelianHeightsExistsPred136 M Λ₂ s₂) (hm₁ : s₁.card + 1 ∣ m)
    (hm₂ : s₂.card + 1 ∣ m) (Z : Finset ℂ) (h_exists_hyp_214 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice)
    (h_step_hyp_40950 : ∀ z ∈ Z, z ∉ Λ₁.lattice) (h_step_hyp_23534 : ∀ z ∈ Z, z ∉ Λ₂.lattice)
    (h_diff_on_diff_hyp_30 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z')
    (hZc : 12 * (s₁.card + s₂.card + 1) < Z.card)
    (hcong : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : absZmodDef_22 k Λ₁ z ∈ K)
      (h₂ : absZmodDef_22 k Λ₂ z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1) :
    ∃ (k : Type) (_ : Field k) (a c d : ℂ → k) (e : ℕ) (l : k), 0 < e ∧ l ≠ 0 ∧ (2 : k) ≠ 0 ∧
      C l * sumProdDef_10 a c d s₁ ^ e * prodDef_124 a s₂ ^ e = C l * sumProdDef_10 a c d s₂ ^ e * prodDef_124 a s₁ ^ e ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice)) ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u) ∧
      (∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) := by
  have H : WittSubspaceNs820 M K v m := ⟨h2, h3, hg₂, hg₃, hv₂, val_fld_5076, hΔ, hm0, hm, hK⟩
  have h_mem_hyp_158 : ∀ z ∈ Z, z ∉ M.lattice := fun z hz h ↦ h_step_hyp_40950 z hz (hs₁.1 h)
  have hu : ∀ t ∈ s₁ ∪ s₂, (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := fun t ht ↦ by
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [abelian_heights_mem_of_card_lem hs₁ hm₁ ht, abelian_heights_mem_of_card_lem hs₂ hm₂ ht]
  have h_le_hyp_11480 : sumDef_438 M K s₁ ^ 3 - 27 * cardSumDef_2 M K s₁ ^ 2 ≠ 0 := fun h ↦ by
    apply (abelian_heights_eq_lem_2432 deriv_eq_lem_500 Λ₁).1
    have h' := congrArg (fun x : K ↦ (x : ℂ)) h
    push_cast [abelian_heights_eq_lem_3040] at h'
    rw [abelian_heights_eq_of_card_lem_8 H hs₁ hm₁, abelian_heights_eq_of_card_lem_4 H hs₁ hm₁] at h'
    exact h'
  obtain ⟨k₀, e, C, he0, h_eq_hyp_1590, hC, hW⟩ :=
    abelian_heights_exists_lem_50 v h2 h3 (val_mem_of_card_lem_4 H hs₁ hm₁) (val_mem_of_card_lem_2 H hs₁ hm₁) h_le_hyp_11480
  obtain ⟨B, hB₁, hB₂, h_nat_deg_eq_hyp_30⟩ : ∃ B : K, v (C (sumDef_438 M K s₁) (cardSumDef_2 M K s₁)) ≤ v B ∧
      v (C (sumDef_438 M K s₂) (cardSumDef_2 M K s₂)) ≤ v B ∧
      (B = C (sumDef_438 M K s₁) (cardSumDef_2 M K s₁) ∨ B = C (sumDef_438 M K s₂) (cardSumDef_2 M K s₂)) := by
    by_cases h : v (C (sumDef_438 M K s₂) (cardSumDef_2 M K s₂)) ≤ v (C (sumDef_438 M K s₁) (cardSumDef_2 M K s₁))
    exacts [⟨_, le_rfl, h, Or.inl rfl⟩, ⟨_, (not_le.1 h).le, le_rfl, Or.inr rfl⟩]
  have hB1 : 1 ≤ v B := hC.trans hB₁
  have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hB1
  have h_step_hyp_31994 : v B⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hB1
  have hL : ∀ C' : K, v C' ≤ v B → B⁻¹ * C' ∈ v.valuationSubring := fun C' h ↦ by
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ h zero_le
  have h_eq_hyp_322 : ∀ z ∈ Z, tensor_liouville_le_lem_2 v (B⁻¹ * C (sumDef_438 M K s₁) (cardSumDef_2 M K s₁)) *
      (sumProdDef_10 (fun t ↦ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K t)) (fun t ↦ tensor_liouville_le_lem_2 v (abelianHeightsDef_792 M K t)) (fun t ↦ tensor_liouville_le_lem_2 v (coeffDef_22 M K t))
        s₁).eval (tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K z)) ^ e *
      (prodDef_124 (fun t ↦ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K t)) s₂).eval (tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K z)) ^ e =
      tensor_liouville_le_lem_2 v (B⁻¹ * C (sumDef_438 M K s₂) (cardSumDef_2 M K s₂)) *
      (sumProdDef_10 (fun t ↦ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K t)) (fun t ↦ tensor_liouville_le_lem_2 v (abelianHeightsDef_792 M K t)) (fun t ↦ tensor_liouville_le_lem_2 v (coeffDef_22 M K t))
        s₂).eval (tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K z)) ^ e *
      (prodDef_124 (fun t ↦ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K t)) s₁).eval (tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K z)) ^ e := by
    intro z hz
    have h_norm_sum_le_hyp_2 := h_exists_hyp_214 z hz
    obtain ⟨hR₁, hr₁⟩ := val_mem_of_card_lem H hs₁ hm₁ h_norm_sum_le_hyp_2 (h_step_hyp_40950 z hz)
    obtain ⟨hR₂, hr₂⟩ := val_mem_of_card_lem H hs₂ hm₂ h_norm_sum_le_hyp_2 (h_step_hyp_23534 z hz)
    have hw₁ := hW Λ₁ _ _ _ z (abelian_heights_eq_of_card_lem_8 H hs₁ hm₁) (abelian_heights_eq_of_card_lem_4 H hs₁ hm₁)
      (abelian_heights_eq_of_card_lem H hs₁ hm₁ h_norm_sum_le_hyp_2 (h_step_hyp_40950 z hz))
    have hw₂ := hW Λ₂ _ _ _ z (abelian_heights_eq_of_card_lem_8 H hs₂ hm₂) (abelian_heights_eq_of_card_lem_4 H hs₂ hm₂)
      (abelian_heights_eq_of_card_lem H hs₂ hm₂ h_norm_sum_le_hyp_2 (h_step_hyp_23534 z hz))
    have hlt := hcong k₀ z hz (hw₁ ▸ SetLike.coe_mem _) (hw₂ ▸ SetLike.coe_mem _)
    have e₁ : ∀ h, (⟨absZmodDef_22 k₀ Λ₁ z, h⟩ : K) =
        C (sumDef_438 M K s₁) (cardSumDef_2 M K s₁) * cardDef_16 M K s₁ z ^ e := fun _ ↦ Subtype.ext hw₁
    have e₂ : ∀ h, (⟨absZmodDef_22 k₀ Λ₂ z, h⟩ : K) =
        C (sumDef_438 M K s₂) (cardSumDef_2 M K s₂) * cardDef_16 M K s₂ z ^ e := fun _ ↦ Subtype.ext hw₂
    rw [e₁, e₂] at hlt
    have hlt' : v (B⁻¹ * C (sumDef_438 M K s₁) (cardSumDef_2 M K s₁) * cardDef_16 M K s₁ z ^ e -
        B⁻¹ * C (sumDef_438 M K s₂) (cardSumDef_2 M K s₂) * cardDef_16 M K s₂ z ^ e) < 1 := by
      rw [mul_assoc B⁻¹, mul_assoc B⁻¹, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left zero_le h_step_hyp_31994).trans_lt hlt
    have m₁ := mul_mem (hL _ hB₁) (pow_mem hR₁ e)
    have m₂ := mul_mem (hL _ hB₂) (pow_mem hR₂ e)
    have heq := core_arithmetic_eq_zero_lem_50 v hlt'
    rw [abelian_heights_eq_of_val_lem_10 v m₁ m₂, sub_eq_zero, polynomial_rings_eq_lem_4188 v (hL _ hB₁) (pow_mem hR₁ e),
      polynomial_rings_eq_lem_4188 v (hL _ hB₂) (pow_mem hR₂ e), coeff_eq_lem_654 v hR₁, coeff_eq_lem_654 v hR₂, hr₁, hr₂] at heq
    have hx : ∀ {s' : Finset ℂ} {Λ' : PeriodPair}, IsAbelianHeightsExistsPred136 M Λ' s' → s'.card + 1 ∣ m →
        z ∉ Λ'.lattice → ∀ t ∈ s', tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K z) ≠ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K t) := by
      intro s' Λ' hs' hm' h_step_hyp_29758 t ht h
      obtain ⟨htm, ht'⟩ := abelian_heights_mem_of_card_lem hs' hm' ht
      apply polynomial_rings_ne_zero_of_prime_lem_8 v (abelian_heights_eq_of_card_lem_6 H hs' hm' h_norm_sum_le_hyp_2 h_step_hyp_29758 ht)
      rw [abelian_heights_eq_of_val_lem_10 v (val_mem_lem_36 H h_norm_sum_le_hyp_2 (h_mem_hyp_158 z hz)) (val_mem_lem_36 H htm ht'), h, sub_self]
    obtain ⟨h_step_hyp_23638, hq₁⟩ := abelian_heights_ne_zero_lem_40 (fun t ↦ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K t)) (fun t ↦ tensor_liouville_le_lem_2 v (abelianHeightsDef_792 M K t))
      (fun t ↦ tensor_liouville_le_lem_2 v (coeffDef_22 M K t)) s₁ (hx hs₁ hm₁ (h_step_hyp_40950 z hz))
    obtain ⟨h_step_hyp_29610, hq₂⟩ := abelian_heights_ne_zero_lem_40 (fun t ↦ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K t)) (fun t ↦ tensor_liouville_le_lem_2 v (abelianHeightsDef_792 M K t))
      (fun t ↦ tensor_liouville_le_lem_2 v (coeffDef_22 M K t)) s₂ (hx hs₂ hm₂ (h_step_hyp_23534 z hz))
    rw [hq₁, hq₂, div_pow, div_pow, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (pow_ne_zero _ h_step_hyp_23638) (pow_ne_zero _ h_step_hyp_29610)] at heq
    exact heq
  have hcard : Z.card ≤ 2 * (Z.image fun z ↦ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K z)).card :=
    card_le_of_submodule_lem _ h_diff_on_diff_hyp_30 fun z hz z' hz' h ↦
      (abelian_heights_iff_lem_50 H (h_exists_hyp_214 z hz) (h_mem_hyp_158 z hz) (h_exists_hyp_214 z' hz') (h_mem_hyp_158 z' hz')).1 h
  have hSc : e * (2 * s₁.card + 2 * s₂.card + 1) < (Z.image fun z ↦ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K z)).card :=
    (Nat.mul_le_mul_right _ h_eq_hyp_1590).trans_lt (by omega)
  obtain ⟨hlm, coreArithmeticDef_2274⟩ := core_arithmetic_eq_of_card_nat_deg_lem (card_nat_deg_eq_lem_22 _ _ _ s₁) (card_nat_deg_eq_lem_14 _ _ _ s₁)
    (card_nat_deg_eq_lem_10 _ s₁) (card_nat_deg_prod_le_lem_10 _ s₁) (card_nat_deg_eq_lem_22 _ _ _ s₂)
    (card_nat_deg_eq_lem_14 _ _ _ s₂) (card_nat_deg_eq_lem_10 _ s₂) (card_nat_deg_prod_le_lem_10 _ s₂) _ hSc
    fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact h_eq_hyp_322 z hz
  have hl : tensor_liouville_le_lem_2 v (B⁻¹ * C (sumDef_438 M K s₁) (cardSumDef_2 M K s₁)) ≠ 0 := by
    rcases h_nat_deg_eq_hyp_30 with h | h
    · rw [← h, inv_mul_cancel₀ hB0, surj_eq_lem_66]; exact one_ne_zero
    · rw [hlm, ← h, inv_mul_cancel₀ hB0, surj_eq_lem_66]; exact one_ne_zero
  have htwo : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have h := polynomial_rings_ne_zero_of_prime_lem_8 v h2
    rw [polynomial_rings_mem_lem_294 v ((v.mem_valuationSubring_iff _).2 h2.le)] at h
    exact (map_ofNat (IsLocalRing.residue v.valuationSubring) 2) ▸ h
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, fun t ↦ tensor_liouville_le_lem_2 v (mvpolyPolyIdealDef_20 M K t),
    fun t ↦ tensor_liouville_le_lem_2 v (abelianHeightsDef_792 M K t), fun t ↦ tensor_liouville_le_lem_2 v (coeffDef_22 M K t), e, _, he0, hl, htwo, ?_, ?_, ?_, ?_⟩
  · rw [← hlm] at coreArithmeticDef_2274
    exact coreArithmeticDef_2274
  · intro t ht u hu'
    exact abelian_heights_iff_lem_50 H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2
  · intro t ht u hu' h
    have hp := abelian_heights_eq_lem_1116 M K ((abelian_heights_iff_lem_50 H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2).1 h)
    exact ⟨by simp only [abelianHeightsDef_792, hp], by simp only [coeffDef_22, hp]⟩
  · intro t ht
    exact abelian_heights_ne_zero_lem_168 H (hu t ht).1 (hu t ht).2

end Corollaries.ConvexMeasureNs62
