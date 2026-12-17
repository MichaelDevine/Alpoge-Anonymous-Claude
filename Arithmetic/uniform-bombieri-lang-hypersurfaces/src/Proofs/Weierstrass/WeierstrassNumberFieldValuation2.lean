module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationIff
public import Proofs.Weierstrass.WeierstrassNumberFieldPolyMem
public import Proofs.NumberField.NumberFieldPolyMatrix20
public import Proofs.NumberField.NumberFieldPolyMatrixEq10
public import Proofs.NumberField.NumberFieldValuationPolyLe5
import Proofs.Weierstrass.WeierstrassComplexAnalytic2
import Proofs.Weierstrass.WeierstrassComplexNeZero
import Proofs.Submodule.SubmoduleComplexFinset

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section aux_sym_5890

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

private noncomputable def aux_sym_81 (x : K) : IsLocalRing.ResidueField v.valuationSubring :=
  if h : x ∈ v.valuationSubring then IsLocalRing.residue _ ⟨x, h⟩ else 0

private lemma aux_sym_5062 {x : K} (h : x ∈ v.valuationSubring) :
    aux_sym_81 v x = IsLocalRing.residue _ ⟨x, h⟩ := by
  simp only [aux_sym_81, h, ↓reduceDIte]

private lemma aux_eq_lem_14540 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    aux_sym_81 v (x + y) = aux_sym_81 v x + aux_sym_81 v y := by
  rw [aux_sym_5062 v (add_mem hx hy), aux_sym_5062 v hx, aux_sym_5062 v hy, ← map_add]; rfl

private lemma aux_eq_lem_9783 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    aux_sym_81 v (x - y) = aux_sym_81 v x - aux_sym_81 v y := by
  rw [aux_sym_5062 v (sub_mem hx hy), aux_sym_5062 v hx, aux_sym_5062 v hy, ← map_sub]; rfl

private lemma aux_eq_lem_9442 {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    aux_sym_81 v (x * y) = aux_sym_81 v x * aux_sym_81 v y := by
  rw [aux_sym_5062 v (mul_mem hx hy), aux_sym_5062 v hx, aux_sym_5062 v hy, ← map_mul]; rfl

private lemma aux_eq_lem_10707 {x : K} (hx : x ∈ v.valuationSubring) (n : ℕ) :
    aux_sym_81 v (x ^ n) = aux_sym_81 v x ^ n := by
  rw [aux_sym_5062 v (pow_mem hx n), aux_sym_5062 v hx, ← map_pow]; rfl

private lemma aux_lem_27988 : aux_sym_81 v (1 : K) = 1 := by
  rw [aux_sym_5062 v (one_mem _), ← map_one (IsLocalRing.residue v.valuationSubring)]; rfl

private lemma sum_eq_of_finset_lem_13 {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ t ∈ s, f t ∈ v.valuationSubring) : aux_sym_81 v (∑ t ∈ s, f t) = ∑ t ∈ s, aux_sym_81 v (f t) := by
  rw [aux_sym_5062 v (sum_mem hf)]
  have : (⟨∑ t ∈ s, f t, sum_mem hf⟩ : v.valuationSubring) =
      ∑ t ∈ s.attach, ⟨f t, hf t t.2⟩ := Subtype.ext (by simp [Finset.sum_attach s f])
  rw [this, map_sum, ← Finset.sum_attach s (fun t ↦ aux_sym_81 v (f t))]
  exact Finset.sum_congr rfl fun t _ ↦ (aux_sym_5062 v (hf t t.2)).symm

private lemma aux_lem_4833 {x : K} (h : v x = 1) :
    IsUnit (⟨x, (v.mem_valuationSubring_iff x).2 h.le⟩ : v.valuationSubring) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (Units.mkOfMulEqOne _ ⟨x⁻¹, (v.mem_valuationSubring_iff _).2 (by simp [h])⟩
    (Subtype.ext (mul_inv_cancel₀ hx0))).isUnit

private lemma aux_lem_15880 {x : K} (h : v x = 1) : aux_sym_81 v x ≠ 0 := by
  rw [aux_sym_5062 v ((v.mem_valuationSubring_iff x).2 h.le)]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (aux_lem_4833 v h)

private lemma aux_eq_zero_lem_88 {x : K} (h : v x < 1) : aux_sym_81 v x = 0 := by
  rw [aux_sym_5062 v ((v.mem_valuationSubring_iff x).2 h.le)]
  by_contra aux_sym_8036
  obtain ⟨u, hu⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 aux_sym_8036).exists_right_inv
  have h1 : v x * v (u : K) = 1 := by
    simpa using congrArg (fun y : v.valuationSubring ↦ v (y : K)) hu
  have hu1 : v (u : K) ≤ 1 := u.2
  exact absurd h1 ((mul_le_of_le_one_right zero_le hu1).trans_lt h).ne

private lemma aux_eq_lem_7762 {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    aux_sym_81 v (x / y) = aux_sym_81 v x / aux_sym_81 v y := by
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have hxy : x / y ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx
  rw [eq_div_iff (aux_lem_15880 v hy), ← aux_eq_lem_9442 v hxy ((v.mem_valuationSubring_iff y).2 hy.le),
    div_mul_cancel₀ x hy0]

private lemma aux_mem_lem_1883 {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    x / y ∈ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx

private lemma eq_of_finset_lem_367 {ι : Type*} (a c d : ι → K) (s : Finset ι) (x : K)
    (ha : ∀ t ∈ s, a t ∈ v.valuationSubring) (hc : ∀ t ∈ s, c t ∈ v.valuationSubring)
    (hd : ∀ t ∈ s, d t ∈ v.valuationSubring) (hx : x ∈ v.valuationSubring)
    (hxa : ∀ t ∈ s, v (x - a t) = 1) :
    finsetSumDef_123 a c d s x ∈ v.valuationSubring ∧
      aux_sym_81 v (finsetSumDef_123 a c d s x) = finsetSumDef_123 (fun t ↦ aux_sym_81 v (a t)) (fun t ↦ aux_sym_81 v (c t))
        (fun t ↦ aux_sym_81 v (d t)) s (aux_sym_81 v x) := by
  have hT : ∀ t ∈ s, c t / (x - a t) ^ 2 + d t / (x - a t) ∈ v.valuationSubring ∧
      aux_sym_81 v (c t / (x - a t) ^ 2 + d t / (x - a t)) =
        aux_sym_81 v (c t) / (aux_sym_81 v x - aux_sym_81 v (a t)) ^ 2 + aux_sym_81 v (d t) / (aux_sym_81 v x - aux_sym_81 v (a t)) := by
    intro t ht
    have h1 := hxa t ht
    have h2 : v ((x - a t) ^ 2) = 1 := by rw [map_pow, h1, one_pow]
    have m1 := aux_mem_lem_1883 v (hc t ht) h2
    have aux_sym_1112 := aux_mem_lem_1883 v (hd t ht) h1
    refine ⟨add_mem m1 aux_sym_1112, ?_⟩
    rw [aux_eq_lem_14540 v m1 aux_sym_1112, aux_eq_lem_7762 v (hc t ht) h2, aux_eq_lem_7762 v (hd t ht) h1,
      aux_eq_lem_10707 v (sub_mem hx (ha t ht)), aux_eq_lem_9783 v hx (ha t ht)]
  have hS := sum_mem fun t ht ↦ (hT t ht).1
  simp only [finsetSumDef_123]
  refine ⟨add_mem hx hS, ?_⟩
  rw [aux_eq_lem_14540 v hx hS, sum_eq_of_finset_lem_13 v s _ fun t ht ↦ (hT t ht).1]
  exact congrArg _ (Finset.sum_congr rfl fun t ht ↦ (hT t ht).2)

end aux_sym_5890

private noncomputable def toK (K : Subfield ℂ) (w : ℂ) : K := if h : w ∈ K then ⟨w, h⟩ else 0

private lemma complex_eq_of_subfield_lem_4 {K : Subfield ℂ} (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : K) : ℂ) = OfNat.ofNat n := rfl

private lemma eq_of_subfield_complex_lem_8 {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : toK K w = ⟨w, h⟩ := by
  simp [toK, h]

private lemma complex_eq_of_subfield_lem {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : (toK K w : ℂ) = w := by
  simp [toK, h]

private lemma complex_eq_of_subfield_finset_lem {K : Subfield ℂ} (a c d : ℂ → K) (s : Finset ℂ) (x : K) :
    ((finsetSumDef_123 a c d s x : K) : ℂ) = finsetSumDef_123 (fun t ↦ (a t : ℂ)) (fun t ↦ (c t : ℂ))
      (fun t ↦ (d t : ℂ)) s x := by
  simp [finsetSumDef_123]

private lemma eq_of_finset_lem_397 {ι k : Type*} [Field k] {a c d a' c' d' : ι → k} {s : Finset ι} (x : k)
    (h : ∀ t ∈ s, a t = a' t ∧ c t = c' t ∧ d t = d' t) :
    finsetSumDef_123 a c d s x = finsetSumDef_123 a' c' d' s x := by
  simp only [finsetSumDef_123]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨h1, h2, h3⟩ := h t ht
  rw [h1, h2, h3]

private lemma weierstrass_eq_of_complex_lem_24 (M : PeriodPair) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : M.weierstrassP t = M.weierstrassP u := by
  rcases h with h | h
  · have e : M.weierstrassP (u + (t - u)) = M.weierstrassP u := M.weierstrassP_add_coe u ⟨t - u, h⟩
    rwa [add_sub_cancel] at e
  · have e : M.weierstrassP (-u + (t + u)) = M.weierstrassP (-u) :=
      M.weierstrassP_add_coe (-u) ⟨t + u, h⟩
    rwa [show -u + (t + u) = t by ring, M.weierstrassP_neg] at e


private structure AuxNs4701 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (m : ℕ) :
    Prop where
  h2 : v 2 = 1
  h3 : v 3 = 1
  hg₂ : M.g₂ ∈ K
  hg₃ : M.g₃ ∈ K
  hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1
  aux_sym_8314 : v ⟨M.g₃, hg₃⟩ ≤ 1
  hΔ : complexDef_31 M = 1
  hm0 : 0 < m
  hm : v (m : K) = 1
  hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
    M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K

private noncomputable def aux_sym_861 (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  toK K (M.weierstrassP t)

private noncomputable def aux_sym_10198 (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (4 * aux_sym_861 M K t ^ 3 - toK K M.g₂ * aux_sym_861 M K t - toK K M.g₃) / 2

private noncomputable def aux_sym_2382 (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (12 * aux_sym_861 M K t ^ 2 - toK K M.g₂) / 4

section Torsion

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ}

private lemma weierstrass_complex_eq_lem_3 (H : AuxNs4701 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : (aux_sym_861 M K t : ℂ) = M.weierstrassP t :=
  complex_eq_of_subfield_lem (H.hK t htm ht).1

private lemma aux_sym_5812 (H : AuxNs4701 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : aux_sym_861 M K t ∈ v.valuationSubring :=
  le_of_weierstrass_valuation_lem M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.aux_sym_8314 H.hm H.hK
    (a := ⟨t, htm⟩) ht

private lemma eq_of_complex_lem_75 (H : AuxNs4701 M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice)
    (h₁ : t - u ∉ M.lattice) (h₂ : t + u ∉ M.lattice) : v (aux_sym_861 M K t - aux_sym_861 M K u) = 1 :=
  eq_of_weierstrass_valuation_lem_2 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.aux_sym_8314 H.hΔ H.hm H.hK
    (a := ⟨t, htm⟩) (b := ⟨u, hum⟩) ht hu h₁ h₂

private lemma aux_sym_3860 (M : PeriodPair) (K : Subfield ℂ) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : aux_sym_861 M K t = aux_sym_861 M K u := by
  simp only [aux_sym_861, weierstrass_eq_of_complex_lem_24 M h]

private lemma iff_of_complex_lem_30 (H : AuxNs4701 M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice) :
    aux_sym_81 v (aux_sym_861 M K t) = aux_sym_81 v (aux_sym_861 M K u) ↔ t - u ∈ M.lattice ∨ t + u ∈ M.lattice := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [aux_sym_3860 M K h]⟩
  by_contra hn
  push Not at hn
  apply aux_lem_15880 v (eq_of_complex_lem_75 H htm ht hum hu hn.1 hn.2)
  rw [aux_eq_lem_9783 v (aux_sym_5812 H htm ht) (aux_sym_5812 H hum hu), h, sub_self]

private lemma aux_mem_lem_1907 (H : AuxNs4701 M K v m) : toK K M.g₂ ∈ v.valuationSubring := by
  rw [eq_of_subfield_complex_lem_8 H.hg₂]; exact H.hv₂

private lemma aux_mem_lem_2027 (H : AuxNs4701 M K v m) : toK K M.g₃ ∈ v.valuationSubring := by
  rw [eq_of_subfield_complex_lem_8 H.hg₃]; exact H.aux_sym_8314

private lemma aux_eq_lem_8567 (H : AuxNs4701 M K v m) : v (4 : K) = 1 := by
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, H.h2, one_mul]

private lemma aux_sym_1775 (H : AuxNs4701 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : aux_sym_10198 M K t ∈ v.valuationSubring := by
  have hx := aux_sym_5812 H htm ht
  refine aux_mem_lem_1883 v (sub_mem (sub_mem (mul_mem (ofNat_mem _ 4) (pow_mem hx 3))
    (mul_mem (aux_mem_lem_1907 H) hx)) (aux_mem_lem_2027 H)) H.h2

private lemma aux_sym_10802 (H : AuxNs4701 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : aux_sym_2382 M K t ∈ v.valuationSubring := by
  have hx := aux_sym_5812 H htm ht
  exact aux_mem_lem_1883 v (sub_mem (mul_mem (ofNat_mem _ 12) (pow_mem hx 2)) (aux_mem_lem_1907 H))
    (aux_eq_lem_8567 H)

private lemma ne_zero_of_complex_lem_43 (H : AuxNs4701 M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : aux_sym_81 v (aux_sym_10198 M K t) ≠ 0 ∨ aux_sym_81 v (aux_sym_2382 M K t) ≠ 0 := by
  by_cases h2t : 2 * t ∈ M.lattice
  · right
    apply aux_lem_15880 v
    have h := eq_of_weierstrass_valuation_lem_3 M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.aux_sym_8314 H.hΔ H.hK
      (a := ⟨t, htm⟩) ht h2t
    rw [aux_sym_2382, map_div₀, aux_eq_lem_8567 H, div_one, eq_of_subfield_complex_lem_8 H.hg₂]
    exact h
  · left
    apply aux_lem_15880 v
    have hY := eq_of_weierstrass_valuation_lem M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.aux_sym_8314 H.hΔ H.hm
      H.hK (a := ⟨t, htm⟩) ht h2t
    have h_step_43800 : (subfieldComplexDef_14 M K m ⟨t, htm⟩ : ℂ) = M.derivWeierstrassP t := by
      simp [subfieldComplexDef_14, (H.hK t htm ht).2]
    have hnum : 4 * aux_sym_861 M K t ^ 3 - toK K M.g₂ * aux_sym_861 M K t - toK K M.g₃ =
        subfieldComplexDef_14 M K m ⟨t, htm⟩ ^ 2 := by
      apply Subtype.ext
      push_cast
      rw [h_step_43800, weierstrass_complex_eq_lem_3 H htm ht, complex_eq_of_subfield_lem H.hg₂, complex_eq_of_subfield_lem H.hg₃, M.derivWeierstrassP_sq t ht]
      rfl
    rw [aux_sym_10198, map_div₀, H.h2, div_one, hnum, map_pow, hY, one_pow]

end Torsion

section h_step_29476

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ} {Λ : PeriodPair}
  {s : Finset ℂ}

private lemma aux_sym_1784 (hs : complexFinsetDef_9 M Λ s) (hms : s.card + 1 ∣ m) {t : ℂ}
    (ht : t ∈ s) : (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := by
  refine ⟨?_, (hs.2.1 t ht).2⟩
  obtain ⟨q, hq⟩ := hms
  have h := M.lattice.smul_mem (q : ℤ) (aux_lem_14747 M Λ s hs t (hs.2.1 t ht).1)
  rw [zsmul_eq_mul] at h
  convert h using 1
  rw [hq]
  push_cast
  ring

private noncomputable def subfieldComplexFinsetDef_3 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₂ + ∑ t ∈ s, (60 * aux_sym_861 M K t ^ 2 - 5 * toK K M.g₂)

private noncomputable def subfieldComplexFinsetDef_2 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₃ + ∑ t ∈ s, (140 * aux_sym_861 M K t ^ 3 - 21 * toK K M.g₂ * aux_sym_861 M K t - 14 * toK K M.g₃)

private lemma complex_eq_of_card_lem_2 (H : AuxNs4701 M K v m) (hs : complexFinsetDef_9 M Λ s) (hms : s.card + 1 ∣ m) :
    (subfieldComplexFinsetDef_3 M K s : ℂ) = Λ.g₂ := by
  rw [weierstrass_sum_eq_lem hs, subfieldComplexFinsetDef_3]
  push_cast
  rw [complex_eq_of_subfield_lem H.hg₂]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := aux_sym_1784 hs hms ht
  rw [weierstrass_complex_eq_lem_3 H htm ht']
  rfl

private lemma complex_eq_of_card_lem (H : AuxNs4701 M K v m) (hs : complexFinsetDef_9 M Λ s)
    (hms : s.card + 1 ∣ m) : (subfieldComplexFinsetDef_2 M K s : ℂ) = Λ.g₃ := by
  rw [weierstrass_sum_eq_lem_2 hs, subfieldComplexFinsetDef_2]
  push_cast
  rw [complex_eq_of_subfield_lem H.hg₃]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := aux_sym_1784 hs hms ht
  rw [weierstrass_complex_eq_lem_3 H htm ht', complex_eq_of_subfield_lem H.hg₂]
  rfl

private lemma mem_of_card_lem_9 (H : AuxNs4701 M K v m) (hs : complexFinsetDef_9 M Λ s) (hms : s.card + 1 ∣ m) :
    subfieldComplexFinsetDef_3 M K s ∈ v.valuationSubring := by
  refine add_mem (aux_mem_lem_1907 H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := aux_sym_1784 hs hms ht
  exact sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (aux_sym_5812 H htm ht') 2))
    (mul_mem (ofNat_mem _ 5) (aux_mem_lem_1907 H))

private lemma mem_of_card_lem_5 (H : AuxNs4701 M K v m) (hs : complexFinsetDef_9 M Λ s)
    (hms : s.card + 1 ∣ m) : subfieldComplexFinsetDef_2 M K s ∈ v.valuationSubring := by
  refine add_mem (aux_mem_lem_2027 H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := aux_sym_1784 hs hms ht
  have hx := aux_sym_5812 H htm ht'
  exact sub_mem (sub_mem (mul_mem (ofNat_mem _ 140) (pow_mem hx 3))
    (mul_mem (mul_mem (ofNat_mem _ 21) (aux_mem_lem_1907 H)) hx)) (mul_mem (ofNat_mem _ 14) (aux_mem_lem_2027 H))

private noncomputable def subfieldComplexFinsetDef (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) (z : ℂ) : K :=
  finsetSumDef_123 (aux_sym_861 M K) (aux_sym_10198 M K) (aux_sym_2382 M K) s (aux_sym_861 M K z)

private lemma aux_sym_6482 (H : AuxNs4701 M K v m) (hs : complexFinsetDef_9 M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (h_step_9658 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) {t : ℂ}
    (ht : t ∈ s) : v (aux_sym_861 M K z - aux_sym_861 M K t) = 1 := by
  obtain ⟨htm, ht'⟩ := aux_sym_1784 hs hms ht
  have h_step_11641 := (hs.2.1 t ht).1
  exact eq_of_complex_lem_75 H h_step_9658 (fun h ↦ hz (hs.1 h)) htm ht'
    (fun h ↦ hz (by simpa using add_mem (hs.1 h) h_step_11641))
    (fun h ↦ hz (by simpa using sub_mem (hs.1 h) h_step_11641))

private lemma weierstrass_complex_eq_of_card_lem (H : AuxNs4701 M K v m) (hs : complexFinsetDef_9 M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (h_step_9658 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    (subfieldComplexFinsetDef M K s z : ℂ) = Λ.weierstrassP z := by
  have h_step_52167 : z ∉ M.lattice := fun h ↦ hz (hs.1 h)
  have aux_sym_8036 : ∀ t ∈ s, M.weierstrassP z ≠ M.weierstrassP t := fun t ht h ↦ by
    have aux_sym_6589 := aux_sym_6482 H hs hms h_step_9658 hz ht
    rw [show aux_sym_861 M K z = aux_sym_861 M K t by simp only [aux_sym_861, h], sub_self, map_zero] at aux_sym_6589
    exact zero_ne_one aux_sym_6589
  rw [weierstrass_eq_of_complex_lem_19 hs h_step_52167 aux_sym_8036, subfieldComplexFinsetDef, complex_eq_of_subfield_finset_lem, weierstrass_complex_eq_lem_3 H h_step_9658 h_step_52167]
  refine eq_of_finset_lem_397 _ fun t ht ↦ ?_
  obtain ⟨htm, ht'⟩ := aux_sym_1784 hs hms ht
  refine ⟨weierstrass_complex_eq_lem_3 H htm ht', ?_, ?_⟩
  · rw [aux_sym_10198]
    push_cast
    rw [weierstrass_complex_eq_lem_3 H htm ht', complex_eq_of_subfield_lem H.hg₂, complex_eq_of_subfield_lem H.hg₃]
    rfl
  · rw [aux_sym_2382]
    push_cast
    rw [weierstrass_complex_eq_lem_3 H htm ht', complex_eq_of_subfield_lem H.hg₂]
    rfl

private lemma mem_of_complex_card_lem (H : AuxNs4701 M K v m) (hs : complexFinsetDef_9 M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (h_step_9658 : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    subfieldComplexFinsetDef M K s z ∈ v.valuationSubring ∧ aux_sym_81 v (subfieldComplexFinsetDef M K s z) =
      finsetSumDef_123 (fun t ↦ aux_sym_81 v (aux_sym_861 M K t)) (fun t ↦ aux_sym_81 v (aux_sym_10198 M K t)) (fun t ↦ aux_sym_81 v (aux_sym_2382 M K t)) s
        (aux_sym_81 v (aux_sym_861 M K z)) :=
  eq_of_finset_lem_367 v _ _ _ s _
    (fun _ ht ↦ aux_sym_5812 H (aux_sym_1784 hs hms ht).1 (aux_sym_1784 hs hms ht).2)
    (fun _ ht ↦ aux_sym_1775 H (aux_sym_1784 hs hms ht).1 (aux_sym_1784 hs hms ht).2)
    (fun _ ht ↦ aux_sym_10802 H (aux_sym_1784 hs hms ht).1 (aux_sym_1784 hs hms ht).2)
    (aux_sym_5812 H h_step_9658 fun h ↦ hz (hs.1 h)) fun _ ht ↦ aux_sym_6482 H hs hms h_step_9658 hz ht

end h_step_29476

private lemma eval_ne_zero_of_finset_lem {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) {x : k}
    (hx : ∀ t ∈ s, x ≠ a t) : (polyFinsetProdDef_15 a s).eval x ≠ 0 ∧
      finsetSumDef_123 a c d s x = (polyFinsetSumDef_9 a c d s).eval x / (polyFinsetProdDef_15 a s).eval x := by
  have hD : (polyFinsetProdDef_15 a s).eval x ≠ 0 := by
    simp only [polyFinsetProdDef_15, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun t ht ↦ pow_ne_zero _ (sub_ne_zero.2 (hx t ht))
  exact ⟨hD, by rw [eval_eq_of_finset_lem a c d s hx, mul_div_cancel_left₀ _ hD]⟩

private lemma weierstrass_complex_le_of_valuation_lem {K : Subfield ℂ} (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (h3 : v 3 = 1) {G₂ G₃ : K} (hG₂ : v G₂ ≤ 1) (h_step_32713 : v G₃ ≤ 1) (hD : G₂ ^ 3 - 27 * G₃ ^ 2 ≠ 0) :
    ∃ (k₀ : Fin 3) (e : ℕ) (C : K → K → K), 0 < e ∧ e ≤ 3 ∧ 1 ≤ v (C G₂ G₃) ∧
      ∀ (Λ : PeriodPair) (g₂ g₃ w : K) (z : ℂ), (g₂ : ℂ) = Λ.g₂ → (g₃ : ℂ) = Λ.g₃ →
        (w : ℂ) = Λ.weierstrassP z → weierstrassComplexDef_19 k₀ Λ z = ((C g₂ g₃ * w ^ e : K) : ℂ) := by
  rcases aux_sym_955 v h2 h3 hG₂ h_step_32713 hD with h | h
  · refine ⟨1, 2, fun g₂ g₃ ↦ (12 * g₂) ^ 2 / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      by norm_num, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [weierstrassComplexDef_19]
    push_cast [complex_eq_of_subfield_lem_4]
    rw [hg₂, hg₃, hw]
    ring
  · refine ⟨2, 3, fun g₂ g₃ ↦ 216 * g₃ / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      le_rfl, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [weierstrassComplexDef_19]
    push_cast [complex_eq_of_subfield_lem_4]
    rw [hg₂, hg₃, hw]
    ring

private lemma card_le_of_submodule_complex_lem {β : Type*} [DecidableEq β] {Z : Finset ℂ}
    {L : Submodule ℤ ℂ} (f : ℂ → β) (h_step_38057 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ L → z = z')
    (hf : ∀ z ∈ Z, ∀ z' ∈ Z, f z = f z' → z - z' ∈ L ∨ z + z' ∈ L) :
    Z.card ≤ 2 * (Z.image f).card := by
  refine Finset.card_le_mul_card_image Z 2 fun b hb ↦ ?_
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hb
  have hsub : Z.filter (fun x ↦ f x = f z₀) ⊆ {z₀} ∪ Z.filter (fun x ↦ x + z₀ ∈ L) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hf x hx.1 z₀ hz₀ hx.2 with h | h
    · simp [h_step_38057 x hx.1 z₀ hz₀ h]
    · simp [hx.1, h]
  have h1 : (Z.filter (fun x ↦ x + z₀ ∈ L)).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy ↦ by
    rw [Finset.mem_filter] at hx hy
    exact h_step_38057 x hx.1 y hy.1 (by simpa using sub_mem hx.2 hy.2)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ({z₀} : Finset ℂ).card + _ := Finset.card_union_le _ _
    _ ≤ 2 := by rw [Finset.card_singleton]; omega

theorem complex_iff_of_weierstrass_valuation_lem (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (aux_sym_8314 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : complexDef_31 M = 1) {m : ℕ} (hm0 : 0 < m) (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : complexFinsetDef_9 M Λ₁ s₁) (hs₂ : complexFinsetDef_9 M Λ₂ s₂) (hm₁ : s₁.card + 1 ∣ m)
    (hm₂ : s₂.card + 1 ∣ m) (Z : Finset ℂ) (h_step_24546 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice)
    (h_step_36164 : ∀ z ∈ Z, z ∉ Λ₁.lattice) (h_step_20845 : ∀ z ∈ Z, z ∉ Λ₂.lattice)
    (h_step_38057 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z')
    (hZc : 12 * (s₁.card + s₂.card + 1) < Z.card)
    (hcong : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : weierstrassComplexDef_19 k Λ₁ z ∈ K)
      (h₂ : weierstrassComplexDef_19 k Λ₂ z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1) :
    ∃ (k : Type) (_ : Field k) (a c d : ℂ → k) (e : ℕ) (l : k), 0 < e ∧ l ≠ 0 ∧ (2 : k) ≠ 0 ∧
      C l * polyFinsetSumDef_9 a c d s₁ ^ e * polyFinsetProdDef_15 a s₂ ^ e = C l * polyFinsetSumDef_9 a c d s₂ ^ e * polyFinsetProdDef_15 a s₁ ^ e ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice)) ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u) ∧
      (∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) := by
  have H : AuxNs4701 M K v m := ⟨h2, h3, hg₂, hg₃, hv₂, aux_sym_8314, hΔ, hm0, hm, hK⟩
  have h_step_1794 : ∀ z ∈ Z, z ∉ M.lattice := fun z hz h ↦ h_step_36164 z hz (hs₁.1 h)
  have hu : ∀ t ∈ s₁ ∪ s₂, (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := fun t ht ↦ by
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [aux_sym_1784 hs₁ hm₁ ht, aux_sym_1784 hs₂ hm₂ ht]
  have h_step_41229 : subfieldComplexFinsetDef_3 M K s₁ ^ 3 - 27 * subfieldComplexFinsetDef_2 M K s₁ ^ 2 ≠ 0 := fun h ↦ by
    apply (aux_lem_25180 aux_sym_6140 Λ₁).1
    have h' := congrArg (fun x : K ↦ (x : ℂ)) h
    push_cast [complex_eq_of_subfield_lem_4] at h'
    rw [complex_eq_of_card_lem_2 H hs₁ hm₁, complex_eq_of_card_lem H hs₁ hm₁] at h'
    exact h'
  obtain ⟨k₀, e, C, he0, h_step_9279, hC, hW⟩ :=
    weierstrass_complex_le_of_valuation_lem v h2 h3 (mem_of_card_lem_9 H hs₁ hm₁) (mem_of_card_lem_5 H hs₁ hm₁) h_step_41229
  obtain ⟨B, hB₁, hB₂, h_step_45557⟩ : ∃ B : K, v (C (subfieldComplexFinsetDef_3 M K s₁) (subfieldComplexFinsetDef_2 M K s₁)) ≤ v B ∧
      v (C (subfieldComplexFinsetDef_3 M K s₂) (subfieldComplexFinsetDef_2 M K s₂)) ≤ v B ∧
      (B = C (subfieldComplexFinsetDef_3 M K s₁) (subfieldComplexFinsetDef_2 M K s₁) ∨ B = C (subfieldComplexFinsetDef_3 M K s₂) (subfieldComplexFinsetDef_2 M K s₂)) := by
    by_cases h : v (C (subfieldComplexFinsetDef_3 M K s₂) (subfieldComplexFinsetDef_2 M K s₂)) ≤ v (C (subfieldComplexFinsetDef_3 M K s₁) (subfieldComplexFinsetDef_2 M K s₁))
    exacts [⟨_, le_rfl, h, Or.inl rfl⟩, ⟨_, (not_le.1 h).le, le_rfl, Or.inr rfl⟩]
  have hB1 : 1 ≤ v B := hC.trans hB₁
  have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hB1
  have h_step_28211 : v B⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hB1
  have hL : ∀ C' : K, v C' ≤ v B → B⁻¹ * C' ∈ v.valuationSubring := fun C' h ↦ by
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ h zero_le
  have h_step_2030 : ∀ z ∈ Z, aux_sym_81 v (B⁻¹ * C (subfieldComplexFinsetDef_3 M K s₁) (subfieldComplexFinsetDef_2 M K s₁)) *
      (polyFinsetSumDef_9 (fun t ↦ aux_sym_81 v (aux_sym_861 M K t)) (fun t ↦ aux_sym_81 v (aux_sym_10198 M K t)) (fun t ↦ aux_sym_81 v (aux_sym_2382 M K t))
        s₁).eval (aux_sym_81 v (aux_sym_861 M K z)) ^ e *
      (polyFinsetProdDef_15 (fun t ↦ aux_sym_81 v (aux_sym_861 M K t)) s₂).eval (aux_sym_81 v (aux_sym_861 M K z)) ^ e =
      aux_sym_81 v (B⁻¹ * C (subfieldComplexFinsetDef_3 M K s₂) (subfieldComplexFinsetDef_2 M K s₂)) *
      (polyFinsetSumDef_9 (fun t ↦ aux_sym_81 v (aux_sym_861 M K t)) (fun t ↦ aux_sym_81 v (aux_sym_10198 M K t)) (fun t ↦ aux_sym_81 v (aux_sym_2382 M K t))
        s₂).eval (aux_sym_81 v (aux_sym_861 M K z)) ^ e *
      (polyFinsetProdDef_15 (fun t ↦ aux_sym_81 v (aux_sym_861 M K t)) s₁).eval (aux_sym_81 v (aux_sym_861 M K z)) ^ e := by
    intro z hz
    have h_step_9658 := h_step_24546 z hz
    obtain ⟨hR₁, hr₁⟩ := mem_of_complex_card_lem H hs₁ hm₁ h_step_9658 (h_step_36164 z hz)
    obtain ⟨hR₂, hr₂⟩ := mem_of_complex_card_lem H hs₂ hm₂ h_step_9658 (h_step_20845 z hz)
    have hw₁ := hW Λ₁ _ _ _ z (complex_eq_of_card_lem_2 H hs₁ hm₁) (complex_eq_of_card_lem H hs₁ hm₁)
      (weierstrass_complex_eq_of_card_lem H hs₁ hm₁ h_step_9658 (h_step_36164 z hz))
    have hw₂ := hW Λ₂ _ _ _ z (complex_eq_of_card_lem_2 H hs₂ hm₂) (complex_eq_of_card_lem H hs₂ hm₂)
      (weierstrass_complex_eq_of_card_lem H hs₂ hm₂ h_step_9658 (h_step_20845 z hz))
    have hlt := hcong k₀ z hz (hw₁ ▸ SetLike.coe_mem _) (hw₂ ▸ SetLike.coe_mem _)
    have e₁ : ∀ h, (⟨weierstrassComplexDef_19 k₀ Λ₁ z, h⟩ : K) =
        C (subfieldComplexFinsetDef_3 M K s₁) (subfieldComplexFinsetDef_2 M K s₁) * subfieldComplexFinsetDef M K s₁ z ^ e := fun _ ↦ Subtype.ext hw₁
    have e₂ : ∀ h, (⟨weierstrassComplexDef_19 k₀ Λ₂ z, h⟩ : K) =
        C (subfieldComplexFinsetDef_3 M K s₂) (subfieldComplexFinsetDef_2 M K s₂) * subfieldComplexFinsetDef M K s₂ z ^ e := fun _ ↦ Subtype.ext hw₂
    rw [e₁, e₂] at hlt
    have hlt' : v (B⁻¹ * C (subfieldComplexFinsetDef_3 M K s₁) (subfieldComplexFinsetDef_2 M K s₁) * subfieldComplexFinsetDef M K s₁ z ^ e -
        B⁻¹ * C (subfieldComplexFinsetDef_3 M K s₂) (subfieldComplexFinsetDef_2 M K s₂) * subfieldComplexFinsetDef M K s₂ z ^ e) < 1 := by
      rw [mul_assoc B⁻¹, mul_assoc B⁻¹, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left zero_le h_step_28211).trans_lt hlt
    have m₁ := mul_mem (hL _ hB₁) (pow_mem hR₁ e)
    have m₂ := mul_mem (hL _ hB₂) (pow_mem hR₂ e)
    have heq := aux_eq_zero_lem_88 v hlt'
    rw [aux_eq_lem_9783 v m₁ m₂, sub_eq_zero, aux_eq_lem_9442 v (hL _ hB₁) (pow_mem hR₁ e),
      aux_eq_lem_9442 v (hL _ hB₂) (pow_mem hR₂ e), aux_eq_lem_10707 v hR₁, aux_eq_lem_10707 v hR₂, hr₁, hr₂] at heq
    have hx : ∀ {s' : Finset ℂ} {Λ' : PeriodPair}, complexFinsetDef_9 M Λ' s' → s'.card + 1 ∣ m →
        z ∉ Λ'.lattice → ∀ t ∈ s', aux_sym_81 v (aux_sym_861 M K z) ≠ aux_sym_81 v (aux_sym_861 M K t) := by
      intro s' Λ' hs' hm' h_step_26294 t ht h
      obtain ⟨htm, ht'⟩ := aux_sym_1784 hs' hm' ht
      apply aux_lem_15880 v (aux_sym_6482 H hs' hm' h_step_9658 h_step_26294 ht)
      rw [aux_eq_lem_9783 v (aux_sym_5812 H h_step_9658 (h_step_1794 z hz)) (aux_sym_5812 H htm ht'), h, sub_self]
    obtain ⟨h_step_20940, hq₁⟩ := eval_ne_zero_of_finset_lem (fun t ↦ aux_sym_81 v (aux_sym_861 M K t)) (fun t ↦ aux_sym_81 v (aux_sym_10198 M K t))
      (fun t ↦ aux_sym_81 v (aux_sym_2382 M K t)) s₁ (hx hs₁ hm₁ (h_step_36164 z hz))
    obtain ⟨h_step_26162, hq₂⟩ := eval_ne_zero_of_finset_lem (fun t ↦ aux_sym_81 v (aux_sym_861 M K t)) (fun t ↦ aux_sym_81 v (aux_sym_10198 M K t))
      (fun t ↦ aux_sym_81 v (aux_sym_2382 M K t)) s₂ (hx hs₂ hm₂ (h_step_20845 z hz))
    rw [hq₁, hq₂, div_pow, div_pow, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (pow_ne_zero _ h_step_20940) (pow_ne_zero _ h_step_26162)] at heq
    exact heq
  have hcard : Z.card ≤ 2 * (Z.image fun z ↦ aux_sym_81 v (aux_sym_861 M K z)).card :=
    card_le_of_submodule_complex_lem _ h_step_38057 fun z hz z' hz' h ↦
      (iff_of_complex_lem_30 H (h_step_24546 z hz) (h_step_1794 z hz) (h_step_24546 z' hz') (h_step_1794 z' hz')).1 h
  have hSc : e * (2 * s₁.card + 2 * s₂.card + 1) < (Z.image fun z ↦ aux_sym_81 v (aux_sym_861 M K z)).card :=
    (Nat.mul_le_mul_right _ h_step_9279).trans_lt (by omega)
  obtain ⟨hlm, aux_sym_8526⟩ := eq_of_poly_finset_lem (poly_of_finset_lem_2 _ _ _ s₁) (poly_card_eq_of_finset_lem_4 _ _ _ s₁)
    (poly_of_finset_lem _ s₁) (poly_card_eq_of_finset_lem_3 _ s₁) (poly_of_finset_lem_2 _ _ _ s₂)
    (poly_card_eq_of_finset_lem_4 _ _ _ s₂) (poly_of_finset_lem _ s₂) (poly_card_eq_of_finset_lem_3 _ s₂) _ hSc
    fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact h_step_2030 z hz
  have hl : aux_sym_81 v (B⁻¹ * C (subfieldComplexFinsetDef_3 M K s₁) (subfieldComplexFinsetDef_2 M K s₁)) ≠ 0 := by
    rcases h_step_45557 with h | h
    · rw [← h, inv_mul_cancel₀ hB0, aux_lem_27988]; exact one_ne_zero
    · rw [hlm, ← h, inv_mul_cancel₀ hB0, aux_lem_27988]; exact one_ne_zero
  have htwo : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have h := aux_lem_15880 v h2
    rw [aux_sym_5062 v ((v.mem_valuationSubring_iff _).2 h2.le)] at h
    exact (map_ofNat (IsLocalRing.residue v.valuationSubring) 2) ▸ h
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, fun t ↦ aux_sym_81 v (aux_sym_861 M K t),
    fun t ↦ aux_sym_81 v (aux_sym_10198 M K t), fun t ↦ aux_sym_81 v (aux_sym_2382 M K t), e, _, he0, hl, htwo, ?_, ?_, ?_, ?_⟩
  · rw [← hlm] at aux_sym_8526
    exact aux_sym_8526
  · intro t ht u hu'
    exact iff_of_complex_lem_30 H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2
  · intro t ht u hu' h
    have hp := aux_sym_3860 M K ((iff_of_complex_lem_30 H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2).1 h)
    exact ⟨by simp only [aux_sym_10198, hp], by simp only [aux_sym_2382, hp]⟩
  · intro t ht
    exact ne_zero_of_complex_lem_43 H (hu t ht).1 (hu t ht).2

end AuxNs3019.AuxNs273
