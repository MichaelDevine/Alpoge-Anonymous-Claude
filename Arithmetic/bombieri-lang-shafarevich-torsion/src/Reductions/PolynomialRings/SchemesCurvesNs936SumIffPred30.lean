import Mathlib
import Reductions.MatrixLinear.SchemesCurvesNs936IdealAbsIdeal
import Reductions.MatrixLinear.SchemesCurvesNs936MatrixLinear1458
import Reductions.MatrixLinear.SchemesCurvesNs936MatrixLinear1246

namespace SchemesCurvesNs936

open IsLocalRing

def IsSumIffPred30 (h r : ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset fun _ : Fin h => Finset.range (r + 1)).filter fun β => ∑ i, β i = r

theorem sum_iff_lem_20 {h r : ℕ} (β : Fin h → ℕ) :
    β ∈ IsSumIffPred30 h r ↔ ∑ i, β i = r := by
  simp only [IsSumIffPred30, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun hβ => hβ.2
  · intro hs
    refine ⟨fun i => ?_, hs⟩
    have h1 : β i ≤ r := by
      rw [← hs]
      exact Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

theorem polynomial_rings_ne_zero_lem_200 {R : Type*} [CommRing R] [IsLocalRing R]
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (n : ℕ) :
    ((Nat.factorial n : ℕ) : IsLocalRing.ResidueField R) ≠ 0 := by
  have hu : IsUnit ((Nat.factorial n : ℕ) : R) :=
    hunit _ (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
  have h2 := hu.map (IsLocalRing.residue R)
  rw [map_natCast] at h2
  exact h2.ne_zero

theorem prod_ne_zero_lem_26 {R : Type*} [CommRing R] [IsLocalRing R]
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) {h : ℕ} (β : Fin h → ℕ) :
    (∏ i, ((Nat.factorial (β i) : ℕ) : IsLocalRing.ResidueField R)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact polynomial_rings_ne_zero_lem_200 hunit (β i)

private theorem ideal_sum_mem_lem_2 {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_eq_hyp_594 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (r : ℕ) :
    ∀ f : R, f ∈ IsLocalRing.maximalIdeal R ^ r →
      (∀ β : Fin h → ℕ, (∑ i, β i = r) → matrixLinearDef_1458 D β f ∈ IsLocalRing.maximalIdeal R) →
      f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) := by
  induction r with
  | zero =>
    intro f _ hβ
    have h0 := hβ (fun _ => 0) (by simp)
    rw [matrix_linear_eq_lem_3736] at h0
    simpa using h0
  | succ r ih =>
    intro f hf hβ
    have key : ∀ i, D i f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) := by
      intro i
      refine ih (D i f) ?_ ?_
      · have h1 := sum_mem_of_ideal_lem D (IsLocalRing.maximalIdeal R) (r + 1) hf
          (matrixLinearDef_960 i)
        rw [matrix_linear_eq_lem_12546, sum_ne_lem_18] at h1
        simpa using h1
      · intro β hβ'
        have hsum : ∑ j, (β + matrixLinearDef_960 i) j = r + 1 := by
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib, hβ', sum_ne_lem_18]
        have h2 := hβ (β + matrixLinearDef_960 i) hsum
        rwa [matrix_linear_eq_lem_9040 D h_eq_hyp_594 β i f] at h2
    have hfx : f ∈ Ideal.span (Set.range x) ^ (r + 1) := by rw [hx]; exact hf
    have hdx : ∀ i, D i f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
      intro i; rw [hx]; exact key i
    have hres := ideal_mem_lem_204 k x D hD (hunit (r + 1) (by omega)) hfx hdx
    rw [hx] at hres
    exact hres

theorem polynomial_rings_mem_of_ideal_lem_6 {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_eq_hyp_594 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    (r : ℕ) {f : R} (hf : f ∈ IsLocalRing.maximalIdeal R ^ r) :
    f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) ↔
      ∀ β ∈ IsSumIffPred30 h r, matrixLinearDef_1458 D β f ∈ IsLocalRing.maximalIdeal R := by
  constructor
  · intro matrix_eq_lem_1888 β hβ
    have hβ' : ∑ i, β i = r := (sum_iff_lem_20 β).mp hβ
    have hm := sum_mem_of_ideal_lem D (IsLocalRing.maximalIdeal R) (r + 1) matrix_eq_lem_1888 β
    rw [hβ'] at hm
    have hr1 : r + 1 - r = 1 := by omega
    rw [hr1, pow_one] at hm
    exact hm
  · intro core_arithmetic_eq_lem_7230
    exact ideal_sum_mem_lem_2 x D hx hD h_eq_hyp_594 hunit r f hf
      (fun β hb => core_arithmetic_eq_lem_7230 β ((sum_iff_lem_20 β).mpr hb))

noncomputable def symbol {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
    {h : ℕ} (D : Fin h → Derivation k R R) (r : ℕ) (f : R) :
    MvPolynomial (Fin h) (IsLocalRing.ResidueField R) :=
  ∑ β ∈ IsSumIffPred30 h r,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
      ((∏ i, ((Nat.factorial (β i) : ℕ) : IsLocalRing.ResidueField R))⁻¹ *
        IsLocalRing.residue R (matrixLinearDef_1458 D β f))

theorem polynomial_rings_eq_of_ideal_lem_34 {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ} {f : R}
    (h1 : f ∈ IsLocalRing.maximalIdeal R ^ r)
    (h2 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1)) :
    IsIdealAbsIffPred f = (r : ℕ∞) := by
  have h3 : (r : ℕ∞) ≤ IsIdealAbsIffPred f := (ideal_iff_lem_40 f r).mpr h1
  have h4 : ¬ (((r + 1 : ℕ) : ℕ∞) ≤ IsIdealAbsIffPred f) := fun hc =>
    h2 ((ideal_iff_lem_40 f (r + 1)).mp hc)
  rw [not_le] at h4
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h4)
  rw [← hm] at h3 h4 ⊢
  have hle : r ≤ m := by exact_mod_cast h3
  have hlt : m < r + 1 := by exact_mod_cast h4
  have h_step_hyp_3144 : m = r := by omega
  exact_mod_cast h_step_hyp_3144

private theorem polynomial_rings_eq_of_ideal_lem_10 {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    {I : Ideal R} (h1 : I ≤ IsLocalRing.maximalIdeal R ^ n)
    (h2 : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (n + 1)) : IsIdealAbsIdealIffPred4 I = (n : ℕ∞) := by
  have h3 : (n : ℕ∞) ≤ IsIdealAbsIdealIffPred4 I := (ideal_iff_lem_92 I n).mpr h1
  have h4 : ¬ (((n + 1 : ℕ) : ℕ∞) ≤ IsIdealAbsIdealIffPred4 I) := fun hc =>
    h2 ((ideal_iff_lem_92 I (n + 1)).mp hc)
  rw [not_le] at h4
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h4)
  rw [← hm] at h3 h4 ⊢
  have hle : n ≤ m := by exact_mod_cast h3
  have hlt : m < n + 1 := by exact_mod_cast h4
  have h_step_hyp_3144 : m = n := by omega
  exact_mod_cast h_step_hyp_3144

private theorem polynomial_rings_ne_lem_12 {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {f : R} (hf : f ≠ 0) : IsIdealAbsIffPred f ≠ ⊤ := by
  intro hfo
  refine hf ?_
  have h1 : ∀ n : ℕ, Ideal.span ({f} : Set R) ≤ IsLocalRing.maximalIdeal R ^ n := by
    intro n
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    refine (ideal_iff_lem_40 f n).mp ?_
    rw [hfo]
    exact le_top
  have h2 : Ideal.span ({f} : Set R) = ⊥ :=
    (matrix_linear_iff_of_ideal_lem_8 _).mp ((ideal_le_lem_34 _).mpr h1)
  have h3 : f ∈ Ideal.span ({f} : Set R) := Ideal.subset_span rfl
  rw [h2, Ideal.mem_bot] at h3
  exact h3

private def artinGaloisDef_538 (N : ℕ) {h : ℕ} (β : Fin h → ℕ) : ℕ := ∑ i, β i * N ^ (i : ℕ)

private theorem polynomial_rings_eq_lem_1654 (N : ℕ) {h : ℕ} (β γ : Fin h → ℕ) :
    artinGaloisDef_538 N (fun i => β i + γ i) = artinGaloisDef_538 N β + artinGaloisDef_538 N γ := by
  simp only [artinGaloisDef_538, add_mul]
  rw [Finset.sum_add_distrib]

private theorem polynomial_rings_eq_lem_3914 (N : ℕ) {n : ℕ} (δ : Fin (n + 1) → ℕ) :
    artinGaloisDef_538 N δ = δ 0 + (artinGaloisDef_538 N fun i : Fin n => δ i.succ) * N := by
  simp only [artinGaloisDef_538]
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_assoc]

private theorem polynomial_rings_lt_lem_170 (N : ℕ) (hN : 0 < N) : ∀ (h : ℕ) (β γ : Fin h → ℕ),
    (∀ i, β i < N) → (∀ i, γ i < N) → artinGaloisDef_538 N β = artinGaloisDef_538 N γ → β = γ := by
  intro h
  induction h with
  | zero =>
    intro β γ _ _ _
    funext i
    exact i.elim0
  | succ n ih =>
    intro β γ hβ hγ hsum
    rw [polynomial_rings_eq_lem_3914 N β, polynomial_rings_eq_lem_3914 N γ] at hsum
    have h0 : β 0 = γ 0 := by
      have absDef_164 : (β 0 + (artinGaloisDef_538 N fun i : Fin n => β i.succ) * N) % N
          = (γ 0 + (artinGaloisDef_538 N fun i : Fin n => γ i.succ) * N) % N := by rw [hsum]
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hβ 0), Nat.mod_eq_of_lt (hγ 0)] at absDef_164
    rw [h0] at hsum
    have h1 : (artinGaloisDef_538 N fun i : Fin n => β i.succ) = artinGaloisDef_538 N fun i : Fin n => γ i.succ :=
      Nat.eq_of_mul_eq_mul_right hN (Nat.add_left_cancel hsum)
    have h2 := ih _ _ (fun i => hβ i.succ) (fun i => hγ i.succ) h1
    funext i
    refine Fin.cases ?_ ?_ i
    · exact h0
    · intro j
      exact congrFun h2 j

private theorem sum_le_lem_958 {h : ℕ} (P : (Fin h → ℕ) → Prop) (r N : ℕ)
    (hex : ∃ β : Fin h → ℕ, (∑ i, β i = r) ∧ P β) :
    ∃ β₀ : Fin h → ℕ, (∑ i, β₀ i = r) ∧ P β₀ ∧
      ∀ β : Fin h → ℕ, (∑ i, β i = r) → P β → artinGaloisDef_538 N β₀ ≤ artinGaloisDef_538 N β := by
  classical
  obtain ⟨β₁, hβ₁, hP₁⟩ := hex
  obtain ⟨β₀, hmem, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image
    ((IsSumIffPred30 h r).filter P) (artinGaloisDef_538 N)
    ⟨β₁, Finset.mem_filter.mpr ⟨(sum_iff_lem_20 β₁).mpr hβ₁, hP₁⟩⟩
  rw [Finset.mem_filter, sum_iff_lem_20] at hmem
  exact ⟨β₀, hmem.1, hmem.2, fun β hβ h_step_hyp_31076 =>
    artin_galois_exists_of_submodule_matrix_lem β (Finset.mem_filter.mpr ⟨(sum_iff_lem_20 β).mpr hβ, h_step_hyp_31076⟩)⟩

private theorem sum_mem_of_ideal_lem_16 {R : Type*} [CommRing R] {I : Ideal R} {ι : Type*}
    [DecidableEq ι] (t : Finset ι) (F : ι → R) (a : ι) (ha : a ∈ t) (hFa : F a ∉ I)
    (h_prod_mem_hyp_4 : ∀ b ∈ t, b ≠ a → F b ∈ I) : (∑ b ∈ t, F b) ∉ I := by
  intro hsum
  refine hFa ?_
  have h1 : (∑ b ∈ t.erase a, F b) ∈ I :=
    Ideal.sum_mem _ fun b hb => h_prod_mem_hyp_4 b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  have h2 : F a + ∑ b ∈ t.erase a, F b = ∑ b ∈ t, F b := Finset.add_sum_erase t F ha
  have h3 := sub_mem hsum h1
  rw [← h2, add_sub_cancel_right] at h3
  exact h3

private theorem polynomial_rings_prop_of_ideal_lem_6 {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_eq_hyp_594 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {r s : ℕ} {f g : R} (hf : f ∈ IsLocalRing.maximalIdeal R ^ r)
    (submodule_le_lem_172 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1))
    (hg : g ∈ IsLocalRing.maximalIdeal R ^ s)
    (hng : g ∉ IsLocalRing.maximalIdeal R ^ (s + 1)) :
    f * g ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) := by
  have h_exists_hyp_38 : ∃ β : Fin h → ℕ, (∑ i, β i = r) ∧
      matrixLinearDef_1458 D β f ∉ IsLocalRing.maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    refine submodule_le_lem_172 ((polynomial_rings_mem_of_ideal_lem_6 x D hx hD h_eq_hyp_594 hunit r hf).mpr ?_)
    intro β hβ
    exact hcon β ((sum_iff_lem_20 β).mp hβ)
  have h_exists_hyp_302 : ∃ γ : Fin h → ℕ, (∑ i, γ i = s) ∧
      matrixLinearDef_1458 D γ g ∉ IsLocalRing.maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    refine hng ((polynomial_rings_mem_of_ideal_lem_6 x D hx hD h_eq_hyp_594 hunit s hg).mpr ?_)
    intro γ hγ
    exact hcon γ ((sum_iff_lem_20 γ).mp hγ)
  obtain ⟨β₀, h_step_hyp_20412, h_step_hyp_46172, h_step_hyp_27398⟩ := sum_le_lem_958
    (fun β => matrixLinearDef_1458 D β f ∉ IsLocalRing.maximalIdeal R) r (r + s + 1) h_exists_hyp_38
  obtain ⟨γ₀, h_step_hyp_34184, h_step_hyp_62240, h_step_hyp_41208⟩ := sum_le_lem_958
    (fun γ => matrixLinearDef_1458 D γ g ∉ IsLocalRing.maximalIdeal R) s (r + s + 1) h_exists_hyp_302
  obtain ⟨α, hα⟩ : ∃ α : Fin h → ℕ, ∀ i, α i = β₀ i + γ₀ i := ⟨_, fun _ => rfl⟩
  have h_sum_hyp_70 : ∑ i, α i = r + s := by
    have hc : ∑ i, α i = ∑ i, (β₀ i + γ₀ i) := Finset.sum_congr rfl fun i _ => hα i
    rw [hc, Finset.sum_add_distrib, h_step_hyp_20412, h_step_hyp_34184]
  have hbase : artinGaloisDef_538 (r + s + 1) α
      = artinGaloisDef_538 (r + s + 1) β₀ + artinGaloisDef_538 (r + s + 1) γ₀ := by
    rw [← polynomial_rings_eq_lem_1654]
    exact congrArg (artinGaloisDef_538 (r + s + 1)) (funext hα)
  intro hmem
  have hfg : f * g ∈ IsLocalRing.maximalIdeal R ^ (r + s) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hf hg
  have h_eq_hyp_322 := (polynomial_rings_mem_of_ideal_lem_6 x D hx hD h_eq_hyp_594 hunit (r + s) hfg).mp hmem
    α ((sum_iff_lem_20 α).mpr h_sum_hyp_70)
  have hsub := sum_prod_mem_of_ideal_lem D (IsLocalRing.maximalIdeal R) r s α h_sum_hyp_70 hf hg
  have hT := sub_mem h_eq_hyp_322 hsub
  rw [sub_sub_cancel] at hT
  refine (sum_mem_of_ideal_lem_16 _ _ β₀ ?_ ?_ ?_) hT
  · rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_range.mpr ?_, h_step_hyp_20412⟩
    have := hα i
    omega
  · have h_step_hyp_29266 : (fun i => α i - β₀ i) = γ₀ := by
      funext i
      have := hα i
      omega
    rw [h_step_hyp_29266]
    have h_ne_zero_hyp_144 : (∏ i, (α i).choose (β₀ i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      refine (Nat.choose_pos ?_).ne'
      have := hα i
      omega
    exact IsLocalRing.notMem_maximalIdeal.mpr
      (((hunit _ (Nat.one_le_iff_ne_zero.mpr h_ne_zero_hyp_144)).mul
        (IsLocalRing.notMem_maximalIdeal.mp h_step_hyp_46172)).mul
        (IsLocalRing.notMem_maximalIdeal.mp h_step_hyp_62240))
  · intro β h_eq_hyp_298 h_ne_zero_hyp_798
    rw [Finset.mem_filter, Fintype.mem_piFinset] at h_eq_hyp_298
    obtain ⟨h_step_hyp_1608, h_sum_hyp_100⟩ := h_eq_hyp_298
    have h_step_hyp_3454 : ∀ i, β i ≤ α i := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (h_step_hyp_1608 i))
    by_cases h_mem_hyp_3830 : matrixLinearDef_1458 D β f ∈ IsLocalRing.maximalIdeal R
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h_mem_hyp_3830)
    · have h_eq_hyp_8824 : artinGaloisDef_538 (r + s + 1) β₀ ≤ artinGaloisDef_538 (r + s + 1) β := h_step_hyp_27398 β h_sum_hyp_100 h_mem_hyp_3830
      have h_lt_hyp_316 : ∀ i, β i < r + s + 1 := by
        intro i
        have h1 : β i ≤ r := by
          rw [← h_sum_hyp_100]
          exact Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have h_lt_hyp_1690 : ∀ i, β₀ i < r + s + 1 := by
        intro i
        have h1 : β₀ i ≤ r := by
          rw [← h_step_hyp_20412]
          exact Finset.single_le_sum (f := β₀) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have coeff_ne_zero_of_val_lem : artinGaloisDef_538 (r + s + 1) β₀ ≠ artinGaloisDef_538 (r + s + 1) β := fun heq =>
        h_ne_zero_hyp_798 (polynomial_rings_lt_lem_170 (r + s + 1) (by omega) h β β₀ h_lt_hyp_316 h_lt_hyp_1690 heq.symm)
      have hstrict : artinGaloisDef_538 (r + s + 1) β₀ < artinGaloisDef_538 (r + s + 1) β :=
        lt_of_le_of_ne h_eq_hyp_8824 coeff_ne_zero_of_val_lem
      have h_sum_hyp_74 : ∑ i, (α i - β i) = s := by
        have h1 : ∑ i, ((α i - β i) + β i) = ∑ i, α i :=
          Finset.sum_congr rfl fun i _ => by
            have := h_step_hyp_3454 i
            omega
        rw [Finset.sum_add_distrib, h_sum_hyp_100, h_sum_hyp_70] at h1
        omega
      have hsplit : artinGaloisDef_538 (r + s + 1) β + artinGaloisDef_538 (r + s + 1) (fun i => α i - β i)
          = artinGaloisDef_538 (r + s + 1) α := by
        rw [← polynomial_rings_eq_lem_1654]
        exact congrArg (artinGaloisDef_538 (r + s + 1)) (funext fun i => by
          show β i + (α i - β i) = α i
          have := h_step_hyp_3454 i
          omega)
      have h_step_hyp_15752 : artinGaloisDef_538 (r + s + 1) (fun i => α i - β i) < artinGaloisDef_538 (r + s + 1) γ₀ := by
        omega
      have hgmem : matrixLinearDef_1458 D (fun i => α i - β i) g ∈ IsLocalRing.maximalIdeal R := by
        by_contra h_ideal_mem_hyp_42
        exact absurd (h_step_hyp_41208 _ h_sum_hyp_74 h_ideal_mem_hyp_42) (by omega)
      exact Ideal.mul_mem_left _ _ hgmem

theorem polynomial_rings_eq_of_ideal_lem_36 {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_eq_hyp_594 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (f g : R) :
    IsIdealAbsIffPred (f * g) = IsIdealAbsIffPred f + IsIdealAbsIffPred g := by
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · subst core_arithmetic_eq_zero_lem_46
    rw [zero_mul, ideal_abs_mem_lem_8]
    exact le_antisymm le_self_add le_top
  · by_cases hg0 : g = 0
    · subst hg0
      rw [mul_zero, ideal_abs_mem_lem_8]
      exact le_antisymm le_add_self le_top
    · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (polynomial_rings_ne_lem_12 core_arithmetic_eq_zero_lem_46)
      obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (polynomial_rings_ne_lem_12 hg0)
      have hfr : f ∈ IsLocalRing.maximalIdeal R ^ r := (ideal_iff_lem_40 f r).mp (le_of_eq hr)
      have matrix_eq_lem_224 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        intro hc
        have hle := (ideal_iff_lem_40 f (r + 1)).mpr hc
        rw [← hr] at hle
        have log_height_abs_le_lem : r + 1 ≤ r := by exact_mod_cast hle
        omega
      have hgs : g ∈ IsLocalRing.maximalIdeal R ^ s := (ideal_iff_lem_40 g s).mp (le_of_eq hs)
      have hgn : g ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        intro hc
        have hle := (ideal_iff_lem_40 g (s + 1)).mpr hc
        rw [← hs] at hle
        have log_height_abs_le_lem : s + 1 ≤ s := by exact_mod_cast hle
        omega
      have h1 : f * g ∈ IsLocalRing.maximalIdeal R ^ (r + s) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul hfr hgs
      have h2 : f * g ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) :=
        polynomial_rings_prop_of_ideal_lem_6 x D hx hD h_eq_hyp_594 hunit hfr matrix_eq_lem_224 hgs hgn
      rw [polynomial_rings_eq_of_ideal_lem_34 h1 h2, ← hr, ← hs]
      exact Nat.cast_add r s

theorem polynomial_rings_eq_of_ideal_lem_26 {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_eq_hyp_594 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (I J : Ideal R) :
    IsIdealAbsIdealIffPred4 (I * J) = IsIdealAbsIdealIffPred4 I + IsIdealAbsIdealIffPred4 J := by
  by_cases hI : I = ⊥
  · subst hI
    have artin_galois_exists_lem_376 : (⊥ : Ideal R) * J = ⊥ := by
      refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
      intro a ha b _
      rw [Ideal.mem_bot] at ha ⊢
      rw [ha, zero_mul]
    rw [artin_galois_exists_lem_376, ideal_iff_lem_74]
    exact le_antisymm le_self_add le_top
  · by_cases matrix_eq_zero_lem_168 : J = ⊥
    · subst matrix_eq_zero_lem_168
      have artin_galois_exists_lem_376 : I * (⊥ : Ideal R) = ⊥ := by
        refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
        intro a _ b hb
        rw [Ideal.mem_bot] at hb ⊢
        rw [hb, mul_zero]
      rw [artin_galois_exists_lem_376, ideal_iff_lem_74]
      exact le_antisymm le_add_self le_top
    · obtain ⟨r, hr⟩ := matrix_linear_eq_of_ideal_lem_34 hI
      obtain ⟨s, hs⟩ := matrix_linear_eq_of_ideal_lem_34 matrix_eq_zero_lem_168
      have h_step_hyp_62788 : I ≤ IsLocalRing.maximalIdeal R ^ r :=
        (ideal_iff_lem_92 I r).mp (le_of_eq hr.symm)
      have hJs : J ≤ IsLocalRing.maximalIdeal R ^ s :=
        (ideal_iff_lem_92 J s).mp (le_of_eq hs.symm)
      have hIn : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        intro hc
        have hle := (ideal_iff_lem_92 I (r + 1)).mpr hc
        rw [hr] at hle
        have log_height_abs_le_lem : r + 1 ≤ r := by exact_mod_cast hle
        omega
      have h_exists_hyp_54 : ¬ J ≤ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        intro hc
        have hle := (ideal_iff_lem_92 J (s + 1)).mpr hc
        rw [hs] at hle
        have log_height_abs_le_lem : s + 1 ≤ s := by exact_mod_cast hle
        omega
      obtain ⟨a, haI, han⟩ : ∃ a ∈ I, a ∉ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        by_contra hc
        push Not at hc
        exact hIn fun y hy => hc y hy
      obtain ⟨b, h_step_hyp_53618, core_arithmetic_prop_lem_3428⟩ : ∃ b ∈ J, b ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        by_contra hc
        push Not at hc
        exact h_exists_hyp_54 fun y hy => hc y hy
      have hmul : a * b ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) :=
        polynomial_rings_prop_of_ideal_lem_6 x D hx hD h_eq_hyp_594 hunit (h_step_hyp_62788 haI) han (hJs h_step_hyp_53618) core_arithmetic_prop_lem_3428
      have h1 : ¬ I * J ≤ IsLocalRing.maximalIdeal R ^ (r + s + 1) := fun hc =>
        hmul (hc (Ideal.mul_mem_mul haI h_step_hyp_53618))
      have h2 : I * J ≤ IsLocalRing.maximalIdeal R ^ (r + s) := by
        rw [pow_add]
        exact Ideal.mul_mono h_step_hyp_62788 hJs
      rw [polynomial_rings_eq_of_ideal_lem_10 h2 h1, hr, hs]
      exact Nat.cast_add r s

theorem polynomial_rings_eq_of_ideal_lem_2 {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_eq_hyp_594 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (I : Ideal R) (c : ℕ) :
    IsIdealAbsIdealIffPred4 (I ^ c) = (c : ℕ∞) * IsIdealAbsIdealIffPred4 I := by
  induction c with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, ideal_eq_zero_lem_22]
    simp
  | succ c ih =>
    rw [pow_succ, polynomial_rings_eq_of_ideal_lem_26 x D hx hD h_eq_hyp_594 hunit, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]

end SchemesCurvesNs936
