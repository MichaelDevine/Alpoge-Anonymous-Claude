import Mathlib
import Reductions.Submodule.SubmoduleIdealLocalRing
import Reductions.Derivation.DerivationSubmoduleIdeal4
import Reductions.Derivation.DerivationSubmoduleIdeal

namespace AuxNs6572

open IsLocalRing

def finsetSumDef_146 (h r : ℕ) : Finset (Fin h → ℕ) :=
  (Fintype.piFinset fun _ : Fin h => Finset.range (r + 1)).filter fun β => ∑ i, β i = r

theorem sum_iff_lem_8 {h r : ℕ} (β : Fin h → ℕ) :
    β ∈ finsetSumDef_146 h r ↔ ∑ i, β i = r := by
  simp only [finsetSumDef_146, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun hβ => hβ.2
  · intro hs
    refine ⟨fun i => ?_, hs⟩
    have h1 : β i ≤ r := by
      rw [← hs]
      exact Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

theorem local_ring_ne_zero_lem {R : Type*} [CommRing R] [IsLocalRing R]
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (n : ℕ) :
    ((Nat.factorial n : ℕ) : IsLocalRing.ResidueField R) ≠ 0 := by
  have hu : IsUnit ((Nat.factorial n : ℕ) : R) :=
    hunit _ (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
  have h2 := hu.map (IsLocalRing.residue R)
  rw [map_natCast] at h2
  exact h2.ne_zero

theorem local_ring_prod_ne_zero_lem {R : Type*} [CommRing R] [IsLocalRing R]
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) {h : ℕ} (β : Fin h → ℕ) :
    (∏ i, ((Nat.factorial (β i) : ℕ) : IsLocalRing.ResidueField R)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact local_ring_ne_zero_lem hunit (β i)

private theorem local_ring_sum_eq_of_derivation_lem {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_step_3639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (r : ℕ) :
    ∀ f : R, f ∈ IsLocalRing.maximalIdeal R ^ r →
      (∀ β : Fin h → ℕ, (∑ i, β i = r) → derivationDef_123 D β f ∈ IsLocalRing.maximalIdeal R) →
      f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) := by
  induction r with
  | zero =>
    intro f _ hβ
    have h0 := hβ (fun _ => 0) (by simp)
    rw [eq_of_derivation_lem_190] at h0
    simpa using h0
  | succ r ih =>
    intro f hf hβ
    have key : ∀ i, D i f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) := by
      intro i
      refine ih (D i f) ?_ ?_
      · have h1 := sum_mem_of_derivation_ideal_lem D (IsLocalRing.maximalIdeal R) (r + 1) hf
          (auxDef_8706 i)
        rw [eq_of_derivation_lem_721, sum_eq_lem_743] at h1
        simpa using h1
      · intro β hβ'
        have hsum : ∑ j, (β + auxDef_8706 i) j = r + 1 := by
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib, hβ', sum_eq_lem_743]
        have h2 := hβ (β + auxDef_8706 i) hsum
        rwa [eq_of_derivation_lem_473 D h_step_3639 β i f] at h2
    have hfx : f ∈ Ideal.span (Set.range x) ^ (r + 1) := by rw [hx]; exact hf
    have hdx : ∀ i, D i f ∈ Ideal.span (Set.range x) ^ (r + 1) := by
      intro i; rw [hx]; exact key i
    have hres := ideal_mem_of_derivation_lem_6 k x D hD (hunit (r + 1) (by omega)) hfx hdx
    rw [hx] at hres
    exact hres

theorem local_ring_iff_of_derivation_ideal_lem {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_step_3639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    (r : ℕ) {f : R} (hf : f ∈ IsLocalRing.maximalIdeal R ^ r) :
    f ∈ IsLocalRing.maximalIdeal R ^ (r + 1) ↔
      ∀ β ∈ finsetSumDef_146 h r, derivationDef_123 D β f ∈ IsLocalRing.maximalIdeal R := by
  constructor
  · intro aux_sym_6822 β hβ
    have hβ' : ∑ i, β i = r := (sum_iff_lem_8 β).mp hβ
    have hm := sum_mem_of_derivation_ideal_lem D (IsLocalRing.maximalIdeal R) (r + 1) aux_sym_6822 β
    rw [hβ'] at hm
    have hr1 : r + 1 - r = 1 := by omega
    rw [hr1, pow_one] at hm
    exact hm
  · intro aux_sym_3246
    exact local_ring_sum_eq_of_derivation_lem x D hx hD h_step_3639 hunit r f hf
      (fun β hb => aux_sym_3246 β ((sum_iff_lem_8 β).mpr hb))

noncomputable def symbol {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
    {h : ℕ} (D : Fin h → Derivation k R R) (r : ℕ) (f : R) :
    MvPolynomial (Fin h) (IsLocalRing.ResidueField R) :=
  ∑ β ∈ finsetSumDef_146 h r,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
      ((∏ i, ((Nat.factorial (β i) : ℕ) : IsLocalRing.ResidueField R))⁻¹ *
        IsLocalRing.residue R (derivationDef_123 D β f))

theorem eq_of_local_ring_lem_10 {R : Type*} [CommRing R] [IsLocalRing R] {r : ℕ} {f : R}
    (h1 : f ∈ IsLocalRing.maximalIdeal R ^ r)
    (h2 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1)) :
    localRingDef_2 f = (r : ℕ∞) := by
  have h3 : (r : ℕ∞) ≤ localRingDef_2 f := (local_ring_iff_lem_5 f r).mpr h1
  have h4 : ¬ (((r + 1 : ℕ) : ℕ∞) ≤ localRingDef_2 f) := fun hc =>
    h2 ((local_ring_iff_lem_5 f (r + 1)).mp hc)
  rw [not_le] at h4
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h4)
  rw [← hm] at h3 h4 ⊢
  have hle : r ≤ m := by exact_mod_cast h3
  have hlt : m < r + 1 := by exact_mod_cast h4
  have h_step_2717 : m = r := by omega
  exact_mod_cast h_step_2717

private theorem eq_of_ideal_local_ring_lem_2 {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    {I : Ideal R} (h1 : I ≤ IsLocalRing.maximalIdeal R ^ n)
    (h2 : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (n + 1)) : aux_sym_8641 I = (n : ℕ∞) := by
  have h3 : (n : ℕ∞) ≤ aux_sym_8641 I := (local_ring_iff_of_ideal_lem_4 I n).mpr h1
  have h4 : ¬ (((n + 1 : ℕ) : ℕ∞) ≤ aux_sym_8641 I) := fun hc =>
    h2 ((local_ring_iff_of_ideal_lem_4 I (n + 1)).mp hc)
  rw [not_le] at h4
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h4)
  rw [← hm] at h3 h4 ⊢
  have hle : n ≤ m := by exact_mod_cast h3
  have hlt : m < n + 1 := by exact_mod_cast h4
  have h_step_2717 : m = n := by omega
  exact_mod_cast h_step_2717

private theorem ne_of_local_ring_lem {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {f : R} (hf : f ≠ 0) : localRingDef_2 f ≠ ⊤ := by
  intro hfo
  refine hf ?_
  have h1 : ∀ n : ℕ, Ideal.span ({f} : Set R) ≤ IsLocalRing.maximalIdeal R ^ n := by
    intro n
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    refine (local_ring_iff_lem_5 f n).mp ?_
    rw [hfo]
    exact le_top
  have h2 : Ideal.span ({f} : Set R) = ⊥ :=
    (iff_of_ideal_lem_10 _).mp ((local_ring_iff_of_ideal_lem _).mpr h1)
  have h3 : f ∈ Ideal.span ({f} : Set R) := Ideal.subset_span rfl
  rw [h2, Ideal.mem_bot] at h3
  exact h3

private def auxDef_4476 (N : ℕ) {h : ℕ} (β : Fin h → ℕ) : ℕ := ∑ i, β i * N ^ (i : ℕ)

private theorem aux_eq_lem_3921 (N : ℕ) {h : ℕ} (β γ : Fin h → ℕ) :
    auxDef_4476 N (fun i => β i + γ i) = auxDef_4476 N β + auxDef_4476 N γ := by
  simp only [auxDef_4476, add_mul]
  rw [Finset.sum_add_distrib]

private theorem aux_eq_lem_8776 (N : ℕ) {n : ℕ} (δ : Fin (n + 1) → ℕ) :
    auxDef_4476 N δ = δ 0 + (auxDef_4476 N fun i : Fin n => δ i.succ) * N := by
  simp only [auxDef_4476]
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ, mul_assoc]

private theorem aux_lt_lem_839 (N : ℕ) (hN : 0 < N) : ∀ (h : ℕ) (β γ : Fin h → ℕ),
    (∀ i, β i < N) → (∀ i, γ i < N) → auxDef_4476 N β = auxDef_4476 N γ → β = γ := by
  intro h
  induction h with
  | zero =>
    intro β γ _ _ _
    funext i
    exact i.elim0
  | succ n ih =>
    intro β γ hβ hγ hsum
    rw [aux_eq_lem_8776 N β, aux_eq_lem_8776 N γ] at hsum
    have h0 : β 0 = γ 0 := by
      have aux_sym_3024 : (β 0 + (auxDef_4476 N fun i : Fin n => β i.succ) * N) % N
          = (γ 0 + (auxDef_4476 N fun i : Fin n => γ i.succ) * N) % N := by rw [hsum]
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hβ 0), Nat.mod_eq_of_lt (hγ 0)] at aux_sym_3024
    rw [h0] at hsum
    have h1 : (auxDef_4476 N fun i : Fin n => β i.succ) = auxDef_4476 N fun i : Fin n => γ i.succ :=
      Nat.eq_of_mul_eq_mul_right hN (Nat.add_left_cancel hsum)
    have h2 := ih _ _ (fun i => hβ i.succ) (fun i => hγ i.succ) h1
    funext i
    refine Fin.cases ?_ ?_ i
    · exact h0
    · intro j
      exact congrFun h2 j

private theorem sum_le_lem_284 {h : ℕ} (P : (Fin h → ℕ) → Prop) (r N : ℕ)
    (hex : ∃ β : Fin h → ℕ, (∑ i, β i = r) ∧ P β) :
    ∃ β₀ : Fin h → ℕ, (∑ i, β₀ i = r) ∧ P β₀ ∧
      ∀ β : Fin h → ℕ, (∑ i, β i = r) → P β → auxDef_4476 N β₀ ≤ auxDef_4476 N β := by
  classical
  obtain ⟨β₁, hβ₁, hP₁⟩ := hex
  obtain ⟨β₀, hmem, aux_sym_2099⟩ := Finset.exists_min_image
    ((finsetSumDef_146 h r).filter P) (auxDef_4476 N)
    ⟨β₁, Finset.mem_filter.mpr ⟨(sum_iff_lem_8 β₁).mpr hβ₁, hP₁⟩⟩
  rw [Finset.mem_filter, sum_iff_lem_8] at hmem
  exact ⟨β₀, hmem.1, hmem.2, fun β hβ h_step_27423 =>
    aux_sym_2099 β (Finset.mem_filter.mpr ⟨(sum_iff_lem_8 β).mpr hβ, h_step_27423⟩)⟩

private theorem sum_mem_of_ideal_finset_lem {R : Type*} [CommRing R] {I : Ideal R} {ι : Type*}
    [DecidableEq ι] (t : Finset ι) (F : ι → R) (a : ι) (ha : a ∈ t) (hFa : F a ∉ I)
    (h_step_12352 : ∀ b ∈ t, b ≠ a → F b ∈ I) : (∑ b ∈ t, F b) ∉ I := by
  intro hsum
  refine hFa ?_
  have h1 : (∑ b ∈ t.erase a, F b) ∈ I :=
    Ideal.sum_mem _ fun b hb => h_step_12352 b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  have h2 : F a + ∑ b ∈ t.erase a, F b = ∑ b ∈ t, F b := Finset.add_sum_erase t F ha
  have h3 := sub_mem hsum h1
  rw [← h2, add_sub_cancel_right] at h3
  exact h3

private theorem local_ring_of_derivation_ideal_lem {k R : Type*} [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_step_3639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R))
    {r s : ℕ} {f g : R} (hf : f ∈ IsLocalRing.maximalIdeal R ^ r)
    (aux_sym_6672 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1))
    (hg : g ∈ IsLocalRing.maximalIdeal R ^ s)
    (hng : g ∉ IsLocalRing.maximalIdeal R ^ (s + 1)) :
    f * g ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) := by
  have h_step_5021 : ∃ β : Fin h → ℕ, (∑ i, β i = r) ∧
      derivationDef_123 D β f ∉ IsLocalRing.maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    refine aux_sym_6672 ((local_ring_iff_of_derivation_ideal_lem x D hx hD h_step_3639 hunit r hf).mpr ?_)
    intro β hβ
    exact hcon β ((sum_iff_lem_8 β).mp hβ)
  have h_step_35572 : ∃ γ : Fin h → ℕ, (∑ i, γ i = s) ∧
      derivationDef_123 D γ g ∉ IsLocalRing.maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    refine hng ((local_ring_iff_of_derivation_ideal_lem x D hx hD h_step_3639 hunit s hg).mpr ?_)
    intro γ hγ
    exact hcon γ ((sum_iff_lem_8 γ).mp hγ)
  obtain ⟨β₀, h_step_18058, h_step_40757, h_step_24233⟩ := sum_le_lem_284
    (fun β => derivationDef_123 D β f ∉ IsLocalRing.maximalIdeal R) r (r + s + 1) h_step_5021
  obtain ⟨γ₀, h_step_30139, h_step_55106, h_step_36371⟩ := sum_le_lem_284
    (fun γ => derivationDef_123 D γ g ∉ IsLocalRing.maximalIdeal R) s (r + s + 1) h_step_35572
  obtain ⟨α, hα⟩ : ∃ α : Fin h → ℕ, ∀ i, α i = β₀ i + γ₀ i := ⟨_, fun _ => rfl⟩
  have h_step_11913 : ∑ i, α i = r + s := by
    have hc : ∑ i, α i = ∑ i, (β₀ i + γ₀ i) := Finset.sum_congr rfl fun i _ => hα i
    rw [hc, Finset.sum_add_distrib, h_step_18058, h_step_30139]
  have hbase : auxDef_4476 (r + s + 1) α
      = auxDef_4476 (r + s + 1) β₀ + auxDef_4476 (r + s + 1) γ₀ := by
    rw [← aux_eq_lem_3921]
    exact congrArg (auxDef_4476 (r + s + 1)) (funext hα)
  intro hmem
  have hfg : f * g ∈ IsLocalRing.maximalIdeal R ^ (r + s) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hf hg
  have h_step_2030 := (local_ring_iff_of_derivation_ideal_lem x D hx hD h_step_3639 hunit (r + s) hfg).mp hmem
    α ((sum_iff_lem_8 α).mpr h_step_11913)
  have hsub := finset_sum_eq_of_derivation_lem_3 D (IsLocalRing.maximalIdeal R) r s α h_step_11913 hf hg
  have hT := sub_mem h_step_2030 hsub
  rw [sub_sub_cancel] at hT
  refine (sum_mem_of_ideal_finset_lem _ _ β₀ ?_ ?_ ?_) hT
  · rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_range.mpr ?_, h_step_18058⟩
    have := hα i
    omega
  · have h_step_25849 : (fun i => α i - β₀ i) = γ₀ := by
      funext i
      have := hα i
      omega
    rw [h_step_25849]
    have h_step_4310 : (∏ i, (α i).choose (β₀ i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      refine (Nat.choose_pos ?_).ne'
      have := hα i
      omega
    exact IsLocalRing.notMem_maximalIdeal.mpr
      (((hunit _ (Nat.one_le_iff_ne_zero.mpr h_step_4310)).mul
        (IsLocalRing.notMem_maximalIdeal.mp h_step_40757)).mul
        (IsLocalRing.notMem_maximalIdeal.mp h_step_55106))
  · intro β h_step_1908 h_step_22808
    rw [Finset.mem_filter, Fintype.mem_piFinset] at h_step_1908
    obtain ⟨h_step_1392, h_step_19320⟩ := h_step_1908
    have h_step_3022 : ∀ i, β i ≤ α i := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (h_step_1392 i))
    by_cases h_step_49023 : derivationDef_123 D β f ∈ IsLocalRing.maximalIdeal R
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h_step_49023)
    · have h_step_50422 : auxDef_4476 (r + s + 1) β₀ ≤ auxDef_4476 (r + s + 1) β := h_step_24233 β h_step_19320 h_step_49023
      have h_step_8065 : ∀ i, β i < r + s + 1 := by
        intro i
        have h1 : β i ≤ r := by
          rw [← h_step_19320]
          exact Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have h_step_40580 : ∀ i, β₀ i < r + s + 1 := by
        intro i
        have h1 : β₀ i ≤ r := by
          rw [← h_step_18058]
          exact Finset.single_le_sum (f := β₀) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have aux_sym_8036 : auxDef_4476 (r + s + 1) β₀ ≠ auxDef_4476 (r + s + 1) β := fun heq =>
        h_step_22808 (aux_lt_lem_839 (r + s + 1) (by omega) h β β₀ h_step_8065 h_step_40580 heq.symm)
      have hstrict : auxDef_4476 (r + s + 1) β₀ < auxDef_4476 (r + s + 1) β :=
        lt_of_le_of_ne h_step_50422 aux_sym_8036
      have h_step_12745 : ∑ i, (α i - β i) = s := by
        have h1 : ∑ i, ((α i - β i) + β i) = ∑ i, α i :=
          Finset.sum_congr rfl fun i _ => by
            have := h_step_3022 i
            omega
        rw [Finset.sum_add_distrib, h_step_19320, h_step_11913] at h1
        omega
      have hsplit : auxDef_4476 (r + s + 1) β + auxDef_4476 (r + s + 1) (fun i => α i - β i)
          = auxDef_4476 (r + s + 1) α := by
        rw [← aux_eq_lem_3921]
        exact congrArg (auxDef_4476 (r + s + 1)) (funext fun i => by
          show β i + (α i - β i) = α i
          have := h_step_3022 i
          omega)
      have h_step_13907 : auxDef_4476 (r + s + 1) (fun i => α i - β i) < auxDef_4476 (r + s + 1) γ₀ := by
        omega
      have hgmem : derivationDef_123 D (fun i => α i - β i) g ∈ IsLocalRing.maximalIdeal R := by
        by_contra h_step_34150
        exact absurd (h_step_36371 _ h_step_12745 h_step_34150) (by omega)
      exact Ideal.mul_mem_left _ _ hgmem

theorem eq_of_derivation_ideal_lem_11 {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_step_3639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (f g : R) :
    localRingDef_2 (f * g) = localRingDef_2 f + localRingDef_2 g := by
  by_cases aux_sym_706 : f = 0
  · subst aux_sym_706
    rw [zero_mul, aux_eq_lem_13312]
    exact le_antisymm le_self_add le_top
  · by_cases hg0 : g = 0
    · subst hg0
      rw [mul_zero, aux_eq_lem_13312]
      exact le_antisymm le_add_self le_top
    · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (ne_of_local_ring_lem aux_sym_706)
      obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (ne_of_local_ring_lem hg0)
      have hfr : f ∈ IsLocalRing.maximalIdeal R ^ r := (local_ring_iff_lem_5 f r).mp (le_of_eq hr)
      have aux_sym_875 : f ∉ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        intro hc
        have hle := (local_ring_iff_lem_5 f (r + 1)).mpr hc
        rw [← hr] at hle
        have aux_sym_1276 : r + 1 ≤ r := by exact_mod_cast hle
        omega
      have hgs : g ∈ IsLocalRing.maximalIdeal R ^ s := (local_ring_iff_lem_5 g s).mp (le_of_eq hs)
      have hgn : g ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        intro hc
        have hle := (local_ring_iff_lem_5 g (s + 1)).mpr hc
        rw [← hs] at hle
        have aux_sym_1276 : s + 1 ≤ s := by exact_mod_cast hle
        omega
      have h1 : f * g ∈ IsLocalRing.maximalIdeal R ^ (r + s) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul hfr hgs
      have h2 : f * g ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) :=
        local_ring_of_derivation_ideal_lem x D hx hD h_step_3639 hunit hfr aux_sym_875 hgs hgn
      rw [eq_of_local_ring_lem_10 h1 h2, ← hr, ← hs]
      exact Nat.cast_add r s

theorem eq_of_derivation_ideal_lem_7 {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_step_3639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (I J : Ideal R) :
    aux_sym_8641 (I * J) = aux_sym_8641 I + aux_sym_8641 J := by
  by_cases hI : I = ⊥
  · subst hI
    have aux_sym_4348 : (⊥ : Ideal R) * J = ⊥ := by
      refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
      intro a ha b _
      rw [Ideal.mem_bot] at ha ⊢
      rw [ha, zero_mul]
    rw [aux_sym_4348, ideal_eq_lem_40]
    exact le_antisymm le_self_add le_top
  · by_cases aux_sym_5952 : J = ⊥
    · subst aux_sym_5952
      have aux_sym_4348 : I * (⊥ : Ideal R) = ⊥ := by
        refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
        intro a _ b hb
        rw [Ideal.mem_bot] at hb ⊢
        rw [hb, mul_zero]
      rw [aux_sym_4348, ideal_eq_lem_40]
      exact le_antisymm le_add_self le_top
    · obtain ⟨r, hr⟩ := eq_of_ideal_lem_31 hI
      obtain ⟨s, hs⟩ := eq_of_ideal_lem_31 aux_sym_5952
      have h_step_55579 : I ≤ IsLocalRing.maximalIdeal R ^ r :=
        (local_ring_iff_of_ideal_lem_4 I r).mp (le_of_eq hr.symm)
      have hJs : J ≤ IsLocalRing.maximalIdeal R ^ s :=
        (local_ring_iff_of_ideal_lem_4 J s).mp (le_of_eq hs.symm)
      have hIn : ¬ I ≤ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        intro hc
        have hle := (local_ring_iff_of_ideal_lem_4 I (r + 1)).mpr hc
        rw [hr] at hle
        have aux_sym_1276 : r + 1 ≤ r := by exact_mod_cast hle
        omega
      have h_step_6023 : ¬ J ≤ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        intro hc
        have hle := (local_ring_iff_of_ideal_lem_4 J (s + 1)).mpr hc
        rw [hs] at hle
        have aux_sym_1276 : s + 1 ≤ s := by exact_mod_cast hle
        omega
      obtain ⟨a, haI, han⟩ : ∃ a ∈ I, a ∉ IsLocalRing.maximalIdeal R ^ (r + 1) := by
        by_contra hc
        push Not at hc
        exact hIn fun y hy => hc y hy
      obtain ⟨b, h_step_47458, aux_sym_9715⟩ : ∃ b ∈ J, b ∉ IsLocalRing.maximalIdeal R ^ (s + 1) := by
        by_contra hc
        push Not at hc
        exact h_step_6023 fun y hy => hc y hy
      have hmul : a * b ∉ IsLocalRing.maximalIdeal R ^ (r + s + 1) :=
        local_ring_of_derivation_ideal_lem x D hx hD h_step_3639 hunit (h_step_55579 haI) han (hJs h_step_47458) aux_sym_9715
      have h1 : ¬ I * J ≤ IsLocalRing.maximalIdeal R ^ (r + s + 1) := fun hc =>
        hmul (hc (Ideal.mul_mem_mul haI h_step_47458))
      have h2 : I * J ≤ IsLocalRing.maximalIdeal R ^ (r + s) := by
        rw [pow_add]
        exact Ideal.mul_mono h_step_55579 hJs
      rw [eq_of_ideal_local_ring_lem_2 h2 h1, hr, hs]
      exact Nat.cast_add r s

theorem eq_of_derivation_ideal_lem_2 {k R : Type*} [CommRing k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {h : ℕ} (x : Fin h → R) (D : Fin h → Derivation k R R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (h_step_3639 : ∀ i j : Fin h, ∀ a : R, D i (D j a) = D j (D i a))
    (hunit : ∀ n : ℕ, 1 ≤ n → IsUnit ((n : ℕ) : R)) (I : Ideal R) (c : ℕ) :
    aux_sym_8641 (I ^ c) = (c : ℕ∞) * aux_sym_8641 I := by
  induction c with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, ideal_eq_zero_lem]
    simp
  | succ c ih =>
    rw [pow_succ, eq_of_derivation_ideal_lem_7 x D hx hD h_step_3639 hunit, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]

end AuxNs6572
