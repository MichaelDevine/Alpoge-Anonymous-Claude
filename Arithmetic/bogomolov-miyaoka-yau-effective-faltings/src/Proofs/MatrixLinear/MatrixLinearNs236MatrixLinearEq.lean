import Proofs.MatrixLinear.MatrixLinearNs234MvpolyPolyDeriv

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.MatrixLinearNs236

open Arithmetic2.MilnorWood.Genus Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.CoreArithmeticNs3800

theorem matrix_linear_eq_zero_of_inj_sum_lem {k : Type} [Field k] {ι : Type} [Fintype ι] (z : ι → k⸨X⸩)
    (hz : ∀ i, z i ≠ 0) (hinj : Function.Injective fun i => (z i).order) (c : ι → k)
    (hc : ∑ i, c i • z i = 0) (i : ι) : c i = 0 := by
  classical
  by_contra hi
  obtain ⟨i₀, hi₀, artin_galois_exists_of_submodule_matrix_lem⟩ := (Finset.univ.filter fun j => c j ≠ 0).exists_min_image (fun j => (z j).order)
    ⟨i, by simpa using hi⟩
  have h := congrArg (fun x : k⸨X⸩ => x.coeff (z i₀).order) hc
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at h
  rw [Finset.sum_eq_single i₀] at h
  · exact mul_ne_zero (by simpa using hi₀) (mt HahnSeries.coeff_order_eq_zero.mp (hz i₀)) h
  · intro j _ hj
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hle := artin_galois_exists_of_submodule_matrix_lem j (by simpa using hcj)
      have hlt : (z i₀).order < (z j).order := lt_of_le_of_ne hle (fun h => hj (hinj h.symm))
      rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, mul_zero]
  · simp

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

omit [IsDomain O] [IsDiscreteValuationRing O] [Algebra O K] [IsFractionRing O K] in
theorem submodule_mem_lem_206 (hS : WittSubspaceNs56) {g : ℕ} (C : CoreArithmeticNs2430 K g) (hC : C.CoreArithmeticModelNs) {y : K⸨X⸩} (hy : y ∈ C.ring)
    (N : ℕ) (h_le_hyp_5110 : ∀ n < -(N : ℤ), y.coeff n = 0) :
    y ∈ Submodule.span K (Set.range fun l : (Finset.range (N + 1)).filter (· ∉ C.card_le_of_prime_lem_16) => C.f l) := by
  classical
  have hy' := ((hS.val_fld_5560 K g C hC).1 y).1 hy
  rw [hy', finsum_eq_sum_of_support_subset (s := Finset.range (N + 1))]
  · refine Submodule.sum_mem _ fun l hl => ?_
    by_cases hg : l ∈ C.card_le_of_prime_lem_16
    · rw [hC.zero l hg, smul_zero]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, ?_⟩, rfl⟩)
      exact Finset.mem_filter.mpr ⟨hl, hg⟩
  · intro l hl
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra h_log_ne_zero_hyp
    exact hl (by rw [h_le_hyp_5110 _ (by omega), zero_smul])

theorem matrix_linear_prop_lem_18 (hS : WittSubspaceNs56) {g : ℕ} (C : CoreArithmeticNs2430 K g) (hg : 0 < g) (hC : C.CoreArithmeticModelNs)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, CoreArithmeticEchelonNs2 j y ∧ ConvexMeasureNs78 (algebraMap O K).range y)
    (N : ℕ) (hN : 2 * g ≤ N + 1) {ι : Type} [Fintype ι] (z : ι → (ResidueField O)⸨X⸩)
    (hz : ∀ i, z i ∈ core_arithmetic_le_lem_82 (O := O) C.ring ∧ z i ≠ 0 ∧ ∀ n < -(N : ℤ), (z i).coeff n = 0)
    (hinj : Function.Injective fun i => (z i).order) : Fintype.card ι + g ≤ N + 1 := by
  classical
  have hlift := fun i => core_arithmetic_prop_lem_1474 C hg hy (hz i).1 N hN (hz i).2.2
  choose y hyA hyz h_le_hyp_5110 using hlift
  set F := (Finset.range (N + 1)).filter (· ∉ C.card_le_of_prime_lem_16) with hF
  set W := Submodule.span K (Set.range fun l : F => C.f l) with hW
  have h_card_le_hyp_56 : F.card + g = N + 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1)) (fun l => l ∈ C.card_le_of_prime_lem_16)
    have h2 : (Finset.range (N + 1)).filter (fun l => l ∈ C.card_le_of_prime_lem_16) = C.card_le_of_prime_lem_16 := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro hl
      have := (hC.range l hl).2
      omega
    rw [h2, hC.card, Finset.card_range] at h1
    have hF' : F.card = ((Finset.range (N + 1)).filter (fun l => ¬ l ∈ C.card_le_of_prime_lem_16)).card := rfl
    omega
  have hmem : ∀ i, (y i).map (algebraMap O K) ∈ W := fun i =>
    submodule_mem_lem_206 hS C hC (hyA i) N (fun n hn => by simp [h_le_hyp_5110 i n hn])
  have hrank : Module.finrank K W ≤ F.card := by
    have := finrank_range_le_card (R := K) (fun l : F => C.f l)
    simpa [Set.finrank] using this
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  by_contra hlt
  let v : ι → W := fun i => ⟨(y i).map (algebraMap O K), hmem i⟩
  have hnot : ¬ LinearIndependent K v := fun h => by
    have := h.fintype_card_le_finrank
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hc0 : ∑ j, c j • (y j).map (algebraMap O K) = 0 := by
    have := congrArg Subtype.val hc
    simpa [v] using this
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O) Finset.univ c
  choose a ha using fun j => hb j (Finset.mem_univ j)
  have polynomial_rings_eq_lem_496 : algebraMap O K (b : O) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (nonZeroDivisors.ne_zero b.2)
  have hai : a i ≠ 0 := by
    intro h0
    have := ha i
    rw [h0, map_zero, Algebra.smul_def] at this
    exact mul_ne_zero polynomial_rings_eq_lem_496 hi this.symm
  obtain ⟨i₁, hi₁, artin_galois_exists_of_submodule_matrix_lem⟩ := (Finset.univ.filter fun j => a j ≠ 0).exists_min_image
    (fun j => IsDiscreteValuationRing.addVal O (a j)) ⟨i, by simpa using hai⟩
  have h_ne_zero_hyp_460 : a i₁ ≠ 0 := by simpa using hi₁
  have hdvd : ∀ j, a i₁ ∣ a j := by
    intro j
    by_cases hj : a j = 0
    · rw [hj]; exact dvd_zero _
    · exact IsDiscreteValuationRing.addVal_le_iff_dvd.mp (artin_galois_exists_of_submodule_matrix_lem j (by simpa using hj))
  choose e he using hdvd
  have he1 : e i₁ = 1 := by
    have := he i₁
    exact (mul_left_cancel₀ h_ne_zero_hyp_460 (this.symm.trans (mul_one _).symm))
  have hrel : ∀ n, ∑ j, e j * (y j).coeff n = 0 := by
    intro n
    have h := congrArg (fun x : K⸨X⸩ => x.coeff n) hc0
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.map_coeff,
      HahnSeries.coeff_zero] at h
    have key : algebraMap O K (a i₁) * algebraMap O K (∑ j, e j * (y j).coeff n) = 0 := by
      rw [map_sum, Finset.mul_sum]
      have hj : ∀ j, algebraMap O K (a i₁) * algebraMap O K (e j * (y j).coeff n) =
          algebraMap O K (b : O) * (c j * algebraMap O K ((y j).coeff n)) := by
        intro j
        rw [← map_mul, ← mul_assoc, ← he j, map_mul, ha j, Algebra.smul_def, mul_assoc]
      simp_rw [hj, ← Finset.mul_sum, h, mul_zero]
    have := (mul_eq_zero.mp key).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr h_ne_zero_hyp_460)
    exact (map_eq_zero_iff _ (IsFractionRing.injective O K)).mp this
  have h_step_hyp_26672 : ∑ j, residue O (e j) • z j = 0 := by
    ext n
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero, ← hyz,
      HahnSeries.map_coeff]
    rw [← map_zero (residue O), ← hrel n, map_sum]
    simp
  have := matrix_linear_eq_zero_of_inj_sum_lem z (fun j => (hz j).2.1) hinj _ h_step_hyp_26672 i₁
  rw [he1, map_one] at this
  exact one_ne_zero this

theorem matrix_linear_mem_lem_1078 (hS : WittSubspaceNs56) {g : ℕ} (C : CoreArithmeticNs2430 K g) (hg : 0 < g) (hC : C.CoreArithmeticModelNs)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, CoreArithmeticEchelonNs2 j y ∧ ConvexMeasureNs78 (algebraMap O K).range y)
    (hf : ∀ h < 2 * g, ∃ a ≠ (0 : K), ConvexMeasureNs78 (algebraMap O K).range (a • C.f h)) :
    (∀ f ∈ core_arithmetic_le_lem_82 (O := O) C.ring, f.order ≤ 0) ∧
      {k : ℕ | ∀ f ∈ core_arithmetic_le_lem_82 (O := O) C.ring, f.order ≠ -k}.encard = g := by
  classical
  set A := core_arithmetic_le_lem_82 (O := O) C.ring with hA
  have hU : ∀ {ι : Type} [Fintype ι] (z : ι → (ResidueField O)⸨X⸩),
      (∀ i, z i ∈ A ∧ z i ≠ 0 ∧ ∀ n < -((2 * g - 1 : ℕ) : ℤ), (z i).coeff n = 0) →
      Function.Injective (fun i => (z i).order) → Fintype.card ι + g ≤ 2 * g - 1 + 1 :=
    fun z hz hinj => matrix_linear_prop_lem_18 hS C hg hC hy (2 * g - 1) (by omega) z hz hinj
  have h_step_hyp_59630 : ∀ f : (ResidueField O)⸨X⸩, -((2 * g - 1 : ℕ) : ℤ) ≤ f.order →
      ∀ n < -((2 * g - 1 : ℕ) : ℤ), f.coeff n = 0 :=
    fun f hm n hn => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hm)
  have h_step_hyp_30152 : ∀ f ∈ A, f.order ≤ 0 := by
    intro f hfA
    by_contra hp
    push Not at hp
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; simp at hp
    have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, f ^ (m + 1) ≠ 0 ∧ (f ^ (m + 1)).order = ((m + 1 : ℕ) : ℤ) * f.order := by
      intro m
      induction m with
      | zero => simp [core_arithmetic_eq_zero_lem_46]
      | succ m ih =>
        refine ⟨pow_ne_zero _ core_arithmetic_eq_zero_lem_46, ?_⟩
        rw [pow_succ, HahnSeries.order_mul ih.1 core_arithmetic_eq_zero_lem_46, ih.2]
        push_cast
        ring
    have := hU (ι := Fin (g + 1)) (fun m => f ^ (m.1 + 1))
      (fun m => ⟨A.pow_mem hfA _, (deriv_coeff_nat_deg_le_lem_6 m).1, h_step_hyp_59630 _ (by
        rw [(deriv_coeff_nat_deg_le_lem_6 m).2]
        have : (0 : ℤ) ≤ ((m.1 + 1 : ℕ) : ℤ) * f.order := mul_nonneg (by positivity) hp.le
        omega)⟩)
      (fun m m' h => by
        simp only [(deriv_coeff_nat_deg_le_lem_6 _).2] at h
        have := mul_right_cancel₀ hp.ne' h
        exact Fin.ext (by exact_mod_cast Nat.succ_injective (by exact_mod_cast this)))
    simp at this
    omega
  refine ⟨h_step_hyp_30152, ?_⟩
  have hmonic : ∀ k, 2 * g ≤ k → ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) := by
    intro k hk
    obtain ⟨u, h_abs_le_hyp_170, hu1, hu0⟩ := mvpoly_poly_coeff_eq_zero_lem_16 C hg hy k hk
    have hc : (u.map (residue O)).coeff (-(k : ℤ)) = 1 := by simp [HahnSeries.map_coeff, hu1]
    have coeff_ne_zero_of_val_lem : u.map (residue O) ≠ 0 := fun h => by simp [h] at hc
    refine ⟨_, ⟨u, h_abs_le_hyp_170, rfl⟩, coeff_ne_zero_of_val_lem, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hc]; exact one_ne_zero)) ?_⟩
    by_contra hlt
    push Not at hlt
    apply mt HahnSeries.coeff_order_eq_zero.mp coeff_ne_zero_of_val_lem
    simp [HahnSeries.map_coeff, hu0 _ hlt]
  have hG : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} =
      (↑((Finset.range (2 * g)).filter (fun k : ℕ => ¬ ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ))) : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · intro h
      refine ⟨?_, fun ⟨f, hfA, _, hfo⟩ => h f hfA hfo⟩
      by_contra hk
      push Not at hk
      obtain ⟨f, hfA, -, hfo⟩ := hmonic k hk
      exact h f hfA hfo
    · rintro ⟨-, h⟩ f hfA hfo
      by_cases core_arithmetic_eq_zero_lem_46 : f = 0
      · subst core_arithmetic_eq_zero_lem_46
        simp only [HahnSeries.order_zero, zero_eq_neg, Nat.cast_eq_zero] at hfo
        subst hfo
        exact h ⟨1, A.one_mem, one_ne_zero, by simp⟩
      · exact h ⟨f, hfA, core_arithmetic_eq_zero_lem_46, hfo⟩
  rw [hG, Set.encard_coe_eq_coe_finsetCard]
  norm_cast
  set matrixLinearDef_228 := (Finset.range (2 * g)).filter (fun k : ℕ => ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ)) with h_dvd_hyp_186
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g))
    (fun k : ℕ => ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ))
  rw [Finset.card_range] at hsum
  have hle : matrixLinearDef_228.card + g ≤ 2 * g := by
    have hch : ∀ k : matrixLinearDef_228, ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) := fun k => (Finset.mem_filter.mp k.2).2
    choose schemesCurvesDef_654 h_mem_hyp_1534 h_step_hyp_21172 h_coeff_ne_hyp using hch
    have := hU schemesCurvesDef_654 (fun k => ⟨h_mem_hyp_1534 k, h_step_hyp_21172 k, h_step_hyp_59630 _ (by
        rw [h_coeff_ne_hyp k]
        have := Finset.mem_range.mp (Finset.mem_filter.mp k.2).1
        omega)⟩)
      (fun k k' h => by
        simp only [h_coeff_ne_hyp] at h
        exact Subtype.ext (by omega))
    simp only [Fintype.card_coe] at this
    omega
  have IsSumExistsPred28 : g ≤ matrixLinearDef_228.card := by
    obtain ⟨s, hs, hsA, h_inj_hyp_90⟩ := MatrixLinearNs234.card_mem_lem_50 C hC hf
    have hbound : ∀ z ∈ s, -((2 * g - 1 : ℕ) : ℤ) ≤ z.order ∧ z.order ≤ 0 := by
      intro z hz
      refine ⟨?_, h_step_hyp_30152 z (hsA z hz).1⟩
      by_contra hlt
      push Not at hlt
      exact mt HahnSeries.coeff_order_eq_zero.mp (hsA z hz).2.1 ((hsA z hz).2.2 _ hlt)
    rw [← hs]
    refine Finset.card_le_card_of_injOn (fun z => (-z.order).toNat) ?_ ?_
    · intro z hz
      have := hbound z hz
      simp only [h_dvd_hyp_186, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨by omega, z, (hsA z hz).1, (hsA z hz).2.1, by omega⟩
    · intro z hz z' hz' h
      have := hbound z hz
      have := hbound z' hz'
      exact h_inj_hyp_90 hz hz' (by simp only at h; omega)
  simp only [h_dvd_hyp_186, ne_eq] at hle IsSumExistsPred28 hsum ⊢
  omega

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.MatrixLinearNs236
