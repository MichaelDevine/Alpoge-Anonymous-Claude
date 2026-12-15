import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Genus

section value
variable {R : Type} [CommRing R]

private lemma supp_coeff_eq_lem_22 (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ))).Finite := by
  refine (Set.finite_Iic (-z.order).toNat).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by have := Int.self_le_toNat (-z.order); omega))

private lemma supp_coeff_eq_lem_14 (p : ℕ → R) (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ)) * p l).Finite :=
  (supp_coeff_eq_lem_22 z).subset (Function.support_mul_subset_left _ _)

private lemma schemes_curves_eq_lem_556 (p : ℕ → R) (u v : R⸨X⸩) : value_2 p (u + v) = value_2 p u + value_2 p v := by
  unfold value_2
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (supp_coeff_eq_lem_14 p u) (supp_coeff_eq_lem_14 p v)

private lemma combinatorics_graph_eq_of_coeff_lem_6 (p : ℕ → R) (r : R) (u : R⸨X⸩) : value_2 p (r • u) = r * value_2 p u := by
  unfold value_2
  rw [mul_finsum' _ _ (supp_coeff_eq_lem_14 p u)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private lemma sum_eq_lem_1944 {S : Type} [CommRing S] (φ : R →+* S) (p : ℕ → R) (z : R⸨X⸩) :
    φ (value_2 p z) = value_2 (φ ∘ p) (z.map φ) := by
  unfold value_2
  rw [show φ (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) = φ.toAddMonoidHom (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) from rfl,
    AddMonoidHom.map_finsum _ (supp_coeff_eq_lem_14 p z)]
  simp

end value

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {g : ℕ}

private def matrixLinearDef_50 (p : ℕ → K) : O⸨X⸩ →ₗ[O] K where
  toFun z := value_2 p (z.map (algebraMap O K))
  map_add' u v := by
    rw [← schemes_curves_eq_lem_556]; congr 1; ext n; simp
  map_smul' c u := by
    rw [RingHom.id_apply, Algebra.smul_def, ← combinatorics_graph_eq_of_coeff_lem_6]; congr 1; ext n; simp [Algebra.smul_def]

private lemma matrix_linear_eq_lem_4990 (p : ℕ → K) (z : O⸨X⸩) :
    matrixLinearDef_50 p z = value_2 p (z.map (algebraMap O K)) := rfl

private lemma matrix_linear_eq_lem_3738 (u v : O⸨X⸩) :
    (u * v).map (algebraMap O K) = u.map (algebraMap O K) * v.map (algebraMap O K) :=
  HahnSeries.map_mul (algebraMap O K).toNonUnitalRingHom

private lemma submodule_subset_lem (D : CoreArithmeticNs2430 O g) (hD : D.CoreArithmeticModelNs) :
    (D.ring : Set O⸨X⸩) ⊆ Submodule.span O (Set.range D.f) := by
  have hmul : ∀ x y : O⸨X⸩, x ∈ Submodule.span O (Set.range D.f) → y ∈ Submodule.span O (Set.range D.f) →
      x * y ∈ Submodule.span O (Set.range D.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hD.mul i j
      | zero => simp
      | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [mul_add]; exact Submodule.add_mem _ hu core_arithmetic_eq_lem_15176
      | smul r u _ hu =>
        rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
        exact Submodule.smul_mem _ _ hu
    | zero => simp
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [add_mul]; exact Submodule.add_mem _ hu core_arithmetic_eq_lem_15176
    | smul r u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul]
      exact Submodule.smul_mem _ _ hu
  have matrix_linear_le_lem_796 : (1 : O⸨X⸩) ∈ Submodule.span O (Set.range D.f) :=
    hD.one ▸ Submodule.subset_span ⟨0, rfl⟩
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have h := Submodule.smul_mem _ r matrix_linear_le_lem_796
    rw [← HahnSeries.C_mul_eq_smul, mul_one] at h
    have e : algebraMap O O⸨X⸩ r = HahnSeries.C r := by rw [HahnSeries.algebraMap_apply']; simp
    rw [SetLike.mem_coe, e]
    exact h
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => exact Submodule.add_mem _ hu core_arithmetic_eq_lem_15176
  | mul u v _ _ hu core_arithmetic_eq_lem_15176 => exact hmul u v hu core_arithmetic_eq_lem_15176

private lemma coeff_eq_lem_580 (D : CoreArithmeticNs2430 O g) (hD : D.CoreArithmeticModelNs) (c : ℕ →₀ O) {i : ℕ} (hi : i ∉ D.card_le_of_prime_lem_16) :
    (c.sum fun l r => r • D.f l).coeff (-(i : ℤ)) = c i := by
  rw [Finsupp.sum, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [hD.mvpoly_poly_submodule_exists_lem_28 i hi i hi]; simp
  · intro l _ hli
    by_cases hl : l ∈ D.card_le_of_prime_lem_16
    · simp [hD.zero l hl]
    · rw [hD.mvpoly_poly_submodule_exists_lem_28 l hl i hi]; simp [Ne.symm hli]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

private lemma submodule_mem_of_coeff_lem (D : CoreArithmeticNs2430 O g) (hD : D.CoreArithmeticModelNs) {z : O⸨X⸩} (hz : z ∈ Submodule.span O (Set.range D.f))
    {j : ℕ} (hj : 2 * g ≤ j) (h : ∀ i, j ≤ i → z.coeff (-(i : ℤ)) = 0) :
    z ∈ Submodule.span O (D.f '' Set.Iio j) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  · have hg : l ∉ D.card_le_of_prime_lem_16 := fun hg => by have := (hD.range l hg).2; omega
    have := h l (not_lt.mp hl)
    rw [coeff_eq_lem_580 D hD c hg] at this
    simp [this]

private lemma witt_subspace_ne_zero_lem_76 [Nontrivial O] {k : ℕ} {y : O⸨X⸩} (hy : CoreArithmeticEchelonNs2 k y) :
    y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have coeff_ne_zero_of_val_lem : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have hle := HahnSeries.order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem
  have IsSumExistsPred28 : -(k : ℤ) ≤ y.order := by
    by_contra h'
    exact (HahnSeries.coeff_order_eq_zero.not.mpr (HahnSeries.ne_zero_of_coeff_ne_zero coeff_ne_zero_of_val_lem))
      (hy.2 _ (not_le.mp h'))
  have ho : y.order = -(k : ℤ) := le_antisymm hle IsSumExistsPred28
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hy.1]⟩

private lemma core_arithmetic_prop_lem_2280 [Nontrivial O] {k m : ℕ} {y w : O⸨X⸩} (hy : CoreArithmeticEchelonNs2 k y) (hw : CoreArithmeticEchelonNs2 m w) :
    CoreArithmeticEchelonNs2 (k + m) (y * w) := by
  obtain ⟨hyo, artin_galois_eq_lem_3756⟩ := witt_subspace_ne_zero_lem_76 hy
  obtain ⟨hwo, hwl⟩ := witt_subspace_ne_zero_lem_76 hw
  have h1 : y.leadingCoeff * w.leadingCoeff ≠ 0 := by rw [artin_galois_eq_lem_3756, hwl, one_mul]; exact one_ne_zero
  have ho := HahnSeries.order_mul_of_ne_zero h1
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho, hyo, hwo]; push_cast at hn ⊢; omega)⟩
  have := HahnSeries.coeff_mul_order_add_order y w
  rw [hyo, hwo, artin_galois_eq_lem_3756, hwl, one_mul] at this
  push_cast
  rwa [neg_add]

private lemma combinatorics_graph_eq_lem_5658 (D : CoreArithmeticNs2430 O g) (hD : D.CoreArithmeticModelNs) {k : ℕ} (hk : 2 * g ≤ k) : CoreArithmeticEchelonNs2 k (D.f k) := by
  have hg : ∀ i, 2 * g ≤ i → i ∉ D.card_le_of_prime_lem_16 := fun i hi hg => by have := (hD.range i hg).2; omega
  refine ⟨by rw [hD.mvpoly_poly_submodule_exists_lem_28 k (hg k hk) k (hg k hk)]; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [hD.mvpoly_poly_submodule_exists_lem_28 k (hg k hk) i (hg i (by omega))]
  simp only [ite_eq_right_iff]
  omega

theorem matrix_linear_eq_lem_10598 : IsCoreArithmeticEqPred2214 := by
  intro _ _ O K _ _ _ _ _ _ g a D p y hD hP ha hy h_step_hyp_18768 zmodDef_48
  classical
  set φ := algebraMap O K
  have hinj : Function.Injective φ := IsFractionRing.injective O K
  have hf : ∀ l, matrixLinearDef_50 p (D.f l) = p l := by
    intro l
    have h1 : (D.map φ).f 0 = 1 := by
      show (D.f 0).map φ = 1
      rw [hD.one]; ext n; simp [HahnSeries.coeff_one, apply_ite φ]
    have := hP.2.2 l 0
    rw [hP.1, mul_one, h1, mul_one] at this
    rw [matrix_linear_eq_lem_4990, this]; rfl
  have hff : ∀ l k, matrixLinearDef_50 p (D.f l * D.f k) = p l * p k := by
    intro l k
    rw [matrix_linear_eq_lem_4990, matrix_linear_eq_lem_3738, hP.2.2 l k]; rfl
  have h_submodule_mem_hyp_76 : ∀ k, ∀ z ∈ Submodule.span O (Set.range D.f), matrixLinearDef_50 p (z * D.f k) = matrixLinearDef_50 p z * p k := by
    intro k z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; rw [hff, hf]
    | zero => simp
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [add_mul, map_add, map_add, hu, core_arithmetic_eq_lem_15176, add_mul]
    | smul r u _ hu =>
      have e : r • u * D.f k = r • (u * D.f k) := by
        rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]
      rw [e, map_smul, map_smul, hu, smul_mul_assoc]
  have h_mem_hyp_2074 : ∀ s : Set ℕ, ∀ z ∈ Submodule.span O (D.f '' s),
      matrixLinearDef_50 p z ∈ Submodule.span O (p '' s) := by
    intro s z hz
    have := Submodule.mem_map_of_mem (f := matrixLinearDef_50 p) hz
    rw [Submodule.map_span, Set.image_image] at this
    simpa only [hf] using this
  obtain ⟨o, ho⟩ := zmodDef_48
  have h_eq_hyp_114 := submodule_subset_lem D hD hy
  have hy' : matrixLinearDef_50 p y = φ o := ho.symm
  set m := a + 2 * g
  set N := Submodule.span O (p '' Set.Iio m)
  have core_arithmetic_eq_lem_7230 : ∀ j, p j ∈ N := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < m
      · exact Submodule.subset_span ⟨j, hj, rfl⟩
      have hk : 2 * g ≤ j - a := by omega
      have hmono := core_arithmetic_prop_lem_2280 h_step_hyp_18768 (combinatorics_graph_eq_lem_5658 D hD hk)
      rw [show a + (j - a) = j by omega] at hmono
      have h_step_hyp_20038 := combinatorics_graph_eq_lem_5658 D hD (show 2 * g ≤ j by omega)
      set z := D.f j - y * D.f (j - a)
      have hz : z ∈ Submodule.span O (Set.range D.f) :=
        Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
          (submodule_subset_lem D hD (Subalgebra.mul_mem _ hy (Algebra.subset_adjoin ⟨j - a, rfl⟩)))
      have hz' : z ∈ Submodule.span O (D.f '' Set.Iio j) := by
        refine submodule_mem_of_coeff_lem D hD hz (by omega) fun i hi => ?_
        rcases hi.lt_or_eq with hi | rfl
        · rw [HahnSeries.coeff_sub, h_step_hyp_20038.2 _ (by omega), hmono.2 _ (by omega), sub_zero]
        · rw [HahnSeries.coeff_sub, h_step_hyp_20038.1, hmono.1, sub_self]
      have hle : Submodule.span O (p '' Set.Iio j) ≤ N :=
        Submodule.span_le.mpr (by rintro _ ⟨l, hl, rfl⟩; exact ih l hl)
      have e : p j = matrixLinearDef_50 p z + o • p (j - a) := by
        rw [map_sub, hf, mul_comm y, ← mul_comm, h_submodule_mem_hyp_76 _ y h_eq_hyp_114, hy', Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.add_mem _ (hle (h_mem_hyp_2074 _ z hz')) (Submodule.smul_mem _ _ (ih _ (by omega)))
  have hrange : Submodule.span O (Set.range p) ≤ N :=
    Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact core_arithmetic_eq_lem_7230 l)
  have h_step_hyp_23066 : ∀ j, ∀ x ∈ N, p j • x ∈ N := by
    intro j x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, _, rfl⟩ := hx
      rw [smul_eq_mul, ← hff]
      have h := h_mem_hyp_2074 Set.univ _ (show D.f j * D.f l ∈ Submodule.span O (D.f '' Set.univ) by
        rw [Set.image_univ]; exact submodule_subset_lem D hD (Subalgebra.mul_mem _
          (Algebra.subset_adjoin ⟨j, rfl⟩) (Algebra.subset_adjoin ⟨l, rfl⟩)))
      rw [Set.image_univ] at h
      exact hrange h
    | zero => simp
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [smul_add]; exact Submodule.add_mem _ hu core_arithmetic_eq_lem_15176
    | smul r u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ _ hu
  have hint : ∀ j, IsIntegral O (p j) := by
    intro j
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span ((Set.finite_Iio m).image p)) (p j) (h_step_hyp_23066 j)
    intro hbot
    have h0 : p 0 ∈ N := core_arithmetic_eq_lem_7230 0
    rw [hbot, Submodule.mem_bot, hP.1] at h0
    exact one_ne_zero h0
  choose p₀ hp₀ using fun j => IsIntegrallyClosed.isIntegral_iff.mp (hint j)
  have hp : φ ∘ p₀ = p := funext hp₀
  refine ⟨p₀, ⟨hinj ?_, fun j hj => hinj ?_, fun a' b' => hinj ?_⟩, hp⟩
  · rw [hp₀, hP.1, map_one]
  · rw [hp₀, hP.2.1 j hj, map_zero]
  · rw [map_mul, hp₀, hp₀, sum_eq_lem_1944, hp, hP.2.2 a' b', matrix_linear_eq_lem_3738]; rfl

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
