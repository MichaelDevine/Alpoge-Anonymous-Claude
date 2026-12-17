import Proofs.General.AuxLemmas744

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968

section value
variable {R : Type} [CommRing R]

private lemma coeff_of_laurent_lem_6 (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ))).Finite := by
  refine (Set.finite_Iic (-z.order).toNat).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by have := Int.self_le_toNat (-z.order); omega))

private lemma coeff_of_laurent_lem_4 (p : ℕ → R) (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ)) * p l).Finite :=
  (coeff_of_laurent_lem_6 z).subset (Function.support_mul_subset_left _ _)

private lemma aux_lem_4782 (p : ℕ → R) (u v : R⸨X⸩) : aux_sym_42 p (u + v) = aux_sym_42 p u + aux_sym_42 p v := by
  unfold aux_sym_42
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (coeff_of_laurent_lem_4 p u) (coeff_of_laurent_lem_4 p v)

private lemma aux_eq_lem_9193 (p : ℕ → R) (r : R) (u : R⸨X⸩) : aux_sym_42 p (r • u) = r * aux_sym_42 p u := by
  unfold aux_sym_42
  rw [mul_finsum' _ _ (coeff_of_laurent_lem_4 p u)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private lemma eq_of_ring_hom_lem_333 {S : Type} [CommRing S] (φ : R →+* S) (p : ℕ → R) (z : R⸨X⸩) :
    φ (aux_sym_42 p z) = aux_sym_42 (φ ∘ p) (z.map φ) := by
  unfold aux_sym_42
  rw [show φ (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) = φ.toAddMonoidHom (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) from rfl,
    AddMonoidHom.map_finsum _ (coeff_of_laurent_lem_4 p z)]
  simp

end value

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {g : ℕ}

private def linearMapDef_3 (p : ℕ → K) : O⸨X⸩ →ₗ[O] K where
  toFun z := aux_sym_42 p (z.map (algebraMap O K))
  map_add' u v := by
    rw [← aux_lem_4782]; congr 1; ext n; simp
  map_smul' c u := by
    rw [RingHom.id_apply, Algebra.smul_def, ← aux_eq_lem_9193]; congr 1; ext n; simp [Algebra.smul_def]

private lemma alg_hom_eq_of_laurent_lem_4 (p : ℕ → K) (z : O⸨X⸩) :
    linearMapDef_3 p z = aux_sym_42 p (z.map (algebraMap O K)) := rfl

private lemma alg_hom_eq_of_laurent_lem_3 (u v : O⸨X⸩) :
    (u * v).map (algebraMap O K) = u.map (algebraMap O K) * v.map (algebraMap O K) :=
  HahnSeries.map_mul (algebraMap O K).toNonUnitalRingHom

private lemma laurent_submodule_subset_lem (D : AuxStruct209 O g) (hD : D.AuxNs91) :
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
      | add u v _ _ hu aux_sym_6589 => rw [mul_add]; exact Submodule.add_mem _ hu aux_sym_6589
      | smul r u _ hu =>
        rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
        exact Submodule.smul_mem _ _ hu
    | zero => simp
    | add u v _ _ hu aux_sym_6589 => rw [add_mul]; exact Submodule.add_mem _ hu aux_sym_6589
    | smul r u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul]
      exact Submodule.smul_mem _ _ hu
  have aux_sym_3753 : (1 : O⸨X⸩) ∈ Submodule.span O (Set.range D.f) :=
    hD.one ▸ Submodule.subset_span ⟨0, rfl⟩
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have h := Submodule.smul_mem _ r aux_sym_3753
    rw [← HahnSeries.C_mul_eq_smul, mul_one] at h
    have e : algebraMap O O⸨X⸩ r = HahnSeries.C r := by rw [HahnSeries.algebraMap_apply']; simp
    rw [SetLike.mem_coe, e]
    exact h
  | add u v _ _ hu aux_sym_6589 => exact Submodule.add_mem _ hu aux_sym_6589
  | mul u v _ _ hu aux_sym_6589 => exact hmul u v hu aux_sym_6589

private lemma coeff_sum_eq_lem_27 (D : AuxStruct209 O g) (hD : D.AuxNs91) (c : ℕ →₀ O) {i : ℕ} (hi : i ∉ D.aux_sym_7455) :
    (c.sum fun l r => r • D.f l).coeff (-(i : ℤ)) = c i := by
  rw [Finsupp.sum, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [hD.aux_sym_8234 i hi i hi]; simp
  · intro l _ hli
    by_cases hl : l ∈ D.aux_sym_7455
    · simp [hD.zero l hl]
    · rw [hD.aux_sym_8234 l hl i hi]; simp [Ne.symm hli]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

private lemma submodule_mem_of_laurent_coeff_lem (D : AuxStruct209 O g) (hD : D.AuxNs91) {z : O⸨X⸩} (hz : z ∈ Submodule.span O (Set.range D.f))
    {j : ℕ} (hj : 2 * g ≤ j) (h : ∀ i, j ≤ i → z.coeff (-(i : ℤ)) = 0) :
    z ∈ Submodule.span O (D.f '' Set.Iio j) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  · have hg : l ∉ D.aux_sym_7455 := fun hg => by have := (hD.range l hg).2; omega
    have := h l (not_lt.mp hl)
    rw [coeff_sum_eq_lem_27 D hD c hg] at this
    simp [this]

private lemma of_laurent_lem_9 [Nontrivial O] {k : ℕ} {y : O⸨X⸩} (hy : AuxNs2916 k y) :
    y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have aux_sym_8036 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have hle := HahnSeries.order_le_of_coeff_ne_zero aux_sym_8036
  have aux_sym_1561 : -(k : ℤ) ≤ y.order := by
    by_contra h'
    exact (HahnSeries.coeff_order_eq_zero.not.mpr (HahnSeries.ne_zero_of_coeff_ne_zero aux_sym_8036))
      (hy.2 _ (not_le.mp h'))
  have ho : y.order = -(k : ℤ) := le_antisymm hle aux_sym_1561
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hy.1]⟩

private lemma of_laurent_lem_22 [Nontrivial O] {k m : ℕ} {y w : O⸨X⸩} (hy : AuxNs2916 k y) (hw : AuxNs2916 m w) :
    AuxNs2916 (k + m) (y * w) := by
  obtain ⟨hyo, aux_sym_4173⟩ := of_laurent_lem_9 hy
  obtain ⟨hwo, hwl⟩ := of_laurent_lem_9 hw
  have h1 : y.leadingCoeff * w.leadingCoeff ≠ 0 := by rw [aux_sym_4173, hwl, one_mul]; exact one_ne_zero
  have ho := HahnSeries.order_mul_of_ne_zero h1
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho, hyo, hwo]; push_cast at hn ⊢; omega)⟩
  have := HahnSeries.coeff_mul_order_add_order y w
  rw [hyo, hwo, aux_sym_4173, hwl, one_mul] at this
  push_cast
  rwa [neg_add]

private lemma aux_lem_29748 (D : AuxStruct209 O g) (hD : D.AuxNs91) {k : ℕ} (hk : 2 * g ≤ k) : AuxNs2916 k (D.f k) := by
  have hg : ∀ i, 2 * g ≤ i → i ∉ D.aux_sym_7455 := fun i hi hg => by have := (hD.range i hg).2; omega
  refine ⟨by rw [hD.aux_sym_8234 k (hg k hk) k (hg k hk)]; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [hD.aux_sym_8234 k (hg k hk) i (hg i (by omega))]
  simp only [ite_eq_right_iff]
  omega

theorem aux_lem_25025 : auxDef_10498 := by
  intro _ _ O K _ _ _ _ _ _ g a D p y hD hP ha hy h_step_16576 aux_sym_1515
  classical
  set φ := algebraMap O K
  have hinj : Function.Injective φ := IsFractionRing.injective O K
  have hf : ∀ l, linearMapDef_3 p (D.f l) = p l := by
    intro l
    have h1 : (D.map φ).f 0 = 1 := by
      show (D.f 0).map φ = 1
      rw [hD.one]; ext n; simp [HahnSeries.coeff_one, apply_ite φ]
    have := hP.2.2 l 0
    rw [hP.1, mul_one, h1, mul_one] at this
    rw [alg_hom_eq_of_laurent_lem_4, this]; rfl
  have hff : ∀ l k, linearMapDef_3 p (D.f l * D.f k) = p l * p k := by
    intro l k
    rw [alg_hom_eq_of_laurent_lem_4, alg_hom_eq_of_laurent_lem_3, hP.2.2 l k]; rfl
  have h_step_54132 : ∀ k, ∀ z ∈ Submodule.span O (Set.range D.f), linearMapDef_3 p (z * D.f k) = linearMapDef_3 p z * p k := by
    intro k z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; rw [hff, hf]
    | zero => simp
    | add u v _ _ hu aux_sym_6589 => rw [add_mul, map_add, map_add, hu, aux_sym_6589, add_mul]
    | smul r u _ hu =>
      have e : r • u * D.f k = r • (u * D.f k) := by
        rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]
      rw [e, map_smul, map_smul, hu, smul_mul_assoc]
  have h_step_26873 : ∀ s : Set ℕ, ∀ z ∈ Submodule.span O (D.f '' s),
      linearMapDef_3 p z ∈ Submodule.span O (p '' s) := by
    intro s z hz
    have := Submodule.mem_map_of_mem (f := linearMapDef_3 p) hz
    rw [Submodule.map_span, Set.image_image] at this
    simpa only [hf] using this
  obtain ⟨o, ho⟩ := aux_sym_1515
  have h_step_749 := laurent_submodule_subset_lem D hD hy
  have hy' : linearMapDef_3 p y = φ o := ho.symm
  set m := a + 2 * g
  set N := Submodule.span O (p '' Set.Iio m)
  have aux_sym_3246 : ∀ j, p j ∈ N := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < m
      · exact Submodule.subset_span ⟨j, hj, rfl⟩
      have hk : 2 * g ≤ j - a := by omega
      have hmono := of_laurent_lem_22 h_step_16576 (aux_lem_29748 D hD hk)
      rw [show a + (j - a) = j by omega] at hmono
      have h_step_17731 := aux_lem_29748 D hD (show 2 * g ≤ j by omega)
      set z := D.f j - y * D.f (j - a)
      have hz : z ∈ Submodule.span O (Set.range D.f) :=
        Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
          (laurent_submodule_subset_lem D hD (Subalgebra.mul_mem _ hy (Algebra.subset_adjoin ⟨j - a, rfl⟩)))
      have hz' : z ∈ Submodule.span O (D.f '' Set.Iio j) := by
        refine submodule_mem_of_laurent_coeff_lem D hD hz (by omega) fun i hi => ?_
        rcases hi.lt_or_eq with hi | rfl
        · rw [HahnSeries.coeff_sub, h_step_17731.2 _ (by omega), hmono.2 _ (by omega), sub_zero]
        · rw [HahnSeries.coeff_sub, h_step_17731.1, hmono.1, sub_self]
      have hle : Submodule.span O (p '' Set.Iio j) ≤ N :=
        Submodule.span_le.mpr (by rintro _ ⟨l, hl, rfl⟩; exact ih l hl)
      have e : p j = linearMapDef_3 p z + o • p (j - a) := by
        rw [map_sub, hf, mul_comm y, ← mul_comm, h_step_54132 _ y h_step_749, hy', Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.add_mem _ (hle (h_step_26873 _ z hz')) (Submodule.smul_mem _ _ (ih _ (by omega)))
  have hrange : Submodule.span O (Set.range p) ≤ N :=
    Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact aux_sym_3246 l)
  have h_step_20424 : ∀ j, ∀ x ∈ N, p j • x ∈ N := by
    intro j x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, _, rfl⟩ := hx
      rw [smul_eq_mul, ← hff]
      have h := h_step_26873 Set.univ _ (show D.f j * D.f l ∈ Submodule.span O (D.f '' Set.univ) by
        rw [Set.image_univ]; exact laurent_submodule_subset_lem D hD (Subalgebra.mul_mem _
          (Algebra.subset_adjoin ⟨j, rfl⟩) (Algebra.subset_adjoin ⟨l, rfl⟩)))
      rw [Set.image_univ] at h
      exact hrange h
    | zero => simp
    | add u v _ _ hu aux_sym_6589 => rw [smul_add]; exact Submodule.add_mem _ hu aux_sym_6589
    | smul r u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ _ hu
  have hint : ∀ j, IsIntegral O (p j) := by
    intro j
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span ((Set.finite_Iio m).image p)) (p j) (h_step_20424 j)
    intro hbot
    have h0 : p 0 ∈ N := aux_sym_3246 0
    rw [hbot, Submodule.mem_bot, hP.1] at h0
    exact one_ne_zero h0
  choose p₀ hp₀ using fun j => IsIntegrallyClosed.isIntegral_iff.mp (hint j)
  have hp : φ ∘ p₀ = p := funext hp₀
  refine ⟨p₀, ⟨hinj ?_, fun j hj => hinj ?_, fun a' b' => hinj ?_⟩, hp⟩
  · rw [hp₀, hP.1, map_one]
  · rw [hp₀, hP.2.1 j hj, map_zero]
  · rw [map_mul, hp₀, hp₀, eq_of_ring_hom_lem_333, hp, hP.2.2 a' b', alg_hom_eq_of_laurent_lem_3]; rfl

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
