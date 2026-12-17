import Proofs.General.AuxLemmas744

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109.LaurentLocalRingNs
open aux_sym_5167.aux_sym_7962.AuxNs3968
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem of_laurent_alg_hom_lem_22 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 1 Φ) {k : ℕ} {y : R⸨X⸩}
    (hy : AuxNs2916 k y) : AuxNs2916 k (Φ y) := by
  obtain ⟨h0, h1⟩ := hΦ (-(k : ℤ)) y hy.2
  refine ⟨?_, h0⟩
  rw [h1, hy.1]
  simp

private theorem aux_lem_6504 (k : ℕ) : AuxNs2916 k (single (-(k : ℤ)) (1 : R)) :=
  ⟨HahnSeries.coeff_single_same _ _, fun _ hn => HahnSeries.coeff_single_of_ne hn.ne⟩

private theorem aux_eq_lem_670 (k : ℕ) : (single (-1 : ℤ) (1 : R)) ^ k = single (-(k : ℤ)) 1 := by
  rw [HahnSeries.single_pow]
  simp

private theorem eq_of_ring_hom_lem_7 (ρ : R →+* R') (n : ℤ) : (single n (1 : R)).map ρ = single n (1 : R') := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_eq_lem_137 {g : ℕ} {C : AuxStruct209 R g} (hC : C.AuxNs91) (l : ℕ) {i : ℕ} (hi : 2 * g ≤ i) :
    (C.f l).coeff (-(i : ℤ)) = if i = l then 1 else 0 := by
  have hi' : i ∉ C.aux_sym_7455 := fun h => by
    have := (hC.range i h).2
    omega
  by_cases hl : l ∈ C.aux_sym_7455
  · have := (hC.range l hl).2
    rw [hC.zero l hl]
    simp [show i ≠ l by omega]
  · exact hC.aux_sym_8234 l hl i hi'

private def laurentFinsetSumDef_2 {g : ℕ} (C : AuxStruct209 R g) (j : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  C.f j + ∑ l ∈ Finset.range j, c l • C.f l

private theorem aux_mem_lem_2157 {g : ℕ} (C : AuxStruct209 R g) (j : ℕ) (c : ℕ → R) :
    laurentFinsetSumDef_2 C j c ∈ C.ring := by
  have hf : ∀ l, C.f l ∈ C.ring := fun l => Algebra.subset_adjoin (Set.mem_range_self l)
  exact add_mem (hf j) (Subalgebra.sum_mem _ fun l _ => mem_of_laurent_subalgebra_lem_7 _ _ (hf l))

private theorem aux_lem_13307 {g : ℕ} {C : AuxStruct209 R g} (hC : C.AuxNs91) {j : ℕ} (hj : 2 * g ≤ j)
    (c : ℕ → R) : AuxNs2916 j (laurentFinsetSumDef_2 C j c) := by
  have key : ∀ i : ℕ, j ≤ i → (laurentFinsetSumDef_2 C j c).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
    intro i hi
    simp only [laurentFinsetSumDef_2, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul]
    rw [coeff_eq_lem_137 hC j (by omega), Finset.sum_eq_zero, add_zero]
    intro l hl
    have : i ≠ l := by simp at hl; omega
    rw [coeff_eq_lem_137 hC l (by omega)]
    simp [this]
  refine ⟨by simpa using key j le_rfl, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [key i (by omega)]
  simp only [ite_eq_right_iff]
  omega

private theorem eq_of_ring_hom_lem_122 {g : ℕ} (C : AuxStruct209 R g) (ρ : R →+* R') (j : ℕ) (c : ℕ → R) :
    (laurentFinsetSumDef_2 C j c).map ρ = laurentFinsetSumDef_2 (C.map ρ) j (fun l => ρ (c l)) := by
  ext n
  simp [laurentFinsetSumDef_2, AuxStruct209.map, HahnSeries.coeff_sum, map_sum]

theorem laurent_alg_hom_eq_of_local_ring_lem (aux_sym_5141 : AuxStruct306) (aux_sym_2087 : aux_decl_999) {O : Type} [CommRing O]
    [IsLocalRing O] {g n : ℕ} {D : aux_sym_126 O g n} (hg : 0 < g) (h_step_41736 : IsUnit (small g : O)) (hD : D.AuxNs91)
    (h_step_21078 : (D.map (residue O)).aux_sym_9380) :
    ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩) (L : O⸨X⸩), auxDef_8378 1 Ψ ∧
      AuxNs232 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), AuxNs381 (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) ∧
      L ∈ D.ring ∧ Ψ L = y (2 * g) ∧ ∀ i, aux_sym_42 (D.val i) L ∈ maximalIdeal O := by
  have hS := aux_sym_5141.cells.aux_sym_10313
  obtain ⟨T, hT, h_step_17555⟩ := h_step_21078
  have h_step_41247 : (D.toAuxStruct209.map (residue O)).AuxNs91 :=
    ((hS.aux_sym_9134 O g D.toAuxStruct209 hD.1).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨Φ₁, ⟨hΦ₁, h_step_18579⟩, -⟩ := hS.root (ResidueField O) 1 T one_pos (by simp) hT
  have h_step_9726 : Φ₁ T = single (-1 : ℤ) 1 := by simpa using h_step_18579
  have h_step_26651 : auxDef_8378 1 Φ₁.symm := by
    simpa using (((hS.aux_sym_7914 (ResidueField O)).2 1).2 Φ₁ hΦ₁).1
  have h_step_54640 : ∀ j : ℕ, T ^ j = Φ₁.symm (single (-(j : ℤ)) 1) := by
    intro j
    rw [← aux_eq_lem_670, ← h_step_9726, ← map_pow, AlgEquiv.symm_apply_apply]
  have h_step_9740 : ∀ j : ℕ, AuxNs2916 j (T ^ j) := fun j => by
    rw [h_step_54640 j]
    exact of_laurent_alg_hom_lem_22 h_step_26651 (aux_lem_6504 j)
  have h_step_40126 : ∀ j : ℕ, Φ₁ (T ^ j) = single (-(j : ℤ)) 1 := fun j => by
    rw [h_step_54640 j, AlgEquiv.apply_symm_apply]
  have h_step_53563 : ∀ j, 2 * g ≤ j →
      T ^ j = laurentFinsetSumDef_2 (D.toAuxStruct209.map (residue O)) j (fun l => (T ^ j).coeff (-(l : ℤ))) := by
    intro j hj
    have aux_sym_4200 := ((hS.aux_sym_9134 _ g _ h_step_41247).1 (T ^ j)).1 (h_step_17555 j hj).1
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))] at aux_sym_4200
    · conv_lhs => rw [aux_sym_4200]
      rw [Finset.sum_range_succ, (h_step_9740 j).1, one_smul, add_comm]
      rfl
    · intro l hl
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
      by_contra hlj
      exact hl (by rw [(h_step_9740 j).2 _ (by omega), zero_smul])
  let σ := Function.surjInv (residue_surjective (R := O))
  let L : ℕ → O⸨X⸩ := fun j => laurentFinsetSumDef_2 D.toAuxStruct209 j (fun l => σ ((T ^ j).coeff (-(l : ℤ))))
  have h_step_12353 : ∀ j, 2 * g ≤ j → (L j).map (residue O) = T ^ j := by
    intro j hj
    rw [eq_of_ring_hom_lem_122]
    simp only [σ, Function.surjInv_eq]
    exact (h_step_53563 j hj).symm
  have h_step_1491 : ∀ j, 2 * g ≤ j → AuxNs2916 j (L j) := fun j hj => aux_lem_13307 hD.1 hj _
  have hunit : IsUnit ((2 * g : ℕ) : O) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) h_step_41736
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨Θ, ⟨hΘ, h_step_17309⟩, -⟩ := hS.root O (2 * g) (L (2 * g)) (by omega) hunit (h_step_1491 _ le_rfl)
  obtain ⟨aux_sym_2771, h_step_42604, h_step_16809⟩ :=
    (((hS.aux_sym_7914 O).2 1).2 Θ hΘ).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at h_step_42604
  have h_step_20012 : aux_sym_2771 = Φ₁ := by
    have h_step_34749 : IsUnit ((2 * g : ℕ) : ResidueField O) := by
      rw [← map_natCast (residue O)]
      exact hunit.map _
    obtain ⟨Φ₀, -, huniq⟩ := hS.root (ResidueField O) (2 * g) (T ^ (2 * g)) (by omega) h_step_34749 (h_step_9740 _)
    have h1 : aux_sym_2771 = Φ₀ := huniq aux_sym_2771 ⟨h_step_42604, by
      rw [← h_step_12353 _ le_rfl, h_step_16809, h_step_17309, eq_of_ring_hom_lem_7]⟩
    have h2 : Φ₁ = Φ₀ := huniq Φ₁ ⟨hΦ₁, by rw [h_step_40126]⟩
    rw [h1, h2]
  have h_step_23599 : ∀ j, 2 * g ≤ j → (Θ (L j)).map (residue O) = single (-(j : ℤ)) 1 := by
    intro j hj
    rw [← h_step_16809, h_step_12353 j hj, h_step_20012, h_step_40126]
  refine ⟨Θ, fun j => Θ (L j), L (2 * g), hΘ, ⟨h_step_17309, fun j hj => ⟨Subalgebra.mem_map.2 ⟨L j,
    aux_mem_lem_2157 D.toAuxStruct209 _ _, rfl⟩, of_laurent_alg_hom_lem_22 hΘ (h_step_1491 j hj.1)⟩⟩, fun j hj n => ?_,
    aux_mem_lem_2157 D.toAuxStruct209 _ _, rfl, fun i => ?_⟩
  · have hn := congrArg (fun y : (ResidueField O)⸨X⸩ => y.coeff n) (h_step_23599 j hj.1)
    simp only [HahnSeries.map_coeff] at hn
    show (Θ (L j) - single (-(j : ℤ)) 1).coeff n ∈ maximalIdeal O
    rw [← residue_eq_zero_iff, HahnSeries.coeff_sub, map_sub, hn, ← eq_of_ring_hom_lem_7 (residue O), HahnSeries.map_coeff,
      sub_self]
  · rw [← residue_eq_zero_iff]
    have aux_sym_6589 := ((aux_sym_2087 O g D.toAuxStruct209 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 (ResidueField O) (residue O)
    rw [← aux_sym_6589.2, h_step_12353 _ le_rfl]
    exact (h_step_17555 (2 * g) le_rfl).2 i

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109.LaurentLocalRingNs
