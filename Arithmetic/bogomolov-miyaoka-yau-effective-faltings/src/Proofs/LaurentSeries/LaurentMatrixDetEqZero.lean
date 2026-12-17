import Proofs.LaurentSeries.LaurentLocalRingRingHom3

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentMatrixNs3

open aux_sym_5167.aux_sym_7962.AuxNs3968 aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentLocalRingNs3

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]


theorem aux_lem_4888 {g : ℕ} (C : AuxStruct209 K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, AuxNs2916 j y ∧ AuxNs381 (algebraMap O K).range y)
    (Cb : AuxStruct209 (ResidueField O) g) (h_step_8670 : Cb.AuxNs91) (h_step_36186 : Cb.AuxNs124) (h_step_2827 : Cb.ring = aux_decl_260 C.ring)
    (j N : ℕ) (hj : j ∉ Cb.aux_sym_7455) (h_step_29609 : j ≤ N) (hN : 2 * g ≤ N + 1) :
    ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧ (∀ n < -(N : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ Cb.aux_sym_7455, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  classical
  set T : Finset ℕ := (Finset.range (N + 1)).filter (· ∉ Cb.aux_sym_7455) with hT
  have hlift : ∀ l : T, ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = Cb.f l ∧
      ∀ n < -(N : ℤ), y.coeff n = 0 := by
    intro l
    have hl := Finset.mem_filter.1 l.2
    have h_step_8977 := Finset.mem_range.1 hl.1
    refine laurent_alg_hom_eq_zero_lem_2 C hg hy ?_ N hN ?_
    · rw [← h_step_2827]; exact Algebra.subset_adjoin ⟨l, rfl⟩
    · intro n hn
      have := h_step_36186 l (n + l) (by omega)
      simpa [AuxStruct209.c] using this
  choose y hyA hyr h_step_18367 using hlift
  let M : Matrix T T O := Matrix.of fun l i => (y l).coeff (-(i : ℤ))
  have hMr : M.map (residue O) = 1 := by
    ext l i
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have := congrArg (fun z => HahnSeries.coeff z (-((i : ℕ) : ℤ))) (hyr l)
    simp only [HahnSeries.map_coeff] at this
    rw [this, h_step_8670.aux_sym_8234 l (Finset.mem_filter.1 l.2).2 i (Finset.mem_filter.1 i.2).2]
    by_cases h : l = i
    · subst h; simp
    · have h' : (i : ℕ) ≠ l := fun e => h (Subtype.ext e.symm)
      simp [h, h']
  have aux_sym_6395 : IsUnit M.det := by
    have h1 : residue O M.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hMr, Matrix.det_one]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h1]; exact one_ne_zero)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M aux_sym_6395
  let aux_sym_3524 : T := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj⟩⟩
  have h_step_36023 : ∀ n, (∑ l, HahnSeries.C (M⁻¹ aux_sym_3524 l) * y l).coeff n = ∑ l, M⁻¹ aux_sym_3524 l * (y l).coeff n := by
    intro n
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨∑ l, HahnSeries.C (M⁻¹ aux_sym_3524 l) * y l, ?_, ?_, ?_⟩
  · have : (∑ l, HahnSeries.C (M⁻¹ aux_sym_3524 l) * y l).map (algebraMap O K) =
        ∑ l, HahnSeries.C (algebraMap O K (M⁻¹ aux_sym_3524 l)) * (y l).map (algebraMap O K) := by
      change laurentRingHomDef_3 (algebraMap O K) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]
      congr 1
      exact HahnSeries.map_C _ _
    rw [this]
    refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ (hyA l)
    rw [HahnSeries.C_apply, ← laurent_alg_hom_eq_lem_28]
    exact Subalgebra.algebraMap_mem _ _
  · intro n hn
    rw [h_step_36023]
    exact Finset.sum_eq_zero fun l _ => by rw [h_step_18367 l n hn, mul_zero]
  · intro i hi aux_sym_11024
    have h_step_53039 : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
    rw [h_step_36023]
    have := congrFun (congrFun hinv aux_sym_3524) ⟨i, h_step_53039⟩
    rw [Matrix.mul_apply] at this
    simp only [M, Matrix.of_apply] at this
    rw [this, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [aux_sym_3524]
    · have h' : aux_sym_3524 ≠ ⟨i, h_step_53039⟩ := fun e => h (congrArg Subtype.val e).symm
      simp [h, h']


private theorem lt_of_finset_card_lem {g : ℕ} (G : Finset ℕ) (hG : G.card = g) (h_step_44704 : ∀ i ∈ G, 1 ≤ i ∧ i < 2 * g) :
    (∀ a : Fin g, Nat.nth (· ∉ G) a ∉ G ∧ Nat.nth (· ∉ G) a < 2 * g) ∧
    Function.Injective (fun a : Fin g => Nat.nth (· ∉ G) a) ∧
    ∀ i < 2 * g, i ∉ G → ∃ a : Fin g, Nat.nth (· ∉ G) a = i := by
  classical
  have hinf : (Set.ofPred (· ∉ G)).Infinite := by
    have : Set.ofPred (· ∉ G) = (↑G : Set ℕ)ᶜ := rfl
    rw [this]; exact G.finite_toSet.infinite_compl
  have h_step_40890 : Nat.count (· ∉ G) (2 * g) = g := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_not, Finset.card_sdiff]
    have hsub : G ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (h_step_44704 i hi).2
    have : Finset.filter (· ∈ G) (Finset.range (2 * g)) = G := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨(h_step_44704 i h).2, h⟩⟩
    rw [this, Finset.card_range, Finset.inter_eq_left.2 hsub, hG]
    omega
  refine ⟨fun a => ⟨Nat.nth_mem_of_infinite hinf a, Nat.nth_lt_of_lt_count (by rw [h_step_40890]; exact a.2)⟩,
    fun a b h => Fin.ext (Nat.nth_injective hinf h), fun i hi h_step_17209 => ?_⟩
  refine ⟨⟨Nat.count (· ∉ G) i, ?_⟩, Nat.nth_count h_step_17209⟩
  rw [← h_step_40890]; exact Nat.count_strict_mono h_step_17209 hi

private theorem eq_of_laurent_coeff_lem_10 {R : Type} [CommRing R] {g : ℕ} (D : AuxStruct209 R g) (hD : D.AuxNs91)
    (hb : ∀ y : R⸨X⸩, y ∈ D.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • D.f l) {y : R⸨X⸩} (hy : y ∈ D.ring) (j : ℕ)
    (hyc : ∀ l ∉ D.aux_sym_7455, y.coeff (-(l : ℤ)) = if l = j then 1 else 0) (hj : j ∉ D.aux_sym_7455) : y = D.f j := by
  rw [(hb y).1 hy, finsum_eq_single _ j]
  · rw [hyc j hj, if_pos rfl, one_smul]
  · intro l hl
    by_cases h_step_40934 : l ∈ D.aux_sym_7455
    · rw [hD.zero l h_step_40934, smul_zero]
    · rw [hyc l h_step_40934, if_neg hl, zero_smul]

private theorem submodule_mem_of_laurent_coeff_lem_2 {g : ℕ} {C : AuxStruct209 K g} (hg : 0 < g) (hC : C.AuxNs91)
    (hb : ∀ y : K⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hsurj : ∀ i < 2 * g, i ∉ C.aux_sym_7455 → ∃ a : Fin g, Nat.nth (· ∉ C.aux_sym_7455) a = i)
    {y : K⸨X⸩} (hy : y ∈ C.ring) (aux_sym_8976 : ∀ n < -((2 * g - 1 : ℕ) : ℤ), y.coeff n = 0) :
    y ∈ Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.aux_sym_7455) a)) := by
  classical
  rw [(hb y).1 hy, finsum_eq_sum_of_support_subset _ (s := Finset.range (2 * g))]
  · refine Submodule.sum_mem _ fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    by_cases h_step_40934 : l ∈ C.aux_sym_7455
    · rw [hC.zero l h_step_40934, smul_zero]; exact Submodule.zero_mem _
    · obtain ⟨a, ha⟩ := hsurj l hl h_step_40934
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by simp [ha]⟩)
  · intro l hl
    simp only [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (by rw [aux_sym_8976 _ (by omega), zero_smul])

private theorem coeff_eq_of_laurent_ring_hom_lem_2 {R : Type} [CommRing R] (σ : O →+* R) (S : Finset ℕ) {e : O⸨X⸩} {j N : ℕ}
    (h_step_29609 : j ≤ N) (heN : ∀ n < -(N : ℤ), e.coeff n = 0)
    (aux_sym_7728 : ∀ i ∉ S, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    ∀ l ∉ S, (e.map σ).coeff (-(l : ℤ)) = if l = j then 1 else 0 := by
  intro l hl
  simp only [HahnSeries.map_coeff]
  by_cases h_step_8977 : l ≤ N
  · rw [aux_sym_7728 l hl h_step_8977]; split_ifs <;> simp
  · rw [heN _ (by omega), if_neg (by omega), map_zero]

theorem laurent_alg_hom_eq_lem_9 (hS : AuxNs347) {g : ℕ} (C : AuxStruct209 K g) (hg : 0 < g) (hC : C.AuxNs91)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, AuxNs2916 j y ∧ AuxNs381 (algebraMap O K).range y)
    (Cb : AuxStruct209 (ResidueField O) g) (h_step_8670 : Cb.AuxNs91) (h_step_36186 : Cb.AuxNs124) (h_step_2827 : Cb.ring = aux_decl_260 C.ring) :
    ∃ C' : AuxStruct209 K g, C'.AuxNs91 ∧ C'.aux_sym_7455 = Cb.aux_sym_7455 ∧ C'.ring = C.ring ∧
      ∀ j, ∃ y : O⸨X⸩, y.map (algebraMap O K) = C'.f j ∧ y.map (residue O) = Cb.f j := by
  classical
  set S := Cb.aux_sym_7455 with h_step_38171
  obtain ⟨h_step_17771, h_step_31514, h_step_43792⟩ := lt_of_finset_card_lem S h_step_8670.card h_step_8670.range
  obtain ⟨h_step_13127, h_step_55393, h_step_26642⟩ := lt_of_finset_card_lem C.aux_sym_7455 hC.card hC.range
  have h_step_30018 := (hS.aux_sym_9134 K g C hC).1
  have hE : ∀ b : Fin g, ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧
      (∀ n < -((2 * g - 1 : ℕ) : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ S, i ≤ 2 * g - 1 → e.coeff (-(i : ℤ)) = if i = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    aux_lem_4888 C hg hy Cb h_step_8670 h_step_36186 h_step_2827 _ _ (h_step_17771 b).1 (by have := (h_step_17771 b).2; omega) (by omega)
  choose e h_step_39651 heN aux_sym_7728 using hE
  set E : Fin g → K⸨X⸩ := fun b => (e b).map (algebraMap O K) with h_step_41183
  have h_step_7328 : ∀ b, ∀ l ∉ S, (E b).coeff (-(l : ℤ)) = if l = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    coeff_eq_of_laurent_ring_hom_lem_2 _ S (by have := (h_step_17771 b).2; omega) (heN b) (aux_sym_7728 b)
  set V := Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.aux_sym_7455) a)) with hV
  have h_step_41553 : Submodule.span K (Set.range E) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine submodule_mem_of_laurent_coeff_lem_2 hg hC h_step_30018 h_step_26642 (h_step_39651 b) fun n hn => ?_
    simp only [h_step_41183, HahnSeries.map_coeff, heN b n hn, map_zero]
  have h_step_26403 : LinearIndependent K E := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ b
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single b] at this
    · rw [h_step_7328 b _ (h_step_17771 b).1, if_pos rfl, mul_one] at this; exact this
    · intro b' _ hb'
      rw [h_step_7328 b' _ (h_step_17771 b).1, if_neg (fun h => hb' (h_step_31514 h).symm), mul_zero]
    · simp
  have h_step_26873 : Submodule.span K (Set.range E) = V := by
    have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_le h_step_41553 ?_
    rw [finrank_span_eq_card h_step_26403]
    exact finrank_range_le_card (R := K) (fun a : Fin g => C.f (Nat.nth (· ∉ C.aux_sym_7455) a))
  have hunit : IsUnit (C.laurentMatrixDetDef (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) S) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply aux_sym_10642
    set w := ∑ a, v a • C.f (Nat.nth (· ∉ C.aux_sym_7455) a) with hw
    have hwV : w ∈ Submodule.span K (Set.range E) := by
      rw [h_step_26873]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hwV
    have h_step_45916 : β = 0 := by
      funext b
      have h1 := congrFun aux_sym_6589 b
      simp only [Matrix.vecMul, dotProduct, AuxStruct209.laurentMatrixDetDef, Matrix.of_apply, AlgEquiv.coe_refl, id_eq,
        Pi.zero_apply] at h1
      have h2 := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
      simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at h2
      rw [Finset.sum_eq_single b] at h2
      · rw [h_step_7328 b _ (h_step_17771 b).1, if_pos rfl, mul_one] at h2
        rw [h2]
        simpa using h1
      · intro b' _ hb'
        rw [h_step_7328 b' _ (h_step_17771 b).1, if_neg (fun h => hb' (h_step_31514 h).symm), mul_zero]
      · simp
    have hw0 : w = 0 := by rw [← hβ, h_step_45916]; simp
    funext a
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ C.aux_sym_7455) a : ℕ) : ℤ))) hw0
    simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · rw [hC.aux_sym_8234 _ (h_step_13127 a).1 _ (h_step_13127 a).1, if_pos rfl, mul_one] at this; exact this
    · intro a' _ ha'
      rw [hC.aux_sym_8234 _ (h_step_13127 a').1 _ (h_step_13127 a).1, if_neg (fun h => ha' (h_step_55393 h).symm), mul_zero]
    · simp
  obtain ⟨C', hC', h_step_26686, hiso⟩ := (hS.move K g C 1 AlgEquiv.refl S hC (hS.aux_sym_7914 K).1
    ⟨h_step_8670.card, h_step_8670.range⟩).1 hunit
  have h_step_35653 : C'.ring = C.ring := by
    rw [← hiso.2]
    ext x
    simp [Subalgebra.mem_map]
  have h_step_21486 := (hS.aux_sym_9134 K g C' hC').1
  have h_step_44603 := (hS.aux_sym_9134 (ResidueField O) g Cb h_step_8670).1
  refine ⟨C', hC', h_step_26686, h_step_35653, fun j => ?_⟩
  by_cases hj : j ∈ S
  · refine ⟨0, ?_, ?_⟩
    · rw [hC'.zero j (h_step_26686 ▸ hj)]; ext; simp
    · rw [h_step_8670.zero j hj]; ext; simp
  · obtain ⟨e, h_step_39651, heN, aux_sym_7728⟩ := aux_lem_4888 C hg hy Cb h_step_8670 h_step_36186 h_step_2827 j (max j (2 * g - 1)) hj
      (le_max_left _ _) (by omega)
    refine ⟨e, ?_, ?_⟩
    · refine eq_of_laurent_coeff_lem_10 C' hC' h_step_21486 (h_step_35653 ▸ h_step_39651) j ?_ (h_step_26686 ▸ hj)
      rw [h_step_26686]
      exact coeff_eq_of_laurent_ring_hom_lem_2 _ S (le_max_left _ _) heN aux_sym_7728
    · refine eq_of_laurent_coeff_lem_10 Cb h_step_8670 h_step_44603 (h_step_2827 ▸ ⟨e, h_step_39651, rfl⟩) j ?_ hj
      exact coeff_eq_of_laurent_ring_hom_lem_2 _ S (le_max_left _ _) heN aux_sym_7728

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentMatrixNs3
