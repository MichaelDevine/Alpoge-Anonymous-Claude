module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred36

@[expose] public section

namespace Arithmetic2.AbelianHeights

open Module

section Trace

variable {K N : Type*} [Field K] [Field N]

private lemma val_iff_lem_278 (h_step_hyp_57674 : ValuationSubring N) (f : K →+* N) (x : K) :
    x ∈ h_step_hyp_57674.comap f ↔ h_step_hyp_57674.valuation (f x) ≤ 1 := by
  rw [ValuationSubring.mem_comap, ValuationSubring.valuation_le_one_iff]

private lemma val_iff_lem_232 (h_step_hyp_57674 : ValuationSubring N) (f : K →+* N) (b : h_step_hyp_57674.comap f) :
    IsUnit b ↔ h_step_hyp_57674.valuation (f b) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (val_iff_lem_278 h_step_hyp_57674 f _).1 (u : h_step_hyp_57674.comap f).2
    have h2 := (val_iff_lem_278 h_step_hyp_57674 f _).1
      ((u⁻¹ : (h_step_hyp_57674.comap f)ˣ) : h_step_hyp_57674.comap f).2
    have hmul : (u : h_step_hyp_57674.comap f) * ((u⁻¹ : (h_step_hyp_57674.comap f)ˣ) : h_step_hyp_57674.comap f) = 1 := u.mul_inv
    have h3 := congrArg (fun z : h_step_hyp_57674.comap f => h_step_hyp_57674.valuation (f (z : K))) hmul
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at h3
    refine le_antisymm h1 ?_
    calc (1 : h_step_hyp_57674.ValueGroup) = _ := h3.symm
      _ ≤ h_step_hyp_57674.valuation (f ((u : h_step_hyp_57674.comap f) : K)) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have polynomial_rings_eq_lem_496 : (b : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at h
      exact zero_ne_one h
    have hinv : (b : K)⁻¹ ∈ h_step_hyp_57674.comap f := by
      rw [val_iff_lem_278, map_inv₀, map_inv₀, h, inv_one]
    have hm : b * ⟨_, hinv⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ polynomial_rings_eq_lem_496])
    exact ⟨⟨b, ⟨_, hinv⟩, hm, by rw [mul_comm]; exact hm⟩, rfl⟩

private lemma val_eq_lem_114 (h_step_hyp_57674 : ValuationSubring N) (f : K →+* N)
    (hA : IsDiscreteValuationRing (h_step_hyp_57674.comap f)) :
    ∃ p : K, p ≠ 0 ∧ h_step_hyp_57674.valuation (f p) < 1 ∧ ∀ c : K, c ≠ 0 → h_step_hyp_57674.valuation (f c) ≤ 1 →
      ∃ m : ℕ, h_step_hyp_57674.valuation (f c) = h_step_hyp_57674.valuation (f p) ^ m := by
  have := hA
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (h_step_hyp_57674.comap f)
  refine ⟨π, fun h => hπ.ne_zero (Subtype.ext (by simpa using h)), ?_, ?_⟩
  · exact lt_of_le_of_ne ((val_iff_lem_278 h_step_hyp_57674 f _).1 π.2)
      (fun h => hπ.not_isUnit ((val_iff_lem_232 h_step_hyp_57674 f π).2 h))
  · intro c hc hc1
    have h_step_hyp_61688 : c ∈ h_step_hyp_57674.comap f := (val_iff_lem_278 h_step_hyp_57674 f c).2 hc1
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨c, h_step_hyp_61688⟩ : h_step_hyp_57674.comap f)) (fun h => hc (by simpa using congrArg Subtype.val h)) hπ
    have hu1 := (val_iff_lem_232 h_step_hyp_57674 f (u : h_step_hyp_57674.comap f)).1 u.isUnit
    have h3 := congrArg (fun z : h_step_hyp_57674.comap f => h_step_hyp_57674.valuation (f (z : K))) hu
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow] at h3
    refine ⟨m, ?_⟩
    calc h_step_hyp_57674.valuation (f c) = _ := h3
      _ = _ := by rw [hu1, one_mul]

end Trace

section Independence

variable {F N : Type*} [Field F] [Field N] [Algebra F N]

private lemma lin_indep_prop_of_val_lem_2 (h_step_hyp_57674 : ValuationSubring N) {ι : Type*}
    (x : ι → N) (hx : ∀ i, x i ≠ 0)
    (hd : ∀ i j (a b : F), a ≠ 0 → b ≠ 0 →
      h_step_hyp_57674.valuation (algebraMap F N a * x i) = h_step_hyp_57674.valuation (algebraMap F N b * x j) → i = j) :
    LinearIndependent F x := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have h_abs_hyp_36 : ∀ j, g j • x j = algebraMap F N (g j) * x j := fun j => Algebra.smul_def _ _
  set t := s.filter (fun j => g j ≠ 0) with ht
  have core_arithmetic_le_of_exp_norm_lem : i ∈ t := Finset.mem_filter.2 ⟨hi, hgi⟩
  obtain ⟨k, core_arithmetic_eq_lem_17526, h_step_hyp_23264⟩ :=
    t.exists_max_image (fun j => h_step_hyp_57674.valuation (algebraMap F N (g j) * x j)) ⟨i, core_arithmetic_le_of_exp_norm_lem⟩
  have hk : g k ≠ 0 := (Finset.mem_filter.1 core_arithmetic_eq_lem_17526).2
  have h_sum_hyp_270 : ∑ j ∈ t, algebraMap F N (g j) * x j = 0 := by
    simp_rw [h_abs_hyp_36] at hsum
    rw [← hsum, ht, Finset.sum_filter_of_ne]
    intro j _ hj h0
    exact hj (by rw [h0, map_zero, zero_mul])
  have core_arithmetic_exists_lem_758 : h_step_hyp_57674.valuation (algebraMap F N (g k) * x k) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero ((map_ne_zero _).2 hk) (hx k))
  have h_prod_mem_hyp_4 : h_step_hyp_57674.valuation (∑ j ∈ t.erase k, algebraMap F N (g j) * x j) <
      h_step_hyp_57674.valuation (algebraMap F N (g k) * x k) := by
    refine Valuation.map_sum_lt _ core_arithmetic_exists_lem_758 (fun j hj => lt_of_le_of_ne ?_ ?_)
    · exact h_step_hyp_23264 j (Finset.mem_of_mem_erase hj)
    · intro h
      exact Finset.ne_of_mem_erase hj
        (hd j k (g j) (g k) (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2 hk h)
  rw [← Finset.add_sum_erase t _ core_arithmetic_eq_lem_17526] at h_sum_hyp_270
  have := Valuation.map_add_eq_of_lt_left _ h_prod_mem_hyp_4
  rw [h_sum_hyp_270, map_zero] at this
  exact core_arithmetic_exists_lem_758 this.symm

private lemma val_eq_lem_320 (h_step_hyp_57674 : ValuationSubring N) {x : N} (hx : x ≠ 0) (a b : F)
    (hb : b ≠ 0) (i d : ℕ)
    (h : h_step_hyp_57674.valuation (algebraMap F N a * x ^ i) = h_step_hyp_57674.valuation (algebraMap F N b * x ^ (i + d))) :
    h_step_hyp_57674.valuation (x ^ d) = h_step_hyp_57674.valuation (algebraMap F N (a / b)) := by
  have hxi : h_step_hyp_57674.valuation (x ^ i) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hx)
  have hb' : h_step_hyp_57674.valuation (algebraMap F N b) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hb)
  simp only [pow_add, map_mul] at h
  rw [← mul_assoc, mul_right_comm (h_step_hyp_57674.valuation (algebraMap F N b))] at h
  have h2 := mul_right_cancel₀ hxi h
  rw [map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ hb']

private lemma val_exists_lem_174 [FiniteDimensional F N] (h_step_hyp_57674 : ValuationSubring N) {x : N}
    (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : F, a ≠ 0 ∧ h_step_hyp_57674.valuation (x ^ k) = h_step_hyp_57674.valuation (algebraMap F N a) := by
  by_contra hno
  push Not at hno
  have hli : LinearIndependent F (fun i : Fin (finrank F N + 1) => x ^ (i : ℕ)) := by
    refine lin_indep_prop_of_val_lem_2 h_step_hyp_57674 _ (fun i => pow_ne_zero _ hx) ?_
    intro i j a b ha hb h
    by_contra hij
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (a / b) (div_ne_zero ha hb)
        (val_eq_lem_320 h_step_hyp_57674 hx a b hb _ _ h)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (b / a) (div_ne_zero hb ha)
        (val_eq_lem_320 h_step_hyp_57674 hx b a ha _ _ h.symm)
  have := hli.fintype_card_le_finrank
  simp at this

end Independence

private theorem artin_galois_prop_lem_3108 {L' N : Type} [Field L'] [Field N]
    [Algebra L' N] (F : IntermediateField L' N) (h_step_hyp_57674 : ValuationSubring N) [FiniteDimensional F N]
    (hA : IsDiscreteValuationRing (h_step_hyp_57674.comap (algebraMap F N)))
    (E : IntermediateField L' N) (hFE : F ≤ E) :
    IsDiscreteValuationRing (h_step_hyp_57674.comap (algebraMap E N)) := by
  classical
  obtain ⟨p, hp0, hp1, h_step_hyp_43114⟩ := val_eq_lem_114 h_step_hyp_57674 (algebraMap F N) hA
  set P : N := algebraMap F N p with hP
  have hP0 : h_step_hyp_57674.valuation P ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hp0)
  have h_ne_zero_hyp_1314 : P ∈ E := hFE p.2
  have val_fld_1424 : ∀ c : F, c ≠ 0 → h_step_hyp_57674.valuation (algebraMap F N c) < 1 →
      h_step_hyp_57674.valuation (algebraMap F N c) ≤ h_step_hyp_57674.valuation P := by
    intro c hc hc1
    obtain ⟨m, hm⟩ := h_step_hyp_43114 c hc hc1.le
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [hm, h0, pow_zero] at hc1
      exact absurd hc1 (lt_irrefl 1)
    · rw [hm]
      calc _ ≤ h_step_hyp_57674.valuation P ^ 1 := pow_le_pow_right_of_le_one' hp1.le hpos
        _ = _ := pow_one _
  have hsep : ∀ γ δ : h_step_hyp_57674.ValueGroup, h_step_hyp_57674.valuation P ≤ γ → δ < 1 → γ < δ →
      ∀ a b : F, a ≠ 0 → b ≠ 0 →
        h_step_hyp_57674.valuation (algebraMap F N a) * γ ≠ h_step_hyp_57674.valuation (algebraMap F N b) * δ := by
    intro γ δ hγ hδ h_step_hyp_61664 a b ha hb h
    have hva : h_step_hyp_57674.valuation (algebraMap F N a) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ha)
    have hc : h_step_hyp_57674.valuation (algebraMap F N (b / a)) * δ = γ := by
      rw [map_div₀, map_div₀, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hva]
    have hc1 : h_step_hyp_57674.valuation (algebraMap F N (b / a)) < 1 := by
      by_contra IsSumExistsPred28
      push Not at IsSumExistsPred28
      have : δ ≤ γ := by
        rw [← hc]
        exact le_mul_of_one_le_left' IsSumExistsPred28
      exact absurd h_step_hyp_61664 (not_lt.2 this)
    have hcp := val_fld_1424 _ (div_ne_zero hb ha) hc1
    have : γ < h_step_hyp_57674.valuation P :=
      calc γ = _ := hc.symm
        _ ≤ h_step_hyp_57674.valuation P * δ := by gcongr
        _ < h_step_hyp_57674.valuation P := mul_lt_of_lt_one_right (zero_lt_iff.2 hP0) hδ
    exact absurd hγ (not_le.2 this)
  set T : Set h_step_hyp_57674.ValueGroup :=
    {γ | ∃ y ∈ E, h_step_hyp_57674.valuation y = γ ∧ h_step_hyp_57674.valuation P ≤ γ ∧ γ < 1} with hT
  have hTfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, h_sum_hyp_338, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank F N + 1)
    have hmem : ∀ γ : s, ∃ y ∈ E, h_step_hyp_57674.valuation y = γ ∧ h_step_hyp_57674.valuation P ≤ γ ∧
        (γ : h_step_hyp_57674.ValueGroup) < 1 :=
      fun γ => h_sum_hyp_338 γ.2
    choose y h_submodule_mem_hyp_62 hyv hyp hy1 using hmem
    have hli : LinearIndependent F y := by
      refine lin_indep_prop_of_val_lem_2 h_step_hyp_57674 y (fun γ h => ?_) ?_
      · have := hyv γ
        rw [h, map_zero] at this
        exact hP0 (le_antisymm (this ▸ hyp γ) zero_le)
      · intro γ δ a b ha hb h
        rw [map_mul, map_mul, hyv, hyv] at h
        rcases lt_trichotomy (γ : h_step_hyp_57674.ValueGroup) δ with hlt | heq | hgt
        · exact absurd h (hsep _ _ (hyp γ) (hy1 δ) hlt a b ha hb)
        · exact Subtype.ext heq
        · exact absurd h.symm (hsep _ _ (hyp δ) (hy1 γ) hgt b a hb ha)
    have := hli.fintype_card_le_finrank
    simp [hcard] at this
  have h_step_hyp_50318 : h_step_hyp_57674.valuation P ∈ T := ⟨P, h_ne_zero_hyp_1314, rfl, le_rfl, hp1⟩
  obtain ⟨γ₀, ⟨ϖ, h_step_hyp_63466, h_val_hyp_154, h_mem_hyp_528, h_coeff_hyp_50⟩, hmax⟩ := Set.exists_max_image T id hTfin ⟨_, h_step_hyp_50318⟩
  have h_le_hyp_8336 : γ₀ ≠ 0 := fun h => hP0 (le_antisymm (h ▸ h_mem_hyp_528) zero_le)
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := fun h => h_le_hyp_8336 (by rw [← h_val_hyp_154, h, map_zero])
  have h_val_le_hyp_2 : ∀ y ∈ E, h_step_hyp_57674.valuation y < 1 → h_step_hyp_57674.valuation y ≤ γ₀ := by
    intro y hy hy1
    by_cases h_step_hyp_38010 : h_step_hyp_57674.valuation P ≤ h_step_hyp_57674.valuation y
    · exact hmax _ ⟨y, hy, rfl, h_step_hyp_38010, hy1⟩
    · exact (lt_of_not_ge h_step_hyp_38010).le.trans h_mem_hyp_528
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ y : N, y ≠ 0 → h_step_hyp_57674.valuation y ≤ 1 → ∃ M : ℕ, γ₀ ^ M ≤ h_step_hyp_57674.valuation y := by
    intro y hy0 hy1
    obtain ⟨k, hk, a, ha, hya⟩ := val_exists_lem_174 (F := F) h_step_hyp_57674 hy0
    rw [map_pow] at hya
    obtain ⟨m, hm⟩ := h_step_hyp_43114 a ha (by rw [← hya]; exact pow_le_one' hy1 k)
    obtain ⟨k', hk', c, hc, h_step_hyp_61140⟩ := val_exists_lem_174 (F := F) h_step_hyp_57674 h_ne_zero_hyp_1776
    rw [map_pow, h_val_hyp_154] at h_step_hyp_61140
    have hc1 : h_step_hyp_57674.valuation (algebraMap F N c) < 1 := by
      rw [← h_step_hyp_61140]
      exact pow_lt_one₀ zero_le h_coeff_hyp_50 hk'.ne'
    have h_step_hyp_54798 := val_fld_1424 c hc hc1
    refine ⟨k' * m, ?_⟩
    calc γ₀ ^ (k' * m) = (γ₀ ^ k') ^ m := pow_mul _ _ _
      _ ≤ h_step_hyp_57674.valuation P ^ m := by rw [h_step_hyp_61140]; gcongr
      _ = h_step_hyp_57674.valuation y ^ k := by rw [← hm, hya]
      _ ≤ h_step_hyp_57674.valuation y ^ 1 := pow_le_pow_right_of_le_one' hy1 hk
      _ = h_step_hyp_57674.valuation y := pow_one _
  have deriv_coeff_nat_deg_le_lem_6 : ∀ y ∈ E, y ≠ 0 → h_step_hyp_57674.valuation y ≤ 1 → ∃ n : ℕ, h_step_hyp_57674.valuation y = γ₀ ^ n := by
    intro y h_submodule_mem_hyp_62 hy0 hy1
    have hex : ∃ M : ℕ, ¬ h_step_hyp_57674.valuation y ≤ γ₀ ^ (M + 1) := by
      obtain ⟨M, hM⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 y hy0 hy1
      exact ⟨M, not_le.2 ((pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 h_le_hyp_8336) h_coeff_hyp_50
        (Nat.lt_succ_self M)).trans_le hM)⟩
    refine ⟨Nat.find hex, ?_⟩
    set n := Nat.find hex with hn
    have tensor_liouville_le_lem_258 : h_step_hyp_57674.valuation y ≤ γ₀ ^ n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, pow_zero]
        exact hy1
      · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_lt hpos
        have := Nat.find_min hex (show n' < Nat.find hex by omega)
        rw [not_not] at this
        rw [hn', zero_add]
        exact this
    refine le_antisymm tensor_liouville_le_lem_258 (not_lt.1 fun hlt => ?_)
    have h_abs_hyp_52 : y / ϖ ^ n ∈ E := div_mem h_submodule_mem_hyp_62 (pow_mem h_step_hyp_63466 n)
    have hyz : h_step_hyp_57674.valuation y = h_step_hyp_57674.valuation (y / ϖ ^ n) * γ₀ ^ n := by
      have h5 : h_step_hyp_57674.valuation (y / ϖ ^ n * ϖ ^ n) = h_step_hyp_57674.valuation y := by
        rw [div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_hyp_1776)]
      rw [map_mul, map_pow, h_val_hyp_154] at h5
      exact h5.symm
    have matrix_linear_eq_lem_13028 : h_step_hyp_57674.valuation (y / ϖ ^ n) < 1 := by
      by_contra IsSumExistsPred28
      push Not at IsSumExistsPred28
      have : γ₀ ^ n ≤ h_step_hyp_57674.valuation y := by
        rw [hyz]
        exact le_mul_of_one_le_left' IsSumExistsPred28
      exact absurd hlt (not_lt.2 this)
    have h_eq_hyp_8028 := h_val_le_hyp_2 _ h_abs_hyp_52 matrix_linear_eq_lem_13028
    have hfin : h_step_hyp_57674.valuation y ≤ γ₀ ^ (n + 1) := by
      rw [hyz, pow_succ']
      gcongr
    exact Nat.find_spec hex hfin
  have h_mem_hyp_1002 : (⟨ϖ, h_step_hyp_63466⟩ : E) ∈ h_step_hyp_57674.comap (algebraMap E N) :=
    (val_iff_lem_278 h_step_hyp_57674 _ _).2 (h_val_hyp_154 ▸ h_coeff_hyp_50.le)
  set B := h_step_hyp_57674.comap (algebraMap E N) with hB
  let w : B := ⟨⟨ϖ, h_step_hyp_63466⟩, h_mem_hyp_1002⟩
  have hwv : h_step_hyp_57674.valuation (algebraMap E N (w : E)) = γ₀ := h_val_hyp_154
  have h_val_hyp_138 : ∀ b : B, h_step_hyp_57674.valuation (algebraMap E N (b : E)) ≤ 1 :=
    fun b => (val_iff_lem_278 h_step_hyp_57674 _ _).1 b.2
  have hirr : Irreducible w := by
    refine irreducible_iff.2 ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rw [val_iff_lem_232, hwv] at hu
      exact absurd hu h_coeff_hyp_50.ne
    · by_contra h_eq_hyp_2426
      push Not at h_eq_hyp_2426
      have polynomial_rings_lt_lem_106 : h_step_hyp_57674.valuation (algebraMap E N (a : E)) < 1 :=
        lt_of_le_of_ne (h_val_hyp_138 a) (fun h => h_eq_hyp_2426.1 ((val_iff_lem_232 h_step_hyp_57674 _ a).2 h))
      have hb1 : h_step_hyp_57674.valuation (algebraMap E N (b : E)) < 1 :=
        lt_of_le_of_ne (h_val_hyp_138 b) (fun h => h_eq_hyp_2426.2 ((val_iff_lem_232 h_step_hyp_57674 _ b).2 h))
      have matrix_linear_eq_lem_2406 := h_val_le_hyp_2 _ (a : E).2 polynomial_rings_lt_lem_106
      have hb2 := h_val_le_hyp_2 _ (b : E).2 hb1
      have h3 := congrArg (fun z : B => h_step_hyp_57674.valuation (algebraMap E N (z : E))) hab
      simp only [MulMemClass.coe_mul, map_mul] at h3
      rw [hwv] at h3
      have : γ₀ < γ₀ :=
        calc γ₀ = _ := h3
          _ ≤ γ₀ * γ₀ := mul_le_mul' matrix_linear_eq_lem_2406 hb2
          _ < γ₀ := mul_lt_of_lt_one_right (zero_lt_iff.2 h_le_hyp_8336) h_coeff_hyp_50
      exact lt_irrefl _ this
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨w, hirr, fun {x} hx => ?_⟩
  have hxE : ((x : E) : N) ∈ E := (x : E).2
  have hx0 : ((x : E) : N) ≠ 0 := by
    intro h
    apply hx
    ext
    simpa using h
  obtain ⟨n, hn⟩ := deriv_coeff_nat_deg_le_lem_6 _ hxE hx0 (h_val_hyp_138 x)
  have hw0 : (w : E) ≠ 0 := by
    intro h
    apply h_ne_zero_hyp_1776
    simpa [w] using congrArg (fun e : E => (e : N)) h
  have hn' : h_step_hyp_57674.valuation (algebraMap E N (x : E)) = γ₀ ^ n := hn
  have zmodDef_48 : h_step_hyp_57674.valuation (algebraMap E N ((x : E) / (w : E) ^ n)) = 1 := by
    rw [map_div₀, map_pow, map_div₀, map_pow, hwv, hn', div_self (pow_ne_zero _ h_le_hyp_8336)]
  have huB : (x : E) / (w : E) ^ n ∈ B := (val_iff_lem_278 h_step_hyp_57674 _ _).2 zmodDef_48.le
  have hu : IsUnit (⟨_, huB⟩ : B) := (val_iff_lem_232 h_step_hyp_57674 _ _).2 zmodDef_48
  refine ⟨n, hu.unit, Subtype.ext ?_⟩
  simp only [IsUnit.unit_spec, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  field_simp

theorem artin_galois_eq_lem_788 : IsArtinGaloisLePred62 := by
  intro L' N _ _ _ _ F h_step_hyp_57674 hfin hA E hFE
  exact artin_galois_prop_lem_3108 F h_step_hyp_57674 hA E hFE

end Arithmetic2.AbelianHeights
