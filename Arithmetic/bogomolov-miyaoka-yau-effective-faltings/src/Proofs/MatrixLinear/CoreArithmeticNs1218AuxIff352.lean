import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

namespace Arithmetic2.WittSubspaceNs904.CoreArithmeticNs1218

section Aux

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem val_iff_lem_352 {A : Type} [Field A] (B : ValuationSubring A) {y : A}
    (hy : y ≠ 0) : B.valuation y < 1 ↔ y⁻¹ ∉ B := by
  rw [← B.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using hy)),
    not_le]

theorem val_iff_lem_272 (O : ValuationSubring K) (h_step_hyp_46056 : ValuationSubring L)
    (hO : ∀ x : K, algebraMap K L x ∈ h_step_hyp_46056 ↔ x ∈ O) (x : K) :
    h_step_hyp_46056.valuation (algebraMap K L x) < 1 ↔ O.valuation x < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [val_iff_lem_352 h_step_hyp_46056 (by simpa using hx),
    val_iff_lem_352 O hx, ← map_inv₀, hO]

theorem sum_mem_of_lin_indep_lem (O : ValuationSubring K) (X : Finset L) :
    ∃ Y ⊆ X, LinearIndependent K (fun y : Y => (y : L)) ∧
      ∀ x ∈ X, ∃ c : Y → K, (∀ y, c y ∈ O) ∧ x = ∑ y, c y • (y : L) := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
  by_cases hX : LinearIndependent K (fun x : X => (x : L))
  · refine ⟨X, subset_rfl, hX, fun x hx => ⟨Pi.single ⟨x, hx⟩ 1, fun y => ?_, ?_⟩⟩
    · by_cases h : y = ⟨x, hx⟩
      · simp [h, O.one_mem]
      · simp [h, O.zero_mem]
    · simp [Pi.single_apply]
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hX
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun i => O.valuation (g i)) ⟨i₀, Finset.mem_univ _⟩
  have h_ne_zero_hyp_298 : g j ≠ 0 := by
    intro h
    have := hj i₀ (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hi₀ this
  have hd : ∀ i, -(g i / g j) ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, Valuation.map_neg, map_div₀, div_eq_mul_inv]
    calc O.valuation (g i) * (O.valuation (g j))⁻¹
        ≤ O.valuation (g j) * (O.valuation (g j))⁻¹ := by gcongr; exact hj i (by simp)
      _ = 1 := mul_inv_cancel₀ (by simpa using h_ne_zero_hyp_298)
  have h_sum_mem_hyp_144 : (j : L) = ∑ i ∈ Finset.univ.erase j, -(g i / g j) • (i : L) := by
    have h0 := Finset.add_sum_erase Finset.univ (fun i => g i • (i : L)) (Finset.mem_univ j)
    rw [hg] at h0
    calc (j : L) = (g j)⁻¹ • (g j • (j : L)) := by rw [smul_smul, inv_mul_cancel₀ h_ne_zero_hyp_298, one_smul]
      _ = (g j)⁻¹ • -(∑ i ∈ Finset.univ.erase j, g i • (i : L)) := by
        rw [eq_neg_of_add_eq_zero_left h0]
      _ = _ := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, neg_smul, div_eq_mul_inv, mul_comm]
  obtain ⟨Y, hYX, hY, h_step_hyp_57016⟩ := ih _ (Finset.erase_ssubset j.2)
  refine ⟨Y, hYX.trans (Finset.erase_subset _ _), hY, fun x hx => ?_⟩
  choose! c hc hsum using h_step_hyp_57016
  have hmem : ∀ i ∈ Finset.univ.erase j, (i : L) ∈ X.erase (j : L) := fun i hi =>
    Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hi).1 (Subtype.ext h), i.2⟩
  by_cases hxj : x = j
  · refine ⟨fun y => ∑ i ∈ Finset.univ.erase j, -(g i / g j) * c i y,
      fun y => sum_mem fun i hi => mul_mem (hd i) (hc _ (hmem i hi) y), ?_⟩
    rw [hxj, h_sum_mem_hyp_144]
    calc ∑ i ∈ Finset.univ.erase j, -(g i / g j) • (i : L)
        = ∑ i ∈ Finset.univ.erase j, -(g i / g j) • ∑ y, c i y • (y : L) :=
          Finset.sum_congr rfl fun i hi => congrArg _ (hsum _ (hmem i hi))
      _ = _ := by
        simp_rw [Finset.smul_sum, Finset.sum_smul, smul_smul]
        exact Finset.sum_comm
  · exact ⟨c x, hc x (Finset.mem_erase.2 ⟨hxj, hx⟩), hsum x (Finset.mem_erase.2 ⟨hxj, hx⟩)⟩

theorem val_lt_lem_290 (O : ValuationSubring K) (h_step_hyp_46056 : ValuationSubring L)
    (hO : ∀ x : K, algebraMap K L x ∈ h_step_hyp_46056 ↔ x ∈ O) {x : K} {y : L} (hx : O.valuation x < 1)
    (hy : y ∈ h_step_hyp_46056) : h_step_hyp_46056.valuation (x • y) < 1 := by
  rw [Algebra.smul_def, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((h_step_hyp_46056.valuation_le_one_iff y).2 hy))
    ((val_iff_lem_272 O h_step_hyp_46056 hO x).2 hx)

theorem val_lt_lem_58 (O : ValuationSubring K) (h_step_hyp_46056 : ValuationSubring L)
    (hO : ∀ x : K, algebraMap K L x ∈ h_step_hyp_46056 ↔ x ∈ O) {x : K} {y : L} (hx : x ∈ O)
    (hy : h_step_hyp_46056.valuation y < 1) : h_step_hyp_46056.valuation (x • y) < 1 := by
  rw [Algebra.smul_def, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((h_step_hyp_46056.valuation_le_one_iff _).2 ((hO x).2 hx))) hy

theorem val_sum_lt_lem_12 (O : ValuationSubring K) (h_step_hyp_46056 : ValuationSubring L)
    (hO : ∀ x : K, algebraMap K L x ∈ h_step_hyp_46056 ↔ x ∈ O) {ι : Type} [Fintype ι] (b : ι → L)
    (hb : ∀ i, b i ∈ h_step_hyp_46056) (u : ι → K) (hu : ∀ i, u i ∈ O) (h1 : ∑ i, u i • b i = 1) :
    ∃ a : ι → K, (∀ i, a i ∈ O) ∧ O.valuation (∑ i, u i * a i) = 1 ∧
      ∀ c : ι → K, (∀ i, c i ∈ O) → h_step_hyp_46056.valuation (∑ i, c i • b i) < 1 →
        O.valuation (∑ i, c i * a i) < 1 := by
  classical
  let res := IsLocalRing.residue O
  let W : Submodule (IsLocalRing.ResidueField O) (ι → IsLocalRing.ResidueField O) :=
    { carrier := {w | ∃ c : ι → O, (fun i => res (c i)) = w ∧
        h_step_hyp_46056.valuation (∑ i, (c i : K) • b i) < 1}
      add_mem' := by
        rintro _ _ ⟨c, rfl, hc⟩ ⟨d, rfl, hd⟩
        refine ⟨c + d, by ext; simp, ?_⟩
        simp only [Pi.add_apply, AddMemClass.coe_add, add_smul, Finset.sum_add_distrib]
        exact Valuation.map_add_lt _ hc hd
      zero_mem' := ⟨0, by ext; simp, by simp⟩
      smul_mem' := by
        rintro r _ ⟨c, rfl, hc⟩
        obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective r
        refine ⟨fun i => t * c i, by ext; simp [res], ?_⟩
        simp only [MulMemClass.coe_mul, mul_smul, ← Finset.smul_sum]
        exact val_lt_lem_58 O h_step_hyp_46056 hO t.2 hc }
  have hu' : (fun i => res ⟨u i, hu i⟩) ∉ W := by
    rintro ⟨c, hc, hlt⟩
    have h_step_hyp_47216 : h_step_hyp_46056.valuation (∑ i, (u i - c i) • b i) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ =>
        val_lt_lem_290 O h_step_hyp_46056 hO ?_ (hb i)
      have hm : (⟨u i, hu i⟩ - c i : O) ∈ IsLocalRing.maximalIdeal O := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
        exact (congrFun hc i).symm
      simpa using (O.valuation_lt_one_iff _).1 hm
    have hsplit : ∑ i, u i • b i = ∑ i, (c i : K) • b i + ∑ i, (u i - c i) • b i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← add_smul, add_sub_cancel]
    have h := Valuation.map_add_lt h_step_hyp_46056.valuation hlt h_step_hyp_47216
    rw [← hsplit, h1, map_one] at h
    exact lt_irrefl _ h
  obtain ⟨f, hf, h_mem_hyp_3396⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu' inferInstance
  have h_mem_hyp_4054 : ∀ w ∈ W, f w = 0 := fun w hw =>
    (Submodule.eq_bot_iff _).1 h_mem_hyp_3396 _ (Submodule.mem_map_of_mem hw)
  choose a' ha' using fun i => IsLocalRing.residue_surjective (f fun j => if i = j then 1 else 0)
  have h_step_hyp_45294 : ∀ c : ι → O, f (fun i => res (c i)) = res (∑ i, c i * a' i) := by
    intro c
    rw [LinearMap.pi_apply_eq_sum_univ, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [res, ha', smul_eq_mul]
  refine ⟨fun i => a' i, fun i => (a' i).2, ?_, fun c hc hlt => ?_⟩
  · have hunit : IsUnit (∑ i, (⟨u i, hu i⟩ : O) * a' i) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, ← h_step_hyp_45294]
      exact hf
    simpa using (O.valuation_eq_one_iff _).1 hunit
  · have hz := h_mem_hyp_4054 _ ⟨fun i => ⟨c i, hc i⟩, rfl, hlt⟩
    rw [h_step_hyp_45294, IsLocalRing.residue_eq_zero_iff] at hz
    simpa using (O.valuation_lt_one_iff _).1 hz

end Aux

theorem val_lt_lem_66 {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K)
    (h_step_hyp_46056 : ValuationSubring L) (hO : ∀ x : K, algebraMap K L x ∈ h_step_hyp_46056 ↔ x ∈ O) (S : Finset L) :
    ∃ φ : L →ₗ[K] K, φ 1 = 1 ∧
      ∀ s ∈ S, (s ∈ h_step_hyp_46056 → φ s ∈ O) ∧ (h_step_hyp_46056.valuation s < 1 → O.valuation (φ s) < 1) := by
  classical
  obtain ⟨Y, hYX, hY, h_step_hyp_57016⟩ := sum_mem_of_lin_indep_lem O (insert 1 (S.filter (· ∈ h_step_hyp_46056)))
  have h_step_hyp_45242 : ∀ y : Y, (y : L) ∈ h_step_hyp_46056 := fun y => by
    rcases Finset.mem_insert.1 (hYX y.2) with h | h
    · rw [h]
      exact h_step_hyp_46056.one_mem
    · exact (Finset.mem_filter.1 h).2
  obtain ⟨u, hu, hu1⟩ := h_step_hyp_57016 1 (Finset.mem_insert_self _ _)
  obtain ⟨a, ha, h_le_hyp_3044, h_step_hyp_1162⟩ :=
    val_sum_lt_lem_12 O h_step_hyp_46056 hO (fun y : Y => (y : L)) h_step_hyp_45242 u hu hu1.symm
  set D := ∑ y, u y * a y
  have hD : D ≠ 0 := fun h => by simp [h] at h_le_hyp_3044
  have hD1 : O.valuation D⁻¹ = 1 := by rw [map_inv₀, h_le_hyp_3044, inv_one]
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span hY).constr K fun y => a y / D)
  have h_step_hyp_20040 : ∀ y : Y, φ y = a y / D := fun y => by
    have h := LinearMap.congr_fun hφ (Module.Basis.span hY y)
    rwa [LinearMap.comp_apply, Module.Basis.constr_basis, Submodule.subtype_apply,
      Module.Basis.span_apply] at h
  have h_step_hyp_46744 : ∀ c : Y → K, φ (∑ y, c y • (y : L)) = (∑ y, c y * a y) * D⁻¹ := fun c => by
    simp [h_step_hyp_20040, Finset.sum_mul, div_eq_mul_inv, mul_assoc]
  have h_exists_hyp_416 : ∀ s ∈ S, s ∈ h_step_hyp_46056 → ∃ c : Y → K, (∀ y, c y ∈ O) ∧ s = ∑ y, c y • (y : L) :=
    fun s hs h_step_hyp_36388 => h_step_hyp_57016 s (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hs, h_step_hyp_36388⟩))
  refine ⟨φ, ?_, fun s hs => ⟨fun h_step_hyp_36388 => ?_, fun hslt => ?_⟩⟩
  · rw [show (1 : L) = ∑ y, u y • (y : L) from hu1, h_step_hyp_46744, mul_inv_cancel₀ hD]
  · obtain ⟨c, hc, rfl⟩ := h_exists_hyp_416 s hs h_step_hyp_36388
    rw [h_step_hyp_46744]
    exact mul_mem (sum_mem fun y _ => mul_mem (hc y) (ha y))
      ((O.valuation_le_one_iff _).1 hD1.le)
  · obtain ⟨c, hc, rfl⟩ := h_exists_hyp_416 s hs ((h_step_hyp_46056.valuation_le_one_iff _).1 hslt.le)
    rw [h_step_hyp_46744, map_mul, hD1, mul_one]
    exact h_step_hyp_1162 c hc hslt

end Arithmetic2.WittSubspaceNs904.CoreArithmeticNs1218
