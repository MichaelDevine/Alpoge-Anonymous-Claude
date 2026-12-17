import Proofs.Polynomial.PolyLaurentLinearMapEq

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {g : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {C : AuxStruct209 R g}

theorem aux_mem_lem_1253 (hC : C.AuxNs91) {x z : R⸨X⸩} (hx : x ∈ Submodule.span R (range C.f))
    (hz : z ∈ Submodule.span R (range C.f)) : x * z ∈ Submodule.span R (range C.f) := by
  induction hx, hz using Submodule.span_induction₂ with
  | mem_mem x z hx hz =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hz
    exact hC.mul i j
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left x x' z _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | add_right x z z' _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul_left r x z _ _ h => rw [eq_of_laurent_lem_16]; exact Submodule.smul_mem _ _ h
  | smul_right r x z _ _ h => rw [eq_of_laurent_lem_7]; exact Submodule.smul_mem _ _ h

theorem submodule_iff_of_laurent_lem (hC : C.AuxNs91) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R _ r), laurent_alg_hom_eq_lem_17, ← hC.one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
    | mul x z _ _ hx hz => exact aux_mem_lem_1253 hC hx hz
  · induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add x z _ _ hx hz => exact C.ring.add_mem hx hz
    | smul r x _ hx => exact aux_lem_590 r hx

theorem eventually_filter_eq_of_laurent_lem (hC : C.AuxNs91) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    ∀ᶠ N in atTop, y = ∑ j ∈ Finset.range N, y.coeff (-(j : ℤ)) • C.f j := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : i ∈ C.aux_sym_7455
    · simp [hC.zero i hi]
    · filter_upwards [eventually_gt_atTop i] with N hN
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hN), hC.aux_sym_8234 i hi i hi, ite_eq_left rfl, one_smul]
      intro j _ aux_sym_8036
      by_cases hj : j ∈ C.aux_sym_7455
      · rw [hC.zero j hj, smul_zero]
      · rw [hC.aux_sym_8234 i hi j hj, ite_eq_right aux_sym_8036, zero_smul]
  | zero => simp
  | add x z _ _ hx hz =>
    filter_upwards [hx, hz] with N hx hz
    simp only [HahnSeries.coeff_add, add_smul, Finset.sum_add_distrib, ← hx, ← hz]
  | smul r x _ hx =>
    filter_upwards [hx] with N hx
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hx]

theorem finset_coeff_eq_of_laurent_lem_4 (hC : C.AuxNs91) {y : R⸨X⸩} (hy : y ∈ C.ring) {m : ℕ} (hm : AuxNs3860 m y) :
    y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
  obtain ⟨N, h, hN⟩ := ((eventually_filter_eq_of_laurent_lem hC ((submodule_iff_of_laurent_lem hC y).1 hy)).and
    (eventually_ge_atTop (m + 1))).exists
  refine h.trans (Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm
  rw [hm _ (by have := Finset.mem_range.not.1 hj; omega), zero_smul]

theorem coeff_eq_zero_lem_45 (hC : C.AuxNs91) (j : ℕ) (n : ℤ) (hj : n < -(j : ℤ)) (hg : n ≤ -(2 * g : ℕ)) :
    (C.f j).coeff n = 0 := by
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
  obtain rfl : n = -(i : ℤ) := by omega
  by_cases h : j ∈ C.aux_sym_7455
  · rw [hC.zero j h, HahnSeries.coeff_zero]
  · rw [hC.aux_sym_8234 j h i fun h' => by have := (hC.range i h').2; omega, ite_eq_right (by omega)]

theorem iff_of_laurent_lem (hC : C.AuxNs91) {k : ℕ} (hk : 2 * g ≤ k) (y : R⸨X⸩) :
    (y ∈ C.ring ∧ AuxNs2916 k y) ↔ ∃ a, y = shift C k a := by
  have hf : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  refine ⟨fun ⟨hy, hm⟩ => ⟨fun j => y.coeff (-(j : ℕ)), ?_⟩, ?_⟩
  · refine (finset_coeff_eq_of_laurent_lem_4 hC hy hm.aux_lem_18922).trans ?_
    rw [Finset.sum_range_succ, hm.1, one_smul, add_comm, Finset.sum_range]
    rfl
  · rintro ⟨a, rfl⟩
    have hk' : k ∉ C.aux_sym_7455 := fun h => by have := (hC.range k h).2; omega
    refine ⟨C.ring.add_mem (hf k) (C.ring.sum_mem fun j _ => aux_lem_590 _ (hf j)), AuxNs2916.aux_lem_985
      ⟨by rw [hC.aux_sym_8234 k hk' k hk', ite_eq_left rfl], fun n hn => coeff_eq_zero_lem_45 hC k n hn (by omega)⟩
      (AuxNs3860.aux_sym_39 fun j _ => AuxNs3860.smul _ fun n hn => coeff_eq_zero_lem_45 hC j n ?_ (by omega))⟩
    have := j.2
    omega

theorem aux_mem_lem_1580 (ρ : R →+* R') {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    aux_decl_402 ρ y ∈ Submodule.span R' (range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [eq_of_laurent_ring_hom_lem_6]; exact Submodule.smul_mem _ _ hx

theorem of_ring_hom_lem_37 (hC : C.AuxNs91) (ρ : R →+* R') : (C.map ρ).AuxNs91 where
  card := hC.card
  range := hC.range
  one := (congrArg (aux_decl_402 ρ) hC.one).trans (map_one _)
  zero j hj := (congrArg (aux_decl_402 ρ) (hC.zero j hj)).trans (map_zero _)
  aux_sym_8234 j hj i hi := by
    refine (HahnSeries.map_coeff (C.f j) ρ _).trans ?_
    rw [hC.aux_sym_8234 j hj i hi, apply_ite ρ, map_one, map_zero]
  mul i j := (map_mul (aux_decl_402 ρ) (C.f i) (C.f j)) ▸ aux_mem_lem_1580 ρ (hC.mul i j)

theorem aux_lem_30900 : AuxNs2638 := by
  intro g R _ C hC
  exact ⟨submodule_iff_of_laurent_lem hC, fun _ hy _ hm => finset_coeff_eq_of_laurent_lem_4 hC hy hm, coeff_eq_zero_lem_45 hC,
    fun _ hk => iff_of_laurent_lem hC hk, fun _ _ ρ => ⟨of_ring_hom_lem_37 hC ρ, fun y hy =>
      (submodule_iff_of_laurent_lem (of_ring_hom_lem_37 hC ρ) _).2 (aux_mem_lem_1580 ρ ((submodule_iff_of_laurent_lem hC y).1 hy))⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs5282
