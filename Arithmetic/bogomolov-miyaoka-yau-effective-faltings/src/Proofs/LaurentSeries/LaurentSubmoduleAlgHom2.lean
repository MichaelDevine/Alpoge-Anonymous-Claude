import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.LaurentSubmoduleNs5

open AuxStruct209

variable {R : Type} [CommRing R] {g : ℕ} {C : AuxStruct209 R g}

theorem coeff_of_laurent_lem_6 (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ))).Finite := by
  by_cases hy : y = 0
  · simp [hy]
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  by_contra h
  apply hl
  apply HahnSeries.coeff_eq_zero_of_lt_order
  simp only [Set.mem_Iic, not_le] at h
  omega

theorem aux_lem_3467 (hC : C.AuxNs91) {j : ℕ} (hj : 2 * g ≤ j) : j ∉ C.aux_sym_7455 := fun h =>
  absurd (hC.range j h).2 (by omega)

theorem coeff_eq_lem_34 (hC : C.AuxNs91) {l : ℕ} (hl : l ∉ C.aux_sym_7455) (m : ℕ) :
    (C.f m).coeff (-(l : ℤ)) = if l = m then 1 else 0 := by
  by_cases hm : m ∈ C.aux_sym_7455
  · rw [hC.zero m hm, HahnSeries.coeff_zero, ite_eq_right]
    rintro rfl
    exact hl hm
  · exact hC.aux_sym_8234 m hm l hl

theorem aux_mem_lem_1253 (hC : C.AuxNs91) {x y : R⸨X⸩} (hx : x ∈ Submodule.span R (Set.range C.f))
    (hy : y ∈ Submodule.span R (Set.range C.f)) : x * y ∈ Submodule.span R (Set.range C.f) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hC.mul i j
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      rw [laurent_alg_hom_eq_lem_5, mul_left_comm, ← laurent_alg_hom_eq_lem_5]
      exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx =>
    rw [laurent_alg_hom_eq_lem_5, mul_assoc, ← laurent_alg_hom_eq_lem_5]
    exact Submodule.smul_mem _ r hx

theorem submodule_iff_of_laurent_lem (hC : C.AuxNs91) (y : R⸨X⸩) :
    y ∈ C.ring ↔ y ∈ Submodule.span R (Set.range C.f) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  swap
  · induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact Subalgebra.zero_mem _
    | add x z _ _ hx hz => exact Subalgebra.add_mem _ hx hz
    | smul r x _ hx => exact mem_of_laurent_subalgebra_lem_7 _ r hx
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have h := Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_range_self (f := C.f) 0))
    rwa [hC.one, laurent_alg_hom_eq_lem_5, mul_one] at h
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact aux_mem_lem_1253 hC hx hy

theorem coeff_sum_eq_of_laurent_lem_2 (hC : C.AuxNs91) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hy
  have key : ∀ l : ℕ, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.aux_sym_7455
    · simp [hC.zero l hl]
    congr 1
    simp only [Finsupp.sum, HahnSeries.coeff_sum, HahnSeries.coeff_smul, coeff_eq_lem_34 hC hl, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 h).symm
  simp_rw [key]
  rw [finsum_eq_sum_of_support_subset _ (s := c.support) ?_]
  · rfl
  intro l hl
  simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finsupp.mem_support_iff] at hl ⊢
  intro h
  exact hl (by simp [h])

theorem aux_sym_8543 (hC : C.AuxNs91) (y : R⸨X⸩) :
    y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  rw [submodule_iff_of_laurent_lem hC]
  refine ⟨coeff_sum_eq_of_laurent_lem_2 hC, fun h => ?_⟩
  rw [h]
  exact finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    fun l => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem aux_lem_29748 (hC : C.AuxNs91) {j : ℕ} (hj : j ≥ 2 * g) : AuxNs2916 j (C.f j) := by
  have h_step_52986 := aux_lem_3467 hC hj
  refine ⟨by rw [coeff_eq_lem_34 hC h_step_52986, ite_eq_left rfl], fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [coeff_eq_lem_34 hC (aux_lem_3467 hC (by omega)), ite_eq_right (by omega)]

theorem aux_eq_lem_3033 (hC : C.AuxNs91) {C' : AuxStruct209 R g} (hC' : C'.AuxNs91) (hg : C'.aux_sym_7455 = C.aux_sym_7455)
    (hr : C'.ring = C.ring) : C' = C := by
  have hf : C'.f = C.f := by
    funext j
    by_cases hj : j ∈ C.aux_sym_7455
    · rw [hC.zero j hj, hC'.zero j (by rw [hg]; exact hj)]
    have hmem : C'.f j ∈ C.ring := hr ▸ Algebra.subset_adjoin ⟨j, rfl⟩
    rw [(aux_sym_8543 hC _).1 hmem]
    have key : ∀ l : ℕ, (C'.f j).coeff (-(l : ℤ)) • C.f l = if l = j then C.f j else 0 := by
      intro l
      by_cases hl : l ∈ C.aux_sym_7455
      · rw [hC.zero l hl, smul_zero, ite_eq_right (by rintro rfl; exact hj hl)]
      · rw [coeff_eq_lem_34 hC' (hg ▸ hl)]
        split_ifs with h <;> simp [h]
    simp_rw [key]
    rw [finsum_eq_sum_of_support_subset _ (s := {j}) ?_]
    · simp
    intro l hl
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hl
    simp [hl.1]
  cases C
  cases C'
  simp_all

theorem of_laurent_lem_22 {a b : ℕ} {x y : R⸨X⸩} (hx : AuxNs2916 a x) (hy : AuxNs2916 b y) : AuxNs2916 (a + b) (x * y) := by
  constructor
  · rw [HahnSeries.coeff_mul, Finset.sum_eq_single (-(a : ℤ), -(b : ℤ))]
    · rw [hx.1, hy.1, mul_one]
    · intro aux_sym_9412 hij aux_sym_8036
      rw [Finset.mem_antidiagonal] at hij
      rcases lt_trichotomy aux_sym_9412.1 (-(a : ℤ)) with h | h | h
      · rw [hx.2 _ h, zero_mul]
      · exact absurd (Prod.ext h (by push_cast at hij; omega)) aux_sym_8036
      · rw [hy.2 _ (by push_cast at hij; omega), mul_zero]
    · intro h
      by_contra aux_sym_8036
      exact h (Finset.mem_antidiagonal.2 ⟨(HahnSeries.mem_support _ _).2 (left_ne_zero_of_mul aux_sym_8036),
        (HahnSeries.mem_support _ _).2 (right_ne_zero_of_mul aux_sym_8036), by push_cast; ring⟩)
  · intro n hn
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases h : aux_sym_9412.1 < -(a : ℤ)
    · rw [hx.2 _ h, zero_mul]
    · rw [hy.2 _ (by push_cast at hn; omega), mul_zero]

theorem aux_eq_lem_13697 (hC : C.AuxNs91) : C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) := by
  set A := Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1))
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.image_subset_range _ _))
  rintro _ ⟨j, rfl⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact Algebra.subset_adjoin ⟨j, hj, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = (2 * g + 1) + b := ⟨j - (2 * g + 1), by omega⟩
  set P := C.f (2 * g + 1) * C.f b
  have h_step_13420 : P ∈ A := A.mul_mem (ih _ (by omega)) (ih _ (by omega))
  have h_step_16576 : AuxNs2916 (2 * g + 1 + b) P := of_laurent_lem_22 (aux_lem_29748 hC (by omega)) (aux_lem_29748 hC (by omega))
  have h_step_50477 : P ∈ C.ring := C.ring.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hsum := (aux_sym_8543 hC P).1 h_step_50477
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (2 * g + 1 + b + 1)) ?_, Finset.sum_range_succ,
    h_step_16576.1, one_smul] at hsum
  · have : C.f (2 * g + 1 + b) = P - ∑ l ∈ Finset.range (2 * g + 1 + b), P.coeff (-(l : ℤ)) • C.f l := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hsum.symm
    rw [this]
    refine A.sub_mem h_step_13420 (A.sum_mem fun l hl => ?_)
    rw [Finset.mem_range] at hl
    exact mem_of_laurent_subalgebra_lem_7 A _ (ih l hl)
  · intro l hl
    simp only [Function.mem_support, ne_eq, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra h
    exact hl (by rw [h_step_16576.2 _ (by omega), zero_smul])

end aux_sym_5167.aux_sym_7962.AuxNs3968.LaurentSubmoduleNs5
