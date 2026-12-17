import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.AuxNs3344.AuxNs4260.AuxNs174
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

theorem coeff_ne_zero_of_laurent_lem_7 (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic ((-y.order).toNat)).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem coeff_of_laurent_lem_5 (y : R⸨X⸩) (f : ℕ → R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • f l).Finite :=
  (coeff_ne_zero_of_laurent_lem_7 y).subset fun l hl h => hl (by simp [h])

theorem submodule_sum_mem_of_laurent_lem (a : ℕ → R) (f : ℕ → R⸨X⸩) :
    ∑ᶠ l, a l • f l ∈ Submodule.span R (Set.range f) := by
  by_cases h : (Function.support fun l => a l • f l).Finite
  · rw [finsum_eq_sum _ h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [finsum_of_infinite_support h]
    exact Submodule.zero_mem _

theorem of_laurent_lem_22 {a b : ℕ} {x y : R⸨X⸩} (hx : AuxNs2916 a x) (hy : AuxNs2916 b y) : AuxNs2916 (a + b) (x * y) := by
  have h_step_12338 : ∀ i k : ℤ, i + k ≤ -((a + b : ℕ) : ℤ) → (i, k) ≠ (-(a : ℤ), -(b : ℤ)) → x.coeff i * y.coeff k = 0 := by
    intro i k hik aux_sym_8036
    by_cases hi : i < -(a : ℤ)
    · rw [hx.2 i hi, zero_mul]
    by_cases hk : k < -(b : ℤ)
    · rw [hy.2 k hk, mul_zero]
    exact absurd (Prod.ext (by push_cast at hik; omega) (by push_cast at hik; omega)) aux_sym_8036
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_mul, Finset.sum_eq_single (-(a : ℤ), -(b : ℤ))]
    · rw [hx.1, hy.1, one_mul]
    · rintro ⟨i, k⟩ hik aux_sym_8036
      rw [Finset.mem_antidiagonal] at hik
      exact h_step_12338 i k hik.2.2.le aux_sym_8036
    · intro hnot
      by_cases h_step_42554 : (1 : R) = 0
      · rw [hx.1, hy.1, h_step_42554, mul_zero]
      · refine absurd ?_ hnot
        rw [Finset.mem_antidiagonal]
        refine ⟨?_, ?_, by push_cast; ring⟩
        · rw [HahnSeries.mem_support, hx.1]; exact h_step_42554
        · rw [HahnSeries.mem_support, hy.1]; exact h_step_42554
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    exact h_step_12338 p.1 p.2 (hp.2.2 ▸ hn.le) fun h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := hp.2.2
      push_cast at this hn
      omega

variable (C : AuxStruct209 R g)

theorem submodule_iff_of_laurent_lem (hC : C.AuxNs91) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (Set.range C.f) := by
  have hmul : ∀ x z, x ∈ Submodule.span R (Set.range C.f) → z ∈ Submodule.span R (Set.range C.f) →
      x * z ∈ Submodule.span R (Set.range C.f) := by
    intro x z hx hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact hC.mul i j
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add u v _ _ hu aux_sym_6589 => rw [mul_add]; exact Submodule.add_mem _ hu aux_sym_6589
      | smul r u _ hu =>
        rw [laurent_alg_hom_eq_lem_5, mul_left_comm, ← laurent_alg_hom_eq_lem_5]
        exact Submodule.smul_mem _ r hu
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add u v _ _ hu aux_sym_6589 => rw [add_mul]; exact Submodule.add_mem _ hu aux_sym_6589
    | smul r u _ hu =>
      rw [laurent_alg_hom_eq_lem_5, mul_assoc, ← laurent_alg_hom_eq_lem_5]
      exact Submodule.smul_mem _ r hu
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R R⸨X⸩ r), ← laurent_alg_hom_eq_lem_5, ← hC.one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
    | add u v _ _ hu aux_sym_6589 => exact Submodule.add_mem _ hu aux_sym_6589
    | mul u v _ _ hu aux_sym_6589 => exact hmul u v hu aux_sym_6589
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add u v _ _ hu aux_sym_6589 => exact C.ring.add_mem hu aux_sym_6589
    | smul r u _ hu => exact mem_of_laurent_subalgebra_lem_7 _ r hu

theorem coeff_sum_eq_of_laurent_lem_2 (hC : C.AuxNs91) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have hcoeff : ∀ l ∉ C.aux_sym_7455, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.aux_sym_8234 l hl l hl]; simp
    · intro i _ aux_sym_5033
      by_cases hi : i ∈ C.aux_sym_7455
      · rw [hC.zero i hi, HahnSeries.coeff_zero, mul_zero]
      · rw [hC.aux_sym_8234 i hi l hl]; simp [Ne.symm aux_sym_5033]
    · intro hl'
      rw [Finsupp.notMem_support_iff.1 hl', zero_mul]
  have h_step_12338 : ∀ l : ℕ, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.aux_sym_7455
    · rw [hC.zero l hl, smul_zero, smul_zero]
    · rw [hcoeff l hl]
  simp_rw [h_step_12338]
  rw [finsum_eq_sum_of_support_subset _ (s := c.support)]
  · rfl
  · intro l hl
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hl (by simp [h])

theorem aux_sym_8543 (hC : C.AuxNs91) (y : R⸨X⸩) : y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  rw [submodule_iff_of_laurent_lem C hC]
  refine ⟨coeff_sum_eq_of_laurent_lem_2 C hC, fun h => ?_⟩
  rw [h]
  exact submodule_sum_mem_of_laurent_lem _ _

theorem aux_lem_29748 (hC : C.AuxNs91) {j : ℕ} (hj : 2 * g ≤ j) : AuxNs2916 j (C.f j) := by
  have hj' : j ∉ C.aux_sym_7455 := fun h => by have := (hC.range j h).2; omega
  refine ⟨by rw [hC.aux_sym_8234 j hj' j hj']; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.aux_sym_7455 := fun h => by have := (hC.range i h).2; omega
  rw [hC.aux_sym_8234 j hj' i hi]; simp only [show i ≠ j by omega, ↓reduceIte]

theorem aux_eq_lem_3033 (hC : C.AuxNs91) {C' : AuxStruct209 R g} (hC' : C'.AuxNs91) (hg : C'.aux_sym_7455 = C.aux_sym_7455)
    (hr : C'.ring = C.ring) : C' = C := by
  have hf : ∀ l, C'.f l = C.f l := by
    intro l
    by_cases hl : l ∈ C.aux_sym_7455
    · rw [hC.zero l hl, hC'.zero l (by rw [hg]; exact hl)]
    · have hl' : l ∉ C'.aux_sym_7455 := by rw [hg]; exact hl
      have hm : C'.f l ∈ C.ring := by  rw [← hr]; exact Algebra.subset_adjoin ⟨l, rfl⟩
      rw [(aux_sym_8543 C hC _).1 hm,       finsum_eq_single _ l]
      · rw [hC'.aux_sym_8234 l hl' l hl'];  simp
      · intro m hm'
        by_cases aux_sym_6613 : m ∈ C.aux_sym_7455
        · rw [hC.zero m aux_sym_6613, smul_zero]
        · rw [hC'.aux_sym_8234 l hl' m (by  rw [hg]; exact aux_sym_6613)]; simp [hm']
  cases C
  cases C'
  simp only [AuxStruct209.mk.injEq] at hg hf ⊢
  exact ⟨hg, funext hf⟩

theorem aux_eq_lem_13697 (hC : C.AuxNs91) : C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.image_subset_range _ _))
  rintro _ ⟨j, rfl⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact Algebra.subset_adjoin ⟨j, hj, rfl⟩
  rw [not_le] at hj
  set p := C.f (2 * g + 1) * C.f (j - (2 * g + 1)) with hp
  have h_step_16576 : AuxNs2916 j p := by
    have := of_laurent_lem_22 (aux_lem_29748 C hC (le_of_lt (Nat.lt_succ_self (2 * g))))
      (aux_lem_29748 C hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at this
  have h_step_47421 : p ∈ Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) :=
    Subalgebra.mul_mem _ (ih _ (by omega)) (ih _ (by omega))
  have h_step_14639 : p ∈ C.ring := Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have aux_sym_4200 := (aux_sym_8543 C hC p).1 h_step_14639
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)), Finset.sum_range_succ, h_step_16576.1, one_smul]
    at aux_sym_4200
  · have : C.f j = p - ∑ l ∈ Finset.range j, p.coeff (-(l : ℤ)) • C.f l := by
      nth_rw 1 [aux_sym_4200]; ring
    rw [this]
    refine Subalgebra.sub_mem _ h_step_47421 (Subalgebra.sum_mem _ fun l hl => mem_of_laurent_subalgebra_lem_7 _ _ (ih l ?_))
    exact Finset.mem_range.1 hl
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hl (by dsimp only; rw [h_step_16576.2 _ (by omega), zero_smul])

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.AuxNs3344.AuxNs4260.AuxNs174
