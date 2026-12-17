import Proofs.General.AuxLemmas744
import Proofs.LaurentSeries.LaurentSubmoduleAlgHomNeZero

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968 AuxNs3968.AuxNs204.AuxNs3344.AuxNs4260.AuxNs174

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_eq_zero_of_laurent_lem_9 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0 := by
  obtain ⟨N, hN⟩ := (coeff_ne_zero_of_laurent_lem_7 y).bddAbove
  refine ⟨N + 1, fun l hl => ?_⟩
  by_contra h
  have := hN h
  omega

private theorem sum_eq_lem_643 (p : ℕ → R) {y : R⸨X⸩} {N : ℕ} (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    aux_sym_42 p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private def laurentLinearMapDef (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := aux_sym_42 p
  map_add' y z := by
    obtain ⟨M, hM⟩ := coeff_eq_zero_of_laurent_lem_9 y
    obtain ⟨N, hN⟩ := coeff_eq_zero_of_laurent_lem_9 z
    rw [sum_eq_lem_643 p (N := M + N) fun l hl => by
        rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
      sum_eq_lem_643 p (N := M + N) fun l hl => hM l (by omega),
      sum_eq_lem_643 p (N := M + N) fun l hl => hN l (by omega), ← Finset.sum_add_distrib]
    simp [add_mul]
  map_smul' r y := by
    obtain ⟨N, hN⟩ := coeff_eq_zero_of_laurent_lem_9 y
    rw [sum_eq_lem_643 p (N := N) fun l hl => by rw [HahnSeries.coeff_smul, hN l hl, smul_zero],
      sum_eq_lem_643 p hN, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    simp [mul_assoc]

private theorem aux_lem_4782 (p : ℕ → R) (y z : R⸨X⸩) : aux_sym_42 p (y + z) = aux_sym_42 p y + aux_sym_42 p z :=
  (laurentLinearMapDef p).map_add y z

private theorem sum_eq_of_laurent_finset_lem (p : ℕ → R) (s : Finset ℕ) (c : ℕ → R) (y : ℕ → R⸨X⸩) :
    aux_sym_42 p (∑ l ∈ s, c l • y l) = ∑ l ∈ s, c l * aux_sym_42 p (y l) := by
  show laurentLinearMapDef p _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => (laurentLinearMapDef p).map_smul (c l) (y l)

private theorem finset_coeff_eq_of_laurent_lem_10 (p : ℕ → R) {j : ℕ} {y : R⸨X⸩} (hy : AuxNs2916 j y) :
    aux_sym_42 p y = ∑ l ∈ Finset.range j, y.coeff (-(l : ℤ)) * p l + p j := by
  rw [sum_eq_lem_643 p (N := j + 1) fun l hl => hy.2 _ (by omega), Finset.sum_range_succ, hy.1, one_mul]

private theorem aux_eq_lem_16244 {C : AuxStruct209 R g} (hC : C.AuxNs91) {p : ℕ → R} (hp : ∀ j ∈ C.aux_sym_7455, p j = 0) (a : ℕ) :
    aux_sym_42 p (C.f a) = p a := by
  by_cases ha : a ∈ C.aux_sym_7455
  · rw [hC.zero a ha, hp a ha]
    simp [aux_sym_42]
  · refine (finsum_eq_single _ a fun l hl => ?_).trans ?_
    · by_cases hlg : l ∈ C.aux_sym_7455
      · rw [hp l hlg, mul_zero]
      · rw [hC.aux_sym_8234 a ha l hlg]
        simp [hl]
    · rw [hC.aux_sym_8234 a ha a ha]
      simp

private theorem finset_coeff_eq_of_laurent_lem_3 {C : AuxStruct209 R g} (hC : C.AuxNs91) {y : R⸨X⸩} (hy : y ∈ C.ring) {N : ℕ}
    (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) : y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  refine ((aux_sym_8543 C hC y).mp hy).trans (finsum_eq_sum_of_support_subset _ fun l hl => ?_)
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private theorem aux_mem_lem_286 (C : AuxStruct209 R g) (a : ℕ) : C.f a ∈ C.ring := Algebra.subset_adjoin ⟨a, rfl⟩

private theorem eq_of_laurent_lem_26 {C : AuxStruct209 R g} (hC : C.AuxNs91) {p : ℕ → R}
    (hs : ∀ k, aux_sym_42 p (C.f (2 * g) * C.f k) = p (2 * g) * aux_sym_42 p (C.f k)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    aux_sym_42 p (C.f (2 * g) * y) = p (2 * g) * aux_sym_42 p y := by
  obtain ⟨N, hN⟩ := coeff_eq_zero_of_laurent_lem_9 y
  have hy' := finset_coeff_eq_of_laurent_lem_3 hC hy hN
  calc aux_sym_42 p (C.f (2 * g) * y)
      = aux_sym_42 p (∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • (C.f (2 * g) * C.f l)) := by
        conv_lhs => rw [hy']
        simp only [Finset.mul_sum, ← HahnSeries.C_mul_eq_smul]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
    _ = p (2 * g) * aux_sym_42 p y := by
        conv_rhs => rw [hy']
        rw [sum_eq_of_laurent_finset_lem, sum_eq_of_laurent_finset_lem, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hs]; ring

private theorem aux_lem_21983 {C : AuxStruct209 R g} (hC : C.AuxNs91) {j : ℕ} (hj : 4 * g ≤ j) :
    AuxNs2916 j (C.f (2 * g) * C.f (j - 2 * g)) := by
  have := of_laurent_lem_22 (aux_lem_29748 C hC le_rfl) (aux_lem_29748 C hC (j := j - 2 * g) (by omega))
  rwa [show 2 * g + (j - 2 * g) = j by omega] at this

private theorem finset_coeff_iff_lem (hg : 0 < g) {C : AuxStruct209 R g} (hC : C.AuxNs91) (p : ℕ → R) :
    aux_decl_954 C p ↔ p 0 = 1 ∧ (∀ j ∈ C.aux_sym_7455, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = aux_sym_42 p (C.f a * C.f b) := by
  constructor
  · rintro ⟨h0, aux_sym_3898, hmul⟩
    refine ⟨h0, aux_sym_3898, fun j hj => ?_, fun a _ b _ => hmul a b⟩
    rw [hmul, finset_coeff_eq_of_laurent_lem_10 p (aux_lem_21983 hC (by omega))]
    ring
  · rintro ⟨h0, aux_sym_3898, hrec, hmul⟩
    refine ⟨h0, aux_sym_3898, ?_⟩
    have hs : ∀ k, aux_sym_42 p (C.f (2 * g) * C.f k) = p (2 * g) * aux_sym_42 p (C.f k) := fun k => by
      rw [aux_eq_lem_16244 hC aux_sym_3898 k]
      by_cases hk : k ≤ 4 * g + 1
      · exact (hmul _ (by omega) _ hk).symm
      · have hm := aux_lem_21983 hC (j := 2 * g + k) (by omega)
        have hr := hrec (2 * g + k) (by omega)
        rw [show 2 * g + k - 2 * g = k by omega] at hm hr
        rw [finset_coeff_eq_of_laurent_lem_10 p hm, hr]
        ring
    have key : ∀ n a b, a + b < n → aux_sym_42 p (C.f a * C.f b) = p a * p b := by
      intro n
      induction n with
      | zero => intro a b h; omega
      | succ n ih =>
        have aux_sym_7269 : ∀ a b, a + b < n + 1 → 4 * g + 1 < a → aux_sym_42 p (C.f a * C.f b) = p a * p b := by
          intro a b hab ha
          obtain ⟨r, hr⟩ : ∃ r, r = C.f a - C.f (2 * g) * C.f (a - 2 * g) := ⟨_, rfl⟩
          have h_step_52638 := aux_lem_29748 C hC (j := a) (by omega)
          have h_step_9677 := aux_lem_21983 hC (j := a) (by omega)
          have hrN : ∀ l, a ≤ l → r.coeff (-(l : ℤ)) = 0 := by
            intro l hl
            rcases hl.lt_or_eq with hl | rfl
            · rw [hr, HahnSeries.coeff_sub, h_step_52638.2 _ (by omega), h_step_9677.2 _ (by omega), sub_zero]
            · rw [hr, HahnSeries.coeff_sub, h_step_52638.1, h_step_9677.1, sub_self]
          have hrmem : r ∈ C.ring := hr ▸ sub_mem (aux_mem_lem_286 C a) (mul_mem (aux_mem_lem_286 C _) (aux_mem_lem_286 C _))
          have aux_sym_8343 : C.f a = C.f (2 * g) * C.f (a - 2 * g) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • C.f l := by
            rw [← finset_coeff_eq_of_laurent_lem_3 hC hrmem hrN, hr]
            ring
          have hpa : p a = p (2 * g) * p (a - 2 * g) + ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) * p l := by
            rw [← aux_eq_lem_16244 hC aux_sym_3898 a, aux_sym_8343, aux_lem_4782, hs, sum_eq_of_laurent_finset_lem, aux_eq_lem_16244 hC aux_sym_3898]
            exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [aux_eq_lem_16244 hC aux_sym_3898])
          have aux_sym_8200 : C.f a * C.f b = C.f (2 * g) * (C.f (a - 2 * g) * C.f b) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • (C.f l * C.f b) := by
            rw [aux_sym_8343, add_mul, Finset.sum_mul, mul_assoc]
            simp only [← HahnSeries.C_mul_eq_smul, mul_assoc]
          rw [aux_sym_8200, aux_lem_4782, eq_of_laurent_lem_26 hC hs (mul_mem (aux_mem_lem_286 C _) (aux_mem_lem_286 C _)),
            ih _ _ (by omega), sum_eq_of_laurent_finset_lem, hpa, add_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun l hl => by
              rw [ih _ _ (by simp at hl; omega)]
              ring
        intro a b hab
        by_cases ha : 4 * g + 1 < a
        · exact aux_sym_7269 a b hab ha
        by_cases hb : 4 * g + 1 < b
        · rw [mul_comm, aux_sym_7269 b a (by omega) hb, mul_comm]
        · exact (hmul a (by omega) b (by omega)).symm
    exact fun a b => (key (a + b + 1) a b (by omega)).symm

private theorem eq_of_laurent_alg_hom_lem_32 (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (x : R⸨X⸩) : Φ (r • x) = r • Φ x := by
  have hC : (HahnSeries.C r : R⸨X⸩) = algebraMap R R⸨X⸩ r := by simp [HahnSeries.algebraMap_apply']
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul, hC, AlgEquiv.commutes]

private theorem aux_eq_lem_656 {C C₀ : AuxStruct209 R g} (hC : C.AuxNs91) (hC₀ : C₀.AuxNs91) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C₀.AuxNs199 C μ Φ) {p p' : ℕ → R} (aux_sym_3898 : ∀ j ∈ C.aux_sym_7455, p j = 0 ∧ p' j = 0)
    (aux_sym_1515 : ∀ l ≤ 4 * g + 1, aux_sym_42 p (Φ (C₀.f l)) = aux_sym_42 p' (Φ (C₀.f l))) {j : ℕ} (hj : j ≤ 4 * g + 1) :
    p j = p' j := by
  by_cases h_step_52986 : j ∈ C.aux_sym_7455
  · rw [(aux_sym_3898 j h_step_52986).1, (aux_sym_3898 j h_step_52986).2]
  have h_step_17731 : C.f j ∈ C₀.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hiso.2 ▸ aux_mem_lem_286 C j
  obtain ⟨y, hy, h_step_52459⟩ := Subalgebra.mem_map.mp h_step_17731
  replace h_step_52459 : Φ y = C.f j := h_step_52459
  have hbound : ∀ l, 4 * g + 1 < l → (C.f j).coeff (-(l : ℤ)) = 0 := fun l hl => by
    have hl' : l ∉ C.aux_sym_7455 := fun h => by have := (hC.range l h).2; omega
    rw [hC.aux_sym_8234 j h_step_52986 l hl']
    simp only [show l ≠ j by omega, ↓reduceIte]
  have h_step_18367 : ∀ l, 4 * g + 2 ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    by_contra aux_sym_8036
    have hy0 : y ≠ 0 := fun h => aux_sym_8036 (by rw [h, HahnSeries.coeff_zero])
    have h_step_26621 : y.order ≤ -(l : ℤ) := HahnSeries.order_le_of_coeff_ne_zero aux_sym_8036
    have hch := hiso.1 y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    have hne' : (C.f j).coeff y.order ≠ 0 := by
      rw [← h_step_52459, hch.2]
      exact (Units.mul_right_eq_zero _).not.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hy0)
    have hm : (((-y.order).toNat : ℕ) : ℤ) = -y.order := Int.toNat_of_nonneg (by omega)
    apply hne'
    have := hbound (-y.order).toNat (by omega)
    rwa [hm, neg_neg] at this
  have h_step_24369 : C.f j = ∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • Φ (C₀.f l) := by
    calc C.f j = Φ y := h_step_52459.symm
      _ = Φ (∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • C₀.f l) :=
          congrArg Φ (finset_coeff_eq_of_laurent_lem_3 hC₀ hy h_step_18367)
      _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun l _ => eq_of_laurent_alg_hom_lem_32 Φ _ _
  rw [← aux_eq_lem_16244 hC (fun i hi => (aux_sym_3898 i hi).1) j, ← aux_eq_lem_16244 hC (fun i hi => (aux_sym_3898 i hi).2) j, h_step_24369,
    sum_eq_of_laurent_finset_lem, sum_eq_of_laurent_finset_lem]
  exact Finset.sum_congr rfl fun l hl => by rw [aux_sym_1515 l (by simp at hl; omega)]

theorem aux_lem_7119 : auxDef_9706 := fun _ _ _ _ _ _ hg hC =>
  ⟨finset_coeff_iff_lem hg hC _, fun _ _ _ _ hC₀ hiso aux_sym_3898 aux_sym_1515 _ hj => aux_eq_lem_656 hC hC₀ hiso aux_sym_3898 aux_sym_1515 hj⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
