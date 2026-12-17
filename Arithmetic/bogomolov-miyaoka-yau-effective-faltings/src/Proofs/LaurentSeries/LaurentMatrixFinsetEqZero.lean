import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentMatrixNs4

open aux_sym_5167.aux_sym_7962.AuxNs3968

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_eq_zero_lem_29 (y z : R⸨X⸩) (a b : ℤ) (hy : ∀ m < a, y.coeff m = 0)
    (hz : ∀ m < b, z.coeff m = 0) :
    (∀ m < a + b, (y * z).coeff m = 0) ∧ (y * z).coeff (a + b) = y.coeff a * z.coeff b := by
  have hya : ∀ m, y.coeff m ≠ 0 → a ≤ m := fun m hm => by
    by_contra h; exact hm (hy m (lt_of_not_ge h))
  have hzb : ∀ m, z.coeff m ≠ 0 → b ≤ m := fun m hm => by
    by_contra h; exact hm (hz m (lt_of_not_ge h))
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
    have h1 := hya _ hij.1
    have h2 := hzb _ hij.2.1
    omega
  · rw [HahnSeries.coeff_mul]
    by_cases hab : y.coeff a * z.coeff b = 0
    · rw [hab]
      refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
      have h1 := hya _ hij.1
      have h2 := hzb _ hij.2.1
      have e1 : aux_sym_9412.1 = a := by omega
      have e2 : aux_sym_9412.2 = b := by omega
      rw [e1, e2, hab]
    · rw [Finset.sum_eq_single (a, b)]
      · intro aux_sym_9412 hij aux_sym_8036
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
        have h1 := hya _ hij.1
        have h2 := hzb _ hij.2.1
        exact absurd (Prod.ext (by omega) (by omega)) aux_sym_8036
      · intro hn
        exfalso; apply hn
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support]
        exact ⟨left_ne_zero_of_mul hab, right_ne_zero_of_mul hab, trivial⟩

private theorem coeff_eq_of_laurent_lem (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]


private theorem coeff_eq_zero_lem_26 {C : AuxStruct209 R g} (hE : C.AuxNs124) (l : ℕ) {m : ℤ} (hm : m < -(l : ℤ)) :
    (C.f l).coeff m = 0 := by
  have := hE l (m + l) (by omega)
  simpa [AuxStruct209.c] using this

private theorem aux_lem_533 {C : AuxStruct209 R g} (hC : C.AuxNs91) (hg : 0 < g) : C.top ∈ C.aux_sym_7455 := by
  have aux_sym_8036 : C.aux_sym_7455.Nonempty := Finset.card_pos.mp (by rw [hC.card]; exact hg)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup C.aux_sym_7455 aux_sym_8036 id
  rw [AuxStruct209.top, he]
  exact hi

private theorem aux_sym_232 {C : AuxStruct209 R g} {i : ℕ} (hi : i ∈ C.aux_sym_7455) : i ≤ C.top :=
  Finset.le_sup (f := id) hi

private theorem laurent_coeff_eq_zero_lem_3 {C : AuxStruct209 R g} (hC : C.AuxNs91) (hE : C.AuxNs124) {h h' : ℕ} (hh : h < 2 * g) :
    (∀ m < (h : ℤ) - h' - C.top, (single (2 * g + 1 : ℤ) 1 * C.f h' *
      LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff m = 0) ∧
    (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
      ((h : ℤ) - h' - C.top) = -(((C.top + 2 * g - h : ℕ) : ℤ) : R) * (C.f h').coeff (-(h' : ℤ)) := by
  set J := C.top + 2 * g - h with aux_sym_5952
  have h_step_15536 : (J : ℤ) = C.top + 2 * g - h := by rw [aux_sym_5952]; push_cast [show h ≤ C.top + 2 * g by omega]; ring
  have h_step_55246 : J ∉ C.aux_sym_7455 := fun hmem => by have := aux_sym_232 hmem; omega
  have hs : ∀ m < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
    simp [ne_of_lt hm]
  have hf : ∀ m < -(h' : ℤ), (C.f h').coeff m = 0 := fun m hm => coeff_eq_zero_lem_26 hE h' hm
  have hd : ∀ m < -(J : ℤ) - 1, (LaurentSeries.derivative R (C.f J)).coeff m = 0 := fun m hm => by
    rw [coeff_eq_of_laurent_lem, coeff_eq_zero_lem_26 hE J (by omega), mul_zero]
  have aux_sym_6653 : (LaurentSeries.derivative R (C.f J)).coeff (-(J : ℤ) - 1) = -((J : ℤ) : R) := by
    rw [coeff_eq_of_laurent_lem, show -(J : ℤ) - 1 + 1 = -(J : ℤ) by ring, hC.aux_sym_8234 J h_step_55246 J h_step_55246]
    simp
  obtain ⟨h1, h_step_48525⟩ := coeff_eq_zero_lem_29 _ _ _ _ hs hf
  obtain ⟨h2, h2'⟩ := coeff_eq_zero_lem_29 _ _ _ _ h1 hd
  have he : (2 * g + 1 : ℤ) + -(h' : ℤ) + (-(J : ℤ) - 1) = (h : ℤ) - h' - C.top := by omega
  rw [he] at h2 h2'
  refine ⟨h2, ?_⟩
  rw [h2', h_step_48525, aux_sym_6653]
  simp
  ring

private theorem laurent_coeff_lem_3 {C : AuxStruct209 R g} (hC : C.AuxNs91) (hE : C.AuxNs124) (hg : 0 < g) {h h' : ℕ}
    (hh : h < 2 * g) (hle : h' ≤ h) :
    C.aux_sym_71 C.top (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) =
      (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
        (-(C.top : ℤ)) := by
  rw [AuxStruct209.aux_sym_71, sub_eq_self]
  refine (finsum_congr fun l => ?_).trans finsum_zero
  rcases lt_trichotomy l C.top with hl | hl | hl
  · rw [coeff_eq_zero_lem_26 hE l (by omega), mul_zero]
  · rw [hl, hC.zero _ (aux_lem_533 hC hg)]
    simp
  · rw [(laurent_coeff_eq_zero_lem_3 hC hE hh).1 _ (by omega), zero_mul]

theorem aux_lem_18818 {C : AuxStruct209 R g} (hg : 0 < g) (h_step_41736 : IsUnit (small g : R)) (hC : C.AuxNs91) (hE : C.AuxNs124) :
    IsUnit C.aux_sym_211 := by
  rw [AuxStruct209.aux_sym_211, Matrix.det_of_isUpperTriangular]
  · rw [IsUnit.prod_univ_iff]
    intro i
    rw [Matrix.of_apply, laurent_coeff_lem_3 hC hE hg i.1.2 le_rfl]
    have h2 := (laurent_coeff_eq_zero_lem_3 (C := C) (h' := i.1.1) hC hE i.1.2).2
    rw [show (i.1.1 : ℤ) - i.1.1 - C.top = -(C.top : ℤ) by ring] at h2
    rw [h2, hC.aux_sym_8234 _ i.2 _ i.2]
    simp only [↓reduceIte, mul_one, Int.cast_natCast]
    refine IsUnit.neg (isUnit_of_dvd_unit ?_ h_step_41736)
    exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
      have := aux_sym_232 (aux_lem_533 hC hg); have := hC.range _ (aux_lem_533 hC hg)
      calc C.top + 2 * g - i.1.1 ≤ 4 * g + 2 := by omega
        _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))
  · intro i j hij
    change j < i at hij
    rw [Matrix.of_apply, laurent_coeff_lem_3 hC hE hg i.1.2 (le_of_lt hij)]
    exact (laurent_coeff_eq_zero_lem_3 hC hE i.1.2).1 _ (by have : (j.1.1 : ℤ) < i.1.1 := (by exact_mod_cast hij); omega)

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentMatrixNs4
