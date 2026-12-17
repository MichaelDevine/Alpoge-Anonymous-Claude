import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentMatrixNs2

variable {R : Type} [CommRing R] {g : ℕ}

theorem coeff_eq_zero_lem_26 {C : AuxStruct209 R g} (hE : C.AuxNs124) (j : ℕ) {m : ℤ} (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [AuxStruct209.c] using this

theorem aux_lem_29748 {C : AuxStruct209 R g} (hC : C.AuxNs91) (hE : C.AuxNs124) {j : ℕ} (hj : j ∉ C.aux_sym_7455) :
    AuxNs2916 j (C.f j) :=
  ⟨by simpa using hC.aux_sym_8234 j hj j hj, fun _ hm => coeff_eq_zero_lem_26 hE j hm⟩

theorem coeff_eq_zero_of_laurent_alg_hom_lem_3 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 1 Φ) {n : ℤ} {y : R⸨X⸩}
    (hy : ∀ m < n, y.coeff m = 0) : (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = y.coeff n := by
  obtain ⟨h1, h2⟩ := hΦ n y hy
  exact ⟨h1, by simpa using h2⟩

private theorem aux_lem_11069 (C : AuxStruct209 R g) : (Set.ofPred (· ∉ C.aux_sym_7455)).Infinite := by
  have : Set.ofPred (· ∉ C.aux_sym_7455) = ((C.aux_sym_7455 : Set ℕ))ᶜ := rfl
  rw [this]
  exact C.aux_sym_7455.finite_toSet.infinite_compl

theorem of_laurent_alg_hom_lem_18 {C : AuxStruct209 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.AuxNs91) (hE : C.AuxNs124) (hΦ : auxDef_8378 1 Φ) :
    IsUnit (C.laurentMatrixDetDef Φ C.aux_sym_7455) := by
  have hinf := aux_lem_11069 C
  have hmono := Nat.nth_strictMono hinf
  have hmem := Nat.nth_mem_of_infinite hinf
  unfold AuxStruct209.laurentMatrixDetDef
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_eq_one fun a _ => ?_]
    · exact isUnit_one
    simp only [Matrix.of_apply]
    have hm := aux_lem_29748 hC hE (hmem a)
    rw [(coeff_eq_zero_of_laurent_alg_hom_lem_3 hΦ hm.2).2, hm.1]
  · intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [Matrix.of_apply]
    have hm := aux_lem_29748 hC hE (hmem a)
    have := hmono (Fin.lt_def.mp hab')
    exact (coeff_eq_zero_of_laurent_alg_hom_lem_3 hΦ hm.2).1 _ (by omega)

theorem aux_exists_lem_484 (hS : AuxNs347) {C : AuxStruct209 R g} (hg : 0 < g) (h_step_41736 : IsUnit (small g : R))
    (hC : C.AuxNs91) (hE : C.AuxNs124) (b : Fin (2 * g) → R) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → b h = 0) :
    ∃ C', C.finsetDef_398 C.aux_sym_7455 b C' := by
  have h2g : 2 * g ∉ C.aux_sym_7455 := fun h => by have := (hC.range _ h).2; omega
  have hunit : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) h_step_41736
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hsum : ∀ m ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff m = 0 := by
    intro m hm'
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [HahnSeries.coeff_smul, coeff_eq_zero_lem_26 hE h (by have := h.isLt; omega), smul_zero]
  have hm := aux_lem_29748 hC hE h2g
  have h_step_16576 : AuxNs2916 (2 * g) (C.aux_sym_262 b) := by
    refine ⟨?_, fun m hm' => ?_⟩
    · simp only [AuxStruct209.aux_sym_262, HahnSeries.coeff_add, hsum _ le_rfl, hm.1, add_zero]
    · simp only [AuxStruct209.aux_sym_262, HahnSeries.coeff_add, hsum _ hm'.le, hm.2 m hm', add_zero]
  obtain ⟨Φ, ⟨hΦ, h_step_23270⟩, -⟩ := hS.root R (2 * g) (C.aux_sym_262 b) (by omega) hunit h_step_16576
  have hcell : auxDef_2399 g C.aux_sym_7455 := ⟨hC.card, hC.range⟩
  obtain ⟨C', hC', h_step_26686, hiso⟩ := (hS.move R g C 1 Φ C.aux_sym_7455 hC hΦ hcell).mp (of_laurent_alg_hom_lem_18 hC hE hΦ)
  exact ⟨C', hb, hC', h_step_26686, Φ, hiso, h_step_23270⟩

private theorem coeff_sum_eq_zero_of_laurent_lem_2 {F : ℕ → R⸨X⸩} {m : ℤ} (h : ∀ l, (F l).coeff m = 0) :
    (∑ᶠ l, F l).coeff m = 0 := by
  by_cases hf : (Function.support F).Finite
  · rw [finsum_eq_sum F hf, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun l _ => h l
  · rw [finsum_of_infinite_support hf]
    rfl

theorem of_laurent_alg_hom_lem_3 (hS : AuxNs347) {C C' : AuxStruct209 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.AuxNs91) (hE : C.AuxNs124)
    (hC' : C'.AuxNs91) (h_step_26686 : C'.aux_sym_7455 = C.aux_sym_7455) (hΦ : C.AuxNs199 C' 1 Φ) : C'.AuxNs124 := by
  intro j w hw
  by_cases hj : j ∈ C'.aux_sym_7455
  · simp [AuxStruct209.c, hC'.zero j hj]
  have hmem : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
  rw [← hΦ.2] at hmem
  obtain ⟨z, hz, hzf⟩ := Subalgebra.mem_map.mp hmem
  have h_step_6048 : Φ z = C'.f j := hzf
  have aux_sym_4200 := ((hS.aux_sym_9134 R g C hC).1 z).mp hz
  have step : ∀ k : ℕ, j < k → (∀ m < -(k : ℤ), z.coeff m = 0) → z.coeff (-(k : ℤ)) = 0 := by
    intro k hjk hQ
    by_cases hk : k ∈ C.aux_sym_7455
    · rw [aux_sym_4200]
      refine coeff_sum_eq_zero_of_laurent_lem_2 fun l => ?_
      rw [HahnSeries.coeff_smul]
      rcases lt_trichotomy l k with hlk | rfl | hlk
      · rw [coeff_eq_zero_lem_26 hE l (by omega), smul_zero]
      · rw [hC.zero l hk, HahnSeries.coeff_zero, smul_zero]
      · rw [hQ _ (by omega), zero_smul]
    · have h1 := (coeff_eq_zero_of_laurent_alg_hom_lem_3 hΦ.1 hQ).2
      have hkj : k ≠ j := by omega
      rw [h_step_6048, hC'.aux_sym_8234 j hj k (by rwa [h_step_26686])] at h1
      simp only [hkj, ↓reduceIte] at h1
      exact h1.symm
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ m < -(K : ℤ), z.coeff m = 0 :=
    ⟨(-z.order).toNat, fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  have down : ∀ d k : ℕ, j ≤ k → K ≤ k + d → ∀ m < -(k : ℤ), z.coeff m = 0 := by
    intro d
    induction d with
    | zero => intro k _ hk m hm; exact hK m (by omega)
    | succ d ih =>
      intro k hjk hk m hm
      have hQ := ih (k + 1) (by omega) (by omega)
      by_cases hm' : m < -((k + 1 : ℕ) : ℤ)
      · exact hQ m hm'
      · have : m = -((k + 1 : ℕ) : ℤ) := by omega
        rw [this]
        exact step (k + 1) (by omega) hQ
  have key := down K j le_rfl (by omega)
  show (C'.f j).coeff (w - j) = 0
  rw [← h_step_6048]
  exact (coeff_eq_zero_of_laurent_alg_hom_lem_3 hΦ.1 key).1 _ (by omega)

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.LaurentMatrixNs2
