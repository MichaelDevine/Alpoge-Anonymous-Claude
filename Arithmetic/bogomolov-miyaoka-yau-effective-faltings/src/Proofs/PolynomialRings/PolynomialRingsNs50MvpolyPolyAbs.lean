import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem mvpoly_poly_abs_eq_lem_22 (C : CoreArithmeticNs2430 R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk card_le_of_prime_lem_16 f =>
    simp only [CoreArithmeticNs2430.map, CoreArithmeticNs2430.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem polynomial_rings_eq_lem_1362 {R' : Type} [CommRing R'] (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (b : Fin (2 * g) → R) :
    (C.polynomial_rings_eq_lem_74 b).map ρ = (C.map ρ).polynomial_rings_eq_lem_74 (ρ ∘ b) := by
  ext n
  simp [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, CoreArithmeticNs2430.map, HahnSeries.coeff_sum]

private theorem polynomial_rings_eq_lem_7226 {R' : Type} [CommRing R'] (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (h : ℕ) :
    (C.map ρ).coeff_tot_deg_le_of_abs_lem h = ρ (C.coeff_tot_deg_le_of_abs_lem h) := rfl

private theorem polynomial_rings_eq_lem_2328 {R' : Type} [CommRing R'] (C : CoreArithmeticNs2430 R g) (ρ : R →+* R')
    (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (hΦ : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) (S : Finset ℕ) :
    (C.map ρ).mvpolyPolyMatrixDef_90 Φ' S = ρ (C.mvpolyPolyMatrixDef_90 Φ S) := by
  unfold CoreArithmeticNs2430.mvpolyPolyMatrixDef_90
  rw [RingHom.map_det]
  congr 1
  ext a c
  simp [CoreArithmeticNs2430.map, hΦ]

private theorem coeff_eq_lem_404 (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) (j i : ℕ) (hi : i ∉ C.card_le_of_prime_lem_16) :
    (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  by_cases hj : j ∈ C.card_le_of_prime_lem_16
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hC.zero j hj, hij]
  · exact hC.mvpoly_poly_submodule_exists_lem_28 j hj i hi

private theorem polynomial_rings_eq_of_coeff_sum_lem (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) (b : Fin (2 * g) → R) (i : ℕ)
    (hi : i ∉ C.card_le_of_prime_lem_16) :
    (C.polynomial_rings_eq_lem_74 b).coeff (-(i : ℤ)) = (if i = 2 * g then 1 else 0) + ∑ h : Fin (2 * g), b h * if i = h.1 then 1 else 0 := by
  simp only [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul,
    coeff_eq_lem_404 C hC _ i hi]

private theorem polynomial_rings_eq_lem_1148 (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) (i : ℕ) (hi : 2 * g ≤ i) : i ∉ C.card_le_of_prime_lem_16 :=
  fun h => absurd (hC.range i h).2 (not_lt.mpr hi)

private theorem polynomial_rings_prop_lem_1166 (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) (b : Fin (2 * g) → R) : CoreArithmeticEchelonNs2 (2 * g) (C.polynomial_rings_eq_lem_74 b) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [polynomial_rings_eq_of_coeff_sum_lem C hC b _ (polynomial_rings_eq_lem_1148 C hC _ le_rfl)]
    rw [Finset.sum_eq_zero (fun h _ => by simp [show 2 * g ≠ h.1 by omega]), add_zero]
    simp
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
    have hi : 2 * g < i := by omega
    rw [polynomial_rings_eq_of_coeff_sum_lem C hC b _ (polynomial_rings_eq_lem_1148 C hC _ hi.le),
      Finset.sum_eq_zero (fun h _ => by simp [show i ≠ h.1 by omega]), add_zero]
    simp [show i ≠ 2 * g by omega]

private theorem coeff_eq_lem_428 (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) (b : Fin (2 * g) → R) (h : Fin (2 * g))
    (hh : h.1 ∉ C.card_le_of_prime_lem_16) : (C.polynomial_rings_eq_lem_74 b).coeff (-(h.1 : ℤ)) = b h := by
  rw [polynomial_rings_eq_of_coeff_sum_lem C hC b _ hh]
  simp [show h.1 ≠ 2 * g by omega, Fin.val_inj]

private theorem matrix_linear_dvd_lem_58 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit ?_ hs
  exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))

private theorem polynomial_rings_exists_of_ideal_lem (core_arithmetic_eq_lem_24118 : WittSubspaceNs56) (val_fld_4310 : WittSubspaceStruct264) (C C₁ C₂ : CoreArithmeticNs2430 R g)
    (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.CoreArithmeticModelNs) (b β : Fin (2 * g) → R)
    (h₁ : C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 b C₁) (h₂ : C₁.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 β C₂) (I : Ideal R) (hβ : ∀ h, β h ∈ I) :
    ∃ b', C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 b' C₂ ∧ ∀ h, b' h - b h ∈ I := by
  obtain ⟨polynomial_rings_eq_lem_496, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩ := h₁
  obtain ⟨h_ne_zero_hyp_1696, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩ := h₂
  have hΨ : IsCoeffEqZeroPred6 1 (Φ₁.trans Φ₂) := by
    simpa using (((core_arithmetic_eq_lem_24118.val_fld_4804 R).2 1).2 Φ₁ hΦ₁).2.1 1 Φ₂ hΦ₂
  have hiso : C.ring.map ((Φ₁.trans Φ₂ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = C₂.ring := by
    rw [← hr₂, ← hr₁, Subalgebra.map_map]
    rfl
  have h_step_hyp_1112 : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((val_fld_4310 R g C hg hs hC).1 C.card_le_of_prime_lem_16 b C₁ ⟨polynomial_rings_eq_lem_496, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩).1
  have h_step_hyp_62852 : C₂.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((val_fld_4310 R g C₁ hg hs hC₁).1 C.card_le_of_prime_lem_16 β C₂ ⟨h_ne_zero_hyp_1696, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩).1
  obtain ⟨b', hb', h_step_hyp_20004⟩ := (val_fld_4310 R g C hg hs hC).2 C₂ (Φ₁.trans Φ₂) hC₂ ⟨hΨ, hiso⟩ h_step_hyp_62852
  rw [hg₂] at hb'
  refine ⟨b', hb', fun h => ?_⟩
  by_cases hh : h.1 ∈ C.card_le_of_prime_lem_16
  · rw [hb'.1 h hh, polynomial_rings_eq_lem_496 h hh, sub_zero]
    exact I.zero_mem
  have key : C₁.polynomial_rings_eq_lem_74 β = Φ₁ (C.polynomial_rings_eq_lem_74 b') := by
    apply Φ₂.injective
    rw [hf₂, ← h_step_hyp_20004]
    rfl
  have hdiff : C.polynomial_rings_eq_lem_74 b' - C.polynomial_rings_eq_lem_74 b = ∑ h', β h' • Φ₁.symm (C₁.f h') := by
    apply Φ₁.injective
    rw [map_sub, ← key, map_sum, CoreArithmeticNs2430.polynomial_rings_eq_lem_74, h_step_hyp_1112, ← hf₁]
    simp only [core_arithmetic_eq_lem_21502, AlgEquiv.apply_symm_apply]
    abel
  have hcoeff := congrArg (fun y : R⸨X⸩ => y.coeff (-(h.1 : ℤ))) hdiff
  simp only [HahnSeries.coeff_sub, coeff_eq_lem_428 C hC _ h hh, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul] at hcoeff
  rw [hcoeff]
  exact I.sum_mem fun h' _ => I.mul_mem_right _ (hβ h')

private theorem polynomial_rings_prop_lem_1996 (core_arithmetic_eq_lem_24118 : WittSubspaceNs56) (val_fld_4310 : WittSubspaceStruct264) {R' : Type} [CommRing R']
    (C C₁ : CoreArithmeticNs2430 R g) (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.CoreArithmeticModelNs) (b : Fin (2 * g) → R)
    (h₁ : C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 b C₁) (h_step_hyp_5298 : IsUnit C₁.matrix_linear_eq_lem_128) (ρ : R →+* R')
    (h_mem_hyp_2504 : ∀ h < 2 * g, h ∉ C.card_le_of_prime_lem_16 → ρ (C₁.coeff_tot_deg_le_of_abs_lem h) = 0) :
    (C.map ρ).CoreArithmeticNs3540 C.card_le_of_prime_lem_16 (ρ ∘ b) (C₁.map ρ) := by
  have hl := (val_fld_4310 R g C hg hs hC).1 C.card_le_of_prime_lem_16 b C₁ h₁
  refine ⟨hl.2.2 R' ρ, ⟨?_, fun h hh val_fld_2332 => ?_⟩, ?_⟩
  · change (C₁.f (2 * g)).map ρ = _
    rw [hl.1]
    ext n
    simp [HahnSeries.coeff_single]
  · change (C₁.map ρ).coeff_tot_deg_le_of_abs_lem h = 0
    rw [polynomial_rings_eq_lem_7226]
    exact h_mem_hyp_2504 h hh (h₁.2.2.1 ▸ val_fld_2332)
  · rw [((core_arithmetic_eq_lem_24118.val_fld_5560 R g C₁ h₁.2.1).2.2.2.2.2.1 R' ρ).2.1]
    exact h_step_hyp_5298.map ρ

private theorem matrix_linear_eq_of_coeff_lem_20 {R' : Type} [CommRing R'] (ρ : R →+* R') (a : ℤ) :
    (single a (1 : R)).map ρ = single a (1 : R') := by
  ext n
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem polynomial_rings_exists_lem_52 (core_arithmetic_eq_lem_24118 : WittSubspaceNs56) (val_fld_4310 : WittSubspaceStruct264) {O : Type} [CommRing O]
    [IsLocalRing O] (C : CoreArithmeticNs2430 O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.CoreArithmeticModelNs)
    (b : Fin (2 * g) → O) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → b h = 0) (D : CoreArithmeticNs2430 (ResidueField O) g)
    (hD : (C.map (residue O)).IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 (residue O ∘ b) D) :
    ∃ C₁, C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 b C₁ ∧ C₁.map (residue O) = D := by
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have h_step_hyp_53510 : (C.map (residue O)).CoreArithmeticModelNs :=
    ((core_arithmetic_eq_lem_24118.val_fld_5560 O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  have hcell : IsCardLePred18 g C.card_le_of_prime_lem_16 := ⟨hC.card, hC.range⟩
  obtain ⟨Φ, ⟨h_cont_hyp_42, h_step_hyp_26326⟩, -⟩ := core_arithmetic_eq_lem_24118.root O (2 * g) (C.polynomial_rings_eq_lem_74 b) (by omega) (matrix_linear_dvd_lem_58 hg hs)
    (polynomial_rings_prop_lem_1166 C hC b)
  obtain ⟨Φ', h_step_hyp_19742, h_step_hyp_10408⟩ := (((core_arithmetic_eq_lem_24118.val_fld_4804 O).2 1).2 Φ h_cont_hyp_42).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at h_step_hyp_19742
  obtain ⟨-, h_step_hyp_43102, h_eq_hyp_986, Ψ, hΨ, h_step_hyp_7876⟩ := hD
  have h_step_hyp_12542 : Φ' ((C.map (residue O)).polynomial_rings_eq_lem_74 (residue O ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← polynomial_rings_eq_lem_1362, h_step_hyp_10408, h_step_hyp_26326, matrix_linear_eq_of_coeff_lem_20]
  have h_step_hyp_52174 : Φ' = Ψ := by
    obtain ⟨Θ, -, hΘ⟩ := core_arithmetic_eq_lem_24118.root (ResidueField O) (2 * g) ((C.map (residue O)).polynomial_rings_eq_lem_74 (residue O ∘ b))
      (by omega) (matrix_linear_dvd_lem_58 hg hsk) (polynomial_rings_prop_lem_1166 _ h_step_hyp_53510 _)
    rw [hΘ Φ' ⟨h_step_hyp_19742, h_step_hyp_12542⟩, hΘ Ψ ⟨hΨ.1, h_step_hyp_7876⟩]
  have hk : IsUnit ((C.map (residue O)).mvpolyPolyMatrixDef_90 Ψ C.card_le_of_prime_lem_16) :=
    (core_arithmetic_eq_lem_24118.move (ResidueField O) g (C.map (residue O)) 1 Ψ C.card_le_of_prime_lem_16 h_step_hyp_53510 hΨ.1 hcell).mpr ⟨D, h_step_hyp_43102, h_eq_hyp_986, hΨ⟩
  rw [← h_step_hyp_52174, polynomial_rings_eq_lem_2328 C (residue O) Φ Φ' h_step_hyp_10408] at hk
  have hunit : IsUnit (C.mvpolyPolyMatrixDef_90 Φ C.card_le_of_prime_lem_16) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hk.ne_zero
  obtain ⟨C₁, h_step_hyp_20022, h_step_hyp_57646, h_step_hyp_42678⟩ := (core_arithmetic_eq_lem_24118.move O g C 1 Φ C.card_le_of_prime_lem_16 hC h_cont_hyp_42 hcell).mp hunit
  have h_eq_hyp_5870 : C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 b C₁ := ⟨hb, h_step_hyp_20022, h_step_hyp_57646, Φ, h_step_hyp_42678, h_step_hyp_26326⟩
  refine ⟨C₁, h_eq_hyp_5870, ?_⟩
  have mvpoly_poly_coeff_eq_lem_106 := ((val_fld_4310 O g C hg hs hC).1 C.card_le_of_prime_lem_16 b C₁ h_eq_hyp_5870).2.2 (ResidueField O) (residue O)
  exact ((val_fld_4310 (ResidueField O) g (C.map (residue O)) hg hsk h_step_hyp_53510).1 C.card_le_of_prime_lem_16 (residue O ∘ b) D
    ⟨fun h hh => by simp [hb h hh], h_step_hyp_43102, h_eq_hyp_986, Ψ, hΨ, h_step_hyp_7876⟩).2.1 _ mvpoly_poly_coeff_eq_lem_106

private theorem witt_subspace_prop_of_witt_lem_50 (core_arithmetic_eq_lem_24118 : WittSubspaceNs56) (val_fld_4310 : WittSubspaceStruct264) (matrix_linear_ne_of_mvpoly_poly_lem : FinrankSumStruct) {O : Type}
    [CommRing O] [IsLocalRing O] (C C₁ : CoreArithmeticNs2430 O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.CoreArithmeticModelNs)
    (b : Fin (2 * g) → O) (h₁ : C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 b C₁) (h_step_hyp_5298 : IsUnit C₁.matrix_linear_eq_lem_128) (n : ℕ)
    (h_mem_hyp_2504 : ∀ h < 2 * g, h ∉ C.card_le_of_prime_lem_16 → C₁.coeff_tot_deg_le_of_abs_lem h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ b' C₂, C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 b' C₂ ∧ IsUnit C₂.matrix_linear_eq_lem_128 ∧
      (∀ h < 2 * g, h ∉ C.card_le_of_prime_lem_16 → C₂.coeff_tot_deg_le_of_abs_lem h ∈ maximalIdeal O ^ (n + 2)) ∧
      ∀ h, b' h - b h ∈ maximalIdeal O ^ (n + 1) := by
  have h_step_hyp_20022 : C₁.CoreArithmeticModelNs := h₁.2.1
  have h_step_hyp_30238 : C₁.card_le_of_prime_lem_16 = C.card_le_of_prime_lem_16 := h₁.2.2.1
  have hf : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((val_fld_4310 O g C hg hs hC).1 C.card_le_of_prime_lem_16 b C₁ h₁).1
  set I := maximalIdeal O ^ (n + 1) with hI
  have h_step_hyp_16554 : I ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact Ideal.pow_le_self (by omega)
  let M : Matrix {h : Fin (2 * g) // h.1 ∉ C₁.card_le_of_prime_lem_16} {h : Fin (2 * g) // h.1 ∉ C₁.card_le_of_prime_lem_16} O :=
    Matrix.of fun h h' => C₁.derivDef_2 C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
      LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h.1)))
  have hM : IsUnit M.det := h_step_hyp_5298
  let e : {h : Fin (2 * g) // h.1 ∉ C₁.card_le_of_prime_lem_16} → O := fun h => -((2 * g : ℕ) : O) * C₁.coeff_tot_deg_le_of_abs_lem h.1
  have he : ∀ h, e h ∈ I := fun h => I.mul_mem_left _ (h_mem_hyp_2504 h.1.1 h.1.2 (h_step_hyp_30238 ▸ h.2))
  let β' := Matrix.mulVec M⁻¹ e
  have h_matrix_hyp_66 : Matrix.mulVec M β' = e := by
    simp only [β', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  let β : Fin (2 * g) → O := fun h => if hh : h.1 ∉ C₁.card_le_of_prime_lem_16 then β' ⟨h, hh⟩ else 0
  have h_ideal_mem_hyp_56 : ∀ h, β h ∈ I := by
    intro h
    by_cases hh : h.1 ∉ C₁.card_le_of_prime_lem_16
    · simp only [β, hh, β', Matrix.mulVec, dotProduct]
      exact I.sum_mem fun j _ => I.mul_mem_left _ (he j)
    · simp only [β, hh, ↓reduceDIte]
      exact I.zero_mem
  have h_step_hyp_4586 : ∀ h : Fin (2 * g), h.1 ∈ C₁.card_le_of_prime_lem_16 → β h = 0 := by
    intro h hh
    simp [β, hh]
  obtain ⟨C₂, hS, hcong, hnew⟩ := matrix_linear_ne_of_mvpoly_poly_lem O g C₁ I β hg hs h_step_hyp_20022 hf h_step_hyp_16554 h_ideal_mem_hyp_56 h_step_hyp_4586
  have h_step_hyp_30712 : C₂.card_le_of_prime_lem_16 = C₁.card_le_of_prime_lem_16 := hS.2.2.1
  have h_step_hyp_52932 : C₂.CoreArithmeticModelNs := hS.2.1
  obtain ⟨b', hb', hdiff⟩ := polynomial_rings_exists_of_ideal_lem core_arithmetic_eq_lem_24118 val_fld_4310 C C₁ C₂ hg hs hC b β h₁ (h_step_hyp_30238 ▸ hS) I h_ideal_mem_hyp_56
  refine ⟨b', C₂, hb', ?_, ?_, hdiff⟩
  · have mvpoly_poly_coeff_eq_lem_106 : C₂.map (residue O) = C₁.map (residue O) := by
      unfold CoreArithmeticNs2430.map
      congr 1
      funext j
      ext w
      simp only [HahnSeries.map_coeff]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      have := hcong j (w + j)
      simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at this
      exact Ideal.pow_le_self (by omega) this
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,
      ← ((core_arithmetic_eq_lem_24118.val_fld_5560 O g C₂ h_step_hyp_52932).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1, mvpoly_poly_coeff_eq_lem_106,
      ((core_arithmetic_eq_lem_24118.val_fld_5560 O g C₁ h_step_hyp_20022).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1,
      IsLocalRing.residue_ne_zero_iff_isUnit]
    exact h_step_hyp_5298
  · intro h hh val_fld_2332
    have h_step_hyp_52582 : h ∉ C₁.card_le_of_prime_lem_16 := h_step_hyp_30238 ▸ val_fld_2332
    have key := hnew h hh
    have hsum : ∑ h' : Fin (2 * g), β h' * C₁.derivDef_2 C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
        LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = e ⟨⟨h, hh⟩, h_step_hyp_52582⟩ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun h' : Fin (2 * g) => h'.1 ∉ C₁.card_le_of_prime_lem_16)]
      have h0 : ∑ h' : {h' : Fin (2 * g) // ¬ h'.1 ∉ C₁.card_le_of_prime_lem_16}, β h'.1 * C₁.derivDef_2 C₁.top
          (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1.1 * LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = 0 :=
        Finset.sum_eq_zero fun h' _ => by rw [h_step_hyp_4586 h'.1 (not_not.mp h'.2), zero_mul]
      rw [h0, add_zero, ← h_matrix_hyp_66]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [β, h'.2, not_false_eq_true, ↓reduceDIte, Subtype.coe_eta]
      rw [mul_comm]
    rw [hsum] at key
    have h2 : ((2 * g : ℕ) : O) * C₂.coeff_tot_deg_le_of_abs_lem h ∈ I ^ 2 := by
      have : ((2 * g : ℕ) : O) * C₂.coeff_tot_deg_le_of_abs_lem h =
          ((2 * g : ℕ) : O) * (C₂.coeff_tot_deg_le_of_abs_lem h - C₁.coeff_tot_deg_le_of_abs_lem h) - e ⟨⟨h, hh⟩, h_step_hyp_52582⟩ := by
        simp only [e]; ring
      rw [this]; exact key
    obtain ⟨u, hu⟩ := matrix_linear_dvd_lem_58 hg hs
    have h3 : C₂.coeff_tot_deg_le_of_abs_lem h ∈ I ^ 2 := by
      have := (I ^ 2).mul_mem_left (↑u⁻¹ : O) h2
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
    rw [hI, ← pow_mul] at h3
    exact Ideal.pow_le_pow_right (by omega) h3

private theorem core_arithmetic_eventually_lem_4 {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] {ι : Type}
    (b : ℕ → ι → O) (hb : ∀ n h, b (n + 1) h - b n h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ L : ι → O, ∀ n h, b n h - L h ∈ maximalIdeal O ^ n := by
  have h_eq_hyp_8804 : ∀ h {m n : ℕ}, m ≤ n → b m h - b n h ∈ maximalIdeal O ^ m := by
    intro h m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := (maximalIdeal O ^ m).sub_mem ih (Ideal.pow_le_pow_right (by omega) (hb n h))
      convert this using 1
      abel
  have hL : ∀ h, ∃ L : O, ∀ n, b n h - L ∈ maximalIdeal O ^ n := by
    intro h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal O) inferInstance (f := fun n => b n h)
      (fun hmn => by rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact h_eq_hyp_8804 h hmn)
    exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this⟩
  choose L hL using hL
  exact ⟨L, fun n h => hL h n⟩

private theorem mvpoly_poly_ideal_eq_lem_30 {σ : Type} (I : Ideal R) (x : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ (Ideal.Quotient.mk I) (Ideal.Quotient.mk I ∘ x) p =
      Ideal.Quotient.mk I (MvPolynomial.eval x p) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem mvpoly_poly_mem_lem_210 {σ : Type} (I : Ideal R) (x y : σ → R) (hxy : ∀ i, x i - y i ∈ I)
    (p : MvPolynomial σ R) : MvPolynomial.eval x p - MvPolynomial.eval y p ∈ I := by
  rw [← Ideal.Quotient.eq, ← mvpoly_poly_ideal_eq_lem_30, ← mvpoly_poly_ideal_eq_lem_30]
  congr 1
  funext i
  exact Ideal.Quotient.eq.mpr (hxy i)

theorem polynomial_rings_eq_lem_5540 : IsCoreArithmeticEqPred1482 := by
  intro core_arithmetic_eq_lem_24118 val_fld_4310 val_fld_5328 matrix_linear_ne_of_mvpoly_poly_lem normalForm O _ _ _ g C hg hs hC h_step_hyp_56470
  set m := maximalIdeal O with hm
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have h_step_hyp_53510 : (C.map (residue O)).CoreArithmeticModelNs :=
    ((core_arithmetic_eq_lem_24118.val_fld_5560 O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨-, ⟨b₀, D, ⟨hD, h_exists_hyp_264, h_norm_hyp_46⟩, -⟩, -⟩ := normalForm (ResidueField O) g (C.map (residue O)) hg hsk h_step_hyp_53510 h_step_hyp_56470
  choose lift hlift using IsLocalRing.residue_surjective (R := O)
  let b : Fin (2 * g) → O := fun h => if h.1 ∈ C.card_le_of_prime_lem_16 then 0 else lift (b₀ h)
  have hb : ∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → b h = 0 := fun h hh => by simp [b, hh]
  have h_step_hyp_47926 : residue O ∘ b = b₀ := by
    funext h
    by_cases hh : h.1 ∈ C.card_le_of_prime_lem_16
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, map_zero]
      exact (hD.1 h hh).symm
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, hlift]
  rw [← h_step_hyp_47926] at hD
  obtain ⟨C₁, hC₁, h_le_hyp_1134⟩ := polynomial_rings_exists_lem_52 core_arithmetic_eq_lem_24118 val_fld_4310 C hg hs hC b hb D hD
  have h_step_hyp_27484 : IsUnit C₁.matrix_linear_eq_lem_128 := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := ((core_arithmetic_eq_lem_24118.val_fld_5560 O g C₁ hC₁.2.1).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1
    rw [← this, h_le_hyp_1134]
    exact h_norm_hyp_46.ne_zero
  have h_lt_hyp_2102 : ∀ h < 2 * g, h ∉ C.card_le_of_prime_lem_16 → C₁.coeff_tot_deg_le_of_abs_lem h ∈ m ^ (0 + 1) := by
    intro h hh val_fld_2332
    rw [zero_add, pow_one, hm, ← IsLocalRing.residue_eq_zero_iff, ← polynomial_rings_eq_lem_7226, h_le_hyp_1134]
    exact h_exists_hyp_264.2 h hh (hD.2.2.1 ▸ val_fld_2332)
  let CoreArithmeticNs3170 : ℕ → (Fin (2 * g) → O) × CoreArithmeticNs2430 O g → Prop := fun n p =>
    C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 p.1 p.2 ∧ IsUnit p.2.matrix_linear_eq_lem_128 ∧ ∀ h < 2 * g, h ∉ C.card_le_of_prime_lem_16 → p.2.coeff_tot_deg_le_of_abs_lem h ∈ m ^ (n + 1)
  have step : ∀ n p, CoreArithmeticNs3170 n p → ∃ q, CoreArithmeticNs3170 (n + 1) q ∧ ∀ h, q.1 h - p.1 h ∈ m ^ (n + 1) := by
    rintro n ⟨b', C'⟩ ⟨h₁, hj, he⟩
    obtain ⟨b'', C'', h₂, hj₂, he₂, hd⟩ := witt_subspace_prop_of_witt_lem_50 core_arithmetic_eq_lem_24118 val_fld_4310 matrix_linear_ne_of_mvpoly_poly_lem C C' hg hs hC b' h₁ hj n he
    exact ⟨(b'', C''), ⟨h₂, hj₂, he₂⟩, hd⟩
  choose next hnext hdiff using step
  let seq : (n : ℕ) → {p // CoreArithmeticNs3170 n p} := fun n =>
    Nat.rec ⟨(b, C₁), hC₁, h_step_hyp_27484, h_lt_hyp_2102⟩ (fun n p => ⟨next n p.1 p.2, hnext n p.1 p.2⟩) n
  have hseq : ∀ n h, (seq (n + 1)).1.1 h - (seq n).1.1 h ∈ m ^ (n + 1) :=
    fun n h => hdiff n (seq n).1 (seq n).2 h
  obtain ⟨L, hL⟩ := core_arithmetic_eventually_lem_4 (fun n => (seq n).1.1) hseq
  obtain ⟨P, μ, hrep⟩ := val_fld_5328 O g C C.card_le_of_prime_lem_16 hg hs hC
  have absDef_164 : ∀ n, IsUnit (MvPolynomial.eval (seq n).1.1 μ) ∧
      ∀ i, MvPolynomial.eval (seq n).1.1 (P i) ∈ m ^ (n + 1) := by
    intro n
    obtain ⟨hS, hU, hE⟩ := (seq n).2
    have hle : m ^ (n + 1) ≤ m := Ideal.pow_le_self (by omega)
    have coeff_ne_zero_of_val_lem : m ^ (n + 1) ≠ ⊤ := fun htop => (maximalIdeal.isMaximal O).ne_top (top_le_iff.mp (htop ▸ hle))
    have : Nontrivial (O ⧸ m ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr coeff_ne_zero_of_val_lem
    have h_exists_hyp_20 := polynomial_rings_prop_lem_1996 core_arithmetic_eq_lem_24118 val_fld_4310 C (seq n).1.2 hg hs hC (seq n).1.1 hS hU
      (Ideal.Quotient.mk (m ^ (n + 1))) (fun h hh val_fld_2332 => Ideal.Quotient.eq_zero_iff_mem.mpr (hE h hh val_fld_2332))
    obtain ⟨hunit, witt_subspace_eq_zero_lem_174⟩ := (hrep (O ⧸ m ^ (n + 1)) (Ideal.Quotient.mk (m ^ (n + 1)))
      (Ideal.Quotient.mk (m ^ (n + 1)) ∘ (seq n).1.1)).mp ⟨_, h_exists_hyp_20⟩
    simp only [mvpoly_poly_ideal_eq_lem_30] at hunit witt_subspace_eq_zero_lem_174
    refine ⟨?_, fun i => Ideal.Quotient.eq_zero_iff_mem.mp (witt_subspace_eq_zero_lem_174 i)⟩
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := (hunit.map (Ideal.Quotient.factor hle)).ne_zero
    rwa [Ideal.Quotient.factor_mk] at this
  have h_step_hyp_47730 : IsUnit (MvPolynomial.eval L μ) := by
    have h1 := mvpoly_poly_mem_lem_210 m (seq 1).1.1 L (fun h => by have := hL 1 h; rwa [pow_one] at this) μ
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at h1
    rw [← h1, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact (absDef_164 1).1
  have h_mvpoly_poly_hyp_106 : ∀ i, MvPolynomial.eval L (P i) = 0 := by
    intro i
    apply IsHausdorff.haus (I := m) inferInstance
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have h1 := mvpoly_poly_mem_lem_210 (m ^ n) ((seq n).1.1) L (hL n) (P i)
    have h2 := Ideal.pow_le_pow_right (I := m) (Nat.le_succ n) ((absDef_164 n).2 i)
    have h3 := (m ^ n).sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨C', hC'⟩ := (hrep O (RingHom.id O) L).mpr ⟨h_step_hyp_47730, h_mvpoly_poly_hyp_106⟩
  rw [mvpoly_poly_abs_eq_lem_22] at hC'
  exact ⟨L, C', hC'⟩

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
