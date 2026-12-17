module
public import Proofs.Matrix.MatrixComplexDerivMem2
public import Proofs.Matrix.MatrixComplexExp7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def subalgebraComplexExpDef (M : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {exp (2 * Real.pi * I / M)}

def auxDef_13923 {M : ℕ} (a b c d : aux_sym_10374 g M) : Prop :=
  ∀ j, Even ((a.1 j : ℕ) + b.1 j + c.1 j + d.1 j) ∧ Even ((a.2 j : ℕ) + b.2 j + c.2 j + d.2 j)

private theorem exp_mem_lem_24 (M : ℕ) : exp (2 * Real.pi * I / M) ∈ subalgebraComplexExpDef M :=
  Algebra.subset_adjoin (Set.mem_singleton _)

private theorem exp_mem_lem (M n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n ∈ subalgebraComplexExpDef M :=
  pow_mem (exp_mem_lem_24 M) n

private theorem exp_mem_lem_18 {M : ℕ} (hM : 0 < M) (m : ℤ) :
    exp (2 * Real.pi * I * m / M) ∈ subalgebraComplexExpDef M := by
  have hk : (((m % M).toNat : ℕ) : ℤ) = m % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm : ((m : ℤ) : ℂ) = (((m % M).toNat : ℕ) : ℂ) + M * ((m / M : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv m M
    rw [← hk] at h
    exact_mod_cast h.symm
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : 2 * (Real.pi : ℂ) * I * m / M =
      ((m % M).toNat : ℂ) * (2 * Real.pi * I / M) + ((m / M : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hm]
    field_simp
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact exp_mem_lem M _

private def aux_sym_5920 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0]

private theorem aux_eq_lem_2538 (k m : Fin 4) : matrixDef_286 k m = 1 / 2 - (aux_sym_5920 k m : ℝ) := by
  fin_cases k <;> fin_cases m <;> norm_num [matrixDef_286, aux_sym_5920]

private theorem sum_eq_lem_491 {K : Type*} [Field K] [CharZero K] (k : Fin 4) (t : Fin 4 → Fin 4 → K)
    (ht : ∀ k m, t k m = 1 / 2 - (aux_sym_5920 k m : K)) {M H : K} (hH : H ≠ 0) (hM : M = 2 * H)
    (x : Fin 4 → K) (s e : K) (hs : ∑ m, x m = s + s) :
    ∑ m, t k m * (x m / M) + e / 2 = (s - ∑ m, (aux_sym_5920 k m : K) * x m + e * H) / M := by
  subst hM
  simp only [ht, Fin.sum_univ_four] at hs ⊢
  field_simp
  linear_combination hs

theorem matrix_complex_mem_lem_2 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → aux_sym_10374 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ subalgebraComplexExpDef M) ∧
      ∀ (α β : Fin g → Fin 2) (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
        (z : Fin 4 → Fin g → ℂ),
        (2 : ℂ) ^ g * complexExpSumDef_2 (fun i j => (a i j : ℝ) / M) β *
            matrixComplexMultisetDef S τ (sumDef_167 (fun i j => (a i j : ℝ) / M) α)
              (complexSumDef_6 (fun i j => z i j + (b i j : ℂ) / M) β) =
          l α β * ∏ k, matrixComplexMultisetDef_6 (S k) M τ (fun j => ∑ i, (matrixDef_286 k i : ℂ) * z i j) (q α β k) := by
  obtain ⟨H, hH⟩ := h2
  have h_step_8519 : H ≠ 0 := by
    rintro rfl
    omega
  have ha' : ∀ j, ∃ r, ∑ i, a i j = r + r := ha
  have hb' : ∀ j, ∃ r, ∑ i, b i j = r + r := hb
  choose aux_sym_6198 hsa using ha'
  choose aux_sym_6682 aux_sym_8090 using hb'
  obtain ⟨a', ha'⟩ : ∃ a' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ α k j,
      a' α k j = aux_sym_6198 j - ∑ m, aux_sym_5920 k m * a m j + ((α j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ β k j,
      b' β k j = aux_sym_6682 j - ∑ m, aux_sym_5920 k m * b m j + ((β j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  have h_step_23599 : ∀ (α β : Fin g → Fin 2) (k : Fin 4), ∃ (c : aux_sym_10374 g M) (n : ℕ),
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ),
        matrixComplexMultisetDef_5 s τ (fun j => (a' α k j : ℝ) / M) (fun j => w j + (b' β k j : ℂ) / M) =
          exp (2 * Real.pi * I / M) ^ n * matrixComplexMultisetDef_6 s M τ w c := fun α β k => by
    obtain ⟨c, n, -, h⟩ := matrix_complex_exists_lem_7 hM (a' α k) (b' β k)
    exact ⟨c, n, h⟩
  choose q n hq using h_step_23599
  have hMr : (M : ℝ) = 2 * H := by exact_mod_cast hH
  have h_step_22929 : (M : ℂ) = 2 * H := by exact_mod_cast hH
  have h_step_5067 : (H : ℝ) ≠ 0 := by exact_mod_cast h_step_8519
  have h_step_3871 : (H : ℂ) ≠ 0 := by exact_mod_cast h_step_8519
  have hshift : ∀ α, sumDef_167 (fun i j => (a i j : ℝ) / M) α = fun k j => (a' α k j : ℝ) / M := by
    intro α
    funext k j
    have h := sum_eq_lem_491 k matrixDef_286 aux_eq_lem_2538 h_step_5067 hMr (fun m => (a m j : ℝ)) (aux_sym_6198 j)
      ((α j : ℕ) : ℝ) (by exact_mod_cast hsa j)
    simp only [sumDef_167]
    rw [h, ha']
    push_cast
    ring
  have h_step_21392 : ∀ (z : Fin 4 → Fin g → ℂ) β, complexSumDef_6 (fun i j => z i j + (b i j : ℂ) / M) β =
      fun k j => (∑ i, (matrixDef_286 k i : ℂ) * z i j) + (b' β k j : ℂ) / M := by
    intro z β
    funext k j
    have ht : ∀ k m, (matrixDef_286 k m : ℂ) = 1 / 2 - (aux_sym_5920 k m : ℂ) := fun k m => by
      rw [aux_eq_lem_2538]
      push_cast
      ring
    have h := sum_eq_lem_491 k (fun k m => (matrixDef_286 k m : ℂ)) ht h_step_3871 h_step_22929 (fun m => (b m j : ℂ)) (aux_sym_6682 j)
      ((β j : ℕ) : ℂ) (by exact_mod_cast aux_sym_8090 j)
    simp only [complexSumDef_6, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, h, hb']
    push_cast
    ring
  refine ⟨q, fun α β => exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * (((a 0 j : ℝ) / M : ℝ) : ℂ))) *
    ∏ k, exp (2 * Real.pi * I / M) ^ n α β k, fun α β => ?_, fun α β S τ z => ?_⟩
  · refine mul_mem ?_ (prod_mem fun k _ => exp_mem_lem M _)
    convert exp_mem_lem_18 hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j) using 2
    push_cast
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring
  have aux_sym_8200 : ∏ k, matrixComplexMultisetDef_5 (S k) τ (fun j => (a' α k j : ℝ) / M)
      (fun j => (∑ i, (matrixDef_286 k i : ℂ) * z i j) + (b' β k j : ℂ) / M) =
      (∏ k, exp (2 * Real.pi * I / M) ^ n α β k) *
        ∏ k, matrixComplexMultisetDef_6 (S k) M τ (fun j => ∑ i, (matrixDef_286 k i : ℂ) * z i j) (q α β k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hq α β k _ _ _
  rw [hshift, h_step_21392]
  simp only [matrixComplexMultisetDef, complexExpSumDef_2]
  rw [aux_sym_8200, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  ring

private theorem complex_sum_eq_lem_37 {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X] {M : ℕ}
    (l : ι → κ → ℂ) (q : ι → κ → X) (hl : ∀ α β, l α β ∈ subalgebraComplexExpDef M) :
    ∃ L : X → ℂ, (∀ x, L x ∈ subalgebraComplexExpDef M) ∧
      ∀ F : X → ℂ, ∑ α, ∑ β, l α β * F (q α β) = ∑ x, L x * F x := by
  refine ⟨fun x => ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2,
    fun x => sum_mem fun p _ => hl p.1 p.2, fun F => ?_⟩
  calc ∑ α, ∑ β, l α β * F (q α β) = ∑ p : ι × κ, l p.1 p.2 * F (q p.1 p.2) :=
        (Fintype.sum_prod_type' fun α β => l α β * F (q α β)).symm
    _ = ∑ x, ∑ p ∈ Finset.univ.filter (fun p : ι × κ => q p.1 p.2 = x), l p.1 p.2 * F (q p.1 p.2) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]

private theorem matrix_complex_eq_lem_25 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → aux_sym_10374 g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → aux_sym_10374 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, l α β ∈ subalgebraComplexExpDef M) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z w : Fin 4 → Fin g → ℂ,
        (∀ k, w k = fun j => ∑ i, (matrixDef_286 k i : ℂ) * z i j) →
        (2 : ℂ) ^ g * ∏ i, matrixComplexMultisetDef_6 0 M τ (z i) (e i) =
            ∑ α, ∑ β, l α β * ∏ k, matrixComplexMultisetDef_6 0 M τ (w k) (q α β k) ∧
        ∀ (i : Fin 4) (j : Fin g),
          (2 : ℂ) ^ g * ∏ m, matrixComplexMultisetDef_6 ((Pi.single i {j} : Fin 4 → Multiset (Fin g)) m) M τ (z m) (e m) =
            ∑ α, ∑ β, l α β * ∑ k, (matrixDef_286 i k : ℂ) *
              ∏ m, matrixComplexMultisetDef_6 ((Pi.single k {j} : Fin 4 → Multiset (Fin g)) m) M τ (w m) (q α β m) := by
  have aux_sym_398 : ∀ f : Fin 4 → ℕ, Even (∑ i, f i) → Even (∑ i, (f i : ℤ)) := fun f h => by
    have h' := (Int.even_coe_nat _).2 h
    push_cast at h'
    exact h'
  obtain ⟨q, l, hl, h⟩ := matrix_complex_mem_lem_2 hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
    (fun j => aux_sym_398 _ (he j).1) (fun j => aux_sym_398 _ (he j).2)
  have hP : ∀ (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin 4 → Fin g → ℂ),
      ∏ i, matrixComplexMultisetDef_6 (S i) M τ (z i) (e i) = matrixComplexMultisetDef S τ (fun i j => ((((e i).1 j : ℕ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((((e i).2 j : ℕ) : ℤ) : ℂ) / M) := fun S τ z => by
    simp only [matrixComplexMultisetDef, matrixComplexMultisetDef_6, Int.cast_natCast]
  refine ⟨q, l, hl, fun τ hτ z w hw => ⟨?_, fun i j => ?_⟩⟩
  · rw [show ∏ i, matrixComplexMultisetDef_6 0 M τ (z i) (e i) = matrixComplexMultisetDef 0 τ _ _ from hP 0 τ z, sum_eq_of_matrix_complex_lem_34 hτ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hw]
    linear_combination h α β 0 τ z
  · rw [hP, complex_sum_eq_of_matrix_lem_8 hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hw]
    linear_combination (matrixDef_286 i k : ℂ) * h α β (Pi.single k {j}) τ z

theorem matrix_complex_eq_lem_48 {M : ℕ} (hM : 0 < M) (c : aux_sym_10374 g M) :
    ∃ (c' : aux_sym_10374 g M) (n : ℕ), ∀ (S : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
        matrixComplexMultisetDef_6 S M τ (-z) c = (-1) ^ S.card * exp (2 * Real.pi * I / M) ^ n * matrixComplexMultisetDef_6 S M τ z c' := by
  obtain ⟨c', n, -, h⟩ := matrix_complex_exists_lem_7 hM (fun j => -((c.1 j : ℕ) : ℤ))
    (fun j => -((c.2 j : ℕ) : ℤ))
  refine ⟨c', n, fun S τ z => ?_⟩
  rw [mul_assoc, ← h, ← card_eq_of_matrix_complex_lem_2]
  unfold matrixComplexMultisetDef_6
  congr 1 <;> funext j <;> simp <;> ring

theorem matrix_complex_mem_lem {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : aux_sym_10374 g M}
    (h : auxDef_13923 a b c d) :
    ∃ l : aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M → ℂ,
      (∀ x, l x ∈ subalgebraComplexExpDef M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * matrixComplexMultisetDef_6 0 M τ 0 c * matrixComplexMultisetDef_6 0 M τ 0 d *
            (matrixComplexMultisetDef_6 0 M τ z b * matrixComplexMultisetDef_6 {j} M τ z a - matrixComplexMultisetDef_6 0 M τ z a * matrixComplexMultisetDef_6 {j} M τ z b) =
          ∑ x, l x * matrixComplexMultisetDef_6 0 M τ z x.1 * matrixComplexMultisetDef_6 0 M τ z x.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 *
            matrixComplexMultisetDef_6 {j} M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := matrix_complex_eq_lem_25 hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  obtain ⟨L₁, hL₁, h_step_47842⟩ := complex_sum_eq_lem_37 l (fun α β => (q α β 0, q α β 1, q α β 3, q α β 2)) hl
  obtain ⟨L₂, hL₂, h_step_36361⟩ := complex_sum_eq_lem_37 l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (matrixDef_286 k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [matrixDef_286, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M → ℂ,
      ∀ x, F x = matrixComplexMultisetDef_6 0 M τ z x.1 * matrixComplexMultisetDef_6 0 M τ z x.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 *
        matrixComplexMultisetDef_6 {j} M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ m, matrixComplexMultisetDef_6 ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) -
        (2 : ℂ) ^ g * ∏ m, matrixComplexMultisetDef_6 ((Pi.single 1 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * F (q α β 0, q α β 1, q α β 3, q α β 2) +
          l α β * F (q α β 0, q α β 1, q α β 2, q α β 3)) := by
        rw [h1 0 j, h1 1 j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, matrixDef_286, hF]
        ring
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination h_step_47842 F + h_step_36361 F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem matrix_complex_mem_lem_5 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {e b c d : aux_sym_10374 g M}
    (h : auxDef_13923 e b c d) :
    ∃ l : aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M → ℂ,
      (∀ x, l x ∈ subalgebraComplexExpDef M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ (g + 1) * matrixComplexMultisetDef_6 {j} M τ 0 e * matrixComplexMultisetDef_6 0 M τ ((2 : ℂ) • z) b *
            matrixComplexMultisetDef_6 0 M τ 0 c * matrixComplexMultisetDef_6 0 M τ 0 d =
          ∑ x, l x * matrixComplexMultisetDef_6 0 M τ z x.1 * matrixComplexMultisetDef_6 0 M τ z x.2.1 *
            (matrixComplexMultisetDef_6 0 M τ z x.2.2.2 * matrixComplexMultisetDef_6 {j} M τ z x.2.2.1 -
              matrixComplexMultisetDef_6 0 M τ z x.2.2.1 * matrixComplexMultisetDef_6 {j} M τ z x.2.2.2) := by
  obtain ⟨q, l, hl, hR⟩ := matrix_complex_eq_lem_25 hM h2 ![e, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose aux_sym_6833 nn hneg using fun x : aux_sym_10374 g M => matrix_complex_eq_lem_48 hM x
  have hm : ∀ α β, l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) ∈
      subalgebraComplexExpDef M := fun α β => mul_mem (hl α β)
    (mul_mem (exp_mem_lem M _) (exp_mem_lem M _))
  obtain ⟨L₁, hL₁, h_step_47842⟩ := complex_sum_eq_lem_37 _ (fun α β => (q α β 1, aux_sym_6833 (q α β 3), q α β 0, aux_sym_6833 (q α β 2))) hm
  obtain ⟨L₂, hL₂, h_step_36361⟩ := complex_sum_eq_lem_37 _ (fun α β => (q α β 0, aux_sym_6833 (q α β 2), q α β 1, aux_sym_6833 (q α β 3))) hm
  refine ⟨L₁ + L₂, fun x => add_mem (hL₁ x) (hL₂ x), fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, -z, -z] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (matrixDef_286 k m : ℂ) * (![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [matrixDef_286, Fin.sum_univ_four]
  have h1 := (hR τ hτ ![0, (2 : ℂ) • z, 0, 0] ![z, z, -z, -z] hw).2 0 j
  obtain ⟨F, hF⟩ : ∃ F : aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M → ℂ,
      ∀ x, F x = matrixComplexMultisetDef_6 0 M τ z x.1 * matrixComplexMultisetDef_6 0 M τ z x.2.1 *
        (matrixComplexMultisetDef_6 0 M τ z x.2.2.2 * matrixComplexMultisetDef_6 {j} M τ z x.2.2.1 -
          matrixComplexMultisetDef_6 0 M τ z x.2.2.1 * matrixComplexMultisetDef_6 {j} M τ z x.2.2.2) := ⟨_, fun _ => rfl⟩
  calc _ = 2 * ((2 : ℂ) ^ g * ∏ m, matrixComplexMultisetDef_6 ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![0, (2 : ℂ) • z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![e, b, c, d] m)) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 1, aux_sym_6833 (q α β 3), q α β 0, aux_sym_6833 (q α β 2)) +
          l α β * (exp (2 * Real.pi * I / M) ^ nn (q α β 2) * exp (2 * Real.pi * I / M) ^ nn (q α β 3)) *
            F (q α β 0, aux_sym_6833 (q α β 2), q α β 1, aux_sym_6833 (q α β 3))) := by
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, matrixDef_286, hF, hneg]
        ring
    _ = ∑ x, (L₁ + L₂) x * F x := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, add_mul]
        linear_combination h_step_47842 F + h_step_36361 F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

theorem sum_lem_256 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (c : aux_sym_10374 g M) :
    ∃ l : aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M → ℂ,
      (∀ x, l x ∈ subalgebraComplexExpDef M) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z : Fin g → ℂ,
        (2 : ℂ) ^ g * matrixComplexMultisetDef_6 0 M τ z c ^ 4 =
          ∑ x, l x * matrixComplexMultisetDef_6 0 M τ ((2 : ℂ) • z) x.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.1 *
            matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := matrix_complex_eq_lem_25 hM h2 (fun _ => c) fun j =>
    ⟨⟨(c.1 j : ℕ) + c.1 j, by simp only [Fin.sum_univ_four]; ring⟩,
      ⟨(c.2 j : ℕ) + c.2 j, by simp only [Fin.sum_univ_four]; ring⟩⟩
  obtain ⟨L, hL, h_step_51169⟩ := complex_sum_eq_lem_37 l (fun α β => (q α β 0, q α β 1, q α β 2, q α β 3)) hl
  refine ⟨L, hL, fun τ hτ z => ?_⟩
  have hw : ∀ k, (![(2 : ℂ) • z, 0, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (matrixDef_286 k m : ℂ) * (fun _ => z : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [matrixDef_286, Fin.sum_univ_four]
    ring
  have h0 := (hR τ hτ (fun _ => z) ![(2 : ℂ) • z, 0, 0, 0] hw).1
  obtain ⟨F, hF⟩ : ∃ F : aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M → ℂ,
      ∀ x, F x = matrixComplexMultisetDef_6 0 M τ ((2 : ℂ) • z) x.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.1 *
        matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ i : Fin 4, matrixComplexMultisetDef_6 0 M τ ((fun _ => z : Fin 4 → Fin g → ℂ) i)
          ((fun _ => c : Fin 4 → aux_sym_10374 g M) i) := by
        simp
    _ = ∑ α, ∑ β, l α β * F (q α β 0, q α β 1, q α β 2, q α β 3) := by
        rw [h0]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.prod_univ_four, hF]
    _ = ∑ x, L x * F x := h_step_51169 F
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [hF]
        ring

end aux_sym_5167.aux_sym_6953
