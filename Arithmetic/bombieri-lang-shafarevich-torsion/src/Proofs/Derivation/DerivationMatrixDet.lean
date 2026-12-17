module
public import Proofs.Measure.MeasureDerivationMatrixEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open Matrix Complex aux_sym_5167.aux_sym_6953 aux_sym_5167.AuxStruct51

variable {g : ℕ}

abbrev auxDef_9467 (g M : ℕ) : Type :=
  aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M

abbrev auxDef_3868 (g : ℕ) : Type := Fin 2 × (Fin g → Fin 2) × (Fin g → Fin 2)

private theorem exp_eq_lem_30 {M : ℕ} (hM : 0 < M) (m : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * m / M) = exp (2 * Real.pi * I / M) ^ n := by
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
  refine ⟨(m % M).toNat, ?_⟩
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]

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

private theorem matrix_complex_eq_lem_7 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → aux_sym_10374 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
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
  · obtain ⟨m, hm⟩ := exp_eq_lem_30 hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j)
    refine ⟨m + ∑ k, n α β k, ?_⟩
    dsimp only
    rw [pow_add, ← hm, Finset.prod_pow_eq_pow_sum]
    congr 2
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

private theorem matrix_complex_eq_lem_43 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → aux_sym_10374 g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → aux_sym_10374 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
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
  obtain ⟨q, l, hl, h⟩ := matrix_complex_eq_lem_7 hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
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

private theorem matrix_complex_exists_lem {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : aux_sym_10374 g M}
    (h : auxDef_13923 a b c d) :
    ∃ (q : auxDef_3868 g → auxDef_9467 g M) (n : auxDef_3868 g → ℕ), ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * matrixComplexMultisetDef_6 0 M τ 0 c * matrixComplexMultisetDef_6 0 M τ 0 d *
            (matrixComplexMultisetDef_6 0 M τ z b * matrixComplexMultisetDef_6 {j} M τ z a - matrixComplexMultisetDef_6 0 M τ z a * matrixComplexMultisetDef_6 {j} M τ z b) =
          ∑ p, exp (2 * Real.pi * I / M) ^ n p * matrixComplexMultisetDef_6 0 M τ z (q p).1 * matrixComplexMultisetDef_6 0 M τ z (q p).2.1 *
            matrixComplexMultisetDef_6 0 M τ 0 (q p).2.2.1 * matrixComplexMultisetDef_6 {j} M τ 0 (q p).2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := matrix_complex_eq_lem_43 hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose n hn using hl
  refine ⟨fun p => if p.1 = 0 then (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 3, q p.2.1 p.2.2 2)
    else (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 2, q p.2.1 p.2.2 3), fun p => n p.2.1 p.2.2,
    fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (matrixDef_286 k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [matrixDef_286, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : auxDef_9467 g M → ℂ,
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
    _ = _ := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [hF, hn]
        simp
        ring

private theorem alg_hom_eq_lem_401 (F : aux_sym_765 g) :
    algHomComplexDef_19 g F = algebraMap (auxDef_10433 g) (auxDef_9557 g) (algHomComplexDef_21 g F) := rfl

private theorem alg_hom_lem_76 (M : ℕ) (j : Fin g) (a : aux_sym_10374 g M) :
    derivationComplexDef_9 j (algebraMap (auxDef_10433 g) (auxDef_9557 g) (auxDef_6720 M a)) =
      algebraMap (auxDef_10433 g) (auxDef_9557 g) (auxDef_2393 g * complexMultisetDef {j} M 1 a) := by
  rw [alg_hom_lem_183, auxDef_6720, Derivation.leibniz,
    aux_eq_zero_lem_1531, eq_of_multiset_lem_8, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private theorem aux_eq_lem_5727 {f f' : auxDef_10433 g} (h : ∀ x, AuxNs6910.aux_sym_42 x f = AuxNs6910.aux_sym_42 x f') :
    f = f' := Subtype.ext (funext h)

private theorem of_complex_multiset_lem (x : complexDef_120 g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : aux_sym_10374 g M) : AuxNs6910.aux_sym_42 x (complexMultisetDef s M r c) =
      matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem aux_eq_lem_14716 (x : complexDef_120 g) : AuxNs6910.aux_sym_42 x (auxDef_2393 g) = x.1 (.inr none) := rfl

private theorem aux_eq_lem_873 (x : complexDef_120 g) :
    AuxNs6910.aux_sym_42 x (algHomComplexDef_21 g (auxDef_13853 g)) = x.1 (.inl none) := rfl

private theorem of_multiset_lem (x : complexDef_120 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : aux_sym_10374 g M) : AuxNs6910.aux_sym_42 x (algHomComplexDef_21 g (multisetDef_2 s M c)) =
      matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => x.1 (.inl t)) 0 c := rfl

theorem alg_hom_complex_of_matrix_lem_3 {ι : Type} [Fintype ι] {M : ℕ} {a b c d : aux_sym_10374 g M} (q : ι → auxDef_9467 g M) (l : ι → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * matrixComplexMultisetDef_6 0 M τ 0 c * matrixComplexMultisetDef_6 0 M τ 0 d *
          (matrixComplexMultisetDef_6 0 M τ z b * matrixComplexMultisetDef_6 {j} M τ z a - matrixComplexMultisetDef_6 0 M τ z a * matrixComplexMultisetDef_6 {j} M τ z b) =
        ∑ x : ι, l x * matrixComplexMultisetDef_6 0 M τ z (q x).1 * matrixComplexMultisetDef_6 0 M τ z (q x).2.1 *
          matrixComplexMultisetDef_6 0 M τ 0 (q x).2.2.1 * matrixComplexMultisetDef_6 {j} M τ 0 (q x).2.2.2) (j : Fin g) :
    (2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M c) * algHomComplexDef_19 g (aux_sym_3115 M d) *
        (algHomDef_256 M b * derivationComplexDef_9 j (algHomDef_256 M a) -
          algHomDef_256 M a * derivationComplexDef_9 j (algHomDef_256 M b)) =
      ∑ x : ι, algebraMap ℂ (auxDef_9557 g) (l x) * algHomDef_256 M (q x).1 * algHomDef_256 M (q x).2.1 *
        algHomComplexDef_19 g (aux_sym_3115 M (q x).2.2.1) * auxDef_640 M (q x).2.2.2 j := by
  have hA :
      (2 : auxDef_10433 g) ^ g * algHomComplexDef_21 g (aux_sym_3115 M c) * algHomComplexDef_21 g (aux_sym_3115 M d) *
          (auxDef_6720 M b * (auxDef_2393 g * complexMultisetDef {j} M 1 a) -
            auxDef_6720 M a * (auxDef_2393 g * complexMultisetDef {j} M 1 b)) =
        ∑ x : ι, algebraMap ℂ (auxDef_10433 g) (l x) * auxDef_6720 M (q x).1 * auxDef_6720 M (q x).2.1 *
          algHomComplexDef_21 g (aux_sym_3115 M (q x).2.2.1) * algHomComplexDef_21 g (auxDef_13853 g * multisetDef_2 {j} M (q x).2.2.2) := by
    refine aux_eq_lem_5727 fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      auxDef_6720, aux_sym_3115, of_complex_multiset_lem, aux_eq_lem_14716, aux_eq_lem_873,
      of_multiset_lem, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (auxDef_10433 g) (auxDef_9557 g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (auxDef_10433 g) (auxDef_9557 g)] at h
  simp only [algHomDef_256, alg_hom_lem_76, auxDef_640, alg_hom_eq_lem_401, map_mul]
  linear_combination h

theorem alg_hom_complex_exists_lem_2 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : aux_sym_10374 g M}
    (h : auxDef_13923 a b c d) :
    ∃ (q : auxDef_3868 g → auxDef_9467 g M) (n : auxDef_3868 g → ℕ), ∀ j : Fin g,
      (2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M c) * algHomComplexDef_19 g (aux_sym_3115 M d) *
          (algHomDef_256 M b * derivationComplexDef_9 j (algHomDef_256 M a) -
            algHomDef_256 M a * derivationComplexDef_9 j (algHomDef_256 M b)) =
        ∑ p, algebraMap ℂ (auxDef_9557 g) (exp (2 * Real.pi * I / M) ^ n p) * algHomDef_256 M (q p).1 *
          algHomDef_256 M (q p).2.1 * algHomComplexDef_19 g (aux_sym_3115 M (q p).2.2.1) * auxDef_640 M (q p).2.2.2 j := by
  obtain ⟨q, n, hrel⟩ := matrix_complex_exists_lem hM h2 h
  exact ⟨q, n, alg_hom_complex_of_matrix_lem_3 q _ hrel⟩

theorem matrix_det_eq_lem_34 {M : ℕ} (c : ℕ) (E : Fin g → aux_sym_10374 g M) :
    auxDef_5615 g c * (Matrix.of fun i j => auxDef_640 M (E i) j).det = c * algHomComplexDef_19 g (matrixDetDef_33 M E) := by
  symm
  have hm : (Matrix.of fun i j => auxDef_640 M (E i) j) =
      (algHomComplexDef_19 g).mapMatrix (auxDef_13853 g • Matrix.of fun i j => multisetDef_2 {j} M (E i)) := by
    ext i j
    rfl
  rw [auxDef_5615, matrixDetDef_33, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc, ← map_mul]
  congr 2
  ring

end aux_sym_5167.aux_sym_6953.AuxNs5683
