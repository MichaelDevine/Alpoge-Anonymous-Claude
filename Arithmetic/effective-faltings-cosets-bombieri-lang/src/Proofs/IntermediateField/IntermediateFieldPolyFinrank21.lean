module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open IntermediateField Polynomial Module

section AuxNs2341
variable {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A] [CharZero F] [CharZero A]

noncomputable def polyAlgHomSumDef {n : ℕ} (g : Fin n → A) (φ ψ : adjoin F (Set.range g) →ₐ[F] A) : A[X] :=
  ∑ k : Fin n, C (φ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ -
    ψ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩) * X ^ (k : ℕ)

noncomputable def intermediateFieldSumDef {n : ℕ} (g : Fin n → A) (j : ℕ) : adjoin F (Set.range g) :=
  ⟨∑ k : Fin n, (j : A) ^ (k : ℕ) * g k, sum_mem fun k _ =>
    mul_mem (pow_mem (IntermediateField.natCast_mem _ j) _) (subset_adjoin F _ (Set.mem_range_self k))⟩

theorem poly_le_of_alg_hom_lem_2 {n : ℕ} (g : Fin n → A) (φ ψ : adjoin F (Set.range g) →ₐ[F] A) :
    (polyAlgHomSumDef g φ ψ).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans k.2.le

theorem ne_zero_of_alg_hom_lem_12 {n : ℕ} (g : Fin n → A) {φ ψ : adjoin F (Set.range g) →ₐ[F] A} (h : φ ≠ ψ) :
    polyAlgHomSumDef g φ ψ ≠ 0 := by
  intro hP
  apply h
  apply adjoin_algHom_ext
  rintro x ⟨k, rfl⟩
  have hc : (polyAlgHomSumDef g φ ψ).coeff k = φ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ -
      ψ ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ := by
    simp only [polyAlgHomSumDef, finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [hP, coeff_zero] at hc
  exact sub_eq_zero.mp hc.symm

theorem eval_eq_of_alg_hom_lem_2 {n : ℕ} (g : Fin n → A) (φ ψ : adjoin F (Set.range g) →ₐ[F] A) (j : ℕ) :
    (polyAlgHomSumDef g φ ψ).eval (j : A) = φ (intermediateFieldSumDef g j) - ψ (intermediateFieldSumDef g j) := by
  have hs : intermediateFieldSumDef (F := F) g j = ∑ k : Fin n, (j : adjoin F (Set.range g)) ^ (k : ℕ) *
      ⟨g k, subset_adjoin F _ (Set.mem_range_self k)⟩ := by
    apply Subtype.ext
    simp [intermediateFieldSumDef]
  rw [hs, map_sum, map_sum, ← Finset.sum_sub_distrib, polyAlgHomSumDef, eval_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, map_natCast]
  ring

theorem finrank_sum_le_lem_3 {n : ℕ} (g : Fin n → A) [FiniteDimensional F (adjoin F (Set.range g))] :
    ∃ j : ℕ, j ≤ finrank F (adjoin F (Set.range g)) ^ 2 * n ∧
      F⟮∑ k : Fin n, (j : A) ^ (k : ℕ) * g k⟯ = adjoin F (Set.range g) := by
  classical
  set E := adjoin F (Set.range g) with hE
  haveI : Fintype (E →ₐ[F] A) := Fintype.ofFinite _
  set m := finrank F E
  set aux_sym_1882 := (Finset.univ : Finset ((E →ₐ[F] A) × (E →ₐ[F] A))).filter fun p => p.1 ≠ p.2
  set Q := ∏ p ∈ aux_sym_1882, polyAlgHomSumDef g p.1 p.2
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => ne_zero_of_alg_hom_lem_12 g (Finset.mem_filter.mp hp).2
  have hcard : aux_sym_1882.card ≤ m ^ 2 := by
    calc aux_sym_1882.card ≤ (Finset.univ : Finset ((E →ₐ[F] A) × (E →ₐ[F] A))).card := Finset.card_filter_le _ _
      _ = Nat.card (E →ₐ[F] A) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_eq_nat_card, sq]
      _ ≤ m ^ 2 := Nat.pow_le_pow_left (card_algHom_le_finrank ..) 2
  have aux_sym_8921 : Q.natDegree ≤ m ^ 2 * n := by
    calc Q.natDegree ≤ ∑ p ∈ aux_sym_1882, (polyAlgHomSumDef g p.1 p.2).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _p ∈ aux_sym_1882, n := Finset.sum_le_sum fun p _ => poly_le_of_alg_hom_lem_2 g _ _
      _ = aux_sym_1882.card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ 2 * n := Nat.mul_le_mul_right _ hcard
  obtain ⟨j, hj⟩ : ∃ j : Fin (m ^ 2 * n + 1), Q.eval ((j : ℕ) : A) ≠ 0 := by
    by_contra! h
    exact hQ (eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
      (f := fun j : Fin (m ^ 2 * n + 1) => ((j : ℕ) : A))
      (fun a b hab => Fin.ext (Nat.cast_injective hab)) h (by rw [Fintype.card_fin]; omega))
  refine ⟨j, Nat.lt_succ_iff.mp j.2, ?_⟩
  have hinj : Function.Injective fun φ : E →ₐ[F] A => φ (intermediateFieldSumDef g j) := by
    intro φ ψ h
    by_contra aux_sym_8036
    have hp : (φ, ψ) ∈ aux_sym_1882 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, aux_sym_8036⟩
    have h_step_10306 := Finset.prod_ne_zero_iff.mp (by rwa [eval_prod] at hj) (φ, ψ) hp
    rw [eval_eq_of_alg_hom_lem_2] at h_step_10306
    exact h_step_10306 (sub_eq_zero.mpr h)
  have htop := (Field.primitive_element_iff_algHom_eq_of_eval' F A (fun _ => IsAlgClosed.splits _)
    (intermediateFieldSumDef g j)).mpr hinj
  have hl := congr_arg lift htop
  rw [lift_adjoin_simple, lift_top] at hl
  exact hl

end AuxNs2341

def auxDef_9888 (b : ℕ) : ℕ := 2 * b + (b ^ 3 + 1) * b

theorem aux_lem_21221 {X a b s : ℕ} {y : auxDef_9537 s} (hX : 2 ≤ X) (hab : a ≤ b) (h : AuxNs211 X a y) :
    AuxNs211 X b y := by
  intro χ r hr hχ
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  exact (h χ r hr hχ).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) hr) hab)

theorem aux_le_lem_3101 {t : ℝ} (ht : 2 ≤ t) (c : ℕ) : (c : ℝ) ≤ t ^ c :=
  calc (c : ℝ) ≤ 2 ^ c := by exact_mod_cast (Nat.lt_two_pow_self).le
    _ ≤ t ^ c := pow_le_pow_left₀ (by norm_num) ht c

theorem sum_lem_210 {X b s n j : ℕ} (g : Fin n → auxDef_9537 s) (hX : 2 ≤ X) (hn : n ≤ b) (hj : j ≤ b ^ 3)
    (hg : ∀ k, AuxNs211 X b (g k)) :
    AuxNs211 X (auxDef_9888 b) (∑ k : Fin n, (j : auxDef_9537 s) ^ (k : ℕ) * g k) := by
  intro χ r hr hχ
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have ht : (2 : ℝ) ≤ X * r := by nlinarith
  set t : ℝ := X * r
  have h_step_12338 : ∀ k : Fin n, ‖χ ((j : auxDef_9537 s) ^ (k : ℕ) * g k)‖ ≤ ((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b := by
    intro k
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul ?_ (hg k χ r hr hχ) (norm_nonneg _) (by positivity)
    have h1 : j ^ (k : ℕ) ≤ (b ^ 3 + 1) ^ b :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast h1
  have hc := aux_le_lem_3101 ht (b ^ 3 + 1)
  have hb := aux_le_lem_3101 ht b
  calc ‖χ (∑ k : Fin n, (j : auxDef_9537 s) ^ (k : ℕ) * g k)‖
      = ‖∑ k : Fin n, χ ((j : auxDef_9537 s) ^ (k : ℕ) * g k)‖ := by rw [map_sum]
    _ ≤ ∑ k : Fin n, ‖χ ((j : auxDef_9537 s) ^ (k : ℕ) * g k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, ((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b := Finset.sum_le_sum fun k _ => h_step_12338 k
    _ = n * (((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ b * (((b ^ 3 + 1 : ℕ) : ℝ) ^ b * t ^ b) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ ≤ t ^ b * ((t ^ (b ^ 3 + 1)) ^ b * t ^ b) := by
      refine mul_le_mul hb (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hc b
    _ = t ^ auxDef_9888 b := by
      rw [auxDef_9888, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring

theorem aux_lem_18119 (G : ℕ → ℕ) (hG : ∀ b, auxDef_9888 b ≤ G b) : polyFinrankDef_2 G := by
  intro X b s n g hX hn hg aux_sym_8921
  haveI : FiniteDimensional (localizationDef_13 s) (adjoin (localizationDef_13 s) (Set.range fun k => (g k : auxDef_5737 s))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨j, hj, hadj⟩ := finrank_sum_le_lem_3 (F := localizationDef_13 s) (fun k => (g k : auxDef_5737 s))
  have h_step_13812 : j ≤ b ^ 3 := hj.trans (by
    calc finrank (localizationDef_13 s) (adjoin (localizationDef_13 s) (Set.range fun k => (g k : auxDef_5737 s))) ^ 2 * n
        ≤ b ^ 2 * b := Nat.mul_le_mul (Nat.pow_le_pow_left aux_sym_8921 2) hn
      _ = b ^ 3 := by ring)
  set Θ : auxDef_9537 s := ∑ k : Fin n, (j : auxDef_9537 s) ^ (k : ℕ) * g k with h_step_3570
  have hΘ : (Θ : auxDef_5737 s) = ∑ k : Fin n, (j : auxDef_5737 s) ^ (k : ℕ) * (g k : auxDef_5737 s) := by
    simp [h_step_3570]
  refine ⟨Θ, aux_lem_21221 hX (hG b) (sum_lem_210 g hX hn h_step_13812 hg), ?_, fun k => ?_⟩
  · have hint : IsIntegral (mvpolyDef_89 s) (Θ : auxDef_5737 s) := Θ.2
    have h1 : minpoly (mvpolyDef_89 s) Θ = minpoly (mvpolyDef_89 s) (Θ : auxDef_5737 s) :=
      (minpoly.algebraMap_eq Subtype.val_injective Θ).symm
    have h2 := minpoly.isIntegrallyClosed_eq_field_fractions' (localizationDef_13 s) hint
    have h3 : (minpoly (localizationDef_13 s) (Θ : auxDef_5737 s)).natDegree =
        finrank (localizationDef_13 s) (localizationDef_13 s)⟮(Θ : auxDef_5737 s)⟯ :=
      (adjoin.finrank (Algebra.IsIntegral.isIntegral _)).symm
    rw [h1, ← natDegree_map_eq_of_injective (IsFractionRing.injective (mvpolyDef_89 s) (localizationDef_13 s)), ← h2, h3,
      hΘ, hadj]
    exact aux_sym_8921
  · rw [hΘ, hadj]
    exact subset_adjoin _ _ ⟨k, rfl⟩

theorem aux_lem_14063 : AuxNs6582 polyFinrankDef_2 :=
  ⟨auxDef_9888, fun G _ hG => aux_lem_18119 G hG⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
