import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open Genus

private def IsSubmoduleEqZeroPred2 {k : Type} [Field k] {g : ℕ} (v : ℕ → Fin g → k) (j : ℕ) : Prop :=
  j = 0 ∨ (1 ≤ j ∧ v (j - 1) ∈ Submodule.span k (v '' Set.Iio (j - 1)))


private def matrixLinearDef_1164 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' _ _ := HahnSeries.map_mul (f := φ.toNonUnitalRingHom)
  map_zero' := by ext n; simp
  map_add' _ _ := by ext n; simp

private theorem matrix_linear_eq_lem_8042 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    matrixLinearDef_1164 φ y = y.map φ := rfl

private theorem matrix_linear_eq_lem_9370 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') :
    (matrixLinearDef_1164 φ).comp (algebraMap R R⸨X⸩) = (algebraMap R' R'⸨X⸩).comp φ := by
  ext a n
  simp only [RingHom.comp_apply, Genus.matrix_linear_le_lem_1900, matrix_linear_eq_lem_8042, HahnSeries.map_coeff,
    HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem mvpoly_poly_eq_lem_2114 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (X : Fin 3 → R⸨X⸩) (H : MvPolynomial (Fin 3) R) :
    matrixLinearDef_1164 φ (MvPolynomial.aeval X H) =
      MvPolynomial.aeval (fun i => matrixLinearDef_1164 φ (X i)) (MvPolynomial.map φ H) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂,
    matrix_linear_eq_lem_9370]

private theorem coeff_eq_lem_936 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (X : Fin 3 → R⸨X⸩) (hx : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → R) i)
    {y : R⸨X⸩} (hy : LinearRecurrenceNs X y) :
    LinearRecurrenceNs (fun i => matrixLinearDef_1164 φ (X i)) (matrixLinearDef_1164 φ y) := by
  obtain ⟨n, H, hH, h_eq_hyp_1518⟩ := hy ![1, 0, 0] (by simp [Fin.sum_univ_three, hx])
  obtain ⟨m, H', h_lt_hyp_1960, h_le_hyp_1300⟩ := hy ![0, 0, 1] (by simp [Fin.sum_univ_three, hx])
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_smul, zero_smul, zero_add, add_zero] at h_eq_hyp_1518 h_le_hyp_1300
  have e1 := congrArg (matrixLinearDef_1164 φ) h_eq_hyp_1518
  have e2 := congrArg (matrixLinearDef_1164 φ) h_le_hyp_1300
  rw [map_mul, map_pow, mvpoly_poly_eq_lem_2114] at e1 e2
  intro l hl
  have val_fld_1682 : l 1 = 0 := by simpa [Fin.sum_univ_three, matrix_linear_eq_lem_8042, hx] using hl
  refine ⟨n + m, ∑ k ∈ Finset.range (n + m + 1), MvPolynomial.C (l 0 ^ k * l 2 ^ (n + m - k) *
      ((n + m).choose k : R')) * (if n ≤ k then MvPolynomial.map φ H * MvPolynomial.X 0 ^ (k - n) *
        MvPolynomial.X 2 ^ (n + m - k) else MvPolynomial.map φ H' * MvPolynomial.X 0 ^ k *
          MvPolynomial.X 2 ^ (n + m - k - m)), ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.IsHomogeneous.C_mul ?_ _
    have hk' := Finset.mem_range.mp hk
    split_ifs with matrix_linear_eq_lem_14132
    · have h := ((hH.map φ).mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 3) (k - n))).mul
        (MvPolynomial.isHomogeneous_X_pow (2 : Fin 3) (n + m - k))
      rwa [show n + (k - n) + (n + m - k) = n + m by omega] at h
    · have h := ((h_lt_hyp_1960.map φ).mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 3) k)).mul
        (MvPolynomial.isHomogeneous_X_pow (2 : Fin 3) (n + m - k - m))
      rwa [show m + k + (n + m - k - m) = n + m by omega] at h
  · simp only [Fin.sum_univ_three, val_fld_1682, zero_smul, add_zero]
    rw [add_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with matrix_linear_eq_lem_14132
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le matrix_linear_eq_lem_14132
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_natCast,
        Genus.polynomial_rings_eq_lem_646, Nat.add_sub_cancel_left]
      linear_combination (algebraMap R' R'⸨X⸩ (l 0) ^ (n + t) * algebraMap R' R'⸨X⸩ (l 2) ^ (n + m - (n + t)) *
        ((n + m).choose (n + t) : R'⸨X⸩) * matrixLinearDef_1164 φ (X 0) ^ t *
          matrixLinearDef_1164 φ (X 2) ^ (n + m - (n + t))) * e1
    · obtain ⟨s, hs⟩ : ∃ s, n + m - k = m + s := ⟨n + m - k - m, by omega⟩
      rw [show n + m - k - m = s by omega, hs]
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_natCast,
        Genus.polynomial_rings_eq_lem_646]
      linear_combination (algebraMap R' R'⸨X⸩ (l 0) ^ k * algebraMap R' R'⸨X⸩ (l 2) ^ (m + s) *
        ((n + m).choose k : R'⸨X⸩) * matrixLinearDef_1164 φ (X 0) ^ k * matrixLinearDef_1164 φ (X 2) ^ s) * e2

private theorem matrix_linear_mem_of_coeff_lem_2 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (X : Fin 3 → R⸨X⸩) (hx : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → R) i)
    {y : R⸨X⸩} (hy : y ∈ lin_indep_eq_lem X) : y.map φ ∈ lin_indep_eq_lem fun i => (X i).map φ := by
  change matrixLinearDef_1164 φ y ∈ _
  unfold lin_indep_eq_lem at hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin (coeff_eq_lem_936 φ X hx hz)
  | algebraMap r =>
    rw [← RingHom.comp_apply, matrix_linear_eq_lem_9370, RingHom.comp_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb

private theorem matrix_linear_ne_zero_of_coeff_lem {k : Type} [Field k] {y : k⸨X⸩} {j : ℤ} (h1 : y.coeff j = 1)
    (h2 : ∀ n < j, y.coeff n = 0) : y ≠ 0 ∧ y.order = j ∧ y.leadingCoeff = 1 := by
  have hy0 : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
  have h_step_hyp_30152 : y.order = j := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)) ?_
    by_contra hlt
    push Not at hlt
    exact hy0 (HahnSeries.coeff_order_eq_zero.1 (h2 _ hlt))
  refine ⟨hy0, h_step_hyp_30152, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, h_step_hyp_30152, h1]

private theorem coeff_iff_lem_14 {k : Type} [Field k] {g : ℕ} (v : ℕ → Fin g → k)
    (A : Subalgebra k k⸨X⸩) (hA : ∀ c : ℕ →₀ k, (c.sum fun n a => a • v n) = 0 ↔
      ∃ y ∈ A, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) {j : ℕ} (hj : 1 ≤ j) :
    IsSubmoduleEqZeroPred2 v j ↔ ∃ y ∈ A, y.coeff (-(j : ℤ)) = 1 ∧ ∀ n < -(j : ℤ), y.coeff n = 0 := by
  classical
  have hj0 : j ≠ 0 := by omega
  simp only [IsSubmoduleEqZeroPred2, hj0, false_or, hj, true_and]
  constructor
  · intro h
    obtain ⟨l, hl, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 h
    have hl' : ∀ n, j - 1 ≤ n → l n = 0 := fun n hn =>
      (Finsupp.mem_supported' k l).1 hl n (by simpa using hn)
    have hsum : ((Finsupp.single (j - 1) (1 : k) - l).sum fun n a => a • v n) = 0 := by
      rw [← Finsupp.linearCombination_apply, map_sub, Finsupp.linearCombination_single, one_smul,
        hlc, sub_self]
    obtain ⟨y, hyA, hy⟩ := (hA _).1 hsum
    refine ⟨y, hyA, ?_, ?_⟩
    · have := hy (j - 1)
      rw [Nat.sub_add_cancel hj] at this
      rw [this, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, hl' _ le_rfl, sub_zero]
    · intro n hn
      have hm : n = -((((-n - 1).toNat + 1 : ℕ)) : ℤ) := by omega
      rw [hm, hy, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_of_ne (by omega),
        hl' _ (by omega), sub_zero]
  · rintro ⟨y, hyA, hy1, hy2⟩
    let c : ℕ →₀ k := Finsupp.onFinset (Finset.range j) (fun n => y.coeff (-(n + 1 : ℕ) : ℤ))
      (fun n hn => by
        rw [Finset.mem_range]
        by_contra hnj
        exact hn (hy2 _ (by omega)))
    have hc : (c.sum fun n a => a • v n) = 0 :=
      (hA c).2 ⟨y, hyA, fun n => by simp [c, Finsupp.onFinset_apply]⟩
    have hcj : c (j - 1) = 1 := by
      simp only [c, Finsupp.onFinset_apply]
      rw [Nat.sub_add_cancel hj, hy1]
    have hl : c - Finsupp.single (j - 1) 1 ∈ Finsupp.supported k k (Set.Iio (j - 1)) := by
      rw [Finsupp.mem_supported']
      intro n hn
      simp only [Set.mem_Iio, not_lt] at hn
      rw [Finsupp.coe_sub, Pi.sub_apply]
      rcases eq_or_lt_of_le hn with h | h
      · rw [← h, hcj, Finsupp.single_eq_same, sub_self]
      · rw [Finsupp.single_eq_of_ne (by omega), sub_zero]
        simp only [c, Finsupp.onFinset_apply]
        exact hy2 _ (by omega)
    have hmem : Finsupp.linearCombination k v (c - Finsupp.single (j - 1) 1) ∈
        Submodule.span k (v '' Set.Iio (j - 1)) :=
      (Finsupp.mem_span_image_iff_linearCombination k).2 ⟨_, hl, rfl⟩
    rw [map_sub, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_apply, hc,
      zero_sub] at hmem
    simpa using neg_mem hmem

private theorem matrix_linear_prop_of_coeff_lem_8 {k : Type} [Field k] {g : ℕ} (v : ℕ → Fin g → k) (A : Subalgebra k k⸨X⸩)
    (hA : ∀ c : ℕ →₀ k, (c.sum fun n a => a • v n) = 0 ↔
      ∃ y ∈ A, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) (i j : ℕ) :
    IsSubmoduleEqZeroPred2 v i → IsSubmoduleEqZeroPred2 v j → IsSubmoduleEqZeroPred2 v (i + j) := by
  intro hi hj
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simpa using hj
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simpa using hi
  rw [coeff_iff_lem_14 v A hA hi1] at hi
  rw [coeff_iff_lem_14 v A hA hj1] at hj
  rw [coeff_iff_lem_14 v A hA (by omega)]
  obtain ⟨y, hyA, hy1, hy2⟩ := hi
  obtain ⟨z, h_mem_hyp_1534, matrix_linear_eq_lem_13028, hz2⟩ := hj
  obtain ⟨-, hyo, artin_galois_eq_lem_3756⟩ := matrix_linear_ne_zero_of_coeff_lem hy1 hy2
  obtain ⟨-, h_coeff_ne_hyp, h_log_height_finrank_le_hyp⟩ := matrix_linear_ne_zero_of_coeff_lem matrix_linear_eq_lem_13028 hz2
  have hlc : y.leadingCoeff * z.leadingCoeff ≠ 0 := by rw [artin_galois_eq_lem_3756, h_log_height_finrank_le_hyp, one_mul]; exact one_ne_zero
  have h_step_hyp_30152 := HahnSeries.order_mul_of_ne_zero hlc
  refine ⟨y * z, A.mul_mem hyA h_mem_hyp_1534, ?_, ?_⟩
  · have := HahnSeries.coeff_mul_order_add_order y z
    rw [hyo, h_coeff_ne_hyp, artin_galois_eq_lem_3756, h_log_height_finrank_le_hyp, one_mul] at this
    rw [← this]
    congr 1
    push_cast
    ring
  · intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [h_step_hyp_30152, hyo, h_coeff_ne_hyp]
    push_cast at hn
    omega

private theorem submodule_card_le_lem_4 {k : Type} [Field k] {g : ℕ} (v : ℕ → Fin g → k)
    (core_arithmetic_eq_lem_15176 : Submodule.span k (Set.range v) = ⊤)
    (matrix_linear_le_lem_250 : ∀ i j, IsSubmoduleEqZeroPred2 v i → IsSubmoduleEqZeroPred2 v j → IsSubmoduleEqZeroPred2 v (i + j)) :
    ∃ S : Finset ℕ, S.card = g ∧ (∀ i ∈ S, 1 ≤ i ∧ i < 2 * g) ∧
      Submodule.span k (Set.range fun s : S => v (s.1 - 1)) = ⊤ := by
  classical
  have h0 : IsSubmoduleEqZeroPred2 v 0 := Or.inl rfl
  let P : ℕ → Finset ℕ := fun N => (Finset.range N).filter fun j => ¬ IsSubmoduleEqZeroPred2 v j
  have hpos : ∀ j, ¬ IsSubmoduleEqZeroPred2 v j → 1 ≤ j := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact absurd h0 hj
    · exact h
  have hind : ∀ N, LinearIndepOn k (fun j => v (j - 1)) (P N : Set ℕ) := by
    intro N
    induction N with
    | zero => simp [P, linearIndepOn_empty]
    | succ N ih =>
      by_cases hN : IsSubmoduleEqZeroPred2 v N
      · have : P (N + 1) = P N := by
          simp only [P, Finset.range_add_one, Finset.filter_insert, hN, not_true_eq_false, ite_false]
        rw [this]; exact ih
      · have : P (N + 1) = insert N (P N) := by
          simp only [P, Finset.range_add_one, Finset.filter_insert, hN, not_false_eq_true, ite_true]
        rw [this, Finset.coe_insert]
        have h_eq_zero_hyp_4 : N ∉ (P N : Set ℕ) := by simp [P]
        refine (linearIndepOn_insert h_eq_zero_hyp_4).2 ⟨ih, ?_⟩
        have h1 := hpos N hN
        have h_mem_hyp_2074 : Submodule.span k ((fun j => v (j - 1)) '' (P N : Set ℕ)) ≤
            Submodule.span k (v '' Set.Iio (N - 1)) := by
          apply Submodule.span_mono
          rintro _ ⟨j, hj, rfl⟩
          simp only [P, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
          exact ⟨j - 1, by have := hpos j hj.2; simp only [Set.mem_Iio]; omega, rfl⟩
        intro hmem
        apply hN
        exact Or.inr ⟨h1, h_mem_hyp_2074 hmem⟩
  have hcard : ∀ N, (P N).card ≤ g := by
    intro N
    have h := finrank_span_eq_card (hind N)
    have hle := Submodule.finrank_le
      (Submodule.span k (Set.range fun x : (P N : Set ℕ) => v (x.1 - 1)))
    rw [h, Module.finrank_fin_fun] at hle
    simpa using hle
  have hlt : ∀ j, ¬ IsSubmoduleEqZeroPred2 v j → j < 2 * g := by
    intro j hj
    let T := (Finset.range (j + 1)).filter (IsSubmoduleEqZeroPred2 v)
    have hT : T.card ≤ (P (j + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun i => j - i)
      · intro i hi
        simp only [T, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
        simp only [P, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨by omega, fun h => hj ?_⟩
        have := matrix_linear_le_lem_250 i (j - i) hi.2 h
        rwa [Nat.add_sub_cancel' (by omega)] at this
      · intro i hi i' hi' he
        simp only [T, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hi'
        simp only at he
        omega
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (j + 1))
      (p := IsSubmoduleEqZeroPred2 v)
    rw [Finset.card_range] at hsum
    have := hcard (j + 1)
    change T.card + (P (j + 1)).card = j + 1 at hsum
    omega
  have h_eq_hyp_7794 : Submodule.span k (Set.range fun s : P (2 * g) => v (s.1 - 1)) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← core_arithmetic_eq_lem_15176]
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun n => ?_)
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h : IsSubmoduleEqZeroPred2 v (n + 1)
      · rcases h with h | ⟨-, h⟩
        · omega
        · simp only [Nat.add_sub_cancel] at h
          refine Submodule.span_le.2 ?_ h
          rintro _ ⟨m, hm, rfl⟩
          exact ih m hm
      · have hmem : n + 1 ∈ P (2 * g) := by
          simp only [P, Finset.mem_filter, Finset.mem_range]
          exact ⟨hlt _ h, h⟩
        exact Submodule.subset_span ⟨⟨n + 1, hmem⟩, by simp⟩
  refine ⟨P (2 * g), ?_, ?_, h_eq_hyp_7794⟩
  · have hli : LinearIndependent k (fun s : P (2 * g) => v (s.1 - 1)) := hind (2 * g)
    have := finrank_span_eq_card hli
    rw [h_eq_hyp_7794, finrank_top, Module.finrank_fin_fun, Fintype.card_coe] at this
    exact this.symm
  · intro i hi
    simp only [P, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨hpos i hi.2, hi.1⟩

private theorem coeff_eq_lem_180 {R : Type} [CommRing R] (y : R⸨X⸩) :
    ∃ c : ℕ →₀ R, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n := by
  classical
  refine ⟨Finsupp.onFinset (Finset.range y.order.natAbs) (fun n => y.coeff (-(n + 1 : ℕ) : ℤ)) ?_,
    fun n => rfl⟩
  intro n hn
  rw [Finset.mem_range]
  by_contra h
  exact hn (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

open Matrix in
private theorem sum_exists_of_submodule_lem_6 {O : Type} [CommRing O] [IsLocalRing O] {g : ℕ} (w : Fin g → Fin g → O)
    (h : Submodule.span (ResidueField O) (Set.range fun p => residue O ∘ w p) = ⊤) :
    (∀ u : Fin g → O, ∃ a : Fin g → O, ∑ p, a p • w p = u) ∧
      ∀ (R' : Type) [CommRing R'] (φ : O →+* R') (a : Fin g → R'), ∑ p, a p • (φ ∘ w p) = 0 → a = 0 := by
  classical
  let M : Matrix (Fin g) (Fin g) O := Matrix.of fun r p => w p r
  have mvpoly_poly_coeff_eq_lem_106 : ∀ (R' : Type) [CommRing R'] (φ : O →+* R') (a : Fin g → R'),
      (M.map φ) *ᵥ a = ∑ p, a p • (φ ∘ w p) := by
    intro R' _ φ a
    ext r
    simp [M, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hunit : IsUnit M.det := by
    have hk : IsUnit (M.map (residue O)) := by
      rw [← Matrix.mulVec_surjective_iff_isUnit]
      intro u
      have hu : u ∈ Submodule.span (ResidueField O) (Set.range fun p => residue O ∘ w p) :=
        h ▸ Submodule.mem_top
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
      exact ⟨a, (mvpoly_poly_coeff_eq_lem_106 _ _ a).trans ha⟩
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hk
    exact (isUnit_map_iff (residue O) _).1 hk
  refine ⟨fun u => ⟨M⁻¹ *ᵥ u, ?_⟩, fun R' _ φ a ha => ?_⟩
  · have h1 := mvpoly_poly_coeff_eq_lem_106 O (RingHom.id O) (M⁻¹ *ᵥ u)
    have hM : M.map (RingHom.id O) = M := by ext; simp
    rw [hM, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] at h1
    simpa using h1.symm
  · have diff_det_eq_of_matrix_lem_6 : IsUnit (M.map φ).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hunit.map φ
    rw [← mvpoly_poly_coeff_eq_lem_106] at ha
    have h2 := congrArg (fun v => (M.map φ)⁻¹ *ᵥ v) ha
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6] using h2

theorem matrix_linear_eq_lem_13266 : IsCoreArithmeticEqPred532 := by
  classical
  intro _ cech δ O _ _ _ G X hX
  obtain ⟨θ, hθ⟩ := cech δ O G X hX
  have hx : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → O) i := by
    obtain ⟨ρ, hρ⟩ := hX.2.2.2.2.2
    exact fun i => (hρ.2.1 i).1
  have hk := hθ (ResidueField O) (residue O)
  obtain ⟨S, hcard, hrange, h_mem_hyp_2074⟩ := submodule_card_le_lem_4 (fun n => residue O ∘ θ n)
    (hk.2.2 (Field.toIsField _)) (matrix_linear_prop_of_coeff_lem_8 _ _ hk.1)
  let e : S ≃ Fin (genus δ) := S.equivFinOfCardEq hcard
  let w : Fin (genus δ) → Fin (genus δ) → O := fun p => θ ((e.symm p).1 - 1)
  have hrw : (Set.range fun p => residue O ∘ w p) = Set.range fun s : S => residue O ∘ θ (s.1 - 1) :=
    e.symm.surjective.range_comp (fun s : S => residue O ∘ θ (s.1 - 1))
  obtain ⟨hw, hind⟩ := sum_exists_of_submodule_lem_6 w (by rw [hrw]; exact h_mem_hyp_2074)
  have coreArithmeticDef_2274 : ∀ y : O⸨X⸩, y.map (RingHom.id O) = y := fun y => by ext; simp
  have hreg : (lin_indep_eq_lem fun i => (X i).map (RingHom.id O)) = lin_indep_eq_lem X := by simp only [coreArithmeticDef_2274]
  have hO := hθ O (RingHom.id O)
  rw [hreg] at hO
  choose a ha using fun j => hw (θ (j - 1))
  let c : ℕ → ℕ →₀ O := fun j =>
    Finsupp.single (j - 1) 1 - ∑ p, Finsupp.single ((e.symm p).1 - 1) (a j p)
  have hc : ∀ j, ((c j).sum fun n b => b • (RingHom.id O ∘ θ n)) = 0 := by
    intro j
    rw [← Finsupp.linearCombination_apply]
    simp only [c, map_sub, map_sum, Finsupp.linearCombination_single, RingHom.coe_id,
      Function.id_comp, one_smul]
    rw [← ha j, sub_eq_zero]
  choose y hyA hyc using fun j => (hO.1 (c j)).1 (hc j)
  let f : ℕ → O⸨X⸩ := fun j =>
    if j = 0 then 1 else if j ∈ S then 0 else y j - algebraMap O O⸨X⸩ ((y j).coeff 0)
  have hfA : ∀ j, f j ∈ lin_indep_eq_lem X := by
    intro j
    simp only [f]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
    · exact sub_mem (hyA j) (Subalgebra.algebraMap_mem _ _)
  have hcoeff : ∀ j i, j ∉ S → i ∉ S → (f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
    intro j i hj hi
    by_cases hj0 : j = 0
    · subst hj0
      simp [f, HahnSeries.coeff_one]
    by_cases matrix_linear_eq_zero_lem_1390 : i = 0
    · subst matrix_linear_eq_zero_lem_1390
      simp [f, hj0, hj, matrix_linear_le_lem_1900, Ne.symm hj0]
    have hi' : (-(i : ℤ)) = -((i - 1 + 1 : ℕ) : ℤ) := by omega
    have coeff_ne_zero_of_val_lem : (-(i : ℤ)) ≠ 0 := by omega
    simp only [f, hj0, hj, ite_false, HahnSeries.coeff_sub, matrix_linear_le_lem_1900,
      HahnSeries.coeff_single, coeff_ne_zero_of_val_lem, sub_zero]
    rw [hi', hyc j (i - 1)]
    simp only [c, Finsupp.coe_sub, Finsupp.coe_finsetSum, Pi.sub_apply, Finset.sum_apply,
      Finsupp.single_apply]
    rw [Finset.sum_eq_zero]
    · by_cases hij : i = j
      · simp [hij]
      · simp only [show ¬ (j - 1 = i - 1) by omega, ↓reduceIte]
        simp [hij]
    · intro p _
      have hp := (e.symm p).2
      have h1 := (hrange _ hp).1
      refine ite_eq_right_iff.2 fun h => absurd ?_ hi
      have : (e.symm p).1 = i := by omega
      exact this ▸ hp
  have h_step_hyp_54386 : ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'),
      ∀ z ∈ lin_indep_eq_lem (fun i => (X i).map φ), z ∈ Submodule.span R' (Set.range fun j => (f j).map φ) := by
    intro R' _ _ φ z hz
    have hR := hθ R' φ
    let N := z.order.natAbs
    have hN : ∀ i : ℕ, N < i → z.coeff (-(i : ℤ)) = 0 := fun i hi =>
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    let T := (Finset.range (N + 1)).filter (· ∉ S)
    let t := z - ∑ i ∈ T, z.coeff (-(i : ℤ)) • (f i).map φ
    have htA : t ∈ lin_indep_eq_lem (fun i => (X i).map φ) :=
      sub_mem hz (sum_mem fun i _ => core_arithmetic_mem_lem_1086 _ _ (matrix_linear_mem_of_coeff_lem_2 φ X hx (hfA i)))
    have ht : ∀ i, i ∉ S → t.coeff (-(i : ℤ)) = 0 := by
      intro i hi
      have h_abs_hyp_36 : ∀ i' ∈ T, (z.coeff (-(i' : ℤ)) • (f i').map φ).coeff (-(i : ℤ)) =
          if i' = i then z.coeff (-(i : ℤ)) else 0 := by
        intro i' hi'
        rw [HahnSeries.coeff_smul, HahnSeries.map_coeff,
          hcoeff i' i (Finset.mem_filter.1 hi').2 hi]
        by_cases h : i' = i
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [t, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_ite_eq']
      split_ifs with h_mem_hyp_4128
      · exact sub_self _
      · rw [sub_zero]
        apply hN
        by_contra hle
        exact h_mem_hyp_4128 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩)
    obtain ⟨c', hc'⟩ := coeff_eq_lem_180 t
    have hsupp : c'.support ⊆ S.image (· - 1) := by
      intro n hn
      rw [Finsupp.mem_support_iff] at hn
      rw [Finset.mem_image]
      by_contra coeff_ne_zero_of_val_lem
      apply hn
      rw [← hc' n]
      exact ht (n + 1) fun h => coeff_ne_zero_of_val_lem ⟨n + 1, h, by omega⟩
    have hsum : (c'.sum fun n b => b • (φ ∘ θ n)) = ∑ p, c' ((e.symm p).1 - 1) • (φ ∘ w p) := by
      rw [Finsupp.sum_of_support_subset c' hsupp (fun n b => b • (φ ∘ θ n)) (fun _ _ => zero_smul _ _),
        Finset.sum_image (fun x hx y hy hxy => by
          have := (hrange x hx).1; have := (hrange y hy).1; omega),
        ← Finset.sum_coe_sort S]
      exact (e.symm.sum_comp (fun s : S => c' (s.1 - 1) • (φ ∘ θ (s.1 - 1)))).symm
    have witt_subspace_eq_zero_lem_174 := hind R' φ _ (hsum ▸ (hR.1 c').2 ⟨t, htA, hc'⟩)
    have h_mem_hyp_1054 : ∀ s ∈ S, c' (s - 1) = 0 := by
      intro s hs
      have := congrFun witt_subspace_eq_zero_lem_174 (e ⟨s, hs⟩)
      simpa using this
    have matrix_linear_exists_lem_1318 : t = 0 := by
      refine hR.2.1 t htA fun n hn => ?_
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨n.natAbs, by omega⟩
      by_cases hi : i ∈ S
      · have h1 := (hrange i hi).1
        have : (-(i : ℤ)) = -((i - 1 + 1 : ℕ) : ℤ) := by omega
        rw [this, hc', h_mem_hyp_1054 i hi]
      · exact ht i hi
    have hz' : z = ∑ i ∈ T, z.coeff (-(i : ℤ)) • (f i).map φ := sub_eq_zero.1 matrix_linear_exists_lem_1318
    rw [hz']
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨⟨S, f⟩, ⟨hcard, hrange, by simp [f], fun j hj => ?_, fun j hj i hi => hcoeff j i hj hi, fun i j => ?_⟩, fun R' _ _ φ => ?_⟩
  · have := (hrange j hj).1
    simp [f, hj, show j ≠ 0 by omega]
  · have := h_step_hyp_54386 O (RingHom.id O) (f i * f j) (by rw [hreg]; exact mul_mem (hfA i) (hfA j))
    simpa only [coreArithmeticDef_2274] using this
  · show Algebra.adjoin R' (Set.range fun j => (f j).map φ) = _
    exact le_antisymm (Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact matrix_linear_mem_of_coeff_lem_2 φ X hx (hfA j)))
      (fun z hz => Submodule.span_induction (fun x hx => Algebra.subset_adjoin hx) (zero_mem _)
        (fun x y _ _ hx hy => add_mem hx hy) (fun b x _ hx => core_arithmetic_mem_lem_1086 _ b hx) (h_step_hyp_54386 R' φ z hz))

end Arithmetic2.MilnorWood.PolynomialRingsNs482
