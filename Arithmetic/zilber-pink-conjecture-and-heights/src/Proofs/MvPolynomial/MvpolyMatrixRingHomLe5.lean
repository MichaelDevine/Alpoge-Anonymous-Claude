import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero5
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
import Proofs.Polynomial.PolyRingHomComplex2
import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehlerLe
import Proofs.General.AuxLeLemmas198
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_4729.aux_sym_8837
open MvPolynomial Matrix AuxNs4961 K K.AuxNs6209
open AuxNs924 (aux_sym_8505 aux_lem_17504 aux_sym_738 sum_mem_of_card_lem_2 prod_lem_103 aux_lem_24486 aux_sym_2248 prod_mem_lem_28 card_le_of_mvpoly_lem_16)
open scoped Classical
variable {σ κ : Type} [Fintype σ] [Fintype κ] {R j k : ℕ}

theorem aux_sym_2443 (b : aux_sym_6058 R) (h : k ≤ 16384 := by omega) : AuxNs924.aux_sym_9569^[k] (A j R) ≤ A (j + 1) R := (AuxNs924.aux_le_lem_5047 (aux_sym_7269 b) h).trans_eq aux_eq_lem_3028.symm
omit [Fintype σ] in
theorem iff_of_mvpoly_lem_28 (b : aux_sym_6058 R) {P : MvPolynomial σ ℤ} : aux_sym_1601 R P ↔ AuxNs30 R P := and_congr_right' (forall_congr' fun m =>
  ⟨fun h => aux_lem_17504 (K := ℤ) h (le_trans (by norm_num) b), fun h =>
    ((aux_sym_1298 R _ (aux_sym_2284 (Int.castRingHom ℂ) h)).2.2.2.2.2.2 (P.coeff m) (Rat.cast_intCast _).symm).2⟩)
theorem aux_sym_4293 (b : aux_sym_6058 R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, aux_sym_1601 R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (aux_sym_2745 b (a := 1) (by norm_num))
  exact aux_sym_9569 b (.trans (by omega) (ad b o (aux_sym_151 le_rfl))) (aux_sym_9569 b o (aux_sym_151 n))
omit [Fintype σ] in
theorem aux_sym_378 (aux_sym_7392 : auxDef_961) (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R) {v : κ → MvPolynomial σ ℚ} (h : ∀ t m, aux_sym_1701 R ((v t).coeff m)) {x : κ → ℚ}
    (e : ∑ t, x t • v t = 0) {t₀ : κ} (z : x t₀ ≠ 0) : ∃ y : κ → ℤ, (∀ t, |y t| ≤ A 1 R) ∧ y t₀ < 0 ∧ ∑ t, (y t : ℚ) • v t = 0 := by
  have i : ∀ x : κ → ℚ, (∀ l ∈ Set.range fun m t => ((v t).coeff m : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ ∑ t, x t • v t = 0 := fun x => by
    rw [Set.forall_mem_range, MvPolynomial.ext_iff]
    refine forall_congr' fun m => ?_
    simp only [dotProduct, coeff_sum, coeff_smul, smul_eq_mul, show (0 : MvPolynomial σ ℚ).coeff m = 0 from rfl, mul_comm (x _)]
    norm_cast
  obtain ⟨y, ⟨aux_sym_2778, y2⟩, h_step_28263⟩ := (aux_sym_7392 κ R _ b n (by rintro _ ⟨m, rfl⟩ j; exact aux_sym_2284 (Rat.castHom ℂ) (h j.1 m))).2 (X t₀)
    ((totalDegree_X t₀).trans_le (le_trans (by norm_num) b)) ⟨x, (i x).2 e, by simpa using z⟩
  obtain ⟨y, rfl⟩ : ∃ w : κ → ℤ, y = fun t => (w t : ℚ) := ⟨_, funext fun t => (Rat.coe_int_num_of_den_eq_one (y2 t).1).symm⟩
  replace y2 : ∀ t, |y t| ≤ A 1 R := fun t => by exact_mod_cast (show |(y t : ℚ)| ≤ A 1 R from (y2 t).2)
  obtain c | c := lt_or_gt_of_ne (show y t₀ ≠ 0 by simpa using h_step_28263)
  exacts [⟨y, y2, c, (i _).1 aux_sym_2778⟩, ⟨-y, by simpa using y2, neg_neg_of_pos c, by simpa using (i _).1 aux_sym_2778⟩]
theorem mvpoly_sum_le_of_complex_lem_2 (aux_sym_7392 : auxDef_961) (B : aux_sym_6058 R) (n : Fintype.card σ ≤ R) (n' : Fintype.card κ ≤ R) {f : κ → MvPolynomial σ ℤ} {b : MvPolynomial σ ℤ}
    (h : ∀ i, aux_sym_1601 R (f i)) (h' : aux_sym_1601 R b) (v : ∀ x : σ → ℂ, (∀ i, aeval x (f i) = 0) → aeval x b = 0) : ∃ N e : ℕ, 0 < N ∧ N ≤ A 8 R ∧ e ≤ A 8 R ∧
      ∃ c : κ → MvPolynomial σ ℤ, (∀ i, aux_sym_1601 (A 8 R) (c i)) ∧ N * b ^ e = ∑ i, c i * f i := by
  have o : ∀ {j}, 1 ≤ A j R := aux_sym_2745 B (by norm_num)
  let q : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := map (algebraMap ℤ ℚ)
  have aux_sym_2212 : Function.Injective q := map_injective _ Int.cast_injective
  have qs : ∀ P, aux_sym_1601 R P → AuxNs30 R (q P) := fun P s => ⟨(Finset.sup_mono (support_map_subset _ _)).trans s.1, fun m =>
    (congrArg (aux_sym_1701 R) (coeff_map (algebraMap ℤ ℚ) P m)).mpr (aux_sym_2284 (algebraMap ℤ ℚ) (((iff_of_mvpoly_lem_28 B).1 s).2 m))⟩
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨1, 1, one_pos, o, o, 0, fun _ => ⟨by simp, by simp⟩, by simp⟩
  have r : R + 1 ≤ A 1 R := ad B (j := 0) le_rfl o
  obtain ⟨c, c1, c2⟩ := mvpoly_sum_le_of_matrix_lem (k := A 2 R) (f := fun i => q (f i)) n ((map_ne_zero_iff q aux_sym_2212).2 z) (fun i => (qs _ (h i)).1) (qs b h').1
    (fun x m => (aeval_map_algebraMap ℚ x b).trans (v x fun i => (aeval_map_algebraMap ℚ x _).symm.trans (m i))) fun M d x s =>
      ((aux_sym_9913.mvpoly_submodule_eq_zero_of_matrix_lem_2 (M := M) (b := A 2 R) (aux_sym_2745 B (j := 1) (by norm_num)) (Fintype.card_option.trans_le ((Nat.succ_le_succ n).trans r))
        (aux_sym_9913.of_matrix_card_lem_2 (Fintype.card_unit.trans_le o) _) (fun i j => (d i j).trans r) ((ack_mono_left _ (by norm_num : 5 ≤ 6)).trans_eq aux_eq_lem_3028.symm)).2 x 0
          fun i => by rw [s]; simp).imp fun y a => ⟨a.1, fun j => (a.2 j).trans_eq (mul_one _)⟩
  have u : R * A 2 R ≤ A 3 R := aux_sym_255 B (aux_sym_151 le_rfl) le_rfl
  replace c1 : ∀ i, (c i).totalDegree ≤ A 4 R := fun i => (c1 i).trans (ad B u u)
  have h_step_45198 : ∀ i, (c i).support.card ≤ A 5 R := fun i => (card_le_of_mvpoly_lem_16 (aux_sym_151 n) (c1 i)).trans (aux_sym_2443 (k := 1) B)
  have h_step_16111 : ∑ i, (c i).support.card ≤ A 6 R := (Finset.sum_le_card_nsmul _ _ _ fun i _ => h_step_45198 i).trans (aux_sym_255 B (aux_sym_151 n') le_rfl)
  have aux_sym_10939 : AuxNs30 (A 3 R) (q b ^ A 2 R) := by
    have := prod_mem_lem_28 (R := A 2 R) (s := .range (A 2 R)) (f := fun _ => q b) (aux_sym_151 n) (Finset.card_range _).le fun _ _ => aux_sym_2248 (qs b h') (aux_sym_151 le_rfl)
    rw [Finset.prod_const, Finset.card_range] at this
    exact aux_sym_2248 this (aux_sym_2443 B)
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := aux_sym_378 (κ := Option (Σ i, (c i).support)) (R := A 7 R) aux_sym_7392 (aux_sym_7269 B) (by
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_coe]; exact ad B h_step_16111 o)
    (v := fun t => t.elim (q b ^ A 2 R) fun t => monomial t.2.1 1 * q (f t.1)) (x := fun t => t.elim (-1) fun t => (c t.1).coeff t.2) (t₀ := none) (by
      rintro (_ | t) m
      · exact aux_sym_8505 (aux_sym_10939.2 m) (up le_rfl)
      · rw [Option.elim_some, coeff_monomial_mul', one_mul]
        split_ifs; exacts [aux_sym_8505 ((qs _ (h _)).2 _) (aux_sym_151 le_rfl), aux_sym_738 o]) ((aux_sym_1193 _ (fun i => q (f i)) _ _).trans (by
      rw [c2, Option.elim_none, neg_one_smul, neg_add_eq_zero]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) ((c i).as_sum.trans (Finset.sum_coe_sort _ _).symm))) (neg_ne_zero.2 one_ne_zero)
  replace aux_sym_2778 : ∀ t, |y t| ≤ A 8 R := fun t => (aux_sym_2778 t).trans_eq (congrArg _ aux_eq_lem_6854)
  replace h_step_28263 := (aux_sym_1193 _ (fun i => q (f i)) _ fun t => (y t : ℚ)).symm.trans h_step_28263
  refine ⟨(y none).natAbs, A 2 R, Int.natAbs_pos.2 y2.ne, Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (aux_sym_2778 none)), up le_rfl,
    fun i => ∑ m : (c i).support, monomial m.1 (y (some ⟨i, m⟩)), fun i => ⟨totalDegree_finsetSum_le fun m _ =>
      (totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans (up (c1 i))), aux_lem_2726 fun _ => aux_sym_2778 _⟩, aux_sym_2212 ?_⟩
  rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos y2.le, map_mul, map_intCast, map_pow, ← zsmul_eq_mul, neg_smul, ← Int.cast_smul_eq_zsmul ℚ,
    neg_eq_of_add_eq_zero_right h_step_28263]
  simp only [q, map_sum, map_mul, map_monomial, eq_intCast]
theorem of_mvpoly_card_lem_4 (b : aux_sym_6058 R) (n : Fintype.card σ ≤ R) {P : MvPolynomial σ ℤ} (h : aux_sym_1601 R P) :
    aux_sym_1601 (A 5 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ aux_sym_1601 (A 5 R) (aux_sym_3480 P) := by
  have o : ∀ {j}, 2 ≤ A j R := aux_sym_2745 b (by norm_num)
  have n' : Fintype.card (σ ⊕ σ) ≤ A 3 R := up (Fintype.card_sum.trans_le (ad b (j := 0) n n))
  have : ∀ i, AuxNs30 (A 3 R) (pderiv i P) := fun i => by
    rw [P.as_sum, map_sum]
    refine aux_sym_2248 (AuxNs924.sum_of_card_lem_2 (R := A 2 R) (up ((card_le_of_mvpoly_lem_16 n h.1).trans (aux_sym_2443 (j := 0) (k := 1) b))) fun m q => (iff_of_mvpoly_lem_28 (aux_sym_7269 b)).1 ?_) (aux_sym_2443 b)
    have l := (le_totalDegree q).trans h.1
    rw [pderiv_monomial]
    refine ⟨(totalDegree_monomial_le _ _).trans (aux_sym_151 ((Finsupp.degree_mono tsub_le_self).trans l)), fun a => ?_⟩
    rw [coeff_monomial]
    split_ifs
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (h.2 m) (Int.ofNat_le.2 ((Finsupp.le_degree i m).trans l)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
        ((Nat.cast_mul R R).ge.trans (Int.ofNat_le.2 (aux_sym_255 b (j := 1) (aux_sym_151 le_rfl) (aux_sym_151 le_rfl))))
    · simp
  exact ⟨(iff_of_mvpoly_lem_28 (aux_sym_7269 b)).2 (aux_sym_2248 (AuxNs924.of_mvpoly_lem_49 Sum.inl_injective ((iff_of_mvpoly_lem_28 b).1 h)) (aux_sym_151 le_rfl)), (iff_of_mvpoly_lem_28 (aux_sym_7269 b)).2 (aux_sym_2248
    (AuxNs924.sum_of_card_lem_2 (R := A 4 R) (aux_sym_151 n) fun i _ => aux_sym_2248 (AuxNs924.aux_lem_8308 n' (AuxNs924.of_mvpoly_lem_49 Sum.inl_injective (this i)) (AuxNs924.aux_sym_10128 (one_le_two.trans o) _) o)
      (aux_sym_2443 b)) (aux_sym_2443 b))⟩

end aux_sym_4729.aux_sym_8837
