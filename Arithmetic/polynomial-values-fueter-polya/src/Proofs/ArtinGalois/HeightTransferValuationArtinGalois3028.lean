module
public import Proofs.PolynomialRings.HeightTransferNcardAbsStruct10
public import Proofs.ArtinGalois.CoreArithmeticNs144ValuationArtinGaloisEq
public import Proofs.ArtinGalois.CoreArithmeticNs144Trans
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart5

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.V.EffectiveForm Arithmetic2.V.CoreArithmeticNs144 Arithmetic2.V.CoreArithmeticNs144.CoreArithmeticNs24 Arithmetic2.V.MatrixLinearNs2526 MvPolynomial CombinatoricsGraphNs518
open Fintype (card)

namespace ArtinGaloisValuationNs

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

variable {G : ℕ → ℕ} {E : ArtinGaloisNs758} {g : ℕ}

theorem artin_galois_prop_lem_166 (hG : CoreArithmeticNs3170 G) {i j : ℕ} {x : E.K} (hx : AlgOfSize (G^[i] g) E.y x) (hij : i ≤ j) :
    AlgOfSize (G^[j] g) E.y x :=
  artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 hij le_rfl) hx

theorem convex_measure_prop_of_log_lem_56 (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) {i : ℕ} {a b : E.K} (ha : AlgOfSize (G^[i] g) E.y a)
    (hb : AlgOfSize (G^[i] g) E.y b) : AlgOfSize (G^[i + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

theorem polynomial_rings_eq_lem_6312 (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) {i : ℕ} {a b : E.K} (ha : AlgOfSize (G^[i] g) E.y a)
    (hb : AlgOfSize (G^[i] g) E.y b) : AlgOfSize (G^[i + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

theorem polynomial_rings_eq_lem_5638 (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) {i : ℕ} {a : E.K} (ha : AlgOfSize (G^[i] g) E.y a) :
    AlgOfSize (G^[i + 1] g) E.y (-a) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.1

theorem artin_galois_prop_lem_1690 (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) {i : ℕ} {a : E.K} (ha : AlgOfSize (G^[i] g) E.y a) :
    AlgOfSize (G^[i + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

theorem combinatorics_graph_le_lem_2338 (hG : CoreArithmeticNs3170 G) (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) {i : ℕ} {a b : E.K} (ha : AlgOfSize (G^[i] g) E.y a)
    (hb : AlgOfSize (G^[i] g) E.y b) : AlgOfSize (G^[i + 2] g) E.y (a - b) := by
  rw [sub_eq_add_neg]
  exact convex_measure_prop_of_log_lem_56 hA (artin_galois_prop_lem_166 hG ha (Nat.le_succ i)) (polynomial_rings_eq_lem_5638 hA hb)

theorem artin_galois_prop_lem_1348 (hG : CoreArithmeticNs3170 G) (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) {i : ℕ} {a b : E.K} (ha : AlgOfSize (G^[i] g) E.y a)
    (hb : AlgOfSize (G^[i] g) E.y b) : AlgOfSize (G^[i + 2] g) E.y (a / b) := by
  rw [div_eq_mul_inv]
  exact polynomial_rings_eq_lem_6312 hA (artin_galois_prop_lem_166 hG ha (Nat.le_succ i)) (artin_galois_prop_lem_1690 hA hb)

theorem abs_eq_zero_lem_346 {K : Type} [Field K] (u : K) (m : ℤ) : u ^ m = u ^ m.toNat / u ^ (-m).toNat := by
  rcases le_or_gt 0 m with hm | hm
  · have h1 : (-m).toNat = 0 := by omega
    rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · have h1 : m.toNat = 0 := by omega
    rw [h1, pow_zero, one_div, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem prod_mem_lem_224 {K : Type} [CommMonoid K] (R : Finset K) (e : K → ℕ) (h : K → K) :
    ((R.val.bind fun β => Multiset.replicate (e β) β).map h).prod = ∏ β ∈ R, h β ^ e β := by
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate]

theorem card_le_lem_290 {K : Type} (R : Finset K) (e : K → ℕ) (B : ℕ) (he : ∀ β ∈ R, e β ≤ B) :
    Multiset.card (R.val.bind fun β => Multiset.replicate (e β) β) ≤ R.card * B := by
  rw [Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_replicate]
  rw [← Finset.sum_eq_multiset_sum]
  simpa using Finset.sum_le_card_nsmul R e B he

theorem artin_galois_mem_lem_1388 {K : Type} {R : Finset K} {e : K → ℕ} {β : K}
    (h : β ∈ R.val.bind fun β => Multiset.replicate (e β) β) : β ∈ R := by
  obtain ⟨γ, hγ, hβ⟩ := Multiset.mem_bind.1 h
  rw [Multiset.eq_of_mem_replicate hβ]
  exact hγ

theorem prod_mem_of_card_lem_6 (hG : CoreArithmeticNs3170 G) (h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G) {i : ℕ} (hi : 3 ≤ i) (a : E.K) (w : E.K → E.K)
    (R : Finset E.K) (n : E.K → ℤ) (ha : AlgOfSize (G^[i] g) E.y a) (h1 : AlgOfSize (G^[i] g) E.y 1)
    (hw : ∀ β ∈ R, AlgOfSize (G^[i] g) E.y (w β) ∧ w β ≠ 0) (hR : R.card ≤ G g)
    (hn : ∀ β ∈ R, (n β).natAbs ≤ G g) :
    AlgOfSize (G^[i + 1] g) E.y (a * (∏ β ∈ R, w β ^ (n β).toNat) / ∏ β ∈ R, w β ^ (-n β).toNat) := by
  classical
  let W : Option E.K → E.K := fun o => o.elim a fun z => if z ∈ R then w z else 1
  have hW : ∀ l, AlgOfSize (G^[i] g) E.y (W l) := by
    rintro (_ | z)
    · exact ha
    · by_cases hz : z ∈ R
      · simpa [W, hz] using (hw z hz).1
      · simpa [W, hz] using h1
  have h_le_hyp_1140 : R.card * G g ≤ G^[2] g := hG.tensor_liouville_le_lem_8 (i := 1) hR le_rfl
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ e : E.K → ℕ, (∀ β ∈ R, e β ≤ G g) →
      Bounded2 (G^[2] g) (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) := by
    intro e he
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_1140 (prod_mem_of_mvpoly_poly_lem_12 R _ fun β hβ => witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 (some β)) (e β)))
    simpa using he β hβ
  have hpos : ∀ β ∈ R, (n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have hneg : ∀ β ∈ R, (-n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have h3 : 1 + G^[2] g ≤ G^[i] g := by
    have h2 : 1 ≤ G^[2] g := by have := hG.artin_galois_le_lem_3310 2 g; omega
    exact (hG.log_le_lem_14 h2 le_rfl).trans (hG.core_arithmetic_le_lem_2330 hi le_rfl)
  have hnum : Bounded2 (G^[i] g) (X none * ∏ β ∈ R, X (some β) ^ (n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    witt_subspace_prop_of_mvpoly_poly_lem_190 h3 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 none) (mvpoly_poly_tot_deg_le_lem_206 _ hpos))
  have hden : Bounded2 (G^[i] g) (∏ β ∈ R, X (some β) ^ (-n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    witt_subspace_prop_of_mvpoly_poly_lem_190 ((Nat.le_add_left _ 1).trans h3) (mvpoly_poly_tot_deg_le_lem_206 _ hneg)
  have h_ne_zero_hyp_1164 : ∏ β ∈ R, w β ^ (-n β).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun β hβ => pow_ne_zero _ (hw β hβ).2
  have val_fld_4384 : ∀ (e : E.K → ℕ), aeval W (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) =
      ∏ β ∈ R, w β ^ e β := by
    intro e
    rw [map_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    simp [W, hβ]
  rw [Function.iterate_succ_apply']
  refine (h_step_hyp_56674 E (G^[i] g) (Option E.K)).1 W _ hW ⟨_, _, hnum, hden, ?_, ?_⟩
  · rw [val_fld_4384]
    exact h_ne_zero_hyp_1164
  · rw [val_fld_4384, map_mul, val_fld_4384, aeval_X]
    simp only [W, Option.elim]
    field_simp

section Valuation
variable {M : Type} [Field M] {O : ValuationSubring M} {x a₀ : M}

theorem card_val_exists_lem (s : Multiset M)
    (h_step_hyp_47996 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n ≤ Multiset.card s, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (IsValLtPred10 O x a₀ 1)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hns, hn⟩ := ih fun c hc => h_step_hyp_47996 c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn, Multiset.card_cons]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, hns.trans (Nat.le_succ _), ?_⟩
      rw [artin_galois_eq_of_val_lem_4 h, val_eq_lem_178 h]
      ac_rfl
    · refine ⟨n + 1, Nat.succ_le_succ hns, ?_⟩
      rw [artin_galois_eq_of_val_lem_18 h, val_eq_lem_116 (h_step_hyp_47996 a (Multiset.mem_cons_self a s)) h, map_one,
        one_mul, pow_succ]
      ac_rfl

end Valuation

theorem artin_galois_eq_lem_10530 {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m B : ℕ} (hδ : δ ≠ 0)
    (hn : n ≤ B) (hm : m ≤ B) (h : y * δ ^ n = δ ^ m)
    (coeff_ne_zero_of_val_lem : ∀ k : ℕ, 0 < k → k ≤ B → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (coeff_ne_zero_of_val_lem k hk (by omega)).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (coeff_ne_zero_of_val_lem (k + 1) k.succ_pos (by omega)).2

theorem artin_galois_prop_of_val_lem_34 (hG : CoreArithmeticNs3170 G) (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) (hRoot : IsPolyCoeffNatDegNeZeroPred4 G) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (K₀ : IntermediateField ℚ E.K) [IsAlgClosed K₀] (hτ : card E.τ ≤ g)
    (h0 : AlgOfSize (G^[1] g) E.y 0) (h1 : AlgOfSize (G^[1] g) E.y 1) {f : E.K} (hfK : f ∈ K₀)
    (matrix_eq_lem_1888 : AlgOfSize (G^[4] g) E.y f) {δ : O.ValueGroup}
    (hnone : ∀ z ∈ K₀, AlgOfSize (G^[7] g) E.y z → O.valuation z ≠ δ) (k : ℕ) (hk : 0 < k) (h_zmod_hyp_30 : k ≤ G^[2] g) :
    δ ^ k ≠ O.valuation f ∧ δ ^ k ≠ (O.valuation f)⁻¹ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨f, hfK⟩ : K₀) hk
  have hr' : (r : E.K) ^ k = f := by simpa using congrArg (fun t : K₀ => (t : E.K)) hr
  have matrix_eq_lem_224 : AlgOfSize (G^[5] g) E.y (-f) := polynomial_rings_eq_lem_5638 hA matrix_eq_lem_1888
  have hrs : AlgOfSize (G^[6] g) E.y (r : E.K) := by
    rw [Function.iterate_succ_apply']
    refine hRoot E (G^[5] g) (Polynomial.X ^ k - Polynomial.C f) r ?_ (Polynomial.X_pow_sub_C_ne_zero hk f) ?_ ?_ ?_
    · exact hτ.trans (hG.core_arithmetic_le_lem_262 5 g)
    · rw [Polynomial.natDegree_X_pow_sub_C]
      exact h_zmod_hyp_30.trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
    · intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with hjk hj0 hj0
      · omega
      · simpa using artin_galois_prop_lem_166 hG h1 (by norm_num : 1 ≤ 5)
      · simpa using matrix_eq_lem_224
      · simpa using artin_galois_prop_lem_166 hG h0 (by norm_num : 1 ≤ 5)
    · simp [hr']
  constructor
  · intro heq
    refine hnone r r.2 (artin_galois_prop_lem_166 hG hrs (by norm_num)) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, hr', heq]
  · intro heq
    refine hnone (r : E.K)⁻¹ (inv_mem r.2) (artin_galois_prop_lem_1690 hA hrs) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, inv_pow, hr', map_inv₀, heq]

end ArtinGaloisValuationNs

open ArtinGaloisValuationNs

theorem artin_galois_eq_lem_1548 : IsPolynomialRingsEqPred1530 := by
  intro dual G G' hL h_eq_hyp_746 combinatorics_graph_eq_lem_5172 hRoot factor E _ O g γ _ c hc matrix_linear_mem_lem_1702 strict D hD
  classical
  obtain ⟨hA, h_step_hyp_56674, -⟩ := h_eq_hyp_746
  have hG : CoreArithmeticNs3170 G := hL.1
  let K₀ : IntermediateField ℚ E.K := IsArtinGaloisIffPred98 (gen (c ∘ some))
  have : IsAlgClosed K₀ := artin_galois_eq_lem_1734 _
  have hτ : card E.τ ≤ g := hc.1
  have hxs : AlgOfSize g E.y (c none) := hc.2.2 none
  have h0 : AlgOfSize (G^[1] g) E.y 0 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 0 (by simp)
  have h1 : AlgOfSize (G^[1] g) E.y 1 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  have hxK : c none ∉ K₀ := fun h => matrix_linear_mem_lem_1702 (artin_galois_iff_lem_476.1 h)
  obtain ⟨WittSubspaceNs1102, h_ne_zero_hyp_134, h_step_hyp_23180⟩ := artin_galois_eq_zero_lem_12 dual K₀ fun h => hxK (matrix_linear_mem_lem_1818 K₀ h)
  have hxa : ∀ a ∈ K₀, c none - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  have hfin : {z | z ∈ K₀ ∧ AlgOfSize (G^[1] g) E.y z}.Finite :=
    (combinatorics_graph_eq_lem_5172 E (G g) (hτ.trans (hG.core_arithmetic_le_lem_262 1 g))).1.subset fun z hz => hz.2
  obtain ⟨a₀, ⟨h_step_hyp_59554, h_step_hyp_35556⟩, ha₀⟩ :=
    Set.exists_min_image _ (fun z => O.valuation (c none - z)) hfin ⟨0, zero_mem _, h0⟩
  have h_le_hyp_8316 : O.valuation (c none - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (hxa a₀ h_step_hyp_59554)
  obtain ⟨b, h_step_hyp_50392, hbs, polynomial_rings_eq_lem_496, h_step_hyp_53208⟩ : ∃ b ∈ K₀, AlgOfSize (G^[7] g) E.y b ∧ b ≠ 0 ∧
      (O.valuation b = O.valuation (c none - a₀) ∨
        (b = 1 ∧ ∀ z ∈ K₀, AlgOfSize (G^[7] g) E.y z → O.valuation z ≠ O.valuation (c none - a₀))) := by
    by_cases hex : ∃ z ∈ K₀, AlgOfSize (G^[7] g) E.y z ∧ O.valuation z = O.valuation (c none - a₀)
    · obtain ⟨z, h_mem_hyp_3330, hzs, witt_subspace_prop_lem_538⟩ := hex
      refine ⟨z, h_mem_hyp_3330, hzs, fun h => h_le_hyp_8316 ?_, Or.inl witt_subspace_prop_lem_538⟩
      rw [← witt_subspace_prop_lem_538, h, map_zero]
    · push Not at hex
      exact ⟨1, one_mem _, artin_galois_prop_lem_166 hG h1 (by norm_num), one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  obtain ⟨D', h_eq_hyp_4630, h_le_hyp_3524⟩ : ∃ D' : Derivation ℚ E.K E.K, (∀ z ∈ K₀, D' z = D z) ∧
      D' (c none) = D a₀ + (c none - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (c none - a₀) * (D b / b) - D (c none)) • WittSubspaceNs1102, fun z hz => by simp [h_ne_zero_hyp_134 z hz],
      by simp [h_step_hyp_23180]⟩
  rw [← h_eq_hyp_4630 a₀ h_step_hyp_59554, ← h_eq_hyp_4630 b h_step_hyp_50392] at h_le_hyp_3524
  have h_le_hyp_7738 : ∀ z ∈ K₀, AlgOfSize (G^[9] g) E.y z → IsValLePred10 O strict D' z := by
    intro z hz hzs
    unfold IsValLePred10
    rw [h_eq_hyp_4630 z hz]
    exact hD z (artin_galois_iff_lem_476.1 hz) (artin_galois_prop_lem_3028 (hL.le le_rfl (by norm_num)) hzs)
  refine ⟨D', fun z hz => h_eq_hyp_4630 z (artin_galois_le_lem_754 _ hz), fun f hf matrix_eq_lem_1888 => ?_⟩
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · subst core_arithmetic_eq_zero_lem_46
    simp [IsValLePred10]
  obtain ⟨a, R, n, hfac, h_step_hyp_10526, convex_measure_prop_lem_1812, haK, hRK⟩ := factor E g γ c f hc hf core_arithmetic_eq_zero_lem_46 matrix_eq_lem_1888
  have h_mem_hyp_3542 : a ∈ K₀ := artin_galois_iff_lem_476.2 haK
  have h_mem_hyp_3910 : ∀ β ∈ R, β ∈ K₀ := fun β hβ => artin_galois_iff_lem_476.2 (hRK β hβ).1
  have hn : ∀ β ∈ R, (n β).natAbs ≤ G g := fun β hβ => (hRK β hβ).2
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact core_arithmetic_eq_zero_lem_46 (by rw [hfac, zero_mul])
  have h_mem_hyp_470 : ∀ β ∈ R, AlgOfSize (G^[3] g) E.y (a₀ - β) := fun β hβ => combinatorics_graph_le_lem_2338 hG hA h_step_hyp_35556 (h_step_hyp_10526.2 β hβ)
  let P : Multiset E.K := R.val.bind fun β => Multiset.replicate (n β).toNat β
  let Q : Multiset E.K := R.val.bind fun β => Multiset.replicate (-n β).toNat β
  have hPR : ∀ β ∈ P + Q, β ∈ R := fun β hβ => (Multiset.mem_add.1 hβ).elim artin_galois_mem_lem_1388 artin_galois_mem_lem_1388
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ h : E.K → E.K, a * (P.map h).prod / (Q.map h).prod =
      a * (∏ β ∈ R, h β ^ (n β).toNat) / ∏ β ∈ R, h β ^ (-n β).toNat := fun h => by
    rw [prod_mem_lem_224, prod_mem_lem_224]
  have h_le_hyp_9248 : Multiset.card P ≤ G^[2] g :=
    (card_le_lem_290 R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.tensor_liouville_le_lem_8 (i := 1) h_step_hyp_10526.1 le_rfl)
  have h_card_hyp_24 : Multiset.card Q ≤ G^[2] g :=
    (card_le_lem_290 R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.tensor_liouville_le_lem_8 (i := 1) h_step_hyp_10526.1 le_rfl)
  have hf' : f = a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod := by
    rw [mvpoly_poly_tot_deg_le_lem_206, hfac, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun β _ => abs_eq_zero_lem_346 _ _
  have h_step_hyp_47996 : ∀ β ∈ P + Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) := fun β hβ =>
    ha₀ β ⟨h_mem_hyp_3910 β (hPR β hβ), h_step_hyp_10526.2 β (hPR β hβ)⟩
  have h_le_hyp_10786 : ∀ β ∈ P, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => h_step_hyp_47996 β (Multiset.mem_add.2 (Or.inl hβ))
  have h_le_hyp_4534 : ∀ β ∈ Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => h_step_hyp_47996 β (Multiset.mem_add.2 (Or.inr hβ))
  have h_mem_hyp_3786 : ∀ β ∈ R, IsValLtPred10 O (c none) a₀ b β ∈ K₀ := by
    intro β hβ
    unfold IsValLtPred10
    split_ifs
    · exact sub_mem h_step_hyp_59554 (h_mem_hyp_3910 β hβ)
    · exact h_step_hyp_50392
  have h_step_hyp_36630 : a * (P.map (IsValLtPred10 O (c none) a₀ b)).prod / (Q.map (IsValLtPred10 O (c none) a₀ b)).prod ∈
      K₀ := by
    rw [mvpoly_poly_tot_deg_le_lem_206]
    exact div_mem (mul_mem h_mem_hyp_3542 (prod_mem fun β hβ => pow_mem (h_mem_hyp_3786 β hβ) _))
      (prod_mem fun β hβ => pow_mem (h_mem_hyp_3786 β hβ) _)
  have h_eq_hyp_9520 : AlgOfSize (G^[8] g) E.y
      (a * (P.map (IsValLtPred10 O (c none) a₀ b)).prod / (Q.map (IsValLtPred10 O (c none) a₀ b)).prod) := by
    rw [mvpoly_poly_tot_deg_le_lem_206]
    refine prod_mem_of_card_lem_6 hG h_step_hyp_56674 (i := 7) (by norm_num) a _ R n (artin_galois_prop_lem_166 (i := 1) hG convex_measure_prop_lem_1812 (by norm_num))
      (artin_galois_prop_lem_166 hG h1 (by norm_num)) (fun β hβ => ⟨?_, val_ne_zero_lem_92 polynomial_rings_eq_lem_496 β⟩) h_step_hyp_10526.1 hn
    unfold IsValLtPred10
    split_ifs
    · exact artin_galois_prop_lem_166 hG (h_mem_hyp_470 β hβ) (by norm_num)
    · exact hbs
  rw [hf']
  refine artin_galois_prop_of_val_lem_16 strict D' polynomial_rings_eq_lem_496 ha0 h_le_hyp_3524 (fun β hβ => hxa β (h_mem_hyp_3910 β (hPR β hβ))) h_step_hyp_47996
    (fun β hβ => h_le_hyp_7738 _ (div_mem (sub_mem h_step_hyp_59554 (h_mem_hyp_3910 β (hPR β hβ))) h_step_hyp_50392)
      (artin_galois_prop_lem_1348 hG hA (artin_galois_prop_lem_166 hG (h_mem_hyp_470 β (hPR β hβ)) (by norm_num)) hbs)) ?_ ?_
    (h_le_hyp_7738 _ h_step_hyp_36630 (artin_galois_prop_lem_166 hG h_eq_hyp_9520 (by norm_num)))
  · intro β hβ heq
    rcases h_step_hyp_53208 with hvb | ⟨rfl, hnone⟩
    · rw [map_div₀, heq, hvb, div_self h_le_hyp_8316]
    · exact absurd heq (hnone _ (sub_mem h_step_hyp_59554 (h_mem_hyp_3910 β (hPR β hβ)))
        (artin_galois_prop_lem_166 hG (h_mem_hyp_470 β (hPR β hβ)) (by norm_num)))
  · rcases h_step_hyp_53208 with hvb | ⟨rfl, hnone⟩
    · have core_arithmetic_eq_lem_15176 : O.valuation (a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod) =
          O.valuation (a * (P.map (IsValLtPred10 O (c none) a₀ b)).prod /
            (Q.map (IsValLtPred10 O (c none) a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, val_eq_lem_152 hvb _ h_le_hyp_10786, val_eq_lem_152 hvb _ h_le_hyp_4534]
      exact fun h => core_arithmetic_eq_lem_15176 ▸ h
    · intro hv1
      obtain ⟨m₁, hm₁, hn₁⟩ := card_val_exists_lem P h_le_hyp_10786
      obtain ⟨m₂, hm₂, hn₂⟩ := card_val_exists_lem Q h_le_hyp_4534
      have h_le_hyp_7042 : O.valuation (Q.map (IsValLtPred10 O (c none) a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨β, -, h_deriv_hyp_28⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact val_ne_zero_lem_92 one_ne_zero β h_deriv_hyp_28
      have h_le_hyp_1842 : AlgOfSize (G^[4] g) E.y
          (a * (P.map (IsValLtPred10 O (c none) a₀ 1)).prod / (Q.map (IsValLtPred10 O (c none) a₀ 1)).prod) := by
        rw [mvpoly_poly_tot_deg_le_lem_206]
        refine prod_mem_of_card_lem_6 hG h_step_hyp_56674 (i := 3) le_rfl a _ R n (artin_galois_prop_lem_166 (i := 1) hG convex_measure_prop_lem_1812 (by norm_num))
          (artin_galois_prop_lem_166 hG h1 (by norm_num)) (fun β hβ => ⟨?_, val_ne_zero_lem_92 one_ne_zero β⟩) h_step_hyp_10526.1 hn
        unfold IsValLtPred10
        split_ifs
        · exact h_mem_hyp_470 β hβ
        · exact artin_galois_prop_lem_166 hG h1 (by norm_num)
      refine artin_galois_eq_lem_10530 (B := G^[2] g) h_le_hyp_8316 (hm₁.trans h_le_hyp_9248) (hm₂.trans h_card_hyp_24) ?_
        fun k hk h_zmod_hyp_30 => artin_galois_prop_of_val_lem_34 hG hA hRoot O K₀ hτ h0 h1 h_step_hyp_36630 h_le_hyp_1842 hnone k hk h_zmod_hyp_30
      rw [map_div₀, map_mul, hn₁, hn₂, div_eq_one_iff_eq (mul_ne_zero h_le_hyp_7042 (pow_ne_zero _ h_le_hyp_8316))] at hv1
      rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff h_le_hyp_7042, mul_assoc, hv1, mul_comm]

end Arithmetic2.V.MatrixLinearNs768.HeightTransfer
