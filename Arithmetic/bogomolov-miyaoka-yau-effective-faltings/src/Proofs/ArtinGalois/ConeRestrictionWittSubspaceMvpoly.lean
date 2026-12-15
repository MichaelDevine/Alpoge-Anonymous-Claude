import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open NumberField Module Real Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

section ConvexMeasureNs2232

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private lemma polynomial_rings_le_lem_804 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private lemma polynomial_rings_le_lem_778 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact polynomial_rings_le_lem_804 hG _)

private lemma artin_galois_prop_lem_98 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {n : ℕ} (Y : CoreArithmeticNs2252 n) {g : ℕ}
    (hn : n ≤ g) {x₀ : Y.K} (hx₀ : AlgOfSize g Y.τ x₀) (u : Fin n → Y.K)
    (hu : ∀ l, AlgOfSize g Y.τ (u l)) :
    AlgOfSize (G^[4] g) Y.τ (matrixLinearDef_1496 Y.D u) := by
  let B : ArtinGaloisNs758 := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, -, -, -, h_step_hyp_12012, -⟩ := hL
  have hg1 : g ≤ G g := polynomial_rings_le_lem_804 hG g
  have hg2 : G g ≤ G (G g) := polynomial_rings_le_lem_804 hG _
  have hg3 : G (G g) ≤ G (G (G g)) := polynomial_rings_le_lem_804 hG _
  have h_eq_hyp_54 := h_mem_hyp_2498 B g x₀ x₀ hx₀ hx₀
  have matrix_linear_le_lem_796 : AlgOfSize (G g) Y.τ ((1 : ℤ) : Y.K) := h_eq_hyp_54.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
  have witt_subspace_eq_zero_lem_174 : AlgOfSize (G g) Y.τ ((0 : ℤ) : Y.K) := h_eq_hyp_54.2.2.2.2.2 0 (by simp)
  rw [Int.cast_one] at matrix_linear_le_lem_796
  rw [Int.cast_zero] at witt_subspace_eq_zero_lem_174
  have sumDef_588 : ∀ a, B.ConvexMeasureNs1988 (G g) (fun i => Y.D a (B.y i)) := fun a =>
    ⟨(Fintype.card_fin n).le.trans (hn.trans hg1), (Fintype.card_fin n).le.trans (hn.trans hg1), fun i => by
      show AlgOfSize (G g) Y.τ (Y.D a (Y.τ i))
      rw [Y.dual a i]
      split_ifs
      exacts [matrix_linear_le_lem_796, witt_subspace_eq_zero_lem_174]⟩
  have h_step_hyp_1538 : ∀ a i, AlgOfSize (G (G (G g))) Y.τ (Y.D a (u i) / u i) := fun a i => by
    have hd : AlgOfSize (G (G g)) Y.τ (Y.D a (u i)) :=
      h_step_hyp_12012 B (G g) (Y.D a) (u i) (sumDef_588 a) (artin_galois_prop_lem_3028 hg1 (hu i))
    have hinv : AlgOfSize (G (G g)) Y.τ (u i)⁻¹ :=
      artin_galois_prop_lem_3028 hg2 (h_mem_hyp_2498 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_mem_hyp_2498 B (G (G g)) _ _ hd hinv).2.1
  exact (h_step_hyp_56674 B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => Y.D a (u i) / u i)
    (by simpa using ((hn.trans hg1).trans hg2).trans hg3) (fun a i => h_step_hyp_1538 a i)

end ConvexMeasureNs2232

section Restriction
variable {K L E : Type} [Field K] [Field L] [Field E]

private lemma artin_galois_mem_lem_1344 (z : ArtinGaloisDefsNs6 K E) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [ArtinGaloisDefsNs6.val, h]

private lemma artin_galois_eq_lem_7478 (z : ArtinGaloisDefsNs6 K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [artin_galois_mem_lem_1344 z (z.A.add_mem hx hy), artin_galois_mem_lem_1344 z hx, artin_galois_mem_lem_1344 z hy, ← map_add]
  rfl

private lemma artin_galois_eq_lem_7678 (z : ArtinGaloisDefsNs6 K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [artin_galois_mem_lem_1344 z (z.A.mul_mem hx hy), artin_galois_mem_lem_1344 z hx, artin_galois_mem_lem_1344 z hy, ← map_mul]
  rfl

private lemma artin_galois_eq_lem_4596 (z : ArtinGaloisDefsNs6 K E) {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [artin_galois_mem_lem_1344 z (z.A.neg_mem hx), artin_galois_mem_lem_1344 z hx, ← map_neg]
  rfl

private lemma artin_galois_eq_zero_lem_658 (z : ArtinGaloisDefsNs6 K E) : z.val 1 = 1 := by
  rw [artin_galois_mem_lem_1344 z z.A.one_mem, ← map_one z.φ]
  rfl

private lemma polynomial_rings_eq_zero_lem_312 (z : ArtinGaloisDefsNs6 K E) : z.val 0 = 0 := by
  rw [artin_galois_mem_lem_1344 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private def artinGaloisDef_1280 [CharZero E] (z : ArtinGaloisDefsNs6 K E) (ι : L →+* K) (M : IntermediateField ℚ E) : ArtinGaloisDefsNs6 L M where
  A :=
    { carrier := {y | ι y ∈ z.A ∧ z.val (ι y) ∈ M}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact ⟨z.A.mul_mem ha.1 hb.1, by rw [artin_galois_eq_lem_7678 z ha.1 hb.1]; exact M.mul_mem ha.2 hb.2⟩
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one]
        exact ⟨z.A.one_mem, by rw [artin_galois_eq_zero_lem_658]; exact M.one_mem⟩
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact ⟨z.A.add_mem ha.1 hb.1, by rw [artin_galois_eq_lem_7478 z ha.1 hb.1]; exact M.add_mem ha.2 hb.2⟩
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact ⟨z.A.zero_mem, by rw [polynomial_rings_eq_zero_lem_312]; exact M.zero_mem⟩
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        exact ⟨z.A.neg_mem ha.1, by rw [artin_galois_eq_lem_4596 z ha.1]; exact M.neg_mem ha.2⟩ }
  φ :=
    { toFun := fun y => ⟨z.val (ι y), y.2.2⟩
      map_one' := Subtype.ext (by simp [artin_galois_eq_zero_lem_658])
      map_mul' := fun a b => Subtype.ext (by
        show z.val (ι (a * b)) = z.val (ι a) * z.val (ι b)
        rw [map_mul, artin_galois_eq_lem_7678 z a.2.1 b.2.1])
      map_zero' := Subtype.ext (by simp [polynomial_rings_eq_zero_lem_312])
      map_add' := fun a b => Subtype.ext (by
        show z.val (ι (a + b)) = z.val (ι a) + z.val (ι b)
        rw [map_add, artin_galois_eq_lem_7478 z a.2.1 b.2.1]) }

private lemma artin_galois_mem_lem_1366 [CharZero E] (z : ArtinGaloisDefsNs6 K E) (ι : L →+* K) (M : IntermediateField ℚ E) {y : L}
    (hy : ι y ∈ z.A) (hM : z.val (ι y) ∈ M) :
    y ∈ (artinGaloisDef_1280 z ι M).A ∧ ((artinGaloisDef_1280 z ι M).val y : E) = z.val (ι y) := by
  have h : y ∈ (artinGaloisDef_1280 z ι M).A := ⟨hy, hM⟩
  refine ⟨h, ?_⟩
  simp only [ArtinGaloisDefsNs6.val, h, dite_true]
  rfl

end Restriction

private lemma mvpoly_poly_fin_place_le_lem {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (N : ℕ) :
    v (N : E) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one (K := E) (v := FinitePlace.maximalIdeal v) (N : 𝓞 E)

theorem artin_galois_eq_lem_2286 : IsArtinGaloisEqPred326 := by
  intro h_step_hyp_26678 h_step_hyp_13192 G G' h_step_hyp_58680 h_eq_hyp_746 InfPlacePrimeCardStruct formHeight s n m X b F E _ _ _ _ z v hns hms hgen hfac hreg
  obtain ⟨Y, ι, r, w, b', h_step_hyp_34036, hw, h_step_hyp_5988, h_step_hyp_50286, rfl, hb'⟩ := hreg
  have hG := h_step_hyp_58680.1
  have hGG' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi =>
    (polynomial_rings_le_lem_778 hG hi s).trans (h_step_hyp_58680.2 s)
  obtain ⟨-, h_step_hyp_54660, h_step_hyp_17684, -⟩ := (h_step_hyp_26678 n X).1 Y ι h_step_hyp_34036
  set g := G^[5] s with hg
  have hsg : s ≤ g := polynomial_rings_le_lem_778 hG (i := 0) (by norm_num) s
  have h_le_hyp_9298 : G s ≤ g := polynomial_rings_le_lem_778 hG (i := 1) (by norm_num) s
  have h_le_hyp_12558 : g ≤ G' s := hGG' 5 (by norm_num)
  have h_le_hyp_14754 : G g ≤ G' s := by
    rw [hg, ← Function.iterate_succ_apply' G 5 s]; exact hGG' 6 (by norm_num)
  have h_le_hyp_130 : G s ≤ G' s := h_le_hyp_9298.trans h_le_hyp_12558
  set T : Set E := Set.range (z.val ∘ ι ∘ w)
  let M : IntermediateField ℚ E :=
    (IntermediateField.adjoin F T).toSubfield.toIntermediateField (fun q => by simp)
  have h_mem_hyp_1550 : ∀ x, x ∈ M ↔ x ∈ IntermediateField.adjoin F T := fun x => Iff.rfl
  have h_step_hyp_29658 : ∀ y : Y.K, ι y ∈ gen (ι ∘ w) := by
    intro y
    have hy : y ∈ gen w := by rw [h_step_hyp_5988]; trivial
    have key : (gen w).map ι.toRatAlgHom = gen (ι ∘ w) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
    rw [← key]
    exact ⟨y, hy, rfl⟩
  have h_step_hyp_47216 : ∀ y : Y.K, AlgOfSize g Y.τ y → ι y ∈ z.A ∧ z.val (ι y) ∈ M := by
    intro y hy
    have h_step_hyp_50516 : AlgOfSize g X.τ (ι y) := (h_step_hyp_17684 g y).2 hy
    have h_step_hyp_49600 : X.ArtinGaloisNs1996 z (G g) := fun f hf => hgen f (artin_galois_prop_lem_3028 h_le_hyp_14754 hf)
    have h_subset_hyp_122 := InfPlacePrimeCardStruct g n X E z (hns.trans hsg) h_step_hyp_49600
    refine ⟨hgen _ (artin_galois_prop_lem_3028 h_le_hyp_12558 h_step_hyp_50516), ?_⟩
    have polynomial_rings_eq_lem_148 := (h_subset_hyp_122.2.2 (Fin r) (ι ∘ w)
      (fun i => artin_galois_prop_lem_3028 hsg ((h_step_hyp_17684 s (w i)).2 (hw.2 i)))).2
      (by simpa using hw.1.trans hsg) (ι y) (h_step_hyp_29658 y) h_step_hyp_50516
    have hle : Subfield.closure (Set.range (z.val ∘ (ι ∘ w))) ≤ (IntermediateField.adjoin F T).toSubfield :=
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin F T)
    exact hle polynomial_rings_eq_lem_148
  set z' := artinGaloisDef_1280 z ι M
  have zmodDef_48 : ∀ y, AlgOfSize g Y.τ y → y ∈ z'.A ∧ (z'.val y : E) = z.val (ι y) := fun y hy =>
    artin_galois_mem_lem_1366 z ι M (h_step_hyp_47216 y hy).1 (h_step_hyp_47216 y hy).2
  obtain ⟨w', k, hk, -, h_step_hyp_11634⟩ := (h_step_hyp_13192 E v).2 M
  obtain ⟨ϖ, h_ne_zero_hyp_1776, h_step_hyp_49914, h_step_hyp_15912, -⟩ := (h_step_hyp_13192 M w').1
  have h_step_hyp_19006 : ∀ x : M, v (x : E) = w' x ^ k := h_step_hyp_11634
  have hnorm : ∀ y, AlgOfSize g Y.τ y → v (z.val (ι y)) = w' (z'.val y) ^ k := fun y hy => by
    rw [← h_step_hyp_19006, (zmodDef_48 y hy).2]
  have diff_on_diff_exists_lem_8 : ∀ y, AlgOfSize g Y.τ y → log (v (z.val (ι y))) = k * log (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.log_pow]
  have h_step_hyp_10724 : ∀ y, AlgOfSize g Y.τ y → log⁺ (v (z.val (ι y))) = k * log⁺ (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.posLog_pow]
  have h_step_hyp_59546 : v (((G s).factorial : ℕ) : E) = 1 := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h_le_hyp_130
    have h := hfac
    rw [hq, Nat.cast_mul, map_mul] at h
    have h1 := mvpoly_poly_fin_place_le_lem v (G s).factorial
    have h2 := mvpoly_poly_fin_place_le_lem v q
    have h3 : 0 ≤ v (q : E) := apply_nonneg _ _
    have h4 : 0 ≤ v ((G s).factorial : E) := apply_nonneg _ _
    nlinarith
  have h_step_hyp_35402 : w' (((G s).factorial : ℕ) : M) = 1 := by
    have h := h_step_hyp_19006 ((G s).factorial : M)
    rw [show (((G s).factorial : M) : E) = ((G s).factorial : E) by push_cast; rfl, h_step_hyp_59546] at h
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h.symm
  have hbound : log (Place.bound (Sum.inr w' : Place M) (factorial_2 (G s))) = 0 := by
    simp [Place.bound, Place.norm, factorial_2, h_step_hyp_35402]
  have h_step_hyp_62108 : CoreArithmeticNs2844 s Y.τ := ⟨Y.basis.1, hns, r, hw.1, w, hw.2, h_step_hyp_5988⟩
  have h_step_hyp_60628 : Y.ArtinGaloisNs1996 z' (G s) := fun f hf => (zmodDef_48 f (artin_galois_prop_lem_3028 h_le_hyp_9298 hf)).1
  obtain ⟨polynomial_rings_eq_lem_496, hbs, r₂, t, ht, htv, h_step_hyp_33672⟩ := hb'
  have h_le_hyp_8720 : Y.ArtinGaloisNs1958 Y.IsValExistsPred52 z'.val (.inr w') s m b' := by
    refine ⟨polynomial_rings_eq_lem_496, hbs, r₂, t, ht, fun j => ?_, h_step_hyp_33672⟩
    have h1 := htv j
    change v (z.val (ι (t j))) ≤ 1 at h1
    change w' (z'.val (t j)) ≤ 1
    rw [hnorm _ (artin_galois_prop_lem_3028 hsg (ht.2 j))] at h1
    exact (pow_le_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h1
  obtain ⟨u', ⟨h_step_hyp_16360, h_ne_zero_hyp_660⟩, hineq⟩ := (formHeight s n m Y b' M z' (.inr w') h_step_hyp_62108 hms h_step_hyp_60628).2 h_le_hyp_8720
  have hbg : AlgOfSize g Y.τ b' := artin_galois_prop_lem_3028 hsg hbs
  have h_step_hyp_54380 : ∀ l, AlgOfSize g Y.τ (u' l) := fun l => artin_galois_prop_lem_3028 h_le_hyp_9298 (h_step_hyp_16360 l)
  let B : ArtinGaloisNs758 := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  have h_le_hyp_15172 : ∀ l, AlgOfSize g Y.τ (Y.τ l) := fun l =>
    artin_galois_prop_lem_3028 h_le_hyp_9298 ((h_eq_hyp_746.1 B s b' b' hbs hbs).2.2.2.2.1 l)
  have h_eq_zero_hyp_114 : AlgOfSize g Y.τ (matrixLinearDef_1496 Y.D u') := by
    have h := artin_galois_prop_lem_98 hG h_eq_hyp_746 Y (hns.trans (polynomial_rings_le_lem_804 hG s))
      (artin_galois_prop_lem_3028 (polynomial_rings_le_lem_804 hG s) hbs) u' h_step_hyp_16360
    rwa [← Function.iterate_succ_apply G 4 s] at h
  set abs_exists_of_mvpoly_poly_lem_8 := Place.IsAbelianHeightsExistsPred190 (.inr v) (z.val ∘ (ι ∘ u')) with h_step_hyp_61938
  set IsFinPlaceAbsFinPlaceLtPred := Place.IsAbelianHeightsExistsPred190 (.inr w') (z'.val ∘ u') with h_step_hyp_62582
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∀ c : ℝ, abs_exists_of_mvpoly_poly_lem_8 ≤ k * IsFinPlaceAbsFinPlaceLtPred + c → log (v (z.val (ι b'))) ≤
      m * (X.artinGaloisDef_38 z (.inr v) (ι ∘ u') + c) + X.combinatoricsGraphDef_72 z (.inr v) m (ι b') / (s + 1) := by
    intro c hc
    have coreArithmeticDef_1410 : X.artinGaloisDef_38 z (.inr v) (ι ∘ u') = k * log (w' (z'.val (matrixLinearDef_1496 Y.D u'))) - abs_exists_of_mvpoly_poly_lem_8 := by
      unfold CoreArithmeticNs2252.artinGaloisDef_38
      rw [← h_step_hyp_54660]
      change log (v _) - _ = _
      rw [diff_on_diff_exists_lem_8 _ h_eq_zero_hyp_114]
    have coreArithmeticDef_660 : X.combinatoricsGraphDef_72 z (.inr v) m (ι b') = k * Y.combinatoricsGraphDef_72 z' (.inr w') m b' := by
      unfold CoreArithmeticNs2252.combinatoricsGraphDef_72
      change log⁺ (v _) + 2 * m * ∑ l, log⁺ (v (z.val (X.τ l))) =
        k * (log⁺ (w' _) + 2 * m * ∑ l, log⁺ (w' (z'.val (Y.τ l))))
      have hτ : ∀ l, log⁺ (v (z.val (X.τ l))) = k * log⁺ (w' (z'.val (Y.τ l))) := fun l => by
        rw [← h_step_hyp_10724 _ (h_le_hyp_15172 l), ← congrFun h_step_hyp_34036 l]; rfl
      rw [h_step_hyp_10724 _ hbg, Finset.sum_congr rfl (fun l _ => hτ l), ← Finset.mul_sum]
      ring
    have h_log_height_hyp_76 : log (w' (z'.val b')) ≤ m * (log (w' (z'.val (matrixLinearDef_1496 Y.D u'))) - IsFinPlaceAbsFinPlaceLtPred) +
        Y.combinatoricsGraphDef_72 z' (.inr w') m b' / (s + 1) := by
      have h := hineq
      unfold CoreArithmeticNs2252.artinGaloisDef_38 at h
      rw [hbound, add_zero] at h
      exact h
    rw [coreArithmeticDef_1410, coreArithmeticDef_660, diff_on_diff_exists_lem_8 _ hbg, mul_div_assoc]
    have h1 := mul_le_mul_of_nonneg_left h_log_height_hyp_76 core_arithmetic_exists_lem_758
    have h2 := mul_le_mul_of_nonneg_left hc hm0
    nlinarith
  have hframe : X.IsFrame (G' s) (ι ∘ u') :=
    ⟨fun l => (h_step_hyp_17684 _ _).2 (artin_galois_prop_lem_3028 h_le_hyp_130 (h_step_hyp_16360 l)), by
      rw [← h_step_hyp_54660]; exact (map_ne_zero ι).mpr h_ne_zero_hyp_660⟩
  have artin_galois_eq_lem_4258 : IsFinPlaceExistsPred10 F v (Set.range (z.val ∘ (ι ∘ u'))) := by
    intro a ha
    refine h_step_hyp_50286 a ((IntermediateField.adjoin_le_iff.mpr ?_) ha)
    rintro _ ⟨l, rfl⟩
    exact (h_mem_hyp_1550 _).1 (h_step_hyp_47216 (u' l) (h_step_hyp_54380 l)).2
  by_cases core_arithmetic_eq_lem_7230 : ∀ l, w' (z'.val (u' l)) = 1
  · have hunit : ∀ l, v (z.val ((ι ∘ u') l)) = 1 := fun l => by
      change v (z.val (ι (u' l))) = 1
      rw [hnorm _ (h_step_hyp_54380 l), core_arithmetic_eq_lem_7230 l, one_pow]
    have h_step_hyp_48822 : IsFinPlaceAbsFinPlaceLtPred = 0 := by
      have hex : ¬ ∃ i, Place.norm (Sum.inr w' : Place M) ((z'.val ∘ u') i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (core_arithmetic_eq_lem_7230 i)
      simp only [h_step_hyp_62582, Place.IsAbelianHeightsExistsPred190, hex, ↓reduceIte]
    have h_step_hyp_50186 : abs_exists_of_mvpoly_poly_lem_8 = 0 := by
      have hex : ¬ ∃ i, Place.norm (Sum.inr v : Place E) ((z.val ∘ (ι ∘ u')) i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (hunit i)
      simp only [h_step_hyp_61938, Place.IsAbelianHeightsExistsPred190, hex, ↓reduceIte]
    exact ⟨ι ∘ u', 0, hframe, artin_galois_eq_lem_4258, Or.inl ⟨rfl, hunit⟩, key 0 (by rw [h_step_hyp_48822, h_step_hyp_50186]; simp)⟩
  · simp only [not_forall] at core_arithmetic_eq_lem_7230
    have h_step_hyp_19084 : IsFinPlaceAbsFinPlaceLtPred = Place.logNorm (.inr w') := by
      have hex : ∃ i, Place.norm (Sum.inr w' : Place M) ((z'.val ∘ u') i) ≠ 1 := core_arithmetic_eq_lem_7230
      simp only [h_step_hyp_62582, Place.IsAbelianHeightsExistsPred190, hex, ↓reduceIte]
    have h_le_hyp_6098 : 0 ≤ Place.logNorm (.inr v : Place E) := Real.log_natCast_nonneg _
    have h_le_hyp_11846 : abs_exists_of_mvpoly_poly_lem_8 ≤ Place.logNorm (.inr v) := by
      rw [h_step_hyp_61938, Place.IsAbelianHeightsExistsPred190]
      split_ifs
      exacts [le_rfl, h_le_hyp_6098]
    obtain ⟨a, ha⟩ := h_step_hyp_50286 (ϖ : E) ((h_mem_hyp_1550 _).1 ϖ.2)
    have h_step_hyp_32794 : v (ϖ : E) = w' ϖ ^ k := h_step_hyp_19006 ϖ
    have h_lt_hyp_1366 : 0 < w' ϖ := FinitePlace.pos_iff.mpr h_ne_zero_hyp_1776
    refine ⟨ι ∘ u', Place.logNorm (.inr v) - k * Place.logNorm (.inr w'), hframe, artin_galois_eq_lem_4258, Or.inr ⟨a, ?_, ?_, ?_⟩,
      key _ (by rw [h_step_hyp_19084]; linarith)⟩
    · rintro rfl
      rw [map_zero, map_zero, h_step_hyp_32794] at ha
      exact (pow_ne_zero _ h_lt_hyp_1366.ne') ha
    · rw [← ha, h_step_hyp_32794]
      exact pow_lt_one₀ h_lt_hyp_1366.le h_step_hyp_49914 hk.ne'
    · rw [← ha, h_step_hyp_32794, Real.log_pow, h_step_hyp_15912]
      linarith

end Arithmetic2.MilnorWood.Cone
