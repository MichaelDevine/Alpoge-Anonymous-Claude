module

public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe
public import Proofs.PolynomialRings.CorollariesPolynomialRings170
public import Proofs.PolynomialRings.CorollariesAbsEq1292

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain AbcStatement Arithmetic2.V.EffectiveForm CombinatoricsGraphPointsNs

variable {F : Type} [Field F]

private theorem mvpoly_poly_val_le_lem_4 [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {p : Polynomial F} (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) {x : F}
    (hx : v.valuation F x ≤ 1) :
    v.valuation F (p.eval x) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine (v.valuation F).map_sum_le fun k _ => ?_
  rw [Valuation.map_mul, Valuation.map_pow]
  exact mul_le_one' (hp k) (pow_le_one' hx k)

private theorem abelian_heights_eq_lem_450 {d : ℕ} (f : CombinatoricsGraphPointsNs F d) (β a : F) (s : ℕ) :
    (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β s)).eval a =
      (f.apply^[s] ![a, 1]) 0 - β * (f.apply^[s] ![a, 1]) 1 := by
  simp [abs_eq_lem_1292 F d f s, mvpoly_poly_eq_lem_2026, mvpolyPolyDef_956]

private theorem abelian_heights_eq_lem_1722 {d : ℕ} (f : CombinatoricsGraphPointsNs F d) (a : F) (s : ℕ) :
    (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 s 1)).eval a = (f.apply^[s] ![a, 1]) 1 := by
  simp [abs_eq_lem_1292 F d f s, mvpoly_poly_eq_lem_2026]

private theorem abelian_heights_prop_of_poly_prime_spectrum_lem {d : ℕ} (f : CombinatoricsGraphPointsNs F d) (β : F) (i : ℕ)
    {P q a b : Polynomial F} (hq : polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) = P * q)
    (hab : a * polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) + b * polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 i 1) = 1)
    [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (ha : ∀ k, v.valuation F (a.coeff k) ≤ 1)
    (hb : ∀ k, v.valuation F (b.coeff k) ≤ 1) (hqv : ∀ k, v.valuation F (q.coeff k) ≤ 1)
    {x : F} (hx : v.valuation F x ≤ 1) (hPx : v.valuation F (P.eval x) < 1) :
    SchemesCurvesNs516 v β (f.apply^[i] ![x, 1]) := by
  have h_val_lt_hyp_40 : v.valuation F ((polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i)).eval x) < 1 := by
    rw [hq, Polynomial.eval_mul, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (mvpoly_poly_val_le_lem_4 hqv hx)).trans_lt hPx
  have h_step_hyp_31994 : 1 ≤ v.valuation F ((polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 i 1)).eval x) := by
    have h1 := congrArg (fun p => v.valuation F (p.eval x)) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, map_one] at h1
    have h2 := Valuation.map_add (v.valuation F) (a.eval x * (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i)).eval x)
      (b.eval x * (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 i 1)).eval x)
    rw [h1, le_max_iff, Valuation.map_mul, Valuation.map_mul] at h2
    rcases h2 with h | h
    · exact absurd h
        (not_le.2 ((mul_le_of_le_one_left' (mvpoly_poly_val_le_lem_4 ha hx)).trans_lt h_val_lt_hyp_40))
    · exact h.trans (mul_le_of_le_one_left' (mvpoly_poly_val_le_lem_4 hb hx))
  rw [SchemesCurvesNs516, ← abelian_heights_eq_lem_450, ← abelian_heights_eq_lem_1722]
  exact h_val_lt_hyp_40.trans_le h_step_hyp_31994

private theorem abelian_heights_not_of_poly_prime_spectrum_lem {d : ℕ} (f : CombinatoricsGraphPointsNs F d) (β : F) (s : ℕ)
    {P u w : Polynomial F} (huw : u * P + w * polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β s) = 1)
    [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1)
    (hB : ∀ k, v.valuation F ((polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 s 1)).coeff k) ≤ 1)
    {x : F} (hx : v.valuation F x ≤ 1) (hPx : v.valuation F (P.eval x) < 1) :
    ¬ SchemesCurvesNs516 v β (f.apply^[s] ![x, 1]) := by
  intro hm
  rw [SchemesCurvesNs516, ← abelian_heights_eq_lem_450, ← abelian_heights_eq_lem_1722] at hm
  have hT := hm.trans_le (mvpoly_poly_val_le_lem_4 hB hx)
  have key : v.valuation F (u.eval x * P.eval x +
      w.eval x * (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β s)).eval x) < 1 :=
    (v.valuation F).map_add_lt
      (by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_left' (mvpoly_poly_val_le_lem_4 hu hx)).trans_lt hPx)
      (by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_left' (mvpoly_poly_val_le_lem_4 hw hx)).trans_lt hT)
  rw [← Polynomial.eval_mul, ← Polynomial.eval_mul, ← Polynomial.eval_add, huw,
    Polynomial.eval_one, map_one] at key
  exact lt_irrefl _ key

private theorem exp_le_lem_82 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    2 * ((3 * g + 3) * (G (G (G g)) + 1)) * G (G (G g)) ≤ G^[8] g := by
  have h3 : G (G (G g)) ≤ G^[3] g := le_rfl
  have hc : ∀ j, 2 ≤ j → 3 ≤ G^[j] g := fun j hj =>
    le_trans (by norm_num) (hG.up (hG.core_arithmetic_le_lem_2840 g) hj)
  have h4 : 3 * g ≤ G^[4] g := hG.tensor_liouville_le_lem_8 (hc 3 (by norm_num)) (hG.core_arithmetic_le_lem_262 3 g)
  have h5 : 3 * g + 3 ≤ G^[5] g := hG.log_le_lem_14 h4 (hc 4 (by norm_num))
  have h_step_hyp_6076 : G (G (G g)) + 1 ≤ G^[5] g :=
    hG.log_le_lem_14 (hG.up h3 (by norm_num)) (le_trans (by norm_num) (hc 4 (by norm_num)))
  have h7 : 2 * ((3 * g + 3) * (G (G (G g)) + 1)) ≤ G^[7] g :=
    hG.tensor_liouville_le_lem_8 (le_trans (by norm_num) (hc 6 (by norm_num))) (hG.tensor_liouville_le_lem_8 h5 h_step_hyp_6076)
  exact hG.tensor_liouville_le_lem_8 h7 (hG.up h3 (by norm_num))

theorem abelian_heights_eq_lem_176 : IsAbelianHeightsEqPred220 := by
  intro G G' hL h_step_hyp_61488 hNe h_le_hyp_15188 hDiv h_step_hyp_30744 h_step_hyp_20032 g F _ _ d f β i P hd hf hβ hi hP
  classical
  have hG := hL.1
  have h_le_hyp_724 : G g ≤ G (G g) := (hG.core_arithmetic_le_lem_36 _).le
  have h_step_hyp_44150 : G (G g) ≤ G (G (G g)) := (hG.core_arithmetic_le_lem_36 _).le
  have hT : ∀ s ≤ i, MatrixLinearNs1500 (G g) (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β s)) ∧
      MatrixLinearNs1500 (G g) (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 s 1)) := fun s hs =>
    h_le_hyp_15188 g F d f β s hf hβ (hs.trans hi)
  have hPb : MatrixLinearNs1500 (G (G g)) P :=
    hDiv (G g) F _ P (hNe F d f β i hd) (hT i le_rfl).1 hP.1 hP.2.2.1
  obtain ⟨q, hq⟩ := hP.2.2.1
  have hqb : MatrixLinearNs1500 (G (G (G g))) q :=
    h_step_hyp_20032 (G (G g)) F P q hP.1.ne_zero hPb (by rw [← hq]; exact (hT i le_rfl).1.mono h_le_hyp_724)
  obtain ⟨a, b, ha, hb, hab⟩ := h_step_hyp_30744 (G g) F _ _ (hT i le_rfl).1 (hT i le_rfl).2
    (coprime_prop_lem_24 f β i)
  choose u w hu hw huw using fun s : Fin i =>
    h_step_hyp_30744 (G (G g)) F P _ hPb ((hT s s.2.le).1.mono h_le_hyp_724) (hP.2.2.2 s s.2)
  let L : Finset (Polynomial F) := {q, a, b} ∪ Finset.univ.image u ∪ Finset.univ.image w ∪
    Finset.univ.image fun s : Fin i => polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 s 1)
  have h_ne_zero_hyp_1758 : ∀ p ∈ L, MatrixLinearNs1500 (G (G (G g))) p := by
    intro p hp
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hp
    rcases hp with (((rfl | rfl | rfl) | ⟨s, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩
    · exact hqb
    · exact ha.mono h_step_hyp_44150
    · exact hb.mono h_step_hyp_44150
    · exact hu s
    · exact hw s
    · exact (hT s s.2.le).2.mono (h_le_hyp_724.trans h_step_hyp_44150)
  have h_card_le_hyp_368 : L.card ≤ 3 * g + 3 := by
    have himage {ι : Type} (e : Fin i → ι) [DecidableEq ι] :
        (Finset.univ.image e).card ≤ i :=
      Finset.card_image_le.trans (by simp)
    have h0 : ({q, a, b} : Finset (Polynomial F)).card ≤ 3 := Finset.card_le_three
    have h1 := himage u
    have h2 := himage w
    have h3 := himage fun s : Fin i => polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 s 1)
    calc L.card ≤ ({q, a, b} : Finset (Polynomial F)).card + (Finset.univ.image u).card +
          (Finset.univ.image w).card +
          (Finset.univ.image fun s : Fin i => polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 s 1)).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
      _ ≤ 3 * g + 3 := by omega
  set M := G (G (G g)) with hM
  let Y : Finset F := L.biUnion fun p => (Finset.range (M + 1)).image p.coeff
  have hY : ∀ y ∈ Y, ht y ≤ (M : ℝ) := by
    intro y hy
    obtain ⟨p, hp, k, -, rfl⟩ : ∃ p ∈ L, ∃ k ∈ Finset.range (M + 1), p.coeff k = y := by
      simpa [Y] using hy
    exact (h_ne_zero_hyp_1758 p hp).2 k
  have h_card_le_hyp_222 : Y.card ≤ (3 * g + 3) * (M + 1) :=
    (Finset.card_biUnion_le_card_mul L _ (M + 1) fun p _ =>
      Finset.card_image_le.trans (Finset.card_range _).le).trans
      (Nat.mul_le_mul_right _ h_card_le_hyp_368)
  obtain ⟨S, hS, h_eq_hyp_9568⟩ := h_step_hyp_61488 F Y M hY
  refine ⟨hPb.mono (hL.le (i := 2) le_rfl (by norm_num)), S, ?_, ?_⟩
  · have hN : 2 * Y.card * M ≤ G' g := hL.le
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h_card_le_hyp_222)).trans (exp_le_lem_82 hG g))
      (by norm_num)
    exact hS.trans (by exact_mod_cast hN)
  intro v core_arithmetic_eq_lem_15176 x hx hPx
  have hint : ∀ p ∈ L, ∀ k, v.valuation F (p.coeff k) ≤ 1 := by
    intro p hp k
    by_cases h0 : p.coeff k = 0
    · simp [h0]
    have hk : k ≤ M := (Polynomial.le_natDegree_of_ne_zero h0).trans (h_ne_zero_hyp_1758 p hp).1
    refine (h_eq_hyp_9568 v core_arithmetic_eq_lem_15176 _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2
      ⟨k, Finset.mem_range.2 (by omega), rfl⟩⟩) h0).le
  refine ⟨abelian_heights_prop_of_poly_prime_spectrum_lem f β i hq hab (hint a (by simp [L])) (hint b (by simp [L]))
    (hint q (by simp [L])) hx hPx, fun s hs => ?_⟩
  refine abelian_heights_not_of_poly_prime_spectrum_lem f β s (huw ⟨s, hs⟩) (hint _ ?_) (hint _ ?_) (hint _ ?_) hx hPx
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)

end Corollaries.AbelianHeightsNs156
