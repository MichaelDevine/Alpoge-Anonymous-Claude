import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic2.V.EffectiveForm PolynomialRingsNs966 MatrixLinearNs110

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private lemma artin_galois_prop_lem_1888 {n r : ℕ} {X : CoreArithmeticNs2252 n} {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.ConvexMeasureNs1988 s e) :
    X.ConvexMeasureNs1988 s' e :=
  ⟨he.1.trans h, fun i => artin_galois_prop_lem_3028 h (he.2 i)⟩

private lemma matrix_linear_prop_lem_1156 {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g')
    (hz : CoreArithmeticNs2844 g z) : CoreArithmeticNs2844 g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => artin_galois_prop_lem_3028 h (hw l), hg⟩

private lemma polynomial_rings_le_lem_1326 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.PolynomialRingsNs10 s) : Q.PolynomialRingsNs10 s' :=
  ⟨hQ.1.trans h, fun i => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h (hQ.2 i).1,
    fun S => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h ((hQ.2 i).2 S).1, witt_subspace_prop_of_mvpoly_poly_lem_190 h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma matrix_linear_prop_lem_1478 {Q : System} {n : ℕ} {X : CoreArithmeticNs2252 n} {x : Fin Q.N → X.K} {s s' : ℕ} (h : s ≤ s')
    (hx : Q.SchemesCurvesNs180 X s x) : Q.SchemesCurvesNs180 X s' x := by
  obtain ⟨hQ, mvpoly_poly_submodule_exists_lem_6, ⟨h1, h2, h3, h4, h5⟩, hz⟩ := hx
  refine ⟨polynomial_rings_le_lem_1326 h hQ, matrix_linear_prop_lem_1156 h mvpoly_poly_submodule_exists_lem_6, ⟨h1, h2, h3.trans (by exact_mod_cast h), h4, h5⟩, fun w hw => ?_⟩
  obtain ⟨hf, hd⟩ := hz w hw
  exact ⟨artin_galois_prop_lem_1888 h hf, fun p hp => (hd p hp).imp fun a ha => ⟨artin_galois_prop_lem_3028 h ha.1, ha.2⟩⟩

private lemma witt_subspace_prop_lem_702 {Q : System} {n : ℕ} {X : CoreArithmeticNs2252 n} {x : Fin Q.N → X.K} {s s' m j L : ℕ} {f : X.K}
    (h : s' ≤ s) (hf : Q.AbelianHeightsNs520 X x s m j L f) : Q.AbelianHeightsNs520 X x s' m j L f := by
  intro p a ha hp convex_measure_prop_lem_1812
  obtain ⟨h1, h2⟩ := hf p a ha hp (artin_galois_prop_lem_3028 h convex_measure_prop_lem_1812)
  exact ⟨fun r t ht hb => h1 r t (artin_galois_prop_lem_1888 h ht) hb, h2⟩

private lemma witt_subspace_prop_lem_662 {n : ℕ} {X : CoreArithmeticNs2252 n} {E : Type} [Field E] {z : ArtinGaloisDefsNs6 X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.ArtinGaloisNs1996 z e) : X.ArtinGaloisNs1996 z e' :=
  fun f hf => hz f (artin_galois_prop_lem_3028 h hf)

private lemma witt_subspace_prop_lem_50 {n : ℕ} {X : CoreArithmeticNs2252 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : ArtinGaloisDefsNs6 X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, core_arithmetic_eq_lem_15176, r, w, hw, hg, ha⟩ := hz
  exact ⟨hn.trans h, core_arithmetic_eq_lem_15176, r, w, artin_galois_prop_lem_1888 h hw, hg, ha⟩

private lemma witt_subspace_le_lem_784 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private lemma discr_log_abs_le_lem_54 {G G' : ℕ → ℕ} (hG : Lift G G') {s s₁ k : ℕ} (hs₁ : s₁ ≤ G s) (hk : k ≤ G (s₁ + 1)) :
    G (s₁ + k + G (s₁ + 1)) ≤ G (G (s₁ + k + G (s₁ + 1))) ∧ G (G (s₁ + k + G (s₁ + 1))) ≤ G' s := by
  have hmono := hG.1.1
  have hle := witt_subspace_le_lem_784 hG.1
  refine ⟨by have := hle (G (s₁ + k + G (s₁ + 1))); omega, ?_⟩
  have h1 : s₁ + 1 ≤ G (G s) := by have := hle (G s); omega
  have h2 : G (s₁ + 1) ≤ G (G (G s)) := hmono h1
  have h3 : G s ≤ G (G (G s)) := by have := hle (G s); have := hle (G (G s)); omega
  have h4 : s₁ + k + G (s₁ + 1) ≤ G (G (G (G s))) := by have := hle (G (G (G s))); omega
  have h5 : G (G (s₁ + k + G (s₁ + 1))) ≤ G (G (G (G (G (G s))))) := hmono (hmono h4)
  have core_arithmetic_eq_lem_23628 : G^[6] s ≤ G^[99] s := by
    have coreArithmeticDef_2274 : id ≤ G := fun b => by have := hle b; simp only [id]; omega
    have := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 93 (G^[6] s)
    rw [id, ← Function.iterate_add_apply] at this
    exact this
  exact h5.trans (core_arithmetic_eq_lem_23628.trans (hG.2 s))


private lemma ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] {z : ArtinGaloisDefsNs6 K F} {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [ArtinGaloisDefsNs6.val, h]

private lemma ArtinGaloisDefsNs6.artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] {z : ArtinGaloisDefsNs6 K F} {y y' : K} (h : y ∈ z.A)
    (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 (z.A.mul_mem h h'), ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 h, ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 h', ← map_mul]
  rfl

private lemma ArtinGaloisDefsNs6.artin_galois_eq_zero_lem_8 {K F : Type} [Field K] [Field F] {z : ArtinGaloisDefsNs6 K F} {y : K} (h : y ∈ z.A) (k : ℕ) :
    z.val (y ^ k) = z.val y ^ k := by
  rw [ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 (z.A.pow_mem h k), ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 h, ← map_pow]
  rfl

private lemma ArtinGaloisDefsNs6.tensor_liouville_eq_zero_lem_2 {K F : Type} [Field K] [Field F] (z : ArtinGaloisDefsNs6 K F) : z.val 1 = 1 := by
  rw [ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 z.A.one_mem, ← map_one z.φ]
  rfl

private lemma ArtinGaloisDefsNs6.artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : ArtinGaloisDefsNs6 K F) : z.val 0 = 0 := by
  rw [ArtinGaloisDefsNs6.polynomial_rings_eq_lem_4206 z.A.zero_mem, ← map_zero z.φ]
  rfl

private lemma System.witt_subspace_mem_of_witt_lem {Q : System} {K F : Type} [Field K] [Field F] {z : ArtinGaloisDefsNs6 K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : Q.pow x p ∈ z.A := by
  unfold System.pow
  split_ifs
  · exact z.A.pow_mem h _
  · exact z.A.zero_mem

private lemma System.artin_galois_eq_zero_lem_8 {Q : System} {K F : Type} [Field K] [Field F] {z : ArtinGaloisDefsNs6 K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : z.val (Q.pow x p) = Q.pow (z.val ∘ x) p := by
  unfold System.pow
  split_ifs
  · exact ArtinGaloisDefsNs6.artin_galois_eq_zero_lem_8 h _
  · exact ArtinGaloisDefsNs6.artin_galois_eq_zero_lem_6 z

private lemma Place.core_arithmetic_eq_lem_204 (hPL : WittSubspaceNs188) {E : Type} [Field E] [NumberField E] (w : Place E) (y : E) (k : ℕ) :
    w.norm (y ^ k) = w.norm y ^ k := by
  induction k with
  | zero =>
    have h₁ : w.norm 1 = w.norm 1 * w.norm 1 := by simpa using ((hPL E).1 w 1 1).1
    have h₂ : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hPL E).1 w 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h₂ (by rw [mul_one, ← h₁])
  | succ k ih => rw [pow_succ, ((hPL E).1 w _ _).1, ih, pow_succ]

private lemma witt_subspace_eq_of_fin_place_lem_70 (hPL : WittSubspaceNs188) {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
    {W N : ℕ} (hW : 0 < W) (h_le_hyp_8788 : W ∣ N) (hN : v (N : E) = 1) : v (W : E) = 1 := by
  obtain ⟨c, rfl⟩ := h_le_hyp_8788
  have witt_subspace_eq_zero_lem_174 : ∀ y : E, v y = 0 ↔ y = 0 := fun y => ((hPL E).1 (Sum.inr v) y 0).2.2.2.1
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      rw [mul_zero, Nat.cast_zero, (witt_subspace_eq_zero_lem_174 0).2 rfl] at hN
      exact absurd hN zero_ne_one
    · exact h
  have h_eq_hyp_9320 := (hPL E).2.1 (Sum.inr v) ⟨W, hW⟩ ⟨c, hc⟩
  have hc1 := ((hPL E).2.1 (Sum.inr v) ⟨c, hc⟩ ⟨c, hc⟩).1
  have hb : Place.bound (Sum.inr v : Place E) (⟨W, hW⟩ * ⟨c, hc⟩) = 1 := by
    have he : (((⟨W, hW⟩ * ⟨c, hc⟩ : ℕ+) : ℕ) : E) = ((W * c : ℕ) : E) := rfl
    simp only [Place.bound, Place.norm]
    rw [he, hN, inv_one, max_self]
  rw [h_eq_hyp_9320.2.1] at hb
  have val_fld_3716 : Place.bound (Sum.inr v : Place E) ⟨W, hW⟩ = 1 := by nlinarith [h_eq_hyp_9320.1]
  simp only [Place.bound, Place.norm, PNat.mk_coe] at val_fld_3716
  have hpos : 0 < v (W : E) := lt_of_le_of_ne (((hPL E).1 (Sum.inr v) (W : E) 0).2.2.1)
    (fun h => (Nat.cast_ne_zero.2 hW.ne') ((witt_subspace_eq_zero_lem_174 _).1 h.symm))
  have h₁ : v (W : E) ≤ 1 := (le_max_left _ _).trans val_fld_3716.le
  have h₂ : (v (W : E))⁻¹ ≤ 1 := (le_max_right _ _).trans val_fld_3716.le
  exact le_antisymm h₁ ((inv_le_one₀ hpos).1 h₂)

private lemma log_sum_le_of_prime_lem_58 (hPL : WittSubspaceNs188) {E : Type} [Field E] [NumberField E] {k : ℕ} (P A : Place E → E) (φ : E)
    (h : Fin (k + 1) → E) (T : Set (Place E)) (L j : ℕ) (c : ℝ) (hT : T.Finite) (hP : ∀ w, P w ≠ 0)
    (hA : ∀ w, A w ≠ 0) (hφ : φ ≠ 0) (hh : h 0 = 1) (hle : ∀ (w : Place E) i, w.norm (h i) ≤ w.norm (P w))
    (hout : ∀ w ∉ T, w.norm (P w) = 1 ∧ w.norm (A w) = 1) (hL : 1 ≤ L)
    (hV : ∑ᶠ w : Place E, log (w.norm (P w ^ L * A w ^ j * φ)) ≤ c + logHeight h) :
    j * (∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v)))) ≤ c := by
  have h_eq_hyp_3500 := hPL E
  have hmul : ∀ (w : Place E) (x y : E), w.norm (x * y) = w.norm x * w.norm y := fun w x y => (h_eq_hyp_3500.1 w x y).1
  have hpos : ∀ (w : Place E) (x : E), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (h_eq_hyp_3500.1 w x x).2.2.1 (fun h' => hx ((h_eq_hyp_3500.1 w x x).2.2.2.1.1 h'.symm))
  have matrix_linear_le_lem_796 : ∀ w : Place E, w.norm 1 = 1 := by
    intro w
    have h₁ := (h_eq_hyp_3500.1 w 1 1).1
    rw [one_mul] at h₁
    exact (mul_left_cancel₀ (hpos w 1 one_ne_zero).ne' (by rw [mul_one]; exact h₁)).symm
  have hsplit : ∀ w : Place E, log (w.norm (P w ^ L * A w ^ j * φ)) =
      L * log (w.norm (P w)) + j * log (w.norm (A w)) + log (w.norm φ) := by
    intro w
    have h₁ := hpos w _ (hP w)
    have h₂ := hpos w _ (hA w)
    have h₃ := hpos w _ hφ
    rw [hmul, hmul, Place.core_arithmetic_eq_lem_204 hPL, Place.core_arithmetic_eq_lem_204 hPL, Real.log_mul (by positivity) h₃.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h_eq_hyp_538 : (Function.support fun w : Place E => log (w.norm (P w))) ⊆ T := by
    intro w hw
    by_contra h_mem_hyp_3222
    exact hw (by simp [(hout w h_mem_hyp_3222).1])
  have h_step_hyp_25766 : (Function.support fun w : Place E => log (w.norm (A w))) ⊆ T := by
    intro w hw
    by_contra h_mem_hyp_3222
    exact hw (by simp [(hout w h_mem_hyp_3222).2])
  have he : (Function.support fun w : Place E => log (w.norm φ)).Finite := by
    refine ((h_eq_hyp_3500.2.2.1 φ hφ).1).subset fun w hw => ?_
    intro h₁
    exact hw (by simp [h₁])
  have hg : (Function.support fun w : Place E => log (w.norm (P w))).Finite := hT.subset h_eq_hyp_538
  have ha : (Function.support fun w : Place E => log (w.norm (A w))).Finite := hT.subset h_step_hyp_25766
  have h0 : h ≠ 0 := fun h₀ => by
    have := congrFun h₀ 0
    rw [hh] at this
    exact one_ne_zero this
  have hH : logHeight h = ∑ᶠ w : Place E, log (⨆ i, w.norm (h i)) := h_eq_hyp_3500.2.2.2.2 (Fin (k + 1)) h h0
  have hbdd : ∀ w : Place E, BddAbove (Set.range fun i => w.norm (h i)) := fun w => (Set.finite_range _).bddAbove
  have h_step_hyp_10668 : ∀ w : Place E, 1 ≤ ⨆ i, w.norm (h i) := fun w => by
    have := le_ciSup (hbdd w) 0
    rwa [hh, matrix_linear_le_lem_796] at this
  have h_eq_hyp_7700 : ∀ w : Place E, log (⨆ i, w.norm (h i)) ≤ log (w.norm (P w)) := fun w =>
    Real.log_le_log (by linarith [h_step_hyp_10668 w]) (ciSup_le fun i => hle w i)
  have h_ne_zero_hyp_280 : ∀ w : Place E, 0 ≤ log (⨆ i, w.norm (h i)) := fun w => Real.log_nonneg (h_step_hyp_10668 w)
  have hg0 : ∀ w : Place E, 0 ≤ log (w.norm (P w)) := fun w => (h_ne_zero_hyp_280 w).trans (h_eq_hyp_7700 w)
  have hHs : (Function.support fun w : Place E => log (⨆ i, w.norm (h i))).Finite := by
    refine hg.subset fun w hw => ?_
    intro h₁
    exact hw (le_antisymm ((h_eq_hyp_7700 w).trans_eq h₁) (h_ne_zero_hyp_280 w))
  have h_sum_hyp_160 : ∑ᶠ w : Place E, log (⨆ i, w.norm (h i)) ≤ ∑ᶠ w : Place E, log (w.norm (P w)) :=
    finsum_le_finsum hHs hg h_eq_hyp_7700
  have h_sum_le_hyp_122 : 0 ≤ ∑ᶠ w : Place E, log (w.norm (P w)) := finsum_nonneg hg0
  have he0 : ∑ᶠ w : Place E, log (w.norm φ) = 0 := (h_eq_hyp_3500.2.2.1 φ hφ).2
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (r : ℝ) (u : Place E → ℝ), u.support.Finite → (Function.support fun w => r * u w).Finite :=
    fun r u hu => hu.subset (Function.support_mul_subset_right (fun _ => r) u)
  simp_rw [hsplit] at hV
  rw [finsum_add_distrib (((polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ hg).union (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ ha)).subset (Function.support_add _ _)) he,
    finsum_add_distrib (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ hg) (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ ha),
    ← mul_finsum, ← mul_finsum, he0, hH] at hV
  have h_step_hyp_54720 : ∑ᶠ w : Place E, log (w.norm (P w)) ≤ L * ∑ᶠ w : Place E, log (w.norm (P w)) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hsum : ∑ᶠ w : Place E, log (w.norm (A w)) =
      ∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v))) := by
    rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
      finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (ha.subset Set.inter_subset_right)
        (ha.subset Set.inter_subset_right), finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective,
      finsum_eq_sum_of_fintype]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show log (v (A (.inl v)) ^ v.mult) = _
    rw [Real.log_pow]
  rw [← hsum]
  linarith

private lemma witt_subspace_le_lem_1040 {s t m j : ℕ} {d K C C' σ : ℝ} (primeSpectrumIdealPrimeDef : s + 1 ≤ t) (h_le_hyp_3750 : t * m ≤ (t + 1) * j) (hj : 0 < j)
    (hd : 1 ≤ d) (hK : 0 ≤ K) (hC : C ≤ C') (hC' : 0 ≤ C') (h : j * σ ≤ m * (d * K) + C) :
    σ ≤ d * ((1 + 1 / (s + 1)) * K + C') := by
  have log_height_abs_le_lem : (s + 1) * m ≤ (s + 2) * j := by
    by_contra hc
    push Not at hc
    have h1 : (s + 1) * (t * m) ≤ (s + 1) * ((t + 1) * j) := Nat.mul_le_mul_left _ h_le_hyp_3750
    nlinarith
  have hs : (0 : ℝ) < s + 1 := by positivity
  have h_le_hyp_10940 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm : (m : ℝ) ≤ j * (1 + 1 / (s + 1)) := by
    have : ((s : ℝ) + 1) * m ≤ (s + 2) * j := by exact_mod_cast log_height_abs_le_lem
    have e : (j : ℝ) * (1 + 1 / (s + 1)) = j * (s + 2) / (s + 1) := by field_simp; ring
    rw [e, le_div_iff₀ hs]
    linarith
  have h_det_mem_hyp : 0 ≤ d * K := mul_nonneg (by linarith) hK
  have h2 : (j : ℝ) * σ ≤ j * ((1 + 1 / (s + 1)) * (d * K) + C') := by
    have := mul_le_mul_of_nonneg_right hm h_det_mem_hyp
    nlinarith
  have h3 : σ ≤ (1 + 1 / (s + 1)) * (d * K) + C' := le_of_mul_le_mul_left h2 (by linarith)
  nlinarith

theorem witt_subspace_eq_lem_818 : IsWittSubspaceEqPred844 := by
  classical
  intro hPL h_step_hyp_36616 G G' h_step_hyp_58680 h_step_hyp_42124 h_step_hyp_22432 h_subset_hyp_122 h_step_hyp_7826 h_step_hyp_52250 h_mem_hyp_4116 s n Q X F E _ _ _ _ _ _ z x S hQ hQF hR h_step_hyp_61058 IsPolyCoeffNatDegLePred6
    h_step_hyp_20206 hS h_step_hyp_44314 h_step_hyp_58940
  have hR₀ := hR
  obtain ⟨hQs, mvpoly_poly_submodule_exists_lem_6, ⟨matrix_linear_exists_lem_288, -, -, ⟨p₀, h_step_hyp_2742, h_step_hyp_18960⟩, hτ⟩, hfm⟩ := hR
  obtain ⟨s₁, hss₁, h_step_hyp_61002, h_ne_zero_hyp_538⟩ := h_step_hyp_52250 s
  obtain ⟨m, j, L, f, hm, hj, hL, h_step_hyp_31972, h_step_hyp_59128, core_arithmetic_eq_zero_lem_46, h_step_hyp_27514, h_step_hyp_7254⟩ :=
    h_step_hyp_7826 (s₁ + 1) n Q X x hQ hQF (matrix_linear_prop_lem_1478 (by omega) hR₀)
  have h_step_hyp_55906 : Q.AbelianHeightsNs520 X x s₁ m j L f := witt_subspace_prop_lem_702 (by omega) h_step_hyp_7254
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = s₁ + (j + L) + G (s₁ + 1) := ⟨_, rfl⟩
  obtain ⟨h_le_hyp_6082, h_step_hyp_418⟩ := discr_log_abs_le_lem_54 h_step_hyp_58680 h_step_hyp_61002 (k := j + L) (by omega)
  rw [← hs₂] at h_le_hyp_6082 h_step_hyp_418
  have h_le_hyp_15384 : s₂ ≤ G s₂ := by have := witt_subspace_le_lem_784 h_step_hyp_58680.1 s₂; omega
  have h_step_hyp_52100 : X.ArtinGaloisNs1996 z (G s₂) := witt_subspace_prop_lem_662 (h_le_hyp_6082.trans h_step_hyp_418) h_step_hyp_20206
  have h_step_hyp_20752 : X.ArtinGaloisNs1996 z (G (G s₂)) := witt_subspace_prop_lem_662 h_step_hyp_418 h_step_hyp_20206
  have h_le_hyp_15120 : s ≤ s₂ := by omega
  have hn : n ≤ s := mvpoly_poly_submodule_exists_lem_6.2.1
  have hW : Q.W ≤ s := by have := hQs.1; omega
  have h_prod_ne_zero_hyp_6 : 0 < Q.W := hQ.weights.1
  have hbase : (Q.base, x) ∈ Q.forms x := (hQ.point X.K x matrix_linear_exists_lem_288).1
  have hxs : ∀ p, AlgOfSize s X.τ (x p) := fun p => (hfm _ hbase).1.2 p
  have hfs₂ : AlgOfSize s₂ X.τ f := artin_galois_prop_lem_3028 (by omega) h_step_hyp_27514
  have h_iff_hyp_24 : ∀ y, AlgOfSize s₂ X.τ y → y ∈ z.A := fun y hy => h_step_hyp_52100 y (artin_galois_prop_lem_3028 h_le_hyp_15384 hy)
  have hxA : ∀ p, x p ∈ z.A := fun p => h_iff_hyp_24 _ (artin_galois_prop_lem_3028 h_le_hyp_15120 (hxs p))
  have h_step_hyp_8582 : ∀ y, y ≠ 0 → AlgOfSize s₂ X.τ y → z.val y ≠ 0 :=
    fun y hy core_arithmetic_eq_lem_9086 => ((h_subset_hyp_122 s₂ n X E z (by omega) h_step_hyp_52100).2.1 y hy core_arithmetic_eq_lem_9086).1
  have h_le_hyp_2962 : Q.pow x p₀ = 1 := by simp [System.pow, h_step_hyp_2742, h_step_hyp_18960]
  have h_ne_zero_hyp_930 : ∀ p, Q.pow x p ≠ 0 → z.val (Q.pow x p) ≠ 0 := by
    intro p hp
    rw [System.artin_galois_eq_zero_lem_8 (hxA p)]
    unfold System.pow at hp ⊢
    split_ifs at hp ⊢
    · rcases eq_or_ne (x p) 0 with h0 | h0
      · rw [h0] at hp
        rw [Function.comp_apply, h0, ArtinGaloisDefsNs6.artin_galois_eq_zero_lem_6]
        have hk : Q.W / (Q.wt p).toNat = 0 := by
          by_contra hk
          exact hp (zero_pow hk)
        rw [hk, pow_zero]
        exact one_ne_zero
      · exact pow_ne_zero _ (h_step_hyp_8582 _ h0 (artin_galois_prop_lem_3028 h_le_hyp_15120 (hxs p)))
    · exact absurd rfl hp
  have h_step_hyp_32686 : ∀ w : Place E, w.norm 0 = 0 := fun w => ((hPL E).1 w 0 0).2.2.2.1.2 rfl
  have h_mem_hyp_3572 : ∀ w : Place E, ∃ p, Q.pow x p ≠ 0 ∧
      ∀ p', w.norm (z.val (Q.pow x p')) ≤ w.norm (z.val (Q.pow x p)) := by
    intro w
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun p => Q.pow x p ≠ 0)
      (fun p => w.norm (z.val (Q.pow x p))) ⟨p₀, by simp [h_le_hyp_2962]⟩
    refine ⟨p, (Finset.mem_filter.1 hp).2, fun p' => ?_⟩
    by_cases hp' : Q.pow x p' = 0
    · rw [hp', ArtinGaloisDefsNs6.artin_galois_eq_zero_lem_6, h_step_hyp_32686]
      exact ((hPL E).1 w _ 0).2.2.1
    · exact hmax p' (by simp [hp'])
  choose p hp0 h_step_hyp_17222 using h_mem_hyp_3572
  obtain ⟨N, h_dvd_hyp_42, h_step_hyp_9568⟩ := h_mem_hyp_4116 (G s₂)
  have h_le_hyp_8788 : Q.W ∣ N := (Nat.dvd_factorial h_prod_ne_zero_hyp_6 (hW.trans (h_le_hyp_15120.trans h_le_hyp_15384))).trans h_dvd_hyp_42
  have h_ne_zero_hyp_726 := fun q (hq : Q.pow x q ≠ 0) => h_ne_zero_hyp_538 s₂ n m j L Q X F E z x f q hQ hR₀ h_step_hyp_55906 (by omega) core_arithmetic_eq_zero_lem_46 hfs₂
    h_step_hyp_52100 h_step_hyp_44314 hq
  have hinf : ∀ v : InfinitePlace E, ∃ a, AlgOfSize s X.τ a ∧ Q.WittSubspaceWeightNs2 (z.val ∘ x) v.1 (z.val a) ∧
      X.ArtinGaloisNs1958 X.CoreArithmeticNs2582 z.val (.inl v) (G s₂) m (Q.pow x (p (.inl v)) ^ L * a ^ j * f) :=
    fun v => (h_ne_zero_hyp_726 (p (.inl v)) (hp0 _)).1 v
  have hfin : ∀ v : FinitePlace E, ∃ a, AlgOfSize s X.τ a ∧ Q.WittSubspaceWeightNs2 (z.val ∘ x) v.1 (z.val a) ∧
      ((v ∈ InjSurjStruct E S ∨ v (N : E) ≠ 1) →
        X.ArtinGaloisNs1958 X.CoreArithmeticNs2582 z.val (.inr v) (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) ∧
      (v ∉ InjSurjStruct E S → v (N : E) = 1 → X.IsSubmoduleNeZeroPred4 z F v (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) := by
    intro v
    obtain ⟨diff_on_diff_exists_lem_8, hreg⟩ := (h_ne_zero_hyp_726 (p (.inr v)) (hp0 _)).2 v
    by_cases core_arithmetic_eq_lem_15176 : v ∉ InjSurjStruct E S ∧ v (N : E) = 1
    · obtain ⟨a, ha, hab, matrix_linear_eq_zero_lem_1486⟩ := hreg (h_step_hyp_58940 v core_arithmetic_eq_lem_15176.1 (witt_subspace_eq_of_fin_place_lem_70 hPL v h_prod_ne_zero_hyp_6 h_le_hyp_8788 core_arithmetic_eq_lem_15176.2))
      exact ⟨a, ha, hab, fun h => h.elim (fun h' => absurd h' core_arithmetic_eq_lem_15176.1) (fun h' => absurd core_arithmetic_eq_lem_15176.2 h'),
        fun _ _ => matrix_linear_eq_zero_lem_1486⟩
    · obtain ⟨a, ha, hab, matrix_linear_ne_zero_lem_686⟩ := diff_on_diff_exists_lem_8
      exact ⟨a, ha, hab, fun _ => matrix_linear_ne_zero_lem_686, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ core_arithmetic_eq_lem_15176⟩
  choose polynomial_rings_eq_lem_3548 h_step_hyp_37736 h_step_hyp_44690 h_step_hyp_31466 using hinf
  choose artinGaloisDef_1592 h_step_hyp_21696 h_step_hyp_33502 h_step_hyp_35040 h_step_hyp_18822 using hfin
  let a : Place E → X.K := Sum.elim polynomial_rings_eq_lem_3548 artinGaloisDef_1592
  have haS : ∀ w, AlgOfSize s X.τ (a w) := fun w => by cases w <;> simp [a, h_step_hyp_37736, h_step_hyp_21696]
  have ha0 : ∀ w, z.val (a w) ≠ 0 := fun w => by
    cases w with
    | inl v => exact (h_step_hyp_44690 v).1
    | inr v => exact (h_step_hyp_33502 v).1
  have h_le_hyp_12114 : ∀ w, a w ∈ z.A := fun w => h_iff_hyp_24 _ (artin_galois_prop_lem_3028 h_le_hyp_15120 (haS w))
  let C : Set X.K := {y | y ≠ 0 ∧ AlgOfSize s₂ X.τ y}
  let B : ArtinGaloisNs758 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hC : C.Finite := ((h_step_hyp_22432 B s₂ (by simp [B]; omega)).1).subset fun y hy => hy.2
  let T : Set (Place E) := ⋃ y ∈ C, {w : Place E | w.norm (z.val y) ≠ 1}
  have hT : T.Finite := hC.biUnion fun y hy => ((hPL E).2.2.1 (z.val y) (h_step_hyp_8582 y hy.1 hy.2)).1
  have hunit : ∀ w ∉ T, ∀ y, y ≠ 0 → AlgOfSize s₂ X.τ y → w.norm (z.val y) = 1 := by
    intro w hw y hy core_arithmetic_eq_lem_9086
    by_contra h
    exact hw (Set.mem_biUnion (x := y) ⟨hy, core_arithmetic_eq_lem_9086⟩ h)
  have hout : ∀ w ∉ T, w.norm (z.val (Q.pow x (p w))) = 1 ∧ w.norm (z.val (a w)) = 1 := by
    intro w hw
    refine ⟨?_, hunit w hw _ (fun h => ha0 w (by rw [h, ArtinGaloisDefsNs6.artin_galois_eq_zero_lem_6])) (artin_galois_prop_lem_3028 h_le_hyp_15120 (haS w))⟩
    have hq := hp0 w
    rw [System.artin_galois_eq_zero_lem_8 (hxA _)]
    unfold System.pow at hq ⊢
    split_ifs at hq ⊢
    · rw [Place.core_arithmetic_eq_lem_204 hPL]
      rcases eq_or_ne (x (p w)) 0 with h0 | h0
      · rw [h0] at hq
        rw [Function.comp_apply, h0, ArtinGaloisDefsNs6.artin_galois_eq_zero_lem_6]
        have hk : Q.W / (Q.wt (p w)).toNat = 0 := by
          by_contra hk
          exact hq (zero_pow hk)
        rw [hk, pow_zero]
      · rw [Function.comp_apply, hunit w hw _ h0 (artin_galois_prop_lem_3028 h_le_hyp_15120 (hxs _)), one_pow]
    · exact absurd rfl hq
  have hfA : f ∈ z.A := h_iff_hyp_24 f hfs₂
  let b : Place E → X.K := fun w => Q.pow x (p w) ^ L * a w ^ j * f
  have hb : ∀ w, z.val (b w) = z.val (Q.pow x (p w)) ^ L * z.val (a w) ^ j * z.val f := by
    intro w
    have h₁ := z.A.pow_mem (System.witt_subspace_mem_of_witt_lem (hxA (p w))) L
    have h₂ := z.A.pow_mem (h_le_hyp_12114 w) j
    rw [ArtinGaloisDefsNs6.artin_galois_mem_lem_24 (z.A.mul_mem h₁ h₂) hfA, ArtinGaloisDefsNs6.artin_galois_mem_lem_24 h₁ h₂, ArtinGaloisDefsNs6.artin_galois_eq_zero_lem_8 (System.witt_subspace_mem_of_witt_lem (hxA (p w))),
      ArtinGaloisDefsNs6.artin_galois_eq_zero_lem_8 (h_le_hyp_12114 w)]
  have h_supp_eq_hyp_14 : {w : Place E | w.norm (z.val (b w)) ≠ 1}.Finite := by
    refine hT.subset fun w hw => ?_
    by_contra h_mem_hyp_3222
    apply hw
    rw [hb w, ((hPL E).1 w _ _).1, ((hPL E).1 w _ _).1, Place.core_arithmetic_eq_lem_204 hPL, Place.core_arithmetic_eq_lem_204 hPL,
      (hout w h_mem_hyp_3222).1, (hout w h_mem_hyp_3222).2, hunit w h_mem_hyp_3222 f core_arithmetic_eq_zero_lem_46 hfs₂]
    simp
  have hV := h_step_hyp_9568 n m X F E z S b (witt_subspace_prop_lem_50 (by omega) h_step_hyp_61058) hm (by omega) (by omega) h_step_hyp_20752 hS h_supp_eq_hyp_14
    (fun v => h_step_hyp_31466 v) (fun v => ⟨h_step_hyp_35040 v, h_step_hyp_18822 v⟩)
  simp_rw [hb] at hV
  unfold CoreArithmeticNs2252.height_2 at hV
  have h_norm_lt_hyp_26 := log_sum_le_of_prime_lem_58 hPL (fun w => z.val (Q.pow x (p w))) (fun w => z.val (a w)) (z.val f)
    (Fin.cons 1 (z.val ∘ X.τ)) T L j
    (m * (finrank F E * (primeSum S + log |(discr F : ℝ)|)) + G (G s₂)) hT (fun w => h_ne_zero_hyp_930 _ (hp0 w)) ha0
    (h_step_hyp_8582 f core_arithmetic_eq_zero_lem_46 hfs₂) rfl (fun w i => by
      refine Fin.cases ?_ (fun l => ?_) i
      · rw [Fin.cons_zero, ← ArtinGaloisDefsNs6.tensor_liouville_eq_zero_lem_2 z, ← h_le_hyp_2962]
        exact h_step_hyp_17222 w p₀
      · obtain ⟨q, hq⟩ := hτ l
        rw [Fin.cons_succ, Function.comp_apply, ← hq]
        exact h_step_hyp_17222 w q) hout hL (by linarith)
  refine ⟨fun v => z.val (polynomial_rings_eq_lem_3548 v), fun v => z.val (artinGaloisDef_1592 v), h_step_hyp_44690, h_step_hyp_33502, ?_, ?_⟩
  · refine (hT.preimage Sum.inr_injective.injOn).subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    exact core_arithmetic_eq_lem_15176 (hout (.inr v) h).2
  · have hd : (1 : ℝ) ≤ finrank F E := by exact_mod_cast Module.finrank_pos
    have hK : 0 ≤ primeSum S + log |(discr  F : ℝ)| := by
      refine add_nonneg (h_step_hyp_36616.1 F S S).1 (Real.log_nonneg ?_)
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    exact witt_subspace_le_lem_1040 (t := s₁ + 1) (by omega) h_step_hyp_59128 hj hd hK (by exact_mod_cast h_step_hyp_418) (Nat.cast_nonneg _) h_norm_lt_hyp_26

end Arithmetic2.MilnorWood.Cone
