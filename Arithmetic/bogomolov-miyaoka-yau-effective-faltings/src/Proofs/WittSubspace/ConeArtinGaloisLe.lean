import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic2.V.EffectiveForm PolynomialRingsNs966 MatrixLinearNs110

private theorem artin_galois_le_lem_3516 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem witt_subspace_le_lem_510 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b.factorial ≤ G b :=
  (Nat.factorial_le_pow b).trans ((Nat.pow_le_pow_left (by omega) b).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)))

private theorem core_arithmetic_le_lem_76 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (s : ℕ) : G^[k] s ≤ G' s :=
  (hL.1.1.monotone_iterate_of_le_map (by have := artin_galois_le_lem_3516 hL.1 s; omega) hk).trans (hL.2 s)

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem polynomial_rings_prop_lem_384 {n : ℕ} {X : CoreArithmeticNs2252 n} {E : Type} [Field E] {z : ArtinGaloisDefsNs6 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.ArtinGaloisNs1996 z e') : X.ArtinGaloisNs1996 z e :=
  fun f hf => hz f (artin_galois_prop_lem_3028 h hf)

private theorem artin_galois_prop_lem_1888 {n r : ℕ} {X : CoreArithmeticNs2252 n} {s s' : ℕ} {e : Fin r → X.K} (h : s ≤ s') (he : X.ConvexMeasureNs1988 s e) :
    X.ConvexMeasureNs1988 s' e :=
  ⟨he.1.trans h, fun i => artin_galois_prop_lem_3028 h (he.2 i)⟩

private theorem witt_subspace_prop_lem_50 {n : ℕ} {X : CoreArithmeticNs2252 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : ArtinGaloisDefsNs6 X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := hz
  exact ⟨hn.trans h, hτ, r, w, artin_galois_prop_lem_1888 h hw, hgen, hadj⟩

private theorem witt_subspace_prop_lem_444 {n : ℕ} {X : CoreArithmeticNs2252 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : ArtinGaloisDefsNs6 X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : CoreArithmeticNs2844 s' X.τ := by
  obtain ⟨hn, -, r, w, ⟨hr, hw⟩, hgen, -⟩ := hz
  exact ⟨X.basis.1, hn.trans h, r, hr.trans h, w, fun l => artin_galois_prop_lem_3028 h (hw l), hgen⟩

private theorem core_arithmetic_eq_lem_20890 {n : ℕ} {X : CoreArithmeticNs2252 n} {E : Type} [Field E] [NumberField E]
    {P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop} {val : X.K → E} {w : Place E} {s s' m : ℕ} {b : X.K}
    (h : s ≤ s') (hb : X.ArtinGaloisNs1958 P val w s m b) : X.ArtinGaloisNs1958 P val w s' m b := by
  obtain ⟨polynomial_rings_eq_lem_496, hbs, r, t, ht, h_step_hyp_57022, hP⟩ := hb
  exact ⟨polynomial_rings_eq_lem_496, artin_galois_prop_lem_3028 h hbs, r, t, artin_galois_prop_lem_1888 h ht, h_step_hyp_57022, hP⟩

private theorem witt_subspace_prop_of_fin_place_lem_26 {n : ℕ} {X : CoreArithmeticNs2252 n} {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
    {z : ArtinGaloisDefsNs6 X.K E} {v : FinitePlace E} {s s' m : ℕ} {b : X.K} (h : s ≤ s') (hb : X.IsSubmoduleNeZeroPred4 z F v s m b) :
    X.IsSubmoduleNeZeroPred4 z F v s' m b := by
  obtain ⟨Y, ι, r, w, b', hι, hw, hgen, h_step_hyp_50286, hb', hat⟩ := hb
  exact ⟨Y, ι, r, w, b', hι, artin_galois_prop_lem_1888 h hw, hgen, h_step_hyp_50286, hb', core_arithmetic_eq_lem_20890 h hat⟩

private theorem witt_subspace_prop_of_fin_place_lem_10 (hM : IsPolynomialRingsIffPred32) {n : ℕ} {X : CoreArithmeticNs2252 n} {F E : Type} [Field F] [Field E]
    [NumberField E] [Algebra F E] {z : ArtinGaloisDefsNs6 X.K E} {v : FinitePlace E} {s m : ℕ} {b : X.K}
    (hb : X.IsSubmoduleNeZeroPred4 z F v s m b) : AlgOfSize s X.τ b := by
  obtain ⟨Y, ι, -, -, b', hι, -, -, -, rfl, hat⟩ := hb
  exact (((hM n X).1 Y ι hι).2.2.1 s b').2 hat.2.1

private theorem mvpoly_poly_eq_lem_1104 {n : ℕ} (X : CoreArithmeticNs2252 n) (l : Fin n) : AlgOfSize 2 X.τ (X.τ l) := by
  have hX : ∀ i, Bounded2 1 (MvPolynomial.X i : MvPolynomial (Option (Fin n)) ℤ) :=
    (combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1
  have hneg := (combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (hX _)
  have hsum := (combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none)
    (-MvPolynomial.X (some l))).2.2.2.2.2.1 (hX none) hneg
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), ?_, by rw [sub_eq_add_neg]; exact hsum, by simp⟩
  exact sub_ne_zero.mpr ((MvPolynomial.X_injective (R := ℤ)).ne (by simp))

private theorem artin_galois_le_lem_548 {E : Type} [Field E] [NumberField E] (w : Place E) : w.norm 1 = 1 := by
  cases w <;> simp [Place.norm]

private theorem sum_le_lem_770 (hP : WittSubspaceNs188) {n : ℕ} {X : CoreArithmeticNs2252 n} {E : Type} [Field E] [NumberField E]
    (z : ArtinGaloisDefsNs6 X.K E) : 0 ≤ X.height_2 z := by
  have hx1 : (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  unfold CoreArithmeticNs2252.height_2
  rw [(hP E).2.2.2.2 (Fin (n + 1)) _ hx1]
  refine finsum_nonneg fun w => Real.log_nonneg ?_
  have h0 : w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) 0) = 1 := by simp [artin_galois_le_lem_548]
  exact h0 ▸ le_ciSup (f := fun i => w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) i))
    (Set.finite_range _).bddAbove 0

private theorem norm_le_lem_768 {n : ℕ} {X : CoreArithmeticNs2252 n} {E : Type} [Field E] [NumberField E] {z : ArtinGaloisDefsNs6 X.K E} {w : Place E}
    {m : ℕ} {b : X.K} {c : ℝ} (hc0 : 0 ≤ c) (hb : log (w.norm (z.val b)) ≤ c)
    (hτ : ∀ l, log (w.norm (z.val (X.τ l))) ≤ c) : 0 ≤ X.combinatoricsGraphDef_72 z w m b ∧ X.combinatoricsGraphDef_72 z w m b ≤ (1 + 2 * m * n) * c := by
  have hpos : ∀ x : ℝ, log x ≤ c → log⁺ x ≤ c := fun x hx => by
    rw [Real.posLog_def]
    exact max_le hc0 hx
  have h2 : ∑ l, log⁺ (w.norm (z.val (X.τ l))) ≤ n * c := by
    calc _ ≤ ∑ _l : Fin n, c := Finset.sum_le_sum fun l _ => hpos _ (hτ l)
      _ = n * c := by simp
  have h3 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (X.τ l))) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have h1 := hpos _ hb
  have hm : (0 : ℝ) ≤ 2 * m := by positivity
  unfold CoreArithmeticNs2252.combinatoricsGraphDef_72
  constructor
  · have := mul_nonneg hm h3
    linarith [Real.posLog_nonneg (x := w.norm (z.val b))]
  · have := mul_le_mul_of_nonneg_left h2 hm
    linarith

private theorem supp_eq_lem_68 {α : Type} {f : α → ℝ} (r : ℝ) (h : f.support.Finite) :
    (fun a => r * f a).support.Finite :=
  h.subset fun a ha h0 => ha (by simp only [h0, mul_zero])

private theorem sum_eq_of_supp_lem_14 {α β : Type} {c : β → ℝ} (hc : c.support.Finite) :
    ∑ᶠ w : α ⊕ β, Sum.elim (fun _ => (0 : ℝ)) c w = ∑ᶠ v, c v := by
  rw [finsum_eq_sum c hc, finsum_eq_sum_of_support_subset _ (s := hc.toFinset.map Function.Embedding.inr) ?_]
  · rw [Finset.sum_map]
    rfl
  · rintro (a | v) h
    · simp at h
    · simpa using h

theorem witt_subspace_eq_lem_3054 : IsArtinGaloisEqPred2236 := by
  intro hP hM hB G G' hL h_le_hyp_15198 h_mem_hyp_3406 h_eq_hyp_2758 val_fld_6544 s
  have hG := hL.1
  set s₁ := s + 2 with hs₁
  set s₂ := 2 * (1 + 2 * (s * s)) * G s₁ with hs₂
  set s₃ := G s₂ with hs₃
  have hb := artin_galois_le_lem_3516 hG
  set a₁ := G s with ha₁
  set a₂ := G a₁ with ha₂
  set a₃ := G a₂ with ha₃
  set a₄ := G a₃ with h_eq_zero_hyp_52
  set a₅ := G a₄ with h_step_hyp_2854
  set a₆ := G a₅ with h_ne_zero_hyp_1466
  set a₇ := G a₆ with h_step_hyp_28664
  set a₈ := G a₇ with h_step_hyp_43308
  have h₀ := hb s
  have h₁ := hb a₁
  have h₂ := hb a₂
  have h₃ := hb a₃
  have h₆ := hb a₆
  have h₇ := hb a₇
  have h₈ := hb a₈
  have hA : s₁ + 2 ≤ G s₁ := by have := hb s₁; omega
  have e2 : G s₁ ≤ a₂ := hG.1 (by omega)
  have hk : 2 * (1 + 2 * (s * s)) ≤ a₃ := by omega
  have core_arithmetic_le_lem_2090 : s₂ ≤ a₄ := (Nat.mul_le_mul hk (e2.trans (by omega))).trans h₃.2
  have core_arithmetic_le_lem_6338 : s₃ ≤ a₅ := hG.1 core_arithmetic_le_lem_2090
  have core_arithmetic_le_lem_4034 : G s₃ ≤ a₆ := hG.1 core_arithmetic_le_lem_6338
  have h_le_hyp_10074 : (G s₂).factorial ≤ a₆ := (witt_subspace_le_lem_510 hG s₃).trans core_arithmetic_le_lem_4034
  have hBC : s₂ + 2 ≤ s₃ := by have := hb s₂; omega
  have hAB : G s₁ ≤ s₂ := Nat.le_mul_of_pos_left _ (by positivity)
  have hsa : s ≤ a₆ := by
    have := hb a₄; have := hb a₅; omega
  have core_arithmetic_le_lem_1406 : s * G s₃ ≤ G a₆ := (Nat.mul_le_mul hsa core_arithmetic_le_lem_4034).trans h₆.2
  have h_le_hyp_12174 : s * s ≤ G a₆ := (Nat.mul_le_mul hsa hsa).trans h₆.2
  have h_dvd_hyp_108 : s * s * ((G s₂).factorial + s) ≤ G a₇ := (Nat.mul_le_mul h_le_hyp_12174 (by omega)).trans h₇.2
  have val_fld_3436 : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G a₈ := by omega
  have hC : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G' s := val_fld_3436.trans (core_arithmetic_le_lem_76 hL (k := 9) (by norm_num) s)
  have h_le_hyp_5340 : G s₁ ≤ G' s := e2.trans (core_arithmetic_le_lem_76 hL (k := 2) (by norm_num) s)
  have h_le_hyp_15384 : G s₂ ≤ G' s := core_arithmetic_le_lem_6338.trans (core_arithmetic_le_lem_76 hL (k := 5) (by norm_num) s)
  have h_le_hyp_13454 : G s₃ ≤ G' s := core_arithmetic_le_lem_4034.trans (core_arithmetic_le_lem_76 hL (k := 6) (by norm_num) s)
  refine ⟨(G s₂).factorial, Nat.factorial_dvd_factorial (by omega), ?_⟩
  intro n m X F E _ _ _ _ _ _ z S b hO hm0 hms hd hz h_finite_hyp_88 h_supp_eq_hyp_14 hinf hfin
  set N := (G s₂).factorial with hN
  have hn : n ≤ s := hO.1
  have hz₁ : X.ArtinGaloisNs1996 z (G s₁) := polynomial_rings_prop_lem_384 h_le_hyp_5340 hz
  have hz₂ : X.ArtinGaloisNs1996 z (G s₂) := polynomial_rings_prop_lem_384 h_le_hyp_15384 hz
  have h_eq_hyp_4970 : X.ArtinGaloisNs1996 z (G s₃) := polynomial_rings_prop_lem_384 h_le_hyp_13454 hz
  have h_submodule_hyp_18 : CoreArithmeticNs2844 s₂ X.τ := witt_subspace_prop_lem_444 (by omega) hO
  have h_step_hyp_20668 : CoreArithmeticNs2844 s₃ X.τ := witt_subspace_prop_lem_444 (by omega) hO
  obtain ⟨c, h_fin_place_supp_eq_hyp_10, hc, h_step_hyp_54984⟩ := hB F E S N h_finite_hyp_88 (Nat.factorial_pos _)
  obtain ⟨mvpoly_poly_eq_lem_1628, h_step_hyp_6660, h_step_hyp_42314, h_step_hyp_54798⟩ := h_le_hyp_15198 s₁ n X E z (by omega) hz₁
  have hbs : ∀ w, AlgOfSize s X.τ (b w) := by
    rintro (v | v)
    · exact (hinf v).2.1
    · by_cases h : v ∈ InjSurjStruct E S ∨ v (N : E) ≠ 1
      · exact ((hfin v).1 h).2.1
      · push Not at h
        exact witt_subspace_prop_of_fin_place_lem_10 hM ((hfin v).2 h.1 h.2)
  let P : Place E → ℝ := fun w => X.combinatoricsGraphDef_72 z w m (b w)
  let cc : Place E → ℝ := Sum.elim (fun _ => 0) c
  let ℓ : Place E → ℝ := fun w => (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w
  have h_eq_hyp_998 : ∀ w, 0 ≤ P w ∧ P w ≤ (1 + 2 * m * n) * mvpoly_poly_eq_lem_1628 w := fun w =>
    norm_le_lem_768 (h_step_hyp_54798 w).1 ((h_step_hyp_54798 w).2 _ (artin_galois_prop_lem_3028 (by omega) (hbs w)))
      (fun l => (h_step_hyp_54798 w).2 _ (artin_galois_prop_lem_3028 (by omega) (mvpoly_poly_eq_lem_1104 X l)))
  have h_lt_hyp_344 : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have diff_on_diff_exists_lem_8 : ∀ w, X.ArtinGaloisNs1958 X.CoreArithmeticNs2582 z.val w s m (b w) → cc w = w.logNorm →
      ∃ u, X.IsFrame s₃ u ∧ ℓ w ≤ X.artinGaloisDef_38 z w u + log (w.bound (factorial_2 s₃)) := by
    intro w hw h_step_hyp_22396
    obtain ⟨u, hu, hle⟩ := (h_mem_hyp_3406 s₂ n m X (b w) E z w h_submodule_hyp_18 (by omega) hz₂).1 (core_arithmetic_eq_lem_20890 (by omega) hw)
    refine ⟨u, hu, ?_⟩
    have polynomial_rings_eq_lem_496 : 0 ≤ log (w.bound (factorial_2 s₃)) := Real.log_nonneg ((hP E).2.1 w _ 1).1
    have hmb : log (w.bound (factorial_2 s₃)) ≤ m * log (w.bound (factorial_2 s₃)) := le_mul_of_one_le_left polynomial_rings_eq_lem_496 hm1
    have hP0 : 0 ≤ P w / (s₂ + 1) := div_nonneg (h_eq_hyp_998 w).1 (by positivity)
    show (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w ≤ _
    rw [h_step_hyp_22396, sub_le_iff_le_add, div_le_iff₀ h_lt_hyp_344]
    linarith
  have hfr : ∀ w, ∃ u, X.IsFrame s₃ u ∧ ℓ w ≤ X.artinGaloisDef_38 z w u + log (w.bound (factorial_2 s₃)) := by
    rintro (v | v)
    · exact diff_on_diff_exists_lem_8 _ (hinf v) rfl
    · by_cases h : v ∈ InjSurjStruct E S ∨ v (N : E) ≠ 1
      · exact diff_on_diff_exists_lem_8 _ ((hfin v).1 h) ((hc v).1 h)
      · push Not at h
        obtain ⟨u, c', hu, hc', hle⟩ := h_eq_hyp_2758 s₂ n m X (b (.inr v)) F E z v (witt_subspace_prop_lem_50 (by omega) hO) (by omega) hz₂
          h.2 (witt_subspace_prop_of_fin_place_lem_26 (by omega) ((hfin v).2 h.1 h.2))
        refine ⟨u, hu, ?_⟩
        have hcc : c' ≤ c v := by
          rcases hc' with ⟨rfl, artin_galois_eq_lem_4258⟩ | h_eq_hyp_8302
          · exact (hc v).2.1 artin_galois_eq_lem_4258
          · exact (hc v).2.2 c' h_eq_hyp_8302
        have polynomial_rings_eq_lem_496 : 0 ≤ log (Place.bound (.inr v : Place E) (factorial_2 s₃)) := Real.log_nonneg ((hP E).2.1 _ _ 1).1
        have matrix_eq_lem_588 := mul_le_mul_of_nonneg_left hcc h_lt_hyp_344.le
        show (log (v (z.val (b (.inr v)))) - X.combinatoricsGraphDef_72 z (.inr v) m (b (.inr v)) / (s₂ + 1)) / m - c v ≤ _
        rw [sub_le_iff_le_add, div_le_iff₀ h_lt_hyp_344]
        have := mul_nonneg h_lt_hyp_344.le polynomial_rings_eq_lem_496
        linarith
  have h_supp_finite_hyp_8 : cc.support.Finite := (h_fin_place_supp_eq_hyp_10.image Sum.inr).subset (by
    rintro (a | v) h
    · simp [cc] at h
    · exact ⟨v, h, rfl⟩)
  have h_fin_place_prod_eq_hyp : P.support.Finite := h_step_hyp_6660.subset fun w hw h0 =>
    hw (le_antisymm (by simpa [h0] using (h_eq_hyp_998 w).2) (h_eq_hyp_998 w).1)
  have h_supp_eq_hyp_12 : (fun w : Place E => log (w.norm (z.val (b w)))).support.Finite :=
    h_supp_eq_hyp_14.subset fun w hw h1 => hw (by simp only [h1, Real.log_one])
  have h_supp_eq_hyp_10 : ℓ.support.Finite := by
    refine ((h_supp_eq_hyp_12.union h_fin_place_prod_eq_hyp).union h_supp_finite_hyp_8).subset fun w hw => ?_
    by_contra hw'
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hw'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw'
    exact hw (by simp [ℓ, h1, h2, h3])
  have h_eq_hyp_1326 := val_fld_6544 s₃ n X E z h_step_hyp_20668 (by omega) h_eq_hyp_4970 ℓ h_supp_eq_hyp_10 hfr
  have h_exists_hyp_268 : (fun w : Place E => log (w.norm (z.val (b w)))) =
      fun w => (m : ℝ) * ℓ w + ((m : ℝ) * cc w + ((s₂ : ℝ) + 1)⁻¹ * P w) := by
    funext w
    simp only [ℓ]
    field_simp
    ring
  have hcc : ∑ᶠ w, cc w = ∑ᶠ v, c v := sum_eq_of_supp_lem_14 h_fin_place_supp_eq_hyp_10
  have hsum : ∑ᶠ w : Place E, log (w.norm (z.val (b w))) =
      m * ∑ᶠ w, ℓ w + (m * ∑ᶠ v, c v + ((s₂ : ℝ) + 1)⁻¹ * ∑ᶠ w, P w) := by
    rw [h_exists_hyp_268, finsum_add_distrib (supp_eq_lem_68 _ h_supp_eq_hyp_10)
        (((supp_eq_lem_68 _ h_supp_finite_hyp_8).union (supp_eq_lem_68 _ h_fin_place_prod_eq_hyp)).subset
          (Function.support_add _ _)),
      finsum_add_distrib (supp_eq_lem_68 _ h_supp_finite_hyp_8) (supp_eq_lem_68 _ h_fin_place_prod_eq_hyp),
      ← mul_finsum, ← mul_finsum, ← mul_finsum, hcc]
  have hh := sum_le_lem_770 hP z
  have h_sum_hyp_22 : ∑ᶠ w, P w ≤ (1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.height_2 z)) :=
    calc ∑ᶠ w, P w ≤ ∑ᶠ w, (1 + 2 * m * n : ℝ) * mvpoly_poly_eq_lem_1628 w :=
          finsum_le_finsum h_fin_place_prod_eq_hyp (supp_eq_lem_68 _ h_step_hyp_6660) fun w => (h_eq_hyp_998 w).2
      _ = (1 + 2 * m * n) * ∑ᶠ w, mvpoly_poly_eq_lem_1628 w := (mul_finsum _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_hyp_42314 (by positivity)
  have hdr : (finrank ℚ E : ℝ) ≤ s := by exact_mod_cast hd
  have h_le_hyp_10594 : (m : ℝ) ≤ s := by exact_mod_cast hms
  have hEF : (finrank F E : ℝ) ≤ finrank ℚ E := by
    have : finrank F E ≤ finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ F E]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact_mod_cast this
  have f1 : (m : ℝ) * (X.height_2 z / (s₃ + 1)) ≤ X.height_2 z / 2 := by
    have h2 : 2 * G s₁ ≤ s₂ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 (by positivity))
    have h3 : (2 * s + 2 : ℝ) ≤ s₃ := by exact_mod_cast (by omega : 2 * s + 2 ≤ s₃)
    have h4 : (m : ℝ) / (s₃ + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (m : ℝ) * (X.height_2 z / (s₃ + 1)) = X.height_2 z * (m / (s₃ + 1)) := by ring
      _ ≤ X.height_2 z * (1 / 2) := mul_le_mul_of_nonneg_left h4 hh
      _ = X.height_2 z / 2 := by ring
  have f2 : ((s₂ : ℝ) + 1)⁻¹ * ((1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.height_2 z))) ≤
      (finrank ℚ E + X.height_2 z) / 2 := by
    have hk : (1 + 2 * m * n) * G s₁ * 2 ≤ s₂ := by
      have : m * n ≤ s * s := Nat.mul_le_mul hms hn
      calc (1 + 2 * m * n) * G s₁ * 2 = 2 * (1 + 2 * (m * n)) * G s₁ := by ring
        _ ≤ 2 * (1 + 2 * (s * s)) * G s₁ := Nat.mul_le_mul_right _ (by omega)
    have hk' : ((1 + 2 * m * n : ℝ)) * G s₁ * 2 ≤ s₂ + 1 := by
      have : (((1 + 2 * m * n) * G s₁ * 2 : ℕ) : ℝ) ≤ s₂ := by exact_mod_cast hk
      push_cast at this
      linarith
    have h_step_hyp_60666 : (0 : ℝ) ≤ finrank ℚ E + X.height_2 z := by positivity
    rw [inv_mul_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hk' h_step_hyp_60666
    linarith
  have linear_recurrence_eq_lem_228 : (m : ℝ) * G s₃ ≤ s * G s₃ := mul_le_mul_of_nonneg_right h_le_hyp_10594 (Nat.cast_nonneg _)
  have linear_recurrence_eq_lem_836 : (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) ≤ s * s * (N + s) := by
    have h_log_ne_zero_hyp : log (N : ℝ) ≤ N := Real.log_le_self (Nat.cast_nonneg _)
    have h_step_hyp_16028 : log (finrank F E : ℝ) ≤ finrank F E := Real.log_le_self (Nat.cast_nonneg _)
    have hY : log (N : ℝ) + log (finrank F E) ≤ N + s := by linarith
    have h_finrank_le_hyp_74 : (m : ℝ) * finrank ℚ E ≤ s * s := mul_le_mul h_le_hyp_10594 hdr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) = (m * finrank ℚ E) * (log N + log (finrank F E)) := by
          ring
      _ ≤ (m * finrank ℚ E) * (N + s) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ (s * s) * (N + s) := mul_le_mul_of_nonneg_right h_finrank_le_hyp_74 (by positivity)
  have h_mem_hyp_258 : (s : ℝ) * G s₃ + s * s * (N + s) + s ≤ G' s := by exact_mod_cast hC
  have g1 := mul_le_mul_of_nonneg_left h_eq_hyp_1326 h_lt_hyp_344.le
  have g2 : (m : ℝ) * ∑ᶠ v, c v ≤ m * (finrank F E * (primeSum S + log |(discr F : ℝ)|) +
      finrank ℚ E * (log N + log (finrank F E)) - log |(discr E : ℝ)|) :=
    mul_le_mul_of_nonneg_left (by linarith) h_lt_hyp_344.le
  have coreArithmeticDef_2204 := mul_le_mul_of_nonneg_left h_sum_hyp_22 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ s₂ + 1))
  rw [hsum]
  linarith

end Arithmetic2.MilnorWood.Cone
