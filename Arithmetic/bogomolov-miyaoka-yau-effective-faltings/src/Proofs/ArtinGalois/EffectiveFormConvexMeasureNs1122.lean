import Proofs.ArtinGalois.ArtinGaloisNs1816Box
import Proofs.CoreArithmetic.Data2Done

noncomputable section

namespace Arithmetic2.EffectiveForm

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48 ArtinGaloisNs1816
open Parshin.LinearRecurrenceNs8 (coreArithmeticDef_98)
open scoped Classical

namespace ArtinGaloisNs370

structure ConvexMeasureNs1122 where
  (g n n₀ n₁ N s M : ℕ)

instance : PolynomialRingsNs10 ConvexMeasureNs1122 := ⟨fun π => π.g + π.n + π.n₀ + π.n₁ + π.N + π.s + π.M⟩

theorem core_arithmetic_prop_of_prime_lem_8 {P : Type} [PolynomialRingsNs10 P] {ρ : P → ConvexMeasureNs1122} (h : ArtinGaloisNs2378 ρ) : (ArtinGaloisNs2378 fun π => (ρ π).g) ∧ (ArtinGaloisNs2378 fun π => (ρ π).n) ∧
    (ArtinGaloisNs2378 fun π => (ρ π).n₀) ∧ (ArtinGaloisNs2378 fun π => (ρ π).n₁) ∧ (ArtinGaloisNs2378 fun π => (ρ π).N) ∧ (ArtinGaloisNs2378 fun π => (ρ π).s) ∧
    ArtinGaloisNs2378 fun π => (ρ π).M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.polynomial_rings_eq_lem_4632 fun π => by simp only [sz, id]; omega

theorem artin_galois_le_lem_1426 {n₀ n₁ : ℕ} (w : convex_measure_le_of_zmod_lem n₀ n₁) : w.1 ≤ 2 * n₀ + n₁ + 2 := by
  have := w.2
  simp only [convex_measure_le_of_zmod_lem, Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem card_eq_lem_410 {P : Type} [PolynomialRingsNs10 P] (n₀ n₁ : P → ℕ) : FewOptimal fun π => convex_measure_le_of_zmod_lem (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (ArtinGaloisNs2378.const 5).core_arithmetic_le_lem_78 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact Finset.card_le_five⟩

theorem artin_galois_eq_lem_9276 {P : Type} [PolynomialRingsNs10 P] {n₀ n₁ : P → ℕ} (h₀ : ArtinGaloisNs2378 n₀) (h₁ : ArtinGaloisNs2378 n₁)
    (w : ∀ π, convex_measure_le_of_zmod_lem (n₀ π) (n₁ π)) : ArtinGaloisNs2378 fun π => (w π).1 :=
  ArtinGaloisNs2378.core_arithmetic_le_lem_78 (g := fun π => 2 * n₀ π + n₁ π + 2) (by fun_prop) fun π => artin_galois_le_lem_1426 (w π)

theorem artin_galois_eq_lem_3376 {P : Type} [PolynomialRingsNs10 P] {g n₀ n₁ : P → ℕ} (hg : ArtinGaloisNs2378 g) (h₀ : ArtinGaloisNs2378 n₀) (h₁ : ArtinGaloisNs2378 n₁) :
    FewOptimal fun π => ArtinGaloisNs2320 (g π) (n₀ π) (n₁ π) := by
  refine (card_eq_lem_410 n₀ n₁).matrixDetDef (.fin ?_)
  have := artin_galois_eq_lem_9276 (P := Σ π, convex_measure_le_of_zmod_lem (n₀ π) (n₁ π)) (h₀.comp (.matrixDetDef .id')) (h₁.comp (.matrixDetDef .id')) fun p => p.2
  exact ((ArtinGaloisNs2378.const 2).mul this).core_arithmetic_prop_lem_12.mul (hg.comp (.matrixDetDef .id')).core_arithmetic_prop_lem_12

abbrev ConvexMeasureNs106 (π : ConvexMeasureNs1122) : Type := Box π.n ⊕ Fin π.s ⊕ Fin π.M ⊕ ArtinGaloisNs2320 π.g π.n₀ π.n₁ × Fin π.M

def ConvexMeasureNs6 (π : ConvexMeasureNs1122) {k K : Type} [Field k] [Field K] [Algebra k K] (y : ConvexMeasureNs106 π → k) (X : Frame k K)
    (f : ArtinGaloisNs2320 π.g π.n₀ π.n₁ → K) : Prop := IsArtinGaloisExistsPred486 π.N X (fun i => y (.inr (.inl i))) ∧ ∃ Q,
  IsWittSubspaceExistsPred130 X (fun i => y (.inr (.inl i))) π.N (fun j => y (.inr (.inr (.inl j)))) Q ∧
    ∀ t, y (.inr (.inr (.inr t))) = (Q t.2).val (f t.1)

def CoreArithmeticNs3494 (π : ConvexMeasureNs1122) (y : ConvexMeasureNs106 π → ℂ) (C : ArtinGaloisNs1732) : Prop := ∃ X e,
  ArtinGaloisNs22 π.g π.n₀ π.n₁ π.N π.N C.z X (fun i => y (.inr (.inl i))) e ∧ ConvexMeasureNs6 π y X fun j => e j.1 j.2

theorem artin_galois_eq_lem_2620 (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (Γ : ComplexAnalyticNs64) (ρ : Γ.P → ConvexMeasureNs1122) (y : ∀ π, Γ.X π → ConvexMeasureNs106 (ρ π) → ℂ) (C)
    (h : ArtinGaloisNs2378 ρ) (hy : PolynomialRingsNs1110 Γ (fun π => ConvexMeasureNs106 (ρ π)) y) (hC : ConvexMeasureNs1422 Γ C) :
    PolynomialRingsNs30 Γ fun π x => CoreArithmeticNs3494 (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, h₀, h₁, hN, hs, hM⟩ := core_arithmetic_prop_of_prime_lem_8 h
  refine wl.artin_galois_prop_lem_2728 (R := fun π x X f => ConvexMeasureNs6 (ρ π) (y π x) X f) hC hs (core_arithmetic_prop_lem_12 hy fun _ i => .inr (.inl i)) hg h₀ h₁ hN
    fun Γ' τ X e hX he _ => ?_
  have p : ArtinGaloisStruct368 Γ' (τ.sumDef_12 C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.core_arithmetic_prop_of_prime_lem_8, core_arithmetic_prop_lem_12 (hy.pull τ) fun _ i => .inr (.inl i)⟩
  refine normSumDef_16.defs.and (wl.exact p (hN.comp τ.core_arithmetic_prop_of_prime_lem_8)) (normSumDef_16.pl.ex p.cur (.fin (hM.comp τ.core_arithmetic_prop_of_prime_lem_8)) fun Γ'' υ Q hQ => ?_)
  have t := τ.core_arithmetic_prop_of_prime_lem_8.comp υ.core_arithmetic_prop_of_prime_lem_8
  have hy' := (hy.pull τ).pull υ
  exact normSumDef_16.defs.and (artin_galois_eq_lem_6630 normSumDef_16 wl (pull p υ) (hN.comp t) (hM.comp t) (core_arithmetic_prop_lem_12 hy' fun _ j => .inr (.inr (.inl j))) hQ)
    (artin_galois_eq_lem_6928 normSumDef_16 (p.cur.pull υ) (artin_galois_eq_lem_3376 (hg.comp t) (h₀.comp t) (h₁.comp t)) (.fin (hM.comp t))
      (core_arithmetic_prop_lem_12 hy' fun _ j => .inr (.inr (.inr j))) hQ (he.pull υ))

theorem artin_galois_eq_lem_6858 (sum_le_lem_556 : ArtinGaloisNs68) (π : ConvexMeasureNs1122) (C : ArtinGaloisNs1732) : CoreArithmeticNs198 .inl fun y => CoreArithmeticNs3494 π y C := fun c => by
  obtain ⟨r1, r2⟩ := sum_le_lem_556 ℂ C.K C.z π.g π.n₀ π.n₁ π.N π.s
  refine (r1.biUnion fun X _ => (r2 X).1.biUnion fun b _ => ((r2 X).2 b).biUnion fun f _ =>
    (core_arithmetic_le_lem_40 (measurableDef_6 X b π.N) π.M).image fun Q => (Sum.elim c (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
      fun t => (Q t.2).val (f t.1))) : ConvexMeasureNs106 π → ℂ)).mono ?_
  rintro y ⟨⟨X, e, h1, h2, Q, h3, h4⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  refine Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion h2 (Set.mem_biUnion ⟨e, h1, rfl⟩ ⟨Q, h3.1, ?_⟩))
  funext v
  rcases v with t | t | t | t
  exacts [rfl, rfl, (h3.2 t).symm, (h4 t).symm]

def matrixDef_882 (π : ConvexMeasureNs1122) (τ : ConvexMeasureNs42 (ConvexMeasureNs106 π)) : ℝ := ⨆ w : convex_measure_le_of_zmod_lem π.n₀ π.n₁,
  coreArithmeticDef_98 τ.v (Matrix.of fun i j => τ.φ (.inr (.inr (.inr (⟨w, i⟩, j)))))
    (wt τ.v (fun i => τ.φ (.inr (.inl i))) (fun j => τ.φ (.inr (.inr (.inl j)))) w)

theorem artin_galois_eq_lem_5800 (normSumDef_16 : tensorLiouvilleDef_22) (mm : MatrixStruct60) (matrix_linear_mem_lem_2754 : ArtinGaloisStruct188) : CombinatoricsGraphNs4 ConvexMeasureNs106 matrixDef_882 := by
  refine (normSumDef_16.mon.many (card_eq_lem_410 ConvexMeasureNs1122.n₀ ConvexMeasureNs1122.n₁) fun P _ ρ h w => ?_).1
  obtain ⟨hg, -, h₀, h₁, -, hs, hM⟩ := core_arithmetic_prop_of_prime_lem_8 h
  have hw := artin_galois_eq_lem_9276 h₀ h₁ w
  exact (mm P (fun π => ConvexMeasureNs106 (ρ π)) (fun π => Fin (ρ π).M) (fun π => dim (ρ π).g (w π)) _ _
    (((ArtinGaloisNs2378.const 2).mul hw).core_arithmetic_prop_lem_12.mul hg.core_arithmetic_prop_lem_12) (.fin hM) (fun P' _ υ _ j => normSumDef_16.alg.atom _) fun P' _ υ t j =>
      matrix_linear_mem_lem_2754 P' (fun π => ConvexMeasureNs106 (ρ (υ π))) _ _ (fun π => w (υ π)) (fun _ i => .inr (.inl i)) (fun _ i => .inr (.inr (.inl i)))
        j (hs.comp t) (hw.comp t)).2.1

theorem sum_ne_zero_of_abs_lem (IsMatrixLinearExistsPred212 : LinearRecurrenceNs8.CoreArithmeticNs134) (core_arithmetic_eq_lem_16174 : PointBounds) {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K]
    {X : Frame ArtinGaloisStruct462 K} {s L w M r : ℕ} {b : Fin s → ArtinGaloisStruct462} {Q : Fin M → Place ArtinGaloisStruct462 K} {f : Fin r → K} (hb : MatrixLinearNs118 X b)
    (hw : 0 < w) (hL : ConvexMeasureNs1206 X s w L) (hQ : Set.range Q = measurableDef_6 X b L) (hf : LinearRecurrenceNs4 X w f) {v : AbsoluteValue ArtinGaloisStruct462 ℝ}
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (hu : v (L.factorial : ArtinGaloisStruct462) = 1) {m : ℝ} (hm : 0 < m)
    (h : m * coreArithmeticDef_98 v (val_prod_le_lem Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ 1) : MatrixLinearExpansionNs v X b w f (-Real.log m) := by
  refine ⟨hf.2, fun c => ?_⟩
  obtain ⟨p1, -, p2⟩ := core_arithmetic_eq_lem_16174 ArtinGaloisStruct462 K X s b hb L w M Q r f hw hL hQ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf)
  have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) w j := by
    obtain ⟨c, h, h'⟩ := (p2 v).1 j
    exact h' ▸ v.pos h
  have le : coreArithmeticDef_98 v (val_prod_le_lem Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ Real.exp (-Real.log m) := by
    rwa [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
  obtain ⟨d1, d2⟩ := (IsMatrixLinearExistsPred212.defect ArtinGaloisStruct462 (Fin M) _ v _ _ core_arithmetic_eq_lem_15176 fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    (((IsMatrixLinearExistsPred212.polynomial_rings_eq_lem_4394 ArtinGaloisStruct462 (Fin M) _ (val_prod_le_lem Q f)).2 v _ fun j => (pos j).le).2.2.2.2 (p1 hf.1) pos) c
  rw [(p2 v).2 core_arithmetic_eq_lem_15176 hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end ArtinGaloisNs370

open ArtinGaloisNs370 in
theorem artin_galois_eq_lem_4842 : IsArtinGaloisEqPred168 := by
  intro ⟨k, _, polynomial_rings_eq_lem_1228, hp, IsMatrixLinearExistsPred212, sp⟩ normSumDef_16 wl sum_le_lem_556 ⟨c, prod_eq_of_matrix_sum_lem, artin_galois_mem_lem_526⟩ en li mm matrix_linear_mem_lem_2754
  have re := polynomial_rings_eq_lem_5158 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992
  have core_arithmetic_eq_lem_16174 := artin_galois_eq_lem_6378 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.val_fld_5240 re (artin_galois_eq_lem_1516 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 re)
    (artin_galois_eq_lem_7402 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 polynomial_rings_eq_lem_1228.val_fld_5476 (artin_galois_lt_lem_44 polynomial_rings_eq_lem_1228.poly) re)
  have mvpoly_poly_tot_deg_exists_lem_18 := combinatorics_graph_le_lem_2680 sp (sum_eq_lem_1562 IsMatrixLinearExistsPred212.polynomial_rings_eq_lem_4394 (artin_galois_eq_lem_8478 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228.coreArithmeticDef_992 re) (artin_galois_eq_lem_7600 k.polynomial_rings_mem_of_has_deriv_deriv_lem polynomial_rings_eq_lem_1228 polynomial_rings_eq_lem_1228.val_fld_5476 re))
    (artin_galois_eq_lem_9398 sp)
  obtain ⟨-, mkPlacedTensor, -, -, -, core_arithmetic_eq_lem_17954, -⟩ := core_arithmetic_prop_of_prime_lem_8 (P := ConvexMeasureNs1122) .id'
  obtain ⟨d, mvpolyPolyDef_720⟩ := core_arithmetic_exists_lem_36 normSumDef_16 wl (V := ConvexMeasureNs106) mkPlacedTensor (fun _ => .inl) (fun _ t => t) CoreArithmeticNs3494 (artin_galois_eq_lem_2620 normSumDef_16 wl) (artin_galois_eq_lem_6858 sum_le_lem_556)
  obtain ⟨c₁, t₁, h₁⟩ := normSumDef_16.height ConvexMeasureNs1122 ConvexMeasureNs106 _ _ _ (polynomial_rings_eq_lem_1974 mkPlacedTensor) d mvpolyPolyDef_720 (fun π => Fin π.s)
    (fun π τ i => τ.φ (.inr (.inl i))) ⟨.fin core_arithmetic_eq_lem_17954, normSumDef_16.alg.atom _⟩
  obtain ⟨c₂, t₂, h₂⟩ := normSumDef_16.clear ConvexMeasureNs1122 ConvexMeasureNs106 _ _ _ (polynomial_rings_eq_lem_1974 mkPlacedTensor) d mvpolyPolyDef_720 _ (artin_galois_eq_lem_5800 normSumDef_16 mm matrix_linear_mem_lem_2754)
  obtain ⟨B, matrix_linear_le_lem_412, coreArithmeticDef_2210, hB⟩ := (t₁.matrix_det_eq_lem_2.polynomial_rings_eq_lem_6698 t₂.exp_abs_eq_lem).bound
  refine ⟨fun p => c p.2, fun p => B (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 + c p.2 + c p.2 +
    c p.2 * c p.2 * (c p.2 + 1) * c p.2), by fun_prop, by fun_prop, fun g n n₀ n₁ hg h₀ h₁' =>
      ⟨_, _, rfl, rfl, Nat.cast_nonneg _, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  obtain ⟨X, s, b, e, hex, hf⟩ := artin_galois_mem_lem_526 K C.z C.G g n n₀ n₁ _ C.CombinatoricsGraphNs350 hK hg h₀ h₁' le_rfl
  simp only
  set N := c (n, n₀, n₁)
  obtain ⟨M, hM, Q, hQ⟩ := en ArtinGaloisStruct462 K X s b hf.branch N
  obtain ⟨σ, C', j, X', h_exists_hyp_290, hz, hx, hl, hσ, hm, he⟩ := li K C.z X C.CombinatoricsGraphNs350.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j X.x := .of_forall fun _ => hx
  let π : ConvexMeasureNs1122 := ⟨g, n, n₀, n₁, N, s, M⟩
  let y : ConvexMeasureNs106 π → ArtinGaloisStruct462 := Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
    fun t => (Q t.2).val (e t.1.1 t.1.2)))
  obtain ⟨_, e1, e2, matrix_linear_eq_lem_9940⟩ := ((artin_galois_eq_lem_9398 sp _ _ _ _ _ _ _ _ hl X (fun _ => X') _ hX hσ g n₀ n₁ N N C.z s b e hf).and
    ((artin_galois_eventually_lem_88 sp hl hσ (X := fun _ => X') hX hQ).and (artin_galois_eventually_lem_108 hσ (X := fun _ => X') hX Q))).exists
  have hR : ∃ C₁ : ArtinGaloisNs1732, C₁.PolynomialRingsLemmasNs (2 * n) ∧ ArtinGaloisNs80 (fun t => (σ ∘ y) (.inl t)) C₁.z ∧ CoreArithmeticNs3494 π (σ ∘ y) C₁ :=
    ⟨C', (hm n _ (convexMeasureDef_26 C.CombinatoricsGraphNs350)).2, (hm n _ (convexMeasureDef_26 C.CombinatoricsGraphNs350)).1, X', fun w i => j (e w i), hz ▸ e1, he N s b hex,
      fun i => h_exists_hyp_290 (Q i), ⟨e2, fun i => (congrFun matrix_linear_eq_lem_9940 i).symm⟩,
        fun t => (hσ.val (Q t.2) (e t.1.1 t.1.2)).exists.choose_spec.symm⟩
  obtain ⟨r1, r2⟩ := mvpoly_poly_tot_deg_exists_lem_18 n F K C g n₀ n₁ N N X s b e hf fun i => (hex i).imp_left fun ⟨m, _, h⟩ => ⟨m, h⟩
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := coeff_le_lem_92 hp C (box (n := n))
  have hc := hf.card
  have hA : (c₁ π : ℝ) + |c₂ π| ≤ B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (coreArithmeticDef_2210 ?_)))
    have : s * s * (N + 1) * deg_ne_lem X ≤ N * N * (N + 1) * N := by gcongr <;> omega
    show g + n + n₀ + n₁ + N + s + M ≤ _
    omega
  have le (A : ℝ) (hC : A ≤ c₁ π + |c₂ π|) : A * (ht (y ∘ .inl) + 1) ≤
      B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) * (C.H + 1) :=
    mul_le_mul (hC.trans hA) (add_le_add_left core_arithmetic_eq_lem_20322 1) (add_nonneg u1 zero_le_one) (Nat.cast_nonneg _)
  obtain ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := h₂ π σ y hR F fun t => C.rat _
  refine ⟨N, X, s, b, e, hf, hf.branch, hc, hf.ne, r1, r2,
    (h₁ π σ y .trivial hR).1.trans (le _ (le_add_of_nonneg_right (abs_nonneg _))), m, m1,
    log_sum_prod_exists_lem.trans (mul_le_mul_of_nonneg_left (le _ ((le_abs_self _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
      (Nat.cast_nonneg _)), fun v core_arithmetic_eq_lem_15176 hu w hw => ?_⟩
  have hw' := artin_galois_le_lem_296 h₀ h₁' hw
  refine sum_ne_zero_of_abs_lem IsMatrixLinearExistsPred212 core_arithmetic_eq_lem_16174 hf.branch (by omega) (hf.coreArithmeticDef_826.1.mono hw'.2) hQ (hf.basis w hw).1 core_arithmetic_eq_lem_15176 hu
    (v.pos (Nat.cast_ne_zero.2 m1)) (le_trans (mul_le_mul_of_nonneg_left ?_ (v.nonneg _)) (abelian_heights_eq_lem_2914 v core_arithmetic_eq_lem_15176))
  exact le_ciSup (f := fun w : convex_measure_le_of_zmod_lem n₀ n₁ => coreArithmeticDef_98 v (val_prod_le_lem Q (e w)) (wt v b (fun j => (Q j).val X.x) w))
    (Set.finite_range _).bddAbove ⟨w, hw⟩

end Arithmetic2.EffectiveForm
