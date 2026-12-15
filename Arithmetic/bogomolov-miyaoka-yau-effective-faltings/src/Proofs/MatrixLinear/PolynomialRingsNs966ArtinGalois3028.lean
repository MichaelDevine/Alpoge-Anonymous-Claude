import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs1688

theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 (Option τ) Empty g g' H 0).1 h hb, he⟩

theorem matrix_linear_prop_lem_1156 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : CoreArithmeticNs2844 g z) : CoreArithmeticNs2844 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => artin_galois_prop_lem_3028 h (hw l), hgen⟩

theorem inj_eq_lem_234 {d s : ℕ} (X : ConvexMeasureNs2086 d) (hy : X.ConvexMeasureNs1988 s X.y) : CoreArithmeticNs2844 s X.τ := by
  have hinj : Function.Injective X.T := fun i j h =>
    X.basis.1.injective (show X.y (X.T i) = X.y (X.T j) by rw [h])
  have hT := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at hT
  exact ⟨X.basis.1, hT.trans hy.1, d + 2, hy.1, X.y, hy.2, X.top⟩

theorem prod_eq_lem_402 {K : Type} [Field K] [CharZero K] {n : ℕ} (D : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    matrixLinearDef_1496 D u = matrix_linear_eq_lem_128 D u / ∏ i, u i := by
  unfold matrixLinearDef_1496 matrix_linear_eq_lem_128
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.of fun a i => (u i)⁻¹ * Matrix.transpose (Matrix.of fun i j => D j (u i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [h, Matrix.det_mul_row, Matrix.det_transpose, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_comm]

theorem val_eq_lem_470 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hu : ∀ i, O.valuation (u i) = 1) :
    O.valuation (matrixLinearDef_1496 D u) = O.valuation (matrix_linear_eq_lem_128 D u) := by
  rw [prod_eq_lem_402, map_div₀, map_prod]
  simp [hu]

theorem matrix_linear_mem_lem_1742 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O)
    (hu : ∀ l, u l ∈ O) : matrix_linear_eq_lem_128 D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : matrix_linear_eq_lem_128 D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem val_eq_lem_416 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have ha := (O.valuation_le_one_iff x).2 h1
  have hb := (O.valuation_le_one_iff x⁻¹).2 h2
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have h : O.valuation x * O.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h' : O.valuation x * O.valuation x⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb) hlt
  rw [h] at h'
  exact lt_irrefl _ h'

theorem mvpoly_poly_prop_lem_302 {σ : Type} (i : σ) {m g : ℕ} (h : m ≤ g) :
    Bounded2 g (MvPolynomial.X i ^ m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ Empty (m * 1) g (MvPolynomial.X i ^ m) 0).1 (by omega)
    ((combinatorics_graph_eq_lem_6106 σ Empty 1 1 (MvPolynomial.X i) 0).2.2.2.2.2.2.2.1
      ((combinatorics_graph_eq_lem_6106 σ Empty 1 1 0 0).2.2.1 i) m)

theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (MvPolynomial.C 1 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ Empty g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

end MatrixLinearNs1688

open MatrixLinearNs1688 in
theorem MatrixLinearNs1688 : WittSubspaceNs1068 := by
  intro h_finite_hyp_38 hSC G G' hG hS hRb hSt s d m X b O u hy hm hb hO hu hunit hω
  have h_step_hyp_58940 := hG.1
  have mvpoly_poly_ideal_exists_lem_42 : ∀ k, s ≤ G^[k] s := fun k => h_step_hyp_58940.core_arithmetic_le_lem_262 k s
  have hn : X.n ≤ s := hu.1
  have hcard : ∀ k, Fintype.card (Fin X.n) ≤ G^[k] s := fun k => by
    rw [Fintype.card_fin]; exact hn.trans (mvpoly_poly_ideal_exists_lem_42 k)
  have h_step_hyp_47934 : matrix_linear_eq_lem_128 (⇑X.D) u ≠ 0 := fun h => hω (by rw [prod_eq_lem_402, h, zero_div])
  obtain ⟨hind, D, h_le_hyp_4568, hchain⟩ := (h_finite_hyp_38 X.K X.n (⇑X.D) u).2 h_step_hyp_47934
  have h_det_eq_hyp_6 := (h_finite_hyp_38 X.K X.n D u).1 h_le_hyp_4568
  obtain ⟨h_step_hyp_28284, matrix_linear_mem_lem_1702⟩ := hRb s X.K X.n X.τ u (inj_eq_lem_234 X hy) hind hu.2
  let E₀ : ArtinGaloisNs758 := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  have h_mem_hyp_2498 := hS.1
  have h_eq_hyp_5188 := hS.2.1
  have h_step_hyp_47186 := hS.2.2.2.2.2.2.2.1
  have hτ : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → AlgOfSize (G^[k] s) X.τ x →
      AlgOfSize (G^[k'] s) X.τ x :=
    fun hk hx => artin_galois_prop_lem_3028 (h_step_hyp_58940.core_arithmetic_le_lem_2330 hk le_rfl) hx
  have hU : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → AlgOfSize (G^[k] s) u x → AlgOfSize (G^[k'] s) u x :=
    fun hk hx => artin_galois_prop_lem_3028 (h_step_hyp_58940.core_arithmetic_le_lem_2330 hk le_rfl) hx
  have h_step_hyp_49602 : ∀ {k : ℕ} {x : X.K}, AlgOfSize (G^[k] s) X.τ x → AlgOfSize (G^[k + 1] s) u x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (matrix_linear_mem_lem_1702 _ (mvpoly_poly_ideal_exists_lem_42 k) x).1 hx
  have toT : ∀ {k : ℕ} {x : X.K}, AlgOfSize (G^[k] s) u x → AlgOfSize (G^[k + 1] s) X.τ x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (matrix_linear_mem_lem_1702 _ (mvpoly_poly_ideal_exists_lem_42 k) x).2 hx
  have h0 : ∀ {x : X.K}, AlgOfSize s X.τ x → AlgOfSize (G^[0] s) X.τ x := fun hx => hx
  have hconst : ∀ k : ℤ, k.natAbs ≤ 2 ^ s → AlgOfSize (G^[1] s) X.τ (k : X.K) :=
    (h_mem_hyp_2498 E₀ s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
  have matrix_linear_le_lem_796 : AlgOfSize (G^[1] s) X.τ (1 : X.K) := by
    simpa using hconst 1 (by simp [Nat.one_le_two_pow])
  have h_step_hyp_36800 : ∀ a i, AlgOfSize (G^[2] s) X.τ (X.D a (u i)) := by
    intro a i
    have sumDef_588 : E₀.ConvexMeasureNs1988 (G^[1] s) fun l => X.D a (E₀.y l) := by
      refine ⟨hcard 1, hcard 1, fun l => ?_⟩
      change AlgOfSize (G^[1] s) X.τ (X.D a (X.τ l))
      rw [show X.D a (X.τ l) = _ from X.dual a l]
      split_ifs
      · exact matrix_linear_le_lem_796
      · simpa using hconst 0 (by simp)
    rw [Function.iterate_succ_apply']
    exact h_step_hyp_47186 E₀ (G^[1] s) (X.D a) (u i) sumDef_588 (hτ (k := 0) (by norm_num) (hu.2 i))
  have h_step_hyp_29152 : ∀ i, AlgOfSize (G^[1] s) X.τ (u i)⁻¹ := fun i =>
    (h_mem_hyp_2498 E₀ s (u i) (u i) (hu.2 i) (hu.2 i)).2.2.2.1
  have hentry : ∀ a i, AlgOfSize (G^[3] s) X.τ (X.D a (u i) / u i) := by
    intro a i
    rw [div_eq_mul_inv, Function.iterate_succ_apply']
    exact (h_mem_hyp_2498 E₀ _ _ _ (h_step_hyp_36800 a i) (hτ (by norm_num) (h_step_hyp_29152 i))).2.1
  have h_step_hyp_35094 : AlgOfSize (G^[4] s) X.τ (matrixLinearDef_1496 (⇑X.D) u) := by
    rw [Function.iterate_succ_apply']
    exact (h_eq_hyp_5188 E₀ (G^[3] s) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i) (hcard 3)
      fun a i => hentry a i
  have h_step_hyp_43706 : ∀ a c, AlgOfSize (G^[2] s) X.τ (X.y a - X.y c) := fun a c => by
    rw [sub_eq_add_neg, Function.iterate_succ_apply']
    exact (h_mem_hyp_2498 E₀ (G^[1] s) _ _ (hτ (k := 0) (k' := 1) (by norm_num) (hy.2 a))
      (show AlgOfSize (G^[1] s) X.τ (-X.y c) from
        (h_mem_hyp_2498 E₀ s (X.y c) (X.y c) (hy.2 c) (hy.2 c)).2.2.1)).1
  have h_step_hyp_11684 : ∀ a c, AlgOfSize (G^[3] s) X.τ (X.y a - X.y c)⁻¹ := fun a c => by
    rw [Function.iterate_succ_apply']
    exact (h_mem_hyp_2498 E₀ _ _ _ (h_step_hyp_43706 a c) (h_step_hyp_43706 a c)).2.2.2.1
  set ω := matrixLinearDef_1496 (⇑X.D) u with h_step_hyp_59272
  have h_supp_mem_hyp_26 : s ≤ G' s := hG.le (i := 0) le_rfl (by norm_num)
  by_cases h_mem_hyp_3830 : ∃ x ∈ O, AlgOfSize (G (G^[7] s)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, h_eq_hyp_5250, hxs, j, hxj⟩ := h_mem_hyp_3830
    right; left
    rw [← Function.iterate_succ_apply' G 7 s] at hxs
    have h_step_hyp_16180 : AlgOfSize (G^[9] s) X.τ x := toT hxs
    obtain ⟨w, hw1, h_mem_hyp_2902, hws⟩ : ∃ w, O.valuation w = 1 ∧ D j w = D j x ∧
        AlgOfSize (G^[10] s) X.τ w := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, hτ (by norm_num) h_step_hyp_16180⟩
      · have h_val_lt_hyp_24 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 h_eq_hyp_5250) hx1
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ h_val_lt_hyp_24, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (h_mem_hyp_2498 E₀ _ 1 x (hτ (k := 1) (by norm_num) matrix_linear_le_lem_796) h_step_hyp_16180).1
    have h_eq_hyp_4464 : ∀ l, O.valuation (Function.update u j w l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hw1
      · simpa [hl] using hunit l
    have h_step_hyp_42560 : matrix_linear_eq_lem_128 (⇑X.D) (Function.update u j w) = D j x * matrix_linear_eq_lem_128 (⇑X.D) u := by
      rw [hchain (Function.update u j w), h_det_eq_hyp_6 j w, h_mem_hyp_2902]
    have h_coeff_ne_zero_hyp_14 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation ω < O.valuation (matrixLinearDef_1496 (⇑X.D) (Function.update u j w)) := by
      rw [h_step_hyp_59272, val_eq_lem_470 O _ hunit, val_eq_lem_470 O _ h_eq_hyp_4464, h_step_hyp_42560, map_mul]
      have hpos : 0 < O.valuation (matrix_linear_eq_lem_128 (⇑X.D) u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 h_step_hyp_47934
      simpa using mul_lt_mul_of_pos_right h_coeff_ne_zero_hyp_14 hpos
    refine ⟨Function.update u j w, ⟨hn.trans h_supp_mem_hyp_26, fun l => ?_⟩, h_eq_hyp_4464, hlt⟩
    rcases eq_or_ne l j with rfl | hl
    · simpa using artin_galois_prop_lem_3028 (hG.le le_rfl (by norm_num)) hws
    · simpa [hl] using artin_galois_prop_lem_3028 h_supp_mem_hyp_26 (hu.2 l)
  ·
    push Not at h_mem_hyp_3830
    by_cases hle : X.Le O m b u
    · exact Or.inl hle
    right; right
    have hlt : O.valuation ω ^ m < O.valuation b := not_le.1 (by simpa [ConvexMeasureNs2086.Le] using hle)
    have polynomial_rings_eq_lem_496 : b ≠ 0 := by
      rintro rfl
      simp at hlt
    have h_step_hyp_6868 : AlgOfSize (G^[4] s) X.τ b := hτ (k := 0) (by norm_num) hb
    have h_le_hyp_9984 : 1 ≤ G^[4] s := by have := h_step_hyp_58940.artin_galois_le_lem_3310 4 s; omega
    have hc : AlgOfSize (G^[5] s) X.τ (ω ^ m * b⁻¹) := by
      rw [Function.iterate_succ_apply']
      refine (h_eq_hyp_5188 E₀ (G^[4] s) (Fin 2)).1 ![ω, b] _ (fun l => by fin_cases l; exacts [h_step_hyp_35094, h_step_hyp_6868])
        ⟨MvPolynomial.X 0 ^ m, MvPolynomial.X 1 ^ 1, mvpoly_poly_prop_lem_302 0 (hm.trans (mvpoly_poly_ideal_exists_lem_42 4)),
          mvpoly_poly_prop_lem_302 1 h_le_hyp_9984, by simpa using polynomial_rings_eq_lem_496, ?_⟩
      simp
      field_simp
    have hl : AlgOfSize (G^[5] s) X.τ (ω ^ m)⁻¹ := by
      rw [Function.iterate_succ_apply']
      refine (h_eq_hyp_5188 E₀ (G^[4] s) (Fin 1)).1 ![ω] _ (fun l => by fin_cases l; exact h_step_hyp_35094)
        ⟨MvPolynomial.C 1, MvPolynomial.X 0 ^ m, mvpoly_poly_eq_lem_34 _, mvpoly_poly_prop_lem_302 0 (hm.trans (mvpoly_poly_ideal_exists_lem_42 4)),
          by simpa using pow_ne_zero m hω, ?_⟩
      simp [hω]
    have hcU : AlgOfSize (G^[7] s) u (ω ^ m * b⁻¹) := hU (by norm_num) (h_step_hyp_49602 hc)
    have hcb : ω ^ m * b⁻¹ * b = ω ^ m := inv_mul_cancel_right₀ polynomial_rings_eq_lem_496 _
    have hvc : O.valuation (ω ^ m * b⁻¹) < 1 := by
      by_contra IsSumExistsPred28
      push Not at IsSumExistsPred28
      have h' := mul_le_mul_left IsSumExistsPred28 (O.valuation b)
      rw [one_mul, ← map_mul, hcb, map_pow] at h'
      exact absurd hlt (not_lt.2 h')
    have hc0 : ω ^ m * b⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hω) (inv_ne_zero polynomial_rings_eq_lem_496)
    have hOu : SchemesCurvesSchemeNs O u := ⟨hO.1.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', log_height_le_lem_26, h_submodule_mem_hyp_78, hdom⟩ := hSt (G^[7] s) X.K O X.n u D (ω ^ m * b⁻¹)
      (matrix_linear_prop_lem_1156 (show G s ≤ G^[7] s from h_step_hyp_58940.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl) h_step_hyp_28284)
      h_le_hyp_4568 hOu hc0 hcU hvc h_mem_hyp_3830
    have h_step_hyp_58502 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → AlgOfSize (G^[k] s) u x → x ∈ O → x ∈ O' :=
      fun hk hx h_eq_hyp_5250 => (hdom _ (hU hk hx)).1 h_eq_hyp_5250
    have h_step_hyp_56332 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → AlgOfSize (G^[k] s) u x →
        AlgOfSize (G^[k] s) u x⁻¹ → O.valuation x = 1 → O'.valuation x = 1 := by
      intro k x hk hx hxi h1
      have hx0 : x ≠ 0 := by rintro rfl; simp at h1
      refine val_eq_lem_416 O' hx0 (h_step_hyp_58502 hk hx ((O.valuation_le_one_iff _).1 h1.le))
        (h_step_hyp_58502 hk hxi ((O.valuation_le_one_iff _).1 ?_))
      rw [map_inv₀, h1, inv_one]
    have hu' : ∀ i, O'.valuation (u i) = 1 := fun i =>
      h_step_hyp_56332 (k := 2) (by norm_num) (hU (by norm_num) (h_step_hyp_49602 (h0 (hu.2 i)))) (h_step_hyp_49602 (h_step_hyp_29152 i))
        (hunit i)
    have h_step_hyp_44964 : X.CoreArithmeticNs3170 O' := by
      refine ⟨⟨fun q => by simpa using log_height_le_lem_26.1 q, fun a => ?_⟩, fun a c hac => ?_⟩
      · exact h_step_hyp_58502 (k := 1) (by norm_num) (h_step_hyp_49602 (h0 (hy.2 a))) (hO.1.2 a)
      · exact h_step_hyp_56332 (k := 4) (by norm_num) (hU (by norm_num) (h_step_hyp_49602 (h_step_hyp_43706 a c)))
          (h_step_hyp_49602 (h_step_hyp_11684 a c)) (hO.2 a c hac)
    have h_step_hyp_50970 : SchemesCurvesSchemeNs O' u := ⟨h_step_hyp_44964.1.1, fun i => (O'.valuation_le_one_iff _).1 (hu' i).le⟩
    obtain ⟨I, hI⟩ := hSC X.K O' X.n u D hind h_le_hyp_4568 h_step_hyp_50970 h_submodule_mem_hyp_78
    refine ⟨O', (ω ^ m)⁻¹, ⟨u ∘ I, ⟨h_step_hyp_50970.1, fun i => h_step_hyp_50970.2 (I i)⟩,
      fun i => artin_galois_prop_lem_3028 h_supp_mem_hyp_26 (hu.2 (I i)), hI⟩,
      artin_galois_prop_lem_3028 (hG.le le_rfl (by norm_num)) hl, ?_, ?_⟩
    · intro hbl
      have hc' := (hdom _ hcU).2 hvc
      have h1 : ω ^ m * b⁻¹ * (b * (ω ^ m)⁻¹) = 1 := by field_simp
      have h' := mul_le_of_le_one_right' (a := O'.valuation (ω ^ m * b⁻¹))
        ((O'.valuation_le_one_iff _).2 hbl)
      rw [← map_mul, h1, map_one] at h'
      exact lt_irrefl _ (lt_of_le_of_lt h' hc')
    · intro f hf
      obtain ⟨u'', h_step_hyp_30066, h_step_hyp_40222⟩ := hf O' log_height_le_lem_26
      have hu'' := h_step_hyp_30066 h_step_hyp_44964
      have h_eq_hyp_2196 : O'.valuation (matrix_linear_eq_lem_128 D u'') ≤ 1 := (O'.valuation_le_one_iff _).2
        (matrix_linear_mem_lem_1742 O' D h_submodule_mem_hyp_78 fun l => (O'.valuation_le_one_iff _).1 (hu'' l).le)
      have hvol : O'.valuation (matrixLinearDef_1496 (⇑X.D) u'') ≤ O'.valuation ω := by
        rw [val_eq_lem_470 O' _ hu'', hchain u'', map_mul, h_step_hyp_59272, val_eq_lem_470 O' _ hu']
        exact mul_le_of_le_one_left' h_eq_hyp_2196
      have hf' : O'.valuation f ≤ O'.valuation ω ^ m :=
        le_trans (by simpa [ConvexMeasureNs2086.Le] using h_step_hyp_40222) (pow_le_pow_left' hvol m)
      rw [← O'.valuation_le_one_iff]
      by_contra hgt
      push Not at hgt
      have hpos : 0 < O'.valuation (ω ^ m) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hω)
      have h' := mul_lt_mul_of_pos_right hgt hpos
      rw [one_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω), mul_one, map_pow] at h'
      exact absurd hf' (not_le.2 h')

end Arithmetic2.MilnorWood.PolynomialRingsNs966
