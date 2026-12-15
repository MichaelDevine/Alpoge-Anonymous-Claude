module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.CombinatoricsGraph.CombinatoricsGraphCountNCountProdEq2
public import Proofs.WittSubspace.WittSubspaceValuesNsValuesMatrixLinearEq
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsMvpoly
public import Proofs.WittSubspace.LogCotangentAbsExistsPred4
public import Proofs.AbelianHeights.LogCotangentDiscrLogAbs
public import Proofs.AbelianHeights.LogCotangentAbelianHeightsLePart2
public import Proofs.PolynomialRings.CoreArithmeticNs190ValueMatrixLinearEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace WittSubspaceNs290
open NumberField Height Module MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

variable {G : ℕ → ℕ}

theorem polynomial_rings_lt_lem_234 (hG : CoreArithmeticNs3170 G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

theorem core_arithmetic_le_lem_262 (hG : CoreArithmeticNs3170 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (polynomial_rings_lt_lem_234 hG _).le

theorem artin_galois_le_lem_3310 (hG : CoreArithmeticNs3170 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; have := polynomial_rings_lt_lem_234 hG (G^[i] b); omega

theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact (Monotone.iterate hG.1 i hb).trans (core_arithmetic_le_lem_262 hG t _)

theorem abelian_heights_le_lem_614 (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  set X := G^[i] b
  have hsq : (X + 2) ^ 2 ≤ (X + 2) ^ (X + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG' : (X + 2) ^ (X + 2) ≤ G^[i + 1] b := by rw [Function.iterate_succ_apply']; exact hG.2 X
  have hxy : x * y ≤ X * X := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

theorem abelian_heights_le_lem_1150 {G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h := matrix_eq_zero_lem_168.2 b
  simp only [Function.iterate_one, jump] at h
  refine le_trans (combinatorics_graph_le_lem_1586 matrix_eq_zero_lem_168.1 ?_ le_rfl) h
  have := artin_galois_le_lem_3310 matrix_eq_zero_lem_168.1 99 b
  omega

theorem matrix_linear_le_lem_1434 {τ R : Type} [CommRing R] (y : τ → R) {m : ℕ} (hm : 1 ≤ m) : AlgOfSize m y 0 := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hm, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp only [Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem mvpoly_poly_eq_lem_34 {σ : Type} (m : ℕ) : Bounded2 m (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one, Finset.sum_singleton, coeff_zero_one]
  exact Nat.one_le_two_pow


theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem artin_galois_prop_lem_2314 {Φ : ω.SchemesCurvesNs168 o ξ} {g g' : ℕ} (h : g ≤ g') (hΦ : Φ.PolynomialRingsNs1340 g c U T) : Φ.PolynomialRingsNs1340 g' c U T :=
  ⟨hΦ.1, hΦ.2.1.trans h, fun a b l => let ⟨q, hq, hq'⟩ := hΦ.2.2.1 a b l; ⟨q, witt_subspace_prop_of_mvpoly_poly_lem_190 h hq, hq'⟩,
    hΦ.2.2.2.1, hΦ.2.2.2.2.1, fun j => CoreArithmeticNs2600.artin_galois_prop_lem_3028 h (hΦ.2.2.2.2.2.1 j),
    fun l => ⟨CoreArithmeticNs2600.artin_galois_prop_lem_3028 h (hΦ.2.2.2.2.2.2 l).1, fun i => CoreArithmeticNs2600.artin_galois_prop_lem_3028 h ((hΦ.2.2.2.2.2.2 l).2 i)⟩⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_352 {τ R : Type} [CommRing R] [Nontrivial R] (w : τ → R) {m : ℕ} {p : MvPolynomial τ ℤ}
    (hp : Bounded2 m p) : QuotOfSize m w (aeval w p) :=
  ⟨p, 1, hp, mvpoly_poly_eq_lem_34 _, by simp, by simp⟩

end WittSubspaceNs290

open NumberField Height Module MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm WittSubspaceNs290

theorem witt_subspace_eq_lem_602 : WittSubspaceNs290 := by
  intro G G' matrix_eq_zero_lem_168 hT h_le_hyp_15198 h_le_hyp_1704 hLP g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ h_zmod_eq_hyp_14 ι' _ σ e h_zmod_eq_hyp_50 hcard h_ne_zero_hyp_1246 hNO F _ _ z
    hz V
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  set y := polynomialRingsDef_1208 c U ξ T
  have hind : AlgebraicIndependent ℚ y := hΦ.2.2.2.2.1
  have hcg := hΦ.2.1
  have h_card_le_hyp_136 : Fintype.card (U ⊕ T) ≤ g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := Finset.card_le_univ U
    have h2 := Finset.card_le_univ T
    rw [Fintype.card_fin] at h2
    omega
  have hnle : Φ.n ≤ g := by
    have h := Φ.independent.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  have h_card_le_hyp_374 : r + 1 ≤ g := by omega
  have h_le_hyp_2264 : Fintype.card γ ≤ g := by omega
  have h_eq_hyp_6070 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 hi g
  have core_arithmetic_le_of_exp_norm_lem : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have h_step_hyp_50860 : ∀ m a, m ≤ G' g → AlgOfSize m y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun m a hm ha =>
    hz a (CoreArithmeticNs2600.artin_galois_prop_lem_3028 hm ha)
  obtain ⟨S₀, h_step_hyp_8152, h_eq_hyp_2056⟩ := CombinatoricsGraphCountNs.card_le_lem_942 hG y hind (G g)
    (h_card_le_hyp_136.trans (by simpa using core_arithmetic_le_lem_262 hG 1 g))
  let S : Finset K := S₀.filter fun u => AlgOfSize (G g) y u
  have h_mem_hyp_2668 : ∀ u, AlgOfSize (G g) y u → u ∈ S := fun u hu => Finset.mem_filter.2 ⟨h_eq_hyp_2056 u hu, hu⟩
  have h_card_le_hyp_104 : S.card ≤ G^[4] g :=
    (Finset.card_filter_le _ _).trans (h_step_hyp_8152.trans (le_of_eq (Function.iterate_succ_apply G 3 g).symm))
  let s : Fin (r + 1) → ι' → K := fun b i => aeval (fun l => ξ l / ξ b) (σ i)
  let c' : γ → K := fun j => algebraMap k K (c j)
  let E : ArtinGaloisNs758 := CoreArithmeticNs2600.polynomialRingsDef_336 hΦ
  let m₂ : ℕ := G^[6] g
  let g₁ : ℕ := G^[8] g
  let h_step_hyp_15730 : Fin (r + 1) → ι' → Fin (r + 1) ⊕ ι' ⊕ (S × Fin Φ.n) → K := fun b i₀ =>
    Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => s b i / s b i₀) fun p => Φ.D p.2 p.1.1 / p.1.1)
  have h_step_hyp_62314 : ∀ l, AlgOfSize g y (ξ l) := fun l => (hΦ.2.2.2.2.2.2 l).1
  have h_step_hyp_260 : ∀ b, ξ b ≠ 0 → ∀ l, AlgOfSize (G g) y (ξ l / ξ b) := fun b hb l =>
    CoreArithmeticNs2600.polynomial_rings_prop_lem_174 hT hΦ hb l
  have hss : ∀ b, ξ b ≠ 0 → ∀ i, AlgOfSize (G^[2] g) y (s b i) := fun b hb i => by
    simpa using CoreArithmeticNs2600.artin_galois_prop_of_mvpoly_poly_lem_342 hT hG hΦ hb (h_ne_zero_hyp_1246 i)
  have h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G := hT.1.1
  have h_mem_hyp_2552 : ∀ b, ξ b ≠ 0 → ∀ i, AlgOfSize (G^[3] g) y (s b i)⁻¹ := fun b hb i => by
    have h := (h_mem_hyp_2498 E (G^[2] g) (s b i) (s b i) (hss b hb i) (hss b hb i)).2.2.2.1
    rw [core_arithmetic_le_of_exp_norm_lem] at h; exact h
  have hquot : ∀ b, ξ b ≠ 0 → ∀ i i₀, AlgOfSize (G^[4] g) y (s b i / s b i₀) := fun b hb i i₀ => by
    have h := (h_mem_hyp_2498 E (G^[3] g) (s b i) (s b i₀)⁻¹
      (CoreArithmeticNs2600.artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1586 hG (by norm_num) le_rfl) (hss b hb i)) (h_mem_hyp_2552 b hb i₀)).2.1
    rw [core_arithmetic_le_of_exp_norm_lem] at h
    rw [div_eq_mul_inv]; exact h
  have hc' : ∀ j, AlgOfSize g y (c' j) := fun j => CoreArithmeticNs2600.polynomial_rings_prop_lem_688 hΦ j
  have h_step_hyp_12012 : PolynomialRingsNs10.IsArtinGaloisEqPred4 G := hT.1.2.2.2.2.2.2.2.1
  have h_le_hyp_13138 : g ≤ G g := (polynomial_rings_lt_lem_234 hG g).le
  have h_step_hyp_36800 : ∀ u ∈ S, ∀ i, AlgOfSize (G^[3] g) y (Φ.D i u / u) := fun u hu i => by
    have h_step_hyp_39884 : AlgOfSize (G g) y u := (Finset.mem_filter.1 hu).2
    let D : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ
    have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 (G g) fun j => D (E.y j) := by
      refine ⟨h_card_le_hyp_136.trans h_le_hyp_13138, h_card_le_hyp_136.trans h_le_hyp_13138, ?_⟩
      rintro (j | t)
      · show AlgOfSize (G g) y (Φ.D i (algebraMap k K (c j)))
        rw [Derivation.map_algebraMap]
        exact matrix_linear_le_lem_1434 y ((Nat.zero_le g).trans_lt (polynomial_rings_lt_lem_234 hG g))
      · exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 h_le_hyp_13138 ((hΦ.2.2.2.2.2.2 t).2 i)
    have hD : AlgOfSize (G (G g)) y (Φ.D i u) := h_step_hyp_12012 E (G g) D u matrix_linear_le_lem_2438 h_step_hyp_39884
    have hinv : AlgOfSize (G (G g)) y u⁻¹ := (h_mem_hyp_2498 E (G g) u u h_step_hyp_39884 h_step_hyp_39884).2.2.2.1
    have h := (h_mem_hyp_2498 E (G (G g)) _ _ hD hinv).2.1
    rw [div_eq_mul_inv]; exact h
  have hm₂ : ∀ i ≤ 6, G^[i] g ≤ m₂ := fun i hi => combinatorics_graph_le_lem_1586 hG hi le_rfl
  have h_step_hyp_728 : E.ConvexMeasureNs1988 m₂ c' :=
    ⟨h_card_le_hyp_136.trans (hm₂ 0 (by norm_num)), h_le_hyp_2264.trans (hm₂ 0 (by norm_num)),
      fun j => CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hm₂ 0 (by norm_num)) (hc' j)⟩
  have h_ne_zero_hyp_1626 : ∀ b, ξ b ≠ 0 → ∀ i₀, E.ConvexMeasureNs1988 m₂ (h_step_hyp_15730 b i₀) := by
    intro b hb i₀
    refine ⟨h_card_le_hyp_136.trans (hm₂ 0 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have h5 : ∀ x ≤ G^[4] g, x ≤ G^[5] g := fun x hx => hx.trans (combinatorics_graph_le_lem_1586 hG (by norm_num) le_rfl)
      have h_le_hyp_7930 : g ≤ G^[4] g := core_arithmetic_le_lem_262 hG 4 g
      have hSn : S.card * Φ.n ≤ G^[5] g := (abelian_heights_le_lem_614 hG h_card_le_hyp_104 (hnle.trans h_le_hyp_7930)).2
      have h2 : r + 1 + Fintype.card ι' ≤ G^[5] g := (abelian_heights_le_lem_614 hG (h_card_le_hyp_374.trans h_le_hyp_7930) (hcard.trans h_le_hyp_7930)).1
      have core_arithmetic_eq_lem_23628 : r + 1 + Fintype.card ι' + S.card * Φ.n ≤ G^[6] g := (abelian_heights_le_lem_614 hG h2 hSn).1
      omega
    · rintro (l | i | p)
      · exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hm₂ 1 (by norm_num)) (h_step_hyp_260 b hb l)
      · exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hm₂ 4 (by norm_num)) (hquot b hb i i₀)
      · exact CoreArithmeticNs2600.artin_galois_prop_lem_3028 (hm₂ 3 (by norm_num)) (h_step_hyp_36800 p.1.1 p.1.2 p.2)
  have hgen : ∀ a : k, algebraMap k K a ∈ gen c' := by
    intro a
    have ha : a ∈ gen c := by rw [hΦ.1]; exact IntermediateField.mem_top
    have h := (IntermediateField.mem_map (gen c) (f := (algebraMap k K).toRatAlgHom)).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
    exact h
  have hint : ∀ b (hb : ξ b ≠ 0) i₀, s b i₀ ≠ 0 → ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) →
      (∀ q, h_step_hyp_15730 b i₀ q ∈ O) → (s b i₀)⁻¹ ∈ O := by
    intro b hb i₀ hs O h_mem_hyp_2236 h_mem_hyp_2612
    by_contra hf
    have hk : ∀ a, algebraMap k K a ∈ O := fun a => h_mem_hyp_2236 _ (hgen a)
    have h_eq_hyp_2826 : s b i₀ ∈ O := by
      rcases O.mem_or_inv_mem (s b i₀)⁻¹ with h | h
      · exact absurd h hf
      · simpa using h
    have hlt : O.valuation (s b i₀) < 1 := by
      rcases ((O.valuation_le_one_iff _).2 h_eq_hyp_2826).lt_or_eq with h | h
      · exact h
      · exfalso; apply hf
        rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have h_lt_hyp_1980 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1 := fun i => by
      have hq : O.valuation (s b i / s b i₀) ≤ 1 := (O.valuation_le_one_iff _).2 (h_mem_hyp_2612 (Sum.inr (Sum.inl i)))
      have he : aeval (fun l => ξ l / ξ b) (σ i) = (s b i / s b i₀) * s b i₀ := by rw [div_mul_cancel₀ _ hs]
      rw [he, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hlt
    obtain ⟨u, i, hu, hnot⟩ := hLP g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ h_zmod_eq_hyp_14 ι' σ h_ne_zero_hyp_1246 hNO O b hk hb
      (fun l => h_mem_hyp_2612 (Sum.inl l)) h_lt_hyp_1980
    exact hnot (h_mem_hyp_2612 (Sum.inr (Sum.inr (⟨u, h_mem_hyp_2668 u hu⟩, i))))
  have h_eq_hyp_4530 : IsSumLePred28 G := hT.2.2.2.2.2.1
  obtain ⟨ν, h_le_hyp_8874, hν, h_step_hyp_39762⟩ := WittSubspaceValuesNs.inf_place_log_le_of_mvpoly_poly_lem hG h_eq_hyp_4530 (G m₂) c' z
    (fun j => (h_step_hyp_50860 g _ (by simpa using h_eq_hyp_6070 0 (by norm_num)) (hc' j)).1)
    (fun bp abelian_heights_eq_lem_1782 coeff_ne_zero_of_val_lem => (h_step_hyp_50860 _ _ (show G (G (G^[6] g)) ≤ G' g by rw [core_arithmetic_le_of_exp_norm_lem, core_arithmetic_le_of_exp_norm_lem]; exact h_eq_hyp_6070 8 (by norm_num))
      ((hT.1.2.1 E (G m₂) γ).1 c' (aeval c' bp) (fun l => CoreArithmeticNs2600.artin_galois_prop_lem_3028
        ((hm₂ 0 (by norm_num)).trans (polynomial_rings_lt_lem_234 hG _).le) (hc' l))
        (witt_subspace_prop_of_mvpoly_poly_lem_352 c' abelian_heights_eq_lem_1782))).2 coeff_ne_zero_of_val_lem)
  let B : Type := Option {β : K × Fin Φ.n // AlgOfSize g₁ y β.1 ∧ Φ.D β.2 β.1 ≠ 0}
  let h_mvpoly_poly_hyp_78 : B → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  have h_mem_hyp_3572 : ∀ v : AbsoluteValue F ℝ, ∃ β : B, 1 ≤ v (h_mvpoly_poly_hyp_78 β) ∧
      ∀ u ∈ S, ∀ i, v (z.val (Φ.D i u / u)) ≤ v (h_mvpoly_poly_hyp_78 β) := by
    intro v
    let CombinatoricsGraphNs812 : Finset (K × Fin Φ.n) := (S ×ˢ Finset.univ).filter fun p => Φ.D p.2 p.1 ≠ 0
    have h_step_hyp_8946 : ∀ u ∈ S, ∀ i, Φ.D i u ≠ 0 → (u, i) ∈ CombinatoricsGraphNs812 := fun u hu i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, Finset.mem_univ _⟩, hi⟩
    have witt_subspace_eq_zero_lem_174 : ∀ u i, Φ.D i u = 0 → v (z.val (Φ.D i u / u)) = 0 := fun u i h => by
      rw [h, zero_div, WittSubspaceNs1084.CoreArithmeticNs190.artin_galois_eq_zero_lem_6, map_zero]
    by_cases hP : ∃ p ∈ CombinatoricsGraphNs812, 1 ≤ v (z.val (Φ.D p.2 p.1 / p.1))
    · obtain ⟨p, hp, hp1⟩ := hP
      obtain ⟨q, hq, h_step_hyp_48790⟩ := Finset.exists_max_image CombinatoricsGraphNs812 (fun p => v (z.val (Φ.D p.2 p.1 / p.1))) ⟨p, hp⟩
      have h_mem_hyp_2486 := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
      refine ⟨some ⟨q, CoreArithmeticNs2600.artin_galois_prop_lem_3028 (core_arithmetic_le_lem_262 hG 7 (G g)) (Finset.mem_filter.1 h_mem_hyp_2486).2,
        (Finset.mem_filter.1 hq).2⟩, (hp1.trans (h_step_hyp_48790 p hp)), fun u hu i => ?_⟩
      by_cases h_le_hyp_12454 : Φ.D i u = 0
      · rw [witt_subspace_eq_zero_lem_174 u i h_le_hyp_12454]; exact (zero_le_one.trans hp1).trans (h_step_hyp_48790 p hp)
      · exact h_step_hyp_48790 (u, i) (h_step_hyp_8946 u hu i h_le_hyp_12454)
    · push_neg at hP
      refine ⟨none, by simp [h_mvpoly_poly_hyp_78], fun u hu i => ?_⟩
      have h1 : v (h_mvpoly_poly_hyp_78 none) = 1 := by simp [h_mvpoly_poly_hyp_78]
      rw [h1]
      by_cases h_le_hyp_12454 : Φ.D i u = 0
      · rw [witt_subspace_eq_zero_lem_174 u i h_le_hyp_12454]; exact zero_le_one
      · exact (hP (u, i) (h_step_hyp_8946 u hu i h_le_hyp_12454)).le
  choose pick h_step_hyp_2752 h_step_hyp_59604 using h_mem_hyp_3572
  have h_eq_hyp_322 : ∀ v : AbsoluteValue F ℝ,
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (G m₂) + Real.log (ν v) + G m₂ * Real.log (v (h_mvpoly_poly_hyp_78 (pick v))) ∧
      (IsNonarchimedean v → Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (ν v) + G m₂ * Real.log (v (h_mvpoly_poly_hyp_78 (pick v)))) := by
    intro v
    set μ := v (h_mvpoly_poly_hyp_78 (pick v)) with h_step_hyp_22160
    have hμ1 : 1 ≤ μ := h_step_hyp_2752 v
    have h_le_hyp_736 : (1 : ℝ) ≤ G m₂ := by exact_mod_cast (Nat.zero_le m₂).trans_lt (polynomial_rings_lt_lem_234 hG m₂)
    have h_eq_hyp_1946 : 0 ≤ Real.log μ := Real.log_nonneg hμ1
    have h_log_hyp_424 : 0 ≤ Real.log (ν v) := Real.log_nonneg (h_le_hyp_8874 v)
    have h_log_le_hyp_990 : 0 ≤ Real.log (G m₂) := Real.log_nonneg h_le_hyp_736
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have matrix_linear_le_lem_796 : z.val (ξ o) = 1 := by rw [Φ.mvpolyPolyCardDef_18.2.1]; exact WittSubspaceNs1084.CoreArithmeticNs190.tensor_liouville_eq_zero_lem_2 z
    have polynomial_rings_eq_lem_496 : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [matrix_linear_le_lem_796, h, map_zero, map_one] at this
      linarith
    have h_mem_hyp_2296 : ξ b ≠ 0 := fun h => polynomial_rings_eq_lem_496 (by rw [h]; exact WittSubspaceNs1084.CoreArithmeticNs190.artin_galois_eq_zero_lem_6 z)
    have hg' : g ≤ G' g := by simpa using h_eq_hyp_6070 0 (by norm_num)
    have h_mem_hyp_4170 : ξ b ∈ z.A := (h_step_hyp_50860 g _ hg' (h_step_hyp_62314 b)).1
    have hsA : ∀ i, s b i ∈ z.A := fun i => (h_step_hyp_50860 _ _ (h_eq_hyp_6070 2 (by norm_num)) (hss b h_mem_hyp_2296 i)).1
    have h_step_hyp_49394 : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
      le_antisymm (ciSup_le fun l => hbmax l (Finset.mem_univ _)) (le_ciSup (f := fun l => v (z.val (ξ l))) (Finite.bddAbove_range _) b)
    have zmodDef_48 : ∀ i, v (z.val (aeval ξ (σ i))) = v (z.val (s b i)) * v (z.val (ξ b)) ^ e := fun i => by
      rw [WittSubspaceNs1076.witt_subspace_eq_of_mvpoly_poly_lem_384 σ (h_zmod_eq_hyp_50 i) h_mem_hyp_2296]
      show v (z.val (s b i * ξ b ^ e)) = _
      rw [WittSubspaceNs1084.CoreArithmeticNs190.artin_galois_mem_lem_24 z (hsA i) (pow_mem h_mem_hyp_4170 e), WittSubspaceNs1084.CoreArithmeticNs190.artin_galois_eq_zero_lem_8 z h_mem_hyp_4170, map_mul, map_pow]
    have h_lt_hyp_2154 : 0 < v (z.val (ξ b)) ^ e := pow_pos (v.pos polynomial_rings_eq_lem_496) e
    have h_abs_hyp_36 : Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) =
        Real.log (⨆ i, v (z.val (s b i)))⁻¹ := by
      rw [h_step_hyp_49394, show (⨆ i, v (z.val (aeval ξ (σ i)))) = (⨆ i, v (z.val (s b i))) * v (z.val (ξ b)) ^ e by
        rw [Real.iSup_mul_of_nonneg h_lt_hyp_2154.le]; exact iSup_congr zmodDef_48]
      rw [div_mul_cancel_right₀ h_lt_hyp_2154.ne']
    rw [h_abs_hyp_36]
    by_cases coeff_ne_zero_of_val_lem : ∃ i, z.val (s b i) ≠ 0
    swap
    · push_neg at coeff_ne_zero_of_val_lem
      have h0 : (⨆ i, v (z.val (s b i))) = 0 := by
        simp only [coeff_ne_zero_of_val_lem, map_zero]; exact Real.iSup_const_zero
      rw [h0, inv_zero, Real.log_zero]
      constructor
      · positivity
      · intro _; positivity
    obtain ⟨i₁, hi₁⟩ := coeff_ne_zero_of_val_lem
    haveI : Nonempty ι' := ⟨i₁⟩
    obtain ⟨i₀, -, h_step_hyp_45382⟩ := Finset.exists_max_image Finset.univ (fun i => v (z.val (s b i))) Finset.univ_nonempty
    have hs0 : z.val (s b i₀) ≠ 0 := fun h => by
      have := h_step_hyp_45382 i₁ (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hi₁ (v.eq_zero.1 (le_antisymm this (v.nonneg _)))
    have hsK : s b i₀ ≠ 0 := fun h => hs0 (by rw [h]; exact WittSubspaceNs1084.CoreArithmeticNs190.artin_galois_eq_zero_lem_6 z)
    have h_step_hyp_30506 : (⨆ i, v (z.val (s b i))) = v (z.val (s b i₀)) :=
      le_antisymm (ciSup_le fun i => h_step_hyp_45382 i (Finset.mem_univ _)) (le_ciSup (f := fun i => v (z.val (s b i))) (Finite.bddAbove_range _) i₀)
    have hfA : (s b i₀)⁻¹ ∈ z.A := (h_step_hyp_50860 _ _ (h_eq_hyp_6070 3 (by norm_num)) (h_mem_hyp_2552 b h_mem_hyp_2296 i₀)).1
    have h_step_hyp_6358 : z.val (s b i₀)⁻¹ = (z.val (s b i₀))⁻¹ := (WittSubspaceNs1084.CoreArithmeticNs190.abs_ne_zero_lem z (hsA i₀) hfA hsK).1
    have hylt : ∀ q, v (z.val (h_step_hyp_15730 b i₀ q)) ≤ μ := by
      rintro (l | i | p)
      · refine le_trans ?_ hμ1
        have h_step_hyp_25724 : ξ l / ξ b ∈ z.A := (h_step_hyp_50860 _ _ (h_eq_hyp_6070 1 (by norm_num)) (by simpa using h_step_hyp_260 b h_mem_hyp_2296 l)).1
        have h := WittSubspaceNs1084.CoreArithmeticNs190.artin_galois_mem_lem_24 z h_step_hyp_25724 h_mem_hyp_4170
        rw [div_mul_cancel₀ _ h_mem_hyp_2296] at h
        have hl := hbmax l (Finset.mem_univ _)
        show v (z.val (ξ l / ξ b)) ≤ 1
        rw [h, map_mul] at hl
        nlinarith [v.pos polynomial_rings_eq_lem_496, v.nonneg (z.val (ξ l / ξ b))]
      · refine le_trans ?_ hμ1
        show v (z.val (s b i / s b i₀)) ≤ 1
        rw [div_eq_mul_inv, WittSubspaceNs1084.CoreArithmeticNs190.artin_galois_mem_lem_24 z (hsA i) hfA, h_step_hyp_6358, map_mul, map_inv₀]
        rw [mul_inv_le_iff₀ (v.pos hs0), one_mul]
        exact h_step_hyp_45382 i (Finset.mem_univ _)
      · exact h_step_hyp_59604 v p.1.1 p.1.2 p.2
    have h_eq_hyp_8532 : IsTendstoExistsPred6 (G m₂) E.y z := fun a ha => hz a (CoreArithmeticNs2600.artin_galois_prop_lem_3028 (by
      rw [← Function.iterate_succ_apply' G 6 g]; exact h_eq_hyp_6070 7 (by norm_num)) ha)
    have h_eq_hyp_2616 := h_le_hyp_15198 E m₂ γ _ c' (h_step_hyp_15730 b i₀) (s b i₀)⁻¹ h_step_hyp_728 (h_ne_zero_hyp_1626 b h_mem_hyp_2296 i₀)
      (CoreArithmeticNs2600.artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1586 hG (by norm_num) le_rfl) (h_mem_hyp_2552 b h_mem_hyp_2296 i₀))
      (hint b h_mem_hyp_2296 i₀ hsK) F z h_eq_hyp_8532 v μ (ν v) hμ1 (h_le_hyp_8874 v) hylt (fun a ha h_le_hyp_12114 => hν v a ha h_le_hyp_12114)
    have h_finrank_le_hyp_114 : 0 < v (z.val (s b i₀)⁻¹) := by rw [h_step_hyp_6358]; exact v.pos (inv_ne_zero hs0)
    have hinv : Real.log (⨆ i, v (z.val (s b i)))⁻¹ = Real.log (v (z.val (s b i₀)⁻¹)) := by
      rw [h_step_hyp_30506, h_step_hyp_6358, map_inv₀]
    rw [hinv]
    have h_lt_hyp_1674 : 0 < μ ^ G m₂ := pow_pos (by linarith) _
    constructor
    · calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (G m₂ * ν v * μ ^ G m₂) := Real.log_le_log h_finrank_le_hyp_114 h_eq_hyp_2616.1
        _ = _ := by
          rw [Real.log_mul (ne_of_gt (mul_pos (by linarith) (by linarith [h_le_hyp_8874 v]))) h_lt_hyp_1674.ne',
            Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith [h_le_hyp_8874 v])), Real.log_pow]
    · intro hna
      calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (ν v * μ ^ G m₂) := Real.log_le_log h_finrank_le_hyp_114 (h_eq_hyp_2616.2 hna)
        _ = _ := by rw [Real.log_mul (ne_of_gt (by linarith [h_le_hyp_8874 v])) h_lt_hyp_1674.ne', Real.log_pow]
  have hΦ₁ : Φ.PolynomialRingsNs1340 g₁ c U T := artin_galois_prop_lem_2314 (core_arithmetic_le_lem_262 hG 8 g) hΦ
  have h_step_hyp_38890 : IsTendstoExistsPred6 (G g₁) y z := fun a ha => hz a (CoreArithmeticNs2600.artin_galois_prop_lem_3028 (by
    rw [← Function.iterate_succ_apply' G 8 g]; exact h_eq_hyp_6070 9 (by norm_num)) ha)
  let a : InfinitePlace F → B := fun v => pick v.1
  let b' : FinitePlace F → B := fun w => if w ∈ V then pick w.1 else none
  have hframe := h_le_hyp_1704 g₁ γ k c r ι ρ hρ ω K o ξ Φ U T hΦ₁ F z h_step_hyp_38890 a b'
  have h_sum_hyp_208 : ∑ v : InfinitePlace F, v.mult * Real.log (v.1 (h_mvpoly_poly_hyp_78 (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (h_mvpoly_poly_hyp_78 (pick w.1))) - ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      infPlaceFinPlaceDef_4 (B := B) h_mvpoly_poly_hyp_78 (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b' := by
    have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
      Real.log_natCast_nonneg _
    unfold infPlaceFinPlaceDef_4
    rw [finsum_eq_sum_of_support_subset _ (s := V) (fun w hw => by
      by_contra hV
      apply hw
      have h1 : w (1 : F) = 1 := AbsoluteValue.map_one w.1
      have hV' : w ∉ V := fun h => hV (Finset.mem_coe.2 h)
      simp [b', hV', h_mvpoly_poly_hyp_78, h1])]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    refine add_le_add (le_of_eq rfl) (Finset.sum_le_sum fun w hw => ?_)
    simp only [b', if_pos hw]
    have h_log_hyp_210 : Real.log (w.1 (h_mvpoly_poly_hyp_78 (pick w.1))) = Real.log (w (h_mvpoly_poly_hyp_78 (pick w.1))) := rfl
    split_ifs
    · exact le_rfl
    · linarith [hN w]
  have h_step_hyp_33206 : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w x y => FinitePlace.add_le w x y
  have h_step_hyp_44948 : IsFinrankSumExistsPred e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (h_mvpoly_poly_hyp_78 (pick v.1)))) +
      ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (h_mvpoly_poly_hyp_78 (pick w.1)))) := by
    unfold IsFinrankSumExistsPred
    exact add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_eq_hyp_322 v.1).1 (by positivity))
      (Finset.sum_le_sum fun w _ => (h_eq_hyp_322 w.1).2 (h_step_hyp_33206 w))
  have h_step_hyp_6248 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (h_mvpoly_poly_hyp_78 (pick v.1)))) =
      (∑ v : InfinitePlace F, (v.mult : ℝ)) * Real.log (G m₂) + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
        G m₂ * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (h_mvpoly_poly_hyp_78 (pick v.1))) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (h_mvpoly_poly_hyp_78 (pick w.1)))) =
      ∑ w ∈ V, Real.log (ν w.1) + G m₂ * ∑ w ∈ V, Real.log (w.1 (h_mvpoly_poly_hyp_78 (pick w.1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hν' := h_step_hyp_39762 V
  have h_ne_zero_hyp_124 : ∑ j, logHeight₁ (z.val (c' j)) = ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) := rfl
  have hgd : g ≤ g + finrank ℚ F := Nat.le_add_right _ _
  have n1 : G m₂ ≤ G' g := by rw [core_arithmetic_le_of_exp_norm_lem]; exact h_eq_hyp_6070 7 (by norm_num)
  have h_step_hyp_17860 : G m₂ = G^[7] g := core_arithmetic_le_of_exp_norm_lem 6
  have h_step_hyp_51042 : G^[3] (G m₂ + Fintype.card γ) ≤ G^[11] g := by
    have h_dvd_hyp_98 : G m₂ + Fintype.card γ ≤ G^[8] g :=
      (abelian_heights_le_lem_614 hG h_step_hyp_17860.le (h_le_hyp_2264.trans (core_arithmetic_le_lem_262 hG 7 g))).1
    have := Monotone.iterate hG.1 3 h_dvd_hyp_98
    rwa [← Function.iterate_add_apply] at this
  have polynomial_rings_not_lem_24 : G m₂ * (g + 1) ≤ g₁ + 1 := by
    have := (abelian_heights_le_lem_614 hG h_step_hyp_17860.le ((polynomial_rings_lt_lem_234 hG g).trans_le (combinatorics_graph_le_lem_1586 hG (i := 1) (by norm_num) le_rfl))).2
    exact this.trans (Nat.le_succ _)
  have convexMeasureDef_106 : G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) ≤ G' g := by
    have h_step_hyp_41504 : G g₁ = G^[9] g := core_arithmetic_le_of_exp_norm_lem 8
    have hp : G m₂ * G g₁ ≤ G^[10] g :=
      (abelian_heights_le_lem_614 hG (h_step_hyp_17860.le.trans (combinatorics_graph_le_lem_1586 hG (by norm_num) le_rfl)) h_step_hyp_41504.le).2
    have := (abelian_heights_le_lem_614 hG (hp.trans (combinatorics_graph_le_lem_1586 hG (by norm_num) le_rfl)) h_step_hyp_51042).1
    exact this.trans (h_eq_hyp_6070 12 (by norm_num))
  have polynomial_rings_le_lem_1608 : finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    set b := g + finrank ℚ F
    have up : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun h hij =>
      h.trans (combinatorics_graph_le_lem_1586 hG hij le_rfl)
    have gb : ∀ i, G^[i] g ≤ G^[i] b := fun i => combinatorics_graph_le_lem_1586 hG le_rfl hgd
    have hdb : ∀ i, finrank ℚ F ≤ G^[i] b := fun i => (Nat.le_add_left _ _).trans (core_arithmetic_le_lem_262 hG i b)
    have h_measurable_hyp_90 : G m₂ ≤ G^[7] b := h_step_hyp_17860.le.trans (gb 7)
    have x1 : finrank ℚ F * G m₂ ≤ G^[8] b := (abelian_heights_le_lem_614 hG (hdb 7) h_measurable_hyp_90).2
    have core_arithmetic_le_lem_5742 : G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F ≤ G^[12] b :=
      (abelian_heights_le_lem_614 hG (h_step_hyp_51042.trans (gb 11)) (hdb 11)).2
    have hs : g₁ + finrank ℚ F ≤ G^[9] b := (abelian_heights_le_lem_614 hG (gb 8) (hdb 8)).1
    have h_le_hyp_13034 : G (g₁ + finrank ℚ F) ≤ G^[10] b := by
      exact (hG.1 hs).trans_eq (Function.iterate_succ_apply' G 9 b).symm
    have core_arithmetic_le_lem_5916 : G m₂ * G (g₁ + finrank ℚ F) ≤ G^[11] b := (abelian_heights_le_lem_614 hG (up h_measurable_hyp_90 (by norm_num)) h_le_hyp_13034).2
    have h_step_hyp_24906 := (abelian_heights_le_lem_614 hG (up x1 (by norm_num)) core_arithmetic_le_lem_5742).1
    have h_eq_hyp_7880 := (abelian_heights_le_lem_614 hG h_step_hyp_24906 (up core_arithmetic_le_lem_5916 (by norm_num))).1
    exact h_eq_hyp_7880.trans (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by norm_num) b)
  unfold PolynomialRingsNs1216.mvpolyPolyDef_786 at hframe ⊢
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := PolynomialRingsNs1216.discr_log_abs_le_lem_26 F
  have h_log_height_le_hyp_16 : 0 ≤ logHeight fun l => z.val (ξ l) := logHeight_nonneg _
  have h_le_hyp_6900 : 0 ≤ ω.IsPrimeSpectrumIdealNormIdealExistsPred14 fun l => z.val (ξ l) := PolynomialRingsNs1216.abelian_heights_le_of_mvpoly_poly_lem_22 ω _
  have h_le_hyp_8412 : 0 ≤ ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) :=
    Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_step_hyp_50254 : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have h_le_hyp_5058 : (0 : ℝ) ≤ G m₂ := Nat.cast_nonneg _
  have h_log_hyp_184 : Real.log (G m₂) ≤ G m₂ := (Real.log_le_sub_one_of_pos (by
    exact_mod_cast (Nat.zero_le m₂).trans_lt (polynomial_rings_lt_lem_234 hG m₂))).trans (by linarith)
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have val_fld_5594 : (0 : ℝ) ≤ (G^[3] (G m₂ + Fintype.card γ) : ℕ) := Nat.cast_nonneg _
  have h_le_hyp_694 := h_sum_hyp_208.trans hframe
  have r1 : (finrank ℚ F : ℝ) * Real.log (G m₂) ≤ finrank ℚ F * G m₂ * (1 + Real.log |(discr F : ℝ)|) := by
    exact (mul_le_mul_of_nonneg_left h_log_hyp_184 core_arithmetic_exists_lem_828).trans (le_mul_of_one_le_right (mul_nonneg core_arithmetic_exists_lem_828 h_le_hyp_5058) hL)
  have r2 : (G m₂ : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (h_mvpoly_poly_hyp_78 (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (h_mvpoly_poly_hyp_78 (pick w.1)))) ≤ G m₂ * ((1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) +
      G g₁ * ((ω.IsPrimeSpectrumIdealNormIdealExistsPred14 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) +
      G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
      ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :=
    mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_5058
  have matrix_linear_le_lem_238 : ((finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (by exact_mod_cast polynomial_rings_le_lem_1608) (by linarith)
  have matrix_linear_le_lem_1950 : (G m₂ : ℝ) * (1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) ≤ 1 / ((g : ℝ) + 1) * (logHeight fun l => z.val (ξ l)) := by
    refine mul_le_mul_of_nonneg_right ?_ h_log_height_le_hyp_16
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast polynomial_rings_not_lem_24
  have val_fld_864 : ((G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * ((ω.IsPrimeSpectrumIdealNormIdealExistsPred14 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ G' g * ((ω.IsPrimeSpectrumIdealNormIdealExistsPred14 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast convexMeasureDef_106) (by linarith)
  have prop_fld_2136 : (G m₂ : ℝ) * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ G' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_le_mul_of_nonneg_right (by exact_mod_cast n1) h_step_hyp_50254
  have prop_fld_1418 : ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F ≤
      ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
    exact le_mul_of_one_le_right (mul_nonneg val_fld_5594 core_arithmetic_exists_lem_828) hL
  have prop_fld_2338 : (0 : ℝ) ≤ ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * (ω.IsPrimeSpectrumIdealNormIdealExistsPred14 fun l => z.val (ξ l)) := mul_nonneg val_fld_5594 h_le_hyp_6900
  push_cast at matrix_linear_le_lem_238 val_fld_864
  rw [h_ne_zero_hyp_124] at hν'
  rw [hA, hB, h_step_hyp_6248] at h_step_hyp_44948
  linarith [h_step_hyp_44948, hν', r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136, prop_fld_1418, prop_fld_2338]

end Corollaries.LogCotangent
