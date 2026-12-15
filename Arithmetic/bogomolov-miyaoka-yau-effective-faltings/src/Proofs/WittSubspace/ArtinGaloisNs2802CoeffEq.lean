module
public import Proofs.ArtinGalois.ArtinGaloisNs2802ValuesPolynomialRingsEq
public import Proofs.ArtinGalois.ArtinGaloisNs2802CombinatoricsGraphLe
public import Proofs.WittSubspace.ArtinGaloisNs2802MvpolyPolyFin
public import Proofs.WittSubspace.PolynomialRingsNs1850FinPlaceNe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open NumberField Height Module MvPolynomial AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm

open Classical in
theorem coeff_eq_of_val_lem {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (S : MatrixLinearNs708) (g : ℕ) (θ : S.k)
    (hS : S.PolynomialRingsNs1340 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C) (val_fld_4140 : ∀ i, Exceptional g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.IsAbelianHeightsEqZeroPred8 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_2 b (o j) (fun l => y (j, l)) D = n j • w D i) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => mvpolyPolyAbsDef θ lam y t)
    (log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize m (fun t : T₀ => mvpolyPolyAbsDef θ lam y t) (mvpolyPolyAbsDef θ lam y i))
    (deriv_sum_eq_of_coeff_lem : Basis (Fin T₀.card) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (h_sum_hyp_218 : CoreArithmeticNs3310.IsWittSubspaceEqPred632 (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem) (polynomialRingsDef_90 T₀)) (j₀ : Fin N) {e : ℕ}
    (J : Fin e → Fin T₀.card → Fin p) :
    ∃ (B : Finset (Fin T₀.card → gen (mvpolyPolyAbsDef θ lam y))) (𝒢 : Finset (gen (mvpolyPolyAbsDef θ lam y))),
      B.card ≤ G^[20] m ∧
      (∀ β ∈ B, (∀ i, QuotOfSize 2 (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x (β i)) ∧
        (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).matrixDetDef_90 β ≠ 0) ∧
      Field.FewOptimal (G^[20] m) ((polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x ∘ polynomialRingsDef_90 T₀) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 (gen (mvpolyPolyAbsDef θ lam y)) F), (∀ t ∈ 𝒢, t ∈ z.A) →
        (∀ b, (polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).x b ∈ z.A) →
        (∃ s, z.val (mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem (J s)) ≠ 0) → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, IsFinPlacePropPred2 S.ω.Λ v fun l => z.val (core_arithmetic_nonempty_lem S θ lam y j l)) →
        ∃ (a : InfinitePlace F → B) (b : FinitePlace F → B),
          logHeight (fun s => z.val (mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem (J s))) ≤
            infPlaceFinPlaceDef_4 (fun β : B => z.val ((polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).matrixDetDef_90 (β : Fin T₀.card → gen (mvpolyPolyAbsDef θ lam y))))
              (fun β i => z.val ((β : Fin T₀.card → gen (mvpolyPolyAbsDef θ lam y)) i)) a b +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + G^[20] (m + finrank ℚ F) := by
  obtain ⟨_, hD, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hD.2.2.2.1
  have h_le_hyp_10964 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  obtain ⟨h_card_le_hyp_118, h_step_hyp_25968, h_step_hyp_39190⟩ := artin_galois_prop_lem_2452 hL hG S g θ hS hθ C N p n o y lam val_fld_4140
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m hgm hcard T₀ hind log_height_finrank_log_le_lem_8 deriv_sum_eq_of_coeff_lem h_sum_hyp_218
  refine ⟨frames S θ lam y deriv_sum_eq_of_coeff_lem, mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem, h_card_le_hyp_118,
    fun β hβ => ⟨h_step_hyp_25968 β hβ, (Finset.mem_filter.1 hβ).2⟩, h_step_hyp_39190, ?_⟩
  intro F _ _ z h_mem_hyp_1534 hxA ⟨s₀, hs₀⟩ T hT
  have hx : ∀ b, combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y) b ∈ z.A := hxA
  have hy' : ∀ j, 0 < n j ∧ S.ω.IsAbelianHeightsEqZeroPred8 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_2 b (o j) (fun l => y (j, l)) D = n j • w D i :=
    fun j => ⟨(hy j).1, (hy j).2.2.1, (hy j).2.2.2⟩
  have h_step_hyp_13372 : artinGaloisDef_64 S θ lam y hθ ∈ z.A := h_mem_hyp_1534 _ (by simp [mvpolyPolyCoeffDef])
  have h_coeff_ne_hyp : z.val (core_arithmetic_nonempty_lem S θ lam y j₀ (o j₀)) = 1 := by
    rw [show core_arithmetic_nonempty_lem S θ lam y j₀ (o j₀) = 1 from Subtype.ext (hy j₀).2.2.1.2.1, tensor_liouville_eq_zero_lem_2]
  set integralDef_28 : Fin e → F := fun s => z.val (mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem (J s))
  set PB : (F → ℝ) → ℝ := fun f => IsSumProdLtPred f g (artinGaloisDef_1500 S θ lam y hθ z)
  have h_le_hyp_15198 : ∀ f, 0 ≤ PB f := fun f => Finset.prod_nonneg fun q _ =>
    pow_nonneg ((zero_le_one).trans (le_max_left _ _)) _
  have h_step_hyp_62560 : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2) i,
      coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i)) ∈ IsCardAbsSumLePred2 S θ lam y := fun j b τ ε i =>
    Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩
  have hframe : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2),
      z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))) ≠ 0 →
      (fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y deriv_sum_eq_of_coeff_lem := fun j b τ ε h =>
    (artin_galois_mem_lem_426 S θ lam y hθ n deriv_sum_eq_of_coeff_lem _ (h_step_hyp_62560 j b τ ε)
      fun h0 => h (by rw [h0, artin_galois_eq_zero_lem_6])).1
  have h_step_hyp_46060 : ∀ (f : F → ℝ) (K L : ℝ), f (integralDef_28 s₀) ≤ K * L → 0 < f (integralDef_28 s₀) → L ≠ 0 := by
    intro f K L h1 h2 h3
    rw [h3, mul_zero] at h1
    linarith
  set h_step_hyp_6164 : Fin (S.r + 1) → Fin (S.r + 1) → Fin 2 := fun b l =>
    if l ∉ S.ω.Λ b ∧ z.val (core_arithmetic_nonempty_lem S θ lam y j₀ l) = 0 then 1 else 0 with h_step_hyp_37180
  have h_mem_hyp_3260 : ∀ b, ∀ l ∈ S.ω.Λ b, h_step_hyp_6164 b l = 0 := fun b l hl => by simp [h_step_hyp_37180, hl]
  have h_step_hyp_38576 : ∀ b, z.val (core_arithmetic_nonempty_lem S θ lam y j₀ b) ≠ 0 → ∀ l,
      z.val (coreArithmeticDef_646 S θ lam y j₀ b l (h_step_hyp_6164 b l)) ≠ 0 := by
    intro b hb l
    rw [polynomial_rings_eq_lem_5072 S θ lam y hθ n deriv_sum_eq_of_coeff_lem z h_mem_hyp_1534 hx j₀ b l _ hb]
    by_cases hl : l ∈ S.ω.Λ b
    · rw [h_mem_hyp_3260 b l hl]
      simpa using div_ne_zero (witt_subspace_ne_zero_lem_36 S θ lam y g hS hθ o (fun j => (hy j).2.2.1) z h_step_hyp_13372
        hx j₀ b hb l hl) hb
    · by_cases h0 : z.val (core_arithmetic_nonempty_lem S θ lam y j₀ l) = 0
      · simp [h_step_hyp_37180, hl, h0]
      · simpa [h_step_hyp_37180, hl, h0] using div_ne_zero h0 hb
  have h_step_hyp_21654 : ∀ b, z.val (core_arithmetic_nonempty_lem S θ lam y j₀ b) ≠ 0 → ∀ l ∉ S.ω.Λ b,
      z.val (coreArithmeticDef_646 S θ lam y j₀ b l (h_step_hyp_6164 b l)) ≠ 0 := fun b hb l _ => h_step_hyp_38576 b hb l
  have hmax : ∀ f : F → ℝ, f 1 = 1 → f 0 = 0 →
      ∃ b, z.val (core_arithmetic_nonempty_lem S θ lam y j₀ b) ≠ 0 ∧
        ∀ l, f (z.val (core_arithmetic_nonempty_lem S θ lam y j₀ l)) ≤ f (z.val (core_arithmetic_nonempty_lem S θ lam y j₀ b)) := by
    intro f h1 h_step_hyp_49946
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ
      (fun b => f (z.val (core_arithmetic_nonempty_lem S θ lam y j₀ b))) Finset.univ_nonempty
    refine ⟨b, fun h0 => ?_, fun l => hbmax l (Finset.mem_univ _)⟩
    have := hbmax (o j₀) (Finset.mem_univ _)
    rw [h_coeff_ne_hyp, h1, h0, h_step_hyp_49946] at this
    linarith
  set A : ℕ := ((S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g) ^ T₀.card with h_step_hyp_60346
  have hinf : ∀ v : InfinitePlace F, ∃ β ∈ frames S θ lam y deriv_sum_eq_of_coeff_lem, ∀ s,
      v (integralDef_28 s) ≤ ((A : ℝ) * PB (fun x => v x) ^ T₀.card) * v (z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem β)) := by
    intro v
    obtain ⟨b, hb, hbmax⟩ := hmax (fun x => v x) (map_one v) (map_zero v)
    have hvb : 0 < v (z.val (core_arithmetic_nonempty_lem S θ lam y j₀ b)) := (InfinitePlace.pos_iff (w := v)).2 hb
    have log_height_finrank_le_lem_62 : ∀ l, v (z.val (core_arithmetic_nonempty_lem S θ lam y j₀ l) / z.val (core_arithmetic_nonempty_lem S θ lam y j₀ b)) ≤ 1 := fun l => by
      rw [map_div₀, div_le_one hvb]; exact hbmax l
    have hcc := fun i l => witt_subspace_prop_lem_336 S θ lam y g hS hθ n deriv_sum_eq_of_coeff_lem z h_mem_hyp_1534 hx j₀ b hb v log_height_finrank_le_lem_62 i l
    have hg2 : ∀ l, v (if l ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j₀ b l (h_step_hyp_6164 b l))) ≤ 2 := by
      intro l
      split_ifs
      · rw [map_one]; norm_num
      · rw [polynomial_rings_eq_lem_5072 S θ lam y hθ n deriv_sum_eq_of_coeff_lem z h_mem_hyp_1534 hx j₀ b l _ hb]
        refine (AbsoluteValue.add_le v.1 _ _).trans ?_
        show v _ + v _ ≤ 2
        rw [InfinitePlace.map_natCast]
        have : ((h_step_hyp_6164 b l : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (h_step_hyp_6164 b l).isLt
        linarith [log_height_finrank_le_lem_62 l]
    have hB0 : 0 ≤ (S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2 := by
      have := h_le_hyp_15198 (fun x => v x); positivity
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), v ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (artinGaloisDef_940 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j₀ b (τ i) (h_step_hyp_6164 b (τ i))))) ≤
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast, map_prod]
      have hn1 : ((n j₀ : ℝ))⁻¹ ^ T₀.card ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (hy j₀).1))
      have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, v (z.val (artinGaloisDef_940 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j₀ b (τ i) (h_step_hyp_6164 b (τ i))))) ≤
          ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
        rw [← Fin.prod_const]
        refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul]
        exact mul_le_mul (hcc _ _) (hg2 _) (apply_nonneg _ _) (by have := h_le_hyp_15198 (fun x => v x); positivity)
      calc ((n j₀ : ℝ))⁻¹ ^ T₀.card * _ ≤ 1 * _ :=
            mul_le_mul hn1 mvpoly_poly_tot_deg_le_lem_206 (Finset.prod_nonneg fun i _ => apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
    have hloc : ∀ s, integralDef_28 s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (artinGaloisDef_940 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j₀ b (τ i) (h_step_hyp_6164 b (τ i))))) *
        z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem fun i => coreArithmeticDef_646 S θ lam y j₀ b (τ i) (h_step_hyp_6164 b (τ i))) := fun s => by
      have h0 := artin_galois_prop_of_sum_lem_10 S θ lam y hθ n o w hy' j₀ deriv_sum_eq_of_coeff_lem (J s) z
      have h1 := h0 h_mem_hyp_1534 j₀ b hb
      have h2 := h1 (h_step_hyp_6164 b) (h_mem_hyp_3260 b)
      have h := h2 (h_step_hyp_21654 b hb)
      convert h using 4
    obtain ⟨τ, hτ⟩ := WittSubspaceNs418.card_exists_of_inf_place_sum_lem (S := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) v integralDef_28
      (fun s τ => (n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (artinGaloisDef_940 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j₀ b (τ i) (h_step_hyp_6164 b (τ i)))))
      (fun τ => z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem fun i => coreArithmeticDef_646 S θ lam y j₀ b (τ i) (h_step_hyp_6164 b (τ i))))
      (((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card) ha hloc
    have hK : (Fintype.card (Fin T₀.card → Fin (S.r + 1)) : ℝ) *
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card ≤ (A : ℝ) * PB (fun x => v x) ^ T₀.card := by
      have := h_le_hyp_15198 (fun x => v x)
      simp only [h_step_hyp_60346, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((S.r : ℝ) + 1) * 2)
        (by positivity : (0 : ℝ) ≤ 2 ^ g)) this]
    refine ⟨_, hframe j₀ b τ (h_step_hyp_6164 b) fun h0 => ?_, fun s => (hτ s).trans
      (mul_le_mul_of_nonneg_right hK (apply_nonneg _ _))⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀) (not_lt.2 h1)
  have log_height_abs_le_lem : ∀ (ν : FinitePlace F) (k : ℕ), ν (k : F) ≤ 1 := fun ν k =>
    WittSubspaceNs418.witt_subspace_le_of_fin_place_lem_64 ν
      (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  set AlgClosureLoc6 : FinitePlace F → ℝ := fun ν => ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
  have h_le_hyp_13910 : ∀ (ν : FinitePlace F) j, 1 ≤ (ν (n j : F))⁻¹ := fun ν j => by
    have hpos : 0 < ν (n j : F) := (FinitePlace.pos_iff (w := ν)).2 (Nat.cast_ne_zero.2 (hy j).1.ne')
    exact (one_le_inv₀ hpos).2 (log_height_abs_le_lem ν _)
  have hnle : ∀ (ν : FinitePlace F) j, (ν (n j : F))⁻¹ ≤ ∏ j', (ν (n j' : F))⁻¹ := by
    intro ν j
    calc (ν (n j : F))⁻¹ = ∏ j', if j' = j then (ν (n j' : F))⁻¹ else 1 := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun j' _ => by split_ifs <;> positivity) fun j' _ => by
          split_ifs with h
          · exact le_rfl
          · exact h_le_hyp_13910 ν j'
  have h_le_hyp_10446 : ∀ ν, 0 ≤ AlgClosureLoc6 ν := fun ν => pow_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ =>
    inv_nonneg.2 (apply_nonneg _ _)) (h_le_hyp_15198 _)) _
  have hgen : ∀ (ν : FinitePlace F) (j : Fin N) (b : Fin (S.r + 1)), z.val (core_arithmetic_nonempty_lem S θ lam y j b) ≠ 0 →
      (∀ l, ν (z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b)) ≤ 1) →
      ∀ ε : Fin (S.r + 1) → Fin 2, (∀ l ∈ S.ω.Λ b, ε l = 0) →
      (∀ l, z.val (coreArithmeticDef_646 S θ lam y j b l (ε l)) ≠ 0) →
      ∃ τ : Fin T₀.card → Fin (S.r + 1), (fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y deriv_sum_eq_of_coeff_lem ∧
        ∀ s, ν (integralDef_28 s) ≤ AlgClosureLoc6 ν *
          ν (z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i)))) := by
    intro ν j b hb log_height_finrank_le_lem_62 ε hε0 h_step_hyp_24152
    have hloc : ∀ s, integralDef_28 s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (artinGaloisDef_940 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))) := fun s => by
      have h0 := artin_galois_prop_of_sum_lem_10 S θ lam y hθ n o w hy' j₀ deriv_sum_eq_of_coeff_lem (J s) z
      have h := h0 h_mem_hyp_1534 j b hb ε hε0 (fun l _ => h_step_hyp_24152 l)
      convert h using 4
    have val_fld_1682 : ∀ l, ν (if l ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j b l (ε l))) ≤ 1 := by
      intro l
      split_ifs
      · rw [map_one]
      · rw [polynomial_rings_eq_lem_5072 S θ lam y hθ n deriv_sum_eq_of_coeff_lem z h_mem_hyp_1534 hx j b l _ hb]
        exact (FinitePlace.add_le ν _ _).trans (max_le (log_height_finrank_le_lem_62 l) (log_height_abs_le_lem ν _))
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), ν ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (artinGaloisDef_940 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))))) ≤ AlgClosureLoc6 ν := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, map_prod]
      show _ ≤ ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (apply_nonneg _ _)) (hnle ν j) _) ?_
        (Finset.prod_nonneg fun i _ => apply_nonneg _ _)
        (pow_nonneg (Finset.prod_nonneg fun j _ => inv_nonneg.2 (apply_nonneg _ _)) _)
      rw [← Fin.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
      rw [map_mul]
      calc _ ≤ PB (fun x => ν x) * 1 :=
            mul_le_mul (witt_subspace_prop_lem_74 S θ lam y g hS hθ n deriv_sum_eq_of_coeff_lem z h_mem_hyp_1534 hx j b hb ν log_height_finrank_le_lem_62 _ _) (val_fld_1682 _)
              (apply_nonneg _ _) (h_le_hyp_15198 _)
        _ = _ := mul_one _
    obtain ⟨τ, hτ⟩ := artin_galois_exists_of_fin_place_sum_lem (ι := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) ν integralDef_28
      (fun s τ => (n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (artinGaloisDef_940 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i)))))
      (fun τ => z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))))
      (AlgClosureLoc6 ν) (h_le_hyp_10446 ν) ha hloc
    refine ⟨τ, hframe j b τ ε fun h0 => ?_, hτ⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀) (not_lt.2 h1)
  have hfin : ∀ ν : FinitePlace F, ∃ β ∈ frames S θ lam y deriv_sum_eq_of_coeff_lem,
      (∀ s, ν (integralDef_28 s) ≤ AlgClosureLoc6 ν * ν (z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem β))) ∧ (∀ i, z.val (β i) ≠ 0) ∧
        (ν ∉ T → ∀ i, ν (z.val (β i)) = 1) := by
    intro ν
    by_cases h_mem_hyp_1118 : ν ∈ T
    · obtain ⟨b, hb, hbmax⟩ := hmax (fun x => ν x) (map_one ν) (map_zero ν)
      have h_step_hyp_42862 : 0 < ν (z.val (core_arithmetic_nonempty_lem S θ lam y j₀ b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have log_height_finrank_le_lem_62 : ∀ l, ν (z.val (core_arithmetic_nonempty_lem S θ lam y j₀ l) / z.val (core_arithmetic_nonempty_lem S θ lam y j₀ b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one h_step_hyp_42862]; exact hbmax l
      obtain ⟨τ, h_step_hyp_49116, hτ⟩ := hgen ν j₀ b hb log_height_finrank_le_lem_62 (h_step_hyp_6164 b) (h_mem_hyp_3260 b) (h_step_hyp_38576 b hb)
      exact ⟨_, h_step_hyp_49116, hτ, fun i => h_step_hyp_38576 b hb _, fun h => absurd h_mem_hyp_1118 h⟩
    · obtain ⟨j, b, hΛ, hb, h_step_hyp_54116⟩ := hT ν h_mem_hyp_1118
      have h_step_hyp_42862 : 0 < ν (z.val (core_arithmetic_nonempty_lem S θ lam y j b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have log_height_finrank_le_lem_62 : ∀ l, ν (z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one h_step_hyp_42862]; exact h_step_hyp_54116 l
      set ε : Fin (S.r + 1) → Fin 2 := fun l =>
        if ν (z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b)) = 1 then 0 else 1
      have hunit : ∀ l, ν (z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b) + ((ε l : ℕ) : F)) = 1 := by
        intro l
        by_cases h : ν (z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b)) = 1
        · have h0 : ε l = 0 := if_pos h
          rw [h0, Fin.val_zero, Nat.cast_zero, add_zero]
          exact h
        · have hlt := lt_of_le_of_ne (log_height_finrank_le_lem_62 l) h
          have h0 : ε l = 1 := if_neg h
          rw [h0, Fin.val_one, Nat.cast_one]
          have h1 := FinitePlace.add_le ν (z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b)) 1
          have h2 := FinitePlace.add_le ν (z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b) + 1)
            (-(z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b)))
          rw [map_one] at h1
          rw [show z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b) + 1 +
            -(z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b)) = 1 by ring, map_one,
            map_neg_eq_map] at h2
          exact le_antisymm (h1.trans (max_le hlt.le le_rfl))
            (not_lt.1 fun hc => absurd h2 (not_le.2 (max_lt hc hlt)))
      have h_step_hyp_24152 : ∀ l, z.val (coreArithmeticDef_646 S θ lam y j b l (ε l)) ≠ 0 := fun l h0 => by
        have h1 := hunit l
        rw [← polynomial_rings_eq_lem_5072 S θ lam y hθ n deriv_sum_eq_of_coeff_lem z h_mem_hyp_1534 hx j b l _ hb, h0, map_zero] at h1
        exact zero_ne_one h1
      obtain ⟨τ, h_step_hyp_49116, hτ⟩ := hgen ν j b hb log_height_finrank_le_lem_62 ε (fun l hl => by rw [hΛ] at hl; simp at hl) h_step_hyp_24152
      refine ⟨_, h_step_hyp_49116, hτ, fun i => h_step_hyp_24152 _, fun _ i => ?_⟩
      show ν (z.val (coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i)))) = 1
      rw [polynomial_rings_eq_lem_5072 S θ lam y hθ n deriv_sum_eq_of_coeff_lem z h_mem_hyp_1534 hx j b _ _ hb]
      exact hunit _
  choose h_eq_hyp_1286 h_mem_hyp_2266 h_le_hyp_14488 using hinf
  choose h_eq_hyp_1116 h_log_hyp_264 h_le_hyp_9416 coeff_ne_zero_of_val_lem hunit using hfin
  refine ⟨fun v => ⟨h_eq_hyp_1286 v, h_mem_hyp_2266 v⟩, fun ν => ⟨h_eq_hyp_1116 ν, h_log_hyp_264 ν⟩, ?_⟩
  have h_card_le_hyp_198 := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h_card_le_hyp_198
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by omega
  have hκ : Fintype.card (Option (Fin p × Fin S.ω.g)) ≤ m := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have hd : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by rw [Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega)
  have hN : N ≤ m := (Nat.le_mul_of_pos_right N (by omega : 0 < S.r + 1)).trans (by omega)
  have hA : 1 ≤ A ∧ A ≤ (2 ^ (m + 2) * m ^ 2) ^ m := by
    have hbase : (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ 2 ^ (m + 2) * m ^ 2 := by
      have h1 : S.r + 1 ≤ m := hr.trans hgm
      have h2 : S.ω.g + 1 ≤ 2 * m := by omega
      have h3 : 2 ^ g ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgm
      calc (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ m * 2 * (2 * m) * 2 ^ m := by gcongr
        _ = 2 ^ (m + 2) * m ^ 2 := by ring
    have hm0 : 0 < m := by omega
    exact ⟨Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by positivity)),
      (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) hd)⟩
  have h_le_hyp_1944 : ∀ ia, artinGaloisDef_268 S θ lam y ia ∈ z.A := fun ia => h_mem_hyp_1534 _ (by simp [mvpolyPolyCoeffDef])
  obtain ⟨h_le_hyp_5936, h_le_hyp_14020, h_fin_place_log_eq_hyp_10, hbound⟩ := log_sum_le_of_prime_lem_58 hL hG (artinGaloisDef_1500 S θ lam y hθ z) g m T₀.card N A n
    (mvpoly_poly_ne_zero_lem_134 S θ lam y g hS hθ val_fld_4140 z h_step_hyp_13372 h_le_hyp_1944) matrix_linear_eq_zero_lem_508 hκ hgm hd hN
    (fun j => ⟨(hy j).1, (hy j).2.1.trans hgm⟩) hA
  have h_step_hyp_36616 := PolynomialRingsNs1850.witt_subspace_prop_of_inf_place_fin_place_lem_34 integralDef_28 s₀ hs₀
    (fun β : frames S θ lam y deriv_sum_eq_of_coeff_lem =>
      z.val ((polynomial_rings_eq_lem_1972 (mvpolyPolyAbsDef θ lam y) deriv_sum_eq_of_coeff_lem).matrixDetDef_90 (β : Fin T₀.card → gen (mvpolyPolyAbsDef θ lam y))))
    (fun β i => z.val ((β : Fin T₀.card → gen (mvpolyPolyAbsDef θ lam y)) i))
    (fun v => ⟨h_eq_hyp_1286 v, h_mem_hyp_2266 v⟩) (fun ν => ⟨h_eq_hyp_1116 ν, h_log_hyp_264 ν⟩)
    (fun v h0 => absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀)
      (not_lt.2 (by have h1 := h_le_hyp_14488 v s₀; rw [show z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem (h_eq_hyp_1286 v)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν h0 => absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀)
      (not_lt.2 (by have h1 := h_le_hyp_9416 ν s₀; rw [show z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem (h_eq_hyp_1116 ν)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν t => coeff_ne_zero_of_val_lem ν t)
    (fun v => (A : ℝ) * PB (fun x => v x) ^ T₀.card) h_le_hyp_5936 h_le_hyp_14488 AlgClosureLoc6 h_le_hyp_14020 h_fin_place_log_eq_hyp_10 h_le_hyp_9416
  have hbound' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((A : ℝ) * PB (fun x => v x) ^ T₀.card) +
      ∑ᶠ ν : FinitePlace F, Real.log (AlgClosureLoc6 ν) ≤ G^[20] (m + finrank ℚ F) := hbound
  have step : ∀ {a b c d u t : ℝ}, b + c ≤ t → d ≤ u → a + b + c + d ≤ a + u + t := by
    intros; linarith
  refine le_trans h_step_hyp_36616 (step hbound' ?_)
  rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · refine Finset.sum_le_sum fun ν _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_natCast_nonneg _
  · intro ν hν
    by_contra h_mem_hyp_1118
    exact hν (if_neg (by push_neg; exact hunit ν h_mem_hyp_1118))

end Corollaries.LogCotangent.ArtinGaloisNs2802
