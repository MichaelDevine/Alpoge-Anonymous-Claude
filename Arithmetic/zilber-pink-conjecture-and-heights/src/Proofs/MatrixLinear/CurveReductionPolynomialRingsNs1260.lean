import Proofs.PolynomialRings.CurveReductionMvpolyPolyTot

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CurveReduction
open Polynomial

def PolynomialRingsNs1260 (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem PolynomialRingsNs1260.const (k : ℕ) : PolynomialRingsNs1260 fun _ => k := ⟨k, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)⟩
theorem PolynomialRingsNs1260.polynomial_rings_eq_lem_6 : PolynomialRingsNs1260 fun W => W := ⟨1, fun _ _ => by simp⟩
theorem PolynomialRingsNs1260.mul {f g : ℕ → ℕ} : PolynomialRingsNs1260 f → PolynomialRingsNs1260 g → PolynomialRingsNs1260 fun W => f W * g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun W h => by rw [pow_add]; exact Nat.mul_le_mul (ha W h) (hb W h)⟩
theorem PolynomialRingsNs1260.pow {f : ℕ → ℕ} (k : ℕ) : PolynomialRingsNs1260 f → PolynomialRingsNs1260 fun W => f W ^ k
  | ⟨a, ha⟩ => ⟨a * k, fun W h => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha W h) k⟩
theorem PolynomialRingsNs1260.add {f g : ℕ → ℕ} : PolynomialRingsNs1260 f → PolynomialRingsNs1260 g → PolynomialRingsNs1260 fun W => f W + g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b + 1, fun W h => by
    have h1 := (ha W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    have h3 := Nat.mul_le_mul_left (W ^ (a + b)) h
    rw [pow_succ]; show f W + g W ≤ _; omega⟩

def AbelianHeightsNs314 (x : ℝ) (Y : ℕ) : Prop := 0 ≤ x ∧ x ≤ 2 ^ Y
theorem AbelianHeightsNs314.mul {x y : ℝ} {a b : ℕ} (h : AbelianHeightsNs314 x a) (h' : AbelianHeightsNs314 y b) : AbelianHeightsNs314 (x * y) (a + b) :=
  ⟨mul_nonneg h.1 h'.1, by rw [pow_add]; exact mul_le_mul h.2 h'.2 h'.1 (by positivity)⟩
theorem AbelianHeightsNs314.pow {x : ℝ} {a k m : ℕ} (h : AbelianHeightsNs314 x a) (hk : k ≤ m) : AbelianHeightsNs314 (x ^ k) (a * m) :=
  ⟨pow_nonneg h.1 k, (pow_le_pow_left₀ h.1 h.2 k).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left a hk))⟩
theorem AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 {m Y : ℕ} (h : m ≤ Y) : AbelianHeightsNs314 m Y :=
  ⟨by positivity, by exact_mod_cast h.trans Nat.lt_two_pow_self.le⟩
theorem AbelianHeightsNs314.submoduleDef_184 (Y : ℕ) : AbelianHeightsNs314 (2 ^ Y) Y := ⟨by positivity, le_rfl⟩
theorem AbelianHeightsNs314.IsCoreArithmeticEqPred2 (Y : ℕ) : AbelianHeightsNs314 (2 * 2 ^ Y) (Y + 1) := ⟨by positivity, by rw [pow_succ']⟩
theorem AbelianHeightsNs314.le {x : ℝ} {a b : ℕ} (h : AbelianHeightsNs314 x a) (l : a ≤ b) : x ≤ 2 ^ b := h.2.trans (pow_le_pow_right₀ one_le_two l)

variable {L : Type} [Field L] [CharZero L] {n : ℕ}

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (sg : CardAbsSumStruct) {μ τ : Type} [Fintype μ] [Fintype τ] {y : Fin n → L} (hy : AlgebraicIndependent ℚ y)
    (c : μ → τ → L) (G : μ → τ → MvPolynomial (Fin n) ℚ) (F : μ → τ → MvPolynomial (Fin n) ℤ) (α β : τ → L)
    (hα : ∀ t, α t ≠ 0) (hβ : ∀ t, β t ≠ 0) (hG : ∀ m t, mvpolyPolyDef_766 y (G m t) = α t * c m t)
    (hF : ∀ m t, mvpolyPolyDef_146 y (F m t) = β t * c m t) {D B : ℕ} (hD : ∀ m t i, (G m t).degreeOf i ≤ D) (mvpoly_poly_eq_lem_1986 : 1 ≤ B)
    (hB : ∀ m t s, |(F m t).coeff s| ≤ B) (hc : Fintype.card τ * (D + 1) ^ n < Fintype.card μ) :
    ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ t, ∑ m, x m * c m t = 0) ∧
      ∀ m, |x m| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ) := by
  classical
  let A : Matrix (τ × (Fin n → Fin (D + 1))) μ ℚ := fun r m =>
    (G m r.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (r.2 i : ℕ))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simpa using hc))
  have h1 : ∀ t, ∑ m, MvPolynomial.C (x m) * G m t = 0 := fun t => by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero]
    by_cases hs : ∀ i, s i ≤ D
    · have := congrFun (LinearMap.mem_ker.1 hx) (t, fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩)
      change ∑ m, (G m t).coeff (Finsupp.equivFunOnFinite.symm ⇑s) * x m = 0 at this
      simpa [mul_comm] using this
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [MvPolynomial.notMem_support_iff.1 fun h => hs fun i =>
        (MvPolynomial.monomial_le_degreeOf i h).trans (hD m t i), mul_zero]
  have h2 : ∀ t, ∑ m, (x m : L) * c m t = 0 := fun t => by
    have := congrArg (mvpolyPolyDef_766 y) (h1 t)
    simp only [map_sum, map_mul, hG, map_zero, mul_left_comm _ (α t), ← Finset.mul_sum] at this
    simpa using (mul_eq_zero.1 this).resolve_left (hα t)
  have h3 : ∀ t, ∑ m, MvPolynomial.C (x m) * MvPolynomial.map (algebraMap ℤ ℚ) (F m t) = 0 := fun t =>
    algebraicIndependent_iff_injective_aeval.1 hy (by
      simp only [map_sum, map_mul, MvPolynomial.aeval_map_algebraMap, ← artin_galois_iff_of_mvpoly_poly_lem_54, hF, map_zero,
        mul_left_comm _ (β t), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (by simpa using h2 t))
  obtain ⟨z, z0, hz, hb⟩ := sg (τ × (Fin n →₀ ℕ)) μ (fun r m => (F m r.1).coeff r.2) B mvpoly_poly_eq_lem_1986 (fun r m => hB m r.1 r.2)
    ⟨x, x0, fun r => by
      have := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff r.2) (h3 r.1)
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
      simpa [mul_comm] using this⟩
  refine ⟨z, z0, fun t => ?_, hb⟩
  have h4 : ∑ m, MvPolynomial.C (z m) * F m t = 0 := by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simpa [mul_comm] using hz (t, s)
  have := congrArg (mvpolyPolyDef_146 y) h4
  simp only [map_sum, map_mul, hF, map_zero, mul_left_comm _ (β t), ← Finset.mul_sum] at this
  simpa using (mul_eq_zero.1 this).resolve_left (hβ t)

theorem prod_le_of_card_sum_lem {ι Γ : Type} [DecidableEq ι] [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} (B : Finset ι)
    (a r : ι → L) (hr : ∀ i, v (r i) ≤ 1) {γ : Γ} (h : ∀ k < B.card, v (∑ i ∈ B, a i * r i ^ k) ≤ γ) {i₀ : ι}
    (hi : i₀ ∈ B) : v (a i₀ * ∏ σ ∈ B.erase i₀, (r i₀ - r σ)) ≤ γ := by
  have key : ∀ (S : Finset ι) (k : ℕ), S.card + k < B.card →
      v (∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k) ≤ γ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro k hk; simpa using h k (by simpa using hk)
    | insert s S hs ih =>
      intro k hk
      rw [Finset.card_insert_of_notMem hs] at hk
      have e : ∑ i ∈ B, a i * (∏ σ ∈ insert s S, (r i - r σ)) * r i ^ k =
          ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ (k + 1) -
            r s * ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_insert hs]; ring
      rw [e]
      refine v.map_sub_le (ih _ (by omega)) ?_
      rw [v.map_mul]; exact (mul_le_of_le_one_left' (hr s)).trans (ih _ (by omega))
  have := key (B.erase i₀) 0 (Finset.card_erase_lt_of_mem hi)
  rwa [Finset.sum_eq_single_of_mem i₀ hi fun i h1 h2 => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h2, h1⟩) (sub_self _)]; simp, pow_zero, mul_one] at this

theorem lin_indep_prop_lem_44 {ι : Type} {f g : ι → L} (h : LinearIndependent ℚ f) (e : ∀ i, f i = g i) :
    LinearIndependent ℚ g := funext e ▸ h

theorem matrix_linear_eq_zero_of_nat_deg_sum_lem {K : Type} [Field K] [Algebra K L] (u : L) (c : Fin (minpoly K u).natDegree → K)
    (h : ∑ k, algebraMap K L (c k) * u ^ (k : ℕ) = 0) (k : Fin (minpoly K u).natDegree) : c k = 0 :=
  Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := K) u) c (by simpa only [Algebra.smul_def] using h) k

theorem matrix_linear_eq_lem_4824 {σ : Type} [Fintype σ] [DecidableEq σ] {T : σ → L} (hT : AlgebraicIndependent ℚ T) (u : L) (D : ℕ)
    (z : (σ → Fin D) × Fin (deg_ne_lem T u) → ℤ) (h : ∑ m, (z m : L) * ((∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)) = 0) :
    z = 0 := by
  have h1 : LinearIndependent ℚ fun m : σ → Fin D => ∏ i, T i ^ (m i : ℕ) :=
    lin_indep_prop_lem_44 (((MvPolynomial.basisMonomials σ ℚ).linearIndependent.map' (MvPolynomial.aeval T).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hT))).comp
      (fun m : σ → Fin D => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) fun m m' e =>
        funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)) fun m => by
      simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  funext m
  rw [Fintype.sum_prod_type_right] at h
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  have h2 : ∑ a : σ → Fin D, (z (a, m.2) : L) * ∏ i, T i ^ (a i : ℕ) = 0 := congrArg Subtype.val
    (matrix_linear_eq_zero_of_nat_deg_sum_lem (K := CoreArithmeticNs98 T) u (fun k => ⟨∑ a : σ → Fin D, (z (a, k) : L) * ∏ i, T i ^ (a i : ℕ), sum_mem fun a _ =>
      mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (artin_galois_mem_lem_278 T i) _)⟩) h m.2)
  have := Fintype.linearIndependent_iff.1 h1 (fun a => (z (a, m.2) : ℚ)) (by simpa [Algebra.smul_def] using h2) m.1
  exact_mod_cast this

theorem matrix_linear_prop_lem_1188 (p1 : PolynomialRingsNs244) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (sg : CardAbsSumStruct) (refl : MvpolyPolyDegStruct8) (ext : IsMatrixExistsPred210) (h4 : ArtinGaloisNs2688) (core_arithmetic_eq_lem_23628 : ArtinGaloisNs122) (prim : FinrankSumStruct2)
    (matrix_linear_eq_lem_10600 : IsMatrixLinearEqPred1560) (combinatorics_graph_eq_lem_444 : PolynomialRingsStruct108) (polynomial_rings_eq_lem_3332 : IsMvpolyPolyCardExistsPred18) : IsMvpolyPolyFinrankExistsPred16 := by
  intro n
  obtain ⟨c₀, polynomial_rings_eq_lem_3332⟩ := polynomial_rings_eq_lem_3332
  let combinatorics_graph_mem_lem_228 : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (combinatorics_graph_mem_lem_228 W + 1) * combinatorics_graph_mem_lem_228 W * (2 * combinatorics_graph_mem_lem_228 W) + combinatorics_graph_mem_lem_228 W ^ c₀
  let f2 : ℕ → ℕ := fun W => combinatorics_graph_mem_lem_228 W + (combinatorics_graph_mem_lem_228 W + (f1 W + 1) * combinatorics_graph_mem_lem_228 W)
  let h_step_hyp_60198 : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let linear_recurrence_eq_lem_228 : ℕ → ℕ := fun W => h_step_hyp_60198 W + ((h_step_hyp_60198 W + f2 W) * h_step_hyp_60198 W + combinatorics_graph_mem_lem_228 W * combinatorics_graph_mem_lem_228 W) + (combinatorics_graph_mem_lem_228 W + 1) * combinatorics_graph_mem_lem_228 W
  have mvpoly_poly_eq_lem_126 : PolynomialRingsNs1260 combinatorics_graph_mem_lem_228 := (PolynomialRingsNs1260.const _).mul (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow 3)
  have mvpoly_poly_eq_lem_1986 : PolynomialRingsNs1260 f1 := (((mvpoly_poly_eq_lem_126.add (PolynomialRingsNs1260.const 1)).mul mvpoly_poly_eq_lem_126).mul ((PolynomialRingsNs1260.const 2).mul mvpoly_poly_eq_lem_126)).add (mvpoly_poly_eq_lem_126.pow c₀)
  have polynomial_rings_eq_lem_4406 : PolynomialRingsNs1260 f2 := mvpoly_poly_eq_lem_126.add (mvpoly_poly_eq_lem_126.add ((mvpoly_poly_eq_lem_1986.add (PolynomialRingsNs1260.const 1)).mul mvpoly_poly_eq_lem_126))
  have convexMeasureDef_440 : PolynomialRingsNs1260 h_step_hyp_60198 := (PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow _).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  obtain ⟨c, hc⟩ : PolynomialRingsNs1260 linear_recurrence_eq_lem_228 := (convexMeasureDef_440.add (((convexMeasureDef_440.add polynomial_rings_eq_lem_4406).mul convexMeasureDef_440).add (mvpoly_poly_eq_lem_126.mul mvpoly_poly_eq_lem_126))).add ((mvpoly_poly_eq_lem_126.add (PolynomialRingsNs1260.const 1)).mul mvpoly_poly_eq_lem_126)
  refine ⟨c, ?_⟩
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O MatrixLinearNs770 B h_subset_hyp_216 hN hκ hx matrix_eq_zero_lem_168 hC hS hO hB card_le_of_mvpoly_poly_lem_20
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (CoreArithmeticNs98 T) L κ x
  rw [← h_subset_hyp_216] at he hu
  set u := ∑ i, (e i : L) * x i with h_step_hyp_13926
  have hi : IsIntegral (CoreArithmeticNs98 T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (CoreArithmeticNs98 T) MatrixLinearNs770 := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : deg_ne_lem T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have IsMatrixCardIffPred : u ∈ MatrixLinearNs770 := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have h_step_hyp_47238 : ∀ i, T i ∈ MatrixLinearNs770 := fun i => MatrixLinearNs770.algebraMap_mem ⟨T i, artin_galois_mem_lem_278 T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = combinatorics_graph_mem_lem_228 W := ⟨_, rfl⟩
  have abelianHeightsDef_260 : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have complexAnalyticDef_128 : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have complexAnalyticDef_66 : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans abelianHeightsDef_260
  have h_le_hyp_11112 : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have polynomial_rings_le_lem_1078 : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have mvpoly_poly_ideal_mem_lem_34 : CoreArithmeticNs1650 T u X₂ (2 ^ X) := (CoreArithmeticNs1650.core_arithmetic_prop_lem_8 Finset.univ fun i _ => (((CoreArithmeticNs1650.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((AbelianHeightsNs314.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 le_rfl).pow le_rfl).mul (AbelianHeightsNs314.submoduleDef_184 X₂))).le (by omega))
  obtain ⟨sd, Δ, h_ne_zero_hyp_52, -, ⟨b, artin_galois_le_lem_2234, hb⟩, -⟩ := matrix_linear_eq_lem_10600 _ L T hT u X₂ _ (polynomial_rings_le_lem_1078 X) mvpoly_poly_ideal_mem_lem_34
  rw [hN'] at sd artin_galois_le_lem_2234
  obtain ⟨a, Δ', rfl, h_step_hyp_55418⟩ := (core_arithmetic_ne_zero_lem_70 _ Δ 0 0 0).2.2 h_ne_zero_hyp_52
  obtain ⟨δ, hδ⟩ := combinatorics_graph_eq_lem_444 _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using artin_galois_eq_lem_4124 MatrixLinearNs770
  have artinGaloisDef_92 : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (CoreArithmeticNs98 T) MatrixLinearNs770 L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (deg_ne_lem T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have injDef_44 : ∀ m, mon m ∈ MatrixLinearNs770 := fun m => mul_mem (prod_mem fun i _ => pow_mem (h_step_hyp_47238 i) _) (pow_mem IsMatrixCardIffPred _)
  have sp : ∀ k ≤ N, CoreArithmeticNs1650 T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (mvpoly_poly_ideal_mem_lem_34.pow k).mono (Nat.mul_le_mul_right _ hk) ((AbelianHeightsNs314.submoduleDef_184 X).pow (by omega)).2
  have matrix_linear_le_lem_2338 : ∀ m, CoreArithmeticNs1650 T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (CoreArithmeticNs1650.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun i _ => ((CoreArithmeticNs1650.polynomialRingsDef_42 (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => matrix_det_prod_eq_lem_42 δ ext refl h4 core_arithmetic_eq_lem_23628 hT d0 d1 hN matrix_eq_zero_lem_168 hC hS hO hB g hg
    (Δ' ^ (2 * (MatrixLinearNs596 N t.1).card)) (mul_mem (injDef_44 m) (pow_mem IsMatrixCardIffPred t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (MatrixLinearNs596 N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (MatrixLinearNs596 N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (polynomial_rings_le_lem_1078 _) (polynomial_rings_le_lem_1078 _)) (polynomial_rings_le_lem_1078 (f1 W))
    (((matrix_linear_le_lem_2338 m).mul (sp t.2 (t.2.2.le.trans artinGaloisDef_92))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (MatrixLinearNs596 N t.1).card ≤ X := (card_nat_deg_le_lem_18 N t.1).trans (complexAnalyticDef_128 _ _ _ (by omega) (by omega) (by omega))
      have hq : MatrixLinearNs1270 ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have linear_recurrence_eq_lem_486 : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have linear_recurrence_eq_lem_500 : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine artin_galois_le_lem_50 (B := 1) (by positivity) ?_ r1 h_le_hyp_11112 (polynomial_rings_le_lem_1078 X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (by positivity) (by positivity)
      have s1 := polynomial_rings_eq_lem_3332 _ L T hT δ 0 d0 d1 u X _ (MatrixLinearNs596 N t.1) (by omega) (mvpoly_poly_ideal_mem_lem_34.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (card_iff_lem_46 (e := p.1) (m := p.2)).1 hp
          have := complexAnalyticDef_128 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((artin_galois_le_lem_2234.pow (2 * (MatrixLinearNs596 N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((AbelianHeightsNs314.IsCoreArithmeticEqPred2 X).pow (m := X) (by have := complexAnalyticDef_128 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (AbelianHeightsNs314.submoduleDef_184 _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l val_fld_2938 val_fld_4718 val_fld_1424 val_fld_2760 using main
  have hκ' := mvpoly_poly_val_eq_lem (mvpoly_poly_eq_lem_2446 hT.1)
  have val_fld_852 : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have h_card_le_hyp_142 : Fintype.card μ ≤ h_step_hyp_60198 W := by
    rw [val_fld_852, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, surjDef_24⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 sg (mvpoly_poly_eq_lem_2446 hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.matrix_linear_ne_zero_of_matrix_lem_2 (mvpoly_poly_ne_zero_lem_210 matrix_eq_zero_lem_168)))
    (fun t => hκ'.matrix_linear_ne_zero_of_matrix_lem_2 (by rw [map_pow]; exact pow_ne_zero _ (mvpoly_poly_ne_zero_lem_210 h_step_hyp_55418))) val_fld_4718 val_fld_2760
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (val_fld_2938 m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (val_fld_1424 m t)).2 s).trans (((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Y := X) (by omega)).mul ((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Y := X) (by omega)).mul
        ((AbelianHeightsNs314.IsCoreArithmeticEqPred2 _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [val_fld_852]; simpa using card_le_of_mvpoly_poly_lem_20)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have h_mem_hyp_878 : Ψ ∈ MatrixLinearNs770 := sum_mem fun m _ => mul_mem (intCast_mem _ _) (injDef_44 m)
  have abelianHeightsDef_568 : abelian_heights_lt_lem_46 T u ∈ MatrixLinearNs770 := by
    rw [abelian_heights_lt_lem_46, deriv_coeff_exists_lem]; exact sum_mem fun i _ => mul_mem (MatrixLinearNs770.algebraMap_mem _) (pow_mem IsMatrixCardIffPred i)
  have h_ne_zero_hyp_626 : Ψ ≠ 0 := fun e => z0 (matrix_linear_eq_lem_4824 hT.1 u D₀ z e)
  have h_eq_hyp_6174 := CoreArithmeticNs1650.core_arithmetic_prop_lem_8 Finset.univ fun m _ => ((CoreArithmeticNs1650.combinatorics_graph_eq_lem_22 (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast surjDef_24 m)).mul (matrix_linear_le_lem_2338 m)
  refine ⟨⟨Ψ * abelian_heights_lt_lem_46 T u, mul_mem h_mem_hyp_878 abelianHeightsDef_568⟩, fun e => mul_ne_zero h_ne_zero_hyp_626 (deriv_separable_ne_zero_lem u) (congrArg Subtype.val e),
    (h_eq_hyp_6174.mul sd).mono (le_of_eq (by ring)) ((((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 h_card_le_hyp_142).mul ((((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 h_card_le_hyp_142).mul (AbelianHeightsNs314.submoduleDef_184 _)).pow h_card_le_hyp_142).mul (AbelianHeightsNs314.submoduleDef_184 _))).mul
      ((AbelianHeightsNs314.IsCoreArithmeticEqPred2 X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := val_prop_of_mvpoly_poly_lem hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.IsSumLtPred δ hT.1 d0 d1
  have wittSubspaceDef_448 : ∀ (g : L ≃ₐ[CoreArithmeticNs98 T] L), ∀ a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.polynomial_rings_mem_of_mvpoly_poly_lem_112 (abs_lt_lem_536 (g : L →+* L) (artin_galois_eq_lem_5568 g) ha))
  have matrix_det_eq_lem_252 := prod_le_of_card_sum_lem (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => wittSubspaceDef_448 _ _ mvpoly_poly_ideal_mem_lem_34.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := mul_mem h_eq_hyp_6174.1 (pow_mem mvpoly_poly_ideal_mem_lem_34.1 i)
      obtain ⟨b, hb⟩ := d.linear_recurrence_le_lem hB M ⟨_, mul_mem h_mem_hyp_878 (pow_mem IsMatrixCardIffPred i)⟩ fun σ => hO.polynomial_rings_mem_of_mvpoly_poly_lem_112 (polynomial_rings_mem_lem_36 σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.polynomial_rings_le_lem_78 δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => wittSubspaceDef_448 _ _ m1) hb fun k hk => ?_
      have e1 : polyDef_4 δ (MatrixLinearNs596 N k) (Ψ * u ^ i) = ∑ m, (z m : L) * polyDef_4 δ (MatrixLinearNs596 N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, abs_eq_lem_1016 δ (δ.map_intCast _)]
      have e2 : polyDef_4 δ (MatrixLinearNs596 N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (polyDef_4 δ (MatrixLinearNs596 N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [polynomial_rings_eq_lem_6486 δ _ (artin_galois_eq_lem_8300 δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.nat_deg_exists_lem_2 k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (artin_galois_le_lem_2120 _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, sum_eq_lem_1098, hs⟩ := polynomial_rings_eq_of_deriv_lem (K := CoreArithmeticNs98 T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at sum_eq_lem_1098
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), sum_eq_lem_1098, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans matrix_det_eq_lem_252
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (wittSubspaceDef_448 _ _ mvpoly_poly_ideal_mem_lem_34.1)) ((O.valuation_le_one_iff _).1 (wittSubspaceDef_448 (g' * g ι) _ mvpoly_poly_ideal_mem_lem_34.1))

end MatrixLinearNs2372.CurveReduction
