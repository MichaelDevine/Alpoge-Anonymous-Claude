import Proofs.MatrixLinear.CoreArithmeticCalculusNsMatrixLinearEq
import Proofs.AbelianHeights.MatrixLinearNs1842PrimeAbsStruct
import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680

set_option autoImplicit false
noncomputable section
namespace MixedShimura.CoreArithmeticCalculusNs
open Matrix Module PureShimura PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs806
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 CoreArithmeticNs3204 CoreArithmeticNs3752 CardStruct)

def IsValExistsPred80 : Prop := ∀ ζ : ℂ, IsAlgebraic ℚ ζ → ∃ N : ℕ, 0 < N ∧ ∀ O σ, ArtinGaloisNs1728 O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ

section
variable {k : AlgClosureLoc10} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ}
theorem combinatorics_graph_le_lem_994 (h : ConvexMeasureNs1494 k P s) (a : ∀ O, Q O → P O) (e : s ≤ s') : ConvexMeasureNs1494 k Q s' := fun S hS =>
  (h S fun v core_arithmetic_eq_lem_15176 => (hS v core_arithmetic_eq_lem_15176).imp fun O c => ⟨a O c.1, c.2⟩).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _))
theorem artin_galois_prop_of_prime_val_lem_2 (wt : CoreArithmeticNs3752) (h : ConvexMeasureNs1494 k P s) (h' : ConvexMeasureNs1494 k P' s') (a : ∀ O, Q O → P O ∨ P' O) : ConvexMeasureNs1494 k Q (s + s') := by
  have := (wt k).1 Bool Finset.univ (fun i => cond i P P') (fun i => cond i s s') Q (by rintro (_ | _) -; exacts [h', h])
    fun O _ c => (a O c).elim (fun c => ⟨true, Finset.mem_univ _, c⟩) fun c => ⟨false, Finset.mem_univ _, c⟩
  simpa using this
theorem core_arithmetic_le_lem_3998 {k' : AlgClosureLoc10} (h : k' ≤ k) : ∃ _ : NumberField k', finrank ℚ k' ≤ finrank ℚ k :=
  have i := IntermediateField.inclusion_injective h
  have := FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap i
  ⟨NumberField.of_module_finite ℚ _, LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion h).toLinearMap) i⟩
theorem log_le_lem_464 : 0 ≤ discrFinrankLogDef_6 k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
theorem matrix_linear_exists_lem_1318 {κ : Type} [Fintype κ] (ξ : κ → k) : 0 ≤ ht ξ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
end

theorem abelian_heights_le_lem_14 {r c c' W q A A' B L H d n t : ℝ} (abelianHeightsDef_526 : 0 ≤ r) (c0 : 0 ≤ c) (h_ne_zero_hyp_170 : 0 ≤ c') (witt_subspace_eq_lem_336 : 1 ≤ q) (A1 : 1 ≤ A) (constantZero : 0 ≤ B)
    (h_eq_hyp_7516 : 0 ≤ L) (t0 : 0 ≤ t) (d1 : 1 ≤ d) (n0 : 0 ≤ n) (w : 2 * r * c + 2 + c' + n ≤ W) (hA : W * q ^ 3 * A ≤ A')
    (ht : t = r * H / A' + B) (h : H ≤ c * (L + (c' + 1) * (d * q) ^ 2 + q * t)) :
    q ^ 3 * t + n ≤ L / A + W * q ^ 3 * (d ^ 2 + B) := by
  have rc : 0 ≤ r * c := mul_nonneg abelianHeightsDef_526 c0
  have core_arithmetic_exists_lem_182 : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ witt_subspace_eq_lem_336 (by omega)
  have matrix_linear_ne_zero_lem_334 : q ≤ q ^ 3 := le_self_pow₀ witt_subspace_eq_lem_336 (by omega)
  have d2 : 1 ≤ d ^ 2 := one_le_pow₀ d1
  have sumDef_204 : q ^ 3 ≤ q ^ 3 * A := le_mul_of_one_le_right (by positivity) A1
  have a0 : 0 < A' := lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)) hA
  obtain ⟨e, he⟩ : ∃ e, e = r * c / A' := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ div_nonneg rc a0.le
  have e1 : 2 * e * (q ^ 3 * A) ≤ 1 := by
    rw [he, show 2 * (r * c / A') * (q ^ 3 * A) = 2 * r * c * (q ^ 3 * A) / A' by ring, div_le_one a0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans ((mul_assoc W _ _).ge.trans hA)
  obtain ⟨F, hF⟩ : ∃ F, F = (c' + 1) * (d * q) ^ 2 := ⟨_, rfl⟩
  have artinGaloisDef_144 : 0 ≤ F := by rw [hF]; positivity
  have PolynomialRingsNs1186 : F ≤ (c' + 1) * (q ^ 3 * d ^ 2) := by
    rw [hF, mul_pow, mul_comm (d ^ 2)]; gcongr
  rw [← hF] at h
  have h1 : t ≤ e * (L + F + q * t) + B := by
    refine ht.trans_le (add_le_add ?_ le_rfl)
    rw [he, div_mul_eq_mul_div, mul_assoc]; gcongr
  have e2 : 2 * e * q ≤ 1 := (mul_le_mul_of_nonneg_left (matrix_linear_ne_zero_lem_334.trans sumDef_204) (by positivity)).trans e1
  have matrix_linear_eq_lem_9940 : 2 * e * q ^ 3 ≤ 1 := (mul_le_mul_of_nonneg_left sumDef_204 (by positivity)).trans e1
  have h2 : t ≤ 2 * e * (L + F) + 2 * B := by nlinarith [mul_le_mul_of_nonneg_right e2 t0]
  have h3 : 2 * e * q ^ 3 * L ≤ L / A := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_right e1 h_eq_hyp_7516]
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q ^ 3 by positivity)
  have h5 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 artinGaloisDef_144
  have g : 1 ≤ q ^ 3 * d ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) d2
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right (show c' + 1 + n ≤ W by linarith) (show 0 ≤ q ^ 3 * d ^ 2 by positivity)
  have h7 := mul_le_mul_of_nonneg_right (show 2 ≤ W by linarith) (show 0 ≤ q ^ 3 * B by positivity)
  nlinarith [mul_le_mul_of_nonneg_left g n0]

theorem matrix_linear_prop_of_mvpoly_poly_lem_14 (wt : CoreArithmeticNs3752) (h0 : CardStruct) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (un : IsValExistsPred80) (val_lt_lem_128 : IsFinrankExistsPred106) (m0 : MatrixLinearNs14) (hK : K) (mkPlacedTensor : IsMatrixLinearEqPred1416) (matrixDetMatrixDef_20 : IsFinrankSumExistsPred14) {S : WittSubspaceNs1120}
    (sz : IsFinrankExistsPred202 S) (D : PolynomialRingsNs280) : ∃ W : ℕ, ∀ y y' x (k₀ k : AlgClosureLoc10) [NumberField k₀] [NumberField k] b (Q : Finset (IsPolynomialRingsEqPred490 D.n ℝ))
      (A A' B q : ℝ), (S.C D).ArtinGaloisNs846 k₀ y → k₀ ≤ k → (S.C D).ArtinGaloisNs846 k y' → D.CoreArithmeticNs236 b x → y ∈ D.submoduleAbsDef b x →
      (∀ σ u, (S.C D).SchemesCurvesNs244 σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).SchemesCurvesNs244 σ x x' v) →
      (∀ x' (k : AlgClosureLoc10) [NumberField k] ξ, IsArtinGaloisEqPred1890 (S.C D) x k ξ → (S.C D).ArtinGaloisNs846 k x' → ConvexMeasureNs1494 k (fun O => H.ArtinGaloisNs2700 (S.C D) x O ∨
        (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 x)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 x')) O ∧ x' ∉ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef b x) ∨
        ConvexMeasureNs1494 k (IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y'))) (discrFinrankLogDef_6 k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  obtain ⟨c₂, sz⟩ := sz D
  obtain ⟨c₃, matrixDetMatrixDef_20⟩ := matrixDetMatrixDef_20
  have abs_ne_zero_lem_140 := @core_arithmetic_prop_of_tendsto_lem_2 D
  set C := S.C D with hC
  obtain ⟨ComplexAnalyticNs18, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨N, MatrixLinearNs996, un⟩ := un _ hζ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have abelianHeightsDef_526 : 0 ≤ r := by rw [hr]; positivity
  refine ⟨⌈2 * r * |c₂| + 2 + |c₃| + Real.log N⌉₊, fun y y' x k₀ k _ _ b Q A A' B q i₀ IsCoreArithmeticLePred110 i' core_arithmetic_eq_lem_9912 hy hQ sum_mem_of_ideal_lem_10 A1 PolynomialRingsNs498 constantZero hq hA => ?_⟩
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := core_arithmetic_eq_lem_9912.1.1
  let ρ := fun z => IsMvpolyPolyCoeffNeZeroPred (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := core_arithmetic_eq_lem_14220 m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, matrix_linear_iff_lem_146 h m'⟩
  have MatrixLinearNs1222 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have CoreArithmeticNs3954 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((MatrixLinearNs1222 σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ CoreArithmeticNs3954
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, polynomial_rings_eq_lem_3844⟩ := core_arithmetic_le_lem_3998 (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : AlgClosureLoc10) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.ArtinGaloisNs846 E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg abelianHeightsDef_526 (matrix_linear_exists_lem_1318 _)) PolynomialRingsNs498) constantZero
  have R : ∀ (E : AlgClosureLoc10) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      ConvexMeasureNs1494 E (fun O => H.ArtinGaloisNs2700 C x O ∨ IsAbelianHeightsExistsPred94 (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine combinatorics_graph_le_lem_994 (sum_mem_of_ideal_lem_10 z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((artin_galois_iff_lem_52 hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (ComplexAnalyticNs18.model.ne x hx) fun _ => rfl).2.trans ?_) PolynomialRingsNs498) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (ComplexAnalyticNs18.model.ne x hx) fun _ => rfl).1 abelianHeightsDef_526
  have matrix_linear_prop_of_prime_lem_26 : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast polynomial_rings_eq_lem_3844.trans d₁) (mul_le_mul (Nat.cast_le.2 (core_arithmetic_le_lem_3998 IsCoreArithmeticLePred110).2) ((le_add_of_nonneg_right zero_le_one).trans matrix_linear_prop_of_prime_lem_26)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := matrixDetMatrixDef_20 k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ CoreArithmeticNs3204 k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ CoreArithmeticNs3954 σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := MatrixLinearNs1222 σ a
    rw [← e] at h ne ⊢
    exact combinatorics_graph_le_lem_994 (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (combinatorics_graph_le_lem_994 (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have matrix_linear_eq_lem_9940 : ht ξ ≤ |c₂| * (discrFinrankLogDef_6 k₀ + (|c₃| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg log_le_lem_464 t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self c₃) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ CoreArithmeticNs3204 k₀ (ρ x) \ {ρ x}))) le_rfl).trans matrix_linear_prop_of_prime_lem_26) t0
    linarith
  let MatrixLinearNs1282 : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, convexMeasureDef_830, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, MatrixLinearNs1282 σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, MatrixLinearNs1282 σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨matrix_linear_mem_lem_1776, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (matrix_linear_mem_lem_1776.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have matrix_linear_eq_lem_662 := (wt k).1 _ (T.filter fun η => ∃ σ, MatrixLinearNs1282 σ ∧ η = fun i => σ (ρ x i)) (fun η => IsAbelianHeightsExistsPred94 (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, ArtinGaloisNs1728 O σ ∧ MatrixLinearNs1282 σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := matrix_linear_iff_lem_146 s.1 m
      obtain ⟨E, _, l, IsConvexMeasureEqPred148, core_arithmetic_eq_lem_15772⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨CoreArithmeticNs3954 τ fun a ha => h a (IsCoreArithmeticLePred110 ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (IsConvexMeasureEqPred148.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le convexMeasureDef_830)))))) (combinatorics_graph_le_lem_994 (R E (IsCoreArithmeticLePred110.trans l)
          (fun i => core_arithmetic_eq_lem_15772 (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => core_arithmetic_eq_lem_15772 (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := core_arithmetic_eq_lem_14220 m0 s.1 hx hx (o.symm.trans e)
      exact abs_ne_zero_lem_140 val_lt_lem_128 m0 hK mkPlacedTensor core_arithmetic_eq_lem_9912 hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 wt matrix_linear_eq_lem_662 ((wt k).2.1 N MatrixLinearNs996) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (abelian_heights_le_lem_14 abelianHeightsDef_526 (abs_nonneg _) (abs_nonneg _) (by linarith) A1 constantZero log_le_lem_464 t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) (Nat.le_ceil _) hA ht' matrix_linear_eq_lem_9940))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans convexMeasureDef_830)).trans_eq (by ring)
end MixedShimura.CoreArithmeticCalculusNs
