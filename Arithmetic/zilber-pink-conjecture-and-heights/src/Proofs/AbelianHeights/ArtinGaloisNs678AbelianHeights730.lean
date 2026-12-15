import Proofs.ArtinGalois.ArtinGaloisNs678ArtinGaloisEq
import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem
import Proofs.MatrixLinear.MatrixLinearNs1842ArtinGaloisEq
import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680
import Proofs.ArtinGalois.ArtinGaloisNs1548ArtinGaloisNs1956
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem abelian_heights_prop_lem_730 (g r M : ℕ) : ∃ (m : ℕ) (I : MatrixLinearNs1768 g r M m), ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : tensorLiouvilleDef_74 g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (tensorLiouvilleDef_74 g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem abelian_heights_le_lem_914 {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
theorem abelian_heights_le_lem_802 {h A : ℝ} {a n w P : ℕ} (h0 : 0 ≤ h) (A2 : 2 ≤ A) (a1 : A ≤ a) (hP : 2 * a * (n * w) < P) :
    n * (w * (h + 1) / P) ≤ h / A / 2 + 1 := by
  have p1 : (2 * a * (n * w) : ℝ) < P := by exact_mod_cast hP
  have normSumDef_16 : (0 : ℝ) ≤ n * w := by positivity
  have p2 : 2 * A * (n * w) ≤ P := by nlinarith
  have P0 : (0 : ℝ) < P := lt_of_le_of_lt (by positivity) p1
  have e : h / A / 2 + 1 = (h + 2 * A) / (2 * A) := by field_simp
  rw [e, ← mul_div_assoc, div_le_div_iff₀ P0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ h + 1), mul_nonneg P0.le (by linarith : 0 ≤ 2 * A - 1)]

section
variable {k : AlgClosureLoc10} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' H : ℝ} {x y : k} {w w' : ℕ}
theorem combinatorics_graph_le_lem_994 (h : ConvexMeasureNs1494 k P t) (e : ∀ O, Q O → P O) (ht : t ≤ t') : ConvexMeasureNs1494 k Q t' := fun S hS =>
  (h S fun v core_arithmetic_eq_lem_15176 => let ⟨O, a, b⟩ := hS v core_arithmetic_eq_lem_15176; ⟨O, e O a, b⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem abelian_heights_eq_lem_2878 (ht : 0 ≤ t) (h : ∀ O, ¬ P O) : ConvexMeasureNs1494 k P t := fun S hS => by
  rw [Finset.eq_empty_of_forall_notMem fun v core_arithmetic_eq_lem_15176 => let ⟨O, a, _⟩ := hS v core_arithmetic_eq_lem_15176; h O a, Finset.sum_empty]; positivity
theorem log_height_le_lem_88 {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
def CoreArithmeticNs2000 (H : ℝ) (x : k) (w : ℕ) : Prop := (Module.finrank ℚ k : ℝ) ≤ H ∧ Height.logHeight₁ x ≤ w * H
theorem CoreArithmeticNs2000.mono (h : CoreArithmeticNs2000 H x w) (e : w ≤ w') : CoreArithmeticNs2000 H x w' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 e) ((Nat.cast_nonneg _).trans h.1))⟩
theorem CoreArithmeticNs2000.core_arithmetic_ne_lem (h : CoreArithmeticNs2000 H x w) (e : Height.logHeight₁ y = 0) (w' : ℕ) : CoreArithmeticNs2000 H y w' :=
  ⟨h.1, e ▸ mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.1)⟩
theorem CoreArithmeticNs2000.mul (h : CoreArithmeticNs2000 H x w) (h' : CoreArithmeticNs2000 H y w') : CoreArithmeticNs2000 H (x * y) (w + w') :=
  ⟨h.1, (Height.logHeight₁_mul_le _ _).trans (by push_cast; linarith [h.2, h'.2])⟩
theorem CoreArithmeticNs2000.core_arithmetic_eq_lem_90 (h : CoreArithmeticNs2000 H x w) : CoreArithmeticNs2000 H x⁻¹ w := ⟨h.1, (Height.logHeight₁_inv x).trans_le h.2⟩
theorem CoreArithmeticNs2000.core_arithmetic_eq_lem_300 (h : CoreArithmeticNs2000 H x w) (h' : CoreArithmeticNs2000 H y w') : CoreArithmeticNs2000 H (x / y) (w + w') := div_eq_mul_inv x y ▸ h.mul h'.core_arithmetic_eq_lem_90
theorem CoreArithmeticNs2000.pow (h : CoreArithmeticNs2000 H x w) (n : ℕ) : CoreArithmeticNs2000 H (x ^ n) (n * w) := ⟨h.1, by
  rw [Height.logHeight₁_pow, Nat.cast_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩
theorem CoreArithmeticNs2000.core_arithmetic_prop_lem_12 (h : CoreArithmeticNs2000 H x w) (h' : CoreArithmeticNs2000 H y w') : CoreArithmeticNs2000 H (x - y) (w + w' + 1) := ⟨h.1, by
  have a := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at a
  have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)) sqrtNormIntegralDef
  push_cast; linarith [h.1, h.2, h'.2]⟩
theorem CoreArithmeticNs2000.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (h : CoreArithmeticNs2000 H x w) (s : Finset ι) {f : ι → k} (hf : ∀ i, CoreArithmeticNs2000 H (f i) 1) : CoreArithmeticNs2000 H (∏ i ∈ s, f i) s.card :=
  ⟨h.1, by simpa using (Height.logHeight₁_prod_le s f).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (hf i).2)⟩
theorem abelian_heights_exists_lem_28 {κ : Type} [Fintype κ] (y : κ → k) : ∃ H, (∀ i, CoreArithmeticNs2000 H (y i) 1) ∧
    ∀ (m w : ℕ) (ξ : Fin m → k), (∀ i, CoreArithmeticNs2000 H (ξ i) w) → ht ξ ≤ (m * w : ℕ) * (ht y + 1) := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have s : ∀ i, Height.logHeight₁ (y i) ≤ ∑ i, Height.logHeight₁ (y i) := fun i => Finset.single_le_sum
    (f := fun i => Height.logHeight₁ (y i)) (fun _ _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ i)
  refine ⟨∑ i, Height.logHeight₁ (y i) + Module.finrank ℚ k, fun i => ⟨?_, ?_⟩, fun m w ξ h => ?_⟩
  · linarith [s i, Height.zero_le_logHeight₁ (y i)]
  · push_cast; linarith [s i]
  · rw [ht, ht, div_add_one d.ne', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (h i).2).trans_eq ?_) d.le
    simp [mul_assoc]
theorem artin_galois_le_of_card_lem_20 (h0 : CardStruct) (σ : ℂ ≃+* ℂ) (e : σ x = y) : Height.logHeight₁ y = Height.logHeight₁ x := by
  have d : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have absDef_232 : ∀ x : k, absDef_560 ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun e => one_ne_zero (congrFun e 1),
      fun i => by fin_cases i <;> simp, by rw [← Height.logHeight₁_eq_logHeight, div_mul_cancel₀ _ d]⟩).1
  have := (h0.1 _ ![(x : ℂ), 1]).2.2.1 σ
  rw [show (fun i => σ (![(x : ℂ), 1] i)) = ![(y : ℂ), 1] from funext fun i => by fin_cases i <;> simp [e], absDef_232, absDef_232] at this
  exact (div_left_inj' d).1 this
omit [NumberField k] in
theorem statement_type_bridge {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) :
    (O.valuation.comap (algebraMap k ℂ)).IsEquiv (O'.valuation.comap (algebraMap k ℂ)) :=
  val_exists_lem_34 _ _ fun a => by rw [← ValuationSubring.mem_comap, ← e, ValuationSubring.mem_comap]
omit [NumberField k] in
theorem val_eq_lem_190 {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ))
    (h : O.valuation (M : ℂ) = 1) : O'.valuation (M : ℂ) = 1 := by
  simpa using (statement_type_bridge e).eq_one_iff_eq_one (x := (M : k)).1 (by simpa using h)
theorem val_eq_of_prime_lem_32 {O : ValuationSubring ℂ} {p : ℕ} (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) : ∃ π : k, π ≠ 0 ∧
    O.valuation (π : ℂ) < 1 ∧ (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ x : k, x ≠ 0 → ∃ b : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ b := by
  obtain ⟨π, h_eq_hyp_8246, h_step_hyp_35446, IsMatrixLinearLePred76, ord⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.deriv_norm_eventually_lem _ (Nat.cast_ne_zero.2 pp.ne_zero)
    ((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_iff_lem_312 (algebraMap k ℂ) O (p : k)).2 (by simpa using vp))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ a : ℕ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := fun x h x0 => by
    obtain ⟨a, e⟩ := ord x h x0
    rw [← map_pow] at e
    have := le_antisymm ((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_iff_lem_42 _ O _ _).1 e.le) ((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_iff_lem_42 _ O _ _).1 e.ge)
    rw [map_pow, map_pow] at this
    exact ⟨a, this⟩
  refine ⟨π, h_eq_hyp_8246, (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_iff_lem_312 _ O _).1 h_step_hyp_35446, fun x h => (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_iff_lem_42 _ O x π).1
    (IsMatrixLinearLePred76 _ ((MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_iff_lem_312 _ O _).2 h)), fun x x0 => ?_⟩
  rcases (O.comap (algebraMap k ℂ)).mem_or_inv_mem x with h | h
  · obtain ⟨a, e⟩ := key x h x0
    exact ⟨a, by rw [e, _root_.zpow_natCast]⟩
  · obtain ⟨a, e⟩ := key _ h (inv_ne_zero x0)
    refine ⟨-a, ?_⟩
    rw [_root_.zpow_neg, _root_.zpow_natCast, ← e, ← map_inv₀]; simp
end

theorem submodule_abs_mem_lem_10 : PolynomialRingsNs2078 (submoduleAbsDef_24 r) := fun S h => by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem artin_galois_eq_lem_7948 (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) (𝔲 : Sub r) {T T₁ : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r)
    (e : T₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T) : arithmeticAction γ.1 T₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) (arithmeticAction γ.1 T) :=
  ((matrix_linear_dvd_lem_14 ArtinGaloisNs516 l h ((l.val_fld_1450 g r _ ((l.val_fld_346 g r).2.2.1 γ h).1).2.1 𝔲)).2.2 T hT).2.2.1 ▸ Set.mem_image_of_mem _ e
theorem abelian_heights_eq_lem_1846 (l : coreArithmeticDef_1042) {𝔲 : Sub r} (hu : PolynomialRingsNs2078 𝔲) {p T : ArtinGaloisNs1088 (g + r)} (hp : p ∈ absDef_574 g r) (h : T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p) :
    tensorLiouvilleDef_70 𝔲 T = tensorLiouvilleDef_70 𝔲 p := by
  have a := (((l.val_fld_3830 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.val_fld_3830 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 le_sup_right p h)
  have b' := b.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  exact le_antisymm (sup_le (a'.matrix_linear_le_lem_1848 l) le_sup_right) (sup_le (b'.matrix_linear_le_lem_1848 l) le_sup_right)
theorem abelian_heights_prop_lem_302 (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {X X' : ℝ} {T T₁ : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r)
    (e : T₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g (submoduleAbsDef_24 r)) T) (h : CoreArithmeticStruct472 X T₁) (hX : X ≤ X') : CoreArithmeticStruct472 X' T := by
  obtain ⟨γ, N, h1, h2, h3⟩ := h
  refine ⟨γ, N, h1, h2.trans hX, ?_⟩
  have e' := artin_galois_eq_lem_7948 ArtinGaloisNs516 l h1 _ hT e
  have m := polynomial_rings_mem_lem_578 ArtinGaloisNs516 l h1 hT
  generalize arithmeticAction γ.1 T = p at e' m
  generalize arithmeticAction γ.1 T₁ = p₁ at e' h3
  have matrix_linear_eq_lem_9940 := abelian_heights_eq_lem_1846 l submodule_abs_mem_lem_10 m e'
  rw [(((l.val_fld_3830 g r).2.2 p m).2.2.2.2.2 _ submodule_abs_mem_lem_10).2.2.2] at e'
  obtain ⟨S, hS, rfl⟩ := e'
  have IsMatrixSumEqPred2 : S.IsSymm := by
    clear h3 matrix_linear_eq_lem_9940
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (submodule_abs_mem_lem_10 A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.val_fld_1226 g r).1 p m
  obtain ⟨-, e1, e2, -⟩ := (l.val_fld_1226 g r).2.1 (tau_2 p) m.2 (polynomial_rings_eq_lem_2610 p) _ (s.add IsMatrixSumEqPred2)
  rw [← e S] at e1 e2
  unfold CutOutInWeight at h3 ⊢
  rwa [e1, e2, matrix_linear_eq_lem_9940] at h3
theorem abelian_heights_le_lem_568 (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (g r : ℕ) : ∃ N : ℕ, ∀ (𝔲 : Sub r) (γ : IsMultiplicativeSpectrumPoint (g + r)) (X : ℝ), MatrixLinearNs1276 γ → N ≤ X →
    ∀ T ∈ absDef_574 g r, IsCoreArithmeticExistsPred424 𝔲 X T (arithmeticAction γ.1 T) := by
  obtain ⟨𝔭, p1, p2⟩ := (l.val_fld_3830 g r).2.1
  obtain ⟨𝔥, hh⟩ := (l.val_fld_366 g r g r).2.2.2 𝔭 ⊥ 𝔭 (fun A => (p1 A).1) bot_le (fun A _ =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => by
      rw [(LieSubalgebra.mem_bot _).1 hy, lie_zero]; exact zero_mem _) le_rfl
  obtain ⟨N, hN⟩ := (l.val_fld_1900 (g + g) (r + r)).1 𝔥
  refine ⟨N, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.val_fld_366 g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [core_arithmetic_eq_lem_248] at d2
  obtain ⟨h_step_hyp_41076, val_lt_lem_128⟩ := matrix_linear_exists_lem_996 (g := g + g) (r := r + r) ArtinGaloisNs516 δ 𝔥
  obtain ⟨s1, -, witt_subspace_eq_lem_2272⟩ := matrix_linear_dvd_lem_14 ArtinGaloisNs516 l d1 val_lt_lem_128
  have a0 : OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (zmodDef_96 T T) := (hh _).2 ⟨T, T, rfl, (p2 T hT).1, (p2 T hT).1, matrix_linear_mem_lem_1500 _ hT⟩
  obtain ⟨-, a1, a2, -⟩ := witt_subspace_eq_lem_2272 _ a0.1
  refine ⟨h_step_hyp_41076, N, hX, d2 T hT T hT ▸ a1 a0, s1 N hN, fun T₀ h₀ T'' _ h => ?_⟩
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ := a2.ge ((a1 a0).artin_galois_iff_lem_678.2 h)
  obtain ⟨S, S', rfl, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (hh _).1 (a0.artin_galois_iff_lem_678.1 core_arithmetic_le_lem_1694)
  rw [d2 S mvpoly_poly_eq_lem_1986.1 S' polynomial_rings_eq_lem_4406.1] at y2
  have c := fun j => (polynomial_rings_lt_lem_190 j S (arithmeticAction γ.1 S')).symm.trans ((congrArg (fun A => A.submatrix (primeDef_258 j) (primeDef_258 j)) y2).trans
    (polynomial_rings_lt_lem_190 j T₀ T''))
  obtain rfl : S = T₀ := c false
  obtain rfl : arithmeticAction γ.1 S' = T'' := c true
  refine ((matrix_linear_dvd_lem_14 ArtinGaloisNs516 l hγ (tensor_liouville_prop_lem_220 ArtinGaloisNs516 l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨polynomial_rings_eq_lem_4406.1, ?_⟩)
  rw [← sub_add_sub_cancel _ (matrixLinearDef_1292 S)]
  exact add_mem (linear_recurrence_iff_lem_90 bot_le polynomial_rings_eq_lem_3516.2) (linear_recurrence_iff_lem_90 le_sup_right h₀.2)
theorem card_abs_eq_zero_lem_14 (r : ℕ) : ∃ matrixDef_726 : complexAnalyticDef_96 r → ℕ, matrixDef_726 none = 0 ∧ ∀ o, (matrixDef_726 o : ℚ) = suppCoeffDef o ⬝ᵥ suppCoeffDef o ∧ matrixDef_726 o ≤ r ∧ (o ≠ none → 0 < matrixDef_726 o) := by
  refine ⟨fun o => o.elim 0 fun p => (Finset.univ.filter fun j => j = p.1.1 ∨ j = p.1.2).card, rfl, ?_⟩
  rintro (_ | p)
  · simp [suppCoeffDef, dotProduct]
  refine ⟨?_, (Finset.card_filter_le _ _).trans (by simp), fun _ => Finset.card_pos.2 ⟨p.1.1, by simp⟩⟩
  simp only [Option.elim, suppCoeffDef, dotProduct, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
