import Proofs.CombinatoricsGraph.MatrixLinearNs1698AbsMvpolyPoly
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_linear_mem_of_submodule_matrix_lem_30 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def IsSubmoduleExistsPred90 (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) (O : ValuationSubring ℂ) (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) : Prop :=
  ∀ o c', O.valuation (co M T (o, c')) ≤ O.valuation (co M T (o, c o))
def matrix_linear_eq_of_matrix_lem_1332 {M : ℕ} (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (m : CombinatoricsGraphNs978 r) : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M := ((some m, c (some m)), (none, c none))
def TensorLiouvilleNs180 (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) (a : CombinatoricsGraphNs978 r → ℤ) (O : ValuationSubring ℂ) : Prop :=
  O.valuation (M : ℂ) = 1 ∧ IsValExistsPred86 M T O ∧ IsSubmoduleExistsPred90 M T O c ∧ a ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧
    ∀ m, O.valuation (IsMvpolyPolyCoeffNeZeroPred (co M T) (matrix_linear_eq_of_matrix_lem_1332 c m)) = O.valuation (π : ℂ) ^ a m
def IsCoreArithmeticLePred110 (a : CombinatoricsGraphNs978 r → ℤ) : MatrixLinearNs1734 r ℚ := (combinatoricsGraphDef_494 a).map Int.cast

theorem abs_eq_lem_216 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {a : ℤ} (a0 : a ≠ 0) (h : x ^ a = 1) : x = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 ((zpow_natCast x n).symm.trans h)
  · exact (pow_eq_one_iff_of_nonneg (n := n) zero_le (by omega)).1 (inv_eq_one.1 (by rwa [_root_.zpow_neg, zpow_natCast] at h))
theorem abs_sum_prod_ne_zero_lem {Γ ι : Type} [CommGroupWithZero Γ] {x : Γ} (h : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h]
theorem matrix_linear_not_of_val_lem {M : ℕ} {T : ArtinGaloisNs1088 (g + r)} {O : ValuationSubring ℂ} {c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M} (b : IsSubmoduleExistsPred90 M T O c) {a : CombinatoricsGraphNs978 r → ℤ}
    {γ : O.ValueGroup} (h_det_ne_zero_hyp_26 : γ ≠ 0) (h : ∀ m, O.valuation (IsMvpolyPolyCoeffNeZeroPred (co M T) (matrix_linear_eq_of_matrix_lem_1332 c m)) = γ ^ a m) {𝔲 : Sub r} {κ : MatrixLinearNs1734 r ℚ}
    (hκ : κ ∈ 𝔲) (e : ∀ m, injDef_100 κ m = a m) : ¬ WittSubspaceNs24 M 𝔲 T O := by
  rintro ⟨χ, c', h1, h2, h3⟩
  have v : ∀ o, O.valuation (co M T (o, c' o)) = O.valuation (co M T (o, c o)) := fun o => le_antisymm (b _ _) (h2 _ _)
  have z : ∑ m, a m * χ m = 0 := by
    have := h1 κ hκ
    simp only [e, mul_comm (χ _ : ℚ)] at this
    exact_mod_cast this
  refine h3 ?_
  rw [map_prod, ← zpow_zero γ, ← z, ← abs_sum_prod_ne_zero_lem h_det_ne_zero_hyp_26]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_zpow₀, map_div₀, v, v, ← map_div₀, _root_.zpow_mul, ← h]
  rfl
theorem val_eq_lem_334 (k : AlgClosureLoc10) [NumberField k] {O : ValuationSubring ℂ} {p : ℕ} (p0 : p ≠ 0) (h : O.valuation (p : ℂ) < 1) :
    ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧ ∀ x : k, x ≠ 0 → ∃ a : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := by
  obtain ⟨π, a, b, -, c⟩ := ComplexAnalyticNs108.ArtinGaloisNs1548.deriv_norm_eventually_lem (O.comap (algebraMap k ℂ)) (Nat.cast_ne_zero.2 p0)
    ((ComplexAnalyticNs108.ArtinGaloisNs1548.val_iff_lem_312 _ O _).2 (by rwa [map_natCast]))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ n : ℕ,
      O.valuation (algebraMap k ℂ x) = O.valuation (algebraMap k ℂ π) ^ n := fun x m x0 => (c x m x0).imp fun n e => by
    rw [← map_pow] at e
    rw [← map_pow, ← map_pow]
    exact le_antisymm ((ComplexAnalyticNs108.ArtinGaloisNs1548.val_iff_lem_42 _ O _ _).1 e.le) ((ComplexAnalyticNs108.ArtinGaloisNs1548.val_iff_lem_42 _ O _ _).1 e.ge)
  refine ⟨π, (ComplexAnalyticNs108.ArtinGaloisNs1548.val_iff_lem_312 _ O _).1 b, a, fun x x0 => ((O.comap (algebraMap k ℂ)).mem_or_inv_mem x).elim (fun m => ?_)
    fun m => ?_⟩
  · obtain ⟨n, e⟩ := key x m x0
    exact ⟨n, e.trans (zpow_natCast _ n).symm⟩
  · obtain ⟨n, e⟩ := key _ m (inv_ne_zero x0)
    rw [map_inv₀, map_inv₀, inv_eq_iff_eq_inv] at e
    exact ⟨-n, e.trans (by rw [_root_.zpow_neg, zpow_natCast]; rfl)⟩
theorem matrix_linear_eq_lem_9246 (a : CombinatoricsGraphNs978 r → ℤ) (m : CombinatoricsGraphNs978 r) : injDef_100 ((2 : ℚ)⁻¹ • IsCoreArithmeticLePred110 a) m = a m := by
  have : IsCoreArithmeticLePred110 a = combinatoricsGraphDef_494 fun m => (a m : ℚ) := by ext i j; simp [IsCoreArithmeticLePred110, combinatoricsGraphDef_494, apply_ite (Int.cast : ℤ → ℚ)]
  rw [injDef_100, smul_mulVec, dotProduct_smul, this, combinatorics_graph_eq_lem_2302, smul_eq_mul]
  ring
theorem submodule_eq_lem_238 (a : CombinatoricsGraphNs978 r → ℤ) : PolynomialRingsNs2078 (Submodule.span ℚ {IsCoreArithmeticLePred110 a}) := fun S h => by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ((combinatorics_graph_eq_lem_2880 a).map _).smul c
theorem submodule_eq_of_abs_lem {a : CombinatoricsGraphNs978 r → ℤ} {n : ℕ} (h : ∀ m, |a m| ≤ n) : MatrixLinearNs1724 (Submodule.span ℚ {IsCoreArithmeticLePred110 a}) (3 * n) :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, combinatoricsGraphDef_494 a, fun i j => by
    have x := abs_le.1 (h ⟨(i, i), le_rfl⟩)
    have y := abs_le.1 (h ⟨(j, j), le_rfl⟩)
    have z := abs_le.1 (h ⟨(min i j, max i j), min_le_max⟩)
    simp only [combinatoricsGraphDef_494, of_apply, abs_le]
    split_ifs <;> omega, rfl⟩)
theorem core_arithmetic_le_lem_5684 {𝔩 : Lie (g + r)} {N : ℕ} (h : MatrixLinearNs1724 𝔩.toSubmodule N) : MatrixLinearNs466 𝔩 N := ⟨1, MatrixLinearNs1842.G.matrix_linear_eq_lem_12654, le_trans h
  (Submodule.span_mono fun _ x => ⟨x.1, x.2.imp fun _ y => ⟨y.1, y.2.trans (by simp [combinatoricsGraphDef_32])⟩⟩)⟩
theorem submodule_exists_lem_82 (E : Ext) (M : ℕ) (a : CombinatoricsGraphNs978 r → ℤ) {X : ArtinGaloisNs1088 (g + r)} (hX : X ∈ absDef_574 g r) {η : ℂ} (h : η ≠ 0) :
    ∃ X₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g (Submodule.span ℚ {IsCoreArithmeticLePred110 a})) X, (∀ i, co M X₁ i = co M X i * η ^ (i.1.elim 0 a : ℤ)) ∧
      ∀ i, IsMvpolyPolyCoeffNeZeroPred (co M X₁) i = IsMvpolyPolyCoeffNeZeroPred (co M X) i * η ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a) := by
  obtain ⟨w, rfl⟩ := combinatorics_graph_exists_lem_406 h
  have e : coreArithmeticDef_926 ℂ (IsCoreArithmeticLePred110 a) = combinatoricsGraphDef_494 fun m => (a m : ℂ) := by ext i j; simp [IsCoreArithmeticLePred110, combinatoricsGraphDef_494, apply_ite (Rat.cast : ℚ → ℂ)]
  have c : ∀ i, co M (X + IsMatrixCoeffMatrixEqZeroPred g (w • coreArithmeticDef_926 ℂ (IsCoreArithmeticLePred110 a))) i = co M X i * ex w ^ (i.1.elim 0 a : ℤ) := fun ⟨o, c⟩ => by
    rw [e, matrix_linear_eq_lem_11548 E M hX ((combinatorics_graph_eq_lem_2880 _).smul w), matrix_linear_eq_zero_lem_1112, ← polynomial_rings_eq_lem_1718]
    congr 2
    cases o
    · simp [matrix_linear_eq_zero_lem_480]
    · rw [combinatorics_graph_mem_lem_340]; simp; ring
  refine ⟨_, ?_, c, fun i => by rw [IsMvpolyPolyCoeffNeZeroPred, IsMvpolyPolyCoeffNeZeroPred, c, c, zpow_sub₀ h, div_mul_div_comm]⟩
  rw [(((E.artin_galois_le_lem_818.2.2.2.2.1 g r).2.2 X hX).2.2.2.2.2 _ (submodule_eq_lem_238 a)).2.2.2]
  exact ⟨_, Submodule.smul_mem _ w (submodule_matrix_mem_lem_40 (Submodule.mem_span_singleton_self _)), rfl⟩

theorem matrix_linear_prop_of_submodule_card_lem (E : Ext) (h0 : CardStruct) (wt : CoreArithmeticNs3752) {M n q : ℕ} {A W : ℝ} (PolynomialRingsNs498 : 0 < A) (CoreArithmeticNs2152 : 0 ≤ W)
    (hq : Fintype.card (tensorLiouvilleDef_74 g r M) ^ 2 ≤ q) {T T' : ArtinGaloisNs1088 (g + r)} {k : AlgClosureLoc10} [NumberField k] {y y'} (hT : PolynomialRingsNs1702 M T k y)
    (hT' : PolynomialRingsNs1702 M T' k y') (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) {a : CombinatoricsGraphNs978 r → ℤ} (ha : ∀ m, |a m| ≤ n)
    (H : ∀ T₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g (Submodule.span ℚ {IsCoreArithmeticLePred110 a})) T, ∀ T₁' ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g (Submodule.span ℚ {IsCoreArithmeticLePred110 a})) T',
      ∀ (K : AlgClosureLoc10) [NumberField K] z z', PolynomialRingsNs1702 M T₁ K z → PolynomialRingsNs1702 M T₁' K z' →
      ConvexMeasureNs1494 K (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T₁)) (IsMvpolyPolyCoeffNeZeroPred (co M T₁')) O ∧ IsValExistsPred86 M T₁' O ∧ ¬ WittSubspaceNs24 M ⊥ T₁' O) (ht z / A + W)) :
    ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T)) (IsMvpolyPolyCoeffNeZeroPred (co M T')) O ∧ TensorLiouvilleNs180 M T' k c a O)
      (n * (n * n * ((1 + q * (2 * n)) * (ht y / A + W)))) := by
  have sumDef_200 := log_height_le_lem_88 y
  refine abs_eq_lem_1320 (by positivity) ?_
  rintro O₁ ⟨-, -, -, -, a0, π₁, -, h_eq_hyp_8246, v₁⟩
  obtain ⟨m₁, a1⟩ := Function.ne_iff.1 a0
  have matrix_linear_eq_lem_6810 : ∀ m, (a m).natAbs ≤ n := fun m => by have := abs_le.1 (ha m); omega
  have z0 : IsMvpolyPolyCoeffNeZeroPred (co M T') (matrix_linear_eq_of_matrix_lem_1332 c m₁) ≠ 0 := fun e => by
    have := v₁ m₁
    rw [e, map_zero] at this
    exact zpow_ne_zero _ ((map_ne_zero _).2 fun x => h_eq_hyp_8246 (Subtype.ext x)) this.symm
  obtain ⟨η, val_fld_3528, hη⟩ : ∃ η : ℂ, η ≠ 0 ∧ η ^ a m₁ = (IsMvpolyPolyCoeffNeZeroPred (co M T') (matrix_linear_eq_of_matrix_lem_1332 c m₁))⁻¹ := by
    obtain ⟨w, e⟩ := combinatorics_graph_exists_lem_406 (inv_ne_zero z0)
    exact ⟨ex (w / a m₁), torus_fourier_ne_zero_lem_4 _, by rw [← polynomial_rings_eq_lem_1718, mul_div_cancel₀ _ (Int.cast_ne_zero.2 a1), e]⟩
  obtain ⟨T₁', w', c', r'⟩ := submodule_exists_lem_82 E M a hT'.1 val_fld_3528
  obtain ⟨S, cS, idealDef_180⟩ := InjMvpolyPolyStruct a1 (IsMvpolyPolyCoeffNeZeroPred (co M T) (matrix_linear_eq_of_matrix_lem_1332 c m₁))⁻¹
  have polynomial_rings_eq_lem_1800 : ∀ (σ : ℂ ≃+* ℂ) x, (IsMvpolyPolyCoeffNeZeroPred (co M T') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (co M T) i)) → σ x = η →
      x ^ a m₁ = (IsMvpolyPolyCoeffNeZeroPred (co M T) (matrix_linear_eq_of_matrix_lem_1332 c m₁))⁻¹ := fun σ x e h => σ.injective (by rw [map_zpow₀, h, hη, e, map_inv₀])
  refine combinatorics_graph_le_lem_994 (card_prop_of_prime_val_lem wt S (fun x O => TensorLiouvilleNs180 M T' k c a O ∧ ∃ σ, ArtinGaloisNs1728 O σ ∧
    (IsMvpolyPolyCoeffNeZeroPred (co M T') = fun i => σ (IsMvpolyPolyCoeffNeZeroPred (co M T) i)) ∧ σ x = η) (fun x _ => abs_eq_lem_1320 (by positivity) ?_)
    fun O _ ⟨⟨σ, i, e⟩, b⟩ => ⟨σ.symm η, idealDef_180 _ (polynomial_rings_eq_lem_1800 σ _ e (σ.apply_symm_apply η)), b, σ, i, e, σ.apply_symm_apply η⟩)
    (fun _ => id) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cS.trans (matrix_linear_eq_lem_6810 m₁))) (by positivity))
  rintro O₂ ⟨-, σ₂, -, e₂, x₂⟩
  have hx := polynomial_rings_eq_lem_1800 σ₂ x e₂ x₂
  have mk : ∀ i, IsMvpolyPolyCoeffNeZeroPred (co M T) i ∈ k := fun i => hT.2.2 i ▸ (y i).2
  have mk' : ∀ i, IsMvpolyPolyCoeffNeZeroPred (co M T') i ∈ k := fun i => hT'.2.2 i ▸ (y' i).2
  obtain ⟨K₁, _, l₁, d₁, n₁⟩ := finrank_le_lem_286 k a1 (hη ▸ inv_mem (mk' _))
  obtain ⟨K, _, l₂, d₂, n₂⟩ := finrank_le_lem_286 K₁ a1 (hx ▸ l₁ (inv_mem (mk _)))
  have := sum_exists_of_lin_indep_lem K
  have le := l₁.trans l₂
  obtain ⟨T₁, w, -, r₁⟩ := submodule_exists_lem_82 E M a hT.1 (η := x) fun e => val_fld_3528 (by rw [← x₂, e, map_zero])
  have abelianHeightsDef_260 := H T₁ w T₁' w' K (fun i => ⟨_, mul_mem (le (mk i)) (zpow_mem n₂ _)⟩)
    (fun i => ⟨_, mul_mem (le (mk' i)) (zpow_mem (l₂ n₁) _)⟩) ⟨w.1, le hT.2.1, fun i => (r₁ i).symm⟩
    ⟨w'.1, le hT.2.1, fun i => (r' i).symm⟩
  refine combinatorics_graph_le_lem_994 (((wt k).2.2.2 K _ _ (n * n) le).2 (d₂.trans ((Nat.mul_le_mul (d₁.trans
    (Nat.mul_le_mul_left _ (matrix_linear_eq_lem_6810 m₁))) (matrix_linear_eq_lem_6810 m₁)).trans_eq (by ring))) abelianHeightsDef_260) ?_ ?_
  · rintro O ⟨⟨-, tac_step_4, b, -, π, -, -, v⟩, σ, i, e, h⟩
    have one : O.valuation (π : ℂ) * O.valuation η = 1 := abs_eq_lem_216 a1 (by
      rw [mul_zpow, ← v, ← map_zpow₀, hη, ← map_mul, mul_inv_cancel₀ z0, map_one])
    refine ⟨⟨σ, i, funext fun j => by rw [r', r₁, map_mul, map_zpow₀, h, e]⟩, fun s => by simpa [c'] using tac_step_4 s,
      matrix_linear_not_of_val_lem (c := c) (a := 0) (fun o s => ?_) one_ne_zero (fun m => ?_) (zero_mem _) fun m => by simp [injDef_100]⟩
    · rw [c', c', map_mul, map_mul]
      exact mul_le_mul_left (b o s) _
    · rw [r', map_mul, map_zpow₀, v]
      simp [matrix_linear_eq_of_matrix_lem_1332, ← mul_zpow, one]
  · have hx' : IsAbsMvpolyPolyEqZeroPred x ≤ ht y := (polynomial_rings_prop_of_mvpoly_poly_lem_1076 h0 K n₂ a1).trans (by
      rw [hx, ← _root_.zpow_neg_one, log_height_ne_zero_lem_6 h0 k (mk _), ← hT.2.2]; simpa using combinatorics_graph_le_lem_2938 h0 y _)
    have matrixLinearDef_184 : ∀ o : complexAnalyticDef_96 r, (o.elim 0 a : ℤ).natAbs ≤ n := by rintro (_ | m); exacts [Nat.zero_le n, matrix_linear_eq_lem_6810 m]
    have s : ∑ i : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M, IsAbsMvpolyPolyEqZeroPred (IsMvpolyPolyCoeffNeZeroPred (co M T) i * x ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a)) ≤
        ∑ i, (IsAbsMvpolyPolyEqZeroPred (y i) + 2 * n * ht y) := Finset.sum_le_sum fun i _ => (polynomial_rings_eq_lem_5390 h0 K (le (mk i)) (zpow_mem n₂ _)).trans (by
      rw [log_height_ne_zero_lem_6 h0 K n₂, hT.2.2]
      refine add_le_add_right (mul_le_mul ?_ hx' (log_height_le_lem_66 h0 K n₂) (by positivity)) _
      exact_mod_cast (Int.natAbs_sub_le _ _).trans ((add_le_add (matrixLinearDef_184 _) (matrixLinearDef_184 _)).trans_eq (two_mul n).symm))
    rw [Finset.sum_add_distrib, ← finrank_lt_lem_86 h0, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ← sq, nsmul_eq_mul] at s
    rw [finrank_lt_lem_86 h0, Nat.cast_mul, mul_add (1 + _), ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (s.trans ?_) PolynomialRingsNs498.le)
      (le_mul_of_one_le_left CoreArithmeticNs2152 (le_add_of_nonneg_right (by positivity)))) (by positivity)
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hq) (show 0 ≤ 2 * n * ht y by positivity)
    linarith

theorem matrix_linear_le_lem_1740 {h h' A Z W q n t : ℝ} (h0 : 0 ≤ h) (PolynomialRingsNs498 : 0 < A) (MatrixLinearSysNs : 1 ≤ Z) (q0 : 0 ≤ q) (n0 : 0 < n)
    (hn : 3 * q ^ 2 * A ≤ n) (e : h' ≤ q * h) (ht : t ≤ Z * (h / (3 * A * Z) + W)) :
    h / (3 * A * Z) + W + (q * (h' / n) + t) ≤ h / A + (W + Z * W) := by
  have a : h / (3 * A * Z) ≤ h / (3 * A) := div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith)
  have b : Z * (h / (3 * A * Z) + W) = h / (3 * A) + Z * W := by field_simp
  have c : q * (h' / n) ≤ h / (3 * A) := by
    rw [← mul_div_assoc, div_le_div_iff₀ n0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn h0, mul_le_mul_of_nonneg_left e (mul_nonneg q0 PolynomialRingsNs498.le)]
  have d : h / A = 3 * (h / (3 * A)) := by field_simp
  linarith

set_option maxHeartbeats 400000 in
theorem matrix_linear_eq_lem_6500 (E : Ext) (h0 : CardStruct) : MatrixLinearNs1842.IsAbelianHeightsEqPred866 := by
  intro lw wt ackermannBound _ coreArithmeticDef_2492 _ _ _ val_fld_146 _ rc g
  refine supp_le_lem_24 (matrix_linear_eq_lem_3854 (lw g) (rc g)) fun M M0 ⟨l, rc⟩ r => ?_
  obtain ⟨cc, rc⟩ := rc r
  obtain ⟨_, _, tac_step_4, -⟩ := l.2.1 g (.inl rfl)
  replace coreArithmeticDef_2492 := coreArithmeticDef_2492 g r M _ _ tac_step_4
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (tensorLiouvilleDef_74 g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have polynomial_rings_eq_lem_4284 := (((CoreArithmeticInjNs2.const 3).mul ((CoreArithmeticInjNs2.const q).pow 2)).mul CoreArithmeticInjNs2.polynomial_rings_eq_lem_6).add CoreArithmeticInjNs2.IsCoreArithmeticEqPred2
  have h_step_hyp_54236 := (((CoreArithmeticInjNs2.const (Fintype.card (complexAnalyticDef_96 r → MatrixLinearNs1568 g M))).mul (((CoreArithmeticInjNs2.IsCoreArithmeticEqPred2.mul polynomial_rings_eq_lem_4284).add CoreArithmeticInjNs2.mvpoly_poly_eq_lem).pow (Fintype.card (CombinatoricsGraphNs978 r)))).mul
    (polynomial_rings_eq_lem_4284.mul ((polynomial_rings_eq_lem_4284.mul polynomial_rings_eq_lem_4284).mul (CoreArithmeticInjNs2.mvpoly_poly_eq_lem.add ((CoreArithmeticInjNs2.const q).mul (CoreArithmeticInjNs2.IsCoreArithmeticEqPred2.mul polynomial_rings_eq_lem_4284)))))).add CoreArithmeticInjNs2.mvpoly_poly_eq_lem
  have matrix_linear_eq_lem_7568 := (((CoreArithmeticInjNs2.const 3).mul CoreArithmeticInjNs2.polynomial_rings_eq_lem_6).mul h_step_hyp_54236).pow cc
  obtain ⟨c, hc⟩ := ((matrix_linear_eq_lem_7568.add (h_step_hyp_54236.mul matrix_linear_eq_lem_7568)).add (CoreArithmeticInjNs2.const M)).add ((CoreArithmeticInjNs2.const 3).mul polynomial_rings_eq_lem_4284)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, polynomial_rings_not_lem_24⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc polynomial_rings_not_lem_24
  have artinGaloisDef_144 : 0 ≤ F := (Nat.cast_nonneg n).trans polynomial_rings_not_lem_24
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : ℝ, Fintype.card (complexAnalyticDef_96 r → MatrixLinearNs1568 g M) * (2 * F + 1) ^ Fintype.card (CombinatoricsGraphNs978 r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [IsConvexMeasureExistsPred82] at hc
  have MatrixLinearSysNs : 1 ≤ Z := IsConvexMeasureExistsPred82 ▸ le_add_of_nonneg_left (by positivity)
  have MatrixLinearNs2338 : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, rc⟩ := rc _ MatrixLinearNs2338
  have CoreArithmeticNs2152 : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc CoreArithmeticNs2152
  have combinatoricsGraphDef_76 : 0 ≤ Z * W := by positivity
  have h_lt_hyp_1108 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have sumDef_200 := log_height_le_lem_88 y
  have key : ∀ Q : ValuationSubring ℂ → Prop, ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T)) (IsMvpolyPolyCoeffNeZeroPred (co M T')) O ∧
      (IsValExistsPred86 M T' O ∧ ¬ WittSubspaceNs24 M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : CombinatoricsGraphNs978 r → ℤ) O, (∀ m, |a m| ≤ n) → TensorLiouvilleNs180 M T' k c a O → Q O → subsetEqualIndicator g (Submodule.span ℚ {IsCoreArithmeticLePred110 a}) ≤ tensorLiouvilleDef_70 𝔲 T' →
        ∀ T₁ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g (Submodule.span ℚ {IsCoreArithmeticLePred110 a})) T, ∀ T₁' ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g (Submodule.span ℚ {IsCoreArithmeticLePred110 a})) T',
        ∀ (K : AlgClosureLoc10) [NumberField K] z z', PolynomialRingsNs1702 M T₁ K z → PolynomialRingsNs1702 M T₁' K z' → ConvexMeasureNs1494 K (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T₁))
          (IsMvpolyPolyCoeffNeZeroPred (co M T₁')) O ∧ IsValExistsPred86 M T₁' O ∧ ¬ WittSubspaceNs24 M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T)) (IsMvpolyPolyCoeffNeZeroPred (co M T')) O ∧ IsValExistsPred86 M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q abelianHeightsDef_260 H
    refine abs_eq_lem_1320 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := artin_galois_le_of_card_lem_20 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have complexAnalyticDef_38 := card_prop_of_prime_val_lem (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => combinatorics_graph_le_lem_994 ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (log_height_finrank_le_lem_48 h0 k (y' i) ▸ combinatorics_graph_le_lem_2938 h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have complexAnalyticDef_128 := card_prop_of_prime_val_lem (Q := fun O => ∃ c, ∃ a : CombinatoricsGraphNs978 r → ℤ, (∀ m, |a m| ≤ n) ∧ IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T)) (IsMvpolyPolyCoeffNeZeroPred (co M T')) O ∧ TensorLiouvilleNs180 M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : CombinatoricsGraphNs978 r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (co M T)) (IsMvpolyPolyCoeffNeZeroPred (co M T')) O ∧ TensorLiouvilleNs180 M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => abs_eq_lem_1320 (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine combinatorics_graph_le_lem_994 (matrix_linear_prop_of_submodule_card_lem E h0 wt (by linarith) CoreArithmeticNs2152 hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -, π, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := b
        obtain ⟨_, s, rfl⟩ := (core_arithmetic_iff_lem_988 E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (OptimalSubvarieties.submoduleDef_14 T').smul_mem (t * 2) (ackermannBound g M l r T' k y' O π p.1 _ p.2 hT' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402
          (((combinatorics_graph_eq_lem_2880 p.2).map _).smul _) polynomial_rings_eq_lem_3516 fun o => ⟨matrix_linear_eq_lem_9246 p.2 o, val_fld_2500 o⟩)
        rw [matrix_linear_eq_lem_9388 _ _ _ _ _ E.artin_galois_le_lem_818.1, smul_smul] at this
        exact le_sup_left (b := subsetEqualIndicator g 𝔲) (by simpa [IsCoreArithmeticLePred110] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine combinatorics_graph_le_lem_994 (log_val_eq_lem wt M0 (artin_galois_prop_of_prime_val_lem_2 wt abelianHeightsDef_260 (artin_galois_prop_of_prime_val_lem_2 wt (combinatorics_graph_le_lem_994 complexAnalyticDef_38 (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (log_height_le_lem_88 y') (Nat.cast_nonneg n)))) complexAnalyticDef_128 fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (matrix_linear_le_lem_1740 sumDef_200 (by linarith) MatrixLinearSysNs q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, mvpolyPolySuppDef_90, hQ⟩, h_eq_hyp_8952⟩
      refine or_iff_not_imp_left.2 fun mvpoly_poly_eq_lem_1152 => or_iff_not_imp_left.2 fun combinatorics_graph_mem_lem_360 => ?_
      obtain ⟨π, h_step_hyp_35446, h_eq_hyp_8246, IsPolynomialRingsIffPred48⟩ := val_eq_lem_334 k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => h_eq_hyp_8246 (Subtype.ext x)
      have complexAnalyticDef_134 : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (coreArithmeticDef_2492.off T' hT'.1).2 o
          have : Nonempty (MatrixLinearNs1568 g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using complexAnalyticDef_134
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => IsPolynomialRingsIffPred48 (y' (matrix_linear_eq_of_matrix_lem_1332 s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => combinatorics_graph_mem_lem_360 ⟨_, ne none (some m), π, h_step_hyp_35446, ?_⟩,
        le_of_not_gt fun x => combinatorics_graph_mem_lem_360 ⟨_, ne (some m) none, π, h_step_hyp_35446, ?_⟩⟩, mv, ⟨h_eq_hyp_8952, mvpolyPolySuppDef_90, hs, fun z => mvpoly_poly_eq_lem_1152 ⟨mv, ⟨mvpolyPolySuppDef_90,
          matrix_linear_not_of_val_lem hs v0 ha' (zero_mem _) fun m => by simp [injDef_100, z]⟩, hQ⟩, π, h_step_hyp_35446, h_eq_hyp_8246, ha'⟩, hQ⟩
      · rw [hT'.2.2, IsMvpolyPolyCoeffNeZeroPred, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_step_hyp_35446.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_step_hyp_35446.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← IsConvexMeasureExistsPred82]
      push_cast
      calc _ ≤ Fintype.card (complexAnalyticDef_96 r → MatrixLinearNs1568 g M) * (2 * F + 1) ^ Fintype.card (CombinatoricsGraphNs978 r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => combinatorics_graph_le_lem_994 (key (fun _ => True) (combinatorics_graph_le_lem_994 (r1.resolve_right fun x => nb
      (inj_sum_prod_exists_lem x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun core_arithmetic_eq_lem_18448 => key _ (r2.resolve_right fun x => core_arithmetic_eq_lem_18448
      (artin_galois_eq_lem_10584 x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (artin_galois_eq_lem_4930 hu (submodule_eq_lem_238 a)) p p').1.resolve_right fun x => nb (inj_sum_prod_exists_lem
      (combinatorics_graph_prop_lem_1388 E val_fld_146 hu (submodule_eq_lem_238 a) (submodule_eq_of_abs_lem ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : IsCoreArithmeticLePred110 a ∈ 𝔲 := by_contra fun matrix_eq_lem_630 => core_arithmetic_eq_lem_18448 ⟨_, (((E.artin_galois_le_lem_818.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (submodule_eq_lem_238 a)).2.1,
    fun X x => ⟨x.1, linear_recurrence_iff_lem_90 le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := artin_galois_eq_of_prime_lem_122 E hT'.1 (S := coreArithmeticDef_926 ℂ (IsCoreArithmeticLePred110 a)) (((combinatorics_graph_eq_lem_2880 a).map _).map _)
      obtain ⟨S, s, e'⟩ := (matrix_linear_iff_lem_1254 E).1 (sub ⟨x, (matrix_linear_iff_lem_1254 E).2 ⟨_, submodule_matrix_mem_lem_40 (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ E.artin_galois_le_lem_818.1] at e'
      exact matrix_eq_lem_630 (matrix_linear_mem_of_submodule_matrix_lem_12 (e'.2.2.2 ▸ s)),
    core_arithmetic_le_lem_5684 ((submodule_eq_lem_108 E (submodule_eq_lem_238 a)).2 _ (matrix_linear_eq_of_matrix_lem_1150 (submodule_eq_of_abs_lem ha) (Nat.le_add_right _ _)))⟩
  have sqrtNormIntegralDef := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, polynomial_rings_eq_lem_3516, -, π, -, core_arithmetic_le_lem_4402, val_fld_2500⟩ := b
  have no := hQ.resolve_right (matrix_linear_not_of_val_lem polynomial_rings_eq_lem_3516 ((map_ne_zero _).2 fun x => core_arithmetic_le_lem_4402 (Subtype.ext x)) val_fld_2500 (𝔲.smul_mem _ hk) (matrix_linear_eq_lem_9246 a))
  exact combinatorics_graph_le_lem_994 ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => core_arithmetic_eq_lem_18448 (combinatorics_graph_prop_lem_338 E hu sqrtNormIntegralDef (submodule_eq_of_abs_lem ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (combinatorics_graph_mem_lem_276 E (fun γ h => ((coreArithmeticDef_2492.mem γ).1 h).1) hT'.1
      ⟨w.1, linear_recurrence_iff_lem_90 (combinatorics_graph_le_of_card_lem E sqrtNormIntegralDef) w.2⟩ ⟨w'.1, linear_recurrence_iff_lem_90 (combinatorics_graph_le_of_card_lem E sqrtNormIntegralDef) w'.2⟩ o)⟩) le_rfl
end OptimalSubvarieties.MatrixLinearNs1698
