import Proofs.MatrixLinear.MatrixLinearNs1698DerivNormIntegral
import Proofs.PolynomialRings.MatrixLinearNs2372MatrixLinearExists
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_linear_mem_of_submodule_matrix_lem_30 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n p : Type}
theorem CoreArithmeticNs3878.mul [Fintype n] {D D' : ℕ} {α : Matrix m n ℚ} {β : Matrix n p ℚ} (h : CoreArithmeticNs3878 D α) (h' : CoreArithmeticNs3878 D' β) :
    CoreArithmeticNs3878 (D * D') (α * β) := by
  obtain ⟨a, A, e⟩ := h
  obtain ⟨b, B, e'⟩ := h'
  refine ⟨Nat.mul_pos a b, A * B, (Matrix.map_mul (f := Int.castRingHom ℚ)).trans ?_⟩
  erw [e, e']
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul]
theorem CoreArithmeticNs3878.int (A : Matrix m n ℤ) : CoreArithmeticNs3878 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨one_pos, A, by simp⟩
theorem CoreArithmeticNs3878.up {D D' : ℕ} {α : Matrix m n ℚ} (h : CoreArithmeticNs3878 D α) (h' : 0 < D') : CoreArithmeticNs3878 (D * D') α := by
  obtain ⟨a, A, e⟩ := h
  refine ⟨Nat.mul_pos a h', (D' : ℤ) • A, ?_⟩
  rw [mul_comm, Nat.cast_mul, ← smul_smul, ← e]
  ext; simp
end
theorem CoreArithmeticNs3878.core_arithmetic_eq_lem_90 {D : ℕ} {α : AbelianHeightsNs14 g ℚ} (s : α ∈ symplecticGroup (Fin g) ℚ) (h : CoreArithmeticNs3878 D α) : CoreArithmeticNs3878 D α⁻¹ := by
  obtain ⟨a, A, e⟩ := h
  have j : combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [combinatoricsGraphDef_32, J, one_apply]
  refine ⟨a, -J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ, ?_⟩
  change combinatoricsGraphDef_32 _ = _
  rw [PolynomialRingsNs244.matrix_eq_lem_772, PolynomialRingsNs244.matrix_eq_lem_772, PolynomialRingsNs244.polynomial_rings_eq_lem_2668, j, SymplecticGroup.inv_eq_symplectic_inv _ s, combinatoricsGraphDef_32, transpose_map, e]
  simp
theorem CoreArithmeticNs3878.core_arithmetic_eq_of_matrix_zmod_lem {D : ℕ} {α β : AbelianHeightsNs14 g ℚ} {u u' u'' : ℕ → AbelianHeightsNs14 g ℤ} (h : CoreArithmeticNs3878 D α) (l : CoreArithmeticNs2200 u u'' α β)
    (i : ∀ N, 0 < N → TensorLiouvilleNs68 N (u' N * u N) 1) : CoreArithmeticNs3878 D β := by
  obtain ⟨a, A₁, e⟩ := h
  obtain ⟨D₀, A, B, d, eA, eB, c⟩ := l
  have d' : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.ne'
  have x : D • A = D₀ • A₁ := Matrix.ext fun i j => Int.cast_injective (α := ℚ) (by
    have p := congrFun (congrFun e i) j
    have q := congrFun (congrFun eA i) j
    simp only [combinatoricsGraphDef_32, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul] at p q ⊢
    push_cast
    rw [p, q]; ring)
  have y : TensorLiouvilleNs68 D₀ (D • B) 0 := by
    have c1 := PolynomialRingsNs244.matrix_eq_lem_1104.1 (c D₀ d)
    have core_arithmetic_le_lem_4728 := PolynomialRingsNs244.matrix_eq_lem_1104.1 (i D₀ d)
    have z : TensorLiouvilleNs68 D₀ (D₀ • A₁) 0 := fun i j => ⟨A₁ i j, by rw [sub_zero, Matrix.smul_apply, nsmul_eq_mul]⟩
    rw [← x, PolynomialRingsNs244.matrix_eq_lem_1104] at z
    rw [map_mul, map_one, mul_eq_one_comm] at core_arithmetic_le_lem_4728
    simp only [map_mul, map_nsmul, map_zero, PolynomialRingsNs244.matrix_eq_lem_1104] at c1 z ⊢
    rw [← mul_one (D • _), ← core_arithmetic_le_lem_4728, ← mul_assoc, smul_mul_assoc, ← c1, ← mul_smul_comm, z, mul_zero, zero_mul]
  choose C hC using y
  refine ⟨a, of C, Matrix.ext fun i j => mul_left_cancel₀ d' ?_⟩
  have p := congrArg (Int.cast : ℤ → ℚ) (hC i j)
  have q := congrFun (congrFun eB i) j
  rw [sub_zero, Matrix.smul_apply] at p
  simp only [combinatoricsGraphDef_32, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, of_apply] at p q ⊢
  push_cast at p
  rw [← p, q]; ring
theorem matrix_linear_eq_lem_7362 {α β : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) (h' : IsMatrixLinearMemPred2 β) : IsMatrixLinearMemPred2 (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩
theorem matrix_linear_mem_lem_692 : IsMatrixLinearMemPred2 (1 : AbelianHeightsNs14 (g + r) ℚ) := ⟨one_mem _, fun _ => one_mulVec _⟩
theorem matrix_linear_eq_lem_4446 (E : Ext) {α : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 α) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : artinGaloisDef_1512 α⁻¹ (artinGaloisDef_1512 α T) = T := by
  rw [← ((E.artin_galois_le_lem_818.2.2.2.1 g r T hT).2.2.2 α h).2.2 _ (E.artin_galois_le_lem_818.2.2.2.2.2.1 g r α h).1,
    nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), ((E.fr.hL2 _).2.2.1 T).1]
theorem matrix_linear_prop_of_submodule_lem_6 {Y Y' : ℕ} {𝔨 : Lie g} {B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} {L : Sub r} (t : IsSubmoduleSubmoduleEqPred Y 𝔨 B L) (h : Y ≤ Y') :
    IsSubmoduleSubmoduleEqPred Y' 𝔨 B L := ⟨t.1, matrix_linear_eq_of_matrix_lem_1150 t.2.1 h, matrix_linear_eq_of_matrix_lem_1150 t.2.2.1 h, matrix_linear_eq_of_matrix_lem_1150 t.2.2.2 h⟩
theorem supp_abs_ne_lem {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    co M T ≠ 0 := fun e => ((coreArithmeticDef_2492.off T hT).2 none).elim fun c h => h (congrFun e _)
theorem matrix_linear_exists_lem_1162 (E : Ext) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {σ : ℂ ≃+* ℂ} {T U V : ArtinGaloisNs1088 (g + r)}
    (a : F.ArtinGaloisNs4 (absDef_574 g r) (co M) σ T U) (b : F.ArtinGaloisNs4 (absDef_574 g r) (co M) σ T V) :
    ∃ γ, IsMatrixLinearMemPred2 γ ∧ CoreArithmeticNs3878 1 γ ∧ V = artinGaloisDef_1512 γ U := by
  obtain ⟨γ, h, e⟩ := coreArithmeticDef_2492.sep U a.2.1 V b.2.1 (artin_galois_iff_lem_850 ((artin_galois_eq_lem_1958 b.2.2).trans (artin_galois_eq_lem_1958 a.2.2).symm))
  exact ⟨combinatoricsGraphDef_32 γ.1, ((E.artin_galois_le_lem_818.2.1 g r).2.2.1 γ ((coreArithmeticDef_2492.mem γ).1 h).1).1, CoreArithmeticNs3878.int _, e.trans ((E.fr.hL2 _).1 _ _)⟩

theorem matrix_linear_eq_lem_10256 : IsMatrixLinearEqPred1232 := by
  intro E g2 h0 hQ hL hD hN hH hP hB g
  obtain ⟨-, -, -, good, coreArithmeticDef_2492, gc⟩ := E.b
  refine supp_le_lem_24 (matrix_linear_eq_lem_3854 (hH g) (abs_exists_lem_100 _ (g + 1) fun a _ => matrix_linear_eq_lem_3854 (hP a) (good a))) fun M M0 ⟨hH, lv⟩ r => ?_
  obtain ⟨cN, hN⟩ := hN g r
  obtain ⟨cH, hH⟩ := hH r
  choose! mvpoly_poly_eq_lem_1628 hP using fun a ha => (lv a ha).1 (g - a) r
  choose artinGaloisDef_1328 hL using fun a => hL a r
  choose IsZmodLePred10 hQ using fun a => hQ a r
  obtain ⟨c1, h1⟩ := sum_exists_lem_152 (fun a => mvpoly_poly_eq_lem_1628 a + artinGaloisDef_1328 a + IsZmodLePred10 a + cH + Fintype.card (tensorLiouvilleDef_74 a r M) ^ 2) g
  have polynomial_rings_eq_lem_6492 := (CoreArithmeticInjNs2.polynomial_rings_eq_lem_6.add CoreArithmeticInjNs2.IsCoreArithmeticEqPred2).pow cN
  have polynomial_rings_eq_lem_934 := (polynomial_rings_eq_lem_6492.add CoreArithmeticInjNs2.IsCoreArithmeticEqPred2).pow c1
  obtain ⟨c, hc⟩ := (((CoreArithmeticInjNs2.const c1).mul (polynomial_rings_eq_lem_934.mul (polynomial_rings_eq_lem_934.add CoreArithmeticInjNs2.mvpoly_poly_eq_lem))).add (polynomial_rings_eq_lem_934.mul polynomial_rings_eq_lem_934)).add
    ((((polynomial_rings_eq_lem_6492.mul polynomial_rings_eq_lem_934).add ((polynomial_rings_eq_lem_934.add polynomial_rings_eq_lem_6492).add (((CoreArithmeticInjNs2.mvpoly_poly_eq_lem.add CoreArithmeticInjNs2.polynomial_rings_eq_lem_6).add CoreArithmeticInjNs2.IsCoreArithmeticEqPred2).pow c1))).add CoreArithmeticInjNs2.IsCoreArithmeticEqPred2).pow c1)
  refine ⟨c, fun X T k _ y PolynomialRingsNs1210 hT IsConvexMeasureLePred102 => ?_⟩
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, PolynomialRingsNs2250, eα, t, ad, core_arithmetic_eq_lem_15176, ins⟩ := hN X T hT.1 IsConvexMeasureLePred102
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, tac_step_4⟩ := (lv (g₀ + g₁) (by omega)).2
  obtain ⟨_, _, h_step_hyp_16760⟩ := (lv g₀ (by omega)).2
  obtain ⟨_, _, h_step_hyp_55870⟩ := (lv g₁ (by omega)).2
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change artinGaloisDef_1512 α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, coreArithmeticDef_2286, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad core_arithmetic_eq_lem_15176
  have := p₂.2.1
  have := sum_exists_of_lin_indep_lem k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl PolynomialRingsNs2250 (by omega)
  have core_arithmetic_eq_lem_20322 := up X Y (mvpoly_poly_eq_lem_1628 g₁) le_rfl le_rfl (by omega)
  have hX := (hc X PolynomialRingsNs1210).2
  beta_reduce at hX
  have matrix_linear_eq_zero_lem_172 : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 core_arithmetic_eq_lem_20322 matrix_linear_eq_zero_lem_172 hX1
  refine ⟨g₀, by omega, T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' h_step_hyp_18052 𝔲 Z hu z val_lt_lem_128 h_step_hyp_45886 nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ mvpoly_poly_eq_lem_1628 g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have sumDef_200 := log_height_le_lem_88 y
    have a := ((h0.1 _ _).2.2.2 k y (supp_abs_ne_lem (coreArithmeticDef_2492 _ r M _ _ tac_step_4) hT.1) hT.2.2).1
    have a₁ : absDef_560 (co M (core_arithmetic_eq_lem_10620 T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : absDef_560 (co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (tensorLiouvilleDef_74 g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (supp_abs_ne_lem (coreArithmeticDef_2492 _ r M _ _ h_step_hyp_16760) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (tensorLiouvilleDef_74 g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have CoreArithmeticNs3124 := artin_galois_le_lem_3668 nb
  obtain ⟨n₁, s1, s2, witt_subspace_eq_lem_2272, -⟩ := shift E m₁ coreArithmeticDef_2286.neg
  have h_eq_hyp_3638 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S coreArithmeticDef_2286
  have h_step_hyp_57252 : OptimalSubvarieties.ConvexMeasureNs1540 (mk true 𝔨 B L) (T₁ + IsMatrixCoeffMatrixEqZeroPred g₁ (-S)) := ((E.artin_galois_le_lem_818.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ core_arithmetic_eq_lem_15176, by rwa [witt_subspace_eq_lem_2272, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, h_le_hyp_6934⟩ := gc _ r M M0 tac_step_4.galois_mem_lem_4 σ (artin_galois_eq_lem_3138 M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, h_step_hyp_32190⟩ := gc _ r M M0 h_step_hyp_16760.galois_mem_lem_4 σ (artin_galois_eq_lem_3138 M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 h_step_hyp_55870.galois_mem_lem_4 σ (artin_galois_eq_lem_3138 M0 z) _ n₁
  obtain ⟨γ, h_eq_hyp_904, h_step_hyp_51718, rfl⟩ := matrix_linear_exists_lem_1162 E (coreArithmeticDef_2492 _ r M _ _ tac_step_4) h_le_hyp_6934 val_lt_lem_128
  obtain ⟨γ₀, h_step_hyp_19004, h_step_hyp_19424, e₀⟩ := matrix_linear_exists_lem_1162 E (coreArithmeticDef_2492 _ r M _ _ h_step_hyp_16760) h_step_hyp_45886 h_step_hyp_32190
  have h_eq_hyp_3066 := hQ g₀ γ₀ 1 1 _ Z _ _ h_step_hyp_19004 matrix_linear_mem_lem_692 h_step_hyp_19424 (PolynomialRingsNs244.matrix_eq_lem_1702 ▸ CoreArithmeticNs3878.int 1) (artin_galois_eq_lem_4930 hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at h_eq_hyp_3066
  obtain ⟨tensorLiouvilleDef_56, mk₂, -⟩ := ((E.galois_mem_lem_4.2.1 _ _).1 σ _ _ _ (((E.galois_mem_lem_4.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (matrix_linear_le_lem_12 r)
  change TensorLiouvilleStruct16 σ (core_arithmetic_eq_lem_10620 _ _) (core_arithmetic_eq_lem_10620 _ _) _ at mk₂
  rw [h_eq_hyp_3638, ← eα] at mk₂
  obtain ⟨β, pβ, abs_exists_lem_148, eβ⟩ := g2 _ r σ T U _ u tensorLiouvilleDef_56 α pα mk mk₂
  obtain ⟨u', -, val_eq_of_prime_lem_22⟩ := ((E.galois_mem_lem_4.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, h_step_hyp_25170, B', h_step_hyp_12172, h_step_hyp_29364, h_step_hyp_52766, t', core_arithmetic_le_lem_4580⟩ := hL g₁ σ _ _ _ Y 𝔨 B L mk₁ t h_step_hyp_57252
  obtain ⟨β₂, h_step_hyp_54508, h_step_hyp_38060, h_step_hyp_38084⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ h_step_hyp_12172 h_step_hyp_29364
  have h_eq_hyp_9260 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ artinGaloisDef_1328 g₁ + Y) _ 𝔨 B h_step_hyp_25170 B' L 𝔲 (matrix_linear_prop_of_submodule_lem_6 t (Nat.le_add_left _ _))
    (matrix_linear_prop_of_submodule_lem_6 t' (Nat.le_add_right _ _)) h_step_hyp_57252 core_arithmetic_le_lem_4580 hu (h_eq_hyp_3638.symm ▸ ins) h_eq_hyp_3066
  rw [h_eq_hyp_3638, ← eα, ← h_step_hyp_38084, eβ, ← ((E.artin_galois_le_lem_818.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ h_step_hyp_54508] at h_eq_hyp_9260
  have h_step_hyp_1062 := matrix_linear_eq_lem_7362 h_step_hyp_54508 pβ
  have h_step_hyp_32790 := (E.artin_galois_le_lem_818.2.2.2.2.2.1 _ r _ h_step_hyp_1062).1
  have h_eq_hyp_1736 := hQ _ (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (matrix_linear_eq_lem_7362 h_eq_hyp_904 h_step_hyp_32790) (E.artin_galois_le_lem_818.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using h_step_hyp_51718.mul ((h_step_hyp_38060.mul (dα.core_arithmetic_eq_of_matrix_zmod_lem abs_exists_lem_148 val_eq_of_prime_lem_22)).core_arithmetic_eq_lem_90 h_step_hyp_1062.1)) ((dα.core_arithmetic_eq_lem_90 pα.1).up h_step_hyp_29364.1) hu h_eq_hyp_9260
  rw [matrix_linear_eq_lem_4446 E pα hT.1, ((E.artin_galois_le_lem_818.2.2.2.1 _ r _ ((E.artin_galois_le_lem_818.2.2.2.1 _ r U mk.tgt).2.2.2 _ h_step_hyp_1062).1).2.2.2 _ h_step_hyp_32790).2.2 _ h_eq_hyp_904,
    matrix_linear_eq_lem_4446 E h_step_hyp_1062 mk.tgt] at h_eq_hyp_1736
  refine inj_sum_prod_exists_lem h_eq_hyp_1736 (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (artinGaloisDef_1328 g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 PolynomialRingsNs2250).trans v2
    have matrix_linear_le_lem_1238 : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast h_step_hyp_52766) v1
    have primeSpectrumIdealPrimeDef_4 : (1 + Z + 2) ^ IsZmodLePred10 g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end OptimalSubvarieties.MatrixLinearNs1698
