import Proofs.MatrixLinear.GMatrix628
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem MatrixLinearNs718.convexMeasureDef_422 (F : MatrixLinearNs718) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsSubmoduleAbsExistsPred44) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (𝔮 : Lie (g + r)) a N,
    IsSubmoduleMatrixAbsLePred c a → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 a → MatrixLinearNs466 𝔮 N → ∃ (q : ℕ) (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ AbelianHeightsNs314 ((N + 2) ^ e : ℕ) v₀ ∧ MatrixLinearNs1724 𝔥.toSubmodule ((N + 2) ^ e) ∧ MatrixLinearNs1724 B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, artin_galois_mem_lem_1100 A' = A) ∧ (∀ b ∈ B, ∃ S, linearRecurrenceDef 0 0 b S ∈ 𝔮) ∧
      ∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T → MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 T) ∧ polynomial_rings_eq_lem_2610 T - coreArithmeticDef_926 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ submoduleMatrixSubmoduleDef ℝ B := by
  obtain ⟨e, ms⟩ := ms g r c hc
  refine ⟨e, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, s1, v1, -, val_lt_lem_128, abelianHeightsDef_260, complexAnalyticDef_38, h_ne_zero_hyp_1878, p1', -⟩ := ms 𝔮 a N red (F.matrix_linear_prop_lem_2132 ad) sz
  obtain ⟨p, d, PolynomialRingsNs498, MatrixLinearNs2180⟩ := F.matrixLinearDef_936 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T) => (((F.val_fld_2816 g r _ (F.val_fld_2816 g r _ p).1).2.2.2 _ _ (matrix_linear_eq_of_det_lem_90 d val_lt_lem_128)).2.2 T h.1).2.1 h
  obtain ⟨det_eq_lem_342, le, eq, -⟩ := (val_fld_4138 g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 abelianHeightsDef_260
  have mem : ∀ A ∈ tensorLiouvilleDef_20 𝔩, ∀ v ∈ submoduleAbsDef_2 𝔩, _ ∈ 𝔮 := fun A hA v core_arithmetic_eq_lem_15176 => PolynomialRingsNs498 A v 0 (det_eq_lem_342.1 A hA) ▸
    (val_lt_lem_128 _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ det_eq_lem_342).1 _).2 ⟨0, fun _ => rfl, A, hA, v, core_arithmetic_eq_lem_15176, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, val_abs_le_lem_4.2 (by exact_mod_cast v1), h_ne_zero_hyp_1878, p1', det_eq_lem_342.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.matrix_linear_eq_lem_12902 _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := MatrixLinearNs2180 T h.1
    have := ((val_fld_4138 g r _ t1).2.1 _ _ _ det_eq_lem_342).1.1 ((congrArg (OptimalSubvarieties.ConvexMeasureNs1540 · _) (eq (complexAnalyticDef_38 ad))).mp (tr T h))
    rw [matrix_linear_le_lem_2088, matrix_linear_lt_lem_352] at this
    exact ⟨this.1, this.2.1⟩

theorem polynomial_rings_eq_lem_3250 {T : ArtinGaloisNs1088 (g + r)} {𝔥 𝔨 : Lie g} {B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} {ε : AbelianHeightsNs14 g ℚ} {e : AbelianHeightsNs14 g ℤ}
    {v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ} {q q₁ K : ℕ} (q0 : 0 < q) (witt_subspace_eq_lem_336 : 0 < q₁) (K0 : 0 < K) (be : AbelianHeightsNs314 K e) (bv : AbelianHeightsNs314 K v₀)
    (he : combinatoricsGraphDef_32 e = (q₁ : ℚ) • ε) (s1 : MatrixLinearNs1724 𝔥.toSubmodule K) (s2 : MatrixLinearNs1724 B K) (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε) (matrix_linear_eq_lem_9940 : ∀ A ∈ 𝔥, A * ε = ε * A) (hb : ∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B)
    (hk : 𝔨.toSubmodule = 𝔥.toSubmodule.map (matrixLinearDef_444 ε)) (sk : IsMatrixMatrixEqZeroPred2 𝔨) (mvpoly_poly_le_lem_86 : ∀ b ∈ B, linearRecurrenceDef 0 0 (ε * b) 0 ∈ tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T)
    (det_deriv_eq_lem_6 : coreArithmeticDef_926 ℝ ε * artinGaloisDef_132 (tau_2 T) ∈ matrixLinearDef_666 𝔨) (core_arithmetic_eq_lem_15176 : polynomial_rings_eq_lem_2610 T - coreArithmeticDef_926 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ submoduleMatrixSubmoduleDef ℝ B)
    (abelianHeightsDef_260 : MatrixLinearNs2372.submoduleAbsDef 𝔨 (tau_2 T) ⊆ MatrixLinearNs2372.submoduleAbsDef (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) (tau_2 T)) (complexAnalyticDef_38 : ∃ τ' ∈ MatrixLinearNs2372.submoduleAbsDef 𝔨 (tau_2 T), τ' ≠ tau_2 T) :
    CutOutInWeight (q₁ * q * ((Fintype.card (artinGaloisDef_1040 g) + 1) * (K * K))) T := by
  have linear_recurrence_eq_lem_486 : Fintype.card (artinGaloisDef_1040 g) * (K * K) ≤ (Fintype.card (artinGaloisDef_1040 g) + 1) * (K * K) := by gcongr; omega
  have linear_recurrence_eq_lem_500 : K ≤ (Fintype.card (artinGaloisDef_1040 g) + 1) * (K * K) := by nlinarith [Nat.le_mul_self K]
  generalize (Fintype.card (artinGaloisDef_1040 g) + 1) * (K * K) = Q at *
  have CoreArithmeticNs3418 : 0 < Q := by omega
  have linear_recurrence_eq_lem_320 : Q ≤ q₁ * q * Q := Nat.le_mul_of_pos_left _ (by positivity)
  have linear_recurrence_eq_lem_844 : q * Q ≤ q₁ * q * Q := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ witt_subspace_eq_lem_336
  have bs : ∀ {m n : Type} (c L : ℕ) (x : Matrix m n ℤ), AbelianHeightsNs314 L x → c ≤ q₁ * q * Q → L ≤ q₁ * q * Q →
      AbelianHeightsNs314 (((q₁ * q * Q : ℕ) : ℝ) ^ 2) ((c : ℤ) • x) := fun c L x h a b i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Int.norm_natCast, pow_two]
    exact mul_le_mul (by exact_mod_cast a) ((h i j).trans (by exact_mod_cast b)) (norm_nonneg _) (by positivity)
  have mp : ∀ {m n : Type} (c : ℕ) (x : Matrix m n ℤ), ((c : ℤ) • x).map (Int.cast : ℤ → ℚ) = (c : ℚ) • x.map Int.cast :=
    fun c x => by ext; simp
  have hE : combinatoricsGraphDef_32 (((q * Q : ℕ) : ℤ) • e) = ((q₁ * q * Q : ℕ) : ℚ) • ε := by
    rw [combinatoricsGraphDef_32, mp, show e.map _ = _ from he, smul_smul]; congr 1; push_cast; ring
  have hV : (((Q : ℕ) : ℤ) • (e * v₀)).map (Int.cast : ℤ → ℚ) =
      ((q₁ * q * Q : ℕ) : ℚ) • (ε * ((q : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) := by
    rw [mp, show (e * v₀).map (Int.cast : ℤ → ℚ) = combinatoricsGraphDef_32 e * v₀.map (Int.cast : ℤ → ℚ) from Matrix.map_mul (f := Int.castRingHom ℚ),
      he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1; push_cast; field_simp
  have mvpoly_poly_eq_lem_1986 := bs (q * Q) K e be linear_recurrence_eq_lem_844 (linear_recurrence_eq_lem_500.trans linear_recurrence_eq_lem_320)
  have polynomial_rings_eq_lem_4406 := bs Q Q (e * v₀) (artin_galois_le_lem_50 (norm_le_lem_362 be bv) (by exact_mod_cast linear_recurrence_eq_lem_486)) linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_320
  have t1 := matrix_linear_prop_of_abs_lem_10 witt_subspace_eq_lem_336 he be s1 (linear_recurrence_eq_lem_486.trans linear_recurrence_eq_lem_320)
  have t2 := matrix_linear_prop_of_abs_lem_10 witt_subspace_eq_lem_336 he be s2 (linear_recurrence_eq_lem_486.trans linear_recurrence_eq_lem_320)
  have MatrixLinearNs996 : 0 < q₁ * q * Q := by positivity
  generalize ((q * Q : ℕ) : ℤ) • e = E at *
  generalize ((Q : ℕ) : ℤ) • (e * v₀) = V at *
  generalize q₁ * q * Q = N at *
  have inj : Function.Injective (combinatoricsGraphDef_32 (g := g)) := Matrix.map_injective Int.cast_injective
  have matrix_eq_zero_lem_168 : combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [combinatoricsGraphDef_32, J, one_apply]
  have hR : toR (combinatoricsGraphDef_32 E) = (N : ℝ) • coreArithmeticDef_926 ℝ ε := by rw [hE]; exact (matrix_eq_lem_1316 _ _).trans (by rw [Rat.cast_natCast])
  refine ⟨E, 𝔨, B.map (matrixLinearDef_444 ε), V, MatrixLinearNs996, inj ?_, inj ?_, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, sk, hk ▸ t1, t2, fun A hA => ?_, ?_, ?_, ?_, abelianHeightsDef_260, complexAnalyticDef_38⟩
  · rw [ComplexAnalyticNs108.G.matrix_eq_lem_772, ← Nat.cast_smul_eq_nsmul ℤ, show combinatoricsGraphDef_32 ((N : ℤ) • E) = (N : ℚ) • combinatoricsGraphDef_32 E from mp N E, hE,
      smul_mul_assoc, mul_smul_comm, e1]
  · rw [ComplexAnalyticNs108.G.matrix_eq_lem_772, ComplexAnalyticNs108.G.matrix_eq_lem_772, show combinatoricsGraphDef_32 Eᵀ = (combinatoricsGraphDef_32 E)ᵀ from rfl, hE, matrix_eq_zero_lem_168, transpose_smul, smul_mul_assoc,
      mul_smul_comm, e2]
  · obtain ⟨A, hA', rfl⟩ := hk.le hA
    refine ⟨?_, ?_⟩
    · change _ * (ε * A) = N • (ε * A)
      rw [hE, smul_mul_assoc, ← mul_assoc, e1, Nat.cast_smul_eq_nsmul]
    · rintro _ ⟨b, h, rfl⟩
      refine ⟨_, hb A hA' b h, ?_⟩
      change ε * (A * b) = ε * A * (ε * b)
      rw [← Matrix.mul_assoc (ε * A), mul_assoc ε, matrix_linear_eq_lem_9940 A hA', ← mul_assoc, e1, Matrix.mul_assoc]
  · rintro _ ⟨b, h, rfl⟩
    refine ⟨?_, mvpoly_poly_le_lem_86 b h⟩
    change combinatoricsGraphDef_32 E * (ε * b) = N • (ε * b)
    rw [hE, Matrix.smul_mul, ← Matrix.mul_assoc, e1, Nat.cast_smul_eq_nsmul]
  · rw [hR, smul_mul_assoc]; exact Submodule.smul_mem _ _ det_deriv_eq_lem_6
  · rw [hR, show V.map (Int.cast : ℤ → ℝ) = coreArithmeticDef_926 ℝ (V.map Int.cast) by ext; simp, hV, matrix_eq_lem_1316, matrix_eq_lem_2582, Rat.cast_natCast,
      Matrix.smul_mul, ← smul_sub, ← Matrix.mul_sub]
    refine Submodule.smul_mem _ _ (matrix_linear_mem_of_submodule_matrix_lem_44 (matrixLinearDef_444 (coreArithmeticDef_926 ℝ ε)) _ (fun b h => ?_) _ core_arithmetic_eq_lem_15176)
    change coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ b ∈ _
    rw [← matrix_eq_lem_2582]; exact submodule_matrix_mem_lem_40 ⟨b, h, rfl⟩
theorem submodule_le_of_matrix_lem_4 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : MatrixLinearNs1724 U N) (hN : N ≤ N') : MatrixLinearNs1724 U N' :=
  h.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)
theorem matrix_linear_le_lem_1514 (N a b : ℕ) : ((N + 2) ^ a + 2) ^ b ≤ (N + 2) ^ ((a + 2) * b) := by
  rw [pow_mul, pow_add]
  have : 1 ≤ (N + 2) ^ a := Nat.one_le_pow _ _ (by omega)
  have h : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem MatrixLinearStruct360 (F : MatrixLinearNs718) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsSubmoduleAbsExistsPred44) (matrix_linear_eq_lem_3648 : IsSubmoduleAbsIffPred) (matrix_linear_eq_lem_11546 : SubmoduleAbsSumStruct) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 (R : G) (N : ℕ), AbelianHeightsStruct12 ρ π 𝒯 →
    (complexAnalyticDef_30 ℚ (ρ true R) - 1) * (complexAnalyticDef_30 ℚ (ρ true R) - 1) = 0 → PolynomialRingsNs660 (complexAnalyticDef_30 ℚ (ρ true R) - 1) → artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, IsSubmoduleMatrixAbsLePred c₀ (a j)) → MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) N → (∀ T ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) (IsIdealAbsExistsPred T)) → ∀ s ∈ 𝒯,
    (∀ γ, complexAnalyticDef_30 ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ combinatorics_graph_mem_lem_360 (submoduleAbsDef_24 r) (s true)) → ∃ N' ≤ (N + 2) ^ c, CutOutInWeight N' (s true) := by
  obtain ⟨c₁, matrix_linear_iff_of_submodule_lem_24⟩ := F.matrix_linear_iff_of_submodule_lem_24 matrix_linear_eq_lem_3648 g r hc
  obtain ⟨c₂, convexMeasureDef_422⟩ := F.convexMeasureDef_422 val_fld_4138 ms g r hc
  obtain ⟨c₃, h_step_hyp_46008⟩ := submodule_exists_lem_68 F.l1 matrix_linear_eq_lem_11546 g
  obtain ⟨c₄, polynomial_rings_exists_of_coeff_lem_6⟩ := matrix_linear_le_lem_2216 (Fintype.card (artinGaloisDef_1040 g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, fun G _ ρ π 𝒯 R N D r1 r2 matrix_linear_le_lem_238 a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := matrix_linear_iff_of_submodule_lem_24 a N red sz
  have artin_galois_le_lem_2152 : ∀ T ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (matrix_linear_iff_lem_1000.1 (matrix_linear_mem_lem_616 hA)).2, submodule_le_lem_38 matrix_linear_ne_zero_lem_38 (polynomialRingsDef_754 T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, witt_subspace_eq_lem_336, bv, s1, s2, hb, h1, h2, h3⟩ := convexMeasureDef_422 𝔮 _ _ (red true) (artin_galois_le_lem_2152 a ha) matrix_linear_mem_lem_1776
  have matrix_linear_eq_lem_6810 : ∀ γ δ, complexAnalyticDef_136 ℚ (ρ true γ) (complexAnalyticDef_30 ℚ (ρ true δ) - 1) = complexAnalyticDef_30 ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [matrix_linear_eq_zero_lem_644, map_mul, map_mul, map_inv]
  have suppCoeffSumDef_2 : ∀ δ, artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℚ (ρ true δ) - 1) = complexAnalyticDef_30 ℚ (π true δ) - 1 := fun δ => by
    rw [matrix_linear_eq_lem_5698, inj_eq_lem_324, complexAnalyticDef_30, complexAnalyticDef_30, (D.prop_fld_1120 true δ).2]; rfl
  have core_arithmetic_ne_zero_lem_632 : ∀ γ, MatrixLinearSpanNs2 0 (complexAnalyticDef_30 ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => matrix_linear_eq_lem_6810 γ R ▸ MatrixLinearSpanNs2.MatrixLinearNs2008
    ⟨r2, by rw [sub_mul, matrix_linear_eq_lem_12212 (D.prop_fld_1120 true R).1]; simp⟩ (D.prop_fld_1120 true γ).1
  have core_arithmetic_le_lem_5742 : ∀ γ, (complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1) * (complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← suppCoeffSumDef_2, ← matrix_linear_eq_lem_13980 (core_arithmetic_ne_zero_lem_632 γ) (core_arithmetic_ne_zero_lem_632 γ), ← matrix_linear_eq_lem_6810, ← core_arithmetic_eq_lem_13320, r1, matrix_linear_eq_zero_lem_1720]; rfl
  have h_step_hyp_4182 : ∀ γ, (complexAnalyticDef_30 ℝ (π true (γ * R * γ⁻¹)) - 1) * (complexAnalyticDef_30 ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← submodule_exists_lem_56, ← matrix_eq_lem_2582, core_arithmetic_le_lem_5742, matrix_eq_zero_lem_274]
  have xs : ∀ γ, PolynomialRingsNs660 (complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.matrix_linear_exists_lem_154 (core_arithmetic_ne_zero_lem_632 γ)
    rwa [suppCoeffSumDef_2] at h
  obtain ⟨𝒰, u1, core_arithmetic_eq_lem_20322⟩ := submodule_mem_lem_156 D.pure R core_arithmetic_le_lem_5742 xs
  have matrix_linear_ne_zero_lem_760 : ∀ T ∈ 𝒯, artinGaloisDef_132 (tau_2 (T true)) ∈ matrixLinearDef_666 (MatrixLinearNs2372.submoduleDef_14 (tau_2 (a true))) := fun T h =>
    matrix_linear_mem_lem_2760 (submodule_le_lem_38 (le_sup_left.trans (F.matrix_linear_le_lem_1150 core_arithmetic_le_lem_2090 (m a ha _) submodule_mem_lem_300)) (polynomialRingsDef_754 T (m T h) (ad T h))) (F.matrix_linear_eq_lem_10328 (m T h _))
  have ja : ∀ δ, complexAnalyticDef_136 ℝ (π true δ) (artinGaloisDef_132 (tau_2 (a true))) ∈ matrixLinearDef_666 (MatrixLinearNs2372.submoduleDef_14 (tau_2 (a true))) := fun δ => by
    have := matrix_linear_ne_zero_lem_760 _ (D.artin_galois_exists_of_submodule_lem δ a ha)
    rwa [F.matrix_eq_lem_1976 (m a ha _) (D.prop_fld_1120 true δ).1 (D.prop_fld_1120 true δ).2, (matrix_linear_eq_lem_13876 F.sqrtNormIntegralDef _ (τ := tau_2 _) (m a ha _).2).2] at this
  have sum_le_lem_288 : MatrixLinearNs2372.ArtinGaloisNs1668 𝒰 (tau_2 (a true)) := core_arithmetic_eq_lem_20322 _ ⟨a, ha, rfl⟩
  have deriv_norm_integral_le_lem : MatrixLinearNs2372.ArtinGaloisNs1668 𝒰 (tau_2 (s true)) := core_arithmetic_eq_lem_20322 _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, hk, sk, det_deriv_eq_lem_6, abelianHeightsDef_260⟩ := matrix_linear_exists_of_submodule_lem_12 F.l1 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_3436 u1 (by rintro _ ⟨γ, rfl⟩; exact core_arithmetic_le_lem_5742 γ) sum_le_lem_288 deriv_norm_integral_le_lem
    (by rintro _ ⟨γ, rfl⟩
        refine norm_integral_eq_of_measurable_lem core_arithmetic_le_lem_2090 sum_le_lem_288.1 (schemes_curves_exists_lem_146 ?_)
        rw [submodule_exists_lem_56, (det_eq_lem_278 (h_step_hyp_4182 γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.matrix_linear_mem_lem_2282 core_arithmetic_le_lem_2090 (m s hs _) submodule_abs_mem_lem_10 (nu γ); rwa [suppCoeffSumDef_2] at this) (matrix_linear_ne_zero_lem_760 s hs) (h3 _ (artin_galois_le_lem_2152 a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.matrix_linear_mem_lem_2282 core_arithmetic_le_lem_2090 (m a ha _) submodule_mem_lem_300 (matrix_linear_mem_lem_616 x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := h_step_hyp_46008 𝔥 _ _ ε (h3 _ (artin_galois_le_lem_2152 a ha)).1 (submodule_le_of_matrix_lem_4 s1 (matrix_linear_le_lem_1514 N c₁ c₂)) E.idem E.adj matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  have K1 := matrix_linear_le_lem_1514 N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have PolynomialRingsNs1298 := (matrix_linear_le_lem_1514 N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have MatrixLinearNs2844 := polynomial_rings_exists_of_coeff_lem_6 N
  rw [pow_mul] at MatrixLinearNs2844
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 PolynomialRingsNs1298 MatrixLinearNs2844 K0
  refine ⟨_, le_trans ?_ MatrixLinearNs2844, polynomial_rings_eq_lem_3250 q0 p0 K0 (artin_galois_le_lem_50 be (Nat.cast_le.2 K2)) (artin_galois_le_lem_50 bv (Nat.cast_le.2 PolynomialRingsNs1298)) he
    (submodule_le_of_matrix_lem_4 s1 PolynomialRingsNs1298) (submodule_le_of_matrix_lem_4 s2 PolynomialRingsNs1298) E.idem E.adj matrix_linear_eq_lem_9940 hb hk sk (fun b h => ?_) det_deriv_eq_lem_6 (h3 _ (artin_galois_le_lem_2152 s hs)).2 abelianHeightsDef_260 ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (witt_subspace_eq_lem_336.trans PolynomialRingsNs1298))).trans_eq (by ring)
  · obtain ⟨b₁, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_exists_lem_22 F.l1 sum_le_lem_288 (fun x hx => hb x (linear_recurrence_eq_lem_486 hx))
      (fun w hw => matrix_linear_mem_of_submodule_matrix_lem_18 (U := 𝔥.toSubmodule) hb _ (h3 _ (artin_galois_le_lem_2152 a ha)).1.2.2 _ (submodule_matrix_mem_lem_40 hw)) b h
    have h_val_hyp_172 := E.kill _ (coreArithmeticDef_926 ℝ (b - b₁)) fun x hx => by rw [← matrix_eq_lem_2582, y2 x hx, matrix_eq_zero_lem_274]
    have IsWittSubspaceLtPred50 : coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ b₁ - coreArithmeticDef_926 ℝ b₁ = 0 := submodule_mem_of_matrix_lem_6 (matrixLinearDef_444 (coreArithmeticDef_926 ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ (x * w) - coreArithmeticDef_926 ℝ (x * w) = 0
      rw [matrix_eq_lem_2582, ← Matrix.mul_assoc, E.unit (coreArithmeticDef_926 ℝ x) (submodule_mem_lem_302 hx), sub_self]) b₁ core_arithmetic_le_lem_1694
    rw [matrix_eq_lem_770, Matrix.mul_sub, sub_eq_zero.1 IsWittSubspaceLtPred50, ← matrix_eq_lem_2582, sub_eq_zero] at h_val_hyp_172
    rw [matrix_linear_eq_of_matrix_lem_498 h_val_hyp_172]
    have z0 : linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) 0 = 0 := by simpa using (F.matrix_linear_eq_lem_3628 (-1) 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) 0 0 0).symm
    let f : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ := ⟨⟨fun v => linearRecurrenceDef 0 0 v 0, fun v v' => by
      simpa using (F.matrix_linear_eq_lem_3628 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.matrix_linear_eq_lem_3628 t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (tensorLiouvilleDef_70 (submoduleAbsDef_24 r) (s true)).toSubmodule.comap f)).2 ?_ core_arithmetic_le_lem_1694
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (tensorLiouvilleDef_70 (submoduleAbsDef_24 r) (s true)).toSubmodule.comap (f ∘ₗ submodule_iff_lem_122 w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.matrix_linear_exists_lem_844 (m a ha _) (matrix_linear_mem_lem_616 t1)
    have core_arithmetic_le_lem_4224 := matrix_linear_exists_lem_1036 F D submodule_abs_mem_lem_10 hs a ha
    have matrix_linear_le_lem_2088 := neg_mem (matrix_linear_iff_lem_1230.1 (sup_le ((F.matrix_linear_iff_lem_1104 core_arithmetic_le_lem_4224.1 core_arithmetic_le_lem_4224.2.1).1 core_arithmetic_le_lem_4224) (submodule_le_lem_46 _) t2) _ fun δ => by
      rw [matrix_linear_eq_lem_6810 δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, matrix_linear_lt_lem_352⟩ := F.matrix_linear_exists_lem_154 (core_arithmetic_ne_zero_lem_632 γ)
    rw [map_one, core_arithmetic_eq_lem_23376, neg_sub, matrix_linear_lt_lem_352, suppCoeffSumDef_2, F.matrix_linear_eq_lem_6970 _ _ _ _ _ _ (xs γ) tendsto_sum_mem_lem_12] at matrix_linear_le_lem_2088
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at matrix_linear_le_lem_2088
    obtain ⟨_, matrix_linear_eq_lem_12402⟩ := F.matrix_linear_exists_lem_844 (m s hs _) matrix_linear_le_lem_2088
    exact F.matrix_linear_mem_lem_1604 (m s hs _) matrix_linear_eq_lem_12402
  · obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_eq_lem_13876 F.sqrtNormIntegralDef (π true (1 * R * 1⁻¹)) deriv_norm_integral_le_lem.1
    have h_val_hyp_172 : complexAnalyticDef_30 ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ matrixLinearDef_666 𝒰 := submodule_exists_lem_56 (K := ℝ) _ ▸ submodule_mem_lem_302 (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have IsWittSubspaceLtPred50 := neg_mem (matrix_linear_mem_lem_1346 deriv_norm_integral_le_lem.2.2 _ h_val_hyp_172)
    rw [neg_sub] at IsWittSubspaceLtPred50
    refine ⟨_, ⟨core_arithmetic_le_lem_1694, submodule_iff_lem_134 linear_recurrence_eq_lem_500 (schemes_curves_exists_lem_146 ?_)⟩, fun h => matrix_linear_le_lem_238 ?_⟩
    · rw [y2, (det_eq_lem_278 (h_step_hyp_4182 1) _).2]
      exact add_mem (nsmul_mem IsWittSubspaceLtPred50 2) (matrix_linear_mem_lem_32 (fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b) _ h_val_hyp_172 _ IsWittSubspaceLtPred50)
    · rw [h, complexAnalyticDef_136] at y2
      have h_eventually_hyp_96 := (matrix_linear_eq_zero_lem_416 F.l1 deriv_norm_integral_le_lem.1 (z := complexAnalyticDef_30 ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := core_arithmetic_eq_lem_11396 (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize complexAnalyticDef_30 ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize complexAnalyticDef_30 ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * artinGaloisDef_132 (tau_2 (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (submodule_abs_mem_lem_8 core_arithmetic_le_lem_2090 deriv_norm_integral_le_lem.2.1 h_val_hyp_172), neg_mul, mul_assoc (J (Fin g) ℝ), h_step_hyp_4182]; simp)
      rw [← submodule_exists_lem_56, ← matrix_eq_zero_lem_274] at h_eventually_hyp_96
      rw [suppCoeffSumDef_2]; simpa using matrix_linear_eq_of_matrix_lem_498 h_eventually_hyp_96

theorem matrix_linear_eq_lem_1314 (F : MatrixLinearNs718) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (red : IsArtinGaloisExistsPred504) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsSubmoduleAbsExistsPred44) (matrix_linear_eq_lem_3648 : IsSubmoduleAbsIffPred) (matrix_linear_eq_lem_11546 : SubmoduleAbsSumStruct) : IsAbelianHeightsExistsPred166 :=
  fun g r => by
  obtain ⟨c₀, hc, red⟩ := red g
  obtain ⟨c, e0⟩ := MatrixLinearStruct360 F core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_3436 val_fld_4138 ms matrix_linear_eq_lem_3648 matrix_linear_eq_lem_11546 g r hc
  refine ⟨c, fun G _ ρ π 𝒯 R N D r1 r2 matrix_linear_le_lem_238 a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.ideal_exists_lem_30 D hα
  obtain ⟨δ, d1, -, -, core_arithmetic_le_lem_3474⟩ := F.matrixDef_316 hα
  have c := F.matrix_linear_eq_lem_13846 (𝔲 := ⊥) (F.core_arithmetic_eq_lem_19562 (D.mem a ha)).1 d1
  rw [core_arithmetic_le_lem_3474 a (D.mem a ha)] at c
  have e : ∀ x : IsMultiplicativeSpectrumPoint (g + r), combinatoricsGraphDef_32 (x.1 - 1) = complexAnalyticDef_30 ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have core_arithmetic_ne_zero_lem_632 : MatrixLinearSpanNs2 0 (complexAnalyticDef_30 ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, matrix_linear_eq_lem_12212 (D.prop_fld_1120 true R).1]; simp⟩
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := e0 G _ π' _ R N D' (by
      rw [core_arithmetic_le_lem_3408, ← matrix_linear_eq_zero_lem_644, ← core_arithmetic_eq_lem_13320, ← e, ← ComplexAnalyticNs108.G.matrix_eq_lem_772, r1, show combinatoricsGraphDef_32 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        matrix_linear_eq_zero_lem_1720]) (by rw [core_arithmetic_le_lem_3408, ← matrix_linear_eq_zero_lem_644]; exact core_arithmetic_eq_lem_24092 _ _ core_arithmetic_ne_zero_lem_632.1) (fun h => matrix_linear_le_lem_238 (by
      obtain ⟨α₀, e0⟩ := F.matrix_linear_eq_lem_8954 (hα true)
      rw [core_arithmetic_le_lem_3408, ← matrix_linear_eq_zero_lem_644, matrix_linear_eq_lem_2514 core_arithmetic_ne_zero_lem_632 (hα true) e0] at h
      have := congrArg (complexAnalyticDef_136 ℚ α₀⁻¹) h
      rw [core_arithmetic_eq_lem_5390, matrix_linear_eq_zero_lem_1720, ← e] at this
      rw [← sub_eq_zero, ← inj_eq_lem_324 (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.mvpoly_poly_eq_lem_4 d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (OptimalSubvarieties.ConvexMeasureNs1540 _) (core_arithmetic_le_lem_3474 P (D.mem P hP))).mp (((F.mvpoly_poly_eq_lem_4 d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [core_arithmetic_le_lem_3408, ← matrix_linear_eq_zero_lem_644]
      refine (matrix_linear_iff_lem_1280 (F.matrix_linear_eq_lem_13846 (D.mem s hs true) (hα true)) _).1 (F.matrix_linear_mem_lem_2378 (D.mem s hs true) submodule_abs_mem_lem_10
        (polynomial_rings_ne_zero_lem_164.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← matrix_linear_eq_zero_lem_644]; exact core_arithmetic_ne_zero_lem_632.MatrixLinearNs2008 (D.prop_fld_1120 true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, polynomial_rings_not_lem_24⟩

end OptimalSubvarieties.MatrixLinearNs1842.G
