import Proofs.ArtinGalois.CoreArithmeticNs2522LogHeightFinrank
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart13
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEq
import Proofs.AbelianHeights.GoodReductionNormInfPlace
import Proofs.AbelianHeights.CoreArithmeticNs2522Computable24
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExists
import Proofs.WittSubspace.LinearRecurrenceNs142FinPlaceNorm

namespace CoreArithmeticNs2522

open ArtinGaloisNs2628 ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 NumberField Height

theorem artin_galois_eq_of_discr_finrank_lem {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ} (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, ArtinGaloisNs2078 (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := LinearRecurrenceNs142.ArtinGaloisNs1524.artin_galois_mem_of_mvpoly_poly_lem hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl, (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((Arithmetic2.GoodReduction.abelian_heights_le_of_norm_lem_6 int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_, fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem artin_galois_eq_lem_7928 (e : AlgebraicNumbers →+* ℂ) (σ : RingAut ℂ) : ∃ γ : RingAut AlgebraicNumbers, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ AlgebraicNumbers := IsAlgClosure.normal ℚ AlgebraicNumbers
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal AlgebraicNumbers).toRingEquiv, τ.restrictNormal_commutes AlgebraicNumbers⟩

variable {K : AlgClosureLoc10} {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k N M : ℕ}

theorem SchemesCurvesNs684.convex_measure_le_lem_3732 (F : SchemesCurvesNs684 A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 A, N • P = 0 ∧ SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.val_fld_6328.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_, (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.prop_fld_370 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : ConvexMeasureNs60 g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem SchemesCurvesNs684.artin_galois_prop_of_discr_finrank_lem_2 [NumberField K] (F : SchemesCurvesNs684 A e g) {X : CombinatoricsGraphNs30 g k _ _}
    (c : F.AbelianHeightsNs8 X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : SchemesCurvesGaloisNs4.ArtinGaloisNs2550 K) (E : SchemesCurvesGaloisNs4.CoreArithmeticNs40 w), n < E.p → SchemesCurvesGaloisNs4.ArtinGaloisNs3078 A w) :
    ∃ (L : AlgClosureLoc10) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (towerConst D * (n * n.factorial + n + 1)) ∧ ∀ σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 (IsNormLePred22 A) N₀
  obtain ⟨L, _, -, deg, fix⟩ := artin_galois_iff_of_finrank_ncard_lem (DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 (IsNormLePred22 A))) fin
    ((PolynomialRingsNs410.sumDef_10 _ (IsNormLePred22 A) _ N₀).2.le.trans (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (PolynomialRingsNs606.core_arithmetic_mem_lem_1274 fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
  refine ⟨L, ‹_›, deg, core_arithmetic_le_of_log_abs_lem_4 hK size (ideal_norm_ideal_le_of_finrank_lem_2 deg S fun w hw hf γ i => (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.convex_measure_le_lem_3732 N₀ hy
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_7928 e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K) • P = P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine SchemesCurvesGaloisNs4.ArtinGaloisNs1088.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (SchemesCurvesGaloisNs4.specMap e) P.artinGaloisDef_16) =
    CategoryTheory.CategoryStruct.comp (SchemesCurvesGaloisNs4.specMap e)
      (CategoryTheory.CategoryStruct.comp (SchemesCurvesGaloisNs4.specMap (γ : AlgebraicNumbers →+* AlgebraicNumbers)) P.artinGaloisDef_16)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : AlgebraicNumbers →+* AlgebraicNumbers) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem CombinatoricsGraphNs30.artin_galois_exists_lem_120 {C : Type} [AddCommGroup C] {Γ} (X : CombinatoricsGraphNs30 g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.matrix_linear_prop_lem_16 b x = 0 ∨ ∃ (n : ℤ) (r : MatrixLinearNs1568 (Fin g) M), X.matrix_linear_prop_lem_16 b x = ex (1 / M ^ 2) ^ n * matrixMatrixDef_44 M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = core_arithmetic_eq_lem_118 M l := by
    rw [core_arithmetic_eq_lem_118, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold CombinatoricsGraphNs30.matrix_linear_prop_lem_16
  split_ifs
  · exact .inr (witt_subspace_ne_zero_lem_248 X.absDef_314 _ b ▸ abelian_heights_exists_of_matrix_lem X.absDef_314 M₀ d l b)
  · exact .inl rfl

theorem CombinatoricsGraphNs30.log_height_exists_lem_8 {C : Type} [AddCommGroup C] {Γ} (X : CombinatoricsGraphNs30 g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (matrixMatrixDef_44 M X.Ω b₀)⁻¹ * X.matrix_linear_prop_lem_16 a x = z.i y ∧ logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  rw [eq] at hκ
  rcases X.artin_galois_exists_lem_120 M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← matrix_exists_lem_124,
      PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) 1 (by push_cast; field_simp; ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ inf_place_fld_8, mul_left_comm, inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (matrix_le_lem_192 _ _ _)

theorem CombinatoricsGraphNs30.artin_galois_prop_lem_704 {C : Type} [AddCommGroup C] {Γ} (X : CombinatoricsGraphNs30 g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {c ε θ} (finrankDef_12 : MatrixLinearNs1644 e X.Ω c ε θ) {b₀} (n₀ : matrixMatrixDef_44 M X.Ω b₀ ≠ 0) (a) {m : ℕ} (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((matrixMatrixDef_44 M X.Ω b₀)⁻¹ • X.matrix_linear_prop_lem_16 a) x) := by
  have alg (y : AlgebraicNumbers) : IsAlgebraic ℚ (e y) := ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have mvpolyPolyDef_720 (j : ℕ) (r : MatrixLinearNs1568 (Fin g) j) : matrixMatrixDef_44 j X.Ω r = c * e (θ (polynomialRingsDef_1072 r)) :=
    .trans (congrArg (CoreArithmeticNs1748 X.Ω) (by ext <;> simp [IsConvexMeasureExistsPred2, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072])) (finrankDef_12.mvpolyPolyDef_720 (polynomialRingsDef_1072 r))
  have root (j : ℕ) : ex (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) := ((finrankDef_12.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.artin_galois_exists_lem_120 (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [mvpolyPolyDef_720] at n₀
  rw [v, mvpolyPolyDef_720 M, mvpolyPolyDef_720 (M * m), root, mul_left_comm, inv_mul_eq_div, mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

theorem artin_galois_eq_of_computable_lem_18 {β : ℕ → ℕ} (hβ : Computable β) (h : IsComputableExistsPred202 β) : IsComputableExistsPred204 β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := log_height_finrank_matrix_ne_zero_lem
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * β n)).factorial * β n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (towerConst D * (n * n.factorial + n + 1)) + (IsFinrankNeZeroPred (β n + t) + 3 ^
        (towerConst (IsFinrankNeZeroPred (β n + t)) * (n * n.factorial + n + 1))) + (H n t + (β n + β n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * β x.1)).factorial * β x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable IsFinrankNeZeroPred := by
      unfold IsFinrankNeZeroPred
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (towerConst x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := computable_eq_lem_782
      generalize towerConst = τ at this ⊢
      fun_prop
    exact ⟨_, LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (LinearRecurrenceNatNs8.add (hβ.comp .fst) .snd)))))
      (LinearRecurrenceNatNs8.add hH (by fun_prop : Computable fun x : ℕ × ℕ => β x.1 + β x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb hg hK good k M X M₀ CoreArithmeticNs1920 d c => ?_⟩
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
  obtain ⟨L', _, deg_tot_deg_le_lem_6, h_step_hyp_8020, fix⟩ := F.artin_galois_prop_of_discr_finrank_lem_2 c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans CoreArithmeticNs1920
  have h_dvd_hyp_98 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have schemes_curves_exists_of_inj_lem (m : ConvexMeasureNs60 (SchemesCurvesGaloisNs4.dim A) → ℤ) :
      convex_measure_exists_lem_240 X.Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, CoreArithmeticNs1168.K.convex_measure_exists_lem_240]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : ConvexMeasureNs60 (SchemesCurvesGaloisNs4.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (schemes_curves_exists_of_inj_lem (Sum.elim l.1 l.2))⟩
  have exp (m : ConvexMeasureNs60 (SchemesCurvesGaloisNs4.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← schemes_curves_exists_of_inj_lem, ← map, ← map_nsmul, X.exponent]
  have low := h n t K A _ _ _ _ hb hg hK good F.val_fld_6328 X.Ω ⟨X.absDef_314, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨e', ε, _, _, Y, ρ, abs_lt_lem_418, eq', -, r⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := F.exp) rfl
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩ X.absDef_314 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, matrix_linear_eq_lem_10600⟩ := core_arithmetic_prop_of_finrank_matrix_lem (n := β n + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left CoreArithmeticNs1920) h_dvd_hyp_98 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (abs_lt_lem_418.subsetEqualIndicator X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => abs_lt_lem_418.mvpoly_poly_le_of_submodule_lem X.ne_zero r
  replace matrix_linear_eq_lem_10600 := core_arithmetic_le_of_log_abs_lem_4 hK size matrix_linear_eq_lem_10600
  replace eq := eq.trans eq'
  have finrankDef_12 := eq' ▸ Y.finrankDef_12
  generalize 3 ^ (towerConst D * _) = x₁, 3 ^ (towerConst _ * _) = x₂, IsFinrankNeZeroPred _ = x₃ at b deg matrix_linear_eq_lem_10600 h_step_hyp_8020
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.absDef_314 (eq ▸ low.mono (by omega)) (combinatorics_graph_eq_of_matrix_lem_60 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := artin_galois_eq_of_discr_finrank_lem z.i hL (matrix_linear_eq_lem_10600.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := artin_galois_eq_of_discr_finrank_lem (B := B) (e.comp (algebraMap L' AlgebraicNumbers)) (deg_tot_deg_le_lem_6.trans (by omega))
    (h_step_hyp_8020.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := matrix_linear_eq_of_ncard_lem o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (abelian_heights_ne_zero_of_matrix_lem_6 X.absDef_314 (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) M₀)
  have val := fun a x => X.log_height_exists_lem_8 M₀ d z eq b₀ a (x := x)
  refine ⟨(matrixMatrixDef_44 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((prod_eq_lem_232 s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.artin_galois_prop_lem_704 M₀ d finrankDef_12 n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end CoreArithmeticNs2522
