import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticNs3030
import Proofs.AbelianHeights.CoreArithmeticNs2522SubmoduleMem432Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2522WittSubspaceNs712Part2
import Proofs.WittSubspace.WittSubspaceNs1178SuppSumMemPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixAbs4

namespace CoreArithmeticNs2522

open MvPolynomial Height MatrixLinearNs122 WittSubspaceNs1178 Module NumberField

section
variable {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {A M ι σ : Type} [Fintype ι] [Fintype σ]
    [DecidableEq σ] {p : A → ι → ℂ} {t : M → A}
  {x : M → ι → K} {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem witt_subspace_eq_lem_2138 (common : MvpolyPolyDerivStruct18 p) {κ : Type} (φ : κ → ι) :
    MvpolyPolyDerivStruct18 fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
private theorem witt_subspace_prop_of_mvpoly_poly_lem_334 [Finite ι] [Nonempty σ] (common : MvpolyPolyDerivStruct18 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a,
      eval (p a ∘ φ) Q = 0)
    (core_arithmetic_prop_of_matrix_lem_110 : ∀ m, PolynomialRingsRepresentsNs i (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a,
      eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → K, (∀ a, eval (p a) (map i (mvpolyPolyDef_636 f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map i (pderiv b (mvpolyPolyDef_636 f b v))) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D *
        ((Fintype.card σ + 1) ^ D * finrank ℚ K + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, CoreArithmeticNs3418, hQ, core_arithmetic_eq_lem_15176⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ :=
    mvpoly_poly_deriv_exists_lem_16 (witt_subspace_eq_lem_2138 common φ) (Classical.arbitrary σ) free _ Q CoreArithmeticNs3418
    hQ core_arithmetic_eq_lem_15176
  obtain ⟨v, v1, v2, v3, matrix_linear_le_lem_1238⟩ := witt_subspace_prop_of_mvpoly_poly_lem_250 i (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (core_arithmetic_prop_of_matrix_lem_110 m).imp fun c hc =>
      ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [mvpolyPolyDef_636, φ] using dense (mvpolyPolyDef_636 f b ρ) (sum_eq_lem_1462 b ρ)
        (fun m => by simpa [mvpolyPolyDef_636, φ] using hρ m) a) hR hw hs
  have e : map i (mvpolyPolyDef_636 f b v) = rename φ (∑ m, C (i (v m)) * ∏ j, X (m j)) := by
    simp only [mvpolyPolyDef_636, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using matrix_linear_le_lem_1238⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, deriv_eq_of_mvpoly_poly_lem_126 hb]
    exact v2

private theorem artin_galois_prop_of_mvpoly_poly_lem_424 (common : MvpolyPolyDerivStruct18 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (core_arithmetic_prop_of_matrix_lem_110 : ∀ m, PolynomialRingsRepresentsNs i (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι K} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map i (E b)) ≠ 0) (r : ℕ) :
    WittSubspaceNs1178.ConvexMeasureNs58 r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ K) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
      (∀ u ∈ (· ∘ f) '' {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0}, eval u Q = 0) →
        Q = 0 := by
    intro Q j hj hQ hz
    by_contra CoreArithmeticNs3418
    let s : Finset ι := Finset.univ.filter (· ∉ Set.range f)
    have hG : (rename f Q * ∏ b ∈ s, E b).IsHomogeneous (j + ∑ _b ∈ s, D) :=
      hQ.rename_isHomogeneous.mul (IsHomogeneous.prod _ _ _ fun b _ => hE b)
    have hle : j + ∑ _b ∈ s, D ≤ k + Fintype.card ι * D := by
      rw [Finset.sum_const, smul_eq_mul]
      exact add_le_add hj (Nat.mul_le_mul_right D (Finset.card_le_univ s))
    have h1 := dense _ hle _ (hG.map i) fun m => ((core_arithmetic_prop_of_matrix_lem_110 m).artin_galois_eq_zero_of_mvpoly_poly_lem_94 hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map i (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => CoreArithmeticNs3418 ?_⟩
          refine map_injective _ i.injective ((free _ j (hQ.map _) fun a =>
            ?_).trans (map_zero _).symm)
          rw [← eval_rename, ← map_rename]
          exact hq a
        · exact ⟨⟨D, (hE b).map _⟩, h0 b (Finset.mem_filter.1 b.2).2⟩
    have h2 := h1 a
    rw [map_mul, map_mul, map_prod, map_prod] at h2
    exact mul_ne_zero (ha none) (Finset.prod_ne_zero_iff.2 fun b hb => ha (some ⟨b, hb⟩)) h2
  by_contra! coeff_ne_zero_of_val_lem
  choose! w hw using fun H hH => (h H hH).2
  refine Finset.prod_ne_zero_iff.2 (fun H hH => (h H hH).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine WittSubspaceNs94.witt_subspace_eq_zero_of_mvpoly_poly_lem_12 (T := Set.univ) (fun Q j hj hQ hz u _ => by
    rw [key Q j hj hQ hz, map_zero])
    ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd _ _).trans hS) (fun u hu =>
      ?_)
    (fun j l => y (j, l)) fun _ => trivial
  choose y' hy' hu using hu
  obtain ⟨H, hH, hz⟩ := coeff_ne_zero_of_val_lem y' hy'
  rw [map_prod]
  refine Finset.prod_eq_zero hH ?_
  simpa only [← hu, Function.comp_apply] using hz

end

theorem witt_subspace_prop_of_mvpoly_poly_lem_42 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : WittSubspaceNs424.PolynomialRingsNs780 e C) {K : Type}
    [Field K] [NumberField K]
    (i : K →+* ℂ) {A M ι : Type} [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : MvpolyPolyDerivStruct18 p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, IsSubmoduleMatrixDetExistsPred2 (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M →
        A} {x : M → ι → K}
    (core_arithmetic_prop_of_matrix_lem_110 : ∀ m, PolynomialRingsRepresentsNs i (x m) (p (t m)))
    (dense : ∀ j ≤ coreArithmeticDef_2918 e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m,
        logHeight (x m) ≤ μ)
    (abelian_heights_eq_lem_3072 : ∀ m π, PolynomialRingsRepresentsNs i π (IsSubmoduleMatrixDetExistsPred2 (T (t m))) → η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ coreArithmeticDef_2118 n * (μ + finrank ℚ K) +
      (∑ m ∈ Finset.range (coreArithmeticDef_2918 e n r),
        C m (finrank ℚ K) : ℕ) * (1 + Real.log |(discr K : ℝ)|) := by
  classical
  obtain ⟨f, free⟩ := mvpoly_poly_eq_zero_lem_158 T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ h_step_hyp_18308 matrix_linear_eq_zero_lem_828 h_eq_hyp_936 h_le_hyp_5524 using witt_subspace_prop_of_mvpoly_poly_lem_334 common free dependent core_arithmetic_prop_of_matrix_lem_110
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun l j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ l).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have deriv_coeff_nat_deg_le_lem_6 : (g + 2) ^ D ≤ (n + 2) ^ n :=
    (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) hD)
  have IsConvexMeasureExistsPred82 : Fintype.card (ι × (Fin D → Option (Option (Fin g)))) ≤ n * (n + 2) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul hι deriv_coeff_nat_deg_le_lem_6
  have h_eq_hyp_7306 := Nat.mul_le_mul_left r hι
  have key := log_height_card_le_of_inj_lem (n := n * (n + 2) ^ n + r * n + r + n + 1) (r := r) (R := mvpolyPolyDef_1390 D f)
    (z := fun s : _ × _ => ρ s.1 s.2) (η := η) h inj (by omega) (by
      omega) (fun b _ => weighted_homog_sum_eq_lem (by omega) b) μ₀
    (fun y hy => ?_) (artin_galois_prop_of_mvpoly_poly_lem_424 (D := D - 1) common free core_arithmetic_prop_of_matrix_lem_110
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (sum_eq_lem_1462 b (ρ b)).pderiv) matrix_linear_eq_zero_lem_828 r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + finrank ℚ K) := by
      refine ((MatrixLinearNs122.log_height_sum_le_lem_32 ρ h_eq_hyp_936).trans (Finset.sum_le_sum fun b _ =>
        h_le_hyp_5524 b)).trans ?_
      have h1 : ((Fintype.card (Option (Fin g)) : ℝ) + 1) ^ D ≤ (n + 2) ^ n := by
        rw [Fintype.card_option, Fintype.card_fin]
        exact_mod_cast deriv_coeff_nat_deg_le_lem_6
      have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
      have h3 : (Fintype.card ι : ℝ) ≤ n := Nat.cast_le.2 hι
      have h4 : (0 : ℝ) ≤ (n + 2) ^ n := by positivity
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      nlinarith [mul_nonneg h4 μ₀, mul_le_mul_of_nonneg_right h2 μ₀, n.cast_nonneg (α := ℝ)]
    have h5 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 IsConvexMeasureExistsPred82) 1) hz (logHeight_nonneg _)
      (by positivity)
    rw [coreArithmeticDef_2918, coreArithmeticDef_2118]
    push_cast at key h5 ⊢
    linarith
  · obtain ⟨m, rfl, hs⟩ := hy
    simp only [witt_subspace_eq_lem_2758]
    have h1 (b) (hb : b ∉ Set.range f) :
        eval (x m) (mvpolyPolyDef_636 f b (ρ b)) = 0 ∧ eval (x m) (pderiv b (mvpolyPolyDef_636 f b (ρ b))) ≠ 0 :=
      ⟨((core_arithmetic_prop_of_matrix_lem_110 m).artin_galois_eq_zero_of_mvpoly_poly_lem_94 (sum_eq_lem_1462 b (ρ b))).1 (h_step_hyp_18308 b _), hs b hb⟩
    refine ⟨witt_subspace_eq_of_deriv_lem h1, low m, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add_one]
    refine abelian_heights_eq_lem_3072 m _ ?_
    obtain ⟨κ, hκ, hp⟩ := core_arithmetic_prop_of_matrix_lem_110 m
    have h2 := det_eq_of_matrix_deriv_lem i hκ h1 core_arithmetic_eq_lem_15176 (T (t m)) fun b _ j => by
      rw [← hp, ← witt_subspace_eq_lem_32]
      exact kernel D _ ((sum_eq_lem_1462 b (ρ b)).map _) (h_step_hyp_18308 b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end CoreArithmeticNs2522

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module

open Polynomial IntermediateField in
private theorem galois_finrank_exists_lem_6 (F : artinGaloisDef_1604) [NumberField F] :
    ∃ (L : artinGaloisDef_1604) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧
      finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ artinGaloisDef_782)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet artinGaloisDef_782))
    (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ artinGaloisDef_782)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet artinGaloisDef_782), {}, .of_separable_splitting_field sep, ?_,
    ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2
      (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _
      (Polynomial.Gal.galActionHom_injective _ artinGaloisDef_782)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : artinGaloisDef_1604} [NumberField K] {A : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {g k N : ℕ}
    {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846 A e}

theorem artin_galois_eq_of_galois_finrank_lem (t : AbelianHeightsNs338.SchemesCurvesNs586 A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l,
    j (k • wittSubspaceDef_170 l) = 0) (N₀ : N ≠ 0) (h_dvd_hyp_98 : 8 ∣ N) :
    ∃ (L : artinGaloisDef_1604) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a',
        IsMatrixExistsPred50 a →
        AbelianHeightsNs338.schemesCurvesDef_560 A hσ (j a) = j a' → ∃ t : ℂ,
          σ ∘ core_arithmetic_nonempty_lem N Ω ((N : ℝ) • a) = t • core_arithmetic_nonempty_lem N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨_, _, X, π, abs_lt_lem_418, rfl, hπ⟩ := AbelianHeightsNs338.schemes_curves_exists_of_matrix_lem t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := schemes_curves_finite_lem_40 matrix_eq_lem_1900 A T₀
  obtain ⟨L₁, _, le₁, logDef_28, h_step_hyp_52016⟩ := ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem
    (DistribMulAction.toAddMonoidEnd (primeDef_158 K) (SchemesCurvesStruct92 A))
      fin (matrix_eq_lem_1900 _ A _ T₀).2.le (schemes_curves_mem_lem_170 fin)
  obtain ⟨L₂, _, le₂, root, logDef_44, -⟩ :=
    ArtinGaloisNs2628.artin_galois_mem_of_finrank_lem (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← matrix_exists_lem_98,
      core_arithmetic_eq_lem_5658 (t      := 0) 1 (by push_cast; ring), matrix_linear_ne_zero_lem_794]))
  obtain ⟨L, _, _, h_step_hyp_32924, h_step_hyp_62380⟩ := galois_finrank_exists_lem_6 L₂
  rw [t.dim] at logDef_28
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans h_step_hyp_32924), h_step_hyp_62380.trans (Nat.factorial_le
    (logDef_44.trans (Nat.mul_le_mul_right _ logDef_28))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_2418 e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (h_step_hyp_32924 m)))
  have inj := inj_prop_lem_244 A (i := algebraMap K artinGaloisDef_782) e rfl
  have act (Q : SchemesCurvesStruct92 A) :
    AbelianHeightsNs338.schemesCurvesDef_560 A hσ (SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl Q) = SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl (γ • Q) :=
    (AbelianHeightsNs338.schemes_curves_eq_lem_1816 rfl _ _ (artin_galois_eq_lem_9052 hσ) Q).trans
      (AbelianHeightsNs338.schemes_curves_eq_lem_1816 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : SchemesCurvesStruct92 A) (h : n • Q = 0) : γ • Q = Q :=
    (h_step_hyp_52016 γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ submoduleMatrixPrimeDef _) : π (k • a) = 0 :=
    inj ((schemes_curves_iff_lem_120.1 (schemes_curves_iff_lem_100.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, finrankDef_12, law⟩ := (abs_lt_lem_418.artin_galois_eq_lem_5934 k₀ zero).artin_galois_exists_lem_450
  obtain ⟨a, rfl⟩ := complex_analytic_exists_lem_112 r
  obtain ⟨n, n₀, q⟩ := complex_analytic_ne_zero_lem_14 a
  obtain ⟨U, ⟨-, u₁⟩, tensorLiouvilleDef_56⟩ :=
    law γ (abs_lt_lem_418.artin_galois_eq_lem_5018 k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((h_dvd_hyp_98.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace tensorLiouvilleDef_56 : ∀ a, (4 * N ^ 2 * n) • a ∈ submoduleMatrixPrimeDef _ → γ • π a = π (U a) :=
    fun a h => tensorLiouvilleDef_56 a h ()
  have matrixDef_210 := X.IsIntegralExistsPred.matrixDef_210 2 le_rfl
  have up {m n : ℕ} {a : WittSubspaceStruct296 (Fin g)} (d : m ∣ n) (h : m • a ∈ submoduleMatrixPrimeDef _) :
    n • a ∈ submoduleMatrixPrimeDef _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ submoduleMatrixPrimeDef _) : U a - a ∈ submoduleMatrixPrimeDef _ :=
    abs_lt_lem_418.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← tensorLiouvilleDef_56 a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (combinatorics_graph_ne_zero_lem_124 finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) :
    combinatoricsGraphDef_348 m X.Ω (wittSubspaceDef_998 a) b = c * e (wittSubspaceDef_944 m ε θ a b) := by
    rw [← witt_subspace_eq_lem_1398, wittSubspaceDef_944, wittSubspaceDef_944, map_mul, finrankDef_12.ex, finrankDef_12.mvpolyPolyDef_720,
      mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) :
    σ (combinatoricsGraphDef_348 N X.Ω (wittSubspaceDef_998 a) b) = σ c / c * combinatoricsGraphDef_348 N X.Ω
    (wittSubspaceDef_998 (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ :=
      matrix_linear_exists_lem_262 matrixDef_210 N₀ (fun x h => one x (up ⟨2, by
        ring⟩ h)) (matrix_linear_mem_lem_1900 N₀ b)
    have artin_galois_exists_lem_488 := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (matrix_linear_mem_lem_1900 N₀ b)
    have matrix_linear_prop_lem_860 : (4 * N ^ 2 * n) • N • a ∈ submoduleMatrixPrimeDef _ := by rw [smul_comm]; exact nsmul_mem q N
    have combinatorics_graph_eq_lem_5482 := (schemes_curves_eq_lem_1198 s one_ne_zero).convex_measure_exists_lem_240 (N • U a + wittSubspaceDef_624 b) y y₁
    beta_reduce at combinatorics_graph_eq_lem_5482
    rw [finrankDef_12.mvpolyPolyDef_720, finrankDef_12.mvpolyPolyDef_720, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at combinatorics_graph_eq_lem_5482
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀,
      wittSubspaceDef_944, wittSubspaceDef_944, map_mul γ.1,
      (u₁ _ artin_galois_exists_lem_488).2 _ matrix_linear_prop_lem_860, (u₁ _ (by rw [smul_add]; exact add_mem matrix_linear_prop_lem_860 artin_galois_exists_lem_488)).1, map_add, map_nsmul, y₂,
        ← add_assoc, combinatorics_graph_eq_lem_5482,
      ← mul_assoc, ← matrixDef_210.add, ← mul_one (ε (wittSubspaceDef_194 (wittSubspaceDef_624 b) _)), ← y₃,
        ← matrixDef_210.add]
    congr 4
    simp only [wittSubspaceDef_194, Prod.fst_add, Prod.snd_add, add_dotProduct,
      dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := schemes_curves_iff_lem_120.1 (t.ker.1 (show j (wittSubspaceDef_998 (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, tensorLiouvilleDef_56 a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.complex_analytic_eq_lem_894 (even_iff_two_dvd.2 (.trans (by
    decide) h_dvd_hyp_98))] at key
  refine ⟨σ c / c * wittSubspaceDef_304 (N ^ 2 * wittSubspaceDef_82 a' (wittSubspaceDef_170 l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, witt_subspace_eq_lem_3402 s, witt_subspace_eq_lem_3402 s,
    smul_eq_mul, mul_assoc]
  exact key b

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : CombinatoricsGraphNs30 g k C Γ)

theorem CombinatoricsGraphNs30.artin_galois_eq_lem_7086 {n : ℕ} (n₀ : n ≠ 0) :
    ∃ Y : CombinatoricsGraphNs30 g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : MatrixStruct42 (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : MatrixStruct42 (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.absDef_314,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl,
      fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by
      rw [core_arithmetic_eq_zero_lem_986, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • wittSubspaceDef_170 l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, artin_galois_prop_lem_1672, period, law⟩ := X.conjugate σ
    refine ⟨F, artin_galois_prop_lem_1672, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q =>
      (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans
      (congrArg X.map (U.map_smul _ _))

theorem CombinatoricsGraphNs30.artin_galois_eq_zero_lem_510 {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (matrixDef_640 X.Ω a)) :
    (∀ z, u z = 0 → z ∈ matrixMatrixDef_12 X.Ω) ∧ ∀ z ∈ matrixMatrixDef_12 X.Ω, k • u z = 0 := by
  have schemes_curves_exists_of_inj_lem (m : ConvexMeasureNs60 g → ℤ) :
      matrixDef_640 X.Ω (wittSubspaceDef_170 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, matrixDef_640]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (schemes_curves_exists_of_inj_lem (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (schemes_curves_exists_of_inj_lem m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem CombinatoricsGraphNs30.abs_exists_lem_414 (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.matrix_linear_prop_lem_16 b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : wittSubspaceDef_304 (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← matrix_exists_lem_98, core_arithmetic_eq_lem_5658 (t := 0) 1 (by push_cast; field_simp; ring),
      matrix_linear_ne_zero_lem_794]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * matrixMatrixDef_44 M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.artin_galois_exists_lem_120 M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨wittSubspaceDef_304 (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast,
    ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : artinGaloisDef_1604} [NumberField K] {A : SchemesCurvesStruct128 K} {e : artinGaloisDef_782 →+* ℂ}
    {F : SchemesCurvesNs684 A e g}
  {X : CombinatoricsGraphNs30 g k (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K artinGaloisDef_782))) (schemesCurvesDef_498 (e '' K))}

omit [NumberField K] in
private theorem SchemesCurvesNs684.AbelianHeightsNs8.artin_galois_eq_zero_lem_564 (c : F.AbelianHeightsNs8 X) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ S : Finset artinGaloisDef_782,
    ∀ σ : schemesCurvesDef_498 (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 →
      X.action σ y = y := by
  obtain ⟨S, hS⟩ :=
    schemes_curves_mem_lem_170 (s := {P | N • P = 0})
    (schemes_curves_finite_lem_40 matrix_eq_lem_1900 (AbelianHeightsNs338.matrixDef_248 A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.convex_measure_le_lem_3732 N₀ hy
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_7928 e σ.1
  let s : primeDef_36 K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.abelian_heights_eq_lem_2238 (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem SchemesCurvesNs684.AbelianHeightsNs8.artin_galois_exists_lem_452 (c : F.AbelianHeightsNs8 X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.CombinatoricsGraphNs2 M B ω ∧ ∀ b, X.MatrixLinearNs2268 M B (κ • X.matrix_linear_prop_lem_16 b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
        σ (κ * X.matrix_linear_prop_lem_16 b x) = κ * X.matrix_linear_prop_lem_16 b x := by
  obtain ⟨S, hS⟩ := c.artin_galois_eq_zero_lem_564 (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.artin_galois_eq_zero_lem_510 (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ :=
    AbelianHeightsNs338.schemes_curves_prop_of_matrix_lem_4 (A := AbelianHeightsNs338.matrixDef_248 A) (u := F.exp) F.dim_eq
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩ X.absDef_314 hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have finrankDef_12 := eq ▸ Y.finrankDef_12
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (abelian_heights_ne_zero_of_matrix_lem_6 X.absDef_314 even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.artin_galois_prop_lem_704 M₀ d finrankDef_12 n₀ b (x := x) m₀
  have fin := X.abs_exists_lem_414 M₀ d (matrixMatrixDef_44 M X.Ω b₀)⁻¹
  generalize hW :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = (matrixMatrixDef_44 M X.Ω b₀)⁻¹ * X.matrix_linear_prop_lem_16 b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (matrixMatrixDef_44 M X.Ω b₀)⁻¹ * X.matrix_linear_prop_lem_16 b x ∈ W :=
    hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ :=
    artin_galois_eq_of_discr_finrank_lem (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ :=
    ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image
    logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (matrixMatrixDef_44 M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by
    omega)),
    (Set.encard_le_encard (by
      rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b =>
      ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl,
    ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Nat.one_le_cast.2 finrank_pos)))⟩

end CoreArithmeticNs2522

end
