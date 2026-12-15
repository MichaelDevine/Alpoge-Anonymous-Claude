import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.PolynomialRings.ProjectiveVarietiesSuppCoeffEq
import Proofs.MatrixLinear.MatrixLinearNs648Ext
import Proofs.MatrixLinear.MatrixLinearNs1314Le4
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties
open PolynomialRingsNs2340 MatrixLinearNs1314

theorem MatrixLinearNs1314.matrix_linear_prop_of_matrix_lem (o : CoreArithmeticNs14) {N n d a b : ℕ} {A K J : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Fintype J]
    (G : J → CombinatoricsGraphNs8 N A) (fa : IsMatrixLinearExistsPred82 n d a b (complexAnalyticDef_134 (algebraMap A K) G)) (sp : CoreArithmeticNs2844 (gen (complexAnalyticDef_134 (algebraMap A K) G))) : ∃ w ≠ (0 : A),
      ∀ (L : Type) [Field L] (φ : A →+* L) (O : ValuationSubring L) (z : L), φ w ≠ 0 → (∀ c, φ c ∈ O) → z ∈ O →
        MatrixLinearExpansionNs n a b O (φ w * z) (IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G))) := by
  have inj := IsFractionRing.injective A K
  have hG : ∀ j, (G j).IsHomogeneous d := fun j => IsHomogeneous.of_map inj (fa.1 j)
  have matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ (B C : Type) [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C), complexAnalyticDef_134 g (complexAnalyticDef_134 f G) = complexAnalyticDef_134 (g.comp f) G :=
    fun B C _ _ f g => funext fun j => map_map f g (G j)
  have on : ∀ (L k : Type) [Field L] [Field k] (φ : A →+* L) (χ : L →+* k) (x : Fin N → k),
      ArtinGaloisNs2186 (gen (complexAnalyticDef_134 φ G)) χ x ↔ x ≠ 0 ∧ ∀ j, eval₂ (χ.comp φ) x (G j) = 0 := fun L k _ _ φ χ x =>
    ((o.gen N L J (complexAnalyticDef_134 φ G)).1 k χ x).1.trans (and_congr_right' (forall_congr' fun j => (eval₂_map φ x χ (G j)).congr_left))
  obtain ⟨T, f, t⟩ := o.val_fld_5356 N n d a b K J _ fa
  obtain ⟨u, u0, A', _, j, e, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := core_arithmetic_eq_lem_236 A T f
  have coreArithmeticDef_1900 : e.comp j = algebraMap A K := RingHom.ext matrix_linear_eq_lem_9940
  obtain ⟨-, -, complexAnalyticDef_42, γ, can⟩ := t A' e (complexAnalyticDef_134 j G) e1 e2 (by rw [matrix_det_ne_zero_of_lin_indep_lem_4, coreArithmeticDef_1900])
  obtain ⟨v, v0, γ₀, hγ⟩ := den e1 matrix_linear_eq_lem_9940 fun q : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ q.1 q.2
  have matrix_eq_lem_2552 : Function.Injective j := fun x y h => inj (by rw [← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_9940, h])
  have ho : ∀ q, (γ₀ q).IsHomogeneous (complexAnalyticDef_42 + a * (n + 1) + b) := fun q => IsHomogeneous.of_map matrix_eq_lem_2552 (by
    rw [hγ]
    exact (can.1 _ _).C_mul _)
  have cn : ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → φ v ≠ 0 → WittSubspaceNs614 n a b complexAnalyticDef_42 (gen (complexAnalyticDef_134 φ G)) fun l S => map φ (γ₀ (l, S)) := by
    intro L _ φ hu core_arithmetic_eq_lem_15176
    obtain ⟨ψ, hψ⟩ := matrix_linear_eq_lem_662 L φ hu.isUnit
    obtain rfl : φ = ψ.comp j := RingHom.ext fun c => (hψ c).symm
    have c1 := ((o.sat N A' (gen (complexAnalyticDef_134 j G))).2.2.2.2.2.2 L ψ).2.2.1 n a b complexAnalyticDef_42 γ can
    rw [← ((o.gen N A' J (complexAnalyticDef_134 j G)).2.2.2 L ψ).1, matrix_det_ne_zero_of_lin_indep_lem_4] at c1
    refine ⟨fun l S => (ho _).map _, fun k _ χ x x0 hx => ?_⟩
    obtain ⟨w, c, li, s, c0, hc⟩ := c1.2 k χ x x0 hx
    refine ⟨w, χ (ψ (j v)) * c, li, s, mul_ne_zero ((map_ne_zero χ).2 core_arithmetic_eq_lem_15176) c0, fun l S => ?_⟩
    have h : eval₂ χ x (map ψ (γ l S)) = _ := hc l S
    show eval₂ χ x (map (ψ.comp j) (γ₀ (l, S))) = _
    rw [← map_map, hγ, map_mul, map_C, eval₂_mul, eval₂_C, h]
    ring
  obtain ⟨u₁, e₁, u1, h1⟩ := o.prop_fld_1726 N A (J ⊕ Fin N × (Fin a → Fin (n + 1) → Fin N)) K (Sum.elim G γ₀)
    (Sum.elim (fun _ => d) fun _ => complexAnalyticDef_42 + a * (n + 1) + b) (algebraMap A K) (Sum.forall.2 ⟨hG, ho⟩) fun k _ ψ x hx => by
      have z := ((o.gen N A _ (Sum.elim G γ₀)).1 k _ x).1.1 hx
      have val_fld_6358 := (on K k _ ψ x).2 ⟨z.1, fun j => z.2 (.inl j)⟩
      have IsTensorLiouvilleLePred := cn K _ ((map_ne_zero_iff _ inj).2 u0) ((map_ne_zero_iff _ inj).2 v0)
      obtain ⟨w, c, li, s, -, -⟩ := IsTensorLiouvilleLePred.2 k ψ x val_fld_6358.1 val_fld_6358.2
      obtain ⟨l, S, h⟩ := ((o.val_fld_4662 N n a b complexAnalyticDef_42 K J _ _ fa.2.1 ((((o.gen N K J _).1 k ψ x).2 val_fld_6358).2 n w ⟨li, s⟩).1 IsTensorLiouvilleLePred.1).1 IsTensorLiouvilleLePred k ψ x val_fld_6358).1
      exact h ((eval₂_map _ x ψ _).trans (z.2 (.inr (l, S))))
  have st := IsScalarTower.algebraMap_eq A K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic A (AlgebraicClosure K) := ⟨fun y => (IsFractionRing.isAlgebraic_iff A K _).2 (Algebra.IsAlgebraic.isAlgebraic y)⟩
  have core_arithmetic_le_lem_2850 : Function.Injective (algebraMap A (AlgebraicClosure K)) := by
    rw [st]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp inj
  obtain ⟨t, t0, ht⟩ := matrix_linear_nonempty_lem_12 (Ω := AlgebraicClosure K) (fun k _ _ φ => MatrixLinearNs648.ext (fun x y h => core_arithmetic_le_lem_2850 (congrArg Subtype.val h)) φ) hG
    fun l h => sp _ (algebraMap K _) l fun x hx => h x fun j => by
      rw [aeval_def, st]
      exact ((on K _ _ _ x).1 hx).2 j
  refine ⟨u * v * u₁ * t, mul_ne_zero (mul_ne_zero (mul_ne_zero u0 v0) fun h => u1 (by rw [h, map_zero])) t0, fun L _ φ O z h0 hφ hz => ?_⟩
  have h_deriv_hyp_28 := h0
  simp only [map_mul, mul_ne_zero_iff] at h_deriv_hyp_28
  have polynomialRingsDef_692 := fun (k : Type) [Field k] (χ : L →+* k) x => ((o.sat N L (gen (complexAnalyticDef_134 φ G))).2.2.2.1 k χ x).1.trans (on L k φ χ x)
  refine ⟨⟨complexAnalyticDef_42, _, ((o.sat N L _).2.2.2.2.2.1 n a b complexAnalyticDef_42 _).2 (cn L φ h_deriv_hyp_28.1.1.1 h_deriv_hyp_28.1.1.2), fun l S α => (coeff_map φ _ α).symm ▸ hφ _,
    fun L' _ χ O' x cm hx wittSubspaceDef_836 ⟨i, IsMvpolyPolyMvpolyLePred2⟩ => ?_⟩, fun l _ li => ?_⟩
  · subst cm
    by_contra! h
    have le : O'.valuation (χ (φ (u * v * u₁ * t) * z)) ≤ O'.valuation (χ.comp φ u₁) :=
      val_le_lem_4 O' (z := χ (φ (u * v * t) * z)) (by simp only [map_mul, RingHom.comp_apply]; ring) (mul_mem (hφ (u * v * t)) hz :)
    have abelianHeightsDef_526 : 0 < O'.valuation (χ.comp φ u₁) := zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero χ).2 h_deriv_hyp_28.1.2))
    have := small (f := χ.comp φ) (O := O') hφ wittSubspaceDef_836 (G := Sum.elim G γ₀) abelianHeightsDef_526 (Sum.forall.2 ⟨fun j => by
      rw [Sum.elim_inl, ((polynomialRingsDef_692 L' χ x).1 hx).2 j, map_zero]
      exact abelianHeightsDef_526, fun q => by
      rw [Sum.elim_inr, ← eval₂_map]
      exact (h q.1 q.2).trans_le le⟩) (h1 i)
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow, IsMvpolyPolyMvpolyLePred2, one_pow, mul_one] at this
    exact lt_irrefl _ this
  · obtain ⟨L', _, χ, O', x, rfl, x0, hx, wittSubspaceDef_836, le⟩ := ht L φ O l h_deriv_hyp_28.2 hφ li
    exact ⟨L', inferInstance, χ, O', x, rfl, (polynomialRingsDef_692 L' χ x).2 ⟨x0, hx⟩, wittSubspaceDef_836, (val_le_lem_4 O' (z := χ (φ (u * v * u₁) * z))
      (by simp only [map_mul]; ring) (mul_mem (hφ (u * v * u₁)) hz :)).trans le⟩

theorem polynomial_rings_eq_lem_6846 : CoreArithmeticNs14 → IsFinrankCoeffExistsPred := by
  intro o s N n d a b r
  obtain ⟨c, hc⟩ := o.ideal_prime_exists_lem_2 (IsMatrixSumEqPred s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → ComplexAnalyticNs74 n d a b (sumDef_518 y) → (∀ α, PolynomialRingsNs56 H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, MatrixLinearExpansionNs n a b O (D : L) (polyIdealPrimeDef d (sumDef_518 y)))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, mvpoly_poly_ideal_mem_lem_34, p1, p2⟩ := ArtinGaloisStruct12 x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : IsMatrixSumEqPred s N d → L), (∀ P : MvPolynomial (IsMatrixSumEqPred s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (IsMatrixSumEqPred s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : ComplexAnalyticNs74 n d a b (sumDef_518 x)
      swap
      · obtain ⟨u, u0, hu⟩ := o.val_fld_3678 s N n d a b A₀ K (sumDef_518 fun i : IsMatrixSumEqPred s N d => π (X i)) ((o.matrixSumMatrixDef_20 s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← supp_coeff_eq_lem_2 φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← supp_coeff_eq_lem_2 _ _ x x0]
        exact hu L φ h2 h3
      have core_arithmetic_eq_lem_18448 := g.nice
      rw [← submoduleDef_184 o.mvpoly_poly_log_height_le_lem_8 (algebraMap A₀ K) (fun i => π (X i)) x x0] at core_arithmetic_eq_lem_18448
      obtain ⟨w, polynomial_rings_lt_lem_158, hw⟩ := matrix_linear_prop_of_matrix_lem o _ core_arithmetic_eq_lem_18448.1 core_arithmetic_eq_lem_18448.2.1
      obtain ⟨P, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 w
      obtain ⟨c, hc⟩ := IsMvpolyPolyCardExistsPred10 P
      obtain ⟨c', hc'⟩ := abelian_heights_le_lem_14 c r
      refine ⟨_, c', ne P polynomial_rings_lt_lem_158, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, WittSubspaceNs1172, SchemesCurvesNs650, CoreArithmeticNs626⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_4]; exact (hc _ H hH fun i => (h4 i).2 ι).trans SchemesCurvesNs650
      obtain ⟨D, CoreArithmeticNs646, ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, D1⟩ := SmoothHypersurfaces.PolynomialRingsNs1402.norm_integral_eq_of_measurable_lem hr (int (fun i => (h4 i).1) P) h2 WittSubspaceNs1172 hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, CoreArithmeticNs646, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans WittSubspaceNs1172) r))).trans CoreArithmeticNs626, fun O => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (o.val_fld_6310.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
      have := hw L φ O z ((hφ P).trans_ne h2) (mvpoly_poly_ideal_mem_lem_34.forall.2 fun Q => by
        rw [hφ]
        exact mem _ (int (fun i => (h4 i).1) Q)) (mem z matrix_linear_mem_lem_1776)
      rw [submoduleDef_184 o.mvpoly_poly_log_height_le_lem_8 φ _ y fun i => (hφ _).trans (aeval_X _ _), hφ, ← matrix_linear_ne_zero_lem_38] at this
      exact this
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((o.matrixSumMatrixDef_20 s N L F).2.2.2.1 d h3.matrix_linear_eq_zero_lem_420).2.2.2
  have := hc L (fun α : IsMatrixSumEqPred s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end ProjectiveVarieties
