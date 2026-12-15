import Proofs.AbelianHeights.DualMatrixSumIff
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesFrequently

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.SchemesCurvesNs376

open CoreArithmeticNs1168.K ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Filter Topology CoreArithmeticNs2522

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem core_arithmetic_eq_of_matrix_lem_632 (Ω : Matrix (Fin g) (Fin g) ℂ) (b : PolynomialRingsStruct384 (Fin g)) :
    CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem b) = Dual.convex_measure_exists_lem_240 Ω (Sum.elim b.1 b.2) := by
  rw [Dual.convex_measure_exists_lem_240, fromCols_mulVec, one_mulVec, CoreArithmeticNs1168.K.convex_measure_exists_lem_240]
  congr 2 <;> exact funext fun i => by simp [re, artinGaloisDef_132]

theorem schemes_curves_mem_lem_430 {a : V (Fin g)} (h : a ∈ CoreArithmeticNs1946 g) : CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a ∈ matrixMatrixDef_12 Ω := by
  obtain ⟨l, rfl⟩ := abs_iff_lem_32.1 h
  exact ⟨Sum.elim l.1 l.2, (schemes_curves_eq_of_matrix_lem_46 Ω (Sum.elim l.1 l.2)).symm⟩

theorem sum_eq_lem_632 {M : ℕ} (b : MatrixLinearNs1568 (Fin g) M) : ∃ r : ℚ, coreArithmeticDef_2526 b = ex r :=
  ⟨∑ i, ((b.1 i : ℕ) : ℚ) / M * (((b.2 i : ℕ) : ℚ) / M), by
    simp [coreArithmeticDef_2526, IsConvexMeasureExistsPred2, artinGaloisDef_132, dotProduct]⟩

theorem schemes_curves_eq_lem_94 (s : MatrixLinearNs1282 Ω) (z : Fin g → ℂ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b : MatrixLinearNs1568 (Fin g) 4,
    matrixDef_362 4 Ω ((4 : ℂ) • z) b = κ * (coreArithmeticDef_2526 b * abelianHeightsDef_556 4 Ω z b) := by
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, d₀, hd⟩ := convex_measure_eq_lem_4886 (M := 4) s ((4 : ℝ) • a)
  refine ⟨d * ex (4 ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω a)), mul_ne_zero d₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), fun b => ?_⟩
  have v := congrFun (s.complex_analytic_eq_lem_190 4 a) b
  simp only [CoreArithmeticNs1168.K.suppCoeffDef, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at v
  rw [hP, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← matrix_linear_eq_lem_5394, hd, witt_subspace_ne_zero_lem_248 s, v]
  push_cast
  ring

theorem schemes_curves_prop_lem_208 {e : AlgebraicNumbers →+* ℂ} {c : ℂ} {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 (Fin g) → AlgebraicNumbers} (finrankDef_12 : MatrixLinearNs1644 e Ω c E θ) {σ : RingAut ℂ}
    (h : ∀ x, σ (e x) = e x) (a : PolynomialRingsStruct384 (Fin g)) : IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 4 Ω) σ (CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) (CoreArithmeticNs1168.K.convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) := by
  have c₀ : c ≠ 0 := (sum_exists_lem_110 finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  have val (b) : suppCoeffDef 4 Ω (linear_recurrence_eq_of_computable_lem a) b = c * e (polynomialRingsDef_1212 4 E θ a b) := by
    rw [← SchemesCurvesNs448.witt_subspace_eq_lem_2528, PolynomialRingsNs410.polynomialRingsDef_1212, PolynomialRingsNs410.polynomialRingsDef_1212, map_mul, finrankDef_12.ex, finrankDef_12.mvpolyPolyDef_720, mul_left_comm]
  refine schemes_curves_prop_lem_368 finrankDef_12.sg (d := σ c / c) fun b => ?_
  rw [val, map_mul, h]
  field_simp

theorem schemes_curves_prop_lem_676 (s : MatrixLinearNs1282 Ω) {σ : RingAut ℂ} {z w w' : Fin g → ℂ} (h : IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 4 Ω) σ z w)
    (hw : w - w' ∈ matrixMatrixDef_12 Ω) : IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 4 Ω) σ z w' := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨c, hc⟩ := ((core_arithmetic_eq_lem_1250 s (by decide) four_ne_zero).fibre w w').2 hw
  exact ⟨d * c, by rw [hd, hc, mul_smul]⟩

end Arithmetic2.AbelianHeights.Dual.SchemesCurvesNs376

namespace Arithmetic2.AbelianHeights.Dual

open CoreArithmeticNs1168.K ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Filter Topology CoreArithmeticNs2522 SchemesCurvesNs376 AlgebraicGeometry

theorem schemes_curves_eq_lem_298 : SchemesCurvesNs376 := by
  intro _ K M _ A ε g X π abs_lt_lem_418
  obtain ⟨j, t, hπ⟩ := abs_lt_lem_418.matrix_linear_eq_lem_6810
  obtain ⟨U, core_arithmetic_eq_lem_17954, u', N, hx, hN, h_step_hyp_53842⟩ := t.exp
  have s := t.sg
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  let u : (Fin g → ℂ) →+ A.points_2 ((algebraMap ArtinGaloisStruct462 ℂ).comp (algebraMap K ArtinGaloisStruct462)) :=
    u'.comp N.mulVecLin.toAddMonoidHom
  have hu (a) : j a = u (P a) := by rw [hP]; exact h_step_hyp_53842 a
  have h_val_hyp_196 (z) : u z = j (P.symm z) := by rw [hu, P.apply_symm_apply]
  obtain ⟨m, m₀, hm⟩ := t.ker.2
  let B : SchemesCurvesNs602 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have inj := SchemesCurvesNs36.inj_prop_lem_106 B (i := algebraMap K AlgebraicNumbers) (algebraMap ArtinGaloisStruct462 ℂ) rfl
  refine ⟨m, u, Nat.pos_of_ne_zero m₀, ⟨fun z hz => ?_, ?_, fun O ⟨v⟩ => ?_, fun σ h z => ?_⟩, fun b => ?_⟩
  · rw [h_val_hyp_196] at hz
    obtain ⟨l, hl⟩ := abs_iff_lem_32.1 (t.ker.1 hz)
    refine ⟨Sum.elim l.1 l.2, ?_⟩
    rw [← P.apply_symm_apply z, hl, hP]
    refine (schemes_curves_eq_of_matrix_lem_46 X.Ω (Sum.elim l.1 l.2)).trans ?_
    simp [Dual.convex_measure_exists_lem_240]
  · rintro z ⟨n, rfl⟩
    have e : P.symm (Dual.convex_measure_exists_lem_240 X.Ω fun j => (m : ℚ) * n j) = m • polynomial_rings_ne_zero_of_matrix_abs_lem (n ∘ Sum.inl, n ∘ Sum.inr) :=
      P.injective (by
        rw [P.apply_symm_apply, map_nsmul, hP, schemes_curves_eq_of_matrix_lem_46, Dual.convex_measure_exists_lem_240, ← Nat.cast_smul_eq_nsmul ℂ, ← mulVec_smul]
        congr 1
        funext i
        simp)
    rw [h_val_hyp_196, e]
    exact hm _ (abs_iff_lem_32.2 ⟨_, rfl⟩)
  · have hx' : AbelianVariety.SchemesCurvesStruct122 (A := A) core_arithmetic_eq_lem_17954 u' := ⟨hx.1, hx.2, hx.3, hx.4⟩
    let T := (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).toContinuousLinearEquiv
    have op : IsOpen {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := (hx'.coreArithmeticDef_1122 O 0).1
    have de : Dense {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := fun w =>
      mem_closure_iff_frequently.2 (schemes_curves_frequently_lem_2 hx' ⟨v.1, v.2⟩ w)
    exact residual_of_dense_open (op.preimage T.continuous) (de.preimage T.isOpenMap)
  · let τ : RingAut ℂ := σ.toRingEquiv
    have h₁ : ∀ x : AlgebraicNumbers, τ (algebraMap ArtinGaloisStruct462 ℂ x) = algebraMap ArtinGaloisStruct462 ℂ x := fun x => σ.commutes x
    have hσ : ∀ x ∈ K, τ (algebraMap ArtinGaloisStruct462 ℂ x) = algebraMap ArtinGaloisStruct462 ℂ x := fun x _ => h₁ x
    have IsMatrixMatrixExistsPred12 (n : ℕ) (a a' : V (Fin g)) (n₀ : n ≠ 0) (q : j (n • a) = 0) (p : val_lt_lem_128 B hσ (j a) = j a') :
        IsSchemesCurvesExistsPred122 (abelianHeightsDef_556 4 X.Ω) τ (CoreArithmeticNs1168.K.convex_measure_exists_lem_240 X.Ω a) (CoreArithmeticNs1168.K.convex_measure_exists_lem_240 X.Ω a') := by
      rw [schemes_curves_eq_lem_3554 h₁ (isOfFinAddOrder_iff_nsmul_eq_zero.2
        ⟨n, Nat.pos_of_ne_zero n₀, by rw [← map_nsmul]; exact q⟩)] at p
      obtain ⟨a₀, rfl⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 ((abs_iff_lem_32.1 (t.ker.1 q)).elim fun l q' =>
        ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n _).trans q'⟩)
      refine schemes_curves_prop_lem_676 s (schemes_curves_prop_lem_208 X.finrankDef_12 h₁ a₀) ?_
      rw [← hP, ← map_sub, hP]
      exact schemes_curves_mem_lem_430 (t.ker.1 (by rw [AddMonoidHom.mem_ker, map_sub, p, sub_self]))
    obtain ⟨a', ha'⟩ := t.combinatorics_graph_eq_lem_462 (val_lt_lem_128 B hσ (j (P.symm z)))
    refine ⟨P a', ?_, ?_⟩
    · rw [← hu, ha', h_val_hyp_196]
      rfl
    · have mvpolyPolyDef_504 := schemes_curves_prop_lem_1562 (hσ := hσ) t IsMatrixMatrixExistsPred12 ha'.symm
      rw [← hP, P.apply_symm_apply] at mvpolyPolyDef_504
      obtain ⟨d, hd⟩ := mvpolyPolyDef_504
      obtain ⟨κ, inf_place_fld_8, hκ⟩ := schemes_curves_eq_lem_94 s z
      obtain ⟨κ', h_step_hyp_24780, hκ'⟩ := schemes_curves_eq_lem_94 s (P a')
      refine ⟨τ κ * d / κ', funext fun b => ?_⟩
      obtain ⟨r, hr⟩ := sum_eq_lem_632 b
      have fix : τ (coreArithmeticDef_2526 b) = coreArithmeticDef_2526 b := by rw [hr, ← X.finrankDef_12.ex, h₁]
      have hb := congrFun hd b
      simp only [Pi.smul_apply, smul_eq_mul] at hb ⊢
      change τ (matrixDef_362 4 X.Ω ((4 : ℂ) • z) b) = _
      rw [hκ, hκ', map_mul, map_mul, fix, hb]
      field_simp
  · rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← core_arithmetic_eq_of_matrix_lem_632, ← hP, ← hu, ← hπ]
    exact ⟨fun k => inj (k.trans (map_zero _).symm), fun k => by rw [k]; exact map_zero _⟩

end Arithmetic2.AbelianHeights.Dual
