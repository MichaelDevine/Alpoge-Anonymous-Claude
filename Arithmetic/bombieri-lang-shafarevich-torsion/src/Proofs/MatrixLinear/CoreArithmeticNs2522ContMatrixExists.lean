import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixSurj
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart8

namespace CoreArithmeticNs2522

open private core_arithmetic_eq_of_cont_lem_18 cont_prop_lem_10 from Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart8
open private matrix_linear_prop_of_matrix_lem_178 from Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart5

section
open Matrix ArtinGaloisNs790 SchemesCurvesNs286 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs1168.K CoreArithmeticNs3620 CoreArithmeticNs3620.J CoreArithmeticNs3620.J.MatrixLinearNs1932 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796
open SchemesCurvesNs546 (IsIdealAbsExistsPred abs_le_lem_1890 artin_galois_le_lem_2234 schemes_curves_eq_lem_3852)

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {C : Type} [AddCommGroup C]
  {j : V (Fin g) →+ C} {σ : RingAut ℂ} {φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ C}

private theorem cont_matrix_exists_lem_2 (h : PolynomialRingsNs2238 Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))) (u : V (Fin g) → MatrixLinearNs1568 (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (coreArithmeticDef_20 H (convex_measure_exists_lem_240 Ω a) (convex_measure_exists_lem_240 Ω b)).im) ∧ Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (coreArithmeticDef_20 H (convex_measure_exists_lem_240 Ω a) (convex_measure_exists_lem_240 Ω l) + coreArithmeticDef_20 H (convex_measure_exists_lem_240 Ω l) (convex_measure_exists_lem_240 Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, abs_exists_lem hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (suppCoeffDef 4 Ω a b)) = c • u a') ∧ CoreArithmeticInjNs2 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.polynomial_rings_prop_lem_1754
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : AbelianHeightsNs22 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := WittSubspaceNs1196.schemes_curves_iff_lem_202 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0 ↔ ‖P.symm (P (polynomial_rings_ne_zero_of_matrix_abs_lem l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (IsIdealAbsExistsPred g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (IsIdealAbsExistsPred g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (abs_le_lem_1890 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, abs_exists_lem hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have mvpolyPolySumDef_62 {z a} : (z, a) ∈ G ↔ φ ⟨σ, abs_exists_lem hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : MatrixLinearNs774 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (matrix_linear_exists_lem_1026 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (matrix_linear_exists_lem_1026 h hσ a).1.elim fun a' k => ⟨P a', mvpolyPolySumDef_62.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [mvpolyPolySumDef_62, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [mvpolyPolySumDef_62, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.artin_galois_prop_lem_1672 ⟨σ, abs_exists_lem hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, matrix_linear_eq_zero_of_norm_lem_2, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := cg.convexMeasureDef_116
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (coreArithmeticDef_20 H (P a) (P b)).im)
    (fun _ _ _ => by simp [coreArithmeticDef_20, mulVec_add]) (fun _ _ _ => by simp [coreArithmeticDef_20, mulVec_smul])
    (fun _ _ _ => by simp [coreArithmeticDef_20]) fun _ _ _ => by simp [coreArithmeticDef_20]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := core_arithmetic_exists_lem_182 0 0 G.zero_mem
    exact (witt_subspace_eq_lem_3548 h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : MatrixLinearNs1932.Int j A := fun a ha b hb => (MatrixLinearNs948.nat_deg_exists_lem_2 matrix_linear_eq_zero_of_norm_lem_2 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, matrix_linear_eq_zero_of_norm_lem_2.core_arithmetic_eq_lem_19180, fun a b => hP ▸ rfl, matrix_linear_eq_zero_of_norm_lem_2.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ witt_subspace_eq_lem_336 (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => core_arithmetic_exists_lem_182 _ a (mvpolyPolySumDef_62.2 (by rw [P.symm_apply_apply, k])), matrix_linear_prop_lem_90 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨abs_exists_lem hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem matrix_linear_prop_of_cont_lem_8 (h : PolynomialRingsNs2238 Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) {w : V (Fin g) → MatrixLinearNs1568 (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, abs_exists_lem hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (suppCoeffDef 4 Ω (4 • a) b)) = c • w (4 • a')) :
    CoreArithmeticInjNs2 j φ (artin_galois_le_lem_2234 g) σ := by
  obtain ⟨H, B, u, core_arithmetic_eq_lem_19180, hB, hu, q₁, q₂, pair⟩ := cont_matrix_exists_lem_2 h hσ
  obtain ⟨P, hP⟩ := h.sg.polynomial_rings_prop_lem_1754
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, core_arithmetic_exists_lem_126 four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (matrix_linear_exists_lem_1026 h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (suppCoeffDef 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.abelian_heights_ne_zero_lem_360 (by decide) four_ne_zero a (funext fun b => by simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c, mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : V (Fin g)) : ℂ := Real.pi * (coreArithmeticDef_20 H (convex_measure_exists_lem_240 Ω a) (convex_measure_exists_lem_240 Ω l) + coreArithmeticDef_20 H (convex_measure_exists_lem_240 Ω l) (convex_measure_exists_lem_240 Ω l) / 2) -
    Real.pi * Complex.I * (16 * sym a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, sym, coreArithmeticDef_20, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine schemes_curves_eq_lem_3852 (A := B) (A' := artin_galois_le_lem_2234 g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := core_arithmetic_eq_of_cont_lem_18 (cont_prop_lem_10 hu hw ne hc) c₀ (hβ _) (hβ _) (mult (hm _ (abs_le_lem_1890 i')))
    (mult (hm _ (abs_le_lem_1890 i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • IsIdealAbsExistsPred g i = x at key
  generalize 4 • m • IsIdealAbsExistsPred g i' = y at key
  have zero (a : V (Fin g)) : sym 0 a = 0 ∧ coreArithmeticDef_20 H (convex_measure_exists_lem_240 Ω 0) (convex_measure_exists_lem_240 Ω a) = 0 := ⟨by simp [sym], by simp [← hP, coreArithmeticDef_20]⟩
  simp only [β, zero, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214 (a := y) (b := x), WittSubspaceNs1196.diff_exists_lem_4 core_arithmetic_eq_lem_19180 (convex_measure_exists_lem_240 Ω x) (convex_measure_exists_lem_240 Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * sym x y)
  simp at key
  linarith

end

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4

variable {K : AlgClosureLoc10} [NumberField K] {A B : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g q k m m' : ℕ} {F : SchemesCurvesNs684 A e g}
  {F' : SchemesCurvesNs684 B e g} {Y : PolynomialRingsNs254 g q m (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) (ConvexMeasureConeNs2 (e '' K))}
  {Y' : PolynomialRingsNs254 g q m' (ArtinGaloisNs1088 B (e.comp (algebraMap K AlgebraicNumbers))) (ConvexMeasureConeNs2 (e '' K))}

theorem SchemesCurvesNs684.SchemesCurvesNs554.matrix_linear_prop_lem_928 (h : F.SchemesCurvesNs554 Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ convex_measure_exists_lem_240 Y.cover.Ω a)) (form : F.IsForm Y.cover.Ω N T E) (hχ : MatrixLinearNs316 χ)
    (s : CoreArithmeticNs92 K) : MatrixLinearNs1224 (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : CoreArithmeticNs1650.CoreArithmeticNs2796.SchemesCurvesNs116 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) Y.cover.Ω Y.cover.map := ⟨F.dim_eq, Y.cover.absDef_314,
    ⟨fun a z => SchemesCurvesNs286.T.abs_iff_lem_32.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (SchemesCurvesNs286.T.abs_iff_lem_32.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter, F.exp, N',
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, hN', map'⟩
  obtain ⟨φ, ga, h_step_hyp_39840, key⟩ := matrix_linear_eq_lem_12966 t
  obtain ⟨σ, hσ⟩ := SchemesCurvesNs286.T.polynomial_rings_eq_lem_7044 e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : MatrixLinearNs1568 (Fin g) 4 => Y.matrix_linear_eq_of_submodule_lem_32.core_arithmetic_exists_lem_702 (t := IsConvexMeasureExistsPred2 b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [PolynomialRingsNs1402.witt_eq_of_prime_lem_20, smul_smul, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_4696]
    generalize (PolynomialRingsNs1402.up b).1 ⬝ᵥ l.2 - (PolynomialRingsNs1402.up b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := matrix_linear_prop_of_cont_lem_8 ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.matrix_linear_eq_of_submodule_lem_32.isTheta i).1.cont_eq_lem_16.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.matrix_linear_eq_of_submodule_lem_32.isTheta i).2 l hl) (4 • a), mvpoly_poly_eq_lem_4, ← mul_assoc (ex _), ← PolynomialRingsNs1402.artin_galois_eq_lem_10166,
        smul_add, smul_smul, core_arithmetic_eq_lem_3676, core_arithmetic_ne_zero_lem_90, core_arithmetic_ne_zero_lem_90, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214 (a := l),
        PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) 0 (by push_cast; ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ := Y.conjugate ⟨σ, CoreArithmeticNs3620.J.MatrixLinearNs1932.abs_exists_lem fix⟩ a a' (.trans (ArtinGaloisNs1088.ext ((mor _ _).trans (h_step_hyp_39840 _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [CoreArithmeticNs1168.K.suppCoeffDef, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine matrix_linear_prop_of_matrix_lem_178 fun n => (matrix_linear_prop_lem_580 (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end CoreArithmeticNs2522
