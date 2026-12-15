import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixSurj
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart33

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

section
open Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ}
    {C : Type} [AddCommGroup C]
  {j : MatrixStruct42 (Fin g) →+ C} {σ : RingAut ℂ} {φ : artinGaloisDef_994 (e '' K) →* Module.End ℤ C}

private theorem cont_matrix_exists_lem_2 (h : CombinatoricsGraphNs38.MatrixLinearNs1320 Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g)))
      (u : MatrixStruct42 (Fin g) → CoreArithmeticStruct10 (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (matrixDef_234 H (matrixDef_640 Ω a) (matrixDef_640 Ω b)).im) ∧
        Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (matrixDef_234 H (matrixDef_640 Ω a) (matrixDef_640 Ω l) + matrixDef_234
          H (matrixDef_640 Ω l) (matrixDef_640 Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 hσ⟩ (j a) = j a' → ∃ c : ℂ,
        (fun b => σ (combinatoricsGraphDef_348 4 Ω a b)) = c • u a') ∧ CombinatoricsGraphNs38.IsMatrixLinearExistsPred562 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.complex_analytic_eq_lem_676
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : IsSubmoduleEqPred10 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := witt_subspace_exists_lem_152 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (wittSubspaceDef_170 l) = 0 ↔ ‖P.symm (P (wittSubspaceDef_170 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (schemesCurvesDef_86 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (schemesCurvesDef_86 g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (abs_le_lem_766 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × MatrixStruct42 (Fin g)) :=
    ((φ ⟨σ, CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have mvpolyPolySumDef_62 {z a} :
    (z, a) ∈ G ↔ φ ⟨σ, CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : CombinatoricsGraphNs38.PolynomialRingsNs570 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (CombinatoricsGraphNs38.matrix_linear_exists_lem_876 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (CombinatoricsGraphNs38.matrix_linear_exists_lem_876 h hσ a).1.elim fun a' k => ⟨P a', mvpolyPolySumDef_62.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [mvpolyPolySumDef_62, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [mvpolyPolySumDef_62, map_zero, map_zero,
      map_eq_zero_iff _ (CombinatoricsGraphNs38.inj_eq_lem_150 _)]; rfl,
    fun x => (h.artin_galois_prop_lem_1672 ⟨σ, CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 hσ⟩ x).imp fun q k =>
      k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, matrix_linear_eq_zero_of_norm_lem_2, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := cg.polynomial_rings_exists_of_matrix_lem_6
  let A : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (matrixDef_234 H (P a) (P b)).im)
    (fun _ _ _ => by simp [matrixDef_234, mulVec_add]) (fun _ _ _ => by
      simp [matrixDef_234, mulVec_smul])
    (fun _ _ _ => by simp [matrixDef_234]) fun _ _ _ => by simp [matrixDef_234]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := core_arithmetic_exists_lem_182 0 0 G.zero_mem
    exact (witt_subspace_prop_lem_164 h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  have int : CombinatoricsGraphNs38.IsIntegralForm j A :=
    fun a ha b hb => (WittSubspaceNs142.witt_subspace_exists_lem matrix_linear_eq_zero_of_norm_lem_2 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, matrix_linear_eq_zero_of_norm_lem_2.core_arithmetic_eq_lem_19180, fun a b => hP ▸ rfl, matrix_linear_eq_zero_of_norm_lem_2.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ witt_subspace_eq_lem_336 (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => core_arithmetic_exists_lem_182 _ a (mvpolyPolySumDef_62.2 (by rw [P.symm_apply_apply, k])),
      CombinatoricsGraphNs38.matrix_linear_prop_lem_674 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := matrix_linear_ne_zero_lem_334 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha =>
    ⟨⟨CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem matrix_linear_prop_of_cont_lem_8 (h : CombinatoricsGraphNs38.MatrixLinearNs1320 Ω j φ) (hσ : ∀ z ∈ K,
    σ (e z) = e z) {w : MatrixStruct42 (Fin g) → CoreArithmeticStruct10 (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a,
      w (a + 4 • l) = wittSubspaceDef_304 (16 * wittSubspaceDef_82 a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 hσ⟩ (j a) = j a' → ∃ c : ℂ,
      (fun b => σ (combinatoricsGraphDef_348 4 Ω (4 • a) b)) = c • w (4 • a')) :
    CombinatoricsGraphNs38.IsMatrixLinearExistsPred562 j φ (IsSchemesCurvesNeZeroPred12 g) σ := by
  obtain ⟨H, B, u, core_arithmetic_eq_lem_19180, hB, hu, q₁, q₂, pair⟩ := cont_matrix_exists_lem_2 h hσ
  obtain ⟨P, hP⟩ := h.sg.complex_analytic_eq_lem_676
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, core_arithmetic_exists_lem_126 four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (CombinatoricsGraphNs38.matrix_linear_exists_lem_876 h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (combinatoricsGraphDef_348 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.complex_analytic_ne_zero_lem_2 (by decide) four_ne_zero a (funext fun b => by
        simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c,
      mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : MatrixStruct42 (Fin g)) : ℂ :=
    Real.pi * (matrixDef_234 H (matrixDef_640 Ω a) (matrixDef_640 Ω l) + matrixDef_234 H
    (matrixDef_640 Ω l) (matrixDef_640 Ω l) / 2) -
    Real.pi * Complex.I * (16 * wittSubspaceDef_82 a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, wittSubspaceDef_82, matrixDef_234, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine schemes_curves_eq_lem_1558 (A := B) (A' :=
    IsSchemesCurvesNeZeroPred12 g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := core_arithmetic_eq_of_cont_lem_18 (cont_prop_lem_10 hu hw ne hc) c₀ (hβ _) (hβ _)
    (mult (hm _ (abs_le_lem_766 i')))
    (mult (hm _ (abs_le_lem_766 i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • schemesCurvesDef_86 g i = x at key
  generalize 4 • m • schemesCurvesDef_86 g i' = y at key
  have zero (a : MatrixStruct42 (Fin g)) :
    wittSubspaceDef_82 0 a = 0 ∧ matrixDef_234 H (matrixDef_640 Ω 0) (matrixDef_640 Ω a) = 0 :=
    ⟨by simp [wittSubspaceDef_82], by simp [← hP, matrixDef_234]⟩
  simp only [β, zero, core_arithmetic_eq_zero_lem_1002 (a := y) (b := x),
    witt_subspace_eq_lem_1926 core_arithmetic_eq_lem_19180 (matrixDef_640 Ω x) (matrixDef_640 Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * wittSubspaceDef_82 x y)
  simp at key
  linarith

end

open Matrix

variable {K : schemesCurvesDef_174} [NumberField K] {A B : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ}
    {g q k m m' : ℕ} {F : SchemesCurvesNs684 A e g}
  {F' : SchemesCurvesNs684 B e g} {Y : PolynomialRingsNs254 g q m (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462)))
    (schemesCurvesDef_498 (e '' K))}
  {Y' : PolynomialRingsNs254 g q m' (SchemesCurvesGaloisNs2 B (e.comp (algebraMap K ArtinGaloisStruct462))) (schemesCurvesDef_498 (e '' K))}

theorem SchemesCurvesNs684.SchemesCurvesNs554.matrix_linear_prop_lem_928 (h : F.SchemesCurvesNs554 Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ matrixDef_640 Y.cover.Ω a))
      (form : F.IsForm Y.cover.Ω N T E) (hχ : MatrixLinearNs316 χ)
    (s : primeDef_36 K) : MatrixLinearNs1224 (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : AbelianHeightsNs338.SchemesCurvesNs586 (AbelianHeightsNs338.matrixDef_248 A) Y.cover.Ω Y.cover.map :=
    ⟨F.dim_eq, Y.cover.absDef_314,
    ⟨fun a z => schemes_curves_iff_lem_120.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (schemes_curves_iff_lem_120.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter,
        F.exp, N',
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, hN', map'⟩
  obtain ⟨φ, ga, h_step_hyp_39840, key⟩ := matrix_linear_eq_lem_12966 t
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_3644 e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : CoreArithmeticStruct10 (Fin g) 4 =>
    Y.matrix_linear_eq_of_submodule_lem_32.matrix_linear_eq_lem_10606 (t := matrixDef_680 b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [core_arithmetic_eq_lem_22874, smul_smul, core_arithmetic_eq_lem_12668,
      core_arithmetic_eq_lem_18276]
    generalize (coreArithmeticDef_2590 b).1 ⬝ᵥ l.2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := matrix_linear_prop_of_cont_lem_8 ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.matrix_linear_eq_of_submodule_lem_32.isTheta i).1.cont_eq_lem_16.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.matrix_linear_eq_of_submodule_lem_32.isTheta i).2 l hl) (4 • a), complex_analytic_prop_lem_48,
        ← mul_assoc (wittSubspaceDef_304 _), ← matrix_linear_eq_lem_13108,
        smul_add, smul_smul, matrix_linear_eq_lem_13300, matrix_linear_eq_lem_7806,
          matrix_linear_eq_lem_7806, core_arithmetic_eq_zero_lem_1002 (a := l),
        core_arithmetic_eq_lem_5658 (t := 0) 0 (by push_cast; ring), matrix_linear_ne_zero_lem_794, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ :=
        Y.conjugate ⟨σ, CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 fix⟩ a a'
        (.trans (SchemesCurvesGaloisNs2.ext ((mor _ _).trans (h_step_hyp_39840 _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [combinatoricsGraphDef_348, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum,
        Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine matrix_linear_prop_of_matrix_lem_178 fun n => (matrix_linear_prop_lem_580 (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b =>
    Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix MvPolynomial PolynomialRingsNs254

variable {K : schemesCurvesDef_174} {e : ArtinGaloisStruct462 →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : PolynomialRingsNs254 g q m C (schemesCurvesDef_498 (e '' K))} {Y' : PolynomialRingsNs254 g q m' C'
    (schemesCurvesDef_498 (e '' K))} {c : ArtinGaloisNs2698 g k m}
  {c' : ArtinGaloisNs2698 g k m'}

theorem ArtinGaloisNs2698.PolynomialRingsNs114.symm {S} (h : c.PolynomialRingsNs114 c' K q d S) :
    c'.PolynomialRingsNs114 c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, schemes_curves_eq_lem_248, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := schemes_curves_eq_lem_248 s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem polynomial_rings_eq_lem_7100 (l : PolynomialRingsStruct432 g k) :
    polynomialRingsDef_378 l = ((16 * artinGaloisDef_112 g k : ℕ) : ℝ)⁻¹ • wittSubspaceDef_170 (coreArithmeticDef_2590 l) := by
  rw [polynomialRingsDef_378, core_arithmetic_eq_lem_118, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem polynomial_rings_exists_lem_78 {l : PolynomialRingsStruct432 g k} (h : coreArithmeticDef_2590 l = 0) :
    polynomialRingsDef_378 l = 0 := by
  rw [polynomial_rings_eq_lem_7100, h, core_arithmetic_eq_zero_lem_726, smul_zero]

private theorem polynomial_rings_eq_lem_5298 (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : PolynomialRingsStruct432 g k}
    (h : ∃ t, coreArithmeticDef_2590 l' = 2 • (coreArithmeticDef_2590 l + (8 * k * artinGaloisDef_112 g k) • t)) :
    Y.cover.map (polynomialRingsDef_378 l') = 2 • Y.cover.map (polynomialRingsDef_378 l) := by
  obtain ⟨t, h⟩ := h
  rw [polynomial_rings_eq_lem_1268 k₀ hq (x := 2 • coreArithmeticDef_2590 l) (t := t) (by
    rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    polynomial_rings_eq_lem_7100, smul_comm 2, show wittSubspaceDef_170 (2 • coreArithmeticDef_2590 l) = 2 • wittSubspaceDef_170
      (coreArithmeticDef_2590 l) from map_nsmul (IsMatrixLinearNeZeroPred10 g) 2 _]

private theorem polynomial_rings_eq_lem_4710 (t : Y.PolynomialRingsNs412 e c) {σ : schemesCurvesDef_498 (e '' K)}
    {s : RingAut ArtinGaloisStruct462}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : PolynomialRingsStruct432 g k} (h : c.CoreArithmeticNs3616 s l l') :
    Y.action σ (Y.cover.map (polynomialRingsDef_378 l)) = Y.cover.map (polynomialRingsDef_378 l') :=
  polynomial_rings_eq_lem_858.2 ((polynomial_rings_iff_lem_424 (polynomial_rings_ne_zero_lem_448 _)).2 fun i j => by
    simp only [t.mvpolyPolyDef_1202, hs, ← map_mul, h i j])

private theorem polynomial_rings_prop_lem_2040 {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : PolynomialRingsStruct432 g k, (∃ t, coreArithmeticDef_2590 l = q • t) → Y.cover.map (polynomialRingsDef_378 l) ∈ S) :
      Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : artinGaloisDef_112 g k ≠ 0 := by
    unfold artinGaloisDef_112 wittSubspaceDef_174
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : artinGaloisDef_112 g k = q * (16 * q * R.factorial * (u * wittSubspaceDef_174 g (16 * k))) := by
    rw [artinGaloisDef_112]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (AbelianHeightsNs520.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.matrix_linear_eq_of_submodule_lem_32.isTheta i).matrix_linear_iff_lem_10) hQ).core_arithmetic_exists_lem_790 Y.cover.absDef_314
      (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := core_arithmetic_exists_lem_252 (m := 16 * k * artinGaloisDef_112 g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : coreArithmeticDef_2590 b = q • l + (16 * k * artinGaloisDef_112 g k) • (-l') := by
    rw [zero_add b, show coreArithmeticDef_2590 (0 : PolynomialRingsStruct432 g k) = 0 by
      ext <;> simp [coreArithmeticDef_2590], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (polynomial_rings_eq_lem_1268 (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v core_arithmetic_eq_lem_15176 =>
    ⟨l + (16 * v * artinGaloisDef_112 g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [core_arithmetic_eq_lem_15176]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [mvpolyPolyDef_1202, show wittSubspaceDef_170 (q • l) = q • wittSubspaceDef_170 l from map_nsmul (IsMatrixLinearNeZeroPred10 g) q l,
    ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, core_arithmetic_eq_lem_118, hM]
  congr 2
  push_cast
  field_simp

theorem ArtinGaloisNs2698.PolynomialRingsNs114.polynomial_rings_eq_lem_3546 {S} (h : c.PolynomialRingsNs114 c' K q d S) (v : c.CoreArithmeticModelNs K n)
    (dvd : q * q * (polynomialRingsDef_400 g q d).factorial ∣ k) (t : Y.PolynomialRingsNs412 e c) (t' : Y'.PolynomialRingsNs412 e c') :
    Y.MatrixLinearNs506 Y' d ((fun p => (Y.cover.map (polynomialRingsDef_378 p.1),
      Y'.cover.map (polynomialRingsDef_378 p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, schemes_curves_eq_lem_248, ⟨measurableDef_6, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [polynomial_rings_exists_lem_78, z₁, z₂]⟩, ?_, fun σ => ?_,
    polynomial_rings_prop_lem_2040 v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (polynomial_rings_eq_lem_5298 v.ne_zero hq u)
      (polynomial_rings_eq_lem_5298 v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := artin_galois_eq_lem_2418 e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := schemes_curves_eq_lem_248 ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (polynomial_rings_eq_lem_4710 t hs u).symm (polynomial_rings_eq_lem_4710 t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := measurableDef_6 l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => mvpoly_poly_sum_eq_lem_46 fun μ => e (G i μ)
  have table (l i) :
    eval (Y.mvpolyPolyDef_1202 (polynomialRingsDef_378 l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.mvpolyPolyDef_1202, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← polynomial_rings_exists_lem_78 z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := polynomial_rings_eq_lem_648.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := polynomial_rings_eq_lem_648.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (polynomial_rings_iff_lem_424 (x := fun i => eval (Y.mvpolyPolyDef_1202 (polynomialRingsDef_378 p.1)) (Q i))
    (Y'.polynomial_rings_ne_zero_lem_448 (polynomialRingsDef_378 p.2))).2 fun i j => by
      simp only [table, t'.mvpolyPolyDef_1202, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.mvpolyPolyDef_1202 a = _ from _root_.funext hκ, mvpoly_poly_eq_lem_336 (hQ i), hu, hκ']
  ring

end CoreArithmeticNs2522

end
