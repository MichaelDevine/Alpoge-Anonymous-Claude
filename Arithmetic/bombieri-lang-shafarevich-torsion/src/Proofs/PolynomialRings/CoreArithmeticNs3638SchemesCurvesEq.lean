import Proofs.CoreArithmetic.CoreArithmeticNs3638CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3638ArtinGalois50
import Proofs.PolynomialRings.CoreArithmeticNs3638PolynomialRingsExists
import Proofs.CoreArithmetic.CoreArithmeticNs3638NormEventuallyCont
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinear1514
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart4

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638

open CoreArithmeticNs1168.K PolynomialRingsNs410 SchemesCurvesGaloisNs4 CategoryTheory

open private schemes_curves_prop_of_matrix_lem_10 from Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinear1514

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : WittSubspaceNs1084 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))}

private theorem schemes_curves_eq_of_matrix_lem_10 {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : ComplexAnalyticNs154 Ω r F) :
    ComplexAnalyticNs154 Ω r fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  have hc (x : Fin g → ℝ) : artinGaloisDef_132 (-x) = -artinGaloisDef_132 x := funext fun i => by simp [artinGaloisDef_132]
  have hp : convex_measure_exists_lem_240 Ω (-a) = -convex_measure_exists_lem_240 Ω a := by simp [convex_measure_exists_lem_240, hc, Matrix.mulVec_neg, add_comm]
  show F (-a) = _
  rw [e (-a), hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem matrix_eq_lem_1930 {Ω : Matrix (Fin g) (Fin g) ℂ} : ComplexAnalyticNs154 Ω 0 fun _ => 1 :=
  ⟨fun _ => 1, differentiable_const _, fun a => by simp [ex]⟩

private theorem core_arithmetic_eq_lem_24576 {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : ComplexAnalyticNs154 Ω r F) (n : ℕ) :
    ComplexAnalyticNs154 Ω (n * r) fun a => F a ^ n := by
  induction n with
  | zero => simpa using matrix_eq_lem_1930
  | succ n ih =>
    convert schemes_curves_prop_of_matrix_lem_10 ih hF using 1
    · push_cast
      ring
    · funext a
      simp [pow_succ]

theorem abs_eq_lem_1372 (Z : AbelianHeightsBoundsNs2 c u k) (i : CoreArithmeticStruct238 g m) : ComplexAnalyticNs154 Z.Ω 256 fun a => coreArithmeticDef_2378 Z a i := by
  rcases i with ⟨p, q⟩ | b
  · have h1 (j : Fin m) := Z.coreArithmeticDef_1122 j
    have h2 (j : Fin m) := schemes_curves_eq_of_matrix_lem_10 (Z.coreArithmeticDef_1122 j)
    have hp (i : Fin 4 → Fin m) : ComplexAnalyticNs154 Z.Ω 4 fun a => Z.artin_galois_prop_lem_18 i a := by
      have := schemes_curves_prop_of_matrix_lem_10 (schemes_curves_prop_of_matrix_lem_10 (h1 (i 0)) (h2 (i 1))) (schemes_curves_prop_of_matrix_lem_10 (h1 (i 2)) (h2 (i 3)))
      norm_num at this
      exact this
    have := schemes_curves_prop_of_matrix_lem_10 (hp p) (core_arithmetic_eq_lem_24576 (hp q) 63)
    norm_num at this
    exact this
  · exact core_arithmetic_eq_lem_9720 Z.absDef_314 b

theorem polynomial_rings_eq_lem_2222 (Z : AbelianHeightsBoundsNs2 c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (a : V (Fin g)) :
    coreArithmeticDef_2378 Z (a + l) = ex (256 * sym a l) • coreArithmeticDef_2378 Z a := by
  obtain ⟨l', rfl⟩ := Z.kernel l hl
  funext i
  rcases i with ⟨p, q⟩ | b
  · simp only [coreArithmeticDef_2378, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, core_arithmetic_eq_lem_18184 Z hl, mul_pow, ← polynomial_rings_eq_lem_2928]
    rw [show ((63 : ℕ) : ℂ) * (4 * (sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l') : ℂ)) = 252 * sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l') by push_cast; ring]
    rw [show (256 : ℂ) * sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l') = 4 * sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l') + 252 * sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l') by ring, matrix_linear_eq_lem_4958]
    ring
  · exact congrFun (core_arithmetic_eq_lem_7310 Z.absDef_314 a l') b

theorem polynomial_rings_exists_lem_520 (Z : AbelianHeightsBoundsNs2 c u k) (a : V (Fin g)) : ∃ p, coreArithmeticDef_2378 Z a (.inl p) ≠ 0 := by
  obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_634 Z a
  exact ⟨(i, i), by simpa [coreArithmeticDef_2378] using hi⟩

theorem polynomial_rings_eq_lem_4646 (Z : AbelianHeightsBoundsNs2 c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ p, coreArithmeticDef_2378 Z a (.inl p) = μ * coreArithmeticDef_2378 Z b (.inl p)) : Z.cover a = Z.cover b := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := core_arithmetic_exists_lem_634 Z b
  have h_eq_hyp_1068 : Z.artin_galois_prop_lem_18 J a ≠ 0 := by
    intro z
    obtain ⟨I, hI⟩ := core_arithmetic_exists_lem_634 Z a
    have e₁ := h (J, J)
    have e₂ := h (I, I)
    simp only [coreArithmeticDef_2378, Sum.elim_inl, z, zero_mul] at e₁ e₂
    have μ₀ : μ = 0 := by
      rcases mul_eq_zero.1 e₁.symm with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 (mul_eq_zero.1 h' |>.resolve_left matrix_eq_zero_lem_168)) matrix_eq_zero_lem_168
    rw [μ₀, zero_mul] at e₂
    exact hI (by simpa using e₂)
  refine core_arithmetic_eq_lem_4538 Z (μ := μ * Z.artin_galois_prop_lem_18 J b ^ 63 / Z.artin_galois_prop_lem_18 J a ^ 63) fun I => ?_
  have e := h (I, J)
  simp only [coreArithmeticDef_2378, Sum.elim_inl] at e
  field_simp
  linear_combination e

theorem polynomial_rings_ne_zero_lem_270 (Z : AbelianHeightsBoundsNs2 c u k) {φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers)))}
    (mor : ∀ σ P, (φ σ P).artinGaloisDef_16 = specMap (σ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    {a a' : V (Fin g)} (h : φ ⟨σ, CoreArithmeticNs3620.J.MatrixLinearNs1932.abs_exists_lem hσ⟩ (Z.cover a) = Z.cover a') :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p, σ (coreArithmeticDef_2378 Z a (.inl p)) = μ * coreArithmeticDef_2378 Z a' (.inl p) := by
  have core_arithmetic_exists_lem_1016 {x x'} (h : φ ⟨σ, CoreArithmeticNs3620.J.MatrixLinearNs1932.abs_exists_lem hσ⟩ (Z.cover x) = Z.cover x') : Z.ConvexMeasureNs1152 σ x x' :=
    (congrArg ArtinGaloisNs1088.artinGaloisDef_16 h).symm.trans (mor _ _)
  have hn : φ ⟨σ, CoreArithmeticNs3620.J.MatrixLinearNs1932.abs_exists_lem hσ⟩ (Z.cover (-a)) = Z.cover (-a') := by rw [map_neg, map_neg, h, map_neg]
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := schemes_curves_ne_zero_lem_88 Z (core_arithmetic_exists_lem_1016 h)
  obtain ⟨κ', h_step_hyp_24780, hκ'⟩ := schemes_curves_ne_zero_lem_88 Z (core_arithmetic_exists_lem_1016 hn)
  refine ⟨(κ * κ') ^ 128, pow_ne_zero _ (mul_ne_zero inf_place_fld_8 h_step_hyp_24780), fun p => ?_⟩
  simp only [coreArithmeticDef_2378, Sum.elim_inl, AbelianHeightsBoundsNs2.artin_galois_prop_lem_18, map_mul, map_pow, hκ, hκ']
  ring

theorem sum_le_lem_96 (Z : AbelianHeightsBoundsNs2 c u k)
    {φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers)))} (ga : CoreArithmeticNs3620.J.PolynomialRingsNs2238 Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).artinGaloisDef_16 = specMap (σ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ w : V (Fin g) → MatrixLinearNs1568 (Fin g) 4 → ℂ, Continuous w ∧
      (∀ l, Z.cover l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a) ∧
      ∀ a a', φ ⟨σ, CoreArithmeticNs3620.J.MatrixLinearNs1932.abs_exists_lem hσ⟩ (Z.cover a) = Z.cover a' →
        ∃ c : ℂ, (fun b => σ (suppCoeffDef 4 Z.Ω (4 • a) b)) = c • w (4 • a') := by
  classical
  set τ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) := ⟨σ, CoreArithmeticNs3620.J.MatrixLinearNs1932.abs_exists_lem hσ⟩ with hτ
  have pre (a' : V (Fin g)) : ∃ a, φ τ (Z.cover a) = Z.cover a' := by
    obtain ⟨a, _, h⟩ := (CoreArithmeticNs3620.J.MatrixLinearNs1932.matrix_linear_exists_lem_1026 ga hσ a').2
    exact ⟨a, h⟩
  choose a₀ ha₀ using pre
  choose μ hμ₀ hμ using fun a' => polynomial_rings_ne_zero_lem_270 Z mor hσ (ha₀ a')
  let J : V (Fin g) → CoreArithmeticStruct238 g m → ℂ := fun a' i => (μ a')⁻¹ * σ (coreArithmeticDef_2378 Z (a₀ a') i)
  have h_eq_hyp_5134 (a' p) : J a' (.inl p) = coreArithmeticDef_2378 Z a' (.inl p) := by
    simp only [J, hμ, ← mul_assoc, inv_mul_cancel₀ (hμ₀ a'), one_mul]
  have gen (a a') (h : φ τ (Z.cover a) = Z.cover a') : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ i, σ (coreArithmeticDef_2378 Z a i) = ν * J a' i := by
    have hl : Z.cover (a - a₀ a') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact CoreArithmeticNs3620.J.MatrixLinearNs1932.inj τ (h.trans (ha₀ a').symm)
    refine ⟨σ (ex (256 * sym (a₀ a') (a - a₀ a'))) * μ a', mul_ne_zero ((map_ne_zero σ).2 (matrix_linear_ne_zero_lem_362 _)) (hμ₀ a'),
      fun i => ?_⟩
    have e := congrFun (polynomial_rings_eq_lem_2222 Z hl (a₀ a')) i
    rw [show a₀ a' + (a - a₀ a') = a by abel, Pi.smul_apply, smul_eq_mul] at e
    simp only [J, e, map_mul]
    field_simp [hμ₀ a']
  have h_eq_zero_hyp_92 (l) (hl : Z.cover l = 0) (a') : J (a' + l) = ex (256 * sym a' l) • J a' := by
    have h : φ τ (Z.cover (a₀ (a' + l))) = Z.cover a' := by rw [ha₀, map_add, hl, add_zero]
    obtain ⟨ν, -, hν⟩ := gen _ _ h
    have e₁ (i) : J (a' + l) i = ((μ (a' + l))⁻¹ * ν) * J a' i := by
      change (μ (a' + l))⁻¹ * σ (coreArithmeticDef_2378 Z (a₀ (a' + l)) i) = _
      rw [hν]
      ring
    obtain ⟨p, hp⟩ := polynomial_rings_exists_lem_520 Z a'
    have e₂ := e₁ (.inl p)
    rw [h_eq_hyp_5134, h_eq_hyp_5134, congrFun (polynomial_rings_eq_lem_2222 Z hl a') (.inl p), Pi.smul_apply, smul_eq_mul] at e₂
    have e₃ : (μ (a' + l))⁻¹ * ν = ex (256 * sym a' l) := (mul_right_cancel₀ hp e₂).symm
    funext i
    rw [e₁, e₃]
    rfl
  let S : Set (CoreArithmeticStruct238 g m → ℂ) := ⋂ (P : MvPolynomial (CoreArithmeticStruct238 g m) ℂ)
    (_ : ∀ a (c : ℂ), MvPolynomial.eval (c • coreArithmeticDef_2378 Z a) P = 0), {v | MvPolynomial.eval v (P.map (σ : ℂ →+* ℂ)) = 0}
  have ev (y : CoreArithmeticStruct238 g m → ℂ) (P : MvPolynomial (CoreArithmeticStruct238 g m) ℂ) :
      MvPolynomial.eval (fun i => σ (y i)) (P.map (σ : ℂ →+* ℂ)) = σ (MvPolynomial.eval y P) :=
    (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y P).symm
  have h_iff_hyp_16 (v) : v ∈ S ↔ ∃ (x : V (Fin g)) (d : ℂ), v = fun i => σ (d * coreArithmeticDef_2378 Z x i) := by
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro core_arithmetic_eq_lem_15176
      by_cases v₀ : v = 0
      · exact ⟨0, 0, by rw [v₀]; funext i; simp⟩
      have y₀ : (fun i => σ.symm (v i)) ≠ 0 := fun z => v₀ (funext fun i => by
        simpa using congrArg σ (congrFun z i))
      obtain ⟨x, d, hx⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_38 Z (fun l hl a => polynomial_rings_eq_lem_2222 Z hl a) (abs_eq_lem_1372 Z)
        (fun a z => (polynomial_rings_exists_lem_520 Z a).elim fun p hp => hp (congrFun z p)) y₀ fun P hP => by
          have e := ev (fun i => σ.symm (v i)) P
          simp only [RingEquiv.apply_symm_apply] at e
          rw [core_arithmetic_eq_lem_15176 P hP] at e
          exact (map_eq_zero_iff _ σ.injective).1 e.symm
      refine ⟨x, d, funext fun i => ?_⟩
      have := congrArg σ (congrFun hx i)
      simpa using this
    · rintro ⟨x, d, rfl⟩ P hP
      rw [show (fun i => σ (d * coreArithmeticDef_2378 Z x i)) = fun i => σ ((d • coreArithmeticDef_2378 Z x) i) from rfl, ev, hP, map_zero]
  have closed : IsClosed S := isClosed_iInter fun P => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  let G : V (Fin g) → ((Fin 4 → Fin m) × (Fin 4 → Fin m)) → ℂ := fun a' p => coreArithmeticDef_2378 Z a' (.inl p)
  let W : V (Fin g) → MatrixLinearNs1568 (Fin g) 4 → ℂ := fun a' b => J a' (.inr b)
  have elim (a') : Sum.elim (G a') (W a') = J a' := funext fun i => by
    rcases i with p | b
    · exact (h_eq_hyp_5134 a' p).symm
    · rfl
  have cont : Continuous W := by
    refine cont_prop_of_closed_lem_2 closed (fun v core_arithmetic_eq_lem_15176 d => ?_) (continuous_pi fun p => (abs_eq_lem_1372 Z (.inl p)).cont_eq_lem_16)
      (fun a' => ?_) (fun v core_arithmetic_eq_lem_15176 z => ?_) (fun a' v core_arithmetic_eq_lem_15176 => ?_)
    · obtain ⟨x, d', rfl⟩ := (h_iff_hyp_16 v).1 core_arithmetic_eq_lem_15176
      exact (h_iff_hyp_16 _).2 ⟨x, σ.symm d * d', funext fun i => by simp [mul_assoc]⟩
    · rw [elim, h_iff_hyp_16]
      exact ⟨a₀ a', σ.symm (μ a')⁻¹, funext fun i => by simp [J]⟩
    · obtain ⟨x, d, rfl⟩ := (h_iff_hyp_16 v).1 core_arithmetic_eq_lem_15176
      obtain ⟨p, hp⟩ := polynomial_rings_exists_lem_520 Z x
      have : d = 0 := by
        have := z p
        simp only [map_mul, mul_eq_zero, map_eq_zero_iff _ σ.injective] at this
        exact this.resolve_right hp
      funext i
      simp [this]
    · obtain ⟨x, d, hx⟩ := (h_iff_hyp_16 _).1 core_arithmetic_eq_lem_15176
      obtain ⟨x', hx'⟩ := ga.mem τ x
      obtain ⟨κ, inf_place_fld_8, hκ⟩ := polynomial_rings_ne_zero_lem_270 Z mor hσ hx'.symm
      have statement_type_bridge : Z.cover a' = Z.cover x' := polynomial_rings_eq_lem_4646 Z (μ := σ d * κ) fun p => by
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hκ] at this
        rw [this]
        ring
      obtain ⟨ν, -, hν⟩ := gen x a' (hx'.symm.trans statement_type_bridge.symm)
      have one : σ d * ν = 1 := by
        obtain ⟨p, hp⟩ := polynomial_rings_exists_lem_520 Z a'
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hν, h_eq_hyp_5134] at this
        exact mul_right_cancel₀ hp (by linear_combination this.symm)
      funext b
      have := congrFun hx (.inr b)
      simp only [Sum.elim_inr, map_mul, hν] at this
      rw [this, ← mul_assoc, one, one_mul]
  refine ⟨fun x => W ((4 : ℝ)⁻¹ • x), cont.comp (continuous_const_smul _), fun l hl a => ?_, fun a a' h => ?_⟩
  · have e : (4 : ℝ)⁻¹ • (a + 4 • l) = (4 : ℝ)⁻¹ • a + l := by
      rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    have s : (256 : ℂ) * sym ((4 : ℝ)⁻¹ • a) l = 16 * sym a (4 • l) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_10952, matrix_linear_eq_lem_4620]
      push_cast
      ring
    funext b
    simp only [W, e, h_eq_zero_hyp_92 l hl, Pi.smul_apply, smul_eq_mul, s]
  · obtain ⟨ν, -, hν⟩ := gen a a' h
    refine ⟨ν, funext fun b => ?_⟩
    have e : (4 : ℝ)⁻¹ • (4 • a') = a' := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    simp only [Pi.smul_apply, smul_eq_mul, W, e]
    exact hν (.inr b)

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638
