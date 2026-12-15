import Proofs.CoreArithmetic.MatrixLinearNs1452ExplicitInequalities
import Proofs.LinearRecurrence.MatrixLinearNs1452CardLe464
import Proofs.CoreArithmetic.CoreArithmeticNs1206CoreArithmeticEqPart5

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PureShimuraBounds.MatrixLinearNs1452 (CombinatoricsGraphNs618 Sc core_arithmetic_le_lem_3978 core_arithmetic_exists_lem_1098 matrix_linear_exists_lem_214)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing MvPolynomial
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.matrix_card_le_lem_24 {n l : ℕ} (H : ArtinGaloisNs1828 n l) (σ : Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinear R₀) (sz : Sc R₀ H.L) : ∃ c ≤ CombinatoricsGraphNs618 R₀ 5, 0 < c ∧ ∀ _ : ArtinGaloisFramesNs l,
    ∃ 𝒬 : Finset (MvPolynomial (Fin n) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 R₀ 3) ∧ ∀ (k : Type) [Field k], ConvexMeasureSitesNs2 c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : IsPolynomialRingsEqPred490 _ k,
    SchemesCurvesNs156 H y → SchemesCurvesNs156 H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y := by
  have hT := core_arithmetic_le_lem_3978 hR sz
  classical
  obtain ⟨c1, _, c0, h1⟩ := matrix_linear_exists_lem_214 σ hR sz
  obtain ⟨c2, _, -, h2⟩ := core_arithmetic_exists_lem_1098 σ sz hT.1
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : IsPolynomialRingsEqPred490 n k, ∃ t, CoreArithmeticNs42 H y t := fun k _ _ u y =>
    let ⟨γ, δ, polynomial_rings_eq_lem_3886⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.core_arithmetic_exists_lem_336 δ (polynomial_rings_eq_lem_3886 ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have h_det_ne_zero_hyp_26 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom h_det_ne_zero_hyp_26.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((core_arithmetic_eq_lem_13012 _ _ _).trans (ht.matrix_linear_eq_of_mvpoly_poly_lem_8 h_det_ne_zero_hyp_26 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := core_arithmetic_eq_lem_13012 (integralClosure A K).val.toRingHom (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact linear_recurrence_eq_lem_186 j t ▸ e ▸ ht.int _ h_det_ne_zero_hyp_26.toArtinGaloisNs636 b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : IsPolynomialRingsEqPred490 n k) s, CoreArithmeticNs42 H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_eq_lem_24842 (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := linear_recurrence_eq_of_inj_lem (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (mvpoly_poly_eq_lem_1986 _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using polynomial_rings_eq_lem_4406 (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := CoreArithmeticNs42.val δ (y := β' ∘ X) (by
      have := ht.map e h_det_ne_zero_hyp_26.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have matrix_linear_le_lem_2088 := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at matrix_linear_le_lem_2088
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (ConvexMeasureNs736 (σ.linear_recurrence_eq_lem_390 (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, core_arithmetic_eq_lem_13012, core_arithmetic_eq_lem_13012, t1]), core_arithmetic_eq_lem_13012, core_arithmetic_eq_lem_13012]
    exact (hs.map lam (h2 k u).1.two).matrix_linear_eq_of_mvpoly_poly_lem_8 (γ.map (residue O)) matrix_linear_le_lem_2088
  refine ⟨c1 + c2, by omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, PureShimuraBounds.MatrixLinearNs1452.linear_recurrence_prop_of_mvpoly_poly_lem_14 σ sz hR (ex ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit)
    (key ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit), fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (matrix_surj_le_lem φ γ.two ((matrix_linear_eq_lem_10742 γ.two).le hg)), by
      rwa [← mulVec_mulVec, matrix_ne_zero_lem_2]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.sum_exists_lem_214 (y := y) a
  obtain ⟨s', hs'⟩ := σ.sum_exists_lem_214 (y := y') a'
  obtain ⟨ω, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := linear_recurrence_exists_lem_108 (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.abs_exists_lem_236 (Λ := ⊤) (by simpa using matrix_linear_le_lem_2040)
  obtain ⟨g', -, coreArithmeticDef_2204, -⟩ := γ.matrix_linear_exists_lem_162 g1
  refine ⟨g, γ.core_arithmetic_mem_lem_774 ⟨g1, w, g2, by simpa using matrix_linear_le_lem_2040⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [matrix_linear_eq_lem_7996, (γ.matrix_linear_le_lem_1216 g1).1.matrix_linear_eq_lem_11628 coreArithmeticDef_2204, hs, hs', show g * matrix_linear_le_lem_12 H s = matrix_linear_le_lem_12 H s' * g from Matrix.ext fun p q => ?_, mul_assoc, coreArithmeticDef_2204, mul_one, sub_self]
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (polynomial_rings_le_lem_1078 _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]
end PureShimura.MatrixLinearNs1452
namespace PureShimura.MatrixLinearNs2048
open Matrix
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem)
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.matrix_linear_mem_lem_1294 {N l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) (hs : MatrixLinearNs1452.Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinear R₀) (sz : PureShimuraBounds.MatrixLinearNs1452.Sc R₀ H.L) : ∃ c ≤ PureShimuraBounds.MatrixLinearNs1452.CombinatoricsGraphNs618 R₀ 3, ∀ (k : Type) [Field k] [IsAlgClosed k],
    MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring k) → ∀ ψ : CoreArithmeticNs1920 N k, Lie.MatrixLinearNs34 H.L ψ → (∀ y, MatrixLinearNs1452.SchemesCurvesNs156 H y → ψ *ᵥ y = y) → ψ ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring k) := by
  obtain ⟨c, b, -, c1⟩ := PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_exists_lem_1098 hs sz (PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_le_lem_5504 hR)
  refine ⟨c, b, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.matrixDef_8
  refine MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.matrix_linear_exists_lem_1250 {N l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) (hs : MatrixLinearNs1452.Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinear R₀) (sz : PureShimuraBounds.MatrixLinearNs1452.Sc R₀ H.L) :
    ∃ c ≤ PureShimuraBounds.MatrixLinearNs1452.CombinatoricsGraphNs618 R₀ 3, ∀ (k : Type) [Field k], MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : CoreArithmeticNs1920 N k),
      g ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring k) → IsMatrixLinearNeZeroPred66 H μ g → g ∈ MatrixLinearNs1452.G H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, _ : c1 ≤ PureShimuraBounds.MatrixLinearNs1452.CombinatoricsGraphNs618 R₀ 3, -, hc1⟩ := PureShimuraBounds.MatrixLinearNs1452.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ PureShimuraBounds.MatrixLinearNs1452.CombinatoricsGraphNs618 R₀ 3, -, norm_le_lem_26⟩ := PureShimuraBounds.MatrixLinearNs1452.matrix_linear_mem_of_mvpoly_poly_lem_134 N l H hs R₀ hR sz
  refine ⟨max c1 c2, by omega, fun k _ h_step_hyp_7150 μ g hg hgr => ?_⟩
  have coreArithmeticDef_1986 := matrix_linear_eq_lem_7236 (le_max_left _ _) h_step_hyp_7150
  have h_step_hyp_58988 := matrix_linear_eq_lem_7236 (le_max_right _ _) h_step_hyp_7150
  obtain ⟨-, val_fld_2938, hx1⟩ := hc1 ⊤ k ⊤ coreArithmeticDef_1986
  obtain ⟨-, h_step_hyp_8710, -⟩ := hc1 (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) k ⊤ coreArithmeticDef_1986
  obtain ⟨h_eq_hyp_7476, -, g', -, hgg'⟩ := val_fld_2938 g hg
  have diff_det_eq_of_matrix_lem_6 : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, h_norm_hyp_92⟩ := (norm_le_lem_26 ⊤ k h_step_hyp_58988 μ g h_eq_hyp_7476).2 inferInstance hg (matrix_linear_prop_of_det_lem_12 μ g hgr diff_det_eq_of_matrix_lem_6)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, MatrixLinearNs1452.x H i a * MatrixLinearNs1452.x H i b = MatrixLinearNs1452.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_val_hyp_144⟩ := matrix_linear_exists_lem_1512 hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp h_val_hyp_144
  obtain ⟨-, -, m', hm', hmm'⟩ := h_step_hyp_8710 m hm
  have h_step_hyp_44018 : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have h_step_hyp_9376 : IsMatrixLinearNeZeroPred66 H μ m' := (matrix_linear_ne_zero_lem_438 ⊤ m' hm').2
  have h_val_hyp_196 : IsMatrixLinearNeZeroPred46 H (-μ) (u - 1) := matrix_linear_prop_lem_1308 ⊤ ⊤ (-μ) u hu
  have h_step_hyp_25710 : IsMatrixLinearNeZeroPred46 H μ (v - 1) := matrix_linear_prop_lem_1308 ⊤ ⊤ μ v core_arithmetic_eq_lem_15176
  have h_step_hyp_60740 : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [h_norm_hyp_92]; simp only [mul_assoc]
  have h_step_hyp_35936 : IsMatrixLinearNeZeroPred46 H μ (g * (v - 1) * m') := matrix_eq_lem_1190 (matrix_eq_lem_144 hgr h_step_hyp_25710) h_step_hyp_9376
  have e : u = g * m' + g * (v - 1) * m' := by rw [h_step_hyp_60740]; noncomm_ring
  have hg' : IsMatrixLinearNeZeroPred66 H μ (g * m') := matrix_eq_lem_858 hgr h_step_hyp_9376
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := h_val_hyp_196 i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := h_step_hyp_35936 i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, h_step_hyp_44018, mul_one]
  rw [this]; exact hm
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.matrix_linear_exists_lem_44 {N l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) (hs : MatrixLinearNs1452.Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinear R₀) (sz : PureShimuraBounds.MatrixLinearNs1452.Sc R₀ H.L) :
    ∃ c ≤ PureShimuraBounds.MatrixLinearNs1452.CombinatoricsGraphNs618 R₀ 7, ∃ 𝒬 : Finset (MvPolynomial (Fin N) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 R₀ 3) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k], MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring k) → ∀ g : CoreArithmeticNs1920 N k,
        (g ∈ MatrixLinearNs1452.G H ⊤ ⊤ ↔ Lie.MatrixLinearNs34 H.L g ∧ ∀ Q ∈ 𝒬, artin_galois_le_lem_2234 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, _ : c1 ≤ PureShimuraBounds.MatrixLinearNs1452.CombinatoricsGraphNs618 R₀ 3, -, hc1⟩ := PureShimuraBounds.MatrixLinearNs1452.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ PureShimuraBounds.MatrixLinearNs1452.CombinatoricsGraphNs618 R₀ 7, -, norm_le_lem_26⟩ := PureShimuraBounds.MatrixLinearNs1452.polynomial_rings_eq_lem_90 N l H hs R₀ hR sz
  obtain ⟨matrix_linear_eq_lem_12938, _, -, hc3⟩ := PureShimuraBounds.MatrixLinearNs1452.matrix_card_le_lem_24 H hs hR sz
  obtain ⟨combinatoricsGraphDef_634, _ : combinatoricsGraphDef_634 ≤ PureShimuraBounds.MatrixLinearNs1452.CombinatoricsGraphNs618 R₀ 4, -, h_eq_hyp_1426⟩ := PureShimuraBounds.MatrixLinearNs1452.combinatorics_graph_exists_lem_480 N l H hs R₀ hR sz
  obtain ⟨combinatoricsGraphDef_290, _, h_eq_hyp_3754⟩ := PureShimuraBounds.MatrixLinearNs1452.matrix_linear_mem_lem_1294 H hs hR sz
  obtain ⟨𝒟, h_step_hyp_12484, h_step_hyp_27998⟩ := norm_le_lem_26 ⊤
  obtain ⟨𝒬, h_step_hyp_49640, val_fld_2712⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max matrix_linear_eq_lem_12938 combinatoricsGraphDef_634)) combinatoricsGraphDef_290, by have := PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_le_lem_3978 hR sz; omega, 𝒬, h_step_hyp_49640, fun k _ _ h_step_hyp_7150 g => ?_⟩
  have coreArithmeticDef_1986 : MatrixLinearNs1452.ConvexMeasureSitesNs2 c1 (⊤ : Subring k) := matrix_linear_eq_lem_7236 (by omega) h_step_hyp_7150
  have h_step_hyp_58988 : MatrixLinearNs1452.ConvexMeasureSitesNs2 c2 (⊤ : Subring k) := matrix_linear_eq_lem_7236 (by omega) h_step_hyp_7150
  have h_step_hyp_54840 : MatrixLinearNs1452.ConvexMeasureSitesNs2 matrix_linear_eq_lem_12938 (⊤ : Subring k) := matrix_linear_eq_lem_7236 (by omega) h_step_hyp_7150
  have h_step_hyp_31680 : MatrixLinearNs1452.ConvexMeasureSitesNs2 combinatoricsGraphDef_634 (⊤ : Subring k) := matrix_linear_eq_lem_7236 (by omega) h_step_hyp_7150
  have tensor_liouville_eq_zero_of_submodule_lem : MatrixLinearNs1452.ConvexMeasureSitesNs2 combinatoricsGraphDef_290 (⊤ : Subring k) := matrix_linear_eq_lem_7236 (by omega) h_step_hyp_7150
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ coreArithmeticDef_1986
  obtain ⟨h_ne_zero_hyp_738, h_le_hyp_4876⟩ := val_fld_2712 k h_step_hyp_54840
  have h_le_hyp_2732 : ∀ h ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => h_ne_zero_hyp_738 Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (mvpoly_poly_iff_lem_102 g Q).mpr (h_le_hyp_2732 g hg Q hQ)⟩
  rintro ⟨h_eq_hyp_7476, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (mvpoly_poly_iff_lem_102 g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, IsCoreArithmeticLePred110, h_le_hyp_916, e⟩, -⟩ := (h_step_hyp_27998 k h_step_hyp_58988 g).mp h_eq_hyp_7476
  rw [hKG] at h_le_hyp_916
  obtain ⟨-, -, h_le_hyp_7074, hkk', h_step_hyp_38962⟩ := hG IsCoreArithmeticLePred110 h_le_hyp_916
  have h_le_hyp_2560 : h_le_hyp_7074 * IsCoreArithmeticLePred110 = 1 := mul_eq_one_comm.mp h_step_hyp_38962
  set φ := g * h_le_hyp_7074 with hφ
  have hφg : φ * IsCoreArithmeticLePred110 = g := by rw [hφ, mul_assoc, h_le_hyp_2560, mul_one]
  have h_step_hyp_54646 : Lie.MatrixLinearNs34 H.L φ := matrix_linear_prop_lem_290 h_eq_hyp_7476 (hG h_le_hyp_7074 hkk').1
  have h_step_hyp_62598 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q h_eq_hyp_5318 y
    rw [hφ, ← mulVec_mulVec, hQ' Q h_eq_hyp_5318, h_le_hyp_2732 h_le_hyp_7074 hkk' Q h_eq_hyp_5318]
  obtain ⟨b, -, hb⟩ := h_step_hyp_58988
  have h_step_hyp_50470 : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, h_step_hyp_38962, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have h_ne_zero_hyp_1408 : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [h_step_hyp_50470] at hij
    refine h_step_hyp_12484 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, h_step_hyp_4688, h_mem_hyp_2676⟩ := (h_eq_hyp_1426 ⊤ k h_step_hyp_31680).2.2
  have matrix_linear_exists_lem_288 : ∀ y, MatrixLinearNs1452.SchemesCurvesNs156 H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, h_le_hyp_9900, hw⟩ := h_le_hyp_4876 y (φ *ᵥ y) hy (matrix_linear_prop_lem_986 hs φ h_ne_zero_hyp_1408 y hy) fun P hP => (h_step_hyp_62598 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := h_mem_hyp_2676 w h_le_hyp_9900
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, matrix_linear_eq_lem_5818 ⊤ t ht y hy]⟩
  set P : CoreArithmeticNs1920 N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, MatrixLinearNs1452.SchemesCurvesNs156 H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have h_step_hyp_38010 : ∀ y, MatrixLinearNs1452.SchemesCurvesNs156 H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, h_step_hyp_55420⟩ : ∃ w ∈ 𝒩, ∀ y, MatrixLinearNs1452.SchemesCurvesNs156 H y → φ *ᵥ y = w *ᵥ y := by
    by_contra coeff_ne_zero_of_val_lem
    push_neg at coeff_ne_zero_of_val_lem
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, h_ne_zero_hyp_1830⟩ := coeff_ne_zero_of_val_lem w.1 w.2
      apply h_ne_zero_hyp_1830
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, h_step_hyp_38010 y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := matrix_linear_exists_lem_288 (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have h_mem_hyp_2178 : w₀ ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring k) := (h_step_hyp_4688 hw₀).1
  obtain ⟨h_step_hyp_7832, -, w₀', h_step_hyp_36344, h_step_hyp_12076⟩ := hG w₀ h_mem_hyp_2178
  have h_step_hyp_23354 : w₀' * w₀ = 1 := mul_eq_one_comm.mp h_step_hyp_12076
  have hψ : w₀' * φ ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring k) := by
    refine h_eq_hyp_3754 k tensor_liouville_eq_zero_of_submodule_lem (w₀' * φ) (matrix_linear_prop_lem_290 (hG w₀' h_step_hyp_36344).1 h_step_hyp_54646) fun y hy => ?_
    rw [← mulVec_mulVec, h_step_hyp_55420 y hy, mulVec_mulVec, h_step_hyp_23354, one_mulVec]
  have : g = w₀ * (w₀' * φ) * IsCoreArithmeticLePred110 := by rw [← mul_assoc, h_step_hyp_12076, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem h_mem_hyp_2178 hψ) h_le_hyp_916
end PureShimura.MatrixLinearNs2048
