import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.MatrixLinear.WittSubspaceNs1056PolynomialRingsNe
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.MatrixLinearNs62
open Matrix Filter Topology
open SchemesCurvesNs286.T (MatrixLinearNs948 coreArithmeticDef_20)
variable {g : ℕ} {ι G : Type} [Fintype ι] [AddCommGroup G] {Λ : AddSubgroup (Fin g → ℂ)}

omit [Fintype ι] in
theorem polynomial_rings_eq_lem_86 (k : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) {A B : (Fin g → ℂ) → ι → ℂ} (dA : Differentiable ℂ A) (h_le_hyp_2858 : Differentiable ℂ B) (n : ∀ z, B z ≠ 0)
    (t : ∀ z (m : ℕ), m ≠ 0 → m • z ∈ Λ → ∃ c : ℂ, A z = c • B z)
    (p : ∀ l ∈ Λ, ∀ z, ∃ χ χ' β : ℂ, ‖χ‖ = 1 ∧ ‖χ'‖ = 1 ∧ A (z + l) = (χ * β) • A z ∧ B (z + l) = (χ' * β) • B z) : ∃ c : ℂ, ∀ z, A z = c • B z := by
  obtain ⟨⟨C, c1, c2⟩, de⟩ := WittSubspaceNs1056.polynomial_rings_ne_zero_of_matrix_abs_lem k
  have a := differentiable_pi.1 dA
  have b := differentiable_pi.1 h_le_hyp_2858
  have polynomial_rings_eq_lem : ∀ i j z, A z i * B z j = A z j * B z i := fun i j => congrFun (Continuous.ext_on de ((a i).continuous.mul (b j).continuous)
    ((a j).continuous.mul (b i).continuous) fun z ⟨m, m0, h⟩ => by
      obtain ⟨c, e⟩ := t z m m0 h
      simp only [e, Pi.smul_apply, smul_eq_mul]
      ring)
  choose j hj using fun z => Function.ne_iff.1 (n z)
  obtain ⟨c, e⟩ : ∃ c : (Fin g → ℂ) → ℂ, ∀ z i, A z i = c z * B z i :=
    ⟨fun z => A z (j z) / B z (j z), fun z i => by rw [div_mul_eq_mul_div, eq_div_iff (hj z), polynomial_rings_eq_lem]⟩
  have supp_coeff_eq_lem_16 : Differentiable ℂ c := fun z => (((a (j z)) z).mul (((b (j z)) z).inv (hj z))).congr_of_eventuallyEq
    (((b (j z)).continuous.continuousAt.eventually_ne (hj z)).mono fun y o => ((mul_inv_eq_iff_eq_mul₀ o).2 (e y _)).symm)
  have pc : ∀ l ∈ Λ, ∀ z, ‖c (z + l)‖ = ‖c z‖ := fun l m z => by
    obtain ⟨χ, χ', β, h1, h2, h3, h4⟩ := p l m z
    have h_ne_zero_hyp_1158 : β ≠ 0 := fun o => n (z + l) (by rw [h4, o, mul_zero, zero_smul])
    have h5 := e (z + l) (j z)
    rw [h3, h4, Pi.smul_apply, Pi.smul_apply, e z, smul_eq_mul, smul_eq_mul] at h5
    have core_arithmetic_eq_lem_23628 : c (z + l) * χ' = c z * χ := mul_right_cancel₀ (mul_ne_zero h_ne_zero_hyp_1158 (hj z)) (by linear_combination -h5)
    simpa [h1, h2] using congrArg norm core_arithmetic_eq_lem_23628
  obtain ⟨K, hK⟩ := c1.exists_bound_of_continuousOn supp_coeff_eq_lem_16.continuous.continuousOn
  have IsMvpolyPolyCardExistsPred10 : Bornology.IsBounded (Set.range c) := isBounded_iff_forall_norm_le.2 ⟨K, by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, m, o⟩ := c2 z
    rw [← add_sub_cancel w z, pc _ o]
    exact hK w m⟩
  exact ⟨c 0, fun z => funext fun i => (e z i).trans (by rw [supp_coeff_eq_lem_16.apply_eq_apply_of_bounded IsMvpolyPolyCardExistsPred10 z 0]; rfl)⟩

theorem matrix_linear_eq_lem_120 {k : Type} [Field k] (e : k →+* ℂ) (M : Matrix ι ι k) (y : ι → k) : M.map e *ᵥ (e ∘ y) = e ∘ (M *ᵥ y) :=
  funext fun i => (RingHom.map_mulVec e M y i).symm

omit [Fintype ι] in
theorem matrix_linear_le_lem_2338 {k : Type} [Field k] (e : k →+* ℂ) (c : k) (y : ι → k) : e ∘ (c • y) = e c • (e ∘ y) := funext fun i => map_mul e c (y i)

theorem matrixLinearDef_510 (M : Matrix ι ι ℂ) {f : (Fin g → ℂ) → ι → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun z => M *ᵥ f z :=
  (LinearMap.toContinuousLinearMap M.mulVecLin).differentiable.comp h

theorem complex_analytic_eq_lem_252 {k : Type} [Field k] (e : k →+* ℂ) (M : Matrix ι ι ℂ) {w : ℂ} (h : w ≠ 0) : ∃ (r : ℂ → k) (N : Matrix ι ι k), r w = 1 ∧
    ∀ (x y : ι → k) (c : ℂ), M *ᵥ (e ∘ x) = c • (e ∘ y) → N *ᵥ x = r c • y := by
  let _ := e.toAlgebra
  obtain ⟨r, hr⟩ := Module.Projective.exists_dual_eq_one k h
  have q : ∀ (a : ℂ) (b : k), r (a * e b) = r a * b := fun a b => by
    rw [mul_comm, mul_comm (r a)]
    exact r.map_smul b a
  refine ⟨r, M.map r, hr, fun x y c o => funext fun i => ?_⟩
  simpa only [mulVec, dotProduct, map_sum, Function.comp_apply, q, Pi.smul_apply, smul_eq_mul, map_apply] using congrArg r (congrFun o i)

variable {e : Q →+* ℂ} {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → ι → ℂ} {x : G → ι → Q}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 (b : Base Λ u) (matrix_linear_eq_zero_of_norm_lem_2 : MatrixLinearNs948 Λ H ϑ) (n : ∀ z, ϑ z ≠ 0) (v : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ x a)) (J : Matrix ι ι Q)
    (mvpolyPolyDef_950 : ∀ a, ConvexMeasureNs1122 (x (-a)) (J *ᵥ x a)) (core_arithmetic_eq_lem_9840 : ∀ a, 2 • a = 0 → J *ᵥ x a = x a) :
    ∀ l ∈ Λ, ∀ z, ϑ (z + l) = Complex.exp (Real.pi * (coreArithmeticDef_20 H z l + coreArithmeticDef_20 H l l / 2)) • ϑ z := by
  obtain ⟨c, h⟩ := polynomial_rings_eq_lem_86 b.polynomial_rings_ne_zero_of_matrix_abs_lem.2 (matrixLinearDef_510 (J.map e) matrix_linear_eq_zero_of_norm_lem_2.diff) (B := fun z => ϑ (-z)) (matrix_linear_eq_zero_of_norm_lem_2.diff.comp differentiable_id.neg) (fun z => n _) (fun z m m0 o => by
    obtain ⟨a, p⟩ := b.tor z m m0 o
    obtain ⟨c1, e1⟩ := v z a p
    obtain ⟨c2, e2⟩ := v (-z) (-a) (neg_mem p)
    obtain ⟨matrix_linear_eq_lem_12938, -, matrix_linear_eq_lem_9940⟩ := mvpolyPolyDef_950 a
    rw [matrix_linear_eq_lem_9940, matrix_linear_le_lem_2338, smul_smul] at e2
    have c0 : c2 * e matrix_linear_eq_lem_12938 ≠ 0 := fun o => n (-z) (by rw [e2, o, zero_smul])
    exact ⟨c1 / (c2 * e matrix_linear_eq_lem_12938), by rw [e1, e2, mulVec_smul, matrix_linear_eq_lem_120, smul_smul, div_mul_cancel₀ _ c0]⟩) fun l m z => by
      obtain ⟨χ, h1, h2⟩ := matrix_linear_eq_zero_of_norm_lem_2.convex_measure_exists_lem_240 l m
      obtain ⟨χ', h3, h4⟩ := matrix_linear_eq_zero_of_norm_lem_2.convex_measure_exists_lem_240 (-l) (neg_mem m)
      refine ⟨χ, χ', _, h1, h3, by rw [h2, mulVec_smul], ?_⟩
      rw [neg_add, h4]
      simp [coreArithmeticDef_20, mulVec_neg]
  have f : ∀ z, 2 • z ∈ Λ → ϑ z = c • ϑ (-z) := fun z o => by
    obtain ⟨a, p⟩ := b.tor z 2 two_ne_zero o
    obtain ⟨c1, e1⟩ := v z a p
    have q := sub_mem (nsmul_mem p 2) ((b.ker.1 _).2 o)
    rw [Prod.smul_mk, Prod.mk_sub_mk, sub_self, sub_zero] at q
    rw [← h, e1, mulVec_smul, matrix_linear_eq_lem_120, core_arithmetic_eq_lem_9840 a (b.ker.2 _ q)]
  have c1 : (1 : ℂ) = c := smul_left_injective ℂ (n 0) (by simpa using f 0 (by simp))
  intro l m z
  obtain ⟨χ, -, h2⟩ := matrix_linear_eq_zero_of_norm_lem_2.convex_measure_exists_lem_240 l m
  obtain ⟨w, rfl⟩ : ∃ w, l = w + w := ⟨(1 / 2 : ℂ) • l, by rw [← add_smul, add_halves, one_smul]⟩
  have h3 := h2 (-w)
  have h4 : coreArithmeticDef_20 H (-w) (w + w) + coreArithmeticDef_20 H (w + w) (w + w) / 2 = 0 := by
    simp only [coreArithmeticDef_20, mulVec_neg, mulVec_add, dotProduct_neg, dotProduct_add]
    ring
  rw [h4, mul_zero, Complex.exp_zero, mul_one, neg_add_cancel_left, f w (by rwa [two_nsmul])] at h3
  rw [h2, ← smul_left_injective ℂ (n _) h3, ← c1, one_mul]

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (b : Base Λ u) (matrix_linear_eq_zero_of_norm_lem_2 : MatrixLinearNs948 Λ H ϑ) (n : ∀ z, ϑ z ≠ 0) (v : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ x a)) {B : (Fin g → ℂ) → ι → ℂ} {y : G → ι → Q}
    (h_le_hyp_2858 : Differentiable ℂ B) (n' : ∀ z, B z ≠ 0) (v' : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, B z = c • (e ∘ y a)) (M : Matrix ι ι ℂ) (h : ∀ z, B z = M *ᵥ ϑ z) :
    ∃ N : Matrix ι ι Q, ∀ a, ConvexMeasureNs1122 (y a) (N *ᵥ x a) := by
  have k : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ M *ᵥ (e ∘ x a) = κ • (e ∘ y a) := fun a => by
    obtain ⟨z, p⟩ := b.combinatorics_graph_eq_lem_462 a
    obtain ⟨c1, e1⟩ := v z a p
    obtain ⟨c2, e2⟩ := v' z a p
    have matrix_linear_le_lem_2040 : c1 ≠ 0 := fun o => n z (by rw [e1, o, zero_smul])
    have polynomial_rings_le_lem_1078 : c2 ≠ 0 := fun o => n' z (by rw [e2, o, zero_smul])
    exact ⟨c1⁻¹ * c2, mul_ne_zero (inv_ne_zero matrix_linear_le_lem_2040) polynomial_rings_le_lem_1078, by rw [mul_smul, ← e2, h, e1, mulVec_smul, inv_smul_smul₀ matrix_linear_le_lem_2040]⟩
  choose κ h_ne_zero_hyp_520 hκ using k
  obtain ⟨r, N, r1, r2⟩ := complex_analytic_eq_lem_252 e M (h_ne_zero_hyp_520 0)
  have q : ∀ z a, (z, a) ∈ u → N.map e *ᵥ ϑ z = (e (r (κ a)) / κ a) • B z := fun z a p => by
    obtain ⟨c1, e1⟩ := v z a p
    rw [h, e1, mulVec_smul, mulVec_smul, matrix_linear_eq_lem_120, r2 _ _ _ (hκ a), matrix_linear_le_lem_2338, hκ, smul_comm _ c1, smul_smul _ (κ a), div_mul_cancel₀ _ (h_ne_zero_hyp_520 a)]
  obtain ⟨c, hc⟩ := polynomial_rings_eq_lem_86 b.polynomial_rings_ne_zero_of_matrix_abs_lem.2 (matrixLinearDef_510 (N.map e) matrix_linear_eq_zero_of_norm_lem_2.diff) h_le_hyp_2858 n' (fun z m m0 o => (b.tor z m m0 o).elim fun a p => ⟨_, q z a p⟩) fun l m z => by
    obtain ⟨χ, h1, h2⟩ := matrix_linear_eq_zero_of_norm_lem_2.convex_measure_exists_lem_240 l m
    exact ⟨χ, χ, _, h1, h1, by rw [h2, mulVec_smul], by rw [h, h, h2, mulVec_smul]⟩
  have w : ∀ a, e (r (κ a)) / κ a = c := fun a => (b.combinatorics_graph_eq_lem_462 a).elim fun z p => smul_left_injective ℂ (n' z) ((q z a p).symm.trans (hc z))
  refine ⟨N, fun a => ?_⟩
  have o : r (κ a) ≠ 0 := fun o => by
    have := (w 0).trans (w a).symm
    rw [r1, o, map_one, map_zero, zero_div] at this
    exact one_div_ne_zero (h_ne_zero_hyp_520 0) this
  exact ⟨(r (κ a))⁻¹, inv_ne_zero o, by rw [r2 _ _ _ (hκ a), inv_smul_smul₀ o]⟩

theorem matrixLinearDef_1116 {g' : ℕ} (H : Matrix (Fin g') (Fin g') ℂ) (N : Matrix (Fin g') (Fin g) ℂ) (z y : Fin g → ℂ) : coreArithmeticDef_20 (Nᴴ * H * N) z y = coreArithmeticDef_20 H (N *ᵥ z) (N *ᵥ y) := by
  rw [coreArithmeticDef_20, coreArithmeticDef_20, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem abelian_heights_lt_lem_46 {g' : ℕ} (N : Matrix (Fin g') (Fin g) ℂ) {f : (Fin g' → ℂ) → ι → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun z => f (N *ᵥ z) :=
  h.comp (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable

theorem statement_type_bridge {g' : ℕ} {Λ' : AddSubgroup (Fin g' → ℂ)} {u' : AddSubgroup ((Fin g' → ℂ) × G)} (b : Base Λ' u') {z : Fin g' → ℂ} {a a' : G} (p : (z, a) ∈ u')
    (q : (z, a') ∈ u') : a = a' :=
  sub_eq_zero.1 (b.ker.2 _ (by simpa using sub_mem p q))

theorem matrix_linear_mem_lem_2440 {h h' : G → ℝ} (Γ : AddSubgroup G) (o : ∀ a ∈ Γ, h a = h' a) : ∀ a ∈ Γ, coeff_sum_mem_lem_80 h a = coeff_sum_mem_lem_80 h' a := fun a m => by
  simp only [coeff_sum_mem_lem_80, o _ (nsmul_mem m _)]

end CanonicalHeights.P.MatrixLinearNs62
