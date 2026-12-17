import Proofs.Scheme.SchemeMvpolyPolyEq8
import Proofs.MvPolynomial.MvpolyPolyMatrixEq74

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem complex_deriv_of_norm_lem_11 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E} (h : DifferentiableAt ℂ f x)
    (y : E) : HasDerivAt (fun t : ℂ => f (x + t • y)) (fderiv ℂ f x y) 0 := h.hasFDerivAt.hasLineDerivAt y

theorem eventually_nhds_mem_lem_6 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : ∀ᶠ T' : aux_sym_3628 (g + r) in 𝓝 T, T'.IsSymm → T' ∈ aux_sym_10858 g r := by
  have hc : Continuous fun z : aux_sym_3628 (g + r) × (Fin g → ℝ) => z.2 ⬝ᵥ ((aux_sym_358 z.1).map im) *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_fst.matrix_submatrix _ _).matrix_map continuous_im).matrix_mulVec continuous_snd)
  have := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := T)
    (P := fun T' m => 0 < m ⬝ᵥ ((aux_sym_358 T').map im) *ᵥ m) fun m hm =>
      hc.continuousAt.eventually (lt_mem_nhds (by
        have : m ≠ 0 := by rintro rfl; simp at hm
        exact hT.2.2.dotProduct_mulVec_pos this))
  refine this.mono fun T' h hs => ⟨hs, hs.submatrix _, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · exact isHermitian_iff_isSymm.2 ((hs.submatrix _).map _)
  · have n0 : 0 < ‖m‖ := norm_pos_iff.2 hm
    have := h (‖m‖⁻¹ • m) (by simp [norm_smul, n0.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    have i0 := inv_pos.2 n0
    exact (mul_pos_iff_of_pos_left i0).1 ((mul_pos_iff_of_pos_left i0).1 this)
theorem complex_tendsto_lem_9 {T Δ : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (hΔ : Δ.IsSymm) :
    Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝[aux_sym_10858 g r] T) := by
  have c : Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝 T) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 T (by simp)
  exact tendsto_nhdsWithin_iff.2 ⟨c, (c.eventually (eventually_nhds_mem_lem_6 hT)).mono fun t h => h (hT.1.add (hΔ.smul t))⟩
abbrev complexDef_648 (G : ℕ) := Fin G → Fin G → ℂ
theorem complex_deriv_eq_of_norm_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → complexDef_648 G} {w : E}
    (h : DifferentiableAt ℂ β w) (y : E) (i j : Fin G) : fderiv ℂ β w y i j = fderiv ℂ (fun s => β s i j) w y := by
  rw [((hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h.hasFDerivAt i)) j).fderiv]; rfl
theorem matrix_complex_of_eventually_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → complexDef_648 G} {w : E}
    (h : DifferentiableAt ℂ β w) (hs : ∀ᶠ s in 𝓝 w, (Matrix.of (β s)).IsSymm) (y : E) :
    (Matrix.of (fderiv ℂ β w y)).IsSymm := by
  ext i j
  simp only [transpose_apply, of_apply, complex_deriv_eq_of_norm_lem_2 h]
  have e : (fun s => β s j i) =ᶠ[𝓝 w] fun s => β s i j := hs.mono fun s e => e.apply i j
  rw [e.fderiv_eq]
theorem complex_analytic_of_norm_lem_11 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → aux_sym_3628 G} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun s => β s i j) w) : AnalyticAt ℂ (fun s i j => β s i j) w :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j
theorem aux_lem_24468 (l : aux_sym_3875) {𝔩 : Lie (g + r)} {T Δ : aux_sym_3628 (g + r)} (h : aux_sym_5787 𝔩 T) (hΔ : Δ ∈ aux_sym_5617 𝔩 T) : Δ.IsSymm := by
  obtain ⟨D, Φ, Ξ, c⟩ := l.fld_1393 g r 𝔩 T h
  obtain ⟨aux_sym_9003, -, aux_sym_2337, aux_sym_4882, aux_sym_2799⟩ := c.op
  obtain ⟨y, rfl⟩ := ((c.tan 0 aux_sym_2337).2 Δ).1 (by rwa [aux_sym_4882])
  exact matrix_complex_of_eventually_lem (complex_analytic_of_norm_lem_11 fun i j => c.aux_sym_5420 i j 0 aux_sym_2337).differentiableAt
    (Filter.mem_of_superset (aux_sym_9003.mem_nhds aux_sym_2337) fun s hs => (aux_sym_2799 ▸ Set.mem_image_of_mem Φ hs : Φ s ∈ aux_sym_179 𝔩 T).1.1) y
theorem aux_lem_11905 (aux_sym_8407 : aux_sym_10729) (M : ℕ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (k : aux_sym_3063 g r M) :
    AnalyticAt ℂ (fun T' : complexDef_648 (g + r) => co M (Matrix.of T') k) T := ((aux_sym_8407 g r).1 T hT).2.2.1 _
theorem matrix_complex_lem_25 (aux_sym_8407 : aux_sym_10729) {M : ℕ} {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {c₀ : aux_sym_3063 g r M} (h0 : co M T c₀ ≠ 0) (k : aux_sym_3063 g r M) :
    AnalyticAt ℂ (fun T' : complexDef_648 (g + r) => F.aux_sym_138 (co M) c₀ (Matrix.of T') k) T := (aux_lem_11905 aux_sym_8407 M hT k).div (aux_lem_11905 aux_sym_8407 M hT c₀) h0
theorem linear_map_complex_eq_zero_of_finset_lem (aux_sym_8407 : aux_sym_10729) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {T : aux_sym_3628 (g + r)}
    (hT : T ∈ aux_sym_10858 g r) {c₀ : aux_sym_3063 g r M} (h0 : co M T c₀ ≠ 0) : ∃ L : aux_sym_3628 (g + r) →ₗ[ℂ] aux_sym_3063 g r M → ℂ,
    (∀ Δ, aux_decl_308 (F.aux_sym_138 (co M) c₀) T Δ = L Δ) ∧ ∀ Δ : aux_sym_3628 (g + r), Δ.IsSymm → L Δ = 0 → Δ = 0 := by
  refine ⟨LinearMap.pi fun k => (fderiv ℂ (fun T' : complexDef_648 (g + r) => F.aux_sym_138 (co M) c₀ (Matrix.of T') k) T).toLinearMap,
    fun Δ => funext fun k => (complex_deriv_of_norm_lem_11 (matrix_complex_lem_25 aux_sym_8407 hT h0 k).differentiableAt Δ).deriv, fun Δ hs h => ?_⟩
  have hd : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) _ 0 := fun k => complex_deriv_of_norm_lem_11 (aux_lem_11905 aux_sym_8407 M hT k).differentiableAt Δ
  refine aux_sym_9404.aux_sym_8220 T hT Δ (deriv (fun t : ℂ => co M (T + t • Δ) c₀) 0 / co M T c₀) hs fun k => ?_
  have e1 : HasDerivAt (fun t : ℂ => co M (T + t • Δ) k / co M (T + t • Δ) c₀) 0 0 := by
    have := complex_deriv_of_norm_lem_11 (matrix_complex_lem_25 aux_sym_8407 hT h0 k).differentiableAt Δ
    rwa [show fderiv ℂ (fun T' : complexDef_648 (g + r) => F.aux_sym_138 (co M) c₀ (Matrix.of T') k) T Δ = 0 from congrFun h k] at this
  have e2 := e1.unique ((hd k).fun_div (hd c₀) (by simpa using h0))
  rw [(hd k).deriv, (hd c₀).deriv]
  simp only [zero_smul, add_zero] at e2
  have := (div_eq_zero_iff.1 e2.symm).resolve_right (pow_ne_zero _ h0)
  field_simp
  linear_combination this
def linearMapComplexDef_49 (g r : ℕ) : aux_sym_3628 r →ₗ[ℂ] aux_sym_3628 (g + r) where
  toFun := aux_sym_161 g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [aux_sym_161]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [aux_sym_161]
theorem aux_lem_22793 {S : aux_sym_3628 r} (h : aux_sym_161 g S = 0) : S = 0 := by
  ext i j
  simpa [aux_sym_161] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
def aux_sym_9275 {M : ℕ} (S : AuxNs4330 r ℚ) (k : aux_sym_3063 g r M) : ℚ := aux_sym_317 k.1 ⬝ᵥ S *ᵥ aux_sym_317 k.1
theorem complex_lem_276 (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) {M : ℕ} {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (c₀ : aux_sym_3063 g r M) {S : AuxNs4330 r ℚ}
    (hS : S.IsSymm) (k : aux_sym_3063 g r M) : aux_decl_308 (F.aux_sym_138 (co M) c₀) T (aux_sym_161 g ((Real.pi * I : ℂ)⁻¹ • aux_sym_267 (aux_sym_4062 S))) k =
      ((aux_sym_9275 S k - aux_sym_9275 S c₀ : ℚ) : ℂ) * F.aux_sym_138 (co M) c₀ T k := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ (t : ℂ) k, co M (T + t • aux_sym_161 g ((Real.pi * I : ℂ)⁻¹ • aux_sym_267 (aux_sym_4062 S))) k = co M T k * cexp (aux_sym_9275 S k * t) :=
    fun t k => by
      obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_eq_lem_15862 l hT (S := t • (Real.pi * I : ℂ)⁻¹ • aux_sym_267 (aux_sym_4062 S)) ((((hS.map _).map _).smul _).smul _)
      have q : (fun j => (aux_sym_317 k.1 j : ℂ)) ⬝ᵥ aux_sym_267 (aux_sym_4062 S) *ᵥ (fun j => (aux_sym_317 k.1 j : ℂ)) = aux_sym_9275 S k := by
        simp [aux_sym_9275, aux_sym_267, aux_sym_4062, dotProduct, mulVec]
      rw [show t • aux_sym_161 g ((Real.pi * I : ℂ)⁻¹ • aux_sym_267 (aux_sym_4062 S)) = aux_sym_161 g _ from ((linearMapComplexDef_49 g r).map_smul t _).symm,
        (((aux_sym_8407 g r).1 _ c1).2.2.2 M k).1, (((aux_sym_8407 g r).1 _ hT).2.2.2 M k).1, c2, aux_sym_10146, aux_sym_10046, add_mulVec, dotProduct_add,
        add_div, eq_of_complex_lem_897, mul_assoc, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, q]
      congr 2
      rw [ex]; congr 1; simp only [smul_eq_mul]; field_simp
  have e2 : (fun t : ℂ => F.aux_sym_138 (co M) c₀ (T + t • aux_sym_161 g ((Real.pi * I : ℂ)⁻¹ • aux_sym_267 (aux_sym_4062 S))) k) =
      fun t => F.aux_sym_138 (co M) c₀ T k * cexp (((aux_sym_9275 S k - aux_sym_9275 S c₀ : ℚ) : ℂ) * t) := by
    ext t; simp only [F.aux_sym_138, e]; push_cast; rw [sub_mul, Complex.exp_sub, mul_div_mul_comm]
  rw [aux_decl_308, e2, ((((hasDerivAt_id' (0 : ℂ)).const_mul _).cexp).const_mul _).deriv]
  simp [mul_comm]

end aux_sym_2832
