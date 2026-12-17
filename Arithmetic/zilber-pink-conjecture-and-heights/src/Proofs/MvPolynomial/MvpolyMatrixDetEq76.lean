import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix81
import Proofs.Matrix.MatrixDetSubmodule45
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixDetSubmodule19
import Proofs.Matrix.MatrixLinearMapNormIff
import Proofs.Matrix.MatrixDetSubmodule65

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9728
open Matrix MvPolynomial Filter Topology

section h_step_48541
variable {D : AuxStruct54}

theorem eq_of_complex_lem_795 (ch : aux_sym_298.AuxStruct68 D) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {w : Fin ch.N → ℂ} {s : ℂ} (h : ch.cd y + s • w ∈ ch.Ω) :
    Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) = ch.pt (ch.cd y + s • w) := by
  have e : D.co D.y₀ y + s • (ch.B *ᵥ w) = D.co D.y₀ (ch.pt (ch.cd y + s • w)) := by
    rw [aux_sym_298.aux_sym_3719.aux_lem_31147 ch h, mulVec_add, mulVec_smul, (ch.bij.2 y hy).2.2]
  have hx := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) ⟨_, (ch.bij.1 _ h).1, e.symm⟩
  set x := Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) with h_step_5469
  have h1 : ch.B *ᵥ ch.cd x = ch.B *ᵥ (ch.cd y + s • w) := by
    rw [(ch.bij.2 x hx.1).2.2, hx.2, e, aux_sym_298.aux_sym_3719.aux_lem_31147 ch h]
  have h2 := ch.op.2.2.2.1 h1
  rw [← (ch.bij.2 x hx.1).2.1, h2]

theorem complex_deriv_eq_lem_69 (ch : aux_sym_298.AuxStruct68 D) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) (f : aux_sym_3583 D.n ℝ → ℂ) :
    W.aux_decl_266 D (ch.B *ᵥ w) f y = deriv (fun s : ℂ => f (ch.pt (ch.cd y + s • w))) 0 := by
  unfold W.aux_decl_266
  apply Filter.EventuallyEq.deriv_eq
  have hc : ContinuousAt (fun s : ℂ => ch.cd y + s • w) 0 := by fun_prop
  have h0 : ch.Ω ∈ 𝓝 ((fun s : ℂ => ch.cd y + s • w) 0) := by
    simpa using ch.op.1.mem_nhds (ch.bij.2 y hy).1
  filter_upwards [hc.preimage_mem_nhds h0] with s hs
  rw [eq_of_complex_lem_795 ch hy hs]

theorem complex_deriv_eq_lem_14 {N : ℕ} {F : (Fin N → ℂ) → ℂ} {u : Fin N → ℂ} (hF : DifferentiableAt ℂ F u) (w : Fin N → ℂ) :
    deriv (fun s : ℂ => F (u + s • w)) 0 = fderiv ℂ F u w := by
  have hl : HasDerivAt (fun s : ℂ => u + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add u
  have hF' : HasFDerivAt F (fderiv ℂ F u) ((fun s : ℂ => u + s • w) 0) := by simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).deriv

theorem complex_deriv_eq_lem_68 (ch : aux_sym_298.AuxStruct68 D) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) {f : aux_sym_3583 D.n ℝ → ℂ}
    (hf : DifferentiableAt ℂ (fun v => f (ch.pt v)) (ch.cd y)) :
    W.aux_decl_266 D (ch.B *ᵥ w) f y = fderiv ℂ (fun v => f (ch.pt v)) (ch.cd y) w := by
  rw [complex_deriv_eq_lem_69 ch hy]; exact complex_deriv_eq_lem_14 hf w

theorem complex_eq_lem_663 (ch : aux_sym_298.AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) {β : Fin (W.aux_decl_190 D) → aux_sym_3583 D.n ℂ} (hβ : W.AuxStruct50 D β) :
    ∃ ω : Fin (W.aux_decl_190 D) → Fin ch.N → ℂ, ∀ a, ch.B *ᵥ ω a = β a :=
  ⟨fun a => (aux_sym_298.MatrixDetNs28.aux_decl_369 ch hc ce (β a)).choose, fun a => (aux_sym_298.MatrixDetNs28.aux_decl_369 ch hc ce (β a)).choose_spec.trans (hβ.2 a)⟩

theorem eq_of_complex_lem_1001 (ch : aux_sym_298.AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (aux_sym_1335 : aux_sym_2832.aux_sym_5475.complexDef_17) {β : Fin (W.aux_decl_190 D) → aux_sym_3583 D.n ℂ}
    (hβ : W.AuxStruct50 D β) (a : Fin (W.aux_decl_190 D)) (f g : aux_sym_3583 D.n ℝ → ℂ) (κ : ℂ) (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) :
    D.aux_sym_8435 (W.aux_decl_266 D (β a) f) ∧ ∀ y ∈ D.X, W.aux_decl_266 D (β a) (f * g) y = f y * W.aux_decl_266 D (β a) g y + g y * W.aux_decl_266 D (β a) f y ∧
      ∀ u, Set.EqOn u (κ • f + g) D.X → W.aux_decl_266 D (β a) u y = κ * W.aux_decl_266 D (β a) f y + W.aux_decl_266 D (β a) g y := by
  obtain ⟨ω, hω⟩ := complex_eq_lem_663 ch hc ce hβ
  have aux_sym_10778 := (aux_sym_298.aux_sym_3719.aux_sym_5811 ch aux_sym_1335 f).1 hf
  have aux_sym_4870 := (aux_sym_298.aux_sym_3719.aux_sym_5811 ch aux_sym_1335 g).1 hg
  rw [← hω a]
  refine ⟨(aux_sym_298.aux_sym_3719.aux_sym_5811 ch aux_sym_1335 _).2 ?_, fun y hy => ⟨?_, fun u hu => ?_⟩⟩
  · have e : Set.EqOn (fun v => fderiv ℂ (fun v => f (ch.pt v)) v (ω a))
        (fun v => W.aux_decl_266 D (ch.B *ᵥ ω a) f (ch.pt v)) ch.Ω := fun v aux_sym_6589 => by
      have hv' := ch.bij.1 v aux_sym_6589
      dsimp only
      rw [complex_deriv_eq_lem_68 ch hv'.1 (ω a) (by rw [hv'.2]; exact (aux_sym_10778 v aux_sym_6589).differentiableAt), hv'.2]
    exact (analyticOnNhd_congr ch.op.1 e).1
      (fun v m => ((ContinuousLinearMap.apply ℂ ℂ (ω a)).analyticAt _).comp (aux_sym_10778.fderiv v m))
  · have hfy := aux_sym_10778 _ (ch.bij.2 y hy).1
    have hgy := aux_sym_4870 _ (ch.bij.2 y hy).1
    rw [complex_deriv_eq_lem_68 ch hy _ (f := f * g) (hfy.mul hgy).differentiableAt, complex_deriv_eq_lem_68 ch hy _ hgy.differentiableAt,
      complex_deriv_eq_lem_68 ch hy _ hfy.differentiableAt,
      show (fun v => (f * g) (ch.pt v)) = (fun v => f (ch.pt v)) * (fun v => g (ch.pt v)) from rfl,
      (hfy.differentiableAt.hasFDerivAt.mul hgy.differentiableAt.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, (ch.bij.2 y hy).2.1]
  · have hfy := aux_sym_10778 _ (ch.bij.2 y hy).1
    have hgy := aux_sym_4870 _ (ch.bij.2 y hy).1
    have hU : (fun v => u (ch.pt v)) =ᶠ[𝓝 (ch.cd y)] fun v => κ * f (ch.pt v) + g (ch.pt v) := by
      filter_upwards [ch.op.1.mem_nhds (ch.bij.2 y hy).1] with v aux_sym_6589
      rw [hu (ch.bij.1 v aux_sym_6589).1]; rfl
    have hd := (hfy.differentiableAt.hasFDerivAt.const_mul κ).add hgy.differentiableAt.hasFDerivAt
    have hU' := hd.congr_of_eventuallyEq hU
    rw [complex_deriv_eq_lem_68 ch hy _ (f := u) hU'.differentiableAt, hU'.fderiv, complex_deriv_eq_lem_68 ch hy _ hfy.differentiableAt,
      complex_deriv_eq_lem_68 ch hy _ hgy.differentiableAt]
    simp [smul_eq_mul]

theorem eq_of_complex_lem_219 {ξ : aux_sym_3583 D.n ℂ} (h : D.aux_sym_905 D.y₀ *ᵥ ξ = -Complex.I • ξ) :
    ad D.L ℝ D.y₀ *ᵥ aux_sym_298.aux_sym_9507.linearMapComplexDef_32 D.n ξ = aux_sym_298.aux_sym_9507.auxDef_13428 D.n ξ ∧ ad D.L ℝ D.y₀ *ᵥ aux_sym_298.aux_sym_9507.auxDef_13428 D.n ξ = -aux_sym_298.aux_sym_9507.linearMapComplexDef_32 D.n ξ := by
  have e := aux_sym_298.aux_sym_9507.eq_of_complex_lem_1115 ξ
  set a := aux_sym_298.aux_sym_9507.linearMapComplexDef_32 D.n ξ
  set b := aux_sym_298.aux_sym_9507.auxDef_13428 D.n ξ
  have h1 : D.aux_sym_905 D.y₀ *ᵥ ξ = aux_sym_135 (ad D.L ℝ D.y₀ *ᵥ a) + Complex.I • aux_sym_135 (ad D.L ℝ D.y₀ *ᵥ b) := by
    conv_lhs => rw [e]
    rw [mulVec_add, mulVec_smul, AuxStruct54.aux_sym_905, aux_sym_298.aux_sym_9507.complex_eq_lem_298, aux_sym_298.aux_sym_9507.complex_eq_lem_298]
  have h2 : -Complex.I • ξ = aux_sym_135 b + Complex.I • aux_sym_135 (-a) := by
    conv_lhs => rw [e]
    ext j
    simp only [aux_sym_135, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Complex.ofReal_neg]
    linear_combination (-(b j : ℂ)) * Complex.I_mul_I
  rw [h, h2] at h1
  have r1 := congrArg (aux_sym_298.aux_sym_9507.linearMapComplexDef_32 D.n) h1
  have r2 := congrArg (aux_sym_298.aux_sym_9507.auxDef_13428 D.n) h1
  rw [aux_sym_298.aux_sym_9507.aux_eq_lem_7149, aux_sym_298.aux_sym_9507.aux_eq_lem_7149] at r1
  rw [aux_sym_298.aux_sym_9507.aux_eq_lem_3167, aux_sym_298.aux_sym_9507.aux_eq_lem_3167] at r2
  exact ⟨r1.symm, by rw [← r2]⟩

theorem aux_le_lem_9722 (ch : aux_sym_298.AuxStruct68 D) : 2 * ch.N ≤ (ad D.L ℝ D.y₀).rank := by
  let φ : (Fin ch.N → ℂ) →ₗ[ℝ] aux_sym_3583 D.n ℝ := aux_sym_298.aux_sym_9507.linearMapComplexDef_32 D.n ∘ₗ (ch.B.mulVecLin.restrictScalars ℝ)
  have hφ : ∀ u, φ u = aux_sym_298.aux_sym_9507.linearMapComplexDef_32 D.n (ch.B *ᵥ u) := fun u => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hφ] at hu
    obtain ⟨h1, -⟩ := eq_of_complex_lem_219 (aux_sym_298.MatrixDetNs28.aux_sym_1307 ch u)
    rw [hu, mulVec_zero] at h1
    have e := aux_sym_298.aux_sym_9507.eq_of_complex_lem_1115 (ch.B *ᵥ u)
    rw [hu, ← h1] at e
    apply ch.op.2.2.2.1
    rw [e, mulVec_zero]
    ext j; simp [aux_sym_135]
  have hle : LinearMap.range φ ≤ LinearMap.range (ad D.L ℝ D.y₀).mulVecLin := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨-, h2⟩ := eq_of_complex_lem_219 (aux_sym_298.MatrixDetNs28.aux_sym_1307 ch u)
    exact ⟨-aux_sym_298.aux_sym_9507.auxDef_13428 D.n (ch.B *ᵥ u), by rw [Matrix.mulVecLin_apply, mulVec_neg, h2, neg_neg]; rfl⟩
  have := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact this

theorem lin_indep_complex_eq_lem_2 (ch : aux_sym_298.AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) {β : Fin (W.aux_decl_190 D) → aux_sym_3583 D.n ℂ} (hβ : W.AuxStruct50 D β)
    {ω : Fin (W.aux_decl_190 D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) : LinearIndependent ℂ ω ∧ W.aux_decl_190 D = ch.N := by
  have li : LinearIndependent ℂ ω := by
    refine LinearIndependent.of_comp ch.B.mulVecLin ?_
    have : ch.B.mulVecLin ∘ ω = β := funext fun a => hω a
    rw [this]; exact hβ.1
  refine ⟨li, le_antisymm ?_ ?_⟩
  · simpa using li.fintype_card_le_finrank
  · have := aux_le_lem_9722 ch
    change ch.N ≤ (ad D.L ℝ D.y₀).rank / 2
    omega

theorem matrix_det_of_sum_lem {m N : ℕ} (x x' t : Fin (m + 1) → ℂ) (l l' : Fin (m + 1) → (Fin N → ℂ) →L[ℂ] ℂ)
    (ω : Fin m → Fin N → ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (μ : (Fin N → ℂ) →L[ℂ] ℂ)
    (A : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) (hx : ∀ r, x' r = t r * x r)
    (hl : ∀ r u, l' r (A u) = t r * (l r u + x r * μ u)) (hC : ∀ a, A (∑ b, C b a • ω b) = ω a) :
    (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (∏ r, t r) * (of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det * C.det := by
  have key : (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      diagonal t * ((of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        aux_sym_298.MatrixDetNs28.aux_sym_7739 1 (fun q => ∑ b, μ (ω b) * C b q) C) := by
    ext r j
    rw [diagonal_mul, mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun q => ?_) j
    · simp [aux_sym_298.MatrixDetNs28.aux_sym_7739, hx]
    · simp only [aux_sym_298.MatrixDetNs28.aux_sym_7739, of_apply, Fin.cons_zero, Fin.cons_succ]
      rw [← hC q, hl]
      simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  rw [key, det_mul, det_mul, det_diagonal, aux_sym_298.MatrixDetNs28.det_eq_of_matrix_lem_27, one_mul]
  ring

theorem complex_eq_lem_237 (γ : aux_sym_5527 D.n) : aux_sym_2281.B.aux_sym_7426 ℂ γ = γ.1.map (Int.cast : ℤ → ℂ) := rfl

theorem complex_analytic_lem_73 (ch : aux_sym_298.AuxStruct68 D) (γ : aux_sym_5527 D.n) {v : Fin ch.N → ℂ} (h : v ∈ ch.Ω) :
    AnalyticAt ℂ (fun v => D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt v)) v := by
  have a : aux_sym_298.MvpolyMatrixNs34.AuxNs5896 ℂ (fun v => ad D.L ℂ (ch.B *ᵥ v)) v := .ad D.L (aux_sym_298.MvpolyMatrixNs34.aux_sym_378 ch.B.mulVecLin v)
  refine (((((aux_sym_298.MvpolyMatrixNs34.AuxNs5896.const (D.aux_sym_68 D.y₀ * aux_sym_2281.B.aux_sym_7426 ℂ γ)).mul (((aux_sym_298.MvpolyMatrixNs34.AuxNs5896.const 1).add a).add
    (a.aux_sym_273.smul (2 : ℂ)⁻¹))).mul (.const (D.aux_sym_68 D.y₀))).add (.const (1 - D.aux_sym_68 D.y₀))).det.congr
      ((ch.op.1.eventually_mem h).mono fun x hx => ?_))
  beta_reduce
  rw [AuxStruct54.aux_sym_9256, aux_sym_298.aux_sym_3719.aux_lem_31147 ch hx, AuxStruct54.e2]

theorem complex_eq_lem_218 {J : ℂ} (aux_sym_5952 : J ≠ 0) (m : ℕ) : (m : ℂ) * J ^ (m - 1) = J ^ m * ((m : ℂ) / J) := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, pow_succ]; field_simp

theorem complex_deriv_lem_170 (ch : aux_sym_298.AuxStruct68 D) {γ : aux_sym_5527 D.n} (g : auxDef_4889 D.L D.y₀ γ) {v : Fin ch.N → ℂ} (aux_sym_6589 : v ∈ ch.Ω)
    {G : (Fin ch.N → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G ch.Ω) (m : ℕ)
    (h_step_40784 : ∀ u ∈ ch.Ω, G (ch.cd (aux_sym_47 γ (ch.pt u))) = D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt u) ^ m * G u) (u : Fin ch.N → ℂ) :
    fderiv ℂ G (ch.cd (aux_sym_47 γ (ch.pt v))) (fderiv ℂ (fun v => ch.cd (aux_sym_47 γ (ch.pt v))) v u) =
      D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt v) ^ m * fderiv ℂ G v u +
        G v * ((m : ℂ) * D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt v) ^ (m - 1)) * fderiv ℂ (fun v => D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt v)) v u := by
  have m1 := (ch.bij.2 _ (aux_sym_298.aux_sym_9507.aux_sym_9938 g (ch.bij.1 v aux_sym_6589).1)).1
  have aux_sym_5952 := complex_analytic_lem_73 ch γ aux_sym_6589
  have e := (HasFDerivAt.comp (g := G) (f := fun v => ch.cd (aux_sym_47 γ (ch.pt v))) v
    (hG _ m1).differentiableAt.hasFDerivAt (ch.aux_sym_5811 γ g v aux_sym_6589).differentiableAt.hasFDerivAt).unique
      (((aux_sym_5952.differentiableAt.hasFDerivAt.pow m).mul (hG v aux_sym_6589).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        ((ch.op.1.eventually_mem aux_sym_6589).mono fun x hx => h_step_40784 x hx))
  have := congrArg (· u) e
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, nsmul_eq_mul] at this
  rw [this]; ring

theorem matrix_det_eq_lem_64 (ch : aux_sym_298.AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) {β : Fin (W.aux_decl_190 D) → aux_sym_3583 D.n ℂ} (hβ : W.AuxStruct50 D β)
    {ω : Fin (W.aux_decl_190 D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) {γ : aux_sym_5527 D.n} (g : auxDef_4889 D.L D.y₀ γ)
    {v : Fin ch.N → ℂ} (aux_sym_6589 : v ∈ ch.Ω) :
    ∃ C : Matrix (Fin (W.aux_decl_190 D)) (Fin (W.aux_decl_190 D)) ℂ,
      (∀ a, fderiv ℂ (fun v => ch.cd (aux_sym_47 γ (ch.pt v))) v (∑ b, C b a • ω b) = ω a) ∧
        C.det = D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt v) := by
  obtain ⟨li, hN⟩ := lin_indep_complex_eq_lem_2 ch hc ce hβ hω
  let h_step_29220 : (Fin (W.aux_decl_190 D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective h_step_29220 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj
  let e : (Fin (W.aux_decl_190 D) → ℂ) ≃ₗ[ℂ] (Fin ch.N → ℂ) := LinearEquiv.ofBijective h_step_29220 ⟨inj, surj⟩
  have he : ∀ u, e u = ∑ b, u b • ω b := fun u => by
    show Fintype.linearCombination ℂ ω u = _
    rw [Fintype.linearCombination_apply]
  set A := fderiv ℂ (fun v => ch.cd (aux_sym_47 γ (ch.pt v))) v with hA
  have j := aux_sym_298.MatrixDetNs28.aux_sym_211 ch hc ce aux_sym_6589 g
  rw [LinearMap.det_toMatrix'] at j
  have hd : LinearMap.det (A : (Fin ch.N → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ)) ≠ 0 := right_ne_zero_of_mul_eq_one j
  let aux_sym_8546 := LinearMap.equivOfDetNeZero _ hd
  have h_step_10671 : ∀ z, A z = aux_sym_8546 z := fun z => rfl
  let aux_sym_995 : (Fin (W.aux_decl_190 D) → ℂ) →ₗ[ℂ] (Fin (W.aux_decl_190 D) → ℂ) :=
    (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (aux_sym_8546.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (e : (Fin (W.aux_decl_190 D) → ℂ) →ₗ[ℂ] _)
  refine ⟨LinearMap.toMatrix' aux_sym_995, fun a => ?_, ?_⟩
  · have h0 : e (Pi.single a 1) = ω a := by
      rw [he]; simp [Pi.single_apply]
    have h1 := he (aux_sym_995 (Pi.single a 1))
    simp only [LinearMap.toMatrix'_apply]
    rw [← h1, h_step_10671]
    simp [aux_sym_995, h0]
  · have h_step_8071 : aux_sym_995 = (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (aux_sym_8546.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ
        (e.symm.symm : (Fin (W.aux_decl_190 D) → ℂ) →ₗ[ℂ] _) := by rw [LinearEquiv.symm_symm]
    rw [LinearMap.det_toMatrix', h_step_8071, LinearMap.det_conj, LinearEquiv.det_coe_symm]
    exact (eq_inv_of_mul_eq_one_left j).symm

theorem matrix_det_of_subgroup_lem (ch : aux_sym_298.AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (fr : Lie.auxDef_12162) (aux_sym_1335 : aux_sym_2832.aux_sym_5475.complexDef_17)
    {β : Fin (W.aux_decl_190 D) → aux_sym_3583 D.n ℂ} (hβ : W.AuxStruct50 D β) (Γ : Subgroup (aux_sym_5527 D.n)) (hΓ : Γ ≤ D.aux_sym_5807 3) (w k : ℕ)
    (s : aux_sym_3583 D.n ℝ → Fin (W.aux_decl_190 D + 1) → ℂ) (f : aux_sym_3583 D.n ℝ → ℂ) (i : Fin (W.aux_decl_190 D + 1))
    (hs : ∀ j, aux_sym_2639.complexDef_150 D Γ w (s · j)) (hf : aux_sym_2639.complexDef_150 D Γ (w * k) f) :
    aux_sym_2639.complexDef_150 D Γ (w * (k + W.aux_decl_190 D) + 1) (fun y => ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.aux_decl_266 D (β a) (s · j) y :
      Fin (W.aux_decl_190 D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.aux_decl_266 D (β a) f y)).det) := by
  obtain ⟨ω, hω⟩ := complex_eq_lem_663 ch hc ce hβ
  let G : Fin (W.aux_decl_190 D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then f (ch.pt u) else s (ch.pt u) r
  let X : Fin (W.aux_decl_190 D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then (k : ℂ) * G r u else G r u
  have h_step_28050 : G i = fun u => f (ch.pt u) := funext fun u => if_pos rfl
  have h_step_44704 : ∀ r, r ≠ i → G r = fun u => s (ch.pt u) r := fun r h => funext fun u => if_neg h
  have h_step_6545 : ∀ r, AnalyticOnNhd ℂ (G r) ch.Ω := fun r => by
    by_cases h : r = i
    · subst h; rw [h_step_28050]; exact (aux_sym_298.aux_sym_3719.aux_sym_5811 ch aux_sym_1335 _).1 hf.1.1
    · rw [h_step_44704 r h]; exact (aux_sym_298.aux_sym_3719.aux_sym_5811 ch aux_sym_1335 (s · r)).1 (hs r).1.1
  have h_step_47478 : ∀ y ∈ D.X, ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.aux_decl_266 D (β a) (s · j) y :
      Fin (W.aux_decl_190 D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.aux_decl_266 D (β a) f y)).det =
      (of fun r => Fin.cons (X r (ch.cd y)) fun a => fderiv ℂ (G r) (ch.cd y) (ω a) :
        Matrix (Fin (W.aux_decl_190 D + 1)) (Fin (W.aux_decl_190 D + 1)) ℂ).det := by
    intro y hy
    have h_step_52055 := (ch.bij.2 y hy).1
    congr 1
    ext r l
    rw [updateRow_apply]
    by_cases h : r = i
    · subst h
      rw [if_pos rfl]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, h_step_28050, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, complex_deriv_eq_lem_68 ch hy _ (f := f) ((h_step_6545 r _ h_step_52055).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun h_step_28050 u).symm)), h_step_28050]
    · rw [if_neg h]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, h_step_44704 r h, h, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, complex_deriv_eq_lem_68 ch hy _ (f := (s · r)) ((h_step_6545 r _ h_step_52055).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun (h_step_44704 r h) u).symm)), h_step_44704 r h]
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · obtain ⟨𝓗, h1, h2, -, -⟩ := aux_sym_298.aux_sym_3719.aux_lem_87 hc ce fr aux_sym_1335 D ch
    have m : ∀ r, G r ∈ 𝓗 := fun r => by
      refine (h1 _).2 ?_
      by_cases h : r = i
      · subst h; rw [h_step_28050]
        exact aux_sym_298.MatrixDetNs28.aux_sym_9876 hf.1 fun y hy => congrArg f (ch.bij.2 y hy).2.1
      · rw [h_step_44704 r h]
        exact aux_sym_298.MatrixDetNs28.aux_sym_9876 (hs r).1 fun y hy => congrArg (s · r) (ch.bij.2 y hy).2.1
    let h_step_33180 : Matrix (Fin (W.aux_decl_190 D + 1)) (Fin (W.aux_decl_190 D + 1)) 𝓗 := of fun r =>
      Fin.cons (if r = i then (k : 𝓗) * ⟨G r, m r⟩ else ⟨G r, m r⟩) fun a => ⟨fun u => fderiv ℂ (G r) u (ω a), h2 _ (m r) (ω a)⟩
    refine aux_sym_298.MatrixDetNs28.aux_sym_9876 ((h1 _).1 h_step_33180.det.2) fun y hy => ?_
    rw [h_step_47478 y hy]
    refine Eq.trans (congrArg det (Matrix.ext fun r l => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (ch.cd y)).comp 𝓗.val.toRingHom) h_step_33180).symm
    refine Fin.cases ?_ (fun a => rfl) l
    by_cases h : r = i
    · simp [h_step_33180, X, h]
    · simp [h_step_33180, X, h]
  · have g := aux_sym_298.aux_sym_9507.aux_lem_7335 (hΓ hγ)
    obtain ⟨v, aux_sym_6589, rfl⟩ : ∃ v ∈ ch.Ω, ch.pt v = y := ⟨_, (ch.bij.2 y hy).1, (ch.bij.2 y hy).2.1⟩
    have hy' := (ch.bij.1 v aux_sym_6589).1
    have m1 := aux_sym_298.aux_sym_9507.aux_sym_9938 g hy'
    have h_step_35628 : D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt v) ≠ 0 := left_ne_zero_of_mul_eq_one (aux_sym_298.MatrixDetNs28.aux_sym_211 ch hc ce aux_sym_6589 g)
    obtain ⟨C, hC, h_step_41877⟩ := matrix_det_eq_lem_64 ch hc ce hβ hω g aux_sym_6589
    have aux_sym_2202 : ∀ u ∈ ch.Ω, ch.pt (ch.cd (aux_sym_47 γ (ch.pt u))) = aux_sym_47 γ (ch.pt u) := fun u hu =>
      (ch.bij.2 _ (aux_sym_298.aux_sym_9507.aux_sym_9938 g (ch.bij.1 u hu).1)).2.1
    beta_reduce
    rw [h_step_47478 _ m1, h_step_47478 _ hy', (ch.bij.1 v aux_sym_6589).2, ← complex_eq_lem_237]
    rw [matrix_det_of_sum_lem (x := fun r => X r v) (x' := fun r => X r (ch.cd (aux_sym_47 γ (ch.pt v))))
      (t := fun r => if r = i then D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt v) ^ (w * k) else D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt v) ^ w)
      (l := fun r => fderiv ℂ (G r) v) (l' := fun r => fderiv ℂ (G r) (ch.cd (aux_sym_47 γ (ch.pt v)))) (ω := ω) (C := C)
      (μ := ((w : ℂ) / D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt v)) • fderiv ℂ (fun v => D.aux_sym_9256 (aux_sym_2281.B.aux_sym_7426 ℂ γ) (ch.pt v)) v)
      (A := fderiv ℂ (fun v => ch.cd (aux_sym_47 γ (ch.pt v))) v) ?_ ?_ hC, h_step_41877, Fin.prod_univ_succAbove _ i]
    · simp only [if_pos, Fin.succAbove_ne, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · intro r
      by_cases h : r = i
      · subst h; simp only [X, G, if_pos, aux_sym_2202 v aux_sym_6589, hf.2 γ hγ _ hy', ← complex_eq_lem_237]; ring
      · simp only [X, G, if_neg h, aux_sym_2202 v aux_sym_6589, (hs r).2 γ hγ _ hy', ← complex_eq_lem_237]
    · intro r u
      by_cases h : r = i
      · subst h
        have e := complex_deriv_lem_170 ch g aux_sym_6589 (h_step_6545 r) (w * k) (fun u hu => by
          rw [h_step_28050]; simp only [aux_sym_2202 u hu, hf.2 γ hγ _ (ch.bij.1 u hu).1, ← complex_eq_lem_237]) u
        simp only [if_pos]
        rw [e, complex_eq_lem_218 h_step_35628, h_step_28050]
        simp only [X, if_pos, h_step_28050, _root_.smul_apply, smul_eq_mul, Nat.cast_mul]
        field_simp
        try ring
      · have e := complex_deriv_lem_170 ch g aux_sym_6589 (h_step_6545 r) w (fun u hu => by
          rw [h_step_44704 r h]; simp only [aux_sym_2202 u hu, (hs r).2 γ hγ _ (ch.bij.1 u hu).1, ← complex_eq_lem_237]) u
        simp only [if_neg h]
        rw [e, complex_eq_lem_218 h_step_35628]
        simp only [X, if_neg h, _root_.smul_apply, smul_eq_mul]
        field_simp
        try ring

end h_step_48541

theorem aux_lem_13346 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (aux_sym_1335 : aux_sym_2832.aux_sym_5475.complexDef_17) (fr : Lie.auxDef_12162) : auxDef_9132 := by
  intro D β hβ
  obtain ⟨ch⟩ := aux_sym_298.MvpolyMatrixNs34.ex hc ce aux_sym_1335 D
  exact ⟨fun a f g κ hf hg => eq_of_complex_lem_1001 ch hc ce aux_sym_1335 hβ a f g κ hf hg,
    fun Γ hΓ w k s f i hs hf => matrix_det_of_subgroup_lem ch hc ce fr aux_sym_1335 hβ Γ hΓ w k s f i hs hf⟩

theorem aux_lem_25642 : auxDef_9132 := aux_lem_13346 aux_sym_6671.L.aux_lem_25823 aux_sym_6671.L.aux_lem_31058 aux_sym_2832.aux_sym_5475.Q.aux_sym_1335 aux_sym_6671.L.aux_lem_14089

end aux_sym_6671.aux_sym_9728
