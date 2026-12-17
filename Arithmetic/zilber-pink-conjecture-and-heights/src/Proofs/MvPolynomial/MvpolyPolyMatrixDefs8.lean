import Mathlib
import Proofs.Convex.ConvexDerivationMvpoly2
import Proofs.MvPolynomial.MvpolyMatrixDetEq10
import Proofs.MvPolynomial.MvpolyPolyMatrix79
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure SubalgebraComplexDerivStruct {g : ℕ} {m : Type} [Fintype m] (U : AuxNs2909 g m) (𝓜 : Subalgebra ℂ (complexDef_360 g → ℂ))
    (X : aux_sym_6959 g → complexDef_360 g → complexDef_360 g) (G : complexDef_360 g → AuxNs196 g ℂ) : Prop where
  aux_sym_9606 : ∀ p q, (fun v => X p v q) ∈ 𝓜
  aux_sym_6167 : ∀ i j, (fun v => G v i j) ∈ 𝓜
  complex_deriv_fld : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (auxDef_2809 γ) v (X p v) = X p (auxDef_2809 γ v)
  aux_sym_2144 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (auxDef_2809 γ v) = ε • (aux_sym_2041 ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂

theorem det_lin_indep_ne_zero_of_subalgebra_lem (aux_sym_4079 : complexAnalyticDef_5) (h_step_54892 : detComplexDerivDef_6) {g : ℕ} {m : Type} [Fintype m] {U : AuxNs2909 g m} {f : aux_sym_6959 g → m}
    {𝓜 : Subalgebra ℂ (complexDef_360 g → ℂ)} (hM : AuxNs5851 U f 𝓜) (W : complexDef_360 g → aux_sym_3628 g) (ι : complexDef_360 g → ℂ) (n : ℕ) (hn : 0 < n)
    (hW : ∀ i j, (fun v => W v i j) ∈ 𝓜) (hι : ι ∈ 𝓜) (h_step_25479 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (auxDef_2809 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (auxDef_2809 γ v) * (den γ.1 (sym v)).det ^ n = ι v) :
    ∃ X G, SubalgebraComplexDerivStruct U 𝓜 X G ∧ ∀ v1 ∈ U.Ω, (W v1).det ≠ 0 → ι v1 ≠ 0 →
      LinearIndependent ℂ (fun p => X p v1) ∧ (G v1).det ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let W' : complexDef_360 g → aux_sym_3628 g := fun v => (ι v * (W v).det ^ n) • (W v).adjugate
  have hW' : AuxNs1096 𝓜 W' := (AuxNs1096.aux_decl_76 hW).smul (𝓜.mul_mem hι (𝓜.pow_mem (AuxNs1096.det hW) n))
  have h_step_698 : ∀ v, W' v * W v = (ι v * (W v).det ^ (n + 1)) • (1 : aux_sym_3628 g) := fun v => by
    simp only [W', Matrix.smul_mul, adjugate_mul, smul_smul]
    rw [pow_succ, mul_assoc]
  let L : complexDef_360 g → complexDef_360 g →ₗ[ℂ] complexDef_360 g := fun v =>
    linearMapComplexDef_18 ∘ₗ LinearMap.mulRight ℂ (W' v) ∘ₗ LinearMap.mulLeft ℂ (W' v)ᵀ ∘ₗ linearMapDef_78
  have hL : ∀ v z, sym (L v z) = (W' v)ᵀ * sym z * W' v := fun v z =>
    aux_eq_lem_13595 (A := (W' v)ᵀ * sym z * W' v) (by simp only [transpose_mul, aux_eq_lem_10538, transpose_transpose, Matrix.mul_assoc])
  let X : aux_sym_6959 g → complexDef_360 g → complexDef_360 g := fun p v => L v (Pi.single p 1)
  have hX : ∀ p q, (fun v => X p v q) ∈ 𝓜 := fun p q =>
    ((hW'.aux_sym_79.mul (AuxNs1096.const (sym (Pi.single p 1)))).mul hW') q.1.1 q.1.2
  have hsym : AuxNs1096 𝓜 (sym (g := g)) := fun i j => by
    simp only [aux_eq_lem_12467]
    exact (hM.co _).1
  let aux_sym_1448 : complexDef_360 g → Matrix (aux_sym_8611 g) (Fin g) ℂ := fun v => fromRows (sym v * W v) (W v)
  have h_step_42658 : AuxNs1096 𝓜 aux_sym_1448 := by
    rintro (i | i) j
    exacts [hsym.mul hW i j, hW i j]
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (auxDef_2809 γ) v (X p v) = X p (auxDef_2809 γ v) := by
    intro γ hγ v aux_sym_6589 p
    obtain ⟨ε, hε, hl⟩ := h_step_25479 γ hγ
    obtain ⟨h1, h2⟩ := hl v aux_sym_6589
    have hj := U.aux_sym_8917 γ hγ v aux_sym_6589
    set j := den γ.1 (sym v) with h_step_4516
    have h3 : W' (auxDef_2809 γ v) * j = (ε ^ (g * n + (g - 1))) • W' v := by
      simp only [W']
      rw [h1, adjugate_smul, adjugate_mul_distrib, det_smul, det_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, smul_smul, ← h2,
        Fintype.card_fin]
      congr 1
      ring
    have h4 : jᵀ * sym (X p (auxDef_2809 γ v)) * j = sym (X p v) := by
      rw [hL, hL]
      calc _ = (W' (auxDef_2809 γ v) * j)ᵀ * sym (Pi.single p 1) * (W' (auxDef_2809 γ v) * j) := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [h3, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, ← sq,
              hε, one_pow, one_smul]
    have h5 := h_step_54892 g γ v (X p v) hj
    rw [← h4] at h5
    have hu : IsUnit j := (isUnit_iff_isUnit_det j).2 hj.isUnit
    have hu' : IsUnit jᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hj.isUnit)
    exact aux_eq_lem_6860 (hu'.mul_left_cancel (hu.mul_right_cancel h5))
  refine ⟨X, fun v => fromCols (of fun i a => aux_sym_1133 ℂ aux_sym_1448 v (X ⟨(a, a), le_rfl⟩ v) i a) (aux_sym_1448 v), ⟨hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl⟩, fun v1 hv1 hd h_step_35943 => ?_⟩
  · rintro i (a | a)
    exacts [hM.field (hX _) (h_step_42658 i a), h_step_42658 i a]
  · obtain ⟨ε, hε, hl⟩ := h_step_25479 γ hγ
    have h1 : ∀ v ∈ U.Ω, aux_sym_1448 (auxDef_2809 γ v) = (ε • aux_sym_2041 ℂ γ) * aux_sym_1448 v := fun v aux_sym_6589 => by
      have h2 : ∀ y, aux_sym_1448 y = fromRows (sym y) (1 : aux_sym_3628 g) * W y := fun y => by
        rw [fromRows_mul, Matrix.one_mul]
      rw [h2, h2, (hl v aux_sym_6589).1, Matrix.smul_mul, ← Matrix.mul_assoc (aux_sym_2041 ℂ γ),
        ((aux_sym_4079 g v).2 γ (U.aux_sym_8917 γ hγ v aux_sym_6589)).2.2.1, Matrix.mul_smul, Matrix.mul_assoc]
    have han : matrixDef_329 ℂ aux_sym_1448 U.Ω := fun i j => hM.aux_sym_5420 _ (h_step_42658 i j)
    refine ⟨ε, hε, fun v aux_sym_6589 => ?_⟩
    rw [← Matrix.smul_mul, mul_fromCols, h1 v aux_sym_6589]
    congr 1
    ext i a
    rw [of_apply, ← hinv γ hγ v aux_sym_6589, complex_deriv_eq_of_matrix_lem_2 aux_sym_4079 han han hγ _ h1 aux_sym_6589]
    rfl
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero h_step_35943 (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (h_step_698 v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  constructor
  · have hu : IsUnit (W' v1) := (isUnit_iff_isUnit_det _).2 hd'.isUnit
    have hu' : IsUnit (W' v1)ᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hd'.isUnit)
    have := (Pi.basisFun ℂ (aux_sym_6959 g)).linearIndependent.map' (L v1) (LinearMap.ker_eq_bot.2 fun z z' h => by
      have h2 := congrArg sym h
      rw [hL, hL] at h2
      exact aux_eq_lem_6860 (hu'.mul_left_cancel (hu.mul_right_cancel h2)))
    simpa [Function.comp_def] using this
  · have hG : fromCols (of fun i a => aux_sym_1133 ℂ aux_sym_1448 v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (aux_sym_1448 v1) =
        fromBlocks 1 (sym v1) 0 1 * fromBlocks ((ι v1 * (W v1).det ^ (n + 1)) • (W' v1)ᵀ) 0
          (of fun i a => aux_sym_1133 ℂ W v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (W v1) := by
      rw [fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
      ext (i | i) (a | a)
      · show aux_sym_1133 ℂ (fun v => sym v * W v) v1 (X ⟨(a, a), le_rfl⟩ v1) i a = _
        rw [eq_of_matrix_analytic_lem (f := sym) (complex_analytic_lem_51 analyticAt_id) (fun i j => hM.aux_sym_5420 _ (hW i j) v1 hv1)]
        have h1 := complex_deriv_eq_lem_44 (g := g) (differentiableAt_id (x := v1)) (X ⟨(a, a), le_rfl⟩ v1)
        rw [fderiv_id] at h1
        rw [show aux_sym_1133 ℂ sym v1 _ = sym (X ⟨(a, a), le_rfl⟩ v1) from h1, hL, complex_eq_lem_530, Matrix.mul_assoc,
          h_step_698, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, mul_single_apply_same,
          mul_one]
        rfl
      all_goals rfl
    beta_reduce
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem aux_lem_6087 : auxDef_12665 := by
  intro aux_sym_4079 h_step_54892 n0 g m _ U f 𝓜 hM W₀ ι n hn h_step_44149 hι h_step_25479
  obtain ⟨X, G, hF, aux_sym_2202⟩ := det_lin_indep_ne_zero_of_subalgebra_lem aux_sym_4079 h_step_54892 hM W₀ ι n hn h_step_44149 hι h_step_25479
  let x : complexDef_360 g → aux_sym_6959 g → ℂ := fun v p => U.x v (f p)
  have hx : ∀ v ∈ U.Ω, ∀ z k, fderiv ℂ x v z k = fderiv ℂ (fun y => U.x y (f k)) v z := fun v aux_sym_6589 z k => by
    rw [(hasFDerivAt_pi'.1 (analyticAt_pi_iff.2 fun p => hM.aux_sym_5420 _ (hM.co p).2 v aux_sym_6589 :
      AnalyticAt ℂ x v).differentiableAt.hasFDerivAt k).fderiv]
    rfl
  let Ξ : complexDef_360 g → Matrix (aux_sym_6959 g) (aux_sym_6959 g) ℂ := fun v => of fun p k => fderiv ℂ (fun y => U.x y (f k)) v (X p v)
  let N : complexDef_360 g → AuxNs196 g ℂ := fun v => (G v)ᵀ * Matrix.J (Fin g) ℂ * G v
  let Y : aux_sym_6959 g → complexDef_360 g → AuxNs196 g ℂ := fun p v => (G v)ᵀ * Matrix.J (Fin g) ℂ * aux_sym_1133 ℂ G v (X p v)
  have hG : AuxNs1096 𝓜 G := hF.aux_sym_6167
  have h_step_53136 : AuxNs1096 𝓜 Ξ := fun p k => hM.field (hF.aux_sym_9606 p) (hM.co k).2
  have hN : AuxNs1096 𝓜 N := (hG.aux_sym_79.mul (AuxNs1096.const _)).mul hG
  have hY : ∀ p, AuxNs1096 𝓜 (Y p) := fun p =>
    (hG.aux_sym_79.mul (AuxNs1096.const _)).mul fun i j => hM.field (hF.aux_sym_9606 p) (hG i j)
  have han : matrixDef_329 ℂ G U.Ω := fun i j => hM.aux_sym_5420 _ (hG i j)
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, Ξ (auxDef_2809 γ v) = Ξ v ∧ N (auxDef_2809 γ v) = N v ∧ ∀ p, Y p (auxDef_2809 γ v) = Y p v := by
    intro γ hγ v aux_sym_6589
    obtain ⟨ε, hε, hl⟩ := hF.aux_sym_2144 γ hγ
    have h1 : ∀ A B : AuxNs196 g ℂ, (ε • (aux_sym_2041 ℂ γ * A))ᵀ * Matrix.J (Fin g) ℂ * (ε • (aux_sym_2041 ℂ γ * B)) =
        Aᵀ * Matrix.J (Fin g) ℂ * B := fun A B => by
      conv_rhs => rw [← aux_eq_lem_7439 ℂ γ]
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hε, one_smul, transpose_mul,
        Matrix.mul_assoc]
    refine ⟨?_, by simp only [N, hl v aux_sym_6589, h1], fun p => ?_⟩
    · ext p k
      have hk : matrixDef_329 ℂ (fun y => of fun (_ _ : Unit) => U.x y (f k)) U.Ω := fun _ _ => hM.aux_sym_5420 _ (hM.co k).2
      have := complex_deriv_eq_of_matrix_lem_2 aux_sym_4079 hk hk hγ 1 (fun y hy => by rw [Matrix.one_mul, (U.aux_sym_940 γ hγ y hy).2]) aux_sym_6589 (X p v)
      rw [Matrix.one_mul, hF.complex_deriv_fld γ hγ v aux_sym_6589] at this
      exact congrFun (congrFun this ()) ()
    · simp only [Y]
      rw [← hF.complex_deriv_fld γ hγ v aux_sym_6589, complex_deriv_eq_of_matrix_lem_2 aux_sym_4079 han han hγ (ε • aux_sym_2041 ℂ γ)
        (fun y hy => by rw [hl y hy, Matrix.smul_mul]) aux_sym_6589, hl v aux_sym_6589, Matrix.smul_mul (a := ε) (aux_sym_2041 ℂ γ), h1]
  have hL : ∀ v ∈ U.Ω, ∀ t : aux_sym_6959 g → ℂ, fderiv ℂ x v (∑ p, t p • X p v) = t ᵥ* Ξ v := fun v aux_sym_6589 t => by
    funext k
    rw [hx v aux_sym_6589]
    simp only [map_sum, map_smul, smul_eq_mul, vecMul, dotProduct, Ξ, of_apply]
  let W : Set (complexDef_360 g) := {v | v ∈ U.Ω ∧ (Ξ v).det ≠ 0 ∧ (G v).det ≠ 0}
  have h_step_51250 : IsOpen W := isOpen_iff_mem_nhds.2 fun v aux_sym_6589 =>
    Filter.Eventually.and (U.isOpen.mem_nhds aux_sym_6589.1)
      (((hM.aux_sym_5420 _ h_step_53136.det v aux_sym_6589.1).continuousAt.eventually_ne aux_sym_6589.2.1).and
        ((hM.aux_sym_5420 _ hG.det v aux_sym_6589.1).continuousAt.eventually_ne aux_sym_6589.2.2))
  have hsur : ∀ v ∈ W, ∀ y, fderiv ℂ x v (∑ p, (y ᵥ* (Ξ v)⁻¹) p • X p v) = y := fun v aux_sym_6589 y => by
    rw [hL v aux_sym_6589.1, vecMul_vecMul, nonsing_inv_mul _ aux_sym_6589.2.1.isUnit, vecMul_one]
  have hinj : ∀ v ∈ W, Function.Injective (fderiv ℂ x v) := fun v aux_sym_6589 =>
    (LinearMap.injective_iff_surjective (f := (fderiv ℂ x v).toLinearMap)).2 fun y => ⟨_, hsur v aux_sym_6589 y⟩
  have h_step_3918 : ∀ v ∈ W, (N v).det ≠ 0 := fun v aux_sym_6589 => by
    simp only [N, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero aux_sym_6589.2.2 (isUnit_det_J (Fin g) ℂ).ne_zero) aux_sym_6589.2.2
  obtain ⟨-, aux_sym_10215, h_step_35653, hiv, -⟩ := n0 _ _ W x
  let 𝓐 : Subalgebra ℂ (complexDef_360 g → ℂ) :=
    { carrier := {φ | AnalyticOnNhd ℂ φ W ∧ AuxNs1017 W x φ}
      mul_mem' := fun h h' => ⟨h.1.mul h'.1, (h_step_35653 _ _ h.2 h'.2).2⟩
      add_mem' := fun h h' => ⟨h.1.add h'.1, (h_step_35653 _ _ h.2 h'.2).1⟩
      algebraMap_mem' := fun c => ⟨analyticOnNhd_const, by
        show AuxNs1017 W x fun _ => c
        simpa using aux_sym_10215 (MvPolynomial.C c)⟩ }
  have hA : ∀ {n : Type} {F : complexDef_360 g → Matrix n n ℂ}, AuxNs1096 𝓜 F →
      (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, F (auxDef_2809 γ v) = F v) → AuxNs1096 𝓐 F := fun h h' i j =>
    ⟨(hM.aux_sym_5420 _ (h i j)).mono fun _ aux_sym_6589 => aux_sym_6589.1,
      (hM.alg _ (h i j) fun γ hγ v aux_sym_6589 => by simp only [h' γ hγ v aux_sym_6589]).mono fun _ aux_sym_6589 => aux_sym_6589.1⟩
  have hI : ∀ φ ∈ 𝓐, (∀ v ∈ W, φ v ≠ 0) → (fun v => (φ v)⁻¹) ∈ 𝓐 := fun φ h h0 =>
    ⟨fun v aux_sym_6589 => (h.1 v aux_sym_6589).inv (h0 v aux_sym_6589), hiv φ h.2 h0⟩
  have h_step_48079 := hA h_step_53136 fun γ hγ v aux_sym_6589 => (hinv γ hγ v aux_sym_6589).1
  have aux_sym_5446 := hA hN fun γ hγ v aux_sym_6589 => (hinv γ hγ v aux_sym_6589).2.1
  have hB : ∀ k, AuxNs1096 𝓐 fun v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v) := fun k i j => by
    simp only [Matrix.sum_apply]
    exact sum_mem_of_complex_finset_lem_26 _ fun p => ((aux_sym_5446.aux_decl_130 (hI _ aux_sym_5446.det h_step_3918)).mul
      (hA (hY p) fun γ hγ v aux_sym_6589 => (hinv γ hγ v aux_sym_6589).2.2 p)).smul
        (h_step_48079.aux_decl_130 (hI _ h_step_48079.det fun v aux_sym_6589 => aux_sym_6589.2.1) k p) i j
  have h_step_39296 : ∀ v, v ∈ W ↔ v ∈ U.Ω ∧ (Ξ v).det * (N v).det ≠ 0 := fun v =>
    ⟨fun aux_sym_6589 => ⟨aux_sym_6589.1, mul_ne_zero aux_sym_6589.2.1 (h_step_3918 v aux_sym_6589)⟩, fun aux_sym_6589 => ⟨aux_sym_6589.1, left_ne_zero_of_mul aux_sym_6589.2, fun h0 =>
      aux_sym_6589.2 (by simp only [N, det_mul, h0, mul_zero])⟩⟩
  refine ⟨fun v => (Ξ v).det * (N v).det, 𝓜.mul_mem h_step_53136.det hN.det,
    fun γ hγ v aux_sym_6589 => by simp only [(hinv γ hγ v aux_sym_6589).1, (hinv γ hγ v aux_sym_6589).2.1],
    fun v1 hv1 hd h_step_35943 hch => ((h_step_39296 v1).1 ⟨hv1, fun h0 => ?_, (aux_sym_2202 v1 hv1 hd h_step_35943).2⟩).2, fun v1 hv1 hδ => ?_⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 (aux_sym_2202 v1 hv1 hd h_step_35943).1 t (hch h1)))
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v aux_sym_6589 => ?_, hF.flag, h_step_51250,
    (h_step_39296 v1).2 ⟨hv1, hδ⟩, fun _ aux_sym_6589 => aux_sym_6589.1, hinj, analyticOnNhd_const,
    fun v aux_sym_6589 => ⟨one_ne_zero, aux_sym_6589.2.2⟩, fun k i j => (hB k i j).1, fun v aux_sym_6589 w => ?_,
    fun j => (hM.aux_sym_9447 j).mono fun _ aux_sym_6589 => aux_sym_6589.1, fun k i j => (hB k i j).2⟩, rfl, rfl, Set.ext h_step_39296, hG,
    fun γ hγ => ⟨fun v aux_sym_6589 k => by
      simp only [(hinv γ hγ v aux_sym_6589.1).1, (hinv γ hγ v aux_sym_6589.1).2.1, (hinv γ hγ v aux_sym_6589.1).2.2], hF.aux_sym_2144 γ hγ⟩⟩
  · obtain ⟨ε, hε, hl⟩ := hF.aux_sym_2144 γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v aux_sym_6589⟩
  · simp only [Pi.one_apply, inv_one, one_smul]
    have h1 : G v * ((N v)⁻¹ * ((G v)ᵀ * Matrix.J (Fin g) ℂ)) = 1 :=
      mul_eq_one_comm.1 (by rw [Matrix.mul_assoc]; exact nonsing_inv_mul _ (h_step_3918 v aux_sym_6589).isUnit)
    have h2 : ∀ p, G v * ((N v)⁻¹ * Y p v) = aux_sym_1133 ℂ G v (X p v) := fun p => by
      simp only [Y]
      rw [← Matrix.mul_assoc (N v)⁻¹, ← Matrix.mul_assoc (G v), h1, Matrix.one_mul]
    conv_lhs => rw [← hinj v aux_sym_6589 (hsur v aux_sym_6589 (fderiv ℂ x v w)), complex_sum_eq_of_matrix_lem_2]
    simp only [Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, h2, smul_smul, ← hx v aux_sym_6589.1]
    rw [Finset.sum_comm]
    simp only [vecMul, dotProduct, Finset.sum_smul]


theorem aux_lem_19376 : auxDef_9882 := by
  intro aux_sym_8021 aux_sym_10609 c1 aux_sym_8034 aux_sym_6006 f1 aux_sym_2616 aux_sym_9157 g m _ U P hP aux_sym_5944
  set Z := MvPolynomial.zeroLocus ℂ P with h_step_28647
  have h_step_17180 : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have aux_sym_8036 : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at h_step_17180
    exact hP.ne_top h_step_17180.symm
  obtain ⟨s, hind, halg⟩ := (aux_sym_8021 _ m Z id).1 aux_sym_8036
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have h_step_5858 : AuxNs5657 Z fun z => z ∘ i := hind.of_complex_lem_2 e.injective
  have h_step_3772 : ∀ j, AuxNs1017 Z (fun z => z ∘ i) fun z => z j := fun j =>
    AuxNs1017.of_complex_lem_106 e.symm.injective (by simpa [i] using halg j)
  choose R hR h_step_12408 using h_step_3772
  obtain ⟨Q, hQ⟩ := aux_sym_10609 (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, aux_sym_7206 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => aux_sym_7206 A (z ∘ i) (z j)) hc
    have h2 := h_step_12408 j z hz
    simp only [aux_sym_7206, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ h_step_5858 heq
  rw [h_step_17180] at hdom
  have aux_sym_446 : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [h_step_28647, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨aux_sym_6643, σ, hσ, aux_sym_398⟩ := aux_sym_2616 g m _ U Q Z i aux_sym_446 aux_sym_5944 heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and aux_sym_398.eventually_nhds)
  have h_step_45126 : ∀ w ∈ ball aux_sym_6643 r, (w, σ w) ∈ aux_sym_4316 U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := aux_sym_6643) hr
  obtain ⟨Γ, hΓ, hcov⟩ := aux_sym_8034 g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (aux_sym_6643, σ aux_sym_6643) (h_step_45126 _ h0)
  have hgr : ∀ᶠ w in 𝓝 aux_sym_6643, (w, σ w) ∈ connectedComponentIn (aux_sym_4316 U Q) (aux_sym_6643, σ aux_sym_6643) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball aux_sym_6643 r) := (convex_ball aux_sym_6643 r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (aux_sym_6643, σ aux_sym_6643)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_step_45126 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have h_step_54887 : ∀ p ∈ connectedComponentIn (aux_sym_4316 U Q) (aux_sym_6643, σ aux_sym_6643), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_step_45126 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (aux_sym_4316 U Q) (aux_sym_6643, σ aux_sym_6643), ∀ j,
      AnalyticAt ℂ (fun q : aux_sym_953 g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : aux_sym_953 g (Fin s.card) Empty => q.2.1) (U.aux_sym_5420 _ (h_step_54887 p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (aux_sym_4316 U Q) (aux_sym_6643, σ aux_sym_6643),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨h_step_54887 p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact aux_sym_6006 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨aux_sym_6643, σ, hσ.continuousAt, (hgr.and aux_sym_398).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact aux_sym_6006 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨aux_sym_6643, σ, hσ.continuousAt, (hgr.and aux_sym_398).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    aux_sym_9157 g m U _ P i Q.h _ Γ hP h_step_5858 (fun j => ⟨R j, hR j, h_step_12408 j⟩) hΓ hcov hconn.nonempty hS⟩


end aux_sym_2832.aux_sym_5475
