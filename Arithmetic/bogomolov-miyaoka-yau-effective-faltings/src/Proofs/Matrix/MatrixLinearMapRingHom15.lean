import Proofs.Matrix.MatrixDetLinearMapNeZero2
import Proofs.Scheme.SchemeNumberFieldMvpoly7
import Proofs.NumberField.NumberFieldMvpolyMatrix73

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def complexDef_335 (κ : ℂ) (k : ℕ) (z : auxDef_5114 (Fin h)) (l : (Fin h →
    ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * aux_decl_655 1 (aux_decl_185 k l) (matrixComplexDef_110 W) z

structure AuxNs3271 (v : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114 (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, matrixComplexDef_131 W (v a) = M *ᵥ matrixComplexDef_131 W a
  integral : ∀ l, ∃ m, v (aux_sym_1429 l) = aux_sym_1429 m

structure AuxNs1135 (R : Subring ℂ) (r t : ℕ) (B : auxDef_5114 (Fin h) → auxDef_5114 (Fin h) →
    ℝ) (F : auxDef_5114 (Fin h) → ℂ) : Prop where
  aux_sym_5811 : ∃ (v : auxDef_5114 (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = complexExpDef_7 (v a ⬝ᵥ matrixComplexDef_131 W a) * f (matrixComplexDef_131 W a)) ∧ ∀ a b,
      v a ⬝ᵥ matrixComplexDef_131 W b = v b ⬝ᵥ matrixComplexDef_131 W a + B a b
  period : ∀ l x, complexExpDef_7 (B (r ^ 2 • aux_sym_1429 l) x) * F (x + r ^ 2 • aux_sym_1429 l) =
    ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (aux_decl_185 (r ^ i) l) ∈ R

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ}
    {R : Subring ℂ}
  {x z : auxDef_5114 (Fin h)} {B B' : auxDef_5114 (Fin h) → auxDef_5114 (Fin h) →
    ℝ} {F G : auxDef_5114 (Fin h) → ℂ} {v w : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114 (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {N Q' : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114
    (Fin h)} {Q : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114 (Fin g)}
  {q : ℕ}

private theorem aux_eq_lem_15245 (φ : auxDef_5114 (Fin h) →ₗ[ℝ] ℝ) :
    ∃ x, ∀ c, auxDef_850 x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : auxDef_5114 (Fin h)) + ∑ i, c.1 i • (Pi.single i 1,
    0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [auxDef_850, dotProduct, mul_comm]

private theorem complex_eq_zero_lem_18 (hW : AuxNs628 W) :
    ∃ J : auxDef_5114 (Fin h) → auxDef_5114 (Fin h),
    (∀ a, matrixComplexDef_131 W (J a) = Complex.I • matrixComplexDef_131 W a) ∧
      (∀ a b, auxDef_850 (J a) b = auxDef_850 (J b) a) ∧
      ∀ a, auxDef_850 (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.complex_eq_lem_496
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : auxDef_5114 (Fin h) → auxDef_5114 (Fin h), ∀ a,
    matrixComplexDef_131 W (J a) = Complex.I • matrixComplexDef_131 W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (matrixComplexDef_131 W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← aux_eq_lem_7457]
    funext i
    simp [matrixComplexDef_131, complexDef_592]
  have re : ∀ a, (fun i => (matrixComplexDef_131 W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, aux_sym_5952]
    funext i
    simp
  have aux_sym_10228 : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, aux_sym_5952, aux_sym_5952, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, auxDef_850 a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ
    (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (eq_of_complex_lem_152 hW.1 (complexDef_592 a.1)
      (complexDef_592 b.1))
    rw [← re, ← re]
    simp only [matrixComplexDef_131, complexDef_592, dotProduct, Complex.re_sum, Complex.re_ofReal_mul,
      Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, auxDef_850] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x :=
    fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, auxDef_850 (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, aux_sym_10228, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, aux_sym_5952, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by
    simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem eq_of_matrix_complex_lem_278 (hW : AuxNs628 W) {J : auxDef_5114 (Fin g) →
    auxDef_5114 (Fin g)} {J' : auxDef_5114 (Fin h) → auxDef_5114 (Fin h)}
    (aux_sym_5952 : ∀ a, matrixComplexDef_131 Ω (J a) = Complex.I • matrixComplexDef_131 Ω a) (hJ' : ∀ a,
      matrixComplexDef_131 W (J' a) = Complex.I • matrixComplexDef_131 W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, matrixComplexDef_131 W (N a) = M *ᵥ matrixComplexDef_131 Ω a)
      (a : auxDef_5114 (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.complex_eq_lem_496
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, aux_sym_5952, hJ', hM, mulVec_smul])

theorem aux_eq_lem_14466 (e : ∀ a, auxDef_850 x a = auxDef_850 z a) : x = z := by
  ext i
  · simpa [auxDef_850, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [auxDef_850, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem aux_lem_6433 : AuxNs3271 W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, aux_eq_zero_lem_1519.symm⟩⟩
  funext i
  simp [matrixComplexDef_131, complexDef_592, mulVec, dotProduct]

theorem AuxNs3271.comp (aux_sym_6589 : AuxNs3271 W v) (hw : AuxNs3271 W w) :
    AuxNs3271 W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := aux_sym_6589.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact aux_sym_6589.integral m

theorem AuxNs3271.aux_lem_29803 (aux_sym_6589 : AuxNs3271 W v) (hW : AuxNs628 W) :
    ∃ w, AuxNs3271 W w ∧ ∀ a c, auxDef_850 (w a) c = auxDef_850 a (v c) := by
  choose u hu using fun a : auxDef_5114 (Fin h) => aux_eq_lem_15245
    { toFun c := auxDef_850 a (v c)
      map_add' c d := by rw [map_add, aux_eq_lem_11614]
      map_smul' t c := by rw [map_smul, aux_eq_lem_14144]; rfl }
  replace hu : ∀ a c, auxDef_850 (u a) c = auxDef_850 a (v c) := hu
  let w : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114 (Fin h) :=
    { toFun := u
      map_add' a b := aux_eq_lem_14466 fun c => by
        rw [aux_eq_lem_10640, hu, hu, hu, aux_eq_lem_10640]
      map_smul' t a := aux_eq_lem_14466 fun c => by
        rw [aux_eq_lem_8181, hu, hu, aux_eq_lem_8181]; rfl }
  refine ⟨w, ⟨?_, fun l => aux_eq_lem_1553 fun m => ?_⟩, hu⟩
  · obtain ⟨J, aux_sym_5952, symm, -⟩ := complex_eq_zero_lem_18 hW
    obtain ⟨P, hP⟩ := hW.complex_eq_lem_496
    have comm : ∀ a, w (J a) = J (w a) := fun a => aux_eq_lem_14466 fun c => by
      change auxDef_850 (u _) _ = auxDef_850 (J (u a)) c
      rw [hu, symm, ← eq_of_matrix_complex_lem_278 hW aux_sym_5952 aux_sym_5952 aux_sym_6589.complex, aux_eq_lem_15463, ← hu,
        ← aux_eq_lem_15463, symm]
    have unit : ∀ y, P (w (P.symm (Complex.I • y))) = Complex.I • P (w (P.symm y)) := fun y => by
      have : P.symm (Complex.I • y) = J (P.symm y) := P.injective (by
        rw [P.apply_symm_apply, hP, aux_sym_5952, ← hP, P.apply_symm_apply])
      rw [this, comm, hP, aux_sym_5952]
    let T : (Fin h → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
      { toFun y := P (w (P.symm y))
        map_add' y y' := by simp only [map_add]
        map_smul' t y := by
          have e : ∀ y : Fin h → ℂ, t • y = t.re • y + t.im • Complex.I • y := fun y => by
            rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
          simp only [RingHom.id_apply, e, map_add, map_smul, unit] }
    refine ⟨LinearMap.toMatrix' T, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [T]
  · obtain ⟨m', e⟩ := aux_sym_6589.integral m
    exact ⟨_, by rw [aux_eq_lem_15463]; change -auxDef_850 (u _) _ = _; rw [hu, e,
      ← aux_eq_lem_15463,  aux_eq_lem_11825]⟩

theorem AuxNs3983.AuxNs2878.aux_lem_29803 (r : X.AuxNs2878 W N Q' Q q n) :
    AuxNs3271 W (N ∘ₗ Q) ∧
    ∃ w, AuxNs3271 W w ∧ (∀ a c, auxDef_850 (w a) c = auxDef_850 a (N (Q c))) ∧
      ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have aux_sym_8038 : AuxNs3271 W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.aux_sym_1762.1.1
    obtain ⟨M', hM'⟩ := r.aux_sym_1762.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.aux_sym_1139 l
    rw [LinearMap.comp_apply, e]
    exact r.aux_sym_10976 m hm
  obtain ⟨w, hw, adj⟩ := aux_sym_8038.aux_lem_29803 r.aux_sym_5808
  have e : ∀ a, w (N a) = Q' a := fun a => aux_eq_lem_14466 fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨aux_sym_8038, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, aux_sym_5952, -⟩ := complex_eq_zero_lem_18 X.aux_sym_5808
    obtain ⟨J', hJ', -, pos⟩ := complex_eq_zero_lem_18 r.aux_sym_5808
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← eq_of_matrix_complex_lem_278 r.aux_sym_5808 aux_sym_5952 hJ' r.aux_sym_1762.2.1.1, r.adjoint, r.square]
      simp [auxDef_850])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := aux_eq_lem_14466 fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [auxDef_850, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end AuxNs4304

end
