import Proofs.Matrix.MatrixLinearMapSubring
import Proofs.Matrix.MatrixComplexComap

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 aux_sym_1701 Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
  {x z : V (Fin h)} {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem aux_eq_lem_3360 (φ : V (Fin h) →ₗ[ℝ] ℝ) : ∃ x, ∀ c, sym x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : V (Fin h)) + ∑ i, c.1 i • (Pi.single i 1, 0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [sym, dotProduct, mul_comm]

private theorem complex_eq_zero_lem_18 (hW : aux_sym_4990 W) : ∃ J : V (Fin h) → V (Fin h),
    (∀ a, aux_sym_5201 W (J a) = Complex.I • aux_sym_5201 W a) ∧ (∀ a b, sym (J a) b = sym (J b) a) ∧
      ∀ a, sym (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.aux_lem_29120
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : V (Fin h) → V (Fin h), ∀ a, aux_sym_5201 W (J a) = Complex.I • aux_sym_5201 W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (aux_sym_5201 W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← aux_eq_lem_14910]
    funext i
    simp [aux_sym_5201, aux_sym_822]
  have re : ∀ a, (fun i => (aux_sym_5201 W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, aux_sym_5952]
    funext i
    simp
  have aux_sym_10228 : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, aux_sym_5952, aux_sym_5952, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, sym a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (eq_of_complex_lem_972 hW.1 (aux_sym_822 a.1) (aux_sym_822 b.1))
    rw [← re, ← re]
    simp only [aux_sym_5201, aux_sym_822, dotProduct, Complex.re_sum, Complex.re_ofReal_mul, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, sym] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, sym (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, aux_sym_10228, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, aux_sym_5952, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem eq_of_matrix_complex_lem_278 (hW : aux_sym_4990 W) {J : V (Fin g) → V (Fin g)} {J' : V (Fin h) → V (Fin h)}
    (aux_sym_5952 : ∀ a, aux_sym_5201 Ω (J a) = Complex.I • aux_sym_5201 Ω a) (hJ' : ∀ a, aux_sym_5201 W (J' a) = Complex.I • aux_sym_5201 W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, aux_sym_5201 W (N a) = M *ᵥ aux_sym_5201 Ω a) (a : V (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.aux_lem_29120
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, aux_sym_5952, hJ', hM, mulVec_smul])

theorem aux_eq_lem_893 (e : ∀ a, sym x a = sym z a) : x = z := by
  ext i
  · simpa [sym, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem aux_lem_6433 : AuxNs3271 W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, aux_eq_zero_lem_1117.symm⟩⟩
  funext i
  simp [aux_sym_5201, aux_sym_822, mulVec, dotProduct]

theorem AuxNs3271.comp (aux_sym_6589 : AuxNs3271 W v) (hw : AuxNs3271 W w) : AuxNs3271 W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := aux_sym_6589.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact aux_sym_6589.integral m

theorem AuxNs3271.aux_lem_29803 (aux_sym_6589 : AuxNs3271 W v) (hW : aux_sym_4990 W) :
    ∃ w, AuxNs3271 W w ∧ ∀ a c, sym (w a) c = sym a (v c) := by
  choose u hu using fun a : V (Fin h) => aux_eq_lem_3360
    { toFun c := sym a (v c)
      map_add' c d := by rw [map_add, aux_eq_lem_11325]
      map_smul' t c := by rw [map_smul, aux_eq_lem_9227]; rfl }
  replace hu : ∀ a c, sym (u a) c = sym a (v c) := hu
  let w : V (Fin h) →ₗ[ℝ] V (Fin h) :=
    { toFun := u
      map_add' a b := aux_eq_lem_893 fun c => by rw [aux_eq_lem_12285, hu, hu, hu, aux_eq_lem_12285]
      map_smul' t a := aux_eq_lem_893 fun c => by rw [aux_eq_lem_6377, hu, hu, aux_eq_lem_6377]; rfl }
  refine ⟨w, ⟨?_, fun l => aux_eq_lem_6472 fun m => ?_⟩, hu⟩
  · obtain ⟨J, aux_sym_5952, symm, -⟩ := complex_eq_zero_lem_18 hW
    obtain ⟨P, hP⟩ := hW.aux_lem_29120
    have comm : ∀ a, w (J a) = J (w a) := fun a => aux_eq_lem_893 fun c => by
      change sym (u _) _ = sym (J (u a)) c
      rw [hu, symm, ← eq_of_matrix_complex_lem_278 hW aux_sym_5952 aux_sym_5952 aux_sym_6589.complex, aux_eq_lem_2536, ← hu, ← aux_eq_lem_2536, symm]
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
    exact ⟨_, by rw [aux_eq_lem_2536]; change -sym (u _) _ = _; rw [hu, e, ← aux_eq_lem_2536, aux_eq_lem_5543]⟩

theorem AuxNs3983.AuxNs2878.aux_lem_29803 (r : X.AuxNs2878 W N Q' Q q n) : AuxNs3271 W (N ∘ₗ Q) ∧
    ∃ w, AuxNs3271 W w ∧ (∀ a c, sym (w a) c = sym a (N (Q c))) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have aux_sym_8038 : AuxNs3271 W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.aux_sym_1762.1.1
    obtain ⟨M', hM'⟩ := r.aux_sym_1762.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.aux_sym_1139 l
    rw [LinearMap.comp_apply, e]
    exact r.aux_sym_10976 m hm
  obtain ⟨w, hw, adj⟩ := aux_sym_8038.aux_lem_29803 r.aux_sym_5808
  have e : ∀ a, w (N a) = Q' a := fun a => aux_eq_lem_893 fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨aux_sym_8038, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, aux_sym_5952, -⟩ := complex_eq_zero_lem_18 X.aux_sym_5808
    obtain ⟨J', hJ', -, pos⟩ := complex_eq_zero_lem_18 r.aux_sym_5808
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← eq_of_matrix_complex_lem_278 r.aux_sym_5808 aux_sym_5952 hJ' r.aux_sym_1762.2.1.1, r.adjoint, r.square]
      simp [sym])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := aux_eq_lem_893 fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [sym, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end AuxNs4304
