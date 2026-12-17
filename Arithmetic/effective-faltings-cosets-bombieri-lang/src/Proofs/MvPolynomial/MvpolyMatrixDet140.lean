import Proofs.NumberField.NumberFieldMatrixDetDefs4
import Proofs.NumberField.NumberFieldMvpolyPolyIff3

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open MvPolynomial Matrix

variable {g k N q q' r : ℕ} {ι : Type} {X : AuxNs3983 g k ⊤} {ψ : ι → auxDef_5114 (Fin g) →
    ℂ} {E : auxDef_5114 (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem deriv_lem_31 {t : ℝ} (h : AuxNs4011 Ω t E)
    (a v : auxDef_5114 (Fin g)) :
    DifferentiableAt ℝ (fun s : ℝ => E (a + s • v)) 0 := by
  obtain ⟨f, hf, e⟩ := h
  have d : Differentiable ℂ fun s : ℂ =>
      complexExpDef_7 (t * ((complexDef_592 a.1 + s • complexDef_592 v.1) ⬝ᵥ
        (matrixComplexDef_131 Ω a + s • matrixComplexDef_131 Ω v))) * f (matrixComplexDef_131 Ω a + s • matrixComplexDef_131 Ω v) :=
    (complex_deriv_lem_52.comp (by unfold dotProduct; fun_prop)).mul (hf.comp (by fun_prop))
  simpa only [e, aux_eq_lem_8354, complex_eq_lem_556, Prod.fst_add, Prod.smul_fst, aux_eq_lem_15005,
    complex_eq_lem_749] using
    (d ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal.differentiableAt

private theorem eq_of_matrix_complex_lem_159 {T T' : Matrix ι (Option (Fin g)) ℂ} {α β : ℂ} {γ : Fin g → ℂ}
    (h₀ : ∀ l, T' l none = α * T l none) (h₁ : ∀ l i,
      T' l (some i) = β * T l (some i) + γ i * T l none) :
    aux_sym_4365 T' = (α * β ^ g) • aux_sym_4365 T := by
  funext I
  have e₁ : T'.submatrix I id = of fun r j => j.elim α (fun _ => 1) *
      (of fun r j => j.elim (T (I r) none) fun i => T' (I r) (some i)) r j := by
    ext r (_ | i) <;> simp [h₀]
  have e₂ : (of fun r (j : Option (Fin g)) => j.elim (T (I r) none) fun i =>
    T' (I r) (some i)).det =
      (of fun r (j : Option (Fin g)) => j.elim 1 (fun _ => β) * T.submatrix I id r j).det := by
    refine (det_transpose _).symm.trans
      ((det_eq_of_forall_row_eq_smul_add_const (fun j => j.elim 0 γ) none rfl ?_).trans
        (det_transpose _))
    rintro (_ | i) r <;> simp [h₁]
  rw [aux_sym_4365, e₁, det_mul_row, e₂, det_mul_row]
  simp [aux_sym_4365, mul_assoc]

theorem mvpoly_eval_eq_zero_of_complex_lem_4 [Fintype ι] (h : ∀ l, AuxNs4011 Ω q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ a, eval (ψ · a) Q = 0) (a j) :
      ∑ l, eval (ψ · a) (pderiv l Q) * matrixComplexDerivDef_28 ψ a l j = 0 := by
  obtain _ | i := j
  · have e := congrArg (eval (ψ · a)) hQ.sum_X_mul_pderiv
    simpa [matrixComplexDerivDef_28, zero, mul_comm] using e
  · have e := deriv_of_complex_lem_4 (x := fun (s : ℝ) l => ψ l (a + s • (0, Pi.single i 1)))
      (fun l => (deriv_lem_31 (h l) a _).hasDerivAt) Q
    simp only [zero, zero_smul, add_zero] at e
    exact e.unique (hasDerivAt_const _ _)

theorem sum_eq_of_complex_lem_26 {α : Type} [Fintype α] {φ : α → ι → auxDef_5114 (Fin g) → ℂ} (h : ∀ u l,
    AuxNs4011 Ω q (φ u l)) (w : α → ι → ℂ)
    (a l j) : matrixComplexDerivDef_28 (fun l x => ∑ u, w u l * φ u l x) a l j = ∑ u,
      w u l * matrixComplexDerivDef_28 (φ u) a l j := by
  obtain _ | i := j
  · rfl
  · exact (HasDerivAt.fun_sum fun u _ => (deriv_lem_31 (h u l) a _).hasDerivAt.const_mul
      (w u l)).deriv

theorem aux_eq_lem_4044 (h : ∀ l, AuxNs4011 Ω q (ψ l))
    (hE : AuxNs4011 Ω q' E) (a) :
    aux_sym_4365 (matrixComplexDerivDef_28 (fun l x => ψ l x * E x) a) = E a ^ (g + 1) • aux_sym_4365 (matrixComplexDerivDef_28 ψ a) := by
  rw [pow_succ']
  refine eq_of_matrix_complex_lem_159 (γ := fun i => deriv (fun s : ℝ => E (a + s • (0, Pi.single i 1))) 0)
    (fun l => mul_comm _ _) fun l i => ?_
  refine ((deriv_lem_31 (h l) a _).hasDerivAt.fun_mul
    (deriv_lem_31 hE a _).hasDerivAt).deriv.trans ?_
  simp only [matrixComplexDerivDef_28, of_apply, Option.elim, zero_smul, add_zero]
  ring

private theorem complex_deriv_lem_111 (h : AuxNs628 Ω) (a : auxDef_5114 (Fin g)) (i : Fin g)
    (b : auxDef_246 (Fin g) N) :
    HasDerivAt (fun s : ℝ => aux_sym_296 N Ω (a + (0, Pi.single i s)) b)
      (2 * Real.pi * Complex.I * aux_sym_288 N Ω a b (some i) +
      -(Real.pi * Complex.I * a.1 i) * aux_sym_288 N Ω a b none) 0 := by
  have d := (deriv_of_complex_lem_30 (((hasDerivAt_id (0 : ℂ)).const_mul (-(a.1 i : ℂ))).const_add
    (auxDef_850 (auxDef_9866 b) a : ℂ))).fun_mul
    (complex_deriv_lem_53 h (a + auxDef_9866 b) i)
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal using 1
  · funext s
    have e : complexDef_592 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [complexDef_592, Pi.single_apply]
      split_ifs <;> simp
    simp only [aux_sym_296, aux_sym_288, of_apply, matrixComplexOptionDef_12, Option.elim, one_mul, ← tsum_mul_left,
      ← eq_of_complex_lem_1045]
    refine tsum_congr fun l => congrArg complexExpDef_7 ?_
    simp only [auxDef_850, Prod.fst_add, Prod.snd_add, add_zero, aux_eq_lem_15005, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply, id]
    push_cast
    ring
  · simp only [aux_sym_288, of_apply, id, Complex.ofReal_zero, mul_zero, add_zero]
    rw [matrixComplexOptionDef_12, matrixComplexOptionDef_12]
    simp only [Option.elim, one_mul]
    ring

theorem complex_ne_zero_lem_74 (h : AuxNs628 Ω) (N₀ : N ≠ 0) (a) : ∃ c : ℂ, c ≠ 0 ∧
    aux_sym_4365 (matrixComplexDerivDef_28 (fun b x => aux_sym_296 N Ω ((N : ℝ) • x) b) a) = c • aux_decl_207 N Ω
      ((N : ℝ) • a) := by
  refine ⟨1 * (N * (2 * Real.pi * Complex.I)) ^ g,
    mul_ne_zero one_ne_zero
      (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 N₀) Complex.two_pi_I_ne_zero)),
    eq_of_matrix_complex_lem_159 (T := aux_sym_288 N Ω ((N : ℝ) • a)) (γ := fun i =>
      N * -(Real.pi * Complex.I * ((N : ℝ) • a).1 i))
      (fun b => (one_mul _).symm) fun b i => ?_⟩
  have d := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => (N : ℝ) * s)
    (by simpa only [mul_zero] using complex_deriv_lem_111 h ((N : ℝ) • a) i b)
      ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ))
  have e (s : ℝ) :
    (N : ℝ) • (a + s • (0, Pi.single i 1)) = (N : ℝ) • a + (0, Pi.single i (N * s)) := by
    ext u <;> simp [Pi.single_apply]
  simp only [matrixComplexDerivDef_28, of_apply, Option.elim, e]
  refine d.deriv.trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem aux_eq_lem_5888 (N₀ : N ≠ 0) (hN : Even N) :
    ∃ e : auxDef_246 (Fin g) 2 → auxDef_246 (Fin g) N, ∀ b,
    auxDef_9866 (e b) = auxDef_9866 b := by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀.ne'
  refine ⟨fun b => (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩), fun b => ?_⟩
  ext i <;> simp only [auxDef_9866, Nat.cast_mul, mul_div_mul_right _ _ m₁]

theorem aux_lem_4461 (N₀ : N ≠ 0) (hN : Even N) : matrixComplexDef_2 g N := by
  intro Ω h a zero
  obtain ⟨e, he⟩ := aux_eq_lem_5888 (g := g) N₀ hN
  refine aux_lem_5712 g Ω h a (funext fun I => Eq.trans (congrArg det ?_) (congrFun zero (e ∘ I)))
  ext r j
  simp only [aux_sym_288, submatrix_apply, of_apply, Function.comp_apply, he]

theorem eq_of_complex_lem_359 (h : AuxNs628 Ω) (N₀ : N ≠ 0) (hN : Even N)
    {a a' : auxDef_5114 (Fin g)} {c : ℂ}
    (e : aux_sym_296 N Ω a = c • aux_sym_296 N Ω a') : ∃ l, a = a' + aux_sym_1429 l := by
  obtain ⟨f, hf⟩ := aux_eq_lem_5888 (g := g) N₀ hN
  have key (x : auxDef_5114 (Fin g)) (b) :
    auxDef_6720 2 Ω ((2 : ℝ)⁻¹ • x) b = aux_sym_296 N Ω x (f b) := by
    rw [aux_eq_lem_15779 h, hf, auxDef_6720, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  obtain ⟨l, hl⟩ := h.eq_of_complex_lem_28 (a := (2 : ℝ)⁻¹ • a) (a' :=
    (2 : ℝ)⁻¹ • a') (c := c) (funext fun b => by
    rw [Pi.smul_apply, key, key, e, Pi.smul_apply])
  refine ⟨(2 : ℤ) • l, ?_⟩
  rw [aux_eq_lem_14980, Int.cast_ofNat, ← smul_inv_smul₀ (two_ne_zero (α := ℝ)) a, hl, smul_add,
    smul_inv_smul₀ two_ne_zero]

end AuxNs4304
