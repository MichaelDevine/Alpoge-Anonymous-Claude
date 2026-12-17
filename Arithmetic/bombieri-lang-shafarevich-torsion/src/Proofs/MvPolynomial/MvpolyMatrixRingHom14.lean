import Proofs.Matrix.MatrixComplexEq3
import Proofs.Matrix.MatrixRingHomAlgHom5
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq9
import Proofs.Topology.ComplexTendstoEventuallyLe
import Proofs.MvPolynomial.MvpolyMatrixSubmodule38
import Proofs.NumberField.NumberFieldMatrixDetEq4

namespace AuxNs4304.AuxNs98.AuxNs6242

open AuxNs2092.K aux_sym_1701 SchemeGaloisNs CategoryTheory

open private aux_sym_8660 from Proofs.MvPolynomial.MvpolyMatrixSubmodule38

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {m g k : ℕ} {c : AuxNs6103 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))}

private theorem of_matrix_complex_lem_9 {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : aux_sym_8435 Ω r F) :
    aux_sym_8435 Ω r fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  have hc (x : Fin g → ℝ) : aux_sym_822 (-x) = -aux_sym_822 x := funext fun i => by simp [aux_sym_822]
  have hp : aux_sym_5201 Ω (-a) = -aux_sym_5201 Ω a := by simp [aux_sym_5201, hc, Matrix.mulVec_neg, add_comm]
  show F (-a) = _
  rw [e (-a), hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem of_matrix_complex_lem_82 {Ω : Matrix (Fin g) (Fin g) ℂ} : aux_sym_8435 Ω 0 fun _ => 1 :=
  ⟨fun _ => 1, differentiable_const _, fun a => by simp [ex]⟩

private theorem aux_lem_31749 {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : aux_sym_8435 Ω r F) (n : ℕ) :
    aux_sym_8435 Ω (n * r) fun a => F a ^ n := by
  induction n with
  | zero => simpa using of_matrix_complex_lem_82
  | succ n ih =>
    convert aux_sym_8660 ih hF using 1
    · push_cast
      ring
    · funext a
      simp [pow_succ]

theorem aux_lem_29479 (Z : AuxNs6204 c u k) (i : auxDef_6468 g m) : aux_sym_8435 Z.Ω 256 fun a => aux_sym_9001 Z a i := by
  rcases i with ⟨p, q⟩ | b
  · have h1 (j : Fin m) := Z.aux_sym_4241 j
    have h2 (j : Fin m) := of_matrix_complex_lem_9 (Z.aux_sym_4241 j)
    have hp (i : Fin 4 → Fin m) : aux_sym_8435 Z.Ω 4 fun a => Z.aux_decl_263 i a := by
      have := aux_sym_8660 (aux_sym_8660 (h1 (i 0)) (h2 (i 1))) (aux_sym_8660 (h1 (i 2)) (h2 (i 3)))
      norm_num at this
      exact this
    have := aux_sym_8660 (hp p) (aux_lem_31749 (hp q) 63)
    norm_num at this
    exact this
  · exact aux_lem_12550 Z.aux_sym_5808 b

theorem aux_eq_lem_5081 (Z : AuxNs6204 c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (a : V (Fin g)) :
    aux_sym_9001 Z (a + l) = ex (256 * sym a l) • aux_sym_9001 Z a := by
  obtain ⟨l', rfl⟩ := Z.kernel l hl
  funext i
  rcases i with ⟨p, q⟩ | b
  · simp only [aux_sym_9001, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, aux_eq_lem_11749 Z hl, mul_pow, ← eq_of_complex_lem_430]
    rw [show ((63 : ℕ) : ℂ) * (4 * (sym a (aux_sym_5846 l') : ℂ)) = 252 * sym a (aux_sym_5846 l') by push_cast; ring]
    rw [show (256 : ℂ) * sym a (aux_sym_5846 l') = 4 * sym a (aux_sym_5846 l') + 252 * sym a (aux_sym_5846 l') by ring, eq_of_complex_lem_376]
    ring
  · exact congrFun (aux_eq_lem_4770 Z.aux_sym_5808 a l') b

theorem aux_ne_zero_lem_741 (Z : AuxNs6204 c u k) (a : V (Fin g)) : ∃ p, aux_sym_9001 Z a (.inl p) ≠ 0 := by
  obtain ⟨i, hi⟩ := aux_ne_zero_lem_521 Z a
  exact ⟨(i, i), by simpa [aux_sym_9001] using hi⟩

theorem eq_of_complex_lem_688 (Z : AuxNs6204 c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ p, aux_sym_9001 Z a (.inl p) = μ * aux_sym_9001 Z b (.inl p)) : Z.cover a = Z.cover b := by
  obtain ⟨J, aux_sym_5952⟩ := aux_ne_zero_lem_521 Z b
  have h_step_6214 : Z.aux_decl_263 J a ≠ 0 := by
    intro z
    obtain ⟨I, hI⟩ := aux_ne_zero_lem_521 Z a
    have e₁ := h (J, J)
    have e₂ := h (I, I)
    simp only [aux_sym_9001, Sum.elim_inl, z, zero_mul] at e₁ e₂
    have μ₀ : μ = 0 := by
      rcases mul_eq_zero.1 e₁.symm with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 (mul_eq_zero.1 h' |>.resolve_left aux_sym_5952)) aux_sym_5952
    rw [μ₀, zero_mul] at e₂
    exact hI (by simpa using e₂)
  refine eq_of_complex_lem_190 Z (μ := μ * Z.aux_decl_263 J b ^ 63 / Z.aux_decl_263 J a ^ 63) fun I => ?_
  have e := h (I, J)
  simp only [aux_sym_9001, Sum.elim_inl] at e
  field_simp
  linear_combination e

theorem complex_ne_zero_of_ring_hom_alg_hom_lem (Z : AuxNs6204 c u k) {φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014)))}
    (mor : ∀ σ P, (φ σ P).aux_decl_92 = schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    {a a' : V (Fin g)} (h : φ ⟨σ, aux_sym_9917.J.aux_sym_7615.aux_decl_371 hσ⟩ (Z.cover a) = Z.cover a') :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p, σ (aux_sym_9001 Z a (.inl p)) = μ * aux_sym_9001 Z a' (.inl p) := by
  have aux_sym_8187 {x x'} (h : φ ⟨σ, aux_sym_9917.J.aux_sym_7615.aux_decl_371 hσ⟩ (Z.cover x) = Z.cover x') : Z.AuxNs3684 σ x x' :=
    (congrArg aux_sym_3628.aux_decl_92 h).symm.trans (mor _ _)
  have hn : φ ⟨σ, aux_sym_9917.J.aux_sym_7615.aux_decl_371 hσ⟩ (Z.cover (-a)) = Z.cover (-a') := by rw [map_neg, map_neg, h, map_neg]
  obtain ⟨κ, aux_sym_6518, hκ⟩ := complex_ne_zero_lem_35 Z (aux_sym_8187 h)
  obtain ⟨κ', h_step_21933, hκ'⟩ := complex_ne_zero_lem_35 Z (aux_sym_8187 hn)
  refine ⟨(κ * κ') ^ 128, pow_ne_zero _ (mul_ne_zero aux_sym_6518 h_step_21933), fun p => ?_⟩
  simp only [aux_sym_9001, Sum.elim_inl, AuxNs6204.aux_decl_263, map_mul, map_pow, hκ, hκ']
  ring

theorem aux_lem_2351 (Z : AuxNs6204 c u k)
    {φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014)))} (ga : aux_sym_9917.J.aux_sym_10526 Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).aux_decl_92 = schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ w : V (Fin g) → aux_sym_6119 (Fin g) 4 → ℂ, Continuous w ∧
      (∀ l, Z.cover l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a) ∧
      ∀ a a', φ ⟨σ, aux_sym_9917.J.aux_sym_7615.aux_decl_371 hσ⟩ (Z.cover a) = Z.cover a' →
        ∃ c : ℂ, (fun b => σ (aux_sym_317 4 Z.Ω (4 • a) b)) = c • w (4 • a') := by
  classical
  set τ : AuxNs1944.aux_sym_34 (e '' K) := ⟨σ, aux_sym_9917.J.aux_sym_7615.aux_decl_371 hσ⟩ with hτ
  have pre (a' : V (Fin g)) : ∃ a, φ τ (Z.cover a) = Z.cover a' := by
    obtain ⟨a, _, h⟩ := (aux_sym_9917.J.aux_sym_7615.aux_exists_lem_391 ga hσ a').2
    exact ⟨a, h⟩
  choose a₀ ha₀ using pre
  choose μ hμ₀ hμ using fun a' => complex_ne_zero_of_ring_hom_alg_hom_lem Z mor hσ (ha₀ a')
  let J : V (Fin g) → auxDef_6468 g m → ℂ := fun a' i => (μ a')⁻¹ * σ (aux_sym_9001 Z (a₀ a') i)
  have h_step_29801 (a' p) : J a' (.inl p) = aux_sym_9001 Z a' (.inl p) := by
    simp only [J, hμ, ← mul_assoc, inv_mul_cancel₀ (hμ₀ a'), one_mul]
  have gen (a a') (h : φ τ (Z.cover a) = Z.cover a') : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ i, σ (aux_sym_9001 Z a i) = ν * J a' i := by
    have hl : Z.cover (a - a₀ a') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact aux_sym_9917.J.aux_sym_7615.inj τ (h.trans (ha₀ a').symm)
    refine ⟨σ (ex (256 * sym (a₀ a') (a - a₀ a'))) * μ a', mul_ne_zero ((map_ne_zero σ).2 (ne_zero_of_complex_lem_37 _)) (hμ₀ a'),
      fun i => ?_⟩
    have e := congrFun (aux_eq_lem_5081 Z hl (a₀ a')) i
    rw [show a₀ a' + (a - a₀ a') = a by abel, Pi.smul_apply, smul_eq_mul] at e
    simp only [J, e, map_mul]
    field_simp [hμ₀ a']
  have h_step_31733 (l) (hl : Z.cover l = 0) (a') : J (a' + l) = ex (256 * sym a' l) • J a' := by
    have h : φ τ (Z.cover (a₀ (a' + l))) = Z.cover a' := by rw [ha₀, map_add, hl, add_zero]
    obtain ⟨ν, -, hν⟩ := gen _ _ h
    have e₁ (i) : J (a' + l) i = ((μ (a' + l))⁻¹ * ν) * J a' i := by
      change (μ (a' + l))⁻¹ * σ (aux_sym_9001 Z (a₀ (a' + l)) i) = _
      rw [hν]
      ring
    obtain ⟨p, hp⟩ := aux_ne_zero_lem_741 Z a'
    have e₂ := e₁ (.inl p)
    rw [h_step_29801, h_step_29801, congrFun (aux_eq_lem_5081 Z hl a') (.inl p), Pi.smul_apply, smul_eq_mul] at e₂
    have e₃ : (μ (a' + l))⁻¹ * ν = ex (256 * sym a' l) := (mul_right_cancel₀ hp e₂).symm
    funext i
    rw [e₁, e₃]
    rfl
  let S : Set (auxDef_6468 g m → ℂ) := ⋂ (P : MvPolynomial (auxDef_6468 g m) ℂ)
    (_ : ∀ a (c : ℂ), MvPolynomial.eval (c • aux_sym_9001 Z a) P = 0), {v | MvPolynomial.eval v (P.map (σ : ℂ →+* ℂ)) = 0}
  have ev (y : auxDef_6468 g m → ℂ) (P : MvPolynomial (auxDef_6468 g m) ℂ) :
      MvPolynomial.eval (fun i => σ (y i)) (P.map (σ : ℂ →+* ℂ)) = σ (MvPolynomial.eval y P) :=
    (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y P).symm
  have h_step_5151 (v) : v ∈ S ↔ ∃ (x : V (Fin g)) (d : ℂ), v = fun i => σ (d * aux_sym_9001 Z x i) := by
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro aux_sym_6589
      by_cases v₀ : v = 0
      · exact ⟨0, 0, by rw [v₀]; funext i; simp⟩
      have y₀ : (fun i => σ.symm (v i)) ≠ 0 := fun z => v₀ (funext fun i => by
        simpa using congrArg σ (congrFun z i))
      obtain ⟨x, d, hx⟩ := complex_eq_of_mvpoly_eval_lem_3 Z (fun l hl a => aux_eq_lem_5081 Z hl a) (aux_lem_29479 Z)
        (fun a z => (aux_ne_zero_lem_741 Z a).elim fun p hp => hp (congrFun z p)) y₀ fun P hP => by
          have e := ev (fun i => σ.symm (v i)) P
          simp only [RingEquiv.apply_symm_apply] at e
          rw [aux_sym_6589 P hP] at e
          exact (map_eq_zero_iff _ σ.injective).1 e.symm
      refine ⟨x, d, funext fun i => ?_⟩
      have := congrArg σ (congrFun hx i)
      simpa using this
    · rintro ⟨x, d, rfl⟩ P hP
      rw [show (fun i => σ (d * aux_sym_9001 Z x i)) = fun i => σ ((d • aux_sym_9001 Z x) i) from rfl, ev, hP, map_zero]
  have closed : IsClosed S := isClosed_iInter fun P => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  let G : V (Fin g) → ((Fin 4 → Fin m) × (Fin 4 → Fin m)) → ℂ := fun a' p => aux_sym_9001 Z a' (.inl p)
  let W : V (Fin g) → aux_sym_6119 (Fin g) 4 → ℂ := fun a' b => J a' (.inr b)
  have elim (a') : Sum.elim (G a') (W a') = J a' := funext fun i => by
    rcases i with p | b
    · exact (h_step_29801 a' p).symm
    · rfl
  have cont : Continuous W := by
    refine continuous_of_complex_lem_18 closed (fun v aux_sym_6589 d => ?_) (continuous_pi fun p => (aux_lem_29479 Z (.inl p)).continuous_lem_6)
      (fun a' => ?_) (fun v aux_sym_6589 z => ?_) (fun a' v aux_sym_6589 => ?_)
    · obtain ⟨x, d', rfl⟩ := (h_step_5151 v).1 aux_sym_6589
      exact (h_step_5151 _).2 ⟨x, σ.symm d * d', funext fun i => by simp [mul_assoc]⟩
    · rw [elim, h_step_5151]
      exact ⟨a₀ a', σ.symm (μ a')⁻¹, funext fun i => by simp [J]⟩
    · obtain ⟨x, d, rfl⟩ := (h_step_5151 v).1 aux_sym_6589
      obtain ⟨p, hp⟩ := aux_ne_zero_lem_741 Z x
      have : d = 0 := by
        have := z p
        simp only [map_mul, mul_eq_zero, map_eq_zero_iff _ σ.injective] at this
        exact this.resolve_right hp
      funext i
      simp [this]
    · obtain ⟨x, d, hx⟩ := (h_step_5151 _).1 aux_sym_6589
      obtain ⟨x', hx'⟩ := ga.mem τ x
      obtain ⟨κ, aux_sym_6518, hκ⟩ := complex_ne_zero_of_ring_hom_alg_hom_lem Z mor hσ hx'.symm
      have aux_sym_1626 : Z.cover a' = Z.cover x' := eq_of_complex_lem_688 Z (μ := σ d * κ) fun p => by
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hκ] at this
        rw [this]
        ring
      obtain ⟨ν, -, hν⟩ := gen x a' (hx'.symm.trans aux_sym_1626.symm)
      have one : σ d * ν = 1 := by
        obtain ⟨p, hp⟩ := aux_ne_zero_lem_741 Z a'
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hν, h_step_29801] at this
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
      rw [← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_12879, aux_eq_lem_5470]
      push_cast
      ring
    funext b
    simp only [W, e, h_step_31733 l hl, Pi.smul_apply, smul_eq_mul, s]
  · obtain ⟨ν, -, hν⟩ := gen a a' h
    refine ⟨ν, funext fun b => ?_⟩
    have e : (4 : ℝ)⁻¹ • (4 • a') = a' := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    simp only [Pi.smul_apply, smul_eq_mul, W, e]
    exact hν (.inr b)

end AuxNs4304.AuxNs98.AuxNs6242
