import Proofs.Scheme.SchemeNumberFieldMvpolyMem
import Proofs.MvPolynomial.MvpolyPolyMatrix93
import Proofs.Matrix.MatrixLinIndepLinearMap3

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)} {T : auxDef_5114 (Fin c) →ₗ[ℝ] auxDef_5114
    (Fin g)} {Λ : AddSubgroup (auxDef_5114 (Fin g))}

private theorem complex_deriv_lem_38 (h : AuxNs628 Ω) (N : ℕ) :
    Differentiable ℂ (matrixComplexDef_132 N Ω) :=
  differentiableOn_univ.1 (complex_of_matrix_deriv_lem_3 (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem eq_of_complex_lem_1069 (t x y : ℂ) (m : ℕ) :
    complexExpDef_7 t * x * (complexExpDef_7 t * y) ^ m = complexExpDef_7 ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, eq_of_complex_lem_1045, one_mul, complexExpDef_7, complexExpDef_7, ← Complex.exp_nat_mul,
    mul_left_comm (m : ℂ)]
  ring

private theorem complex_sum_eq_lem_4 (h : AuxNs628 Ω) (hN : Even N) (N₀ : N ≠ 0) :
    ∃ m : ℕ, ∀ b b', ∃ u : auxDef_246 (Fin g) N → ℂ,
    ∀ z, matrixComplexDef_132 2 Ω z b * matrixComplexDef_132 2 Ω z b' ^ m = ∑ i,
      u i * matrixComplexDef_132 N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : auxDef_6720 2 Ω a b * auxDef_6720 2 Ω a b' ^ m =
      complexExpDef_7 (N ^ 2 * (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a)) * (matrixComplexDef_132 2 Ω
        (matrixComplexDef_131 Ω a) b * matrixComplexDef_132 2 Ω (matrixComplexDef_131 Ω a) b' ^ m) := by
    simp only [h.aux_eq_lem_5758, Pi.smul_apply, smul_eq_mul,
      eq_of_complex_lem_1069]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => matrixComplexDef_132 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((complex_deriv_lem_38 h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ :=
    h.complex_sum_eq_lem_35 (F := fun x =>
    auxDef_6720 2 Ω ((N : ℝ)⁻¹ • x) b * auxDef_6720 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, complex_eq_lem_556, Prod.smul_fst, complex_eq_lem_749, smul_dotProduct,
        dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [aux_decl_655, smul_add, inv_smul_smul₀ N₁,
        h.aux_eq_lem_14488 even_two, Pi.smul_apply, smul_eq_mul, eq_of_complex_lem_1069]
      rw [← mul_assoc, ← eq_of_complex_lem_1045, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm,
        aux_eq_lem_8181, aux_eq_lem_8181,
        aux_eq_lem_15463]
      convert one_mul _
      convert aux_eq_lem_15405
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (ne_zero_of_complex_lem_14 _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg _ (congrFun (h.aux_eq_lem_5758 N a) i)).trans
      (mul_left_comm _ _ _)

theorem aux_lem_13428 (h : AuxNs628 Ω) (hN : Even N) (N₀ : N ≠ 0) :
    AuxNs1173 (matrixComplexDef_132 N Ω) (auxDef_170 Ω) := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  have e : ∀ a,
    matrixComplexDef_132 N Ω (P a) = complexExpDef_7
    (-((N : ℂ) ^ 2 * (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a))) • auxDef_6720 N Ω a := fun a => by
    rw [h.aux_eq_lem_5758, smul_smul, ← eq_of_complex_lem_1045, neg_add_cancel,
      aux_eq_lem_15405, one_smul, hP]
  have ne : ∀ z, matrixComplexDef_132 N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (ne_zero_of_complex_lem_14 _) (h.aux_ne_zero_lem_59 hN N₀ a)
  obtain ⟨m, hm⟩ := complex_sum_eq_lem_4 h hN N₀
  refine ⟨complex_deriv_lem_38 h N, ne, fun z t κ k => ?_, fun z w =>
    ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (aux_lem_27088 h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((aux_lem_27088 h).ne_zero z)
    have b₁ : matrixComplexDef_132 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.eq_zero_of_complex_deriv_lem_20 (z := z)
      (c := κ - m * matrixComplexDef_132 2 Ω z b' ^ (m - 1) * fderiv ℂ
      (matrixComplexDef_132 2 Ω) z t b' / matrixComplexDef_132 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (complex_deriv_of_norm_lem (complex_deriv_lem_38 h 2) z 0
      t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (complex_deriv_of_norm_lem (complex_deriv_lem_38 h N) z 0 t)
        i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ,
      ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((aux_lem_27088 h).ne_zero w)
    have key (b) :
      matrixComplexDef_132 2 Ω z b * matrixComplexDef_132 2 Ω z b' ^ m = κ *
      (matrixComplexDef_132 2 Ω w b * matrixComplexDef_132 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : matrixComplexDef_132 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((aux_lem_27088 h).fibre z w).1
      ⟨κ * matrixComplexDef_132 2 Ω w b' ^ m / matrixComplexDef_132 2 Ω z b' ^ m, funext fun b =>
      ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := iff_of_matrix_complex_lem_2.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.aux_eq_lem_14488 hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (ne_zero_of_complex_lem_14 _)]⟩

theorem AuxNs5788.complex_iff_lem_49 (h_step_54887 : AuxNs628 Ω) (h : AuxNs5788 Ω Ω' T) (hN : Even N)
    (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • aux_sym_1429 l) = aux_sym_1429 l') : ∃ f L, AuxNs1173 f L ∧
      (∀ a, matrixComplexDef_131 Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • aux_sym_1429 l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧
        f (matrixComplexDef_131 Ω' a) = κ • aux_sym_296 N Ω (T a) := by
  obtain ⟨P, hP⟩ := h_step_54887.complex_eq_lem_496
  obtain ⟨Q, hQ⟩ := h.aux_sym_5808.complex_eq_lem_496
  obtain ⟨A, hA⟩ := h.linear
  have E := aux_lem_13428 h_step_54887 hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (matrixComplexDef_131 Ω' a) = matrixComplexDef_131 Ω ((N : ℝ)⁻¹ • T a) := by
    rw [complex_eq_lem_556, hA]
    simp [B]
  have mem (a) : B (matrixComplexDef_131 Ω' a) ∈ auxDef_170 Ω ↔ ∃ l, T a = (N : ℝ) • aux_sym_1429 l := by
    rw [hB, iff_of_matrix_complex_lem_2, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨matrixComplexDef_132 N Ω ∘ B, (auxDef_170 Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩,
        mem,
    fun a => ⟨(complexExpDef_7 ((N : ℂ) ^ 2 * (complexDef_592 ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ matrixComplexDef_131 Ω
      ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (ne_zero_of_complex_lem_14 _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.complex_fld_17 _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [auxDef_850, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))),
      ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [aux_sym_1429]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (ne_zero_of_complex_lem_14 _),
      ← h_step_54887.aux_eq_lem_5758]
    funext b
    rw [aux_eq_lem_15779 h_step_54887, auxDef_6720, smul_inv_smul₀ N₁]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)} {T : auxDef_5114 (Fin c) →ₗ[ℝ] auxDef_5114
    (Fin g)}

noncomputable def linearMapComapDef (T : auxDef_5114 (Fin c) →ₗ[ℝ] auxDef_5114 (Fin g)) :
    AddSubgroup (auxDef_5114 (Fin c)) :=
  (auxDef_3356 g).comap T.toAddMonoidHom

theorem aux_iff_lem_1738 {a : auxDef_5114 (Fin c)} :
    a ∈ linearMapComapDef T ↔ ∃ l, T a = aux_sym_1429 l :=
  exists_congr fun _ => eq_comm

namespace AuxNs5788

theorem aux_le_lem_5962 (h : AuxNs5788 Ω Ω' T) : linearMapComapDef T ≤ auxDef_3356 c :=
  fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem eq_of_linear_map_lem_36 (h : AuxNs5788 Ω Ω' T) (he : AuxNs5517 Ω e) (δ₀ : δ ≠ 0)
    (aux_sym_1762 : ∀ l, ∃ l', δ • e (aux_sym_1429 l) = aux_sym_1429 l')
      (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • aux_sym_1429 l ∈ linearMapComapDef T) ∧ ∀ b ∈ auxDef_7210 (linearMapComapDef T), ∃ l,
      T b = e (aux_sym_1429 l) := by
  let D := ((auxDef_3356 g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = aux_sym_1429 l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (aux_sym_1762 l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : AuxNs1177 D x) : δ • x ∈ linearMapComapDef T := by
    refine aux_iff_lem_1738.2 (aux_eq_lem_1553 fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • aux_sym_1429 l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ,
      aux_eq_lem_14144] at hn
    rw [aux_eq_lem_15463, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_8181,
      hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k =>
    ⟨_, k ▸ aux_eq_lem_11825 l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ :=
    aux_mem_lem_141 le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_14144] at hn ⊢
    rw [aux_eq_lem_15463, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem aux_sym_3218 (h_step_54887 : AuxNs628 Ω) (h : AuxNs5788 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • aux_sym_1429 l ∈ linearMapComapDef T) (L : (auxDef_246 (Fin g) N →
      ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (auxDef_1742 c N * (auxDef_3356 c).relIndex
        (auxDef_7210 (linearMapComapDef T))) ∧
      ∀ a, eval (L (aux_sym_296 N Ω (T a))) Q = 0 := by
  have J₀ := (aux_ne_zero_lem_464 δ₀ h.aux_le_lem_5962 exponent).1
  obtain ⟨R, hR, hi⟩ := AuxNs401.mvpoly_lin_indep_exists_lem (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (auxDef_3356 c).relIndex (auxDef_7210 (linearMapComapDef T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [auxDef_1742, mul_assoc]
  refine AuxNs401.mvpoly_complex_ne_zero_of_lin_indep_lem_2 (fun a => L (aux_sym_296 N Ω (T a))) hR hi fun hi => ?_
  have form (u) :=
    AuxNs6166.eval (N := N) (Ω := Ω) (x := fun a => L (aux_sym_296 N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (aux_sym_296 N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => aux_sym_296 N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => AuxNs6166.add) AuxNs6166.aux_sym_256 fun b _ =>
      (AuxNs6166.const _).mul (aux_lem_24613 h_step_54887 hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := card_le_of_lin_indep_complex_lem h.aux_sym_5808 hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.aux_le_lem_5962 exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using AuxNs4011.aux_decl_100 h.aux_sym_5808 (α := Unit)
        (fun _ => h_step_54887) (fun _ => (form u).aux_sym_5811)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := aux_iff_lem_1738.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [aux_decl_655, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem le_of_complex_lem_100 (h_step_54887 : AuxNs628 Ω) (h : AuxNs5788 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • aux_sym_1429 l ∈ linearMapComapDef T) {S : Set (auxDef_5114 (Fin g) →
      ℂ)} (hS : ∀ F ∈ S, AuxNs6166 N Ω 1 F)
    {H : AddSubgroup (auxDef_5114 (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S,
      F (T ((N : ℝ) • a)) = 0) (le : linearMapComapDef T ≤ H)
    (finite : (linearMapComapDef T).relIndex H ≠ 0) : (linearMapComapDef T).relIndex H ≤
      auxDef_1742 c N * (auxDef_3356 c).relIndex (auxDef_7210 (linearMapComapDef T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ :=
    h.complex_iff_lem_49 h_step_54887 hN N₀ δ₀ fun l => aux_iff_lem_1738.1 (exponent l)
  obtain ⟨P, hP⟩ := h.aux_sym_5808.complex_eq_lem_496
  let φ : auxDef_5114 (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (matrixComplexDef_131 Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = linearMapComapDef T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul,
      aux_iff_lem_1738,
      smul_right_inj N₁]
  have aux_sym_1139 (z) : ∃ a, z = matrixComplexDef_131 Ω' ((N : ℝ) • a) :=
    ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (linearMapComapDef T).relIndex H = Nat.card (H.map φ) :=
    ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.aux_lem_451 (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ aux_sym_296 N Ω a) ∈ S}) fun z => ?_)
  · refine (h.aux_sym_3218 h_step_54887 hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := aux_sym_1139 z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, eval_eq_lem_43 hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := aux_sym_1139 z
    obtain ⟨κ, aux_sym_6518, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap,
      AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right aux_sym_6518]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := h_step_54887.complex_sum_eq_lem_35 hN N₀ (F := F) (by
      simpa using (hS F hF).aux_sym_5811) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ aux_sym_296 N Ω a :=
      hs.trans (funext fun a => by simp [dotProduct, aux_eq_lem_15779 h_step_54887])
    exact k s hF

end AuxNs5788

theorem aux_lem_4143 : matrixComplexDef_189 := by
  intro g N Ω H S h_step_54887 hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (auxDef_5114 (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).aux_sym_5811.continuous_lem_6 continuous_const
  have period (l) : (N : ℝ) • aux_sym_1429 l ∈ H := (hH _).2 fun F hF => by
    simpa [aux_decl_655, ne_zero_of_complex_lem_14, (hH _).1 H.zero_mem F hF] using congrFun
      ((hS F hF).period l) 0
  let W : Submodule ℝ (auxDef_5114 (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v aux_sym_6589 t => (smul_smul t s v).symm ▸ aux_sym_6589 _ }
  obtain ⟨e, he, hW⟩ := iff_of_submodule_complex_lem_2 h_step_54887 W fun v aux_sym_6589 w hw t => (hH _).2 fun F hF =>
    aux_sym_8435.eq_zero_of_complex_lem_6 (hS F hF).aux_sym_5811 hw (fun s => (hH _).1 (aux_sym_6589 s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (aux_sym_1429 l - e (aux_sym_1429 l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.aux_lem_21336 fun K hK => by
    refine ((of_compact_norm_lem (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v aux_sym_6589 =>
        ((hW v).2 fun t => (aux_sym_6589 t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset
        ?_
    · simpa using (aux_sym_6589 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have aux_sym_1762 (l) :
    ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (aux_sym_1429 l) = aux_sym_1429 l' :=
    (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [aux_eq_lem_5877, aux_eq_lem_14980, aux_eq_lem_14980, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.aux_lem_479.matrix_linear_map_le_lem h_step_54887 δ₀ aux_sym_1762
  obtain ⟨exponent, dual⟩ := hT.eq_of_linear_map_lem_36 he.aux_lem_479 δ₀ aux_sym_1762 range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : linearMapComapDef T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := aux_ne_zero_lem_1100 δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v aux_sym_6589 => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 :=
        ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using aux_sym_6589 (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : auxDef_850 v b = 0 := by
        rw [← hT.form, zero, aux_eq_lem_15463, aux_eq_zero_lem_1142, neg_zero]
      ext i
      · simpa [auxDef_850] using form (0, Pi.single i 1)
      · simpa [auxDef_850] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.le_of_complex_lem_100 h_step_54887 hN N₀ δ₀ exponent hS (H := H') (fun a => by
    rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := aux_ne_zero_lem_464 δ₀ hT.aux_le_lem_5962 exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (linearMapComapDef T).relIndex H' ≤ auxDef_1742 g N ^ 2 := by
    refine upper.trans
      ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold auxDef_1742
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ :=
    aux_iff_lem_1738.1 (nsmul_mem ((linearMapComapDef T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ),
    smul_comm (N : ℝ)]⟩

end AuxNs4304

end
