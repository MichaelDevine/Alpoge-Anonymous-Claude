import Proofs.MvPolynomial.MvpolyMatrixSumIff
import Proofs.Matrix.MatrixLinearMapRingHom
import Proofs.NumberField.NumberFieldMatrixLinearMapDefs2
import Proofs.NumberField.NumberFieldMatrixDetNeZero
import Proofs.Matrix.MatrixLinearMapComplexNeZero

namespace aux_sym_9917

open AuxNs1944 aux_sym_2950 aux_sym_1701 AuxNs2092.K Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] {M : AuxStruct297}
  [NumberField M] {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 n → aux_sym_4014} {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ aux_sym_1701.AuxStruct291 n)}
  {θ' : aux_sym_9092 n' → aux_sym_4014} {Φ' : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n' ⧸ aux_sym_1701.AuxStruct291 n')} {e : aux_sym_4014 →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_3454 (k : ℕ) (a : aux_sym_9092 n) : aux_sym_152 (k • a) = (k : ℝ) • aux_sym_152 a := by ext <;> simp [aux_sym_152]

omit [DecidableEq n'] [Fintype n'] in
theorem eq_of_linear_map_lem_2 (φ : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n') : ∃ T : V n →L[ℝ] V n', ∀ a, T (aux_sym_152 a) = aux_sym_152 (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => aux_sym_152 (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' aux_sym_152 aux_eq_lem_12072).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' aux_sym_152 aux_eq_lem_12072).toRatLinearMap.comp φ) fun i => by
      have : aux_sym_152 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [aux_sym_152, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (aux_sym_152 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem aux_eq_lem_2802 (h : aux_sym_4990 Ω) (l : (n → ℤ) × (n → ℤ)) : aux_sym_79 1 ((2 : ℝ) • aux_sym_5846 l) (aux_sym_4578 Ω) = aux_sym_4578 Ω := by
  have := h.complex_eq_lem_402 ((2 : ℤ) • l)
  rw [aux_sym_6445.aux_eq_lem_10001, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem aux_eq_lem_4091 (h : aux_sym_4990 Ω) {u l : aux_sym_9092 n} (hu : 2 • u ∈ aux_sym_1701.AuxStruct291 n) (hl : l ∈ aux_sym_1701.AuxStruct291 n) :
    aux_sym_79 1 (aux_sym_152 (2 • l)) (aux_sym_79 1 (aux_sym_152 u) (aux_sym_4578 Ω)) = aux_sym_79 1 (aux_sym_152 u) (aux_sym_4578 Ω) := by
  obtain ⟨z, hz⟩ := MvpolyMatrixNs52.aux_lem_21247 hu hl
  obtain ⟨x, hx⟩ := AuxNs4764.aux_iff_lem_1106.1 hl
  have := eq_of_complex_lem_1000 1 (aux_sym_152 u) (aux_sym_152 (2 • l)) (aux_sym_4578 Ω)
  rw [aux_eq_lem_3454 2 l, hx, Nat.cast_ofNat, aux_eq_lem_2802 h] at this
  rw [eq_of_complex_lem_1000, aux_eq_lem_3454 2 l, hx, Nat.cast_ofNat, this, add_comm, aux_sym_6445.aux_eq_lem_2536 (aux_sym_152 u)]
  congr 1
  refine aux_sym_6445.eq_of_complex_lem_13 z ?_
  rw [← hx, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_2536, ← Rat.cast_intCast (α := ℂ), ← hz, ← Complex.ofReal_ratCast,
    ← aux_eq_lem_2617, aux_eq_lem_3454, aux_sym_6445.aux_eq_lem_6377]
  push_cast
  ring

theorem prod_eq_lem_79 (h : AuxNs199 Ω Ω' φ N) (h_step_54887 : aux_sym_4990 Ω) (h_step_27742 : aux_sym_4990 Ω') : ∃ T : ι → V n → V n',
    (∀ i a, T i (aux_sym_152 a) = aux_sym_152 (φ i a)) ∧ ∀ u : ι → aux_sym_9092 n', (∀ i, 2 • u i ∈ aux_sym_1701.AuxStruct291 n') →
      aux_sym_8435 Ω 1 (fun a => ∏ i, aux_sym_79 1 (aux_sym_152 (u i)) (aux_sym_4578 Ω') (T i a)) ∧ ∀ l, aux_sym_79 1 (((2 * N : ℕ) : ℝ) • aux_sym_5846 l)
        (fun a => ∏ i, aux_sym_79 1 (aux_sym_152 (u i)) (aux_sym_4578 Ω') (T i a)) = fun a => ∏ i, aux_sym_79 1 (aux_sym_152 (u i)) (aux_sym_4578 Ω') (T i a) := by
  choose T hT using fun i => eq_of_linear_map_lem_2 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => aux_lem_32952.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, aux_eq_lem_2617]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨aux_sym_8435.aux_decl_100 h_step_54887 (l := fun _ => 1) (fun _ => h_step_27742)
    (fun _ => h_step_27742.aux_sym_5811.aux_sym_79 h_step_27742 _) (fun i => (T i).toLinearMap) A (fun i x => aux_lem_32952.induction_on
      (p := fun x => aux_sym_5201 Ω' (T i x) = A i *ᵥ aux_sym_5201 Ω x) x
      (isClosed_eq (by unfold aux_sym_5201 aux_sym_822; fun_prop) (by unfold aux_sym_5201 aux_sym_822; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := AuxNs4764.aux_eq_lem_13947 (aux_sym_6445.aux_lem_4014 l)
  have aux_sym_3055 := AuxNs4764.aux_iff_lem_1106.2 ⟨l, hw⟩
  rw [aux_sym_79, ← s, ← hw, ← aux_eq_lem_3454, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (aux_eq_lem_4091 h_step_27742 (hu i) (h.den i w aux_sym_3055)) _

noncomputable def auxDef_10708 (E : ℚ → aux_sym_4014) (θ : aux_sym_9092 n → aux_sym_4014) (b a : aux_sym_9092 n) : aux_sym_4014 := E (aux_sym_4960 b a) * θ (a + b)

omit [DecidableEq n] in
theorem aux_eq_lem_12632 (k : aux_sym_6412 e Ω c E θ) (b a : aux_sym_9092 n) :
    aux_sym_79 1 (aux_sym_152 b) (aux_sym_4578 Ω) (aux_sym_152 a) = c * e (auxDef_10708 E θ b a) := by
  rw [aux_sym_79, ← aux_eq_lem_12072, k.aux_sym_5344, auxDef_10708, map_mul, k.ex, aux_eq_lem_2617, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_12411 {m : ℕ} (b : aux_sym_6119 n m) : aux_sym_152 (aux_sym_9366 b) = aux_sym_283 b := by ext <;> simp [aux_sym_152, aux_sym_9366, aux_sym_283]

theorem aux_eq_lem_9387 (k : aux_sym_6412 e Ω c E θ) (a : aux_sym_9092 n) (b : aux_sym_6119 n 2) :
    AuxNs2092.K.aux_sym_317 2 Ω (aux_sym_152 ((2 : ℚ)⁻¹ • a)) b = c * e (auxDef_10708 E θ (aux_sym_9366 b) a) := by
  rw [AuxNs2092.K.aux_sym_317, ← aux_eq_lem_3454, ← aux_eq_lem_12411, aux_eq_lem_12632 k, two_nsmul, ← add_smul]
  norm_num

theorem aux_ne_zero_lem_413 (k : aux_sym_6412 e Ω c E θ) (a : aux_sym_9092 n) : ∃ b : aux_sym_6119 n 2, c * e (auxDef_10708 E θ (aux_sym_9366 b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.aux_ne_zero_lem_1108 even_two two_ne_zero _)).imp fun b h => aux_eq_lem_9387 k a b ▸ h

theorem AuxNs199.aux_decl_264 (h : AuxNs199 Ω Ω' φ N) (h_step_54887 : aux_sym_4990 Ω) (k' : aux_sym_6412 e Ω' c' E θ') :
    ∃ (y : aux_sym_9092 n) (u : aux_sym_9092 n') (d : ℂ), (2 * N) • y ∈ aux_sym_1701.AuxStruct291 n ∧ 2 • u ∈ aux_sym_1701.AuxStruct291 n' ∧
      ∀ a, aux_sym_4578 Ω (aux_sym_152 a) = d * e (∑ b : aux_sym_6119 n (2 * N),
        let x := (2 * N) • aux_sym_9366 b
        E (x.1 ⬝ᵥ x.2 + aux_sym_4960 x a + aux_sym_4960 y (a + x)) *
          ∏ i, E (aux_sym_4960 u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := prod_eq_lem_79 h h_step_54887 k'.sg
  obtain ⟨β, hβ⟩ := aux_ne_zero_lem_413 k' 0
  obtain ⟨s1, s2⟩ := t2 (fun _ => aux_sym_9366 β) fun i => MvpolyMatrixNs52.aux_mem_lem_1292 two_ne_zero _
  have v : ∀ a, ∏ i, aux_sym_79 1 (aux_sym_152 (aux_sym_9366 β)) (aux_sym_4578 Ω') (T i (aux_sym_152 a)) =
      c' ^ Fintype.card ι * e (∏ i, auxDef_10708 E θ' (aux_sym_9366 β) (φ i a)) := fun a => by
    simp only [t1, aux_eq_lem_12632 k', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod]
  generalize hF : (fun a => ∏ i, aux_sym_79 1 (aux_sym_152 (aux_sym_9366 β)) (aux_sym_4578 Ω') (T i a)) = F at s1 s2
  replace v : ∀ a, F (aux_sym_152 a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using aux_sym_6445.aux_sym_5281 h_step_54887 (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (aux_sym_6445.complex_card_eq_lem_9 (m := 2 * N) (F := F)) (aux_sym_152 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-aux_sym_9366 b, aux_sym_9366 β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (MvpolyMatrixNs52.aux_mem_lem_1292 N2 b), MvpolyMatrixNs52.aux_mem_lem_1292 two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (aux_sym_152 (a - aux_sym_9366 b))
  rw [Pi.smul_apply, aux_sym_79, ← aux_eq_lem_12411, ← aux_eq_lem_12072, sub_add_cancel, aux_eq_lem_2617, smul_eq_mul, aux_sym_6445.P,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (aux_sym_6445.aux_ne_zero_lem_866 _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : aux_sym_5846 (aux_sym_6445.up x) = aux_sym_152 ((2 * N) • aux_sym_9366 x) := by
    rw [aux_eq_lem_3454, aux_eq_lem_12411, aux_sym_6445.aux_sym_10726, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((aux_sym_6445.up x).1 ⬝ᵥ (aux_sym_6445.up x).2 : ℤ) : ℂ) =
      (((2 * N) • aux_sym_9366 x).1 ⬝ᵥ ((2 * N) • aux_sym_9366 x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • aux_sym_9366 x = (fun i => (x.1 i : ℚ), fun i => (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [aux_sym_6445.up, dotProduct]
  simp only [Pi.smul_apply, aux_sym_6445.S, aux_sym_79, smul_eq_mul, e₁, e₂, ← aux_eq_lem_12411, ← aux_eq_lem_12072, aux_eq_lem_2617, v]
  generalize (2 * N) • aux_sym_9366 x = w, aux_sym_9366 b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← aux_sym_6445.aux_lem_32162, ← aux_sym_6445.aux_lem_32162, mul_left_comm (c' ^ _), ← mul_assoc (ex _) (ex _), ← aux_sym_6445.aux_lem_32162]
  congr 2
  simp only [aux_sym_4960, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, add_dotProduct, neg_dotProduct, dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end aux_sym_9917
