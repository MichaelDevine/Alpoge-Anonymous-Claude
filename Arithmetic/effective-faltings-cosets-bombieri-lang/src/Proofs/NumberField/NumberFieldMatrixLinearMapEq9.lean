import Proofs.Measure.MeasureIntermediateFieldNumberField9
import Proofs.Matrix.MatrixLinearMapRingHom16

section

open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {M : intermediateFieldDef_80}
  [NumberField M] {E : ℚ → auxDef_6726} {θ : auxDef_12653 n →
    auxDef_6726} {Φ : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n)}
  {θ' : auxDef_12653 n' → auxDef_6726} {Φ' : auxDef_8156 M →* AddMonoid.End
    (auxDef_12653 n' ⧸ auxDef_6338 n')} {e : auxDef_6726 →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → auxDef_12653 n →ₗ[ℚ] auxDef_12653 n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem aux_eq_lem_5706 (k : ℕ) (a : auxDef_12653 n) :
    aux_sym_10426 (k • a) = (k : ℝ) • aux_sym_10426 a := by ext <;> simp [aux_sym_10426]

omit [DecidableEq n'] [Fintype n'] in
theorem eq_of_linear_map_lem_28 (φ : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n') :
    ∃ T : auxDef_5114 n →L[ℝ] auxDef_5114 n', ∀ a, T (aux_sym_10426 a) = aux_sym_10426 (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => aux_sym_10426 (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' aux_sym_10426 aux_eq_lem_2824).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' aux_sym_10426 aux_eq_lem_2824).toRatLinearMap.comp φ) fun i => by
      have : aux_sym_10426 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [aux_sym_10426, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (aux_sym_10426 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem aux_eq_lem_16592 (h : AuxNs628 Ω) (l : (n → ℤ) × (n → ℤ)) :
    aux_decl_655 1 ((2 : ℝ) • aux_sym_1429 l) (matrixComplexDef_110 Ω) = matrixComplexDef_110 Ω := by
  have := h.complex_eq_lem_72 ((2 : ℤ) • l)
  rw [aux_eq_lem_14980, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem aux_lem_10624 (h : AuxNs628 Ω) {u l : auxDef_12653 n}
    (hu : 2 • u ∈ auxDef_6338 n) (hl : l ∈ auxDef_6338 n) :
    aux_decl_655 1 (aux_sym_10426 (2 • l)) (aux_decl_655 1 (aux_sym_10426 u) (matrixComplexDef_110 Ω)) =
      aux_decl_655 1 (aux_sym_10426 u) (matrixComplexDef_110 Ω) := by
  obtain ⟨z, hz⟩ := aux_eq_lem_10841 hu hl
  obtain ⟨x, hx⟩ := aux_iff_lem_353.1 hl
  have := eq_of_complex_lem_118 1 (aux_sym_10426 u) (aux_sym_10426 (2 • l)) (matrixComplexDef_110 Ω)
  rw [aux_eq_lem_5706 2 l, hx, Nat.cast_ofNat,
    aux_eq_lem_16592 h] at this
  rw [eq_of_complex_lem_118, aux_eq_lem_5706 2 l, hx, Nat.cast_ofNat, this,
    add_comm, aux_eq_lem_15463 (aux_sym_10426 u)]
  congr 1
  refine eq_of_complex_lem_233 z ?_
  rw [← hx, aux_eq_lem_8181, aux_eq_lem_15463, ← Rat.cast_intCast (α := ℂ), ← hz,
    ← Complex.ofReal_ratCast,
    ← aux_eq_lem_5770, aux_eq_lem_5706, aux_eq_lem_8181]
  push_cast
  ring

theorem prod_eq_lem_29 (h : AuxNs2145 Ω Ω' φ N) (h_step_54887 : AuxNs628 Ω)
    (h_step_27742 : AuxNs628 Ω') : ∃ T : ι → auxDef_5114 n → auxDef_5114 n',
    (∀ i a, T i (aux_sym_10426 a) = aux_sym_10426 (φ i a)) ∧ ∀ u : ι → auxDef_12653 n',
      (∀ i, 2 • u i ∈ auxDef_6338 n') →
      AuxNs4011 Ω 1 (fun a => ∏ i, aux_decl_655 1 (aux_sym_10426 (u i)) (matrixComplexDef_110 Ω')
        (T i a)) ∧ ∀ l, aux_decl_655 1 (((2 * N : ℕ) : ℝ) • aux_sym_1429 l)
        (fun a => ∏ i, aux_decl_655 1 (aux_sym_10426 (u i)) (matrixComplexDef_110 Ω') (T i a)) = fun a => ∏ i,
          aux_decl_655 1 (aux_sym_10426 (u i)) (matrixComplexDef_110 Ω') (T i a) := by
  choose T hT using fun i => eq_of_linear_map_lem_28 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, auxDef_850 (T i x) (T i y) = auxDef_850 x y :=
    fun x y => aux_lem_33020.induction_on₂
    (p := fun x y => ∑ i, auxDef_850 (T i x) (T i y) = auxDef_850 x y)
    (isClosed_eq (by unfold auxDef_850; fun_prop) (by
      unfold auxDef_850; fun_prop)) (fun a b => by
      simp only [hT, aux_eq_lem_5770]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨AuxNs4011.aux_decl_100 h_step_54887 (l := fun _ => 1) (fun _ =>
    h_step_27742)
    (fun _ => h_step_27742.aux_lem_17611.aux_decl_655 h_step_27742 _) (fun i =>
      (T i).toLinearMap) A (fun i x => aux_lem_33020.induction_on
      (p := fun x => matrixComplexDef_131 Ω' (T i x) = A i *ᵥ matrixComplexDef_131 Ω x) x
      (isClosed_eq (by unfold matrixComplexDef_131 complexDef_592; fun_prop) (by
        unfold matrixComplexDef_131 complexDef_592; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := aux_eq_lem_14696 (aux_lem_18651 l)
  have aux_sym_3055 := aux_iff_lem_353.2 ⟨l, hw⟩
  rw [aux_decl_655, ← s, ← hw, ← aux_eq_lem_5706, Complex.ofReal_sum,
    Finset.mul_sum,
    show ∀ f : ι → ℂ, complexExpDef_7 (∑ i, f i) = ∏ i, complexExpDef_7 (f i) from fun f => by
      rw [complexExpDef_7, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (aux_lem_10624 h_step_27742 (hu i) (h.den i w aux_sym_3055)) _

noncomputable def auxDef_11566 (E : ℚ → auxDef_6726) (θ : auxDef_12653 n →
    auxDef_6726) (b a : auxDef_12653 n) : auxDef_6726 := E (auxDef_2073 b a) * θ (a + b)

omit [DecidableEq n] in
theorem aux_eq_lem_11452 (k : MatrixRingHomComplexStruct e Ω c E θ) (b a : auxDef_12653 n) :
    aux_decl_655 1 (aux_sym_10426 b) (matrixComplexDef_110 Ω) (aux_sym_10426 a) = c * e
      (auxDef_11566 E θ b a) := by
  rw [aux_decl_655, ← aux_eq_lem_2824, k.aux_sym_5344, auxDef_11566, map_mul, k.ex,
    aux_eq_lem_5770, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

theorem aux_eq_lem_12952 (k : MatrixRingHomComplexStruct e Ω c E θ) (a : auxDef_12653 n)
    (b : auxDef_246 n 2) :
    auxDef_6720 2 Ω (aux_sym_10426 ((2 : ℚ)⁻¹ • a)) b = c * e (auxDef_11566 E θ
      (auxDef_8180 b) a) := by
  rw [auxDef_6720, ← aux_eq_lem_5706, ← aux_eq_lem_14394,
    aux_eq_lem_11452 k, two_nsmul, ← add_smul]
  norm_num

theorem aux_ne_zero_lem_279 (k : MatrixRingHomComplexStruct e Ω c E θ) (a : auxDef_12653 n) :
    ∃ b : auxDef_246 n 2, c * e (auxDef_11566 E θ (auxDef_8180 b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.aux_ne_zero_lem_59 even_two two_ne_zero _)).imp fun b h =>
    aux_eq_lem_12952 k a b ▸ h

theorem AuxNs2145.complex_sum_eq_lem_60 (h : AuxNs2145 Ω Ω' φ N) (h_step_54887 : AuxNs628 Ω)
    (k' : MatrixRingHomComplexStruct e Ω' c' E θ') :
    ∃ (y : auxDef_12653 n) (u : auxDef_12653 n') (d : ℂ), (2 * N) • y ∈ auxDef_6338 n ∧
      2 • u ∈ auxDef_6338 n' ∧
      ∀ a, matrixComplexDef_110 Ω (aux_sym_10426 a) = d * e (∑ b : auxDef_246 n (2 * N),
        let x := (2 * N) • auxDef_8180 b
        E (x.1 ⬝ᵥ x.2 + auxDef_2073 x a + auxDef_2073 y (a + x)) *
          ∏ i, E (auxDef_2073 u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := prod_eq_lem_29 h h_step_54887 k'.sg
  obtain ⟨β, hβ⟩ := aux_ne_zero_lem_279 k' 0
  obtain ⟨s1, s2⟩ :=
    t2 (fun _ => auxDef_8180 β) fun i => aux_mem_lem_1873 two_ne_zero _
  have v : ∀ a, ∏ i, aux_decl_655 1 (aux_sym_10426 (auxDef_8180 β)) (matrixComplexDef_110 Ω')
    (T i (aux_sym_10426 a)) =
      c' ^ Fintype.card ι * e (∏ i, auxDef_11566 E θ' (auxDef_8180 β) (φ i a)) :=
        fun a => by
    simp only [t1, aux_eq_lem_11452 k', Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, map_prod]
  generalize hF :
    (fun a => ∏ i, aux_decl_655 1 (aux_sym_10426 (auxDef_8180 β)) (matrixComplexDef_110 Ω') (T i a)) =
    F at s1 s2
  replace v : ∀ a, F (aux_sym_10426 a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using complex_eq_lem_600 h_step_54887 (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (complex_card_eq_lem_17 (m := 2 * N) (F := F)) (aux_sym_10426 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-auxDef_8180 b, auxDef_8180 β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (aux_mem_lem_1873 N2
      b), aux_mem_lem_1873 two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (aux_sym_10426 (a - auxDef_8180 b))
  rw [Pi.smul_apply, aux_decl_655, ← aux_eq_lem_14394, ← aux_eq_lem_2824,
    sub_add_cancel, aux_eq_lem_5770, smul_eq_mul, aux_sym_4475,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (ne_zero_of_complex_lem_14 _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : aux_sym_1429 (auxDef_12637 x) = aux_sym_10426 ((2 * N) • auxDef_8180 x) := by
    rw [aux_eq_lem_5706, aux_eq_lem_14394,
      aux_eq_lem_14743, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((auxDef_12637 x).1 ⬝ᵥ (auxDef_12637 x).2 : ℤ) : ℂ) =
      (((2 * N) • auxDef_8180 x).1 ⬝ᵥ ((2 * N) • auxDef_8180 x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • auxDef_8180 x = (fun i => (x.1 i : ℚ), fun i =>
      (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [auxDef_12637, dotProduct]
  simp only [Pi.smul_apply, complexDef_20, aux_decl_655, smul_eq_mul, e₁, e₂,
    ← aux_eq_lem_14394, ← aux_eq_lem_2824, aux_eq_lem_5770, v]
  generalize (2 * N) • auxDef_8180 x = w, auxDef_8180 b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, mul_left_comm (c' ^ _), ← mul_assoc (complexExpDef_7 _) (complexExpDef_7 _),
      ← eq_of_complex_lem_1045]
  congr 2
  simp only [auxDef_2073, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, neg_dotProduct,
      dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end aux_sym_4781.AuxNs5210

end

section

open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5247
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace aux_sym_4781.AuxNs5210

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediateFieldDef_80} [NumberField M] {e : auxDef_7082 →+* ℂ} {ε : ℚ →
    auxDef_7082}
section
variable (q : n ≃ n')

def auxDef_10411 (a : auxDef_5114 n') : auxDef_5114 n := (a.1 ∘ q, a.2 ∘ q)

def linearMapDef_72 : auxDef_12653 n' →ₗ[ℚ] auxDef_12653 n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem aux_eq_lem_9361 (a : auxDef_5114 n) : auxDef_10411 q (auxDef_10411 q.symm a) = a := by
  ext <;> simp [auxDef_10411]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem aux_eq_lem_4699 (a : auxDef_12653 n) :
    linearMapDef_72 q (linearMapDef_72 q.symm a) = a := by ext <;> simp [linearMapDef_72]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem aux_mem_lem_509 {a : auxDef_12653 n'} (h : a ∈ auxDef_6338 n') :
    linearMapDef_72 q a ∈ auxDef_6338 n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem aux_eq_lem_9845 (a b : auxDef_5114 n') :
    auxDef_850 (auxDef_10411 q a) (auxDef_10411 q b) = auxDef_850 a b := by
  simp only [auxDef_850, auxDef_10411, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem aux_eq_lem_12145 (a b : auxDef_12653 n') :
    auxDef_2073 (linearMapDef_72 q a) (linearMapDef_72 q b) = auxDef_2073 a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q)
    (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem eq_of_matrix_complex_lem_269 (Ω : Matrix n' n' ℂ) (x : n' → ℂ) :
    Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem eq_of_matrix_complex_lem_177 (Ω : Matrix n' n' ℂ) (a : auxDef_5114 n') :
    matrixComplexDef_131 (Ω.submatrix q q) (auxDef_10411 q a) = matrixComplexDef_131 Ω a ∘ q :=
  congrArg (· + complexDef_592 a.2 ∘ q) (eq_of_matrix_complex_lem_269 q Ω (complexDef_592 a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem eq_of_matrix_complex_lem_123 (Ω : Matrix n' n' ℂ) (a : auxDef_5114 n') :
    complexDef_592 (auxDef_10411 q a).1 ⬝ᵥ matrixComplexDef_131 (Ω.submatrix q q)
      (auxDef_10411 q a) = complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a := by
  rw [eq_of_matrix_complex_lem_177]
  exact comp_equiv_dotProduct_comp_equiv (complexDef_592 a.1) (matrixComplexDef_131 Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem eq_of_matrix_complex_lem_248 (Ω : Matrix n' n' ℂ) (a : auxDef_5114 n') :
    matrixComplexDef_110 (Ω.submatrix q q) (auxDef_10411 q a) = matrixComplexDef_110 Ω a := by
  rw [matrixComplexDef_110, matrixComplexDef_110, eq_of_matrix_complex_lem_123, eq_of_matrix_complex_lem_177]
  congr 1
  unfold matrixComplexSumDef_18
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg complexExpDef_7 ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (matrixComplexDef_131 Ω a ∘ q)) (eq_of_matrix_complex_lem_269 q Ω fun i => (l i : ℂ))

theorem aux_lem_26622 (h : AuxNs628 Ω') : AuxNs628 (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem of_complex_lem_692 {F : auxDef_5114 n' →
    ℂ} (h : matrixComplexDef_203 Ω' (auxDef_6338 n') F) :
    matrixComplexDef_203 (Ω'.submatrix q q) (auxDef_6338 n) fun a => F (auxDef_10411 q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = auxDef_10411 q x := ⟨_, (aux_eq_lem_9361 q a).symm⟩
    have := aux_eq_lem_9361 q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, eq_of_matrix_complex_lem_123, f2]
    rw [eq_of_matrix_complex_lem_177]
    congr 2
    funext i
    simp
  · refine (s _ (aux_mem_lem_509 q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (auxDef_10411 q.symm a)
    simp only [aux_decl_655, Pi.smul_apply] at this ⊢
    rw [← this, ← aux_eq_lem_9845 q.symm]
    rfl

end

theorem linear_map_ne_zero_of_complex_lem_2 (h : AuxNs628 Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, AuxNs628 Ω' ∧ matrixComplexDef_203 Ω' (auxDef_6338 n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n, (∀ l ∈ auxDef_6338 n, U l ∈ auxDef_6338 n) ∧ ∀ a,
      N • a ∈ auxDef_6338 n →
      σ (matrixComplexDef_110 Ω (aux_sym_10426 a)) = F (aux_sym_10426 (U a)) ∧
        ∀ b, N • b ∈ auxDef_6338 n →
          σ (complexExpDef_7 (auxDef_2073 a b : ℚ)) = complexExpDef_7 (auxDef_2073 (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ :=
    AuxNs446.linear_map_ne_zero_of_complex_lem (aux_lem_26622 q.symm h) σ
  refine ⟨_, _, aux_lem_26622 q s, of_complex_lem_692 q f, fun N hN => ?_⟩
  obtain ⟨U, u1, aux_sym_8753⟩ := k N hN
  have m : ∀ a, N • a ∈ auxDef_6338 n → N • linearMapDef_72 q.symm a ∈ auxDef_6338 _ :=
    fun a ha => by
    rw [← map_nsmul]
    exact aux_mem_lem_509 _ ha
  refine ⟨linearMapDef_72 q ∘ₗ U ∘ₗ linearMapDef_72 q.symm, fun l hl =>
    aux_mem_lem_509 _ (u1 _ (aux_mem_lem_509 _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← eq_of_matrix_complex_lem_248 q.symm]
    refine (aux_sym_8753 _ (m a ha)).1.trans (congrArg F ?_)
    exact (aux_eq_lem_9361 q.symm _).symm
  · rw [← aux_eq_lem_12145 q.symm, (aux_sym_8753 _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, aux_eq_lem_12145]

theorem of_complex_lem_744 {c : ℂ} {θ : auxDef_12653 n →
    auxDef_7082} {Φ : auxDef_8156 M →* AddMonoid.End (auxDef_12653 n ⧸ auxDef_6338 n)}
    (h : MatrixRingHomComplexStruct e Ω c ε θ) (k : FinsetStruct3 ε θ Φ)
    (u : ∃ m, ∀ g : auxDef_8156 M, ringHomPrimeDef_2 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    LinearMapRingHomComplexStruct ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (aux_ne_zero_lem_279 h 0).choose_spec
  refine ⟨fun r hr => AuxNs2352.aux_lem_51 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.aux_sym_5344] using aux_lem_9821 h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable auxDef_7082 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ auxDef_7082 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ auxDef_7082).trans (by simp))
  obtain ⟨σ, hσ⟩ := ring_hom_complex_eq_lem_10 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, aux_sym_2616⟩ := linear_map_ne_zero_of_complex_lem_2 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [aux_decl_655, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (aux_sym_2616 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.aux_sym_5344, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end aux_sym_4781.AuxNs5210

end

end
