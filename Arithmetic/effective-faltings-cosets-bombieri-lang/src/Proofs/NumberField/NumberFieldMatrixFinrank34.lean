import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix18
import Proofs.NumberField.NumberFieldMatrixDet30

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g h : ℕ}

def AuxNs5164 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * matrixComplexDef_84 Ω = matrixComplexDef_84 W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

end AuxNs4304

end

section

open aux_sym_4781 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def matrixLinearMapDef_7 (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) :
    auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

private theorem aux_eq_lem_8643 (a : auxDef_5114 (Fin g)) :
    Sum.elim (matrixLinearMapDef_7 Φ a).1 (matrixLinearMapDef_7 Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

private theorem aux_eq_lem_14097 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ l', matrixLinearMapDef_7 Φ (aux_sym_1429 l) = aux_sym_1429 l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)),
    ?_⟩
  ext i
  · exact (congrFun (aux_eq_lem_8643 Φ _) (.inl i)).trans (by simp [aux_sym_1429, mulVec, dotProduct])
  · exact (congrFun (aux_eq_lem_8643 Φ _) (.inr i)).trans (by simp [aux_sym_1429, mulVec, dotProduct])

private theorem eq_of_matrix_complex_lem_174 {A : Matrix (Fin h) (Fin g) ℂ}
    (e : A * matrixComplexDef_84 Ω = matrixComplexDef_84 W * Φ.map ((↑) : ℤ → ℂ))
    (a : auxDef_5114 (Fin g)) : matrixComplexDef_131 W (matrixLinearMapDef_7 Φ a) = A *ᵥ matrixComplexDef_131 Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : auxDef_5114 (Fin n)) :
      matrixComplexDef_131 X a = matrixComplexDef_84 X *ᵥ complexDef_592 (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, aux_eq_lem_8643, ← mulVec_mulVec]
  congr 1
  ext i
  simp [complexDef_592, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem aux_eq_lem_13862 (a b : auxDef_5114 (Fin g)) :
    auxDef_850 a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [auxDef_850, neg_mulVec, sub_eq_neg_add]

private theorem sum_eq_of_matrix_lem_21 {r : ℕ} {Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : auxDef_5114 (Fin g)) :
    ∑ i, auxDef_850 (matrixLinearMapDef_7 (Φ i) a) (matrixLinearMapDef_7 (Φ i) b) = k ^ 2 * auxDef_850 a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map
    ((↑) : ℤ → ℝ) := e'
  rw [aux_eq_lem_13862, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec,
    ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_eq_lem_13862, aux_eq_lem_8643, aux_eq_lem_8643, m, m, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem AuxNs5164.complex_lem_56 (s : AuxNs5164 Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0)
    (h_step_54887 : AuxNs628 Ω) (hW : AuxNs628 W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : auxDef_246 (Fin g) (2 * k) → ℂ) (s : _ → Fin r →
      auxDef_246 (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * aux_sym_1156 M Ω b = ∑ d, u d * ∏ i,
        aux_sym_1156 (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 hW even_two two_ne_zero 0)
  rw [aux_eq_lem_15779 hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • matrixLinearMapDef_7 (Φ i)
  have form (a b) : ∑ i, 1 * auxDef_850 (T i a) (T i b) = 1 * auxDef_850 a b := by
    simp only [T, LinearMap.smul_apply, aux_eq_lem_8181, aux_eq_lem_14144,
      ← Finset.mul_sum, sum_eq_of_matrix_lem_21 hΦ]
    field_simp
  have aux_sym_5811 := AuxNs4011.aux_decl_100 h_step_54887 (fun _ => hW) (fun _ =>
    hW.aux_lem_17611.aux_decl_655 hW (auxDef_9866 β)) T (fun i =>
      ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by
      rw [LinearMap.smul_apply, complex_eq_lem_556, eq_of_matrix_complex_lem_174 _ (hA i),
        smul_mulVec]; rfl) form
  choose c hc using complex_eq_lem_600 (m := 2 * k) h_step_54887 (even_two_mul k) aux_sym_5811 fun l =>
    funext fun x => by
    obtain ⟨w, hw⟩ := aux_eq_lem_3381 β
    have shift (i) :
      aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 W)
      (T i (x + ((2 * k : ℕ) : ℝ) • aux_sym_1429 l)) =
        complexExpDef_7 (-(1 * auxDef_850 (T i (((2 * k : ℕ) : ℝ) • aux_sym_1429 l)) (T i x) : ℝ)) *
          aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 W) (T i x) := by
      obtain ⟨l', e⟩ := aux_eq_lem_14097 (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • aux_sym_1429 l) = aux_sym_1429 ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, aux_eq_lem_14980]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, complex_eq_lem_66 hW, ← aux_eq_lem_11303,
        ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← aux_eq_lem_8181,
        show (2 : ℝ) • auxDef_9866 β = aux_sym_1429 w from hw,
          aux_eq_lem_11825, one_mul]
      congr 1
      refine eq_of_complex_lem_233 (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [aux_decl_655, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib,
      ← sum_prod_eq_of_complex_lem_13, ← mul_assoc, ← eq_of_complex_lem_1045,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel,
        aux_eq_lem_15405, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (complex_card_eq_lem_17 (m := 2 * k) (F := fun a => ∏ i,
      aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero,
      smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : auxDef_246 (Fin g) (2 * k)) (i) :
    ∃ (u : ℂ) (s : auxDef_246 (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      aux_decl_655 1 (auxDef_9866 β) (matrixComplexDef_110 W)
        (T i (auxDef_9866 b - auxDef_9866 e + aux_sym_1429 (auxDef_12637 d))) = u *
        aux_sym_1156 (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ :=
      aux_eq_lem_14097 (Φ i) ((2 * k : ℤ) • auxDef_12637 b + (-M : ℤ) • auxDef_12637 e +
      (2 * M * k : ℤ) • auxDef_12637 d)
    convert complex_eq_lem_562 hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by
      ring⟩ l β
    rw [aux_decl_185, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, aux_eq_lem_5877,
      aux_eq_lem_5877, aux_eq_lem_14980, aux_eq_lem_14980, aux_eq_lem_14980,
      aux_eq_lem_14743, aux_eq_lem_14743]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : auxDef_3480 (auxDef_9866 b - auxDef_9866 e) := by
    simpa [sub_eq_add_neg] using aux_lem_28545 (aux_lem_28649 b)
      (aux_lem_21379 (aux_lem_28649 e) (-1))
  refine ⟨_, s, fun d =>
    (aux_lem_25344 (aux_lem_28649 e) rat (-1)).mul
    ((aux_lem_25344 (aux_lem_28649 e)
      (aux_lem_18651 (auxDef_12637 d)) (-2)).mul
      ((aux_lem_14208 ((auxDef_12637 d).1 ⬝ᵥ (auxDef_12637 d).2 : ℤ)).mul
      ((aux_lem_25344 (aux_lem_18651 (auxDef_12637 d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ =>
          hu d i)))), ?_⟩
  have q := congrFun (hc e) (auxDef_9866 b - auxDef_9866 e)
  simp only [aux_sym_4475, complexDef_20, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    AuxNs5210.aux_decl_655.eq_1 1 (aux_sym_1429 _),
    AuxNs5210.aux_decl_655.eq_1 1 (auxDef_9866 e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (complexExpDef_7 _), ← eq_of_complex_lem_1045, neg_mul, neg_add_cancel, aux_eq_lem_15405,
    one_mul, aux_sym_1156]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Module Height

theorem ne_zero_of_matrix_complex_lem_14 {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs628 Ω) (hM : Even M)
    (M₀ : M ≠ 0) :
    aux_sym_1156 M Ω ≠ 0 := fun e => aux_ne_zero_lem_1156 h hM M₀ 0 (funext fun b => by
  rw [aux_eq_lem_15779 h, aux_decl_655, zero_add, show matrixComplexDef_110 _ _ = 0 from congrFun e b,
    mul_zero, Pi.zero_apply])

theorem aux_sym_1165 :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : AuxNs4635 g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → AuxNs628 W →
      AuxNs3430 n W → AuxNs5164 z.Ω W k → logHeight z.y ≤ H n := by
  refine ⟨fun n => n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n)), by fun_prop, ?_⟩
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.complex_lem_56 k₀ hM z.aux_sym_5808 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.aux_sym_8965
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => ne_zero_of_matrix_complex_lem_14 hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [sum_eq_lem_25 hW, e, q, Pi.zero_apply, mul_zero])
  have aux_sym_6518 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := finrank_card_le_of_ring_hom_lem_2 (δ := auxDef_246 (Fin h) 2) (ε := auxDef_246 (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • aux_sym_1156 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero aux_sym_6518) (ne_zero_of_matrix_complex_lem_14 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := complex_sum_eq_lem_29 hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (auxDef_246 (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

end AuxNs4304

end
