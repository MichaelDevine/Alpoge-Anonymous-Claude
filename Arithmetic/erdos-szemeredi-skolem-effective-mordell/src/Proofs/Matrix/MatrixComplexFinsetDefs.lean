import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ} {F G G' : V ν → ℂ}

structure AuxNs3815 (m : ℕ) (Ω : Matrix ν ν ℂ) (G : V ν → ℂ) : Prop where
  aux_sym_5811 : aux_sym_8435 Ω 1 G
  period : ∀ l, aux_sym_79 1 ((m : ℝ) • aux_sym_5846 l) G = G
  fld_2126 : ∀ u, aux_sym_79 1 (aux_sym_5846 (u, 0)) G = G

theorem eq_of_complex_lem_49 (l l' : (ν → ℤ) × (ν → ℤ)) (G : V ν → ℂ) :
    aux_sym_79 1 (aux_sym_5846 l) (aux_sym_79 1 (aux_sym_5846 l') G) = aux_sym_79 1 (aux_sym_5846 l') (aux_sym_79 1 (aux_sym_5846 l) G) := by
  rw [eq_of_complex_lem_1000, eq_of_complex_lem_1000, add_comm, aux_eq_lem_2536 (aux_sym_5846 l), aux_eq_lem_5543, eq_of_complex_lem_13 (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem AuxNs3815.aux_eq_zero_lem_2040 [NeZero m] (hG : AuxNs3815 m Ω G) (h : aux_sym_4990 Ω) (hm : Even m) {b : aux_sym_6119 ν m}
    (hb : P b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := aux_sym_5281 h hm hG.aux_sym_5811 hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : aux_sym_79 1 (aux_sym_5846 (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, aux_lem_25693]
    exact Finset.sum_congr rfl fun c _ => by rw [S, aux_eq_lem_401, aux_eq_lem_401, eq_of_complex_lem_49, hG.fld_2126]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [aux_sym_79, Pi.smul_apply, complex_eq_lem_250 h, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at e₁
  have e₂ : ex ((1 : ℝ) * sym (aux_sym_5846 (Pi.single i 1, 0)) w) * ex (-(sym (aux_sym_5846 (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← aux_lem_32162, Complex.ofReal_one, one_mul, add_neg_cancel, aux_eq_lem_5043]
  obtain ⟨z, hz⟩ := eq_of_complex_lem_481 (r := sym (aux_sym_283 b) (aux_sym_5846 (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - ex ((2 * sym (aux_sym_283 b) (aux_sym_5846 (Pi.single i 1, 0)) : ℝ) : ℂ) * c * aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) w * e₂))
  rw [aux_eq_lem_1092] at hz
  simp only [sym, dotProduct_zero, dotProduct_single, mul_one, zero_sub, aux_sym_283] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem AuxNs3815.aux_eq_zero_lem_12 (hG : AuxNs3815 m Ω G) (hG' : AuxNs3815 m Ω G') (h : aux_sym_4990 Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) : G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (aux_sym_6119 ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((complex_card_eq_lem_9 (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := aux_sym_5281 h hm hG.aux_sym_5811 hG.period b
  have hP : ∀ u : ν → ℤ, P b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [P, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : V ν) + aux_sym_5846 (up d) =
        (fun i => (((u + (m : ℤ) • (up d).1) i : ℤ) : ℝ) / m, fun i => ((up d).2 i : ℝ)) := by
      ext i
      · simp only [aux_sym_5846, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [aux_sym_5846]
    simp only [S, aux_sym_79, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (complex_card_eq_lem_9 (m := m) (F := G')) 0).symm.trans ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := aux_sym_5281 h hm hG'.aux_sym_5811 hG'.period b'
  have e : ((fun i => ((up b').1 - (up b).1) i / m, 0) : V ν) + aux_sym_283 b = 0 + aux_sym_283 b' := by
    ext i
    · simp [aux_sym_283, up, sub_div]
    · simp [aux_sym_283, hG.aux_eq_zero_lem_2040 h hm hb, hG'.aux_eq_zero_lem_2040 h hm (Function.ne_iff.2 ⟨0, hb'⟩)]
  have e' := hP ((up b').1 - (up b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, aux_sym_79, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb), mul_eq_zero_iff_left (aux_ne_zero_lem_866 _)] at e'
  rw [hc', Pi.smul_apply, aux_sym_79, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem AuxNs6166.complex_lem_83 (hF : AuxNs6166 N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    AuxNs3815 (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : V ν) l, ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • aux_sym_5846 l →
      (aux_sym_79 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [aux_sym_79, sym, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.aux_sym_5811
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : aux_sym_5201 Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • aux_sym_5201 ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [aux_sym_5201, complex_eq_lem_32, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, complex_eq_lem_32, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [aux_sym_5846]
    · simp only [aux_sym_5846, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [aux_sym_5846]

theorem AuxNs6166.aux_ne_zero_lem_225 (hF : AuxNs6166 N Ω k F) (h : aux_sym_4990 Ω) (hN : Even N) (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (aux_decl_185 M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : aux_sym_4990 ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h hN N₀ 0)
  have hF' := (aux_lem_24613 h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.complex_lem_83 N₀ k₀).aux_eq_zero_lem_12 (hF'.complex_lem_83 N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [aux_decl_185, aux_sym_5846, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem AuxNs6166.aux_ne_zero_lem_673 (hF : AuxNs6166 N Ω k F) (h : aux_sym_4990 Ω) (hN : Even N) (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (aux_decl_185 M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := aux_lem_24613 h hN b
    exact ((hF.mul hb').aux_ne_zero_lem_225 h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.aux_sym_5811.aux_ne_zero_lem_26 h hb'.aux_sym_5811 F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l => left_ne_zero_of_mul
  · exact hF.aux_ne_zero_lem_225 h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end AuxNs4304
