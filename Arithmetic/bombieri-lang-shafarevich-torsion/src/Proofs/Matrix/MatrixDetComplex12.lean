import Proofs.Matrix.MatrixDetComplexEq14
import Proofs.Matrix.MatrixDetComplex18

namespace AuxNs4304

open AuxNs2092.K Matrix

open AuxNs2315

variable {g N M : ℕ} {a : V (Fin g)} {χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M} {γ : AuxNs4456 (Fin g)}

private theorem complex_of_option_lem (hP : matrixComplexDef_175) (hE : auxDef_10608) (hM : M ≠ 0) (h₂ : Even M)
    (ha : AuxNs56 M a 0) (j : Option (Fin g)) : AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.auxDef_10582 (aux_decl_145 M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.aux_eq_lem_1766 hP hM h₂ ha
  refine ((hE g M b j).aux_lem_195 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem aux_lem_26483 (hM : M ≠ 0) {a' : V (Fin g)} (ha : AuxNs56 M a 0) (ha' : AuxNs56 M a' 0) :
    IsOfFinOrder (ex (sym a' a)) := by
  obtain ⟨l, rfl⟩ := aux_iff_lem_286.1 ha
  obtain ⟨l', rfl⟩ := aux_iff_lem_286.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [sym, aux_decl_185, aux_sym_5846, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem aux_lem_23808 (hP : matrixComplexDef_175) (hE : auxDef_10608) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : AuxNs56 M a 0) (i : optionDef_55 g N M) : AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (auxDef_14034 g)
      fun ξ => aux_sym_104 N M a χ (γ.auxDef_10582 (aux_decl_145 M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : aux_sym_6119 (Fin g) n), n ∣ M → AuxNs56 M (aux_sym_283 b) 0 := fun b hn => by
    simpa using (aux_lem_21876 0 b).aux_sym_339 hM hn
  have h₀ : ∀ b : aux_sym_6119 (Fin g) M, AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (2 * g + 2) fun ξ => γ.auxDef_10582 (aux_decl_145 M ξ) (aux_sym_283 b) none :=
    fun b => by simpa using complex_of_option_lem hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((AuxNs5558.aux_decl_100 fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, ← hn',
      auxDef_14034, auxDef_8194, aux_sym_2368, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := AuxNs5558.det (F := fun ξ => of fun i j => ex (sym (aux_sym_283 (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.auxDef_10582 (aux_decl_145 M ξ) (a + aux_sym_283 (I i)) j)) fun i j =>
        (complex_of_option_lem hP hE hM h₂ (((aux_lem_21876 a (I i)).aux_sym_339 hM hN).trans ha) j).aux_lem_195
          (aux_lem_26483 hM ha (hp _ hN))
    refine (((hd.pow (aux_sym_2368 g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [aux_sym_104, mul_left_comm (ex _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => ex (sym (aux_sym_283 (I i)) a) * γ.auxDef_10582 (aux_decl_145 M ξ) (a + aux_sym_283 (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', auxDef_14034, auxDef_8194, ← he]
      generalize aux_sym_2368 g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end AuxNs4304
