import Proofs.Matrix.MatrixComplexFinset6
import Proofs.Matrix.MatrixDetLinearMapEq14

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g}

private theorem complex_eq_lem_743 (hM : M ≠ 0) (f : V (Fin g) → V (Fin g))
    (h₁ : ∀ b : aux_sym_6119 (Fin g) M, AuxNs56 M (f (aux_sym_283 b)) 0)
    (h₂ : ∀ b : aux_sym_6119 (Fin g) M, ∃ b' : aux_sym_6119 (Fin g) M, AuxNs56 1 (f (aux_sym_283 b')) (aux_sym_283 b)) :
    ∃ (σ : aux_sym_6119 (Fin g) M → aux_sym_6119 (Fin g) M) (η : aux_sym_6119 (Fin g) M → ℂ), Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧ (∀ b, AuxNs56 1 (f (aux_sym_283 b)) (aux_sym_283 (σ b))) ∧ ∀ e Ω z b,
        complexDef_561 b • matrixComplexSumDef_10 e Ω z (f (aux_sym_283 b)) = η b • complexDef_561 (σ b) • matrixComplexSumDef_10 e Ω z (aux_sym_283 (σ b)) := by
  have h₃ (b : aux_sym_6119 (Fin g) M) : ∃ (b' : aux_sym_6119 (Fin g) M) (l : _), f (aux_sym_283 b) = aux_sym_283 b' + aux_sym_5846 l := by
    obtain ⟨b', l, e⟩ := (h₁ b).aux_lem_27891 hM
    exact ⟨b', l, by simpa [aux_decl_185, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : AuxNs56 1 (f (aux_sym_283 b)) (aux_sym_283 (σ b)) := ⟨l b, by simp [hσ, aux_decl_185]⟩
  refine ⟨σ, fun b => complexDef_561 b * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (aux_sym_283 (σ b)) (aux_sym_5846 (l b))) / complexDef_561 (σ b),
    fun b => (h₂ b).imp fun b' e => aux_eq_lem_13626 ((h₄ b').symm.trans e), fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : aux_sym_6119 (Fin g) M) : complexDef_561 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, aux_eq_lem_14490, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, aux_lem_30497 hM]
    simp
  · rw [hσ, eq_of_complex_lem_508, smul_smul, smul_smul, div_mul_cancel₀ _ (show complexDef_561 (σ b) ≠ 0 from aux_sym_6445.aux_ne_zero_lem_866 _)]

theorem AuxNs393.aux_exists_lem_389 (T : AuxNs393 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : AuxNs3304 g M, ∀ Ω W κ a, aux_sym_4990 Ω → aux_sym_4990 W → T.AuxNs4634 Ω W κ →
      s.aux_sym_9908 (Ω, aux_sym_5201 Ω a) (W, aux_sym_5201 W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.aux_eq_lem_14220
  obtain ⟨σ, η, hσ, hη, hc, aux_sym_10077⟩ := complex_eq_lem_743 hM γ.map (fun b => ((γ.fld_2461 M _ _).2
    (aux_lem_13716 hM dvd_rfl b)).trans (γ.map_zero.aux_lem_32055 h₂ hM))
    fun b => γ.aux_exists_lem_553 hM h₂ (aux_lem_13716 hM dvd_rfl b)
  have k (b : aux_sym_6119 (Fin g) M) : (γ.phase (aux_sym_283 b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, aux_sym_6445.aux_sym_10726, ← aux_decl_185, γ.aux_sym_757 M _ h₂, one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (aux_sym_283 b) * η b) fun b => γ.phase (aux_sym_283 b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a h_step_54887 hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ := hχ q ((γ.fld_2461 4 _ _).1 (hq.trans (γ.map_zero.aux_lem_32055 (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.aux_sym_339 two_ne_zero (one_dvd 2)).trans ((γ.fld_2461 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := matrix_complex_ne_zero_lem_3 h_step_54887 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.exists_of_matrix_complex_lem_10 h_step_54887 hW
  obtain ⟨d₃, B₃, h_step_37419, t₃, e₃⟩ := matrix_complex_ne_zero_lem_3 hW (aux_sym_5201 W (T.map a)) (-T.map a)
  have z₃ : aux_sym_5201 W (T.map a) + aux_sym_5201 W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), complex_eq_lem_304]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) h_step_37419, B₃ * B₂ * B₁, by simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (aux_sym_283 b) * η b) • complexDerivDef_40 M _ (.inl (σ b))) ᵥ* _
    rw [aux_eq_lem_1515 h_step_54887, aux_eq_lem_1515 hW, mul_smul, ← aux_sym_10077, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (aux_sym_283 b) * η b) • complexDerivDef_40 M _ (.inr (σ b))) ᵥ* _
    rw [aux_eq_lem_3299 h_step_54887, aux_eq_lem_3299 hW, mul_smul (γ.phase _), ← aux_sym_10077, (e₁ _).2, e₂, (e₃ _).2, hφ, hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : ex (sym (aux_sym_283 b) a) * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map a + T.map (aux_sym_283 b))) *
        ex (sym (T.map a + (T.map (aux_sym_283 b) + aux_decl_185 2 T.aux_sym_8482)) (-T.map a)) =
        ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map (aux_sym_283 b))) := by
      rw [← aux_sym_6445.aux_lem_32162, ← aux_sym_6445.aux_lem_32162, ← ofReal_add, ← ofReal_add, ← T.sym_map (aux_sym_283 b)]
      congr 2
      simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination complexDef_561 b * d₁ * κ * d₃ * e

theorem aux_lem_14754 (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ s : AuxNs3304 g M,
    ∀ Ω z, aux_sym_4990 Ω → s.aux_sym_9908 (Ω, z + aux_sym_5201 Ω (aux_decl_185 M l)) (Ω, z) := by
  have h₀ : AuxNs56 M (aux_decl_185 M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, aux_sym_10077⟩ := complex_eq_lem_743 hM (aux_decl_185 M l + ·) (fun b => (aux_lem_21876 _ b).trans h₀)
    fun b => (((aux_lem_13716 hM dvd_rfl b).trans h₀.symm).aux_lem_27891 hM).imp fun _ => AuxNs56.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b => ex (sym (aux_sym_283 b) (aux_decl_185 M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z h_step_54887 => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, aux_sym_6445.aux_sym_10726, aux_decl_185, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227, aux_sym_6445.aux_eq_lem_5543]
    generalize (aux_sym_6445.up b).1 ⬝ᵥ l.2 - (aux_sym_6445.up b).2 ⬝ᵥ l.1 = k
    rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := matrix_complex_ne_zero_lem_3 h_step_54887 z (aux_decl_185 M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • complexDerivDef_40 M _ (.inl b)) ᵥ* _
    rw [aux_eq_lem_1515 h_step_54887, aux_eq_lem_1515 h_step_54887, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((ex (sym (aux_sym_283 b) (aux_decl_185 M l)) * η b) • complexDerivDef_40 M _ (.inr (σ b))) ᵥ* _
    rw [aux_eq_lem_3299 h_step_54887, aux_eq_lem_3299 h_step_54887, mul_smul, ← aux_sym_10077, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end AuxNs4304
