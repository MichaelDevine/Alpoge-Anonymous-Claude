import Proofs.Matrix.MatrixComplexDerivLe2

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrixComplexDef_67 g}

theorem AuxNs6727.aux_sym_62 : AuxNs6727 1 (1 : Matrix (auxDef_6132 g) (auxDef_6132 g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem AuxNs6727.mul {c d : ℂ} {A B : Matrix (auxDef_6132 g) (auxDef_6132 g) ℂ} (hA : AuxNs6727 c A)
    (hB : AuxNs6727 d B) : AuxNs6727 (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, aux_sym_5944⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, aux_sym_5944, hZ']

private theorem sum_of_matrix_complex_lem_2 (h : aux_sym_4990 Ω) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g))
    (B : Matrix (auxDef_6132 g) (auxDef_6132 g) ℂ) (t : auxDef_6132 g) : (matrixComplexSumDef_10 e Ω z b ᵥ* B) t =
      ∑' l, (aux_sym_5662 e (aux_sym_4232 b l) ᵥ* B) t * (ex (2 * (aux_sym_4232 b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [matrixComplexSumDef_10, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ => (norm_of_complex_lem_15 h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, aux_sym_5662 e (aux_sym_4232 b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem matrix_complex_ne_zero_lem_3 (h : aux_sym_4990 Ω) (z : Fin g → ℂ) (a : V (Fin g)) : ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    AuxNs6727 1 B ∧ ∀ b, matrixComplexSumDef_10 false Ω 0 b = matrixComplexSumDef_10 false Ω 0 b ᵥ* B ∧
      matrixComplexSumDef_10 true Ω (z + aux_sym_5201 Ω a) b = (d * ex (sym b a)) • matrixComplexSumDef_10 true Ω z (a + b) ᵥ* B := by
  let α := aux_sym_822 a.1
  let B : Matrix (auxDef_6132 g) (auxDef_6132 g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, aux_sym_5662 false x ᵥ* B = aux_sym_5662 false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, aux_sym_5662, one_apply]
  have h₂ : ∀ x, aux_sym_5662 true (α + x) ᵥ* B = aux_sym_5662 true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, aux_sym_5662]
    · simp [B, vecMul, dotProduct, aux_sym_5662, one_apply]
    · simp [B, vecMul, dotProduct, aux_sym_5662, one_apply, mul_sub]
      ring
  refine ⟨ex (-(α ⬝ᵥ aux_sym_5201 Ω a) - 2 * (α ⬝ᵥ z)), B, ne_zero_of_complex_lem_37 _, ⟨_, _, _, _, rfl, by simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [sum_of_matrix_complex_lem_2 h, h₁, matrixComplexSumDef_10]
  · rw [Pi.smul_apply, sum_of_matrix_complex_lem_2 h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : aux_sym_4232 (a + b) l = α + aux_sym_4232 b l := funext fun i => by simp [aux_sym_4232, aux_sym_822, α]; ring
    have e₂ : ex (2 * (aux_sym_4232 b l ⬝ᵥ (z + aux_sym_5201 Ω a))) = ex (-(α ⬝ᵥ aux_sym_5201 Ω a) - 2 * (α ⬝ᵥ z)) *
        ex (2 * ((α + aux_sym_4232 b l) ⬝ᵥ z)) * (ex (α ⬝ᵥ aux_sym_5201 Ω a) * ex (2 * (aux_sym_4232 b l ⬝ᵥ aux_sym_5201 Ω a))) := by
      simp only [← eq_of_complex_lem_376, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(aux_sym_5662 true (aux_sym_4232 b l) t * ex (-(α ⬝ᵥ aux_sym_5201 Ω a) - 2 * (α ⬝ᵥ z)) *
      ex (2 * ((α + aux_sym_4232 b l) ⬝ᵥ z)))) * aux_lem_29864 h.1 b a l

theorem AuxNs393.AuxNs4634.exists_of_matrix_complex_lem_10 {W : Matrix (Fin g) (Fin g) ℂ} {T : AuxNs393 (Fin g)} {κ : ℂ}
    (h : T.AuxNs4634 Ω W κ) (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) : ∃ B, AuxNs6727 κ B ∧ ∀ e c, matrixComplexSumDef_10 e Ω 0 c =
      (κ * ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map c))) • matrixComplexSumDef_10 e W 0 (T.map c + aux_decl_185 2 T.aux_sym_8482) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, aux_sym_5944, hq⟩ := matrix_det_eq_lem_72 A
  choose δ hδ using h.sum_eq_lem_465 h_step_54887 hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [aux_sym_5944, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, aux_sym_4990 U → ∀ b, ∑' l, term U b l = aux_sym_4578 U b := fun hU b => by
    simp [← aux_eq_lem_12187 hU.1, aux_sym_2515]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, matrixComplexSumDef_10, aux_sym_5662, aux_eq_lem_5886, null h_step_54887, null hW, h.2.2 c, aux_sym_79, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, matrixComplexSumDef_10, aux_sym_5662]
    · simpa [vecMul, dotProduct, matrixComplexSumDef_10, aux_sym_5662, aux_eq_lem_5886, aux_sym_2515] using h.sum_lem_163 h_step_54887 hW hper c j
  · have s₁ := (norm_prod_of_list_lem hW.2 (T.map c + aux_decl_185 2 T.aux_sym_8482) []).of_norm.mul_left (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : auxDef_8359 g) _ =>
      (norm_prod_of_list_lem hW.2 (T.map c + aux_decl_185 2 T.aux_sym_8482) [q.1.1, q.1.2]).of_norm.mul_left (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [sum_of_matrix_complex_lem_2 hW]
    simp only [matrixComplexSumDef_10, aux_sym_5662, dotProduct_zero, mul_zero, aux_eq_lem_5886, one_mul, e₁, ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, aux_sym_5662]

end AuxNs4304
