import Proofs.Matrix.MatrixDetComplexEq34
import Proofs.Computability.PrimeComputableFinset

namespace AuxNs4304

open AuxNs2092.K Matrix

open NumberField Height Module AuxNs2315

variable {g N M : ℕ}

theorem of_number_field_matrix_lem_2 (hP : matrixComplexDef_175) (hC : matrixComplexDef_169) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ) l χ u w (α β : ℂ),
      aux_sym_4990 Ω → AuxNs1392 χ → α ≠ 0 → aux_sym_104 N M (aux_decl_185 M l) χ (aux_sym_3864 Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      aux_sym_104 N M (aux_decl_185 M l) χ (aux_sym_3864 Ω) ∘ .inr ∘ .inr = β • (i ∘ w) → logHeight u ≤ logHeight w + c * finrank ℚ L) :
    numberFieldDef_87 g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, h_step_15108, hy⟩ := z.aux_sym_8965
  obtain ⟨χ, m, n⟩ := aux_ne_zero_lem_614 hP hC hM h₄ z.aux_sym_5808
  have aux_sym_5344 (b) : aux_sym_4578 z.Ω (aux_sym_283 b) = κ * z.i (z.y b) := congrFun hy b
  have aux_sym_7230 (b) : aux_sym_3864 z.Ω (aux_sym_283 b) none = κ * z.i (z.y b) := (hP g _ z.aux_sym_5808 _).1.trans (aux_sym_5344 b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [aux_sym_5344, o, map_zero, mul_zero])
  have aux_sym_1531 : aux_sym_2368 g ≠ 0 := by
    unfold aux_sym_2368
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * aux_sym_2368 g + 1)) (fun x => (w ^ aux_sym_2368 g) x.1 * z.y x.2)
    ((∏ c, aux_sym_4578 z.Ω (aux_sym_283 (χ c))) ^ 4 * κ ^ ((g + 2) * aux_sym_2368 g + 1)) ((M ^ g * μ) ^ aux_sym_2368 g * κ) z.aux_sym_5808 m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ h_step_15108))
    (funext fun b => by simp [aux_sym_104, aux_sym_7230, aux_sym_5344, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * aux_decl_207 N z.Ω (aux_decl_185 M l) I) ^ aux_sym_2368 g * aux_sym_3864 z.Ω (aux_sym_283 b) none = _
      simp only [hw, aux_sym_7230, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply, map_pow, mul_pow]
      ring)
  have aux_sym_3129 := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ aux_sym_2368 g) x.1 * z.y x.2) ≤ aux_sym_2368 g * logHeight w + logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ aux_sym_2368 g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using aux_sym_3129
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ aux_sym_2368 g := Nat.one_le_cast.2 aux_sym_1531.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_lem_487 {α : Type} [Primcodable α] {g M R : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => auxDef_3319 (g x) (M x) (R x) := by
  unfold auxDef_3319 aux_decl_630 auxDef_14034 aux_sym_4085 auxDef_8194 aux_sym_2368
  fun_prop

end AuxNs4304
