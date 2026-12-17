import Proofs.Measure.MeasureMatrixComplexEq2
import Proofs.General.AuxModule3

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 MvPolynomial

variable {g N k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (aux_sym_6119 (Fin g) N) ℂ}

private theorem eval_eq_of_complex_lem (hG : G.IsHomogeneous k) (c : ℂ) (x : aux_sym_6119 (Fin g) N → ℂ) :
    eval (fun b => c * x b) G = c ^ k * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ b, d b = k := by
    rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem aux_eq_lem_695 (h : aux_sym_4990 Ω) (a : V (Fin g)) (b : aux_sym_6119 (Fin g) N) :
    complexDef_561 b * aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) a = ex (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a) * aux_sym_3667 N Ω (aux_sym_5201 Ω a) b := by
  have e := congrFun (aux_eq_lem_3299 (P := (Ω, aux_sym_5201 Ω a)) h b) (.inl (.inl true))
  simp only [complexDerivDef_40, complexDef_294, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, matrixComplexSumDef_10,
    aux_sym_5662, one_mul] at e
  rw [e, sum_lem_80 h.1, ← mul_assoc, ← mul_assoc, mul_comm (ex _) (complexDef_561 b)]

private noncomputable def matrixComplexDef_65 (N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a : V (Fin g)) : ℂ :=
  ex (((k * N ^ 2 : ℕ) : ℝ) * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) * f ((N : ℂ) • aux_sym_5201 Ω a)

private theorem eval_lem_20 (h : aux_sym_4990 Ω) (hG : G.IsHomogeneous k) (a : V (Fin g)) :
    matrixComplexDef_65 N k Ω (fun z => eval (matrixComplexDef_77 N Ω z) G) a =
      eval (fun b => complexDef_561 b * aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) ((N : ℝ) • a)) G := by
  simp only [aux_eq_lem_695 h]
  rw [eval_eq_of_complex_lem hG, matrixComplexDef_65, ex, ex, ← Complex.exp_nat_mul]
  simp only [complex_eq_lem_304, Prod.smul_fst, complex_eq_lem_32, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  congr 2
  ring

private theorem eval_of_mvpoly_complex_lem_8 (h : aux_sym_4990 Ω) (G : MvPolynomial (aux_sym_6119 (Fin g) N) ℂ) :
    aux_sym_8435 Ω (k * N ^ 2 : ℕ) (matrixComplexDef_65 N k Ω fun z => eval (matrixComplexDef_77 N Ω z) G) := by
  refine ⟨fun z => eval (matrixComplexDef_77 N Ω ((N : ℂ) • z)) G, ?_, fun a => rfl⟩
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p b hp =>
    simp only [map_mul, eval_X]
    exact hp.fun_mul ((complex_deriv_lem_25 h b).comp (differentiable_id.const_smul (N : ℂ)))

private theorem complex_eval_lem (h : aux_sym_4990 Ω) (hG : G.IsHomogeneous k) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_79 (k * N ^ 2 : ℕ) (aux_sym_5846 l) (matrixComplexDef_65 N k Ω fun z => eval (matrixComplexDef_77 N Ω z) G) =
      (-1 : ℂ) ^ ((k * N ^ 2 : ℕ) * (l.1 ⬝ᵥ l.2)) •
        matrixComplexDef_65 N k Ω fun z => eval (matrixComplexDef_77 N Ω z) G := by
  funext a
  have shift (b : aux_sym_6119 (Fin g) N) : complexDef_561 b * aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) ((N : ℝ) • (a + aux_sym_5846 l)) =
      ex ((N ^ 2 * (l.1 ⬝ᵥ l.2) : ℤ) - N ^ 2 * (sym (aux_sym_5846 l) a : ℝ)) *
        (complexDef_561 b * aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) ((N : ℝ) • a)) := by
    obtain ⟨u, hu⟩ := aux_sym_6445.aux_sym_9272 b
    have e := complex_eq_lem_250 h (aux_sym_283 b) ((N : ℝ) • a) ((N : ℤ) • l)
    rw [aux_sym_6445.aux_eq_lem_10001, Int.cast_natCast, aux_sym_6445.aux_eq_lem_9227 (aux_sym_283 b), ← aux_sym_6445.aux_eq_lem_6377 (aux_sym_283 b), hu, aux_sym_6445.aux_eq_lem_5543,
      ← aux_sym_6445.aux_lem_5761] at e
    rw [smul_add, e, ← aux_sym_6445.aux_lem_32162, ← aux_sym_6445.aux_lem_32162, mul_left_comm]
    congr 1
    refine aux_sym_6445.eq_of_complex_lem_13 (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1) ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, aux_sym_6445.aux_eq_lem_6377,
      aux_sym_6445.aux_eq_lem_9227]
    push_cast
    ring
  rw [aux_sym_79, Pi.smul_apply, eval_lem_20 h hG, eval_lem_20 h hG, funext shift, eval_eq_of_complex_lem hG, ← mul_assoc,
    ← aux_sym_6445.aux_lem_5761, smul_eq_mul, ex, ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem aux_lem_15252 : mvpolyMatrixFinrankDef := by
  intro g N k τ hN hk h
  refine Module.finrank_le_of_rank_le (rank_le fun s hs => ?_)
  have form (f : s) : ∃ G : MvPolynomial (aux_sym_6119 (Fin g) N) ℂ, G.IsHomogeneous k ∧
      f.1.1 = fun z => eval (matrixComplexDef_77 N τ z) G := by
    refine Submodule.span_induction (fun _ hf => hf) ⟨0, isHomogeneous_zero _ _ _, by ext; simp⟩ ?_ ?_ f.1.2
    · rintro _ _ - - ⟨G, hG, rfl⟩ ⟨G', hG', rfl⟩
      exact ⟨G + G', hG.add hG', by ext; simp⟩
    · rintro c _ - ⟨G, hG, rfl⟩
      exact ⟨C c * G, by simpa using (isHomogeneous_C _ c).mul hG, by ext; simp⟩
  choose G hG e using form
  have bound := aux_sym_4990.aux_le_lem_110 h (k := k * N ^ 2) (by positivity) (F := fun f : s => matrixComplexDef_65 N k τ f.1.1)
    (fun f => by rw [e]; exact eval_of_mvpoly_complex_lem_8 h _) (fun f l => by rw [e]; exact complex_eval_lem h (hG f) l) ?_
  · simpa using bound
  rw [Fintype.linearIndependent_iff] at hs ⊢
  refine fun c hc => hs c (Subtype.ext (funext fun z => ?_))
  obtain ⟨P, hP⟩ := aux_sym_4990.aux_lem_29120 h
  obtain ⟨a, ha⟩ := P.surjective ((N : ℂ)⁻¹ • z)
  have e₁ := congrFun hc a
  rw [hP] at ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixComplexDef_65, ha, Pi.zero_apply,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 hN.ne' : (N : ℂ) ≠ 0), mul_left_comm (c _), ← Finset.mul_sum] at e₁
  simpa using (mul_eq_zero.1 e₁).resolve_left (ne_zero_of_complex_lem_37 _)

end AuxNs4304
