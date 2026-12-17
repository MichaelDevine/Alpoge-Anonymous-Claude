import Proofs.NumberField.NumberFieldDerivationMvpoly9

noncomputable section
namespace aux_sym_5167.AuxNs395.AuxNs5905
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.aux_sym_388 (mvpolyCoeffFinsuppDef_8 of_mvpoly_lem_277 option_eval_of_mvpoly_lem_2
  finrank_le_of_mvpoly_coeff_lem)
open Fintype (card)

section AuxNs1028

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem prod_eq_lem_57 {τ : Type} [Fintype τ] [DecidableEq τ] (w : τ → F) (i : τ) :
    ∏ l, (![w l, 1] : Fin 2 → F) (if l = i then 0 else 1) = w i := by
  rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
  simp

theorem option_sum_le_lem {τ : Type} [Fintype τ] (w : τ → F) :
    logHeight (fun o : Option τ => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
  classical
  have hx : ∀ l : τ, (![w l, 1] : Fin 2 → F) ≠ 0 := fun l h => by
    simpa using congrFun h 1
  have hy : (fun o : Option τ => o.elim 1 w) =
      (fun I : τ → Fin 2 => ∏ l, (![w l, 1] : Fin 2 → F) (I l)) ∘
        fun o l => if some l = o then 0 else 1 := by
    funext o
    cases o with
    | none => simp
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, Option.some.injEq]
      exact (prod_eq_lem_57 w i).symm
  calc logHeight (fun o : Option τ => o.elim 1 w)
      = logHeight ((fun I : τ → Fin 2 => ∏ l, (![w l, 1] : Fin 2 → F) (I l)) ∘
          fun o l => if some l = o then 0 else 1) := by rw [← hy]
    _ ≤ logHeight (fun I : τ → Fin 2 => ∏ l, (![w l, 1] : Fin 2 → F) (I l)) :=
        logHeight_comp_le _ _
    _ = ∑ l, logHeight (![w l, 1] : Fin 2 → F) := logHeight_fun_prod_eq hx
    _ = ∑ l, logHeight₁ (w l) := by simp [logHeight₁_eq_logHeight]

theorem finrank_log_le_of_mvpoly_lem_3 {τ : Type} [Fintype τ] (w : τ → F) {g : ℕ}
    {a b : MvPolynomial τ ℤ} (ha : aux_sym_388 g a) (hb : aux_sym_388 g b) {u : F} (hbw : aeval w b ≠ 0)
    (hu : aeval w b * u = aeval w a) :
    logHeight₁ u ≤ g * ∑ l, logHeight₁ (w l) + finrank ℚ F * (g * Real.log 2) := by
  classical
  have hu' : u = aeval w a / aeval w b := eq_div_of_mul_eq hbw (by rw [mul_comm]; exact hu)
  rw [hu', logHeight₁_div_eq_logHeight]
  set h : Fin 2 → MvPolynomial (Option τ) ℤ := ![mvpolyCoeffFinsuppDef_8 g a, mvpolyCoeffFinsuppDef_8 g b]
  have aux_sym_8921 : ∀ P : MvPolynomial τ ℤ, aux_sym_388 g P → ∀ s ∈ P.support, s.degree ≤ g :=
    fun P hP s hs => (le_totalDegree hs).trans hP.1
  have hp : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := by
    intro j
    fin_cases j
    · exact (of_mvpoly_lem_277 (aux_sym_8921 a ha)).map _
    · exact (of_mvpoly_lem_277 (aux_sym_8921 b hb)).map _
  have key := logHeight_eval_le hp (fun o : Option τ => o.elim 1 w)
  have aux_sym_1515 : (fun j => eval (fun o : Option τ => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w a, aeval w b] := by
    funext j
    fin_cases j
    · simp [h, eval_map, option_eval_of_mvpoly_lem_2, aeval_def, algebraMap_int_eq]
    · simp [h, eval_map, option_eval_of_mvpoly_lem_2, aeval_def, algebraMap_int_eq]
  rw [aux_sym_1515] at key
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ 2 ^ g := by
    intro j
    fin_cases j
    · exact coeff_sum_le_of_mvpoly_lem_24 ha
    · exact coeff_sum_le_of_mvpoly_lem_24 hb
  have hB := finrank_le_of_mvpoly_coeff_lem (F := F) h (one_le_pow₀ one_le_two) hsum
  have aux_sym_5417 : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = finrank ℚ F * (g * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
  have hy := option_sum_le_lem w
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

end AuxNs1028

end aux_sym_5167.AuxNs395.AuxNs5905
