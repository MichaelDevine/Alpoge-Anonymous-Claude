import Proofs.MatrixLinear.MatrixLinearNs122MvpolyPolyDeriv
import Proofs.CombinatoricsGraph.MatrixLinearNs122LogHeightSum
import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatIdPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K MvPolynomial Height Module MatrixLinearNs122

def wittSubspaceDef_174 (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def computableDef_38 (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ wittSubspaceDef_174 g N * ((g + 2) ^ wittSubspaceDef_174 g N + wittSubspaceDef_174 g N)) +
    wittSubspaceDef_174 g N

theorem computable_eq_lem_1060 : Computable₂ computableDef_38 := by
  have hg : Computable fun x : ℕ × ℕ => x.1 + 1 := LinearRecurrenceNs142.LinearRecurrenceNatNs8.add .fst (.const 1)
  have hd : Computable fun x : ℕ × ℕ => wittSubspaceDef_174 x.1 x.2 :=
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul hg (LinearRecurrenceNs142.LinearRecurrenceNatNs8.pow (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul hg (LinearRecurrenceNs142.LinearRecurrenceNatNs8.pow .snd (.const 2))) .fst)
  have hn : Computable fun x : ℕ × ℕ => (x.1 + 2) ^ wittSubspaceDef_174 x.1 x.2 := LinearRecurrenceNs142.LinearRecurrenceNatNs8.pow (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add .fst (.const 2)) hd
  have hN : Computable fun x : ℕ × ℕ => x.2 ^ x.1 := LinearRecurrenceNs142.LinearRecurrenceNatNs8.pow .snd .fst
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul hN hN) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul hn (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add hn hd))) hd

namespace MatrixLinearNs122

theorem witt_subspace_prop_of_mvpoly_poly_lem_250 {A Λ κ L : Type} [Fintype κ] [Field L] [NumberField L] (i : L →+* ℂ) {q : A → κ → ℂ}
    {t : Λ → A} {x : Λ → κ → L} {h : ℝ} (h0 : 0 ≤ h) (hx : ∀ l, PolynomialRingsRepresentsNs i (x l) (q (t l)))
    (hh : ∀ l, logHeight (x l) ≤ h) {d : ℕ}
    (dense : ∀ ρ : (Fin d → κ) → ℂ, (∀ l, ∑ m, ρ m * ∏ j, q (t l) (m j) = 0) → ∀ a, ∑ m, ρ m * ∏ j, q a (m j) = 0)
    {R : MvPolynomial κ ℂ} (hR : R.IsHomogeneous d) (core_arithmetic_eq_lem_15176 : ∀ a, eval (q a) R = 0) {s : κ}
    (hd : ∃ a, eval (q a) (pderiv s R) ≠ 0) :
    ∃ v : (Fin d → κ) → L, (∀ a, eval (q a) (∑ m, C (i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (q a) (pderiv s (∑ m, C (i (v m)) * ∏ j, X (m j) : MvPolynomial κ ℂ)) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card κ ^ d * (Fintype.card κ ^ d * finrank ℚ L + d * h) := by
  obtain ⟨ρ, rfl⟩ := sum_prod_eq_of_mvpoly_poly_lem_2 d R hR
  obtain ⟨a, ha⟩ := hd
  have value : ∀ (w : (Fin d → κ) → ℂ) l,
      ∑ m, w m * ∏ j, q (t l) (m j) = 0 ↔ ∑ m, w m * i (∏ j, x l (m j)) = 0 := fun w l => by
    obtain ⟨c, c0, e⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * i _), Finset.mul_sum, e]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, eval_prod, eval_X] at core_arithmetic_eq_lem_15176 ha ⊢
  obtain ⟨v, v1, v2, v3, matrix_linear_le_lem_1238⟩ := log_height_finrank_exists_of_sum_lem i (fun l (m : Fin d → κ) => ∏ j, x l (m j))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (log_height_sum_prod_le_lem_6 fun _ => x l).trans (by simpa using mul_le_mul_of_nonneg_left (hh l) d.cast_nonneg))
    _ ρ (fun l => (value ρ l).1 (core_arithmetic_eq_lem_15176 _)) ha
  refine ⟨v, dense _ fun l => (value _ l).2 ?_, ⟨a, v2⟩, v3, by simpa using matrix_linear_le_lem_1238⟩
  simpa only [map_sum, map_mul, map_zero] using congrArg i (v1 l)

variable {g N M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : Type}

theorem abelian_heights_eq_lem_124 (h : MatrixLinearNs1282 Ω) (hN : Even N) (f : κ → MatrixLinearNs1568 (Fin g) N) : MvpolyPolyDerivStruct18 fun a => core_arithmetic_nonempty_lem N Ω a ∘ f := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (AbelianHeightsNs520.abs_prod_ne_zero_lem h Finset.univ
    (fun t _ => artin_galois_lt_lem_900 h hN f (hn t)) fun t _ => Function.ne_iff.2 (hH t).2)
  rw [Finset.prod_apply] at ha
  exact ⟨a, fun t => Finset.prod_ne_zero_iff.1 ha t (Finset.mem_univ t)⟩

theorem sum_exists_lem_64 (h : MatrixLinearNs1282 Ω) (hN : Even N) (N₀ : N ≠ 0) (f : Option (Option (Fin g)) → MatrixLinearNs1568 (Fin g) N) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (wittSubspaceDef_174 g N) ∧ ∀ a, eval (core_arithmetic_nonempty_lem N Ω a ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := mvpoly_poly_lin_indep_prop_lem (κ := Option (Fin g)) (((g + 1) * N ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine mvpoly_poly_ne_zero_lem_94 _ hP hi fun hi => ?_
  have e := AbelianHeightsNs520.card_le_of_matrix_lem_2 h hN N₀ (by positivity) (fun u => artin_galois_lt_lem_900 h hN f (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem sum_prod_eq_zero_lem_2 [Fintype κ] (dense : AbelianHeightsNs196) (h : MatrixLinearNs1282 Ω) (hN : Even N) (M₀ : M ≠ 0) {d : ℕ}
    (hM : N * d.factorial ∣ M) (f : κ → MatrixLinearNs1568 (Fin g) N) (ρ : (Fin d → κ) → ℂ)
    (hρ : ∀ l, ∑ m, ρ m * ∏ j, core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M l) (f (m j)) = 0) (a : V (Fin g)) :
    ∑ m, ρ m * ∏ j, core_arithmetic_nonempty_lem N Ω a (f (m j)) = 0 := by
  by_contra ha
  obtain ⟨l, hl⟩ := dense g N M d 1 Ω {∑ m, C (ρ m) * ∏ j, X (0, f (m j))} h hN M₀ hM
    (by
      rw [Finset.sum_singleton]
      refine (IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul ?_ _).totalDegree_le
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((0 : Fin 1), f (m j)))
    fun H hH => by
      rw [Finset.mem_singleton.1 hH]
      exact ⟨⟨∑ _j : Fin d, Pi.single 0 1, IsWeightedHomogeneous.sum _ _ _ fun m _ =>
        (IsWeightedHomogeneous.prod _ _ _ fun j _ => isWeightedHomogeneous_X ℂ _ _).C_mul _⟩,
        fun _ => a, by simpa using ha⟩
  exact hl _ (Finset.mem_singleton_self _) (by simpa using hρ (l 0))

theorem deriv_eq_of_mvpoly_poly_lem_126 {ι : Type} [Fintype ι] [Fintype κ] {f : κ → ι} {b : ι} (hb : b ∉ Set.range f) (x : ι → ℂ)
    (Q : MvPolynomial (Option κ) ℂ) :
    eval x (pderiv b (rename (fun o => o.elim b f) Q)) = eval (x ∘ fun o => o.elim b f) (pderiv none Q) := by
  classical
  have c := deriv_sum_eq_of_mvpoly_poly_lem_134 (fun o : Option κ => o.elim b f) x (Pi.single b 1) Q
  have hf : ∀ o, f o ≠ b := fun o h => hb ⟨o, h⟩
  simpa [Fintype.sum_option, Pi.single_apply, hf] using c

theorem mvpoly_poly_sum_exists_lem_48 (nat_deg_ne_zero_of_coeff_lem : IsLogHeightExistsPred) (dense : AbelianHeightsNs196) {L : Type} [Field L] [NumberField L]
    (z : WittSubspaceNs800 g M L) (hN : Even N) (M₀ : M ≠ 0) (hM : N * (wittSubspaceDef_174 g N).factorial ∣ M)
    (e : Option (Option (Fin g)) → MatrixLinearNs1568 (Fin g) N) (free : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n,
      Q.IsHomogeneous n → (∀ a, eval ((core_arithmetic_nonempty_lem N z.Ω a ∘ e) ∘ some) Q = 0) → Q = 0) :
    ∃ v : (Fin (wittSubspaceDef_174 g N) → Option (Option (Fin g))) → L,
      (∀ a, eval (core_arithmetic_nonempty_lem N z.Ω a ∘ e) (∑ m, C (z.i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (core_arithmetic_nonempty_lem N z.Ω a ∘ e) (pderiv none (∑ m, C (z.i (v m)) * ∏ j, X (m j) : MvPolynomial _ ℂ)) ≠ 0) ∧
      (∃ m, v m = 1) ∧ logHeight v ≤ ((g + 2) ^ wittSubspaceDef_174 g N * ((g + 2) ^ wittSubspaceDef_174 g N +
        wittSubspaceDef_174 g N) : ℕ) * (logHeight z.y + finrank ℚ L) := by
  choose x hx hh using nat_deg_ne_zero_of_coeff_lem g N M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  obtain ⟨Q, CoreArithmeticNs3418, hQ, core_arithmetic_eq_lem_15176⟩ := sum_exists_lem_64 z.absDef_314 hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) e
  obtain ⟨R, hR, hw, hs⟩ := mvpoly_poly_deriv_exists_lem_16 (abelian_heights_eq_lem_124 z.absDef_314 hN e) none free _ Q CoreArithmeticNs3418 hQ core_arithmetic_eq_lem_15176
  obtain ⟨v, v1, v2, v3, matrix_linear_le_lem_1238⟩ := witt_subspace_prop_of_mvpoly_poly_lem_250 z.i (q := fun a => core_arithmetic_nonempty_lem N z.Ω a ∘ e) (t := core_arithmetic_eq_lem_118 M)
    (x := fun l => x l ∘ e) h0 (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ e) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (hh l)) (sum_prod_eq_zero_lem_2 dense z.absDef_314 hN M₀ hM e) hR hw hs
  refine ⟨v, v1, v2, v3, matrix_linear_le_lem_1238.trans ?_⟩
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, ← Nat.cast_pow]
  generalize (g + 2) ^ wittSubspaceDef_174 g N = n
  generalize wittSubspaceDef_174 g N = d
  push_cast
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg n.cast_nonneg h0, mul_nonneg (d.cast_nonneg (α := ℝ)) (finrank ℚ L).cast_nonneg]

end MatrixLinearNs122

theorem witt_subspace_prop_lem_376 (kernel : IsMvpolyPolyMatrixNeZeroPred10) (nat_deg_ne_zero_of_coeff_lem : IsLogHeightExistsPred) (dense : AbelianHeightsNs196) :
    PolynomialRingsNs504 computableDef_38 := by
  intro g N M L _ _ z hN hI M₀ hM
  have hd : wittSubspaceDef_174 g N ≤ computableDef_38 g N := Nat.le_add_left _ _
  obtain ⟨f, free⟩ := mvpoly_poly_eq_zero_lem_158 (p := core_arithmetic_nonempty_lem N z.Ω) (matrixDef_10 N z.Ω) (abelian_heights_eq_lem_124 z.absDef_314 hN id)
    (fun n Q => kernel g N n z.Ω Q z.absDef_314) fun a => Function.ne_iff.1 (hI _ z.absDef_314 a)
  choose ρ h_step_hyp_18308 matrix_linear_eq_zero_lem_828 h_eq_hyp_936 h_le_hyp_5524 using fun b : MatrixLinearNs1568 (Fin g) N => mvpoly_poly_sum_exists_lem_48 nat_deg_ne_zero_of_coeff_lem dense z hN M₀
    ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial hd)).trans hM) (fun o => o.elim b f) free
  refine ⟨f, _, ρ, hd, free, ?_, fun b hb => ?_⟩
  · refine ((log_height_sum_le_lem_30 ρ h_eq_hyp_936).trans (Finset.sum_le_sum fun b _ => h_le_hyp_5524 b)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))
  · intro P
    have e : P = rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [P, map_sum, map_mul, map_prod, rename_C, rename_X]
    simp only [e, eval_rename, deriv_eq_of_mvpoly_poly_lem_126 hb]
    exact ⟨h_step_hyp_18308 b, matrix_linear_eq_zero_lem_828 b⟩

end CoreArithmeticNs2522
