import Proofs.MvPolynomial.MvpolyMatrixDet23
import Proofs.NumberField.NumberFieldMatrixDetLe2
import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs
import Proofs.Computability.PrimeComputableFinset2

namespace AuxNs4304

open AuxNs2092.K MvPolynomial Height Module AuxNs401

def auxDef_1742 (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def auxDef_10764 (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ auxDef_1742 g N * ((g + 2) ^ auxDef_1742 g N + auxDef_1742 g N)) +
    auxDef_1742 g N

theorem computable_lem_690 : Computable₂ auxDef_10764 := by
  have hg : Computable fun x : ℕ × ℕ => x.1 + 1 := aux_sym_9224.aux_sym_7783.add .fst (.const 1)
  have hd : Computable fun x : ℕ × ℕ => auxDef_1742 x.1 x.2 :=
    aux_sym_9224.aux_sym_7783.mul hg (aux_sym_9224.aux_sym_7783.pow (aux_sym_9224.aux_sym_7783.mul hg (aux_sym_9224.aux_sym_7783.pow .snd (.const 2))) .fst)
  have hn : Computable fun x : ℕ × ℕ => (x.1 + 2) ^ auxDef_1742 x.1 x.2 := aux_sym_9224.aux_sym_7783.pow (aux_sym_9224.aux_sym_7783.add .fst (.const 2)) hd
  have hN : Computable fun x : ℕ × ℕ => x.2 ^ x.1 := aux_sym_9224.aux_sym_7783.pow .snd .fst
  exact aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.mul hN hN) (aux_sym_9224.aux_sym_7783.mul hn (aux_sym_9224.aux_sym_7783.add hn hd))) hd

namespace AuxNs401

theorem mvpoly_finrank_ne_zero_of_number_field_lem_2 {A Λ κ L : Type} [Fintype κ] [Field L] [NumberField L] (i : L →+* ℂ) {q : A → κ → ℂ}
    {t : Λ → A} {x : Λ → κ → L} {h : ℝ} (h0 : 0 ≤ h) (hx : ∀ l, AuxNs352 i (x l) (q (t l)))
    (hh : ∀ l, logHeight (x l) ≤ h) {d : ℕ}
    (dense : ∀ ρ : (Fin d → κ) → ℂ, (∀ l, ∑ m, ρ m * ∏ j, q (t l) (m j) = 0) → ∀ a, ∑ m, ρ m * ∏ j, q a (m j) = 0)
    {R : MvPolynomial κ ℂ} (hR : R.IsHomogeneous d) (aux_sym_6589 : ∀ a, eval (q a) R = 0) {s : κ}
    (hd : ∃ a, eval (q a) (pderiv s R) ≠ 0) :
    ∃ v : (Fin d → κ) → L, (∀ a, eval (q a) (∑ m, C (i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (q a) (pderiv s (∑ m, C (i (v m)) * ∏ j, X (m j) : MvPolynomial κ ℂ)) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ Fintype.card κ ^ d * (Fintype.card κ ^ d * finrank ℚ L + d * h) := by
  obtain ⟨ρ, rfl⟩ := complex_sum_lem_15 d R hR
  obtain ⟨a, ha⟩ := hd
  have value : ∀ (w : (Fin d → κ) → ℂ) l,
      ∑ m, w m * ∏ j, q (t l) (m j) = 0 ↔ ∑ m, w m * i (∏ j, x l (m j)) = 0 := fun w l => by
    obtain ⟨c, c0, e⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * i _), Finset.mul_sum, e]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, eval_prod, eval_X] at aux_sym_6589 ha ⊢
  obtain ⟨v, v1, v2, v3, aux_sym_5719⟩ := finrank_card_ne_zero_of_ring_hom_lem i (fun l (m : Fin d → κ) => ∏ j, x l (m j))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (sum_prod_le_lem_4 fun _ => x l).trans (by simpa using mul_le_mul_of_nonneg_left (hh l) d.cast_nonneg))
    _ ρ (fun l => (value ρ l).1 (aux_sym_6589 _)) ha
  refine ⟨v, dense _ fun l => (value _ l).2 ?_, ⟨a, v2⟩, v3, by simpa using aux_sym_5719⟩
  simpa only [map_sum, map_mul, map_zero] using congrArg i (v1 l)

variable {g N M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : Type}

theorem aux_lem_1606 (h : aux_sym_4990 Ω) (hN : Even N) (f : κ → aux_sym_6119 (Fin g) N) : mvpolyComplexEvalDef_22 fun a => aux_sym_296 N Ω a ∘ f := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (AuxNs6166.prod_ne_zero_lem h Finset.univ
    (fun t _ => aux_lem_32223 h hN f (hn t)) fun t _ => Function.ne_iff.2 (hH t).2)
  rw [Finset.prod_apply] at ha
  exact ⟨a, fun t => Finset.prod_ne_zero_iff.1 ha t (Finset.mem_univ t)⟩

theorem aux_sym_3218 (h : aux_sym_4990 Ω) (hN : Even N) (N₀ : N ≠ 0) (f : Option (Option (Fin g)) → aux_sym_6119 (Fin g) N) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (auxDef_1742 g N) ∧ ∀ a, eval (aux_sym_296 N Ω a ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := mvpoly_lin_indep_exists_lem (κ := Option (Fin g)) (((g + 1) * N ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine mvpoly_complex_ne_zero_of_lin_indep_lem_2 _ hP hi fun hi => ?_
  have e := AuxNs6166.aux_lem_451 h hN N₀ (by positivity) (fun u => aux_lem_32223 h hN f (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem sum_prod_eq_zero_of_complex_lem [Fintype κ] (dense : AuxNs2320) (h : aux_sym_4990 Ω) (hN : Even N) (M₀ : M ≠ 0) {d : ℕ}
    (hM : N * d.factorial ∣ M) (f : κ → aux_sym_6119 (Fin g) N) (ρ : (Fin d → κ) → ℂ)
    (hρ : ∀ l, ∑ m, ρ m * ∏ j, aux_sym_296 N Ω (aux_decl_185 M l) (f (m j)) = 0) (a : V (Fin g)) :
    ∑ m, ρ m * ∏ j, aux_sym_296 N Ω a (f (m j)) = 0 := by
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

theorem mvpoly_eval_eq_of_complex_lem_13 {ι : Type} [Fintype ι] [Fintype κ] {f : κ → ι} {b : ι} (hb : b ∉ Set.range f) (x : ι → ℂ)
    (Q : MvPolynomial (Option κ) ℂ) :
    eval x (pderiv b (rename (fun o => o.elim b f) Q)) = eval (x ∘ fun o => o.elim b f) (pderiv none Q) := by
  classical
  have c := mvpoly_sum_eq_lem_22 (fun o : Option κ => o.elim b f) x (Pi.single b 1) Q
  have hf : ∀ o, f o ≠ b := fun o h => hb ⟨o, h⟩
  simpa [Fintype.sum_option, Pi.single_apply, hf] using c

theorem aux_lem_28684 (aux_sym_1762 : numberFieldDef_16) (dense : AuxNs2320) {L : Type} [Field L] [NumberField L]
    (z : AuxNs4635 g M L) (hN : Even N) (M₀ : M ≠ 0) (hM : N * (auxDef_1742 g N).factorial ∣ M)
    (e : Option (Option (Fin g)) → aux_sym_6119 (Fin g) N) (free : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n,
      Q.IsHomogeneous n → (∀ a, eval ((aux_sym_296 N z.Ω a ∘ e) ∘ some) Q = 0) → Q = 0) :
    ∃ v : (Fin (auxDef_1742 g N) → Option (Option (Fin g))) → L,
      (∀ a, eval (aux_sym_296 N z.Ω a ∘ e) (∑ m, C (z.i (v m)) * ∏ j, X (m j)) = 0) ∧
      (∃ a, eval (aux_sym_296 N z.Ω a ∘ e) (pderiv none (∑ m, C (z.i (v m)) * ∏ j, X (m j) : MvPolynomial _ ℂ)) ≠ 0) ∧
      (∃ m, v m = 1) ∧ logHeight v ≤ ((g + 2) ^ auxDef_1742 g N * ((g + 2) ^ auxDef_1742 g N +
        auxDef_1742 g N) : ℕ) * (logHeight z.y + finrank ℚ L) := by
  choose x hx hh using aux_sym_1762 g N M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  obtain ⟨Q, aux_sym_9284, hQ, aux_sym_6589⟩ := aux_sym_3218 z.aux_sym_5808 hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) e
  obtain ⟨R, hR, hw, hs⟩ := mvpoly_complex_ne_zero_lem_17 (aux_lem_1606 z.aux_sym_5808 hN e) none free _ Q aux_sym_9284 hQ aux_sym_6589
  obtain ⟨v, v1, v2, v3, aux_sym_5719⟩ := mvpoly_finrank_ne_zero_of_number_field_lem_2 z.i (q := fun a => aux_sym_296 N z.Ω a ∘ e) (t := aux_decl_185 M)
    (x := fun l => x l ∘ e) h0 (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ e) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (hh l)) (sum_prod_eq_zero_of_complex_lem dense z.aux_sym_5808 hN M₀ hM e) hR hw hs
  refine ⟨v, v1, v2, v3, aux_sym_5719.trans ?_⟩
  rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, ← Nat.cast_pow]
  generalize (g + 2) ^ auxDef_1742 g N = n
  generalize auxDef_1742 g N = d
  push_cast
  rw [mul_assoc]
  gcongr
  nlinarith [mul_nonneg n.cast_nonneg h0, mul_nonneg (d.cast_nonneg (α := ℝ)) (finrank ℚ L).cast_nonneg]

end AuxNs401

theorem aux_lem_12973 (kernel : mvpolyMatrixComplexDef_36) (aux_sym_1762 : numberFieldDef_16) (dense : AuxNs2320) :
    AuxNs1574 auxDef_10764 := by
  intro g N M L _ _ z hN hI M₀ hM
  have hd : auxDef_1742 g N ≤ auxDef_10764 g N := Nat.le_add_left _ _
  obtain ⟨f, free⟩ := aux_lem_15347 (p := aux_sym_296 N z.Ω) (aux_sym_288 N z.Ω) (aux_lem_1606 z.aux_sym_5808 hN id)
    (fun n Q => kernel g N n z.Ω Q z.aux_sym_5808) fun a => Function.ne_iff.1 (hI _ z.aux_sym_5808 a)
  choose ρ h_step_16186 aux_sym_5470 h_step_5528 h_step_19877 using fun b : aux_sym_6119 (Fin g) N => aux_lem_28684 aux_sym_1762 dense z hN M₀
    ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial hd)).trans hM) (fun o => o.elim b f) free
  refine ⟨f, _, ρ, hd, free, ?_, fun b hb => ?_⟩
  · refine ((sum_le_lem_397 ρ h_step_5528).trans (Finset.sum_le_sum fun b _ => h_step_19877 b)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_right _ _))
      (add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))
  · intro P
    have e : P = rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [P, map_sum, map_mul, map_prod, rename_C, rename_X]
    simp only [e, eval_rename, mvpoly_eval_eq_of_complex_lem_13 hb]
    exact ⟨h_step_16186 b, aux_sym_5470 b⟩

end AuxNs4304
