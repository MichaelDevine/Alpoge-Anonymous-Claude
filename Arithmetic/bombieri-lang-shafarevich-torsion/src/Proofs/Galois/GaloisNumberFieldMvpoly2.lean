import Proofs.NumberField.NumberFieldMvpolyMatrix38
import Proofs.NumberField.NumberFieldMvpolyMatrix22
import Proofs.Galois.GaloisNumberFieldMatrixMem2
import Proofs.Galois.GaloisMatrixTrace

namespace AuxNs4304

open AuxNs2092.K Height Module NumberField

def auxDef_12141 (g d n c s m : ℕ) : ℕ := d * (auxDef_10069 n * (m ^ 2 + (4 ^ g * d + d * (d * auxDef_1989 d) + d)) +
  s + (auxDef_10069 n * d + 1) * (d * (c + (g + 1) * (3 * d * auxDef_1989 d) + (g + 1))))

def finsetSumDef_69 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N c d : ℕ) : ℕ :=
  let n := auxDef_4689 g k N d
  auxDef_12141 g d n c (∑ t ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (auxDef_14108 e n (auxDef_10069 n * d + 1)), C m t)
    (auxDef_243 g (2 * k) (auxDef_13363 e N d n))

private theorem aux_sym_2127 {S d u v w x m h η l : ℝ} (hS : 0 ≤ S) (hd : 0 ≤ d) (hu : 0 ≤ u) (aux_sym_6589 : 0 ≤ v) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hη : 0 ≤ η) (hl : 0 ≤ l)
    (key : (S * d + 1) * (h - d * (u + x * l)) ≤ S * (η * m + d * h + (v + d * l) + d) + w * (1 + l)) :
    h ≤ (S * (m + (v + d)) + w + (S * d + 1) * (d * (u + x))) * (η + 1 + l) := by
  have r : 0 ≤ (S * d + 1) * d := by positivity
  have : 0 ≤ S * (m * (1 + l) + v * (η + l) + d * η) + w * η + (S * d + 1) * d * (u * (η + l) + x * (η + 1)) := by
    positivity
  linarith

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c d : ℕ} {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

theorem AuxNs6058.log_le_of_mvpoly_trace_lem (aux_sym_3533 : AuxNs2565.AuxNs2475 e C) (aux_sym_5421 : numberFieldMatrixFinrankDef_13 g N c) (N₀ : N ≠ 0)
    (even : Even N) (k₀ : k ≠ 0) (deg : finrank ℚ L ≤ d) (o : AuxNs6058 g N L) {Ω i} (h_step_54887 : o.Ω = Ω) (hi : o.i = i)
    (D : AuxNs4056 K L Ω (2 * k) N) {a : V (Fin g)}
    (hp : ∀ (j : ℕ) (s : L ≃ₐ[K] L), AuxNs352 i (s ∘ o.y j) fun b => D.form s b (j • a))
    (dense : ∀ (κ : Type) (δ : κ → L) (Q : MvPolynomial _ ℂ) n, Q.IsHomogeneous n →
      (∀ j : ℕ, Q.eval (D.trace i δ · (j • a)) = 0) → ∀ x, Q.eval (D.trace i δ · x) = 0) {η : ℝ}
    (aux_sym_1741 : o.AuxNs6367 η) :
    logHeight (o.y 0) ≤ finsetSumDef_69 e C g k N c d * (η + 1 + Real.log |(discr K : ℝ)|) := by
  classical
  subst h_step_54887 hi
  obtain ⟨n, hn⟩ : ∃ n, n = auxDef_4689 g k N d := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = auxDef_243 g (2 * k) (auxDef_13363 e N d n) := ⟨_, rfl⟩
  have d₀ : 0 < finrank K L := finrank_pos
  have aux_sym_8097 := finrank_mul_finrank ℚ K L
  have d₁ : finrank K L ≤ d := (Nat.le_mul_of_pos_left _ finrank_pos).trans (aux_sym_8097.trans_le deg)
  have d₂ : finrank ℚ K ≤ d := (Nat.le_mul_of_pos_right _ d₀).trans (aux_sym_8097.trans_le deg)
  obtain ⟨δ, ω, frame⟩ := finrank_exists_of_number_field_lem L
  have hF : auxDef_1989 (finrank ℚ L) ≤ auxDef_1989 d := by
    unfold auxDef_1989
    gcongr
  have ne (j : ℕ) (s) : ∃ l, D.form s l (j • a) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := o.aux_sym_8965 j
    obtain ⟨κ', aux_sym_6518, h'⟩ := hp j s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 o.aux_sym_5808 even N₀ (j • o.a))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero aux_sym_6518 fun z => hl ((congrFun h l).trans
      (mul_eq_zero_of_right κ (by simpa using z))))⟩
  choose J aux_sym_5952 using ne 0
  have hE := D.prod_lem_98 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => aux_sym_5952 s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.trace_finrank_of_ring_hom_lem o.i δ
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[K] L) → aux_sym_6119 (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, card_lem_4, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, auxDef_4689, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) d₁)).trans le_self_add
  set h := logHeight (o.y 0) / finrank K L
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have h₁ : logHeight (o.y 0) ≤ d * h := by
    rw [← div_mul_cancel₀ (logHeight (o.y 0)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
    gcongr
  have h_step_565 := aux_sym_1741.aux_sym_189
  have l₀ : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hl : Real.log |(discr K : ℝ)| = l at l₀
  have key := finrank_log_le_of_number_field_lem_11 aux_sym_3533 (o.i.comp (algebraMap K L)) (n := n) (r := auxDef_10069 n * d + 1)
    (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l => D.trace o.i δ l x) (fun x => matrixComplexDerivDef_28 (D.trace o.i δ) x)
    (AuxNs6166.aux_lem_1606 o.aux_sym_5808 theta hE E₀ hS) (fun j Q hQ z x => mvpoly_eval_eq_zero_of_complex_lem_4 (fun l => (theta l).aux_sym_5811) hQ
      (AuxNs6166.eval_eq_zero_of_mvpoly_complex_lem o.aux_sym_5808 theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.trace_ne_zero_lem_3 o.aux_sym_5808 frame N₀ even x.2)
    (fun f => (AuxNs6166.mvpoly_complex_ne_zero_of_option_lem o.aux_sym_5808 theta (by positivity) (even_two_mul k) (by positivity) f).imp
      fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, auxDef_4689]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold auxDef_1742
      gcongr) (hn ▸ le_add_self) (t := fun j : Fin m => ⟨j.1 • a, ne j⟩) (fun j => D.trace_alg_hom_lem_3 δ (hp j))
    (fun j hj Q hQ z x => dense _ δ Q j hQ (fun i => by
      rcases eq_or_ne j 0 with rfl | j₀
      · have e (x) : Q.eval x = Q.eval 0 := by simpa using (eval_eq_lem_43 hQ 0 x).symm
        exact (e _).trans ((e _).symm.trans (z ⟨0, hm ▸ Nat.succ_pos _⟩))
      have le : j * (finrank K L * N ^ 2) ≤ auxDef_13363 e N d n := Nat.mul_le_mul hj (Nat.mul_le_mul_right _ d₁)
      exact (AuxNs6166.eval_lem_4 theta hQ).aux_eq_zero_lem_2131 o.aux_sym_5808 (even_two_mul k) (by positivity)
        (by positivity) (fun i hi => z ⟨i, hm ▸ Nat.lt_succ_of_lt (hi.trans_le (by gcongr))⟩) i) x)
    (η := h - d * ((c + (g + 1) * (3 * d * auxDef_1989 d) : ℕ) + (g + 1 : ℕ) * l))
    (μ := η * (m ^ 2 : ℕ) + d * h + ((4 ^ g * d + d * (d * auxDef_1989 d) : ℕ) + d * l)) (by positivity)
    (fun j => by
      have h₂ := hl ▸ frame.finrank_log_le_of_galois_lem (K := K) (o.y j)
      have h₃ : (finrank ℚ K : ℝ) * (l + (finrank ℚ L * auxDef_1989 (finrank ℚ L) : ℕ)) ≤
          d * (l + (d * auxDef_1989 d : ℕ)) := by gcongr
      have h₄ := aux_sym_1741.le_of_number_field_finrank_lem_9 N₀ even deg j
      push_cast at h₂ h₃ ⊢
      linarith)
    fun j π hπ => by
      refine le_trans ?_ (hl ▸ D.finrank_card_le_of_trace_lem o.aux_sym_5808 frame N₀ even aux_sym_5421 (o.aux_lem_16921 ▸ o.aux_sym_8965 0) (hp j) hπ)
      rw [Nat.cast_succ g]
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  rw [hl, Nat.cast_succ, Nat.cast_mul] at key
  rw [finsetSumDef_69, ← hn, ← hm, auxDef_12141, Nat.cast_mul d, mul_assoc]
  have sum := Nat.cast_le (α := ℝ).2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (f := fun t => ∑ m ∈ Finset.range (auxDef_14108 e n (auxDef_10069 n * d + 1)), C m t)
    (Finset.mem_range.2 (Nat.lt_succ_of_le d₂)))
  have := aux_sym_2127 (Nat.cast_nonneg _) d.cast_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_step_565 l₀ (key.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add_right (Nat.cast_le.2 d₂) _) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right sum (by positivity))))
  refine h₁.trans (mul_le_mul_of_nonneg_left (this.trans_eq ?_) d.cast_nonneg)
  push_cast
  ring

omit [NumberField K] [IsGalois K L] in
theorem AuxNs6058.AuxNs6367.aux_le_lem_3546 {o : AuxNs6058 g N L} {η : ℝ} (k : o.AuxNs6367 η) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ (c + (1 + c) * listSumDef_3 g N d (1 + c * 2 + 4 ^ g * d) ^ 2 : ℕ) * η := by
  obtain ⟨j, hj, high⟩ := o.lt_of_finrank_lem g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  generalize listSumDef_3 g N d _ = m at hj
  have h_step_565 := k.aux_sym_189
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have := k.le_of_number_field_finrank_lem_9 N₀ hN hd ⟨j, hj⟩
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

end AuxNs4304
