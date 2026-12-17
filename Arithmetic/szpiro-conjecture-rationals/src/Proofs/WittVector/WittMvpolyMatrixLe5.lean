module
public import Proofs.WittVector.WittMvpolySubmodule75

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs243

namespace AuxNs2274
variable {α β σ φ ι : Type} {κ : ℕ}

theorem aux_le_lem_8631 (x : ℤ) : 0 ≤ aux_sym_17 x := Real.log_nonneg (le_max_left _ _)

theorem aux_le_lem_3195 (x y : ℤ) : aux_sym_17 (x * y) ≤ aux_sym_17 x + aux_sym_17 y := by
  unfold aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

def AuxNs2886 (B : ℝ) (F : MvPolynomial ι ℤ) : Prop := ∀ a, |((F.coeff a : ℤ) : ℝ)| ≤ B

namespace AuxNs2886
variable {B B' : ℝ} {F G : MvPolynomial ι ℤ}

theorem mono (h : AuxNs2886 B F) (hB : B ≤ B') : AuxNs2886 B' F := fun a => (h a).trans hB

theorem add (h : AuxNs2886 B F) (h' : AuxNs2886 B' G) : AuxNs2886 (B + B') (F + G) := fun a => by
  have : (F + G).coeff a = F.coeff a + G.coeff a := by simp
  rw [this, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h a) (h' a))

theorem aux_sym_60 (h : AuxNs2886 B F) (h' : AuxNs2886 B' G) : AuxNs2886 (B + B') (F - G) := fun a => by
  rw [coeff_sub, Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h a) (h' a))

theorem aux_lem_23677 (b : ι →₀ ℕ) : AuxNs2886 1 (monomial b (1 : ℤ)) := fun a => by
  classical
  rw [coeff_monomial]
  split_ifs <;> simp

theorem aux_lem_32 (h : AuxNs2886 B F) (l : ι) : AuxNs2886 B (F * X l) := fun a => by
  classical
  rw [coeff_mul_X']
  split_ifs
  · exact h _
  · simpa using (abs_nonneg _).trans (h 0)

theorem rename {ι' : Type} {f : ι → ι'} (hf : Function.Injective f) (h : AuxNs2886 B F) : AuxNs2886 B (rename f F) := fun a => by
  by_cases h0 : (MvPolynomial.rename f F).coeff a = 0
  · simpa [h0] using (abs_nonneg _).trans (h 0)
  · obtain ⟨b, rfl, -⟩ := coeff_rename_ne_zero f F a h0
    rw [coeff_rename_mapDomain f hf]
    exact h b

theorem exp_lem_15 {k Q : ℕ} {J : ℝ} (h : AuxNs296 k (2 * Q + 1) J F) : AuxNs2886 (Real.exp (J / (2 * Q + 1))) F := fun a => by
  have h₁ : aux_sym_17 (F.coeff a) ≤ J / (2 * Q + 1) := by
    rw [le_div_iff₀' (by positivity)]
    exact_mod_cast h.2 a
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h₁)

theorem aux_sym_4420 {k Q : ℕ} {J : ℝ} (aux_sym_5952 : 4 * Q ≤ J) (hd : F.totalDegree ≤ k) (h : AuxNs2886 (3 * Real.exp (J / (2 * Q + 1))) F) :
    AuxNs296 k Q J F := by
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hx : 0 ≤ J / (2 * Q + 1) := div_nonneg (by linarith) (by positivity)
  refine ⟨hd, fun a => ?_⟩
  have h₁ : aux_sym_17 (F.coeff a) ≤ 2 + J / (2 * Q + 1) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by linarith)) ((h a).trans ?_))
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
  have h₂ : (2 * Q + 1) * (J / (2 * Q + 1)) = J := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ hQ]

end AuxNs2886

theorem aux_injective_lem_286 : Function.Injective (aux_sym_6542 (α := α) β σ κ) := fun _ _ h => Sum.inl_injective (Sum.inl_injective h)

theorem of_mvpoly_lem_33 {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} (e : σ → α) {k E aux_sym_8232 Q : ℕ} {J : ℝ} (aux_sym_5952 : 4 * Q ≤ J)
    (hden : AuxNs296 k (2 * Q + 1) J den) (hnum : ∀ l, AuxNs296 k (2 * Q + 1) J (num l)) (aux_sym_7198 : k + E + κ + 2 ≤ aux_sym_8232) (i : aux_sym_3505 β σ κ) :
    AuxNs296 aux_sym_8232 Q J (aux_sym_359 κ den num e E i) := by
  have one : 1 ≤ Real.exp (J / (2 * Q + 1)) :=
    Real.one_le_exp (div_nonneg (le_trans (by positivity) aux_sym_5952) (by positivity))
  have aux_sym_8599 : ∀ l : AuxNs4472 α β σ κ, AuxNs2886 1 (X l) := fun l => AuxNs2886.aux_lem_23677 _
  have dX : ∀ l : AuxNs4472 α β σ κ, (X l : MvPolynomial _ ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have aux_sym_10316 := (AuxNs2886.exp_lem_15 hden).rename (aux_injective_lem_286 (β := β) (σ := σ) (κ := κ))
  have aux_sym_6630 := (totalDegree_rename_le (aux_sym_6542 β σ κ) den).trans hden.1
  rcases i with w | j | ⟨b, i⟩
  · refine AuxNs2886.aux_sym_4420 aux_sym_5952 ((totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_))
      (((aux_sym_10316.aux_lem_32 _).aux_sym_60 ((AuxNs2886.exp_lem_15 (hnum w)).rename aux_injective_lem_286)).mono (by linarith))
    · exact (Nat.add_le_add aux_sym_6630 (dX _)).trans (by omega)
    · exact ((totalDegree_rename_le _ _).trans (hnum w).1).trans (by omega)
  · rw [aux_sym_359]
    split_ifs
    · exact AuxNs2886.aux_sym_4420 aux_sym_5952 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega)) (aux_sym_6630.trans (by omega))))
        (((aux_sym_8599 _).aux_sym_60 aux_sym_10316).mono (by linarith))
    · refine AuxNs2886.aux_sym_4420 aux_sym_5952 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
        ((totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))))) ?_
      · exact (Nat.add_le_add (dX _) (totalDegree_X_pow _ _).le).trans (by omega)
      · rw [mul_comm (X _), X_pow_eq_monomial]
        exact ((aux_sym_8599 _).aux_sym_60 ((AuxNs2886.aux_lem_23677 0).add ((AuxNs2886.aux_lem_23677 _).aux_lem_32 _))).mono (by linarith)
  · refine AuxNs2886.aux_sym_4420 aux_sym_5952 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
      ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))) ?_
    · have : i.1.sum (fun _ => id) = κ := i.2
      exact (Nat.add_le_add (dX _) ((totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _))).trans (by omega)
    · exact (Nat.add_le_add (dX _) (dX _)).trans (by omega)
    · rw [aux_sym_359, mul_comm (X (aux_decl_268 b)), rename_monomial]
      exact ((aux_sym_8599 _).aux_sym_60 (((AuxNs2886.aux_lem_23677 _).aux_lem_32 _).add ((aux_sym_8599 _).aux_lem_32 _))).mono (by linarith)

def aux_sym_5600 (z : α ⊕ β → ℤ) (c : Fin 3 → ℤ) (t : auxDef_4999 σ κ → ℤ) (w y : auxDef_4999 σ κ → auxDef_4999 σ κ → ℤ) : AuxNs4472 α β σ κ → ℤ :=
  Sum.elim z (Sum.elim c (Sum.elim t (Sum.elim (Function.uncurry w) (Function.uncurry y))))

def aux_decl_303 (τ : α ⊕ β → ℝ) (c c' : ℝ) : AuxNs4472 α β σ κ → ℝ :=
  Sum.elim τ (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) fun _ => c')))

theorem aux_le_lem_1152 {k κ E k' m C a aux_sym_8232 : ℕ} (hk : 0 < k) (h : auxDef_884 k κ E k' m C a ≤ aux_sym_8232) :
    k * k' + κ * k + E * (k ^ 2 + 2) + 4 ≤ aux_sym_8232 ∧ k + (k ^ 2 + 2) + C * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) ≤ aux_sym_8232 ∧
      4 * m ≤ aux_sym_8232 ∧ 2 * (k' + k * E + κ + 1) + 2 ≤ aux_sym_8232 ∧ a ≤ aux_sym_8232 ∧ k + E + κ + 2 ≤ aux_sym_8232 := by
  rw [auxDef_884] at h
  obtain ⟨S, hS⟩ : ∃ S, S = k * k' + κ * k + E * (k ^ 2 + 2) + 4 := ⟨_, rfl⟩
  have e : k * k' + κ * k + E * (k ^ 2 + 2) + k + 4 = S + k := by omega
  have hE : k * E ≤ E * (k ^ 2 + 2) := by nlinarith [Nat.mul_le_mul_left E (by nlinarith : k ≤ k ^ 2 + 2)]
  have h4 : 4 ≤ S := by omega
  have h1 : C * S + (k ^ 2 + 2 * k + 1) * (S + k) ≤ (C + 1) * (k + 1) ^ 2 * (S + k) := by
    nlinarith [Nat.zero_le (C * k), Nat.zero_le (C * (k ^ 2 + 2 * k) * (S + k))]
  have h2 : 2 * S + k ^ 2 + 2 * k + 2 ≤ (k ^ 2 + 2 * k + 1) * (S + k) := by
    nlinarith [Nat.mul_le_mul_right S hk, Nat.mul_le_mul_left (k ^ 2) h4, Nat.zero_le (k ^ 2 * k), Nat.mul_le_mul_left k hk]
  rw [e] at h
  rw [← hS]
  omega

theorem eval_eq_zero_of_mvpoly_lem_12 {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α} {E : ℕ} {z : α ⊕ β → ℤ} {a : ℤ}
    {t : auxDef_4999 σ κ → ℤ} {w y : auxDef_4999 σ κ → auxDef_4999 σ κ → ℤ}
    (hrel : ∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l))
    (hy : ∀ b i, y b i = t b * eval (fun s => z (.inl (e s))) (monomial i.1 1) + (1 + a * eval (z ∘ .inl) den ^ E) * w b i)
    (i : aux_sym_3505 β σ κ) :
    eval (aux_sym_5600 z ![eval (z ∘ .inl) den, a, 1 + a * eval (z ∘ .inl) den ^ E] t w y) (aux_sym_359 κ den num e E i) = 0 := by
  rcases i with l | j | ⟨b, i⟩
  · simp only [aux_sym_359, map_sub, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hrel l)
  · rw [aux_sym_359]
    split_ifs
    · simp only [map_sub, eval_X, eval_rename]
      exact sub_self _
    · simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_X]
      exact sub_self _
  · simp only [aux_sym_359, map_sub, map_add, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hy b i)

theorem aux_le_lem_9582 {z : α ⊕ β → ℤ} {c : Fin 3 → ℤ} {t : auxDef_4999 σ κ → ℤ} {w y : auxDef_4999 σ κ → auxDef_4999 σ κ → ℤ} {τ : α ⊕ β → ℝ}
    {x x' J : ℝ} (hz : ∀ l, aux_sym_17 (z l) ≤ τ l * J ∧ τ l ≤ x) (hc : ∀ j, aux_sym_17 (c j) ≤ x * J) (ht : ∀ b, aux_sym_17 (t b) ≤ x * J)
    (hw : ∀ b i, aux_sym_17 (w b i) ≤ x * J) (hy : ∀ b i, aux_sym_17 (y b i) ≤ x' * J) (hx : x' ≤ x) (l : AuxNs4472 α β σ κ) :
    aux_sym_17 (aux_sym_5600 z c t w y l) ≤ aux_decl_303 τ x x' l * J ∧ aux_decl_303 τ x x' l ≤ x := by
  rcases l with l | j | b | ⟨b, i⟩ | ⟨b, i⟩
  exacts [hz l, ⟨hc j, le_rfl⟩, ⟨ht b, le_rfl⟩, ⟨hw b i, le_rfl⟩, ⟨hy b i, hx⟩]

theorem eval_sum_le_lem_3 [Fintype φ] (z : ι → ℤ) (lv : ι) (aux_sym_6587 : φ → ι) {aux_sym_8232 Q a : ℕ} {J : ℝ} {γ : ℕ → ℝ} (aux_sym_5952 : 4 * Q ≤ J)
    (h1 : 1 ≤ aux_sym_8232) (ha : a ≤ aux_sym_8232) (aux_sym_6589 : 0 < z lv ∧ aux_sym_17 (z lv) ≤ aux_sym_8232 * J) (hu : ∀ f, 0 < z (aux_sym_6587 f) ∧ aux_sym_17 (z (aux_sym_6587 f)) ≤ aux_sym_8232 * J)
    (hcop : Pairwise fun f f' => IsCoprime (z (aux_sym_6587 f)) (z (aux_sym_6587 f'))) (hγ : ∀ j, 0 ≤ γ j)
    (aux_sym_6713 : γ 0 + 1 / aux_sym_8232 ≤ aux_sym_17 (z lv) / J) (g1 : γ 1 + 1 / aux_sym_8232 ≤ a * ∑ f, aux_sym_17 (z (aux_sym_6587 f)) / J) (g2 : γ 2 + 1 / aux_sym_8232 ≤ aux_sym_17 (z lv) / J) :
    ∀ j < 3, (∀ f, AuxNs296 aux_sym_8232 Q J (aux_sym_7738 (X lv) (fun f => X (aux_sym_6587 f)) j f) ∧ aux_sym_7738 1 (fun _ => a) j f ≤ aux_sym_8232 ∧
        0 < eval z (aux_sym_7738 (X lv) (fun f => X (aux_sym_6587 f)) j f) ∧ aux_sym_17 (eval z (aux_sym_7738 (X lv) (fun f => X (aux_sym_6587 f)) j f)) ≤ aux_sym_8232 * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (aux_sym_7738 (X lv) (fun f => X (aux_sym_6587 f)) j f))
        (eval z (aux_sym_7738 (X lv) (fun f => X (aux_sym_6587 f)) j f'))) ∧ 0 ≤ γ j ∧
      γ j + 1 / aux_sym_8232 ≤ ∑ f, (aux_sym_7738 1 (fun _ => a) j f : ℕ) * (aux_sym_17 (eval z (aux_sym_7738 (X lv) (fun f => X (aux_sym_6587 f)) j f)) / J) := by
  have aux_sym_9461 : 0 ≤ J := le_trans (by positivity) aux_sym_5952
  have h_step_37943 : ∀ b : ι →₀ ℕ, (monomial b (1 : ℤ)).totalDegree ≤ 1 → AuxNs296 aux_sym_8232 Q J (monomial b 1) := fun b hb =>
    AuxNs2886.aux_sym_4420 aux_sym_5952 (hb.trans h1) ((AuxNs2886.aux_lem_23677 b).mono (by
      linarith [Real.one_le_exp (show 0 ≤ J / (2 * Q + 1) by positivity)]))
  have h_step_15466 : AuxNs296 aux_sym_8232 Q J (1 : MvPolynomial ι ℤ) := h_step_37943 0 (by simp)
  have h_step_10687 : ∀ l, AuxNs296 aux_sym_8232 Q J (X l : MvPolynomial ι ℤ) := fun l => h_step_37943 _ (totalDegree_X l).le
  have h_step_29902 : aux_sym_17 1 = 0 := by simp [aux_sym_17]
  have h_step_52786 : (0 : ℝ) ≤ aux_sym_8232 * J := by positivity
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals refine ⟨?_, ?_, hγ _, ?_⟩
  · rintro (_ | f) <;> simp [aux_sym_7738, h_step_15466, h_step_10687, h1, aux_sym_6589, h_step_29902, h_step_52786]
  · rintro (_ | f) (_ | f') h <;> simp_all [aux_sym_7738, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, aux_sym_7738, h_step_29902] using aux_sym_6713
  · rintro (_ | f) <;> simp [aux_sym_7738, h_step_15466, h_step_10687, h1, ha, hu, h_step_29902, h_step_52786]
  · rintro (_ | f) (_ | f') h
    · exact absurd rfl h
    · simp [aux_sym_7738, isCoprime_one_left]
    · simp [aux_sym_7738, isCoprime_one_right]
    · simp only [aux_sym_7738, eval_X]
      exact hcop fun e' => h (congrArg some e')
  · simpa [Fintype.sum_option, aux_sym_7738, h_step_29902, Finset.mul_sum] using g1
  · rintro (_ | f) <;> simp [aux_sym_7738, h_step_15466, h_step_10687, h1, aux_sym_6589, h_step_29902, h_step_52786]
  · rintro (_ | f) (_ | f') h <;> simp_all [aux_sym_7738, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, aux_sym_7738, h_step_29902] using g2

open WittMvpolyNs3

theorem mvpoly_of_prime_lem {p : ℕ} [Fact p.Prime] {n : ℕ} (lv : ι) (aux_sym_6587 : φ → ι) (a : ℕ) :
    (fun j f => aux_sym_2528 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) (MvPolynomial.map (Int.castRingHom _)
      (aux_sym_7738 (X lv) (fun f => X (aux_sym_6587 f)) j f)) ^ aux_sym_7738 1 (fun _ => a) j f) =
      aux_sym_7738 (aux_sym_9980 p n _ (X lv)) fun f => aux_sym_9980 p n _ (X (aux_sym_6587 f)) ^ a := by
  funext j f
  rcases j with _ | _ | j <;> rcases f with _ | f <;> simp [aux_sym_7738, aux_sym_3106]

theorem ne_zero_of_mvpoly_prime_lem {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) {z : α ⊕ β → ℤ} {den : MvPolynomial α ℤ}
    (hd : ((eval (z ∘ .inl) den : ℤ) : aux_sym_1256.aux_sym_7932 p) ≠ 0) : aux_sym_5221 p (aux_sym_1256.aux_sym_7932 p) n (β := β) (up p den) ≠ 0 := fun h => by
  have h₁ := eq_of_mvpoly_lem_249 hn (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) den
  have h₂ := aeval_of_mvpoly_lem_11 (Int.castRingHom (WittVector p (aux_sym_1256.aux_sym_7932 p))) (z ∘ .inl) den
  rw [h, map_zero] at h₁
  refine hd ?_
  rw [← map_intCast (wittRingHomPrimeDef_3 p n (aux_sym_1256.aux_sym_7932 p)), h₁]
  exact congrArg _ h₂

theorem aux_eq_zero_lem_543 [Fintype (auxDef_4999 σ κ)] [DecidableEq (auxDef_4999 σ κ)] {K : Type} [Field K] {h : MvPolynomial σ K}
    (hh : h.IsHomogeneous κ) {y : auxDef_4999 σ κ → auxDef_4999 σ κ → ℤ} (aux_sym_6395 : (((Matrix.of y).det : ℤ) : K) ≠ 0)
    (h0 : ∀ b, ∑ i : auxDef_4999 σ κ, h.coeff i.1 * (y b i : K) = 0) : h = 0 := by
  have hc : (fun i : auxDef_4999 σ κ => h.coeff i.1) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom K).mapMatrix (Matrix.of y)) ?_ ?_
    · rw [← RingHom.map_det]
      exact aux_sym_6395
    · funext b
      rw [Pi.zero_apply, ← h0 b]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact (coeff_sum_eq_of_mvpoly_lem_70 hh).trans (Finset.sum_eq_zero fun i _ => by rw [show h.coeff i.1 = 0 from congrFun hc i, zero_smul])

end AuxNs2274
open AuxNs2274 WittMvpolyNs3

theorem aux_lem_21115 : cardOptionDef_4 := by
  intro hT h3 hB aux_sym_9862 aux_sym_5794 α β σ φ _ _ _ _ _ n k t κ E k' m J₁ C₁ aux_sym_8232 h_step_11491 aux_sym_10966 _ _ hn hk hm hAlg h_step_41842 h_step_9538 aux_sym_7198
    J z den num e u τ γ M aux_sym_5952 he hz hden hnum aux_sym_6653 hrel hu hcop hγ hsum hM h_step_19980 hP
  by_contra hno
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327⟩ := aux_le_lem_1152 hk aux_sym_7198
  obtain ⟨a, ha⟩ : ∃ a, a = k * (k * t + 1) := ⟨_, rfl⟩
  rw [← ha] at hAlg aux_sym_4544
  push_cast at aux_sym_5952
  have p1 : (0 : ℝ) ≤ h_step_11491 := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have aux_sym_838 : (0 : ℝ) ≤ k * Fintype.card α := by positivity
  have aux_sym_2364 : (0 : ℝ) ≤ aux_sym_10966 := Nat.cast_nonneg _
  have aux_sym_6704 : 1 ≤ J := by linarith only [aux_sym_5952, p1, p2, aux_sym_838, aux_sym_2364]
  have h_step_42608 : 4 * aux_sym_10966 ≤ J := by linarith only [aux_sym_5952, p1, p2, aux_sym_838, aux_sym_2364]
  have aux_sym_9461 : 0 < J := one_pos.trans_le aux_sym_6704
  have aux_sym_5270 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h_step_13547 : (k : ℝ) ≤ aux_sym_8232 := Nat.cast_le.2 (by omega)
  have aux_sym_10749 : ∀ l, aux_sym_17 (z l) ≤ k * J := fun l => (hz l).1.trans (mul_le_mul_of_nonneg_right (hz l).2.2 aux_sym_9461.le)
  have aux_sym_10016 : aux_sym_17 (eval (z ∘ .inl) den) ≤ (k ^ 2 + 2) * J := by
    have := aux_sym_5794 α den (z ∘ .inl) k J (k * J) hden.1 aux_sym_9461.le (by positivity) (fun b => le_trans
      (le_mul_of_one_le_left (aux_le_lem_8631 _) (Nat.one_le_cast.2 (Nat.succ_pos _))) (hden.2 b)) fun l => aux_sym_10749 _
    linarith only [this, aux_sym_5952, p1, p2, aux_sym_2364]
  obtain ⟨a', v0, h_step_35097, h_step_582, h_step_51315⟩ := aux_sym_9862 _ E ((k * k' + κ * k + 2) * J) aux_sym_6653 (by positivity)
  have aux_sym_1323 : (0 : ℝ) ≤ k * k' * J := by positivity
  have aux_sym_1492 : (0 : ℝ) ≤ κ * k * J := by positivity
  have aux_sym_4257 : (0 : ℝ) ≤ E * (k ^ 2 + 2) * J := by positivity
  obtain ⟨t', w, y, hy, aux_sym_6395, h_step_27745, aux_sym_2965⟩ := h_step_41842 J (fun s => z (.inl (e s))) _ (by linarith only [aux_sym_5952, p1, aux_sym_838, aux_sym_2364])
    (fun s => aux_sym_10749 _) v0 (by linarith only [h_step_35097, aux_sym_1323]) hno
  have h_step_10766 := eval_eq_zero_of_mvpoly_lem_12 hrel hy
  generalize 1 + a' * eval (z ∘ .inl) den ^ E = v at v0 h_step_35097 h_step_582 h_step_27745 aux_sym_2965 h_step_10766
  have vS : aux_sym_17 v ≤ (k * k' + κ * k + E * (k ^ 2 + 2) + 4) * J := by
    linarith only [h_step_582, aux_sym_6704, mul_le_mul_of_nonneg_left aux_sym_10016 (Nat.cast_nonneg (α := ℝ) E)]
  have aux_sym_3096 : (k * k' + κ * k + E * (k ^ 2 + 2) + 4 : ℝ) * J ≤ aux_sym_8232 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c1) aux_sym_9461.le
  have aux_sym_9098 : aux_sym_17 v ≤ aux_sym_8232 * J := vS.trans aux_sym_3096
  have aux_sym_9486 : (k ^ 2 + 2 : ℝ) * J ≤ aux_sym_8232 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ^ 2 + 2 ≤ aux_sym_8232)) aux_sym_9461.le
  have aux_sym_3185 : 1 / (4 * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [m1])
  have m0 : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
  have aux_sym_9072 : k * k' + 2 ≤ aux_sym_17 v / J := (le_div_iff₀ aux_sym_9461).2 (by linarith only [h_step_35097, aux_sym_1492])
  have h_step_31617 : aux_sym_17 v / J ≤ aux_sym_8232 := (div_le_iff₀ aux_sym_9461).2 aux_sym_9098
  have h_step_25357 : (0 : ℝ) ≤ k * k' := by positivity
  have h_step_55277 : 1 / (aux_sym_8232 : ℝ) ≤ 1 / (4 * m) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast aux_sym_10146)
  have aux_sym_10896 : (a : ℝ) * (1 / k) = k * t + 1 := by
    rw [ha]
    push_cast
    field_simp
  obtain ⟨γ₂, h_step_49616⟩ : ∃ x, x = aux_sym_17 v / J - 1 / (4 * m) := ⟨_, rfl⟩
  have g2 : 0 ≤ γ₂ := by linarith only [h_step_49616, aux_sym_9072, h_step_25357, aux_sym_3185]
  have h_step_50098 : aux_sym_17 v - J / (4 * m) = γ₂ * J := by
    rw [h_step_49616]
    field_simp
  obtain ⟨G, aux_sym_4746, aux_sym_10825, G2, aux_sym_9917⟩ : ∃ G : ℕ → ℝ, G 0 = k * k' ∧ G 1 = a * γ + k * t ∧ G 2 = γ₂ ∧ ∀ j, 0 ≤ G j :=
    ⟨fun j => if j = 0 then k * k' else if j = 1 then a * γ + k * t else γ₂, rfl, rfl, rfl, fun j => by
      dsimp only
      split_ifs <;> positivity⟩
  obtain ⟨p, hp, h_step_41104, hkp, hF⟩ := h_step_9538 J (aux_sym_5600 z ![eval (z ∘ .inl) den, a', v] t' w y) (aux_sym_359 κ den num e E)
    (aux_sym_7738 (X (aux_sym_5630 2)) fun f => X (aux_sym_6542 β σ κ (u f))) (aux_sym_7738 1 fun _ => a) (aux_decl_303 τ aux_sym_8232 γ₂) G
    (M * eval (z ∘ .inl) den * (Matrix.of y).det) (by linarith only [aux_sym_5952, p2, aux_sym_838, aux_sym_2364])
    (aux_le_lem_9582 (fun l => ⟨(hz l).1, (hz l).2.2.trans h_step_13547⟩)
      (Fin.forall_fin_succ.2 ⟨aux_sym_10016.trans aux_sym_9486, Fin.forall_fin_two.2 ⟨h_step_51315.trans (by linarith only [aux_sym_3096, aux_sym_4257, aux_sym_6704]), aux_sym_9098⟩⟩)
      (fun b => (aux_sym_2965 b b).2.1.trans aux_sym_9098) (fun b i => (aux_sym_2965 b i).2.2.trans aux_sym_9098) (fun b i => (aux_sym_2965 b i).1.trans_eq h_step_50098)
      (by linarith only [h_step_49616, h_step_31617, m0]))
    (fun i => ⟨of_mvpoly_lem_33 e h_step_42608 hden hnum aux_sym_6327 i, h_step_10766 i⟩)
    (eval_sum_le_lem_3 _ _ _ h_step_42608 (by omega) aux_sym_4544 ⟨v0, aux_sym_9098⟩ (fun f => ⟨hu f, (aux_sym_10749 _).trans (mul_le_mul_of_nonneg_right h_step_13547 aux_sym_9461.le)⟩) hcop aux_sym_9917
      (show _ ≤ aux_sym_17 v / J by linarith only [aux_sym_4746, aux_sym_9072, h_step_55277, aux_sym_3185])
      (show _ ≤ a * ∑ f, aux_sym_17 (z (.inl (u f))) / J by
        linarith only [aux_sym_10825, aux_sym_10896, h_step_55277, aux_sym_3185, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) a)])
      (show _ ≤ aux_sym_17 v / J by linarith only [G2, h_step_49616, h_step_55277]))
    (mul_ne_zero (mul_ne_zero hM aux_sym_6653) aux_sym_6395)
    (by
      have : (k + (k ^ 2 + 2) + C₁ * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) : ℝ) * J ≤ aux_sym_8232 * J :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast c2) aux_sym_9461.le
      linarith only [this, h_step_19980, aux_sym_10016, h_step_27745, aux_le_lem_3195 (M * eval (z ∘ .inl) den) (Matrix.of y).det,
        aux_le_lem_3195 M (eval (z ∘ .inl) den), mul_le_mul_of_nonneg_left vS (Nat.cast_nonneg (α := ℝ) C₁)])
  have h_step_48846 : ∀ x : ℤ, x ∣ M * eval (z ∘ .inl) den * (Matrix.of y).det → (x : aux_sym_1256.aux_sym_7932 p) ≠ 0 := fun x hx h =>
    h_step_41104 (((CharP.intCast_eq_zero_iff _ p x).1 h).trans hx)
  obtain ⟨P, h_step_14665, aux_sym_7472⟩ := hP p (by omega) fun h => h_step_41104 ((h.mul_right _).mul_right _)
  have h_step_34990 : ∀ {F : MvPolynomial α ℤ}, F.totalDegree ≤ k → (up p F).totalDegree ≤ k := fun hF =>
    (Finset.sup_mono (support_map_subset _ _)).trans hF
  obtain ⟨𝒳, out⟩ := hAlg p (by omega) _ α β σ φ _ _ e u P le_rfl he (h_step_34990 hden.1) (fun l => h_step_34990 (hnum l).1)
    (ne_zero_of_mvpoly_prime_lem hn (h_step_48846 _ ((dvd_mul_left _ _).mul_right _))) aux_sym_7472
  obtain ⟨h, h0, hh, h_step_30039⟩ := mvpoly_coeff_ne_zero_of_submodule_lem hT h3 hB hn hk hden.1 out (τ := aux_decl_303 τ aux_sym_8232 γ₂) (γ := G)
    (fun l => (hz l).2) hγ h_step_14665 aux_sym_4746 aux_sym_10825 (aux_sym_9917 2) (fun _ _ => G2.ge) aux_sym_10046
  rw [mvpoly_of_prime_lem] at hF
  refine h0 (aux_eq_zero_lem_543 hh (h_step_48846 _ (dvd_mul_left _ _)) fun b => ?_)
  have := hF _ (h_step_30039 b)
  simp only [map_sum, map_smul, aux_eq_lem_13847, aux_eq_lem_2330 hn, wittDef_21, map_intCast, smul_eq_mul] at this
  exact this

theorem aux_lem_26456 : auxDef_1264 := by
  intro h3 hB aux_sym_9862 aux_sym_5794 h_step_41842 h_step_9538 hSM hT hAlg α β σ φ _ _ _ _ _ n k hn hk
  obtain ⟨t, ht⟩ := hAlg (Fintype.card σ) n k hn
  obtain ⟨κ, E, k', hA⟩ := ht (k * (k * t + 1))
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₁, C₁, _, _, hS⟩ := h_step_41842 hSM σ κ (m + 1) k m.succ_pos
  obtain ⟨aux_sym_8232, aux_sym_7198⟩ : ∃ aux_sym_8232, aux_sym_8232 = auxDef_884 k κ E k' (m + 1) C₁ (k * (k * t + 1)) + Fintype.card (AuxNs4472 α β σ κ) +
    Fintype.card (aux_sym_3505 β σ κ) + Fintype.card (Option φ) + n + 3 := ⟨_, rfl⟩
  have sq : aux_sym_8232 ≤ 4 * aux_sym_8232 ^ 2 := by nlinarith
  obtain ⟨J₀, Q, hC⟩ := h_step_9538 (AuxNs4472 α β σ κ) (aux_sym_3505 β σ κ) (Option φ) n 3 (4 * aux_sym_8232 ^ 2) (by omega) (by omega) (by omega) hn
    (by omega) (by omega)
  refine ⟨J₀ + J₁ + k * Fintype.card α + 4 * Q + 1, 2 * Q + 1, fun J z den num e u τ γ M h1 h2 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 => ?_⟩
  obtain ⟨H, H0, aux_sym_4628, aux_sym_4240, aux_sym_9913⟩ := aux_lem_21115 hT h3 hB aux_sym_9862 aux_sym_5794 α β σ φ n k t κ E k' (m + 1) J₁ C₁ aux_sym_8232 J₀ Q hn hk m.succ_pos hA hS
    (aux_lem_24861 (by omega) hC) (by omega) J z den num e u τ γ M h1 h2 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262
  exact ⟨H, H0, aux_sym_4628, ⟨aux_sym_4240.1, fun b => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 m.le_succ) (aux_le_lem_8631 _)).trans (aux_sym_4240.2 b)⟩, aux_sym_9913⟩

end aux_sym_5167.aux_sym_10678.AuxNs2143
