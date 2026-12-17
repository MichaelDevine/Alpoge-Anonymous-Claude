import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField Height Module Real aux_sym_5167.V.aux_sym_7037 AuxNs2938 aux_sym_279

section Norms
variable {E : Type} [Field E] [NumberField E]

private theorem norm_eq_lem_51 (hP : AuxNs1230) (w : aux_sym_9762 E) : w.norm 1 = 1 := by
  have h := ((hP E).1 w 1 1).1
  rw [one_mul] at h
  have aux_sym_8036 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (((hP E).1 w 1 1).2.2.2.1.mp h0)
  have h2 : w.norm 1 * w.norm 1 = w.norm 1 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel₀ aux_sym_8036 h2

private def normDef (hP : AuxNs1230) (w : aux_sym_9762 E) : E →*₀ ℝ where
  toFun := w.norm
  map_zero' := ((hP E).1 w 0 0).2.2.2.1.mpr rfl
  map_one' := norm_eq_lem_51 hP w
  map_mul' x y := ((hP E).1 w x y).1

private theorem norm_eq_lem_61 (hP : AuxNs1230) (w : aux_sym_9762 E) (x : E) (k : ℕ) : w.norm (x ^ k) = w.norm x ^ k :=
  map_pow (normDef hP w) x k

private theorem norm_eq_lem_40 (hP : AuxNs1230) (w : aux_sym_9762 E) (x : E) : w.norm (-x) = w.norm x := by
  have h1 : w.norm (-1) * w.norm (-1) = 1 := by
    rw [← ((hP E).1 w (-1) (-1)).1, neg_one_mul, neg_neg, norm_eq_lem_51 hP w]
  have h0 : 0 ≤ w.norm (-1) := ((hP E).1 w (-1) 1).2.2.1
  have hm : w.norm (-1) = 1 := by
    rcases mul_self_eq_one_iff.mp h1 with h | h
    · exact h
    · linarith
  rw [neg_eq_neg_one_mul, ((hP E).1 w (-1) x).1, hm, one_mul]

private theorem norm_le_lem_59 (hP : AuxNs1230) (w : aux_sym_9762 E) (k : ℕ) :
    w.norm (k : E) ≤ w.bound 2 ^ k := by
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  induction k with
  | zero =>
    rw [Nat.cast_zero, pow_zero, ((hP E).1 w 0 0).2.2.2.1.mpr rfl]
    exact zero_le_one
  | succ k ih =>
    push_cast
    calc w.norm ((k : E) + 1) ≤ w.bound 2 * max (w.norm (k : E)) (w.norm 1) := ((hP E).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * w.bound 2 ^ k :=
        mul_le_mul_of_nonneg_left (max_le ih (by rw [norm_eq_lem_51 hP w]; exact one_le_pow₀ hb))
          (by linarith)
      _ = w.bound 2 ^ (k + 1) := by ring

private theorem norm_le_lem_90 (hP : AuxNs1230) (w : aux_sym_9762 E) (m : ℤ) :
    w.norm (m : E) ≤ w.bound 2 ^ m.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [Int.cast_natCast, Int.natAbs_natCast]
    exact norm_le_lem_59 hP w k
  · rw [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast, norm_eq_lem_40 hP w]
    exact norm_le_lem_59 hP w k

private theorem norm_sum_le_of_finset_lem_3 (hP : AuxNs1230) (w : aux_sym_9762 E) {ι : Type} (S : Finset ι) (f : ι → E)
    (k : ι → ℕ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ S, w.norm (f i) ≤ w.bound 2 ^ k i * M) :
    w.norm (∑ i ∈ S, f i) ≤ w.bound 2 ^ (∑ i ∈ S, (k i + 1)) * M := by
  classical
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ((hP E).1 w 0 0).2.2.2.1.mpr rfl]
    exact mul_nonneg (pow_nonneg (by linarith) _) hM
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    calc w.norm (f a + ∑ i ∈ S, f i) ≤ w.bound 2 * max (w.norm (f a)) (w.norm (∑ i ∈ S, f i)) :=
          ((hP E).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ (k a + ∑ i ∈ S, (k i + 1)) * M) := by
          refine mul_le_mul_of_nonneg_left (max_le (h1.trans ?_) (h2.trans ?_)) (by linarith)
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.le_add_right _ _)) hM
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.le_add_left _ _)) hM
      _ = w.bound 2 ^ (k a + 1 + ∑ i ∈ S, (k i + 1)) * M := by ring

private theorem norm_aeval_le_of_mvpoly_lem_5 (hP : AuxNs1230) (w : aux_sym_9762 E) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (h_step_38128 : aux_sym_388 g P) (t : σ → E) {M : ℝ} (hM : 1 ≤ M) (ht : ∀ l, w.norm (t l) ≤ M) :
    w.norm (aeval t P) ≤ w.bound 2 ^ 2 ^ (g + 1) * M ^ g := by
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  have aux_sym_7333 : 0 ≤ M := by linarith
  have aux_sym_1930 : ∀ x : E, 0 ≤ w.norm x := fun x => ((hP E).1 w x 0).2.2.1
  rw [aeval_def, eval₂_eq]
  have h_step_12338 : ∀ a ∈ P.support, w.norm (algebraMap ℤ E (P.coeff a) * ∏ i ∈ a.support, t i ^ a i) ≤
      w.bound 2 ^ (P.coeff a).natAbs * M ^ g := by
    intro a ha
    have hmul : w.norm (algebraMap ℤ E (P.coeff a) * ∏ i ∈ a.support, t i ^ a i) =
        w.norm (algebraMap ℤ E (P.coeff a)) * ∏ i ∈ a.support, w.norm (t i) ^ a i := by
      change normDef hP w _ = normDef hP w _ * ∏ i ∈ a.support, normDef hP w (t i) ^ a i
      rw [map_mul, map_prod]
      simp only [map_pow]
    rw [hmul]
    have hc : w.norm (algebraMap ℤ E (P.coeff a)) ≤ w.bound 2 ^ (P.coeff a).natAbs := by
      rw [eq_intCast]
      exact norm_le_lem_90 hP w _
    have aux_sym_8200 : ∏ i ∈ a.support, w.norm (t i) ^ a i ≤ M ^ g := by
      calc ∏ i ∈ a.support, w.norm (t i) ^ a i ≤ ∏ i ∈ a.support, M ^ a i :=
            Finset.prod_le_prod₀ (fun i _ => pow_nonneg (aux_sym_1930 _) _) (fun i _ => pow_le_pow_left₀ (aux_sym_1930 _) (ht i) _)
        _ = M ^ (∑ i ∈ a.support, a i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ M ^ g := pow_le_pow_right₀ hM ((le_totalDegree ha).trans h_step_38128.1)
    exact mul_le_mul hc aux_sym_8200 (Finset.prod_nonneg fun i _ => pow_nonneg (aux_sym_1930 _) _)
      (pow_nonneg (by linarith) _)
  refine (norm_sum_le_of_finset_lem_3 hP w _ _ _ (pow_nonneg aux_sym_7333 g) h_step_12338).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb ?_) (pow_nonneg aux_sym_7333 g)
  calc ∑ a ∈ P.support, ((P.coeff a).natAbs + 1) ≤ ∑ a ∈ P.support, 2 * (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a ha => by
          have := Int.natAbs_pos.mpr (mem_support_iff.mp ha)
          omega
    _ = 2 * ∑ a ∈ P.support, (P.coeff a).natAbs := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 2 ^ g := Nat.mul_le_mul_left 2 h_step_38128.2
    _ = 2 ^ (g + 1) := by ring

private theorem norm_aeval_le_of_mvpoly_lem_2 (hP : AuxNs1230) (w : aux_sym_9762 E) {σ : Type} {s : ℕ}
    (Q : Polynomial (MvPolynomial σ ℤ)) (hQ : AuxNs4315 s Q) (t : σ → E) (ξ : E) {M : ℝ} (hM : 1 ≤ M)
    (ht : ∀ l, w.norm (t l) ≤ M) (hξ : 1 ≤ w.norm ξ) (h0 : Q.eval₂ (aeval t).toRingHom ξ = 0) :
    w.norm (aeval t Q.leadingCoeff) * w.norm ξ ≤ w.bound 2 ^ (s + 2 ^ (s + 1)) * M ^ s := by
  have hb : 1 ≤ w.bound 2 := ((hP E).2.1 w 2 2).1
  have aux_sym_989 : 0 ≤ w.bound 2 := by linarith
  have aux_sym_7333 : 0 ≤ M := by linarith
  have aux_sym_1930 : ∀ x : E, 0 ≤ w.norm x := fun x => ((hP E).1 w x 0).2.2.1
  have hmul : ∀ x y : E, w.norm (x * y) = w.norm x * w.norm y := fun x y => ((hP E).1 w x y).1
  set A : ℝ := w.bound 2 ^ 2 ^ (s + 1) * M ^ s with h_step_53407
  have h_step_37854 : 0 ≤ A := mul_nonneg (pow_nonneg aux_sym_989 _) (pow_nonneg aux_sym_7333 _)
  have hA : ∀ i, w.norm (aeval t (Q.coeff i)) ≤ A := fun i => norm_aeval_le_of_mvpoly_lem_5 hP w (hQ.2 i) t hM ht
  have hR : w.bound 2 ^ (s + 2 ^ (s + 1)) * M ^ s = w.bound 2 ^ s * A := by rw [h_step_53407, pow_add]; ring
  rw [hR]
  by_cases hd : Q.natDegree = 0
  · have hlc : Q.leadingCoeff = Q.coeff 0 := by rw [Polynomial.leadingCoeff, hd]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at h0
    have h_step_51736 : aeval t (Q.coeff 0) = 0 := h0
    rw [hlc, h_step_51736, ((hP E).1 w 0 0).2.2.2.1.mpr rfl, zero_mul]
    exact mul_nonneg (pow_nonneg aux_sym_989 _) h_step_37854
  obtain ⟨D, hD⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [Polynomial.eval₂_eq_sum_range, hD, Finset.sum_range_succ] at h0
  have hlc : Q.leadingCoeff = Q.coeff (D + 1) := by rw [Polynomial.leadingCoeff, hD]
  have h_step_51736 : ∑ i ∈ Finset.range (D + 1), aeval t (Q.coeff i) * ξ ^ i + aeval t (Q.coeff (D + 1)) * ξ ^ (D + 1) = 0 :=
    h0
  have heq : aeval t (Q.coeff (D + 1)) * ξ ^ (D + 1) = -∑ i ∈ Finset.range (D + 1), aeval t (Q.coeff i) * ξ ^ i := by
    linear_combination h_step_51736
  have hsum := norm_sum_le_of_finset_lem_3 hP w (Finset.range (D + 1)) (fun i => aeval t (Q.coeff i) * ξ ^ i) (fun _ => 0)
    (M := A * w.norm ξ ^ D) (mul_nonneg h_step_37854 (pow_nonneg (aux_sym_1930 _) _)) (fun i hi => by
      rw [pow_zero, one_mul, hmul, norm_eq_lem_61 hP w]
      exact mul_le_mul (hA i) (pow_le_pow_right₀ hξ (by have := Finset.mem_range.mp hi; omega))
        (pow_nonneg (aux_sym_1930 _) _) h_step_37854)
  simp only [zero_add, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  have hDs : D + 1 ≤ s := by have := hQ.1; omega
  have key : w.norm (aeval t (Q.coeff (D + 1))) * w.norm ξ * w.norm ξ ^ D ≤ w.bound 2 ^ s * A * w.norm ξ ^ D := by
    calc w.norm (aeval t (Q.coeff (D + 1))) * w.norm ξ * w.norm ξ ^ D
        = w.norm (aeval t (Q.coeff (D + 1)) * ξ ^ (D + 1)) := by rw [hmul, norm_eq_lem_61 hP w, pow_succ]; ring
      _ = w.norm (∑ i ∈ Finset.range (D + 1), aeval t (Q.coeff i) * ξ ^ i) := by rw [heq, norm_eq_lem_40 hP w]
      _ ≤ w.bound 2 ^ (D + 1) * (A * w.norm ξ ^ D) := hsum
      _ ≤ w.bound 2 ^ s * (A * w.norm ξ ^ D) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hDs) (mul_nonneg h_step_37854 (pow_nonneg (aux_sym_1930 _) _))
      _ = w.bound 2 ^ s * A * w.norm ξ ^ D := by ring
  have hpos : 0 < w.norm ξ ^ D := pow_pos (by linarith) D
  rw [hlc]
  exact le_of_mul_le_mul_right key hpos

end Norms

private theorem aeval_eval_of_mvpoly_lem_8 {E σ : Type} [Field E] (P : MvPolynomial (Option σ) ℤ) (t : σ → E) (ξ : E) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval t).toRingHom ξ = aeval (fun o => o.elim ξ t) P := by
  have h : ((Polynomial.eval₂RingHom (aeval t).toRingHom ξ).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) =
      (aeval (fun o : Option σ => o.elim ξ t)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (_ | i) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h P

private theorem of_mvpoly_option_lem_14 {σ : Type} {s : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (h : aux_sym_388 s P) : AuxNs4315 s (optionEquivLeft ℤ σ P) :=
  (aux_lem_31905 σ Empty s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P h

private theorem aux_lem_3156 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, aux_sym_398⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 _ Empty g g' H H).1 h hb, aux_sym_398⟩

private theorem aux_lem_9493 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) (l : τ) :
    aux_sym_9536 2 y (y l) := by
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]
    intro h
    exact absurd (MvPolynomial.X_injective h) (by simp)
  · have hX : ∀ i : Option τ, aux_sym_388 1 (MvPolynomial.X i : MvPolynomial (Option τ) ℤ) :=
      (aux_lem_31905 (Option τ) Empty 1 1 0 0).2.2.1
    have hneg := (aux_lem_31905 (Option τ) Empty 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (hX _)
    rw [sub_eq_add_neg]
    exact (aux_lem_31905 (Option τ) Empty 1 1 (MvPolynomial.X none) _).2.2.2.2.2.1 (hX _) hneg
  · simp

private theorem aeval_ne_zero_of_mvpoly_lem_20 {n : ℕ} (Y : aux_sym_6047 n) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) :
    aeval Y.τ H ≠ 0 := by
  intro h
  apply hH
  have h1 : aeval Y.τ (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 := Y.basis.1.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem aux_le_lem_8188 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : ∀ k b, b + 2 * k ≤ G^[k] b
  | 0, b => by simp
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    have h1 := aux_le_lem_8188 hG k (G b)
    have h2 : b + 2 ≤ G b := (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
    omega

private theorem aux_le_lem_7964 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) ((Nat.le_add_right _ _).trans (aux_le_lem_8188 hG k b))

private theorem aux_eq_zero_lem_1261 {K F : Type} [Field K] [Field F] (z : aux_sym_3292 K F) : z.val 0 = 0 := by
  simp only [aux_sym_3292.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem aux_lem_22690 : auxDef_8537 := by
  intro hP G G' hL hC hV s n Y E _ _ z hns hgen
  have hG := hL.1
  obtain ⟨H, h_step_8519, h_step_53716, h_step_24438, -⟩ := hC s n hns
  set g := G s with hg
  have hG' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi => (aux_le_lem_7964 hG hi s).trans (hL.2 s)
  have hsg : s + 2 ≤ g := aux_le_lem_8188 hG 1 s
  have h_step_2695 : G g ≤ G' s := hG' 2 (by norm_num)
  have h_step_41060 : Y.AuxNs4317 z (G g) := fun f hf => hgen f (aux_lem_3156 h_step_2695 hf)
  obtain ⟨-, -, aux_sym_9871⟩ := hV g n Y E z (by omega) h_step_41060
  set t : Fin n → E := z.val ∘ Y.τ with ht
  have hτ : ∀ l, aux_sym_9536 g Y.τ (Y.τ l) := fun l => aux_lem_3156 (by omega) (aux_lem_9493 Y.τ l)
  have h_step_42719 : aeval t H ≠ 0 := by
    intro h
    exact aeval_ne_zero_of_mvpoly_lem_20 Y h_step_8519 (((aux_sym_9871 (Fin n) Y.τ hτ).1 H).2 h_step_53716 h)
  set b : aux_sym_9762 E → ℝ := fun w : aux_sym_9762 E => w.bound 2 with hb
  set M : aux_sym_9762 E → ℝ := fun w : aux_sym_9762 E => ⨆ i, w.norm ((Fin.cons 1 t : Fin (n + 1) → E) i) with h_step_20107
  have hb1 : ∀ w : aux_sym_9762 E, 1 ≤ b w := fun w => ((hP E).2.1 w 2 2).1
  have hM1 : ∀ w : aux_sym_9762 E, 1 ≤ M w := by
    intro w
    have := le_ciSup (Set.finite_range fun i => w.norm ((Fin.cons 1 t : Fin (n + 1) → E) i)).bddAbove 0
    simpa [norm_eq_lem_51 hP w] using this
  have h_step_14942 : ∀ (w : aux_sym_9762 E) l, w.norm (t l) ≤ M w := by
    intro w l
    have := le_ciSup (Set.finite_range fun i => w.norm ((Fin.cons 1 t : Fin (n + 1) → E) i)).bddAbove l.succ
    simpa using this
  have h_step_789 : ∀ w : aux_sym_9762 E, w.norm (aeval t H) ≤ b w ^ 2 ^ (g + 1) * M w ^ g :=
    fun w => norm_aeval_le_of_mvpoly_lem_5 hP w h_step_53716 t (hM1 w) (h_step_14942 w)
  have h_step_41758 : ∀ w : aux_sym_9762 E, 0 < w.norm (aeval t H) := fun w =>
    lt_of_le_of_ne ((hP E).1 w _ 0).2.2.1 (fun h => h_step_42719 (((hP E).1 w _ 0).2.2.2.1.mp h.symm))
  set k₁ : ℕ := s + 2 ^ (s + 1) + 2 ^ (g + 1) with hk₁
  set k₂ : ℕ := s + g with hk₂
  let c : aux_sym_9762 E → ℝ := fun w : aux_sym_9762 E => k₁ * log (b w) + k₂ * log (M w) - log (w.norm (aeval t H))
  have h_step_37051 : ∀ w : aux_sym_9762 E, 0 ≤ log (b w) := fun w => log_nonneg (hb1 w)
  have h_step_14570 : ∀ w : aux_sym_9762 E, 0 ≤ log (M w) := fun w => log_nonneg (hM1 w)
  have h_step_43635 : ∀ w : aux_sym_9762 E, log (b w ^ k₁ * M w ^ k₂) = k₁ * log (b w) + k₂ * log (M w) := fun w => by
    rw [log_mul (by have := hb1 w; positivity) (by have := hM1 w; positivity), log_pow, log_pow]
  have h_step_6652 : ∀ w : aux_sym_9762 E, w.norm (aeval t H) ≤ b w ^ k₁ * M w ^ k₂ := by
    intro w
    refine (h_step_789 w).trans (mul_le_mul (pow_le_pow_right₀ (hb1 w) le_add_self)
      (pow_le_pow_right₀ (hM1 w) le_add_self) (by have := hM1 w; positivity) (by have := hb1 w; positivity))
  have hc0 : ∀ w : aux_sym_9762 E, 0 ≤ c w := by
    intro w
    have := log_le_log (h_step_41758 w) (h_step_6652 w)
    rw [h_step_43635] at this
    simp only [c]
    linarith
  have h_step_52772 : ∀ (w : aux_sym_9762 E) x, aux_sym_9536 s Y.τ x → log (w.norm (z.val x)) ≤ c w := by
    intro w x hx
    obtain ⟨P, hP0, hPb, hPx⟩ := hx
    have hw' : ∀ i, aux_sym_9536 g Y.τ ((fun o : Option (Fin n) => o.elim x Y.τ) i) := by
      rintro (_ | l)
      · exact aux_lem_3156 (by omega) ⟨P, hP0, hPb, hPx⟩
      · exact hτ l
    have aux_sym_1515 := ((aux_sym_9871 (Option (Fin n)) _ hw').1 P).1
    rw [hPx, aux_eq_zero_lem_1261] at aux_sym_1515
    have h_step_35523 : (fun o : Option (Fin n) => o.elim (z.val x) t) =
        z.val ∘ (fun o : Option (Fin n) => o.elim x Y.τ) := by
      funext o
      cases o <;> rfl
    have h0 : (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval t).toRingHom (z.val x) = 0 := by
      rw [aeval_eval_of_mvpoly_lem_8, h_step_35523, ← aux_sym_1515]
    have hQb := of_mvpoly_option_lem_14 hPb
    have h_step_17208 : optionEquivLeft ℤ (Fin n) P ≠ 0 := fun h =>
      hP0 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
    obtain ⟨c', h_step_14911, h_step_51771⟩ := h_step_24438 _ (Polynomial.leadingCoeff_ne_zero.mpr h_step_17208) (hQb.2 _)
    by_cases hξ : w.norm (z.val x) ≤ 1
    · exact (log_nonpos ((hP E).1 w _ 0).2.2.1 hξ).trans (hc0 w)
    · replace hξ := not_le.mp hξ
      have aux_sym_5102 := norm_aeval_le_of_mvpoly_lem_2 hP w _ hQb t (z.val x) (hM1 w) (h_step_14942 w) hξ.le h0
      have hc' := norm_aeval_le_of_mvpoly_lem_5 hP w h_step_14911 t (hM1 w) (h_step_14942 w)
      have aux_sym_989 : 0 ≤ b w := zero_le_one.trans (hb1 w)
      have aux_sym_7333 : 0 ≤ M w := zero_le_one.trans (hM1 w)
      have h_step_137 : w.norm (aeval t H) * w.norm (z.val x) ≤ b w ^ k₁ * M w ^ k₂ := by
        rw [h_step_51771, map_mul, ((hP E).1 w _ _).1]
        calc _ = (w.norm (aeval t (optionEquivLeft ℤ (Fin n) P).leadingCoeff) * w.norm (z.val x)) *
              w.norm (aeval t c') := by ring
          _ ≤ (b w ^ (s + 2 ^ (s + 1)) * M w ^ s) * (b w ^ 2 ^ (g + 1) * M w ^ g) :=
            mul_le_mul aux_sym_5102 hc' ((hP E).1 w _ 0).2.2.1 (by positivity)
          _ = b w ^ k₁ * M w ^ k₂ := by rw [hk₁, hk₂]; ring
      have aux_sym_5417 := log_le_log (mul_pos (h_step_41758 w) (by linarith)) h_step_137
      rw [log_mul (h_step_41758 w).ne' (by linarith), h_step_43635] at aux_sym_5417
      simp only [c]
      linarith
  have h_step_20854 : (Function.support fun w : aux_sym_9762 E => log (b w)).Finite := by
    by_contra hinf
    have h1 : ∑ᶠ w : aux_sym_9762 E, log (w.bound 2) = 0 := finsum_of_infinite_support hinf
    have h2 := (hP E).2.2.2.1 2
    rw [h1] at h2
    have hd : 0 < finrank ℚ E := Module.finrank_pos
    have hl : 0 < log (((2 : ℕ+) : ℕ) : ℝ) := by simpa using Real.log_pos one_lt_two
    have : (0 : ℝ) < 2 * finrank ℚ E * log (((2 : ℕ+) : ℕ) : ℝ) := by positivity
    linarith
  have h_step_1502 : (Function.support fun w : aux_sym_9762 E => log (M w)).Finite := by
    have hsub : (Function.support fun w : aux_sym_9762 E => log (M w)) ⊆
        ⋃ l : Fin n, {w : aux_sym_9762 E | t l ≠ 0 ∧ w.norm (t l) ≠ 1} := by
      intro w hw
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      apply hw
      have hle : M w ≤ 1 := by
        simp only [h_step_20107]
        apply ciSup_le
        intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · simp [norm_eq_lem_51 hP w]
        · simp only [Fin.cons_succ]
          by_cases h0 : t l = 0
          · rw [h0, ((hP E).1 w 0 0).2.2.2.1.mpr rfl]
            exact zero_le_one
          · exact (by by_contra h1; exact hnot l ⟨h0, h1⟩ : w.norm (t l) = 1).le
      simp [le_antisymm hle (hM1 w)]
    refine (Set.finite_iUnion fun l => ?_).subset hsub
    by_cases h0 : t l = 0
    · simp [h0]
    · exact ((hP E).2.2.1 (t l) h0).1.subset (fun w hw => hw.2)
  have h_step_4022 : (Function.support fun w : aux_sym_9762 E => log (w.norm (aeval t H))).Finite :=
    ((hP E).2.2.1 _ h_step_42719).1.subset (fun w hw h => hw (by simp [h]))
  refine ⟨c, ?_, ?_, fun w => ⟨hc0 w, fun x hx => h_step_52772 w x hx⟩⟩
  · refine ((h_step_20854.union h_step_1502).union h_step_4022).subset ?_
    intro w hw
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
    apply hw
    simp only [c, hnot.1.1, hnot.1.2, hnot.2, mul_zero, add_zero, sub_zero]
  · have h_step_1406 : ∑ᶠ w : aux_sym_9762 E, log (b w) = 2 * finrank ℚ E * log 2 := by
      simpa using (hP E).2.2.2.1 2
    have h_step_13691 : Y.aux_decl_136 z = ∑ᶠ w : aux_sym_9762 E, log (M w) := by
      have hx : (Fin.cons 1 t : Fin (n + 1) → E) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      exact (hP E).2.2.2.2 (Fin (n + 1)) _ hx
    have aux_sym_8602 : 0 ≤ Y.aux_decl_136 z := h_step_13691 ▸ finsum_nonneg h_step_14570
    have hsum : ∑ᶠ w, c w = k₁ * (2 * finrank ℚ E * log 2) + k₂ * Y.aux_decl_136 z := by
      simp only [c]
      rw [finsum_sub_distrib ((h_step_20854.subset (Function.support_mul_subset_right _ _)).union
          (h_step_1502.subset (Function.support_mul_subset_right _ _)) |>.subset (Function.support_add _ _)) h_step_4022,
        finsum_add_distrib (h_step_20854.subset (Function.support_mul_subset_right _ _))
          (h_step_1502.subset (Function.support_mul_subset_right _ _)),
        ← mul_finsum, ← mul_finsum, h_step_1406, ← h_step_13691, ((hP E).2.2.1 _ h_step_42719).2, sub_zero]
    have h_step_46542 : 2 * k₁ ≤ G' s := by
      have hA : s < 2 ^ s := Nat.lt_two_pow_self
      have hB : 2 ^ s ≤ 2 ^ g := Nat.pow_le_pow_right two_pos (by omega)
      have h_step_17156 : 2 ^ (g + 4) = 16 * 2 ^ g := by ring
      have h1 : 2 * k₁ ≤ 2 ^ (g + 4) := by rw [hk₁, h_step_17156]; omega
      have h3 : g + 4 ≤ G^[2] g := aux_le_lem_8188 hG 2 g
      have h4 : 2 ^ (g + 4) ≤ G (g + 4) :=
        ((Nat.pow_le_pow_left (by omega) (g + 4)).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
      have h5 : G (g + 4) ≤ G^[4] s := by
        rw [Function.iterate_succ_apply']
        exact hG.1 h3
      exact h1.trans (h4.trans (h5.trans (hG' 4 (by norm_num))))
    have h_step_30470 : k₂ ≤ G' s := by
      have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : s + g ≤ (g + 2) ^ 2 := by nlinarith
      exact h2.trans (h1.trans ((hG.2 g).trans h_step_2695))
    have h_step_11388 : log 2 ≤ 1 := (log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have hd : (0 : ℝ) ≤ finrank ℚ E := by positivity
    have e1 : (k₁ : ℝ) * (2 * finrank ℚ E * log 2) ≤ G' s * finrank ℚ E := by
      calc (k₁ : ℝ) * (2 * finrank ℚ E * log 2) ≤ k₁ * (2 * finrank ℚ E * 1) := by gcongr
        _ = ((2 * k₁ : ℕ) : ℝ) * finrank ℚ E := by push_cast; ring
        _ ≤ G' s * finrank ℚ E := by gcongr
    have e2 : (k₂ : ℝ) * Y.aux_decl_136 z ≤ G' s * Y.aux_decl_136 z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_30470) aux_sym_8602
    rw [hsum]
    linarith

end aux_sym_5167.aux_sym_7962.Cone
