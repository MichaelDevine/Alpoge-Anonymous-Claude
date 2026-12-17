import Proofs.Derivation.DerivationMvpolyPolyDefs4
import Proofs.IntermediateField.IntermediateFieldFinrankRingHom6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.aux_sym_5800
open Matrix aux_sym_6671.H aux_sym_6671.N aux_sym_6671.N.AuxNs2693
open aux_sym_9078.aux_sym_3096 (aux_sym_5800)
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : aux_sym_6662 A N)

def aux_sym_6436 : List (Fin N) → A →ₗ[ℂ] ℂ
  | [] => R.ev.toLinearMap
  | a :: w => aux_sym_6436 w ∘ₗ (R.d a : A →ₗ[ℂ] A)
theorem aux_sym_2515 : ∀ w f, R.aux_sym_3864 w f = aux_sym_6436 R w f
  | [], _ => rfl
  | _ :: w, _ => aux_sym_2515 w _
theorem aux_lem_29262 (a : Fin N) (w : List (Fin N)) (f g : A) :
    R.aux_sym_3864 (a :: w) (f * g) = R.aux_sym_3864 w (f * R.d a g) + R.aux_sym_3864 w (R.d a f * g) := by
  rw [aux_sym_6662.aux_sym_3864, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, aux_sym_2515, map_add, aux_sym_2515, aux_sym_2515]
variable {R}
theorem aux_lem_4758 {M : ℕ} {f : A} (h : R.Flat M f) (g : A) : R.Flat M (f * g) := fun w l => by
  replace h : R.Flat w.length f := fun v k => h v (k.trans l)
  clear l
  induction w generalizing f g with
  | nil => exact (map_mul R.ev f g).trans (mul_eq_zero_of_left (h [] le_rfl) _)
  | cons a w ih => rw [aux_lem_29262, ih _ fun v k => h v (k.trans (Nat.le_succ _)), ih _ fun v k => h (a :: v) (Nat.succ_le_succ k),
      add_zero]

variable (R) in
def aux_sym_733 (K : AuxStruct297) (M D : ℕ) (f : A) : Prop := ∀ w : List (Fin N), w.length ≤ M → aux_sym_2788 K D (R.aux_sym_3864 w f)
variable {K : AuxStruct297} {M M' D D' E a b : ℕ} {f g : A}
theorem aux_sym_733.lo (h : aux_sym_733 R K M D f) (l : M' ≤ M) : aux_sym_733 R K M' D f := fun w k => h w (k.trans l)
theorem aux_sym_733.aux_sym_1508 (h : aux_sym_733 R K (M + 1) D f) (i : Fin N) : aux_sym_733 R K M D (R.d i f) := fun w k => h (i :: w) (Nat.succ_le_succ k)
theorem aux_sym_733.up (h : aux_sym_733 R K M D f) (d : D ∣ D') (p : 0 < D') : aux_sym_733 R K M D' f := fun w k => (h w k).up d p
theorem aux_sym_733.le (h : aux_sym_733 R K M (E ^ a) f) (p : 0 < E) (l : a ≤ b) : aux_sym_733 R K M (E ^ b) f := fun w k => (h w k).le p l
theorem derivation_alg_hom_lem_3 {c : ℂ} (h : aux_sym_2788 K D c) : aux_sym_733 R K M D (algebraMap ℂ A c)
  | [], _ => by rw [aux_sym_6662.aux_sym_3864, R.ev.commutes]; exact h
  | i :: w, _ => by rw [aux_sym_6662.aux_sym_3864, Derivation.map_algebraMap, aux_sym_2515, map_zero]; exact aux_lem_20205
theorem aux_lem_27141 : aux_sym_733 R K M (E ^ 0) (1 : A) := by
  rw [← map_one (algebraMap ℂ A)]; exact derivation_alg_hom_lem_3 (aux_lem_2008 one_pos)
theorem of_list_lem_50 (w : List (Fin N)) : ∀ {f g : A}, aux_sym_733 R K w.length D f → aux_sym_733 R K w.length D' g →
    aux_sym_2788 K (D * D' * 2 ^ w.length) (R.aux_sym_3864 w (f * g)) := by
  induction w with
  | nil =>
      intro f g h h'
      rw [List.length_nil, pow_zero, mul_one, aux_sym_6662.aux_sym_3864, map_mul]; exact (h [] le_rfl).mul (h' [] le_rfl)
  | cons i w ih =>
      intro f g h h'
      rw [aux_lem_29262, List.length_cons, pow_succ, ← mul_assoc]
      exact (ih (h.lo (Nat.le_succ _)) (h'.aux_sym_1508 i)).add (ih (h.aux_sym_1508 i) (h'.lo (Nat.le_succ _))) le_rfl
theorem sum_mem_of_finset_lem_31 {ι : Type} {s : Finset ι} {F : ι → A} (h : ∀ i ∈ s, aux_sym_733 R K M (E ^ a) (F i)) (c : s.card ≤ E) :
    aux_sym_733 R K M (E ^ (a + 1)) (∑ i ∈ s, F i) := fun w k => by
  rw [aux_sym_2515, map_sum]
  exact sum_mem_of_complex_finset_lem_18 (fun i m => by rw [← aux_sym_2515]; exact h i m w k) c
theorem of_alg_hom_complex_lem_15 {ψ : A →ₐ[ℂ] A} {T : aux_sym_5046 N ℂ} (s : R.Sub ψ T) (t : ∀ i j, aux_sym_2788 K E (T i j)) (n : N ≤ E) (w : List (Fin N)) :
    ∀ {f : A}, aux_sym_733 R K w.length E f → aux_sym_2788 K (E ^ (2 * w.length + 1)) (R.aux_sym_3864 w (ψ f)) := by
  induction w with
  | nil =>
      intro f h
      rw [List.length_nil, mul_zero, zero_add, pow_one, aux_sym_6662.aux_sym_3864, (s _).1]; exact h [] le_rfl
  | cons i w ih =>
      intro f h
      rw [aux_sym_6662.aux_sym_3864, (s _).2, aux_sym_2515, map_sum, show E ^ (2 * (i :: w).length + 1) = E * E ^ (2 * w.length + 1) * E by
        rw [List.length_cons]; ring]
      exact sum_mem_of_complex_finset_lem_18 (fun j _ => by rw [_root_.map_smul, ← aux_sym_2515]; exact (t j i).mul (ih (h.aux_sym_1508 j))) (by simpa using n)

section
variable (p : 0 < E) (d : 2 ^ M ∣ E)
include p d
theorem aux_lem_32942 (h : aux_sym_733 R K M (E ^ a) f) (h' : aux_sym_733 R K M (E ^ b) g) : aux_sym_733 R K M (E ^ (a + b + 1)) (f * g) := fun w k =>
  (of_list_lem_50 w (h.lo k) (h'.lo k)).up (by
    rw [pow_succ, pow_add]; exact mul_dvd_mul_left _ ((pow_dvd_pow 2 k).trans d)) (pow_pos p _)
theorem prod_mem_of_finset_lem_28 {ι : Type} (s : Finset ι) {F : ι → A} (h : ∀ i, aux_sym_733 R K M (E ^ a) (F i)) :
    aux_sym_733 R K M (E ^ ((a + 1) * s.card)) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_lem_27141
  | cons i s m ih => rw [Finset.prod_cons, Finset.card_cons, mul_comm (F i)]; exact aux_lem_32942 p d ih (h i)
theorem aux_lem_1507 (h : aux_sym_733 R K M (E ^ a) f) (k : ℕ) : aux_sym_733 R K M (E ^ ((a + 1) * k)) (f ^ k) := by
  simpa using prod_mem_of_finset_lem_28 p d (Finset.range k) fun _ => h
theorem det_of_matrix_lem_11 {n : ℕ} {X : Matrix (Fin n) (Fin n) A} (c : n.factorial ≤ E) (h : ∀ i j, aux_sym_733 R K M (E ^ a) (X i j)) :
    aux_sym_733 R K M (E ^ ((a + 1) * n + 1)) X.det := by
  rw [det_apply]
  refine sum_mem_of_finset_lem_31 (fun σ _ w k => ?_) (by simpa [Fintype.card_perm] using c)
  have := prod_mem_of_finset_lem_28 p d Finset.univ (fun i => h (σ i) i) w k
  rw [Finset.card_univ, Fintype.card_fin] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul, aux_sym_2515, map_neg, ← aux_sym_2515]
    exact this.aux_sym_191
end

theorem aux_lem_31702 : auxDef_2568 := fun K N k => by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun W => ((2 * N + 1 + 1) * k + (2 * W + 1) + 1 + 1) * (N + 1) + 1 := ⟨_, rfl⟩
  have pa : aux_sym_5800 a := by
    rw [ha]
    repeat' first | exact .aux_decl_6 | exact .const _ | apply aux_sym_5800.add | apply aux_sym_5800.mul
  obtain ⟨c, hc⟩ : aux_sym_5800 fun W => (2 * W + (W + (N + 1).factorial)) * (1 + (a W + (a W + 1) * (k - 1) + 1) + 1) := by
    repeat' first | exact pa | exact .aux_decl_6 | exact .const _ | apply aux_sym_5800.add | apply aux_sym_5800.mul
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H s h => ?_⟩
  obtain ⟨D, aux_sym_1531, D1, hD⟩ := le_of_complex_lem_76 h
  obtain ⟨E, p, e1, d, e2, aux_sym_7858⟩ : ∃ E, 0 < E ∧ D ∣ E ^ 1 ∧ 2 ^ (M + 1) ∣ E ∧ (N + 1).factorial ≤ E ∧
      E ≤ 2 ^ (2 * (M + H + 2) + (M + H + 2 + (N + 1).factorial)) :=
    ⟨D * (2 ^ (M + 1) * (N + 1).factorial), by positivity, by rw [pow_one]; exact dvd_mul_right _ _,
      (dvd_mul_right _ _).mul_left _, (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ aux_sym_1531), by
      rw [pow_add 2 (2 * _), pow_add 2 (M + H + 2)]
      exact Nat.mul_le_mul (D1.trans (Nat.pow_le_pow_right two_pos (by omega)))
        (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) Nat.lt_two_pow_self.le)⟩
  replace hD := fun a m => (hD a m).up e1 (pow_pos p 1)
  have d' := (pow_dvd_pow 2 M.le_succ).trans d
  have f1 : ∀ i, aux_sym_733 R K (M + 1) (E ^ 1) (φ i) := fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩)
  have t1 := fun g i j => hD (T g i j) (.inr (.inr ⟨g, i, j, rfl⟩))
  have aux_sym_9735 : ∀ F : Fin (N + 1) → A, (∀ i, aux_sym_733 R K (M + 1) (E ^ ((2 * N + 1 + 1) * k + (2 * (M + H + 2) + 1) + 1)) (F i)) →
      aux_sym_733 R K M (E ^ a (M + H + 2)) (R.aux_sym_9735 F).det := fun F h => by
    rw [ha]
    refine det_of_matrix_lem_11 p d' e2 fun i j => ?_
    cases j using Fin.cases
    exacts [(h i).lo M.le_succ, (h i).aux_sym_1508 _]
  refine of_complex_lem_472 (pow_pos p _) ((Nat.pow_le_pow_left aux_sym_7858 _).trans ((pow_mul _ _ _).symm.trans_le
    (Nat.pow_le_pow_right two_pos (hc _ (by omega))))) ?_
  rintro _ (⟨i, w, l, rfl⟩ | ⟨⟨g, I, i, j⟩, w, l, rfl⟩)
  · exact (f1 i w (l.trans M.le_succ)).le p (by omega)
  beta_reduce
  rw [Algebra.smul_def]
  refine aux_lem_32942 p d' (derivation_alg_hom_lem_3 (hD z (.inr (.inl rfl)))) (aux_lem_32942 p d' (aux_sym_9735 _ fun i' => ?_)
    (aux_lem_1507 p d' (aux_sym_9735 _ fun i => (f1 _).le p (by omega)) _)) w l
  rw [Function.update_apply]
  split_ifs
  · rw [Algebra.smul_def, map_pow, RingHom.map_det]
    exact aux_lem_32942 p d (aux_lem_1507 p d (det_of_matrix_lem_11 p d ((Nat.factorial_le N.le_succ).trans e2) fun i j => derivation_alg_hom_lem_3 (t1 g i j)) k)
      fun w l => (of_alg_hom_complex_lem_15 (s g) (fun i j => by simpa only [pow_one] using t1 g i j) (N.le_succ.trans ((Nat.self_le_factorial _).trans e2)) w
        (by simpa only [pow_one] using (f1 j).lo l)).le p (by omega)
  · exact (f1 _).le p (by omega)

end aux_sym_6671.aux_sym_7103.aux_sym_5800
