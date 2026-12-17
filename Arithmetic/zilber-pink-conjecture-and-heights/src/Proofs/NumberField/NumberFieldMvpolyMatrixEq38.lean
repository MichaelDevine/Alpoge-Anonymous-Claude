import Proofs.NumberField.NumberFieldMvpolyMatrix123
import Proofs.MvPolynomial.MvpolyPolyIdealLe10
import Proofs.NumberField.NumberFieldPlaceValuationNeZero2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z.AuxNs2503
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H Matrix MvPolynomial
open aux_sym_9078.aux_sym_3096 (aux_sym_4958 Indep)
open aux_sym_2832.aux_sym_7288 (finrankLogDef_3)
open Module (finrank)
open Height (logHeight logHeight₁)

theorem aux_sym_10903 {ι F : Type} [Fintype ι] [CommRing F] (x u : ι → F) (j : ι) :
    ∑ l, u l * aeval x (pderiv l (X j : MvPolynomial ι ℤ)) = u j := by
  rw [Finset.sum_eq_single j (fun l _ n => by rw [pderiv_X_of_ne n.symm, map_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
theorem aux_decl_49 {τ ι F : Type} [Fintype τ] [Fintype ι] [CommRing F] (f : τ → ι) (x v : ι → F) (P : MvPolynomial τ ℤ) :
    ∑ l, v l * aeval x (pderiv l (rename f P)) = ∑ o, v (f o) * aeval (x ∘ f) (pderiv o P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [rename_C, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add P Q h k => simp only [map_add, mul_add, Finset.sum_add_distrib, h, k]
  | mul_X P o h =>
    simp only [map_mul, rename_X, pderiv_mul, map_add, mul_add, Finset.sum_add_distrib, aeval_X, ← mul_assoc, ← Finset.sum_mul, h,
      aeval_rename, aux_sym_10903, Function.comp_apply]
theorem aux_sym_9758 {σ τ : Type} {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : aux_sym_4958 f D B) (e : σ → τ) : aux_sym_4958 (rename e f) D B := fun t ρ r u => by
  rw [aeval_rename]; exact h _ ρ r fun i => u _
theorem aux_le_lem_5141 (k x : ℕ) : aux_sym_3620.aux_sym_8248 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    show 2 ^ aux_sym_3620.aux_sym_8248 k x ≤ _
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, pow_add]
    have h1 : 2 ^ aux_sym_3620.aux_sym_8248 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem aux_le_lem_7395 {k b : ℕ} (h : k ≤ b) : aux_sym_3620.aux_sym_8248 k b ≤ A 1 b :=
  (aux_le_lem_5141 _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 b by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem aux_sym_373 {S φ T H D l a s m c b Z G E : ℝ} (g : S ≤ a * φ + (a * s + m) * D) (q : φ ≤ T / Z + D * (G * (l + D)))
    (t : T ≤ H + c * (b * (H + D))) (n1 : a * (1 + c * b) ≤ Z) (aux_sym_6544 : 1 + a * G + a * s + m ≤ E) (aux_sym_8455 : 0 < Z) (a0 : 0 ≤ a) (H0 : 0 ≤ H)
    (D1 : 1 ≤ D) (aux_sym_7933 : 0 ≤ l) (s0 : 0 ≤ a * s + m) : S ≤ H + E * D * (l + D) := by
  have h1 : a * (T / Z) ≤ H + D := by
    rw [← mul_div_assoc, div_le_iff₀ aux_sym_8455]
    have := mul_le_mul_of_nonneg_left t a0
    have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ H + D by linarith)
    have := mul_nonneg a0 (zero_le_one.trans D1)
    linarith
  generalize T / Z = u at h1 q
  have h2 := mul_le_mul_of_nonneg_left q a0
  have h3 : D ≤ D * (l + D) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 s0
  have h5 := mul_le_mul_of_nonneg_right aux_sym_6544 ((zero_le_one.trans D1).trans h3)
  linarith
theorem aux_le_lem_5604 {a c b : ℕ} (h : a ≤ b) (k : c ≤ b) : a * (1 + c * b) ≤ A 1 b :=
  aux_sym_1134 ((Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul_right _ k) 1)).trans (by nlinarith [Nat.zero_le (b ^ 2)]))
theorem aux_le_lem_10454 {a g s m b : ℕ} (h : a ≤ b) (k : g ≤ b) (l : s ≤ b) (n : m ≤ b) : 1 + a * g + a * s + m ≤ A 1 b :=
  aux_sym_1134 (by nlinarith [Nat.zero_le (b ^ 2), Nat.zero_le (b ^ 3), Nat.mul_le_mul h k, Nat.mul_le_mul h l])

theorem aux_sym_7911 : auxDef_2007 := by
  intro aux_sym_9137 ht k _ s R a m ν β _ _ κ _ w y d Q X e aux_sym_7269 sz hQ ind aux_sym_2679 loc
  classical
  let x : (Fin s ⊕ Fin 0) ⊕ ν → k := Sum.elim (Sum.elim w Fin.elim0) y
  let V : Fin s ⊕ Fin 0 → (Fin s ⊕ Fin 0) ⊕ ν → k := fun c => Sum.elim (fun t => if c = t then 1 else 0) (Sum.elim d Fin.elim0 c)
  let f : ν → Option (Fin s) → (Fin s ⊕ Fin 0) ⊕ ν := fun q o => o.elim (.inr q) fun c => .inl (.inl c)
  have aux_sym_5086 : ∀ q, x ∘ f q = fun o : Option _ => o.elim (y q) w := fun q => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A', B, A1, aux_sym_10729, g⟩ := aux_sym_2832.aux_sym_7288.K.aux_sym_7617 x V (fun _ _ => rfl) d 1 (fun i j => by simp [V, Matrix.one_apply]) X e a m
    (aux_sym_8494 := fun _ => False) (t := 0)
    (fun T hT => by rw [Finset.eq_empty_of_forall_notMem fun v aux_sym_6589 => (hT v aux_sym_6589).elim fun _ c => c.1]; simp) aux_sym_2679 fun v t t0 aux_sym_6589 =>
      (loc v t t0 aux_sym_6589).imp fun I h => ⟨fun _ => false, h.1, fun _ c => (Bool.false_ne_true c).elim, h.2⟩
  have l1 := aux_le_lem_2368 1 R
  have aux_sym_1247 := aux_le_lem_2368 2 R
  have aux_sym_2187 := aux_le_lem_2368 3 R
  have aux_sym_8675 : 65536 ≤ R := aux_sym_7269
  have aux_sym_8244 : aux_sym_3620.aux_sym_8248 20 (A 2 R) ≤ A 3 R := (aux_le_lem_7395 (by omega)).trans_eq (aux_eq_lem_3028 2 R).symm
  have i0 : Indep (x ∘ .inl) (aux_sym_3620.aux_sym_8248 20 (A 2 R)) := fun P p z => rename_injective (Sum.elim id Fin.elim0 : Fin s ⊕ Fin 0 → Fin s)
    (by rintro (c | c) (c' | c') h; exacts [congrArg _ h, c'.elim0, c.elim0, c.elim0])
    ((aux_lem_27666 ind (aux_sym_8244.trans (aux_le_lem_6523 (by omega) R)) _ (aux_sym_9758 p _) (by
      rwa [aeval_rename, show w ∘ Sum.elim id Fin.elim0 = x ∘ .inl from funext (Sum.rec (fun _ => rfl) fun c => c.elim0)])).trans
        (map_zero _).symm)
  have aux_sym_5630 : aux_sym_2832.aux_sym_7288.K.auxDef_7023 (fun j => rename (f j) (Q j)) x V := by
    refine ⟨fun j => by rw [aeval_rename, aux_sym_5086]; exact (hQ j).2.1, ?_, fun _ _ => rfl, ?_⟩
    · rw [show (of fun i j => aeval x (pderiv (.inr j) (rename (f i) (Q i)))) =
        diagonal fun j => aeval (fun o : Option _ => o.elim (y j) w) (pderiv none (Q j)) from Matrix.ext fun i j => by
          have := aux_decl_49 (f i) x (fun l => if l = .inr j then 1 else 0) (Q i)
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, aux_sym_5086] at this
          rw [of_apply, this, Fintype.sum_option]
          simp [f, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => (hQ j).2.2.1
    · rintro (c | c) j
      · rw [aux_decl_49, aux_sym_5086, Fintype.sum_option]
        simpa [V, f] using (hQ j).2.2.2 c
      · exact c.elim0
  have q := aux_sym_9137 _ _ _ (A 2 R) (aux_lem_12693 aux_sym_7269 aux_sym_1247) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (fun j => aux_sym_9758 (of_mvpoly_lem_247 (hQ j).1 aux_sym_1247) _) k x V aux_sym_5630 i0 A' B A1 aux_sym_10729
  have hy := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => ht k s R w (y j) aux_sym_7269 (by omega) ⟨Q j, (hQ j).1, (hQ j).2.1, (hQ j).2.2.1⟩
  rw [Finset.card_univ, nsmul_eq_mul] at hy
  have n1 : a * (1 + Fintype.card ν * A 1 R) ≤ A 2 R := (aux_le_lem_5604 (by omega) (by omega)).trans_eq (aux_eq_lem_3028 1 R).symm
  have aux_sym_6544 : 1 + a * aux_sym_3620.aux_sym_8248 20 (A 2 R) + a * s + m ≤ A 4 R := (aux_le_lem_10454 (by omega) aux_sym_8244 (by omega) (by omega)).trans_eq (aux_eq_lem_3028 3 R).symm
  refine aux_sym_373 (a := a) (s := s) (m := m) (c := Fintype.card ν) (b := A 1 R) (by simpa using g) q ?_ (by exact_mod_cast n1)
    (by exact_mod_cast aux_sym_6544) (Nat.cast_pos.2 (by omega)) a.cast_nonneg (Finset.sum_nonneg fun c _ => by
      rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _) (Nat.one_le_cast.2 Module.finrank_pos)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)) (by positivity)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero]
  exact add_le_add le_rfl hy

end aux_sym_4729.Z.AuxNs2503
