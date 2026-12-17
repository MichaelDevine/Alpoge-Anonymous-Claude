import Proofs.IntermediateField.IntermediateFieldMvpolySubgroup2
import Proofs.MvPolynomial.MvpolyIdealRingHom38
import Proofs.MvPolynomial.MvpolyPolyIdeal46
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.MvPolynomial.MvpolyPolyAlgHom35

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6415.AuxNs2754
open aux_sym_6671 MvPolynomial AuxNs6332 aux_sym_4729.aux_sym_6412 aux_sym_4729.K AuxNs4961
variable {σ τ : Type} [Fintype σ] [Fintype τ] {N : ℕ}

theorem aux_lem_18279 (b : aux_sym_6058 N) (c : Fintype.card τ ≤ N) (c' : Fintype.card σ ≤ N) {P : σ → MvPolynomial τ ℂ} (p : ∀ i, AuxNs30 N (P i))
    {H : MvPolynomial σ ℂ} (h : AuxNs30 N H) : ∃ Q, AuxNs30 (A 1 N) Q ∧ ∀ x, eval x Q = eval (AuxNs283 P x) H := by
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := (AuxNs366.aux_sym_5331 ℂ _ _ N b ((Q.H.aux_sym_4790 _).trans_le c) ((Q.H.aux_sym_4790 _).trans_le c')).2.2.2.2.1 _ _ _ (AuxNs6148.AuxNs2388.complex_of_mvpoly_lem_5 p)
    (AuxNs6148.AuxNs2388.complex_of_mvpoly_lem_5 (a := fun _ : Unit => H) fun _ => h) ((), ())
  exact ⟨rename (Prod.fst : τ × Unit → τ) Q, AuxNs924.of_mvpoly_lem_49 (fun _ _ e => Prod.ext e rfl) aux_sym_1323, fun x =>
    (eval_rename (Prod.fst : τ × Unit → τ) x Q).trans (aux_sym_1492 x).symm⟩
theorem aux_sym_4684 (p v : σ → ℂ) (g : MvPolynomial σ ℂ) : HasDerivAt (fun t : ℂ => eval (p + t • v) g) (∑ i, eval p (pderiv i g) * v i) 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add f g a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X f j a =>
    convert a.fun_mul (((hasDerivAt_id' (0 : ℂ)).mul_const (v j)).const_add (p j)) using 1
    · simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, zero_smul, add_zero, zero_mul,
      one_mul, Finset.sum_mul]
    rw [add_comm, Finset.sum_eq_single j (f := fun i => eval p f * eval p (pderiv i (X j)) * v i) (fun i _ n => by simp [pderiv_X_of_ne n.symm])
      (by simp), pderiv_X_self, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by ring)

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem aux_sym_6920 : auxDef_1129 := by
  rintro B ι κ _ _ Y Z Θ b aux_sym_8675 c d aux_sym_1850 _ ⟨y₀, u₀, s₀, s0, rfl⟩
  classical
  have c' : Fintype.card (κ ⊕ ι) ≤ b := Fintype.card_sum.trans_le (by omega)
  have I := by
    have : aux_sym_2733 (aux_sym_4813 aux_sym_8675) (Fintype.card κ) 0 := ⟨le_add_self.trans c⟩
    have : aux_sym_2733 (aux_sym_4813 aux_sym_8675) (Fintype.card ι) 0 := ⟨le_self_add.trans c⟩
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 aux_sym_8675) d).comp
    exact ((AuxNs366.aux_sym_407 Unit (κ ⊕ ι) (A 1 b) (fun p => ∃ z : ι → ℂ, complexDef_366 Y Θ Z (fun k => p.2 (.inl k), z) ∧ ∑ i, p.2 (.inr i) * z i = 0) () (aux_sym_7269 aux_sym_8675)
      (Nat.zero_le _) (aux_sym_151 c') (aux_lem_3209 aux_sym_8675)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  rw [aux_eq_lem_6854] at I
  generalize hT : {x : κ ⊕ ι → ℂ | _} = T at I
  have aux_sym_4469 : ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → ∀ w : ι → ℂ, ∑ i, w i * Z y i = 0 → Sum.elim (s • Θ y) w ∈ T := fun y u s z w e =>
    hT.le ⟨Z y, ⟨y, u, s, 1, z, one_ne_zero, Prod.ext rfl (one_smul _ _).symm⟩, e⟩
  obtain ⟨-, t, e, P, p1, p2, aux_sym_838⟩ := aux_sym_1850 y₀ u₀
  have m₀ := aux_sym_4469 y₀ u₀ s₀ s0 0 (by simp)
  obtain ⟨g, ⟨g1, g2⟩, aux_sym_8244⟩ : ∃ g ∈ {f ∈ vanishingIdeal ℂ T | AuxNs30 (A (9 + 1) b) f}, eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) g) ≠ 0 := by
    by_contra! k
    have f : rename .inl (P t) * ∑ i, rename .inl (P i) * X (.inr i) ∈ vanishingIdeal ℂ T := by
      rw [← hT]
      rintro x ⟨_, ⟨y, u, s, s', -, s1, q⟩, w⟩
      obtain ⟨aux_sym_1323, rfl⟩ := Prod.mk.inj q
      have r : ∀ i, eval x (rename .inl (P i)) = s ^ e * eval (Θ y) (P i) := fun i =>
        (eval_rename _ _ _).trans ((congrArg (eval · _) aux_sym_1323).trans (aux_sym_2832.aux_lem_5346 (p1 i) s _))
      change eval x _ = 0
      simp only [map_mul, map_sum, r, eval_X]
      by_cases z : eval (Θ y) (P t) = 0
      · rw [z, mul_zero, zero_mul]
      refine mul_eq_zero_of_right _ (mul_left_cancel₀ (mul_ne_zero s1 ((aux_sym_838 y u).2 z)) ?_)
      rw [mul_zero, Finset.mul_sum, ← mul_zero (s ^ e * eval (Θ y) (P t)), ← w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.smul_apply, smul_eq_mul]; linear_combination -(s' * s ^ e * x (.inr i)) * (aux_sym_838 y u).1 i
    rw [I] at f
    have := (Submodule.span_induction (p := fun f _ => eval (Sum.elim (s₀ • Θ y₀) 0) f = 0 ∧
      eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) f) = 0) (fun f m => ⟨m.1 _ m₀, k f m⟩) (by simp)
      (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) f).2
    have r : eval (Sum.elim (s₀ • Θ y₀) (0 : ι → ℂ)) (rename .inl (P t)) ≠ 0 :=
      ((eval_rename Sum.inl (Sum.elim (s₀ • Θ y₀) 0) _).trans (aux_sym_2832.aux_lem_5346 (p1 t) s₀ _)).trans_ne (mul_ne_zero (pow_ne_zero _ s0) p2)
    simp [Pi.single_apply, apply_ite, r] at this
  have aux_sym_8407 := aux_sym_7269 (j := 11) aux_sym_8675
  choose Q aux_sym_1323 aux_sym_1492 using fun i => aux_lem_18279 aux_sym_8407 (aux_sym_151 (le_add_self.trans c)) (aux_sym_151 c') (P := Sum.elim X 0) (H := pderiv (.inr i) g)
    (Sum.rec (AuxNs924.aux_sym_10128 (aux_sym_2745 aux_sym_8675 (by decide))) fun _ => ⟨Nat.zero_le _, fun _ => AuxNs924.aux_sym_738 (aux_sym_2745 aux_sym_8675 (by decide))⟩)
    (of_mvpoly_lem_194 (aux_sym_4970.aux_lem_17191 g2 (aux_sym_2745 aux_sym_8675 (by decide)) _) ((AuxNs924.aux_le_lem_5047 (aux_sym_7269 aux_sym_8675)).trans aux_eq_lem_6854.le))
  have aux_sym_4257 : ∀ x i, AuxNs283 Q x i = eval (Sum.elim x 0) (pderiv (.inr i) g) := fun x i =>
    (aux_sym_1492 i x).trans (congrArg (eval · _) (funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
  refine ⟨Q, fun i => of_mvpoly_lem_194 (aux_sym_1323 i) (aux_eq_lem_6854.le.trans (aux_le_lem_8047 (by decide))), fun z => aux_sym_8244 ((aux_sym_4257 _ t).symm.trans (congrFun z t)), fun y u s z => ?_⟩
  obtain ⟨-, t', _, _, -, o, o'⟩ := aux_sym_1850 y u
  have n := (o' y u).2 o
  refine ⟨AuxNs283 Q (s • Θ y) t' / Z y t', funext fun i => ?_⟩
  have := (aux_sym_4684 (Sum.elim (s • Θ y) 0) (Sum.elim 0 (Pi.single i (Z y t') - Pi.single t' (Z y i))) g).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun a => Eq.trans
      (congrArg (eval · g) (funext (Sum.rec (fun _ => by simp) fun _ => by simp)))
      (g1 _ (aux_sym_4469 y u s z (a • (Pi.single i (Z y t') - Pi.single t' (Z y i))) (by simp [mul_sub, sub_mul, Pi.single_apply]; ring)))))
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, aux_sym_4257, aux_sym_4257]
  simpa [mul_sub, Pi.single_apply, sub_eq_zero] using this
end aux_sym_4729.AuxNs6415.AuxNs2754
