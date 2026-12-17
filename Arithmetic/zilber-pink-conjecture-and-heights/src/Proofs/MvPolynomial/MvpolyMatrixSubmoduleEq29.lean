import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.Matrix.MatrixSubmoduleLinearMapEq58

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs6568
open aux_sym_6671 Matrix aux_sym_6671.LT aux_sym_6671.LT.A aux_sym_6671.L Complex Submodule aux_sym_6671.AuxNs6498.AuxNs6648 aux_sym_6671.aux_sym_3000.MatrixSubmoduleNs17
variable {F G : Sc} {R : ℕ} {D : AuxStruct54} {c : aux_sym_3583 D.n ℝ} {𝔱 U : aux_sym_5898 D.n}
open MvPolynomial (C X eval eval_X eval_C)

theorem aux_eq_lem_8823 {n : ℕ} {ι : Type} (e : Module.Basis ι ℂ (aux_sym_3583 n ℂ)) {M N : aux_sym_5046 n ℂ} (h : ∀ i, M *ᵥ e i = N *ᵥ e i) : M = N :=
  toLin'.injective (e.ext fun i => by rw [toLin'_apply, toLin'_apply, h i])

def row {n : ℕ} (p : Fin n) (y : aux_sym_3583 n ℂ) (w : Fin n × Fin n) : ℂ := if w.1 = p then y w.2 else 0
def aux_decl_68 {n : ℕ} (x : Fin n × Fin n → ℂ) : aux_sym_5046 n ℂ := of fun u v => x (u, v)
theorem aux_eq_lem_12431 {n : ℕ} (p : Fin n) (y : aux_sym_3583 n ℂ) (x : Fin n × Fin n → ℂ) : row p y ⬝ᵥ x = (aux_decl_68 x *ᵥ y) p := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single p (fun u _ d => by simp [row, d]) (by simp)]
  simp [row, aux_decl_68, mulVec, dotProduct, mul_comm]

theorem aux_sym_165 (g : AuxStruct114 F) (b : aux_sym_6058 R) (n : D.n ≤ R) (ρ : AuxNs64.aux_sym_9152 D 𝔱) (s : ∀ i, aux_sym_8288 R (ρ.e i)) : ∃ (ω : aux_sym_5046 D.n ℤ) (a : Fin ρ.r → ℂ),
    aux_sym_10453 (F^[3] R) ω ∧ Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ ρ.e i = a i.1 • ρ.e i := by
  classical
  choose q hq using fun σ => Function.ne_iff.1 (ρ.e.ne_zero (σ, 1))
  replace hq : ∀ σ, ρ.e (σ, 1) (q σ) ≠ 0 := hq
  have aux_sym_1009 : ρ.r ≤ R := by
    have := Module.finrank_eq_card_basis ρ.e
    rw [Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    omega
  have sq : ∀ {m}, m ≤ R → m * m ≤ F (F R) := fun h => (sq _).symm.trans_le
    ((AuxNs924.aux_sym_32 (h.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)).trans ((aux_le_lem_6280 (k := 1) g b).trans (aux_sym_4613 g _)))
  let l : (Fin ρ.r × Fin 3) × Fin D.n → Fin D.n × Fin D.n → ℂ := fun i =>
    row i.2 (ρ.e (i.1.1, 1) (q i.1.1) • ρ.e i.1) - row (q i.1.1) (ρ.e i.1 i.2 • ρ.e (i.1.1, 1))
  let a : (Fin D.n × Fin D.n → ℂ) → Fin ρ.r → ℂ := fun x σ => (aux_decl_68 x *ᵥ ρ.e (σ, 1)) (q σ) / ρ.e (σ, 1) (q σ)
  have hl : ∀ x, (∀ k ∈ Set.range l, k ⬝ᵥ x = 0) ↔ ∀ i, aux_decl_68 x *ᵥ ρ.e i = a x i.1 • ρ.e i := fun x => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun i => Iff.trans (forall_congr' fun p => ?_) funext_iff.symm
    simp only [l, a, sub_dotProduct, aux_eq_lem_12431, mulVec_smul, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
    rw [div_mul_eq_mul_div, eq_div_iff (hq _), mul_comm, mul_comm (ρ.e i p)]
  let P : Fin ρ.r → MvPolynomial (Fin D.n × Fin D.n) ℂ := fun σ => ∑ v, C (ρ.e (σ, 1) v / ρ.e (σ, 1) (q σ)) * X (q σ, v)
  have p1 : ∀ σ, (P σ).totalDegree ≤ 1 := fun σ => (MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ =>
    (MvPolynomial.isHomogeneous_X _ _).C_mul _).totalDegree_le
  have p2 : ∀ x, eval x (∏ t ∈ Finset.univ.offDiag, (P t.1 - P t.2)) ≠ 0 ↔ Function.Injective (a x) := fun x => by
    have : ∀ σ, eval x (P σ) = a x σ := fun σ => by
      simp only [P, a, map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct, Finset.sum_div, aux_decl_68, of_apply]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [map_prod, map_sub, this, Finset.prod_ne_zero_iff, Finset.mem_offDiag, Finset.mem_univ, true_and, sub_ne_zero]
    exact ⟨fun h σ τ e => of_not_not fun d => h (σ, τ) d e, fun h t d e => d (h e)⟩
  have aux_sym_7274 : ∀ (p : Fin D.n) (t : ℂ) (y : aux_sym_3583 D.n ℂ), aux_sym_1701 R t → aux_sym_8288 R y → aux_sym_8288 (F R) (row p (t • y)) := fun p t y u v w => by
    unfold row
    split_ifs
    exacts [aux_lem_2683 g b u (v _), AuxNs924.aux_sym_738 (aux_sym_6691 (aux_sym_8675 g b))]
  have e0 : aux_decl_68 (fun w => (((ρ.ω w.1 w.2 : ℤ) : ℚ) : ℂ)) = ρ.ω.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
  have a0 : a (fun w => (((ρ.ω w.1 w.2 : ℤ) : ℚ) : ℂ)) = ρ.a := funext fun σ => by
    simp only [a]
    rw [e0, ρ.aux_sym_5619.2.2, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hq σ)]
  obtain ⟨x, ⟨x1, aux_sym_9368⟩, aux_sym_9616⟩ := (K.AuxNs366.aux_lem_5573 (Fin D.n × Fin D.n) (F (F R)) (Set.range l) (aux_sym_3013 g b 2)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact sq n)
    (by rintro _ ⟨i, rfl⟩; exact aux_sym_1496.2 fun w => aux_lem_21782 g (aux_sym_8675 g b) (aux_sym_7274 _ _ _ (s _ _) (s _) w) (aux_sym_7274 _ _ _ (s _ _) (s _) w))).2
    (∏ t ∈ Finset.univ.offDiag, (P t.1 - P t.2)) ((MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun t _ => (MvPolynomial.totalDegree_sub _ _).trans (max_le (p1 _) (p1 _))).trans (by
        rw [smul_eq_mul, mul_one]
        exact (Finset.card_le_univ _).trans (by rw [Fintype.card_prod, Fintype.card_fin]; exact sq aux_sym_1009))))
    ⟨fun w => (ρ.ω w.1 w.2 : ℤ), (hl _).2 (by rw [e0, a0]; exact ρ.aux_sym_5619.2.2), (p2 _).2 (by rw [a0]; exact ρ.aux_sym_5619.1)⟩
  replace x1 := (hl _).1 x1
  have e1 : (of fun u v => (x (u, v)).num).map (Int.castRingHom ℂ) = aux_decl_68 fun w => (x w : ℂ) := Matrix.ext fun u v =>
    (Rat.cast_intCast _).symm.trans (congrArg _ (Rat.coe_int_num_of_den_eq_one (aux_sym_9368 _).1))
  refine ⟨of fun u v => (x (u, v)).num, _, fun u v => ?_, (p2 _).1 aux_sym_9616, fun z => ?_, fun i => (congrArg (· *ᵥ _) e1).trans (x1 i)⟩
  · have := (aux_sym_9368 (u, v)).2
    rw [← Rat.coe_int_num_of_den_eq_one (aux_sym_9368 _).1] at this
    exact AuxNs924.aux_sym_8505 (AuxNs924.aux_lem_17504 (K := ℤ) (by exact_mod_cast this) (aux_sym_6691 ((aux_sym_3013 g b 2).trans (K.P.aux_le_lem_2368 1 _)))) (aux_sym_5572 g _)
  · refine Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective ?_
    have t := congrArg (·.map (Int.castRingHom ℂ)) (ρ.aux_sym_5619.2.1 z)
    simp only [Matrix.map_mul] at t ⊢
    rw [e1]
    generalize (ad D.L ℤ z).map (Int.castRingHom ℂ) = T at t
    refine aux_eq_lem_8823 ρ.e fun i => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, x1, mulVec_smul]
    refine Module.End.mem_eigenspace_iff.1 (aux_lem_40 ρ.e (W := Module.End.eigenspace (aux_decl_68 fun w => (x w : ℂ)).mulVecLin _) fun j d =>
      Module.End.mem_eigenspace_iff.2 ?_)
    rw [← ρ.aux_sym_5619.1 (aux_sym_2649 ρ.e (f := (ρ.ω.map (Int.castRingHom ℂ)).mulVecLin) ρ.aux_sym_5619.2.2 (l := ρ.a i.1) (by
      rw [mulVecLin_apply, mulVec_mulVec, t, ← mulVec_mulVec, ← mulVec_smul]; exact congrArg _ (ρ.aux_sym_5619.2.2 i)) d)]
    exact x1 j
end aux_sym_4729.aux_sym_5021.AuxNs6568
