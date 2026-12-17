import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
import Proofs.MvPolynomial.MvpolyPolyMatrixLe36
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq38
import Proofs.General.AuxLemmas1593
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly149
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_2639.aux_sym_1633 AuxNs5620

theorem AuxNs5620.lead : AuxNs5705 := fun _ _ _ aux_sym_849 z h =>
  ⟨_, Polynomial.leadingCoeff_ne_zero.2 aux_sym_849, aux_le_lem_5283 aux_sym_849 z h _ (.inl rfl), aux_le_lem_5283 aux_sym_849 z h _ (.inr rfl)⟩

theorem aux_sym_3958 : finrankDef_27 := fun κ κ' _ _ 𝓡 => (intermediate_field_finrank_eq_zero_of_mvpoly_lem AuxNs5620.lead κ κ' 𝓡).elim fun c h => ⟨c + 1, fun x k X fd hX hx s => by
  obtain ⟨z, k', a, b, d, e, f⟩ := h x k X.exp fd (aux_le_lem_115 hX) hx s
  exact ⟨z, k', a, b, d.trans (Nat.mul_le_mul_right _ c.le_succ), fun i => ⟨(e i).1, (e i).2.mono (exp_le_lem_210 hX _ c)⟩, f⟩⟩

namespace AuxNs4800
variable {n l c : ℕ} (H : aux_sym_7836.AuxNs4060 n l) (μ : Fin l → ℤ) (w : List (Fin n × Fin c)) (J : Set (Fin n))
def aux_sym_197 {A : Type} [CommRing A] (z : Fin c → A) : aux_sym_5046 n A := (w.map fun p => aux_sym_5566.x H p.1 (z p.2)).prod
def aux_sym_3505 : Set (MvPolynomial ((Fin n × Fin n) ⊕ Fin c) ℚ) := {f | ∃ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ ∧ f = aux_sym_197 H w (fun r => MvPolynomial.X (.inr r)) i j ∨
  i ∈ J ∧ f = (aux_sym_197 H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j)) : aux_sym_5046 n (MvPolynomial _ ℚ)) i j}
theorem aux_iff_lem_1993 (M : aux_sym_5046 n ℂ) (z : Fin c → ℂ) : (∀ f ∈ aux_sym_3505 H μ w J, MvPolynomial.aeval (Sum.elim (fun q : _ × _ => M q.1 q.2) z) f = 0) ↔
    AuxNs6441 H μ (aux_sym_197 H w z) ∧ ∀ i ∈ J, ∀ j, (aux_sym_197 H w z * M) i j = 0 := by
  let φ := (MvPolynomial.aeval (R := ℚ) (Sum.elim (fun q : _ × _ => M q.1 q.2) z)).toRingHom
  have a : φ.mapMatrix (aux_sym_197 H w fun r => MvPolynomial.X (.inr r)) = aux_sym_197 H w z := by
    rw [aux_sym_197, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun p _ => (aux_sym_5566.aux_sym_1708 φ ((two_ne_zero' ℚ).isUnit.map (algebraMap ℚ _))
      _ _).trans (congrArg _ (MvPolynomial.aeval_X _ _)))
  have b : φ.mapMatrix (aux_sym_197 H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j))) = aux_sym_197 H w z * M := by
    rw [map_mul, a]
    exact congrArg _ (Matrix.ext fun i j => MvPolynomial.aeval_X _ _)
  rw [← b, ← a]
  refine ⟨fun h => ⟨fun i j k => h _ ⟨i, j, .inl ⟨k, rfl⟩⟩, fun i k j => h _ ⟨i, j, .inr ⟨k, rfl⟩⟩⟩, ?_⟩
  rintro ⟨h, h'⟩ _ ⟨i, j, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
  exacts [h i j k, h' i k j]
theorem aux_mem_lem_1569 (h : ∀ p ∈ w, H.wt p.1 ≠ 0) (A : Subring ℂ) (z : Fin c → ℂ) (m : ∀ i, z i ∈ A) : aux_sym_197 H w z ∈ aux_sym_5566.G H ⊤ A :=
  Submonoid.mem_sup_right (list_prod_mem fun _ k => by
    obtain ⟨p, k', rfl⟩ := List.mem_map.1 k
    exact Submonoid.subset_closure ⟨p.1, h p k', trivial, _, m _, rfl⟩)

theorem tor (R : ∀ i, H.wt i ≠ 0 → ∀ ν (u : ℂˣ) (a : ℂ), H.aux_sym_9569 ν u * aux_sym_5566.x H i a = aux_sym_5566.x H i ((u ^ (H.wt i ⬝ᵥ ν) : ℂˣ) * a) * H.aux_sym_9569 ν u)
    {t : aux_sym_5046 n ℂ} (m : t ∈ aux_sym_5566.T H ⊤) : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ s : List (Fin n × ℂ), (∀ p ∈ s, H.wt p.1 ≠ 0) →
      ∃ s' : List (Fin n × ℂ), s'.length = s.length ∧ (∀ p ∈ s', H.wt p.1 ≠ 0) ∧
        (s.map fun p => aux_sym_5566.x H p.1 p.2).prod * t = t * (s'.map fun p => aux_sym_5566.x H p.1 p.2).prod := by
  have : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ i a, H.wt i ≠ 0 → ∃ a', aux_sym_5566.x H i a * t = t * aux_sym_5566.x H i a' := by
    unfold aux_sym_5566.T at m
    induction m using Submonoid.closure_induction with
    | mem g k =>
      obtain ⟨ν, u, -, -, rfl⟩ := k
      exact ⟨⟨_, fun i => Units.ne_zero _, rfl⟩, fun i a k => ⟨(u ^ (H.wt i ⬝ᵥ ν))⁻¹.1 * a, by rw [R i k, Units.mul_inv_cancel_left]⟩⟩
    | one => exact ⟨⟨1, fun _ => one_ne_zero, rfl⟩, fun i a _ => ⟨a, by rw [mul_one, one_mul]⟩⟩
    | mul g g' _ _ a b =>
      obtain ⟨⟨d, d0, e⟩, a⟩ := a
      obtain ⟨⟨d', h_step_42966, e'⟩, b⟩ := b
      refine ⟨⟨_, fun i => mul_ne_zero (d0 i) (h_step_42966 i), by rw [e, e', diagonal_mul_diagonal]⟩, fun i x k => ?_⟩
      obtain ⟨x, a⟩ := a i x k
      obtain ⟨x, b⟩ := b i x k
      exact ⟨x, by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]⟩
  refine ⟨this.1, fun s h => ?_⟩
  induction s with
  | nil => exact ⟨[], rfl, h, by simp⟩
  | cons p s ih =>
    obtain ⟨s', a, b, e⟩ := ih fun q k => h q (List.mem_cons_of_mem _ k)
    obtain ⟨x, e'⟩ := this.2 p.1 p.2 (h p List.mem_cons_self)
    exact ⟨(p.1, x) :: s', congrArg (· + 1) a, List.forall_mem_cons.2 ⟨h p List.mem_cons_self, b⟩, by
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
end AuxNs4800

open AuxNs4800 in
theorem aux_sym_4255 : complexDef_83 := fun s => by
  classical
  obtain ⟨c₀, -, aux_sym_5892⟩ := aux_sym_5566.aux_sym_10.aux_lem_25985 _ _ s.H s.hH.1
  obtain ⟨c₁, -, aux_sym_1168⟩ := aux_sym_5566.AuxNs1677 _ _ s.H s.hH.1
  have ok : ∀ c, aux_sym_5566.AuxNs149 c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (aux_sym_1168 ⊤ ℂ ⊤ (ok _)).2
  obtain ⟨c₂, pj⟩ := proj AuxNs5620.lead (fun L _ _ => ring_hom_complex_eq_lem_27) (Fin 2) (Fin s.s.N)
  choose c hc using fun (w : List (Fin s.s.N × Fin c₀)) J => intermediate_field_finrank_eq_zero_of_mvpoly_lem AuxNs5620.lead _ _ (aux_sym_3505 s.H s.μ w J)
  refine ⟨(c₂ + 1) * ((List.finite_length_le _ c₀).toFinset ×ˢ Finset.univ).sup c.uncurry + 1, c₀, fun k X L Λ q m fd hX hL g f e => ?_⟩
  obtain ⟨M, m1, aux_sym_1112, aux_sym_9946⟩ := pj k _ L fd (aux_le_lem_115 hX) hL g
  obtain ⟨u, u1, aux_sym_8753, t, aux_sym_10939, u4⟩ := aux_sym_5892 ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [aux_sym_5566.aux_lem_29525, aux_sym_5566.aux_lem_29525, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) aux_sym_10939
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (aux_sym_8753 p k).1
  obtain ⟨w, z, rfl⟩ := aux_sym_204 u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have aux_sym_6643 : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have aux_sym_8265 : ∀ a, a ∈ aux_sym_8722 s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := hc w {i | s.H.wt i ∉ Λ} (fun q => M q.1 q.2) k _ fd
    ((aux_le_lem_115 hX).trans (le_self_pow₀ (by linarith [aux_le_lem_115 hX]) c₂.succ_ne_zero)) (fun q => m1 _ _) ⟨z, (aux_iff_lem_1993 _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * aux_sym_197 s.H w z = q from u4.symm]
          exact (aux_sym_8265 _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (aux_sym_1112 l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [aux_iff_lem_1993] at aux_sym_4183
  have cl := Finset.le_sup (f := c.uncurry) (Finset.mk_mem_product ((List.finite_length_le _ c₀).mem_toFinset.2 (v1.trans_le u1))
    (Finset.mem_univ {i | s.H.wt i ∉ Λ}))
  have aux_sym_6869 : ∀ v, (∀ l, L l *ᵥ v = 0) → aux_sym_197 s.H w b *ᵥ v ∈ aux_sym_8722 s Λ := fun v h => (aux_sym_8265 _).2 fun i a => by
    rw [← aux_sym_9946 v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (aux_sym_4183.2 i a j) (v j))
  refine ⟨k', b, aux_sym_5336, aux_sym_5555, aux_sym_3657.trans (Nat.mul_le_mul_right _ (cl.trans ((Nat.le_mul_of_pos_left _ c₂.succ_pos).trans (Nat.le_succ _)))),
    fun i => ⟨(aux_sym_9236 i).1, aux_sym_6222.mono (aux_sym_6222.up (aux_le_lem_115 hX) (Nat.mul_le_mul_left _ cl) (by rw [pow_mul]; exact (aux_sym_9236 i).2)) (exp_le_lem_210 hX _ _)⟩,
    _, aux_mem_lem_1569 _ w aux_sym_6643 _ b fun i => Subring.subset_closure ⟨i, rfl⟩, aux_sym_4183.1, fun v => ⟨fun h => (e v).1 ((aux_sym_8265 _).2 (mem_of_matrix_submodule_lem_17 (R.1 q m).1.1
      (R.1 _ (aux_mem_lem_1569 _ w aux_sym_6643 ⊤ b fun _ => trivial)).1.1 _ (fun v a => (aux_sym_8265 _).1 (aux_sym_6869 v ((e v).1 ((aux_sym_8265 _).2 a)))) v ((aux_sym_8265 _).1 h))), aux_sym_6869 v⟩⟩
end aux_sym_6671.aux_sym_5162
