import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.MvPolynomial.MvpolyMatrixDetEq20
set_option autoImplicit false

namespace AuxNs6005.P
end AuxNs6005.P
namespace AuxNs3345.P
open AuxNs6005 AuxNs6005.P
variable [AuxNs51]
open MvPolynomial hiding funext
open aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037 Finset Matrix
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248
variable {M κ δ k j G m g₁ g : ℕ} {U : ℝ} {D : aux_sym_9860 M κ δ} {R : aux_sym_9034 D k j G U} (Γ : aux_sym_9917 R m g₁ g)
abbrev AuxNs76 := (Σ a : Fin 2, Fin (Γ.r a) × (Fin (M + 1) → Fin (Γ.E + 1 + a + 1))) ⊕ (Fin (M + 1) × Fin (Γ.r 0)) × Option (Fin (Γ.r 1)) ⊕
  Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
abbrev aux_sym_10 := Option (Σ a, Fin m → Fin (Γ.r a))
abbrev aux_sym_8656 := (Fin R.s ⊕ Fin m × Fin (M + 1)) ⊕ AuxNs76 Γ ⊕ aux_sym_10 Γ
abbrev aux_sym_6119 := Fin (Γ.r 1) ⊕ Fin (M + 1) × Fin (Γ.r 0) ⊕ Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
section
variable {A B : Type} [CommRing A] [CommRing B] (u : aux_sym_8656 Γ → A)
def aux_sym_10993 (a : Fin 2) (l : Fin (Γ.r a)) (i : Fin m) : A := aux_sym_403 (fun μ => u (.inr (.inl (.inl ⟨a, l, μ⟩)))) fun l => u (.inl (.inr (i, l)))
def aux_sym_8288 (a : Fin 2) (J : Fin m → Fin (Γ.r a)) : A := ∑ T, u (.inr (.inl (.inr (.inr ⟨a, J, T⟩)))) * ∏ i, aux_sym_10993 Γ u a (T i) i
def aux_sym_2678 : Option (aux_sym_6119 Γ) → A
  | none => (∏ w, u (.inr (.inl (.inr (.inl (w, none)))))) * ((∏ a, (of fun i l => aux_sym_10993 Γ u a l (Γ.em a i)).det *
      (of fun J J' => u (.inr (.inl (.inr (.inr ⟨a, J, J'⟩))))).det) * ∏ o, u (.inr (.inr o)))
  | some (.inl l) => aux_sym_10993 Γ u 1 l Γ.i₀ - u (.inl (.inr (Γ.i₀, (Γ.aux_sym_10991 l).1))) * aux_sym_10993 Γ u 0 (Γ.aux_sym_10991 l).2 Γ.i₀
  | some (.inr (.inl w)) => u (.inr (.inl (.inr (.inl (w, none))))) * (u (.inl (.inr (Γ.i₀, w.1))) * aux_sym_10993 Γ u 0 w.2 Γ.i₀) -
      ∑ l, u (.inr (.inl (.inr (.inl (w, some l))))) * aux_sym_10993 Γ u 1 l Γ.i₀
  | some (.inr (.inr t)) => u (.inr (.inr (some ⟨t.1, t.2.1⟩))) * aux_sym_8288 Γ u t.1 t.2.2 - u (.inr (.inr (some ⟨t.1, t.2.2⟩))) * aux_sym_8288 Γ u t.1 t.2.1
theorem aeval_eq_lem_13 [Algebra ℤ A] (o) : aeval (R := ℤ) u (aux_sym_2678 Γ X o) = aux_sym_2678 Γ u o := by
  have p : ∀ a l i, aeval (R := ℤ) u (aux_sym_10993 Γ X a l i) = aux_sym_10993 Γ u a l i := fun a l i =>
    (eq_of_ring_hom_lem_178 (aeval u : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom _ _).trans (congrArg₂ aux_sym_403 (funext fun _ => aeval_X u _) (funext fun _ => aeval_X u _))
  have d : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → τ → MvPolynomial (aux_sym_8656 Γ) ℤ), aeval u (of f).det = (of fun i l => aeval u (f i l)).det :=
    fun f => AlgHom.map_det _ _
  rcases o with _ | _ | _ | _ <;> simp only [aux_sym_2678, aux_sym_8288, map_mul, map_sub, map_sum, map_prod, aeval_X, p, d]
end
attribute [local irreducible] aux_sym_7419 aux_sym_403 in
theorem aux_lem_697 (h : M ≤ m) (h' : g₁ ≤ m) (o) : aux_sym_7419 12 m (aux_sym_2678 Γ X o) := by
  have l := Γ.le
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have c : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => aux_sym_7069 aux_sym_2132 (aux_sym_2132 (by have := r a; omega))
  have p : ∀ a l i, aux_sym_7419 4 m (aux_sym_10993 Γ X a l i) := fun a l i => of_mvpoly_lem_30 h (by have := a.2; omega) (fun _ => aux_lem_4625 _) fun _ => aux_lem_4625 _
  have s : ∀ a J, aux_sym_7419 7 m (aux_sym_8288 Γ X a J) := fun a J => sum_lem_37 (c a 4) fun T => (aux_lem_4625 _).mul (prod_lem_79 aux_sym_2132 fun i => p _ _ _)
  rcases o with _ | _ | _ | _ <;> rw [aux_sym_2678]
  · exact (aux_sym_7419.mul (j := 9) (prod_lem_79 (aux_sym_3026 aux_sym_2132 aux_sym_2132) fun _ => aux_lem_4625 _) (aux_sym_7419.mul (prod_lem_79 aux_sym_2132 fun a => (det_lem_48 (aux_sym_2132 (by have := r a; omega))
      fun _ _ => p _ _ _).mul (det_lem_48 (c a 2) fun _ _ => aux_lem_4625 _)) (prod_lem_79 (card_option_le_lem_3 (card_le_lem_39 fun a => c a 3)) fun _ => aux_lem_4625 _))).up
  · exact (aux_sym_7419.aux_sym_60 (j := 5) (p _ _ _).up ((aux_lem_4625 _).mul (p _ _ _))).up
  · exact (((aux_lem_4625 _).mul ((aux_lem_4625 _).mul (p _ _ _))).aux_sym_60 (sum_lem_37 aux_sym_2132 fun _ => (aux_lem_4625 _).mul (p _ _ _))).up
  · exact (((aux_lem_4625 _).mul (s _ _)).aux_sym_60 ((aux_lem_4625 _).mul (s _ _))).up
theorem AuxNs915 {a x : ℕ} (h : a ≤ 9 * x + 999) : T a x ≤ W x := (aux_le_lem_8094 a x).trans (aux_le_lem_2757
  ((show a + x + 4 ≤ 10 * (x + 200) by omega).trans (aux_decl_548 (aux_decl_118 (j := 0) (m := x) aux_decl_148 aux_decl_148))) 1)
theorem aux_lem_19003 {x y : ℕ} (h : x ≤ y) : W x ≤ W y := aux_le_lem_2757 (aux_le_lem_5015 le_rfl h) 1
theorem aux_le_lem_6157 (x : ℕ) : x ≤ W x := (aux_le_lem_4708 0 x).trans (AuxNs915 zero_le)
theorem aux_lem_358 {h e s t k w m U V : ℝ} (e0 : 0 < e) (l : m ≤ e) (aux_sym_6643 : 0 ≤ w * U) (q : e * h ≤ (s + 1) * e * (s * (k * U)) + m * (w * U) +
    e * ((s + t) * (k * U) + V)) : h ≤ ((s + 1) * s * k + w + (s + t) * k) * U + V :=
  le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right l aux_sym_6643]) e0

attribute [local irreducible] W AuxNs3482.T aux_sym_403 aux_decl_372 in
set_option maxHeartbeats 1600000 in
theorem aux_lem_32377 : aux_decl_891 := fun aux_sym_8468 gen h_step_46330 aux_sym_8012 M κ δ D k G ok k' j m G₀ U aux_sym_2730 aux_sym_8598 aux_sym_9735 aux_sym_6713 g1 aux_sym_4540 low R => by
  have aux_sym_7933 := ok.le
  have l1 := R.le
  have aux_sym_1247 := (aux_le_lem_4708 50 j).trans aux_sym_9735
  have two := D.two
  obtain ⟨Γ⟩ := gen M κ δ k' j G₀ U D R (by omega) aux_sym_8598 m aux_sym_9735 (aux_sym_8468 M κ δ k' j G₀ U D R (by omega) aux_sym_8598)
  obtain ⟨nil, snoc⟩ := h_step_46330 M κ δ k' j G₀ U D R (by omega) aux_sym_8598 (W (W m)) aux_sym_6713
  have aux_sym_2187 := Γ.le.trans aux_sym_9735
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have cf : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => aux_sym_7069 aux_sym_2132 (aux_sym_2132 (by have := r a; omega))
  have wl : ∀ a n, k' ≤ n → Γ.w a ≤ T 2 n := fun a n h => (Γ.aux_sym_9586 a).trans (aux_decl_118 aux_decl_148 ((add_assoc _ _ _).trans_le (aux_decl_728 aux_decl_148 aux_decl_148)))
  obtain ⟨c, φ, H⟩ := aux_sym_8012 Γ.L _ _ (AuxNs76 Γ) (aux_sym_10 Γ) (aux_sym_6119 Γ) (Fin 2) _ (fun a => Fin m → Fin (Γ.r a)) Γ.n (T (9 * m + 120) m) (δ ^ m) Γ.aux_sym_4569 Γ.v
    (aux_sym_9982 R m ∘ Γ.S) (Sum.elim (fun t => Γ.c t.1 t.2.1 t.2.2) (Sum.elim (fun t => Γ.d t.1 t.2) fun t => Γ.C t.1 t.2.1 t.2.2)) Γ.p (aux_sym_2678 Γ X)
    (fun a J => some ⟨a, J⟩) none (fun a => aux_sym_212 R (Γ.w a) m X) R.b ok.deg Γ.aux_sym_1184 Γ.aux_sym_425
    (aux_decl_548 (aux_decl_728 (j := 8) (aux_decl_728 (aux_decl_728 (aux_sym_8898 (card_le_lem_39 fun a => aux_sym_3026 (aux_sym_2132 (by have := r a; omega)) (aux_sym_7069 aux_sym_2132 (aux_sym_2132 (by have := a.2; omega))))
      (aux_sym_8898 (aux_sym_3026 (aux_sym_3026 aux_sym_2132 aux_sym_2132) (card_option_le_lem_3 aux_sym_2132)) (card_le_lem_39 fun a => aux_sym_3026 (cf a 0) (cf a 0)))) (card_option_le_lem_3 (card_le_lem_39 fun a => cf a 2))) (aux_lem_7976 aux_decl_148 aux_decl_148))
      ((Fin.sum_univ_two _).trans_le (aux_decl_728 (aux_decl_728 (cf 0 4) (aux_sym_3026 (card_option_le_lem_3 aux_sym_2132) (aux_sym_7069 aux_sym_2132 aux_sym_2132))) (aux_decl_728 (cf 1 4) (aux_sym_3026 (card_option_le_lem_3 aux_sym_2132) (aux_sym_7069 aux_sym_2132 aux_sym_2132)))))))
    (pow_pos (by omega) m) (Sum.rec (fun _ => Γ.deg.1 _ _ _) (Sum.rec (fun _ => Γ.deg.2.1 _ _) fun _ => Γ.deg.2.2.1 _ _ _)) Γ.deg.2.2.2
    (fun o => (aux_lem_697 Γ (by omega) aux_sym_9735 o).up) (fun a o => (aux_lem_6824 R (by omega) (by omega) le_rfl le_rfl (aux_decl_548 (wl a m (by omega))) o).up)
    (fun o => by
      rw [aeval_eq_lem_13]
      rcases o with _ | l | w | t <;> simp only [aux_sym_2678, aux_sym_8288, aux_sym_10993, Sum.elim_inl, Sum.elim_inr, ← Γ.hP, sub_eq_zero]
      exacts [iff_of_false (mul_ne_zero (prod_ne_zero_iff.2 fun w _ => (Γ.hd w).1) (mul_ne_zero (prod_ne_zero_iff.2 fun a _ =>
        mul_ne_zero (Γ.ind a) (Γ.det a)) (prod_ne_zero_iff.2 fun o _ => Γ.ne o))) fun h => h rfl, iff_of_true (Γ.aux_sym_9291 l) nofun,
        iff_of_true (Γ.hd w).2 nofun, iff_of_true (Γ.prop _ _ _) nofun]) (Γ.ne none) fun a J => by
      rw [funext (aeval_eq_lem_8 R (Γ.w a) m Γ.v)]; exact Γ.reg a J
  obtain ⟨u, hu⟩ : ∃ u : (Fin m → Fin (M + 1) → auxDef_177) → aux_sym_8656 Γ → aux_sym_7787, ∀ z, u z =
    Sum.elim (fun l => ((Sum.elim R.b z.uncurry l : auxDef_177) : aux_sym_7787)) (Sum.elim c (φ z.uncurry)) := ⟨_, fun _ => rfl⟩
  replace H := fun (z : Fin m → Fin (M + 1) → auxDef_177) (h : ∀ i, (fun l => (z i l : aux_sym_7787)) ∈ D.P (W (W m)) ∧ z i (R.e 0) = 1 ∧
      eval (fun l => (z i l : aux_sym_7787)) R.Δ ≠ 0) => H z.uncurry (u z) (hu z) (by
    convert Γ.spec (fun i l => z i l) fun i => ⟨(h i).1.2.1, congrArg Subtype.val (h i).2.1, (h i).2.2⟩ using 1
    rw [hu]; exact funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  simp only [aeval_eq_lem_13, aeval_eq_lem_8] at H
  have aux_sym_5336 : (1 : ℝ) ≤ k' := Nat.one_le_cast.2 (by omega)
  have hb : ∀ i, aux_decl_372 ![1, (R.b i : aux_sym_7787)] ≤ k' * U := fun i => by
    rw [show ![1, (R.b i : aux_sym_7787)] = algebraMap auxDef_177 aux_sym_7787 ∘ ![1, R.b i] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), C.AuxNs5729.aux_eq_lem_7967]
    exact R.low i
  have aux_sym_3558 : δ ^ m * 1 ≤ W (W m) := ((mul_one _).trans_le ((aux_decl_769 2 0 ((Le.aux_decl_256 aux_decl_148).pow (Le.aux_decl_256 aux_decl_148)) le_rfl).trans
    (AuxNs915 (x := m) (by omega)))).trans (aux_le_lem_6157 _)
  have lw : ∀ x ∈ D.P 1, aux_decl_372 x ≤ U := fun x h => one_mulVec x ▸ low x h
  have ww : W (T 9 (T (9 * m + 120) m)) ≤ W (W m) := aux_lem_19003 ((aux_le_lem_10082 le_rfl).trans (AuxNs915 (by omega)))
  have H2 := fun z h (e : ¬ aux_sym_6190 (W (W m)) (Sum.elim R.b (Function.uncurry z) ∘ aux_sym_9982 R m)) => (H z h).2 (k' * U)
    (one_le_mul_of_one_le_of_one_le aux_sym_5336 aux_sym_4540)
    (fun ⟨Q, a, b, d⟩ => e (B.AuxNs3579.aux_sym_9758 Γ.S Γ.S.injective (fun _ => rfl) ⟨Q, a, C.AuxNs1804.aux_lem_6453 ww b, d⟩)) (by
      rw [hu]
      refine Sum.rec hb fun p => le_trans ?_ (((AuxNs223.aux_le_lem_6177 _ ![R.e 0, p.2]).trans (lw _ (D.aux_sym_19 (le_trans (Nat.mul_pos (pow_pos (by omega) m) one_pos) aux_sym_3558) (h p.1).1))).trans
        (le_mul_of_one_le_left (by linarith) aux_sym_5336))
      exact le_of_eq (congrArg aux_decl_372 (funext (Fin.forall_fin_two.2 ⟨congrArg Subtype.val (h p.1).2.1.symm, rfl⟩))))
  have aux_sym_7584 : ∀ l < m, ∀ x, aux_sym_1573 R (W (W m)) l x → ∃ H, D.aux_sym_10349 (W (W (W m))) H ∧ ∀ z ∈ D.P (W (W (W m))), eval z H ≠ 0 → aux_sym_1573 R (W (W m)) (l + 1) (Fin.snoc x z) :=
    fun l q x h => (snoc l x h).imp fun H a => ⟨⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans ((aux_le_lem_10082 (k := 2) (by
      have := (aux_le_lem_6157 m).trans (aux_le_lem_6157 _)
      exact aux_decl_728 (aux_decl_728 aux_decl_148 aux_decl_148) (aux_decl_118 aux_decl_148 aux_decl_148))).trans (AuxNs915 (by omega))), b.2⟩⟩, fun z h => a.2 z (D.aux_sym_19 (aux_le_lem_6157 _) h)⟩
  obtain ⟨_, _, z₀, h₀, e₀⟩ : ∃ x, aux_sym_1573 R (W (W m)) m x := Nat.le_induction (P := fun l _ => l ≤ m → ∃ x, aux_sym_1573 R (W (W m)) l x)
    (fun _ => ⟨_, nil⟩) (fun l _ i q => (i (by omega)).elim fun x h => (aux_sym_7584 l q x h).elim fun H a =>
      (ok.dense H ⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans g1, b.2⟩⟩).elim fun z b => ⟨_, a.2 z (D.aux_sym_19 g1 b.1) b.2⟩) m m.zero_le le_rfl
  replace h₀ := fun i => (h₀ i).2.2
  have n₀ := (H2 z₀ h₀ e₀).1
  simp only [aux_sym_2678, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n₀
  obtain ⟨P, hP⟩ : ∃ P : ∀ a, Fin (Γ.r a) → AuxStruct153 M aux_sym_7787, ∀ a l, P a l = C.aux_sym_7649 fun μ => c (.inl ⟨a, l, μ⟩) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a l, (P a l).IsHomogeneous (Γ.E + 1 + a) := fun a l => hP a l ▸ aux_lem_32106 _
  have ev : ∀ z a l i, aux_sym_10993 Γ (u z) a l i = aeval (fun l => (z i l : aux_sym_7787)) (P a l) := fun z a l i => by rw [hP, alg_hom_aeval_eq_lem_19, hu]; rfl
  have aux_sym_10152 : ∀ z t, u z (.inr (.inl t)) = c t := fun z t => by rw [hu]; rfl
  have aux_sym_1377 : ∀ z t, u z (.inl (.inr t)) = z t.1 t.2 := fun z t => by rw [hu]; rfl
  have hx : ∀ i l, (X i * P 0 l).IsHomogeneous (Γ.E + 1 + 1) := fun i l => by
    rw [mul_comm]
    exact (hom 0 l).mul (isHomogeneous_X aux_sym_7787 i)
  have aux_sym_7754 : ∀ Q : AuxStruct153 M aux_sym_7787, Q.IsHomogeneous (Γ.E + 1 + 1) → ∀ o, (∀ y : Fin (M + 1) → auxDef_177, aux_sym_2678 Γ (u fun _ => y) (some o) =
      aeval (fun l => (y l : aux_sym_7787)) Q) → Q ∈ D.I := fun Q q o h => by_contra fun n => by
    obtain ⟨d0, e, d1, d2⟩ := R.off
    obtain ⟨x, a, b⟩ := ok.dense (Q * (R.Δ * X (R.e 0))) ⟨fun t => (D.prime.mem_or_mem t).elim n fun t => (D.prime.mem_or_mem t).elim d0
      fun t => X_ne_zero _ (R.ind (X 0) (by rwa [rename_X])), _, le_trans ((aux_decl_728 (j := 0) aux_decl_148 aux_decl_148).trans ((AuxNs915 (x := m) (by omega)).trans
        ((aux_le_lem_6157 _).trans (aux_le_lem_6157 _)))) g1, q.mul (d2.mul (isHomogeneous_X _ _))⟩
    simp only [map_mul, eval_X, mul_ne_zero_iff] at b
    obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := aux_eq_lem_13234 a b.2.2
    rw [h_step_28263, aux_sym_22.aux_eq_lem_10476 q, aux_sym_22.aux_eq_lem_10476 d2] at b
    exact right_ne_zero_of_mul b.1 ((h y).symm.trans ((H _ fun _ => ⟨D.aux_sym_19 ((aux_le_lem_6157 _).trans g1) y2, aux_sym_2778, right_ne_zero_of_mul b.2.1⟩).1 o))
  refine ⟨⟨⟨Γ.E, Γ.r, P, hom, fun a => Fintype.linearIndependent_iff.2 fun t e => congrFun (eq_zero_of_mulVec_eq_zero (n₀.2.1 a).1
    (funext fun i => ?_)), le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => Submodule.subset_span ⟨Γ.aux_sym_10991 l,
      (Ideal.Quotient.eq.2 (aux_sym_7754 _ ((hom 1 l).sub (hx _ _)) (.inl l) fun y => by
        simp only [aux_sym_2678, ev, aux_sym_1377, map_sub, map_mul, aeval_X])).symm⟩)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun w => ?_)), Γ.pos⟩,
    Γ.le, fun a => of fun J J' => c (.inr (.inr ⟨a, J, J'⟩)), fun a => by simpa only [aux_sym_10152] using (n₀.2.1 a).2, aux_sym_1573 R (W (W m)), nil,
    fun l x t t0 ⟨s, z, h, e⟩ => ⟨fun i => t i * s i, z, fun i => ⟨mul_ne_zero (t0 i) (h i).1, by rw [mul_smul, ← (h i).2.1], (h i).2.2⟩, e⟩,
    aux_sym_7584, fun x ⟨s, z, h, e⟩ a => ?_⟩⟩
  · have : aeval (fun l => (z₀ (Γ.em a i) l : aux_sym_7787)) (∑ l, t l • P a l) = 0 := (h₀ _).1.2.1 (Ideal.Quotient.eq_zero_iff_mem.1
      ((map_sum (Ideal.Quotient.mkₐ aux_sym_7787 D.I) _ _).trans e))
    simpa only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, of_apply, ev, mul_comm, Pi.zero_apply] using this
  · have := Ideal.Quotient.eq.2 (aux_sym_7754 (c (.inr (.inl (w, none))) • (X w.1 * P 0 w.2) - ∑ l, c (.inr (.inl (w, some l))) • P 1 l)
      ((homogeneousSubmodule _ aux_sym_7787 _).sub_mem (Submodule.smul_mem _ _ (hx _ _)) (Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (hom 1 l))) (.inr (.inl w)) fun y => by
          simp only [aux_sym_2678, ev, aux_sym_1377, aux_sym_10152, map_sub, map_mul, map_sum, map_smul, smul_eq_mul, aeval_X])
    refine (Submodule.smul_mem_iff _ ((aux_sym_10152 z₀ _).symm.trans_ne (n₀.1 w))).1 ?_
    rw [show c (.inr (.inl (w, none))) • Ideal.Quotient.mk D.I (X w.1 * P 0 w.2) = ∑ l, c (.inr (.inl (w, some l))) •
      Ideal.Quotient.mk D.I (P 1 l) from this.trans (map_sum (Ideal.Quotient.mkₐ aux_sym_7787 D.I) _ _)]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h' := fun i => (h i).2.2
  obtain ⟨n, q⟩ := H2 z h' e
  simp only [aux_sym_2678, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n
  replace q := q a fun O b => by
    choose l p using fun i => aux_eq_lem_12675 O (z i)
    refine ⟨∏ i, X (.inr (i, l i)) ^ Γ.w a, (prod_lem_94 R O _ _ _).trans ?_⟩
    rw [max_eq_left (show aux_sym_9734 O (Sum.elim R.b z.uncurry ∘ .inl) ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b i)),
      one_pow, one_mul, map_prod, map_prod, ← prod_pow]
    exact prod_congr rfl fun i _ => (congrArg (· ^ _) (aux_sym_5331 R ok (h' i).1 O b m)).trans (by rw [p, map_pow, aeval_X, map_pow, pow_right_comm]; rfl)
  obtain ⟨t, ht⟩ : ∃ t : aux_sym_7787, (of fun J J' => c (.inr (.inr ⟨a, J, J'⟩))) *ᵥ aux_sym_4751 (P a) x = t • fun J => u z (.inr (.inr (some ⟨a, J⟩))) := by
    rcases isEmpty_or_nonempty (Fin m → Fin (Γ.r a)) with _ | ⟨⟨J₀⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    refine ⟨(∏ i, s i ^ (Γ.E + 1 + a)) * (aux_sym_8288 Γ (u z) a J₀ / u z (.inr (.inr (some ⟨a, J₀⟩)))), funext fun J => ?_⟩
    have aux_sym_7635 : u z (.inr (.inr (some ⟨a, J₀⟩))) * aux_sym_8288 Γ (u z) a J = u z (.inr (.inr (some ⟨a, J⟩))) * aux_sym_8288 Γ (u z) a J₀ :=
      sub_eq_zero.1 ((H z h').1 (.inr (.inr ⟨a, J₀, J⟩)))
    show _ = _ * _ * u z (.inr (.inr (some ⟨a, J⟩)))
    rw [mul_assoc, div_mul_eq_mul_div, mul_comm (aux_sym_8288 Γ _ a J₀), ← aux_sym_7635, mul_div_cancel_left₀ _ (n.2.2 _), aux_sym_8288, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_left_comm, aux_sym_10152, ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun i _ => by rw [ev, (h i).2.1]; exact aux_sym_22.aux_eq_lem_10476 (hom a _) _ _)
  have aux_sym_8407 : aux_decl_372 (aux_sym_212 R (Γ.w a) m (u z ∘ .inl)) ≤ (R.s + 1) * (δ ^ m : ℕ) * (R.s * (k' * U)) + m * (Γ.w a * U) := by
    rw [hu]
    refine (aux_le_lem_3903 (fun o : Option (Fin R.s) => o.elim 1 (fun i => (R.b i : aux_sym_7787)) ^ ((R.s + 1) * δ ^ m)) fun J : Fin m → Fin (M + 1) =>
      ∏ i, (fun x l => aux_sym_403 ((fun i => (R.b i : aux_sym_7787)) ∘ R.f l) x)^[m] (fun l => (z i l : aux_sym_7787)) (J i) ^ Γ.w a).trans (add_le_add ?_
        ((sum_le_lem_290 m fun i l => (fun x l => aux_sym_403 ((fun i => (R.b i : aux_sym_7787)) ∘ R.f l) x)^[m] (fun l => (z i l : aux_sym_7787)) l ^ Γ.w a).trans
          ((sum_le_card_nsmul _ _ (Γ.w a * U) fun i _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul]))))
    · rw [aux_eq_lem_15969, Nat.cast_mul, Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left ((option_sum_le_lem_4 _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans_eq
        (by rw [card_fin, nsmul_eq_mul]))) (by positivity)
    · obtain ⟨t, y, p, e⟩ := aux_eq_lem_9448 R ok m 1 (D.aux_sym_19 aux_sym_3558 (h' i).1)
      rw [aux_eq_lem_15969, e]
      exact mul_le_mul_of_nonneg_left ((aux_le_lem_2351 t y).trans (lw y p)) (Nat.cast_nonneg _)
  rw [Fintype.card_fin] at q
  refine (congrArg aux_decl_372 ht).trans_le ((aux_le_lem_2351 _ _).trans (le_trans (le_of_eq (congrArg aux_decl_372 (funext fun J => congrFun (hu z) _))) ((aux_lem_358 (Nat.cast_pos.2 (pow_pos
    (by omega) m)) (Nat.cast_le.2 (Nat.lt_pow_self two).le) (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (q.trans (add_le_add aux_sym_8407 le_rfl))).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (by linarith)) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ww) (zero_le_one.trans AuxNs51.one))))))
  exact_mod_cast (aux_decl_728 (j := 6) (aux_decl_548 (aux_decl_728 (aux_decl_118 (aux_decl_118 aux_decl_148 aux_decl_148) aux_decl_148) (wl a k' le_rfl))) (aux_decl_118 aux_decl_148 aux_decl_148) :
    (R.s + 1) * R.s * k' + Γ.w a + (R.s + 1) * k' ≤ T 7 k')

end
end AuxNs3345.P
