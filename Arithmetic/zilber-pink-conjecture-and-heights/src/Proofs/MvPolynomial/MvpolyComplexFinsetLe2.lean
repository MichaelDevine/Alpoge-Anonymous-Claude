import Proofs.Matrix.MatrixSubmoduleSubgroupDefs2
import Proofs.MvPolynomial.MvpolyComplex9
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff18
import Proofs.Matrix.MatrixDetSubgroupNeZero3

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.U
open aux_sym_6671 aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_9538 MvPolynomial Set aux_sym_4729.K
open aux_sym_3620 (AuxNs6792)

theorem aux_le_lem_7717 {R : ℕ} (b : aux_sym_6058 R) : (aux_decl_436 0 b).aux_sym_326 20 ≤ A 1 R := by
  have k : ∀ j, (aux_decl_436 0 b).aux_sym_326 j ≤ ack 5 (R + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((aux_decl_436 0 b).aux_decl_289 j).trans_le ((ack_mono_right 4 i).trans_eq (ack_succ_succ 4 _).symm)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 19 ≤ R from le_trans (by decide) b)
  refine (k 20).trans ((ack_mono_right 5 ?_).trans_eq (ack_succ_succ 5 (r + 18)).symm)
  exact le_trans (by simp only [ack_two]; omega) (ack_mono_left (r + 18) (show 2 ≤ 6 by omega))
theorem aux_lem_14855 (v : aux_sym_6649) (ch : auxDef_11976) (fx : aux_sym_3620.aux_sym_4831) : complexDef_396 := fun D C b c _ _ _ _ g N _ _ _ _ aux_sym_3750 V w => by
  have B := (C.base 3 three_pos dvd_rfl).1
  have h := aux_sym_862 v B
  obtain ⟨d, d0, d1, d2, d3⟩ := aux_sym_6412.aux_sym_7086 (Γ := D.aux_sym_5807 3) v.lv v.fr v.ho h.g1
  obtain ⟨k, aux_sym_5336, -, aux_sym_5270, aux_sym_5555, -, aux_sym_4002⟩ := N.bs
  refine ⟨?_, fun δ ⟨T, t, e⟩ => ?_⟩
  · obtain ⟨T, t, e⟩ := w
    obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, AuxNs2025 D.L D.y₀ (D.aux_sym_5807 3) k f},
      ∀ B, AuxNs564 D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    exact ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  obtain ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_3750 δ V ⟨{P | aux_sym_3620.AuxNs781 univ δ P ∧ ∀ y ∈ V, eval (C.θ 3 y) P = 0}, fun _ => And.left, Subset.antisymm
    (fun y u => ⟨(e.le u).1, fun P p => p.2 y u⟩) fun y u => e.ge ⟨u.1, fun f i G j => by
      obtain ⟨n, l, o⟩ := t f i
      obtain ⟨φ, ⟨a1, a2, a3⟩, a⟩ := d2 f n o
      obtain ⟨P, p1, p2⟩ := aux_sym_4002 n (φ ^ k) ⟨pow_mem (aux_mem_lem_2278 v.nu a1 a3) k, aux_lem_18473 a2 k⟩
      refine (mul_eq_zero.1 ((a y G j).trans (pow_eq_zero_iff aux_sym_5270.ne' |>.1 ((p2 y u.1).trans (u.2 P ⟨⟨⟨n, l, p1⟩, fun _ => trivial⟩,
        fun x s => ?_⟩))))).resolve_right (pow_ne_zero _ (d0 y G j))
      obtain ⟨H, r⟩ := d1 x (e.le s).1
      exact (p2 x (e.le s).1).symm.trans (pow_eq_zero_iff aux_sym_5270.ne' |>.2 ((a x H r).symm.trans
        (mul_eq_zero_of_left ((e.le s).2 f i H r) _)))⟩⟩
  have g' : aux_sym_6058 (c δ + b) := g.trans le_add_self
  have : aux_sym_2733 (aux_decl_436 0 g') k 0 := ⟨aux_sym_5336.trans le_add_self⟩
  have : aux_sym_2733 (aux_decl_436 0 g') (C.r 3) 0 := ⟨N.r.trans le_add_self⟩
  have : aux_sym_2733 (aux_decl_436 0 g') (c δ) 0 := ⟨le_self_add⟩
  have z : k * (1 + (aux_decl_436 0 g').aux_sym_326 2 ^ AuxNs893.A.aux_sym_2730 (Fintype.card (Fin (C.r 3)))) ≤ A 1 (c δ + b) := by
    rw [AuxNs893.A.aux_sym_2730]
    exact (aux_sym_5 (aux_decl_436 0 g') _ 20).trans (aux_le_lem_7717 g')
  unfold AuxNs5 auxDef_1201 aux_sym_3781 dim aux_decl_20 auxDef_14139
  rw [show aux_sym_223 D.L D.y₀ (aux_sym_5807 D.L D.y₀ 3) = _ from h.e]
  refine ⟨aux_sym_3055, (Nat.cast_le.1 aux_sym_2416).trans ((aux_sym_5 (aux_decl_436 0 g') _ 20).trans (aux_le_lem_7717 g')), fun W o => ⟨W, ?_, ⟨o.1, subset_rfl⟩, fun _ u _ => u.2⟩⟩
  obtain ⟨𝒢, aux_sym_1323, aux_sym_1492⟩ := AuxNs893.A.aux_sym_1960 fx B.model o.1 (ω := (aux_decl_436 0 g').aux_sym_326 2) (aux_sym_5 _ _ _) fun i => let ⟨_, P, a, p⟩ := aux_sym_9490 W o i
    ⟨P, p.1, aux_sym_3755.aux_lem_24547 p.2.1 ((Nat.cast_le.1 a).trans (aux_sym_5 _ _ _)), p.2.2⟩
  refine ⟨{f | (∃ n ≤ A 1 (c δ + b), AuxNs2025 D.L D.y₀ (D.aux_sym_5807 3) n f) ∧ ∀ y ∈ W, ∀ G, AuxNs564 D.L D.y₀ y G → f G = 0},
    fun _ => And.left, Subset.antisymm (fun y u => ⟨(aux_sym_1492.le u).1, fun f p => p.2 y u⟩) fun y u => aux_sym_1492.ge ⟨u.1, fun P p => ?_⟩⟩
  obtain ⟨⟨n, l, m⟩, -⟩ := aux_sym_1323 P p
  obtain ⟨S, s1, s2⟩ := B.model.aux_sym_4076 y u.1
  have x : ∀ y, eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) = (∏ i ∈ S, C.θ 3 y i) * eval (C.θ 3 y) P := fun y => by simp
  have a : aux_sym_4778 D (D.aux_sym_5807 3) (k * (1 + n)) fun y => eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) := fun γ i y j => by
    have := (IsHomogeneous.prod S X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul m
    rw [← Finset.card_eq_sum_ones, N.one S s1] at this
    rw [pow_mul, ← aux_eq_lem_10476 this]
    exact congrArg (eval · _) (funext fun l => (aux_sym_5555 l).2 γ i y j)
  obtain ⟨f, f1, f2⟩ := d3 _ _ (mvpoly_eval_mem_of_complex_lem_3 B.aux_sym_5811 _).1 a (aux_sym_6412.aux_sym_554 v.lv ch v.nu three_pos B s1 (mvpoly_eval_mem_of_complex_lem_3 B.aux_sym_5811 P).2 a x)
  obtain ⟨G, j⟩ := d1 y u.1
  have := u.2 f ⟨⟨_, (Nat.mul_le_mul_left k (Nat.add_le_add_left l 1)).trans z, f1⟩, fun t i H r => by
    rw [f2 t H r, x, (aux_sym_1492.le i).2 P p, mul_zero, zero_div]⟩ G j
  rw [f2 y G j, x, div_eq_zero_iff, mul_eq_zero] at this
  exact (this.resolve_right (pow_ne_zero _ (d0 y G j))).resolve_left s2

end aux_sym_4729.U
