import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.Matrix.MatrixComplexCard
import Proofs.Matrix.MatrixSubmoduleLinearMapEq58

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs6568
open aux_sym_6671 Matrix aux_sym_6671.LT aux_sym_6671.LT.A aux_sym_6671.L Complex Submodule aux_sym_6671.AuxNs6498.AuxNs6648 aux_sym_6671.aux_sym_3000.MatrixSubmoduleNs17
variable {F G : Sc} {R : ℕ} {D : AuxStruct54} {c : aux_sym_3583 D.n ℝ} {𝔱 U : aux_sym_5898 D.n}

theorem aux_eq_lem_2068 (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) : D.aux_sym_5619 𝔱 = 𝔱 := Submodule.ext fun x => by
  rw [a x, AuxStruct54.aux_sym_5619]
  simp only [mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [aux_eq_lem_10312, neg_eq_zero]

theorem aux_decl_244 : aux_decl_38 (0 : aux_sym_3583 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem aux_sym_4055 (x y : aux_sym_3583 D.n ℚ) : aux_decl_38 (x + y) = aux_decl_38 x + aux_decl_38 y := funext fun _ => Rat.cast_add _ _
theorem aux_lem_420 (t : ℚ) (x : aux_sym_3583 D.n ℚ) : aux_decl_38 (t • x) = (t : ℂ) • aux_decl_38 x := funext fun _ => Rat.cast_mul _ _
theorem complex_le_lem_21 (h : aux_sym_5784 R U) : aux_sym_13 U ≤ span ℂ {x ∈ aux_sym_13 U | aux_sym_8288 R x} := aux_lem_4604.2 fun u m => by
  replace m := h m
  induction m using span_induction with
  | mem x p => exact subset_span ⟨aux_sym_8779.2 p.1, fun i => aux_sym_2284 (Rat.castHom ℂ) (p.2 i)⟩
  | zero => rw [aux_decl_244]; exact zero_mem _
  | add x y _ _ p q => rw [aux_sym_4055]; exact add_mem p q
  | smul t x _ p => rw [aux_lem_420]; exact smul_mem _ _ p

theorem aux_lem_1425 {V : aux_sym_5898 D.n} (h : U ≤ V) : aux_sym_13 U ≤ aux_sym_13 V := aux_lem_4604.2 fun _ m => aux_sym_8779.2 (h m)

theorem aux_sym_215 (r : complexDef_502 F) (sl : aux_sym_9112 R D.L) (b : AuxNs6498.aux_sym_6058 D c 𝔱) (aux_sym_9323 : aux_sym_5784 R 𝔱) {x : aux_sym_3583 D.n ℂ} (n : x ∉ aux_sym_13 𝔱)
    (e : ∀ h ∈ aux_sym_13 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ x = l • x) : ∃ s : ℂ, s ≠ 0 ∧ aux_sym_8288 (F R) (s • x) := by
  choose! l hl using e
  exact (r D R 𝔱 c (fun t => l (aux_decl_38 t)) x ⊤ sl b.1 (aux_eq_lem_2068 b.2.1) aux_sym_9323 n fun t m =>
    ⟨hl _ (aux_sym_8779.2 m), IntermediateField.mem_top⟩).2.imp fun s p => ⟨p.1, p.2.1⟩

theorem aux_sym_10276 (g : aux_sym_10637 F G) (r : complexDef_502 F) (aux_sym_9323 : aux_sym_8373 F) (b : AuxNs3992 R D c 𝔱) :
    (∀ U, AuxNs6498.finrankDef_2 c 𝔱 U → aux_sym_5784 (G R) U) ∧ {U | AuxNs6498.finrankDef_2 c 𝔱 U}.encard ≤ G R := by
  classical
  obtain ⟨sd, b, st, -⟩ := b
  have sl : aux_sym_9112 R D.L := ⟨sd.1, sd.2.1⟩
  have h := b.1
  have a := b.2.1
  obtain ⟨I, _, β, χ, e, s⟩ := aux_sym_9191 h a
  have y := aux_lem_1289.2 h.2.2
  have aux_sym_8905 : ∀ U, AuxNs6498.finrankDef_2 c 𝔱 U → ∀ y ∈ aux_sym_13 U, ∀ j, β.repr y j ≠ 0 → β j ∉ aux_sym_13 𝔱 → β j ∈ aux_sym_13 U := fun U u y m j d n =>
    aux_sym_357 β (fun k f => ((s j).resolve_left n k f).elim fun t g => ⟨_, _, e t, g, fun _ => aux_lem_9387
      (fun r r' w w' => aux_eq_lem_12169 (L := D.L) r w ▸ aux_sym_8779.2 (u.2.1 r r' w w')) t.2⟩) m d
  refine ⟨fun U u => ?_, ?_⟩
  · obtain ⟨V, v0, v1⟩ : ∃ V : aux_sym_5898 D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ V) ∧
        ∀ W : aux_sym_5898 D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W) → V ≤ W :=
      ⟨sInf {W | ∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W}, fun t p x q => mem_sInf.2 fun W w => w t p x q, fun W w => sInf_le w⟩
    have aux_sym_6786 := u.1.1.2.1
    have aux_sym_7407 := v1 U u.2.1
    have v2 : ∀ {t x}, t ∈ aux_sym_13 𝔱 → x ∈ aux_sym_13 U → B D.L t x ∈ aux_sym_13 V :=
      aux_lem_9387 fun r r' w w' => aux_eq_lem_12169 (L := D.L) r w ▸ aux_sym_8779.2 (v0 r r' w w')
    have aux_sym_638 : ∀ y ∈ aux_sym_13 U, ∀ j, β.repr y j ≠ 0 → β j ∉ aux_sym_13 𝔱 → β j ∈ aux_sym_13 V := fun y m j d n => by
      by_contra z
      refine n (aux_mem_lem_2449 a fun t p => ?_)
      have k := v2 (aux_sym_8779.2 p) (aux_sym_8905 U u y m j d n)
      have k' := e ⟨_, aux_sym_8779.2 p⟩ j
      rw [k'] at k ⊢
      rw [of_not_not fun o => z ((smul_mem_iff _ o).1 k), zero_smul]
    have s1 : aux_sym_5784 (F (F R)) V := (aux_sym_9323 D _ V V (sl.mono (aux_sym_4613 g.1 R))).1 (aux_lem_4604.2 (v1
      { carrier := {x | aux_decl_38 x ∈ span ℂ {x ∈ aux_sym_13 V | aux_sym_8288 (F R) x}}
        zero_mem' := by rw [Set.mem_setOf_eq, aux_decl_244]; exact zero_mem _
        add_mem' := fun p q => by rw [Set.mem_setOf_eq, aux_sym_4055]; exact add_mem p q
        smul_mem' := fun t _ p => by rw [Set.mem_setOf_eq, aux_lem_420]; exact smul_mem _ _ p }
      fun t p x q => show aux_decl_38 (ad D.L ℚ t *ᵥ x) ∈ span ℂ {x ∈ aux_sym_13 V | aux_sym_8288 (F R) x} from aux_lem_40 β fun j d => by
        have n : β j ∉ aux_sym_13 𝔱 := fun z => d (by
          rw [aux_eq_lem_12169, co β (e ⟨_, aux_sym_8779.2 p⟩), (smul_eq_zero.1 ((e ⟨_, aux_sym_8779.2 p⟩ j).symm.trans
            (aux_eq_zero_lem_615 a (aux_sym_8779.2 p) z))).resolve_right (β.ne_zero j), zero_mul])
        obtain ⟨k, aux_sym_5270, aux_sym_5336⟩ := aux_sym_215 r sl b st n fun t m => ⟨_, e ⟨t, m⟩ j⟩
        exact (smul_mem_iff _ aux_sym_5270).1 (subset_span ⟨smul_mem _ _ (aux_sym_638 _ (aux_sym_8779.2 (u.2.1 t p x q)) j d n), aux_sym_5336⟩)))
    have s2 := ((aux_sym_9323 D _ V V (sl.mono (up g.1 R 0 2))).2.2.2 s1).2.2.1
    have du : D.aux_sym_1508 V ≤ U := span_le.2 (by rintro _ ⟨x, p, x', q, rfl⟩; exact aux_sym_6786 x (aux_sym_7407 p) x' (aux_sym_7407 q))
    have aux_sym_7635 : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V ⊔ D.aux_sym_1508 V := fun x p v q => by
      obtain ⟨w, w', t, t', rfl⟩ := mem_sup.1 ((aux_sym_8779 (U := V ⊔ 𝔱)).1 (aux_lem_40 β fun j d => (em (β j ∈ aux_sym_13 𝔱)).elim
        (aux_lem_1425 le_sup_right ·) fun n => aux_lem_1425 le_sup_left (aux_sym_638 _ (aux_sym_8779.2 p) j d n)))
      rw [aux_sym_5935, add_mulVec]
      exact add_mem (mem_sup_right (subset_span ⟨w, w', v, q, rfl⟩)) (mem_sup_left (v0 t t' v (aux_sym_7407 q)))
    have aux_sym_4725 : U ≤ V ⊔ D.aux_sym_1508 V := u.1.2 _ (fun x p => sup_le (c := (V ⊔ D.aux_sym_1508 V).comap (ad D.L ℚ x).mulVecLin)
      (aux_sym_7635 x (sup_le aux_sym_7407 du p)) (span_le.2 (by
        rintro _ ⟨v, q, w, q', rfl⟩
        show ad D.L ℚ x *ᵥ ad D.L ℚ v *ᵥ w ∈ V ⊔ D.aux_sym_1508 V
        rw [aux_sym_211, aux_eq_lem_10312 v]
        exact add_mem (aux_sym_7635 _ (aux_sym_6786 x (sup_le aux_sym_7407 du p) v (aux_sym_7407 q)) w q') (neg_mem (aux_sym_7635 _ (aux_sym_6786 x (sup_le aux_sym_7407 du p) w (aux_sym_7407 q')) v q)))))
      fun w p => by
        rw [← neg_mem_iff, ← aux_eq_lem_12914 h.1 p.2, ← aux_lem_1289, aux_eq_lem_7569]
        exact aux_lem_1425 le_sup_left (v2 y (aux_lem_1289.2 (aux_sym_10238 u.1.1.2.2 w p.1)))
    exact aux_sym_4725.trans (sup_le (le_trans s1 (span_mono fun x p => ⟨aux_sym_7407 p.1, p.2.mono (g.aux_sym_333 R 2)⟩))
      (le_trans s2 (span_mono fun x p => ⟨du p.1, p.2.mono (g.aux_sym_333 R 3)⟩)))
  · have k : ∀ U U', AuxNs6498.finrankDef_2 c 𝔱 U → AuxNs6498.finrankDef_2 c 𝔱 U' → {j | β j ∈ aux_sym_13 U} = {j | β j ∈ aux_sym_13 U'} → U ≤ U' :=
      fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => by
        rw [← neg_mem_iff, ← aux_eq_lem_12914 h.1 b.2, ← aux_lem_1289, aux_eq_lem_7569]
        refine mem_comap.1 (aux_lem_40 β fun j d => mem_comap.2 ((em (β j ∈ aux_sym_13 𝔱)).elim (fun z => aux_eq_zero_lem_615 a y z ▸ zero_mem _) fun z => ?_))
        exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (aux_sym_8905 U u _ (aux_lem_1289.2 (aux_sym_10238 u.1.1.2.2 w b.1)) j d z))
    refine (Set.encard_le_encard_of_injOn (f := fun U => {j | β j ∈ aux_sym_13 U}) (Set.mapsTo_univ _ _) fun U u U' u' q =>
      (k U U' u u' q).antisymm (k U' U u' u q.symm)).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_set, ← Module.finrank_eq_card_basis β, Module.finrank_fin_fun]
    exact Nat.cast_le.2 ((AuxNs924.aux_sym_32 (Nat.le_add_left _ _) (sl.2.1.trans (Nat.le_add_right _ _))).trans
      ((aux_le_lem_6280 (k := 1) g.1 sl.1).trans (g.aux_sym_333 R 1)))

theorem aux_lem_17477 (g : aux_sym_10637 F G) (r : complexDef_502 F) (aux_sym_9323 : aux_sym_8373 F) : aux_sym_5127 G := by
  refine ⟨fun D c 𝔱 R b => ⟨(aux_sym_10276 g r aux_sym_9323 b).1, ENat.toNat_le_of_le_coe (aux_sym_10276 g r aux_sym_9323 b).2, ?_⟩,
    fun D c 𝔱 R b => (aux_sym_10276 g r aux_sym_9323 b).2⟩
  obtain ⟨sd, b, st, -⟩ := b
  obtain ⟨-, -, β, -, e⟩ := aux_sym_1168 D c 𝔱 b
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := exists_fun_fin_finrank_span_eq ℂ {z : aux_sym_3583 D.n ℂ | aux_sym_8288 (G R) z ∧
    (∀ h ∈ aux_sym_13 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : aux_sym_5046 D.n ℂ, aux_sym_10576 D.L g → (∀ h ∈ aux_sym_13 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : aux_sym_3583 D.n ℂ | _} = H at f f1 f2 aux_sym_2616
  have t : ⊤ ≤ span ℂ H := fun y _ => aux_lem_40 β fun j _ => (em (β j ∈ aux_sym_13 𝔱)).elim (fun z => span_mono (fun x p => hG.le
    ⟨p.2.mono (g.aux_sym_333 R 0), fun t m => ⟨0, (aux_eq_zero_lem_615 b.2.1 m p.1).trans (zero_smul _ _).symm⟩,
      fun g _ m => ⟨1, (m _ p.1).trans (one_smul _ _).symm⟩⟩) (complex_le_lem_21 st z)) fun z => by
    obtain ⟨k, aux_sym_5270, aux_sym_5336⟩ := aux_sym_215 r ⟨sd.1, sd.2.1⟩ b st z (e j).1
    exact (smul_mem_iff _ aux_sym_5270).1 (subset_span (hG.le ⟨aux_sym_5336.mono (g.aux_sym_333 R 1), fun t m => ((e j).1 t m).imp fun l o => by
      rw [mulVec_smul, o, smul_comm], fun g g1 g2 => ((e j).2 g g1 g2).imp fun l o => by rw [mulVec_smul, o, smul_comm]⟩))
  subst hG
  refine ⟨(Module.Basis.mk aux_sym_2616 (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]
end aux_sym_4729.aux_sym_5021.AuxNs6568
