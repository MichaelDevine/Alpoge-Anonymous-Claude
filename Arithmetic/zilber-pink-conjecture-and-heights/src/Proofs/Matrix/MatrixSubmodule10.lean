import Proofs.Matrix.MatrixRingHomComplex14
import Proofs.Complex.ComplexLe4
import Proofs.Matrix.MatrixFinrankSubmoduleMem5
import Proofs.NumberField.NumberFieldMvpolyPoly137
import Proofs.General.AuxLemmas1582

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs5435
open aux_sym_6671 aux_sym_6671.L Matrix Module AuxNs1671 aux_sym_2832 aux_sym_9078 aux_sym_2832.aux_sym_6390
open aux_sym_3620 (E)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem aux_lem_6016 {G X Y : ℕ} {𝔫 𝔨 : Lie G} (h : AuxNs4273 𝔫.toSubmodule X) (h' : AuxNs4273 𝔨.toSubmodule Y) (n : 𝔨 ≤ 𝔫.normalizer) :
    AuxNs4273 (𝔫 ⊔ 𝔨).toSubmodule (X + Y) := by
  let 𝔰 : Lie G := { 𝔫.toSubmodule ⊔ 𝔨.toSubmodule with
    lie_mem' := fun {x y} p q => by
      obtain ⟨a, a1, b, aux_sym_8407, rfl⟩ := Submodule.mem_sup.1 p
      obtain ⟨a', a2, b', aux_sym_6691, rfl⟩ := Submodule.mem_sup.1 q
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (𝔫.add_mem (𝔫.add_mem (𝔫.lie_mem a1 a2) ((𝔫.mem_normalizer_iff' _).1 (n aux_sym_6691) a a1))
        ((𝔫.mem_normalizer_iff _).1 (n aux_sym_8407) a' a2)) (𝔨.lie_mem aux_sym_8407 aux_sym_6691) }
  have e : 𝔫 ⊔ 𝔨 ≤ 𝔰 := sup_le (fun _ p => Submodule.mem_sup_left p) fun _ p => Submodule.mem_sup_right p
  refine le_trans (show _ ≤ 𝔫.toSubmodule ⊔ 𝔨.toSubmodule from e) (sup_le (h.trans (Submodule.span_mono fun _ k => ?_))
    (h'.trans (Submodule.span_mono fun _ k => ?_)))
  · exact ⟨(le_sup_left : 𝔫 ≤ 𝔫 ⊔ 𝔨) k.1, aux_sym_4484.mono k.2 (Nat.le_add_right _ _)⟩
  · exact ⟨(le_sup_right : 𝔨 ≤ 𝔫 ⊔ 𝔨) k.1, aux_sym_4484.mono k.2 (Nat.le_add_left _ _)⟩
theorem aux_sym_1564 (a : AuxStruct182) (l1 : aux_sym_9078.AuxNs382) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_10256 : aux_sym_9078.aux_sym_3740) (aux_sym_7014 : aux_sym_9078.AuxNs238) (aux_sym_2634 : aux_sym_9078.aux_sym_9301) {F : ℕ → ℕ} (aux_sym_8744 : aux_sym_4729.AuxStruct114 F) : auxDef_2329 F := by
  rintro g r N hB hg 𝔮 𝔫 h_step_15204 𝔲 aux_sym_2540 T T' aux_sym_4960 h_step_49459 s u aux_sym_6480 n w h_step_52310 aux_sym_1573 sz ⟨𝔨, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩
  replace hB : aux_sym_3620.aux_sym_6058 N := hB
  have n0 : 65536 ≤ N := hB
  obtain ⟨c₀, c1, c0, red⟩ := aux_sym_6662.aux_lem_8084 g N hB (by omega)
  obtain ⟨d1, -, -, -, aux_sym_6133, aux_sym_7310⟩ : AuxStruct245 g r (E 10 N) := aux_lem_5208 hB (by omega) (by omega) (aux_sym_3620.aux_le_lem_9176 (by decide) _)
  obtain ⟨f, pf, hN⟩ := le_of_card_lem_16 aux_sym_1247 a.l.aux_sym_1008 a.l.fld_164 a.l.aux_sym_8447 a.l.fld_664 a.l.fld_2166 g r _ d1 (aux_exists_lem_393 l1 aux_sym_1247 aux_sym_10256 aux_sym_7014 aux_sym_2634 a.l.aux_sym_1008 a.l.fld_164 a.l.fld_558 a.l.aux_sym_8447
    a.l.fld_1691 a.l.fld_664 a.l.fld_2166 g r c0 _ (hB.E 1) (aux_sym_3620.aux_sym_8093 1 (by omega)) (aux_sym_3620.aux_sym_8093 1 (by omega)) c1 (E 10 N) (aux_sym_3620.aux_eq_lem_9873 9 1 N).le)
  obtain ⟨fn, aux_sym_2030, hn⟩ := matrix_exists_of_card_lem (aux_sym_6975 (g + r)) _ aux_sym_6133 aux_sym_7310
  have K := of_card_lem_71 _ _ aux_sym_7310
  have b := (aux_sym_3620.aux_sym_302 hB ((aux_sym_360.mono (j := 90) (pf.add (K.comp ((K.comp pf).add (aux_sym_2030.comp pf))))).val (.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 10 N))).mono).trans
    ((aux_le_lem_10503 (by omega) (by omega)).trans ((aux_le_lem_6523 (m := 1) (by omega) N).trans (aux_sym_8744.le N)))
  have aux_sym_10759 := a.l.fld_256 g r
  have aux_sym_3740 := (a.l.fld_1691 g r).2.2
  obtain ⟨n', aux_sym_3055, aux_sym_2416⟩ := (aux_sym_10759 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.fld_558 g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := aux_lem_7420 a.l i
  have back : ∀ 𝔩, aux_sym_2832.aux_sym_5787 𝔩 T' → aux_sym_1601 𝔩 N → ∃ h_step_4254 : Lie (g + r), AuxNs4273 h_step_4254.toSubmodule (f N) ∧ ∃ h_step_32465, aux_sym_8668 (aux_sym_345 γ⁻¹.1) h_step_4254 h_step_32465 ∧ aux_sym_2832.aux_sym_5787 h_step_4254 (aux_sym_9078.aux_sym_47 γ.1 T') ∧
      aux_sym_2832.aux_sym_179 h_step_4254 (aux_sym_9078.aux_sym_47 γ.1 T') = aux_sym_9078.aux_sym_47 γ.1 '' aux_sym_2832.aux_sym_179 𝔩 T' ∧ ∀ 𝔲, aux_decl_215 g 𝔲 ≤ 𝔩 → aux_decl_215 g 𝔲 ≤ h_step_4254 := fun 𝔩 h z => by
    obtain ⟨h_step_24355, c1⟩ := aux_exists_lem_379 a.G γ 𝔩
    obtain ⟨t1, t2, aux_sym_9222⟩ := aux_lem_4573 a.G a.l i c1
    obtain ⟨h_step_4254, m, -, x1, aux_sym_9368, aux_sym_9616⟩ := (hN _ _ _ hr (t1 _ z) ((aux_sym_9222 T' w.1).1 h)).2
    exact ⟨h_step_4254, m, _, (aux_exists_lem_379 a.G γ⁻¹ h_step_4254).choose_spec, x1, aux_sym_9368.trans (aux_sym_9222 T' w.1).2.2.1.symm, fun 𝔲 e => aux_sym_9616 𝔲 (t2 𝔲 e)⟩
  obtain ⟨h_step_7808, m1, -, -, x1, aux_sym_9368, aux_sym_9616⟩ := back 𝔫 n' sz
  obtain ⟨h_step_7430, aux_sym_1112, -, -, aux_sym_2778, y2, -⟩ := back 𝔨 aux_sym_5336 aux_sym_9236
  have u1 : aux_decl_215 g aux_sym_2540 ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (aux_sym_3740 T n.1).2.2.2.2.2 𝔲 aux_sym_4960 |>.1
  have am' := am.aux_lem_26489.1 (aux_sym_1573 w)
  have aux_sym_10673 := ((aux_sym_10759 _ T (am.aux_sym_9307 a.l)).2.1 T' (aux_sym_1573 w)).2.1
  have km : aux_sym_2832.aux_sym_179 𝔨 T' ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T) T' := aux_sym_5555.trans (by
    rw [aux_sym_2974, sup_comm]
    exact aux_lem_15110 a ((aux_sym_3740 T' w.1).2.2.2.2.2 aux_sym_2540 h_step_49459).2.1 ((aux_sym_3740 T' w.1).1.aux_sym_9307 a.l) (aux_lem_6522 a.l aux_sym_2540 (aux_sym_3740 T' w.1).1.2.1) (am'.aux_sym_9307 a.l)
      ((aux_subset_lem_45 u1 _).trans (by rw [aux_sym_3055, aux_sym_10673]; exact aux_sym_1573)) (aux_subset_lem_45 (am'.aux_le_lem_7911 a.l) _))
  have aux_sym_2375 : aux_sym_2832.aux_sym_5787 (h_step_7430 ⊓ h_step_7808.normalizer) (aux_sym_9078.aux_sym_47 γ.1 T') ∧ aux_sym_2832.aux_sym_179 h_step_7430 (aux_sym_9078.aux_sym_47 γ.1 T') ⊆ aux_sym_2832.aux_sym_179 (h_step_7430 ⊓ h_step_7808.normalizer) (aux_sym_9078.aux_sym_47 γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.fld_1691 g r).2.1
    have ap := (p2 _ x1.1).1.aux_lem_23197 a.l x1
    obtain ⟨e1, e2, -⟩ := (aux_sym_10759 h_step_7430 _ aux_sym_2778).2.2.2.1 _ (ap.aux_sym_9307 a.l)
    rw [← inf_assoc, inf_eq_left.2 (show h_step_7430 ≤ 𝔭 from fun A h => (p1 A).2 (aux_sym_2778.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono aux_sym_5555).trans (((aux_lem_4573 a.G a.l i (aux_lem_30314 a.G a.l i aux_sym_2540 w.1)).2.2 T' w.1).2.2.1.le.trans (aux_subset_lem_45 (sup_le (ap.aux_le_lem_7911 a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (aux_sym_9616 _ u1 h))) ((aux_sym_9616 _ u1).trans h_step_7808.le_normalizer)
  have aux_sym_1793 := (((aux_sym_10759 h_step_7808 _ x1).2.2.2.1 _ aux_sym_2375.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := aux_exists_lem_379 a.G γ⁻¹ (h_step_7808 ⊔ h_step_7430 ⊓ h_step_7808.normalizer)
  obtain ⟨t1, t2, aux_sym_9222⟩ := aux_lem_4573 a.G a.l i' c1
  obtain ⟨aux_sym_8421, -, aux_sym_9739, -⟩ := aux_sym_9222 _ x1.1
  rw [aux_sym_3653 a.G a.l i w.1] at aux_sym_8421 aux_sym_9739
  have up : ∀ 𝔩, aux_sym_9078.aux_sym_47 γ.1 '' aux_sym_2832.aux_sym_179 𝔩 T' ⊆ aux_sym_2832.aux_sym_179 (h_step_7808 ⊔ h_step_7430 ⊓ h_step_7808.normalizer) (aux_sym_9078.aux_sym_47 γ.1 T') → aux_sym_2832.aux_sym_179 𝔩 T' ⊆ aux_sym_2832.aux_sym_179 𝔪 T' :=
    fun 𝔩 h Z z => aux_sym_9739.le ⟨_, h ⟨Z, z, rfl⟩, aux_sym_3653 a.G a.l i z.1⟩
  have s1 := up 𝔫 (aux_sym_9368.ge.trans (aux_subset_lem_45 le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (aux_sym_2375.2.trans (aux_subset_lem_45 le_sup_right _)))
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := (aux_sym_10759 𝔪 T' (aux_sym_8421 aux_sym_1793)).2.1 T (s1 (aux_sym_3055.ge (aux_mem_lem_1481 _ n.1)))
  refine ⟨𝔪, aux_sym_1323, t2 _ ((aux_sym_9616 _ u).trans le_sup_left), ?_, not_le.1 fun le => aux_sym_3657 ?_, aux_lem_21235 (t1 _ (aux_lem_23249
    (aux_lem_6016 m1 (aux_lem_6833 ((aux_lem_18467 aux_sym_1112).aux_decl_208 (hn _ _ m1))) inf_le_right))) b⟩
  · obtain ⟨h_step_6904, c2⟩ := aux_exists_lem_379 a.G γ (aux_sym_2974 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (aux_lem_4573 a.G a.l i c2).2.2 T' w.1
    have := aux_lem_15110 a x1 aux_sym_2375.1 inf_le_right (r1 (am'.aux_sym_9307 a.l)) (by rw [aux_sym_9368, ← r2, aux_sym_3055, aux_sym_10673]; exact Set.image_mono aux_sym_1573)
      ((aux_subset_lem_45 inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [aux_sym_1492, ← aux_sym_10673, ← aux_sym_9739]
    rintro _ ⟨Z, aux_sym_7014, rfl⟩
    obtain ⟨Z', aux_sym_619, rfl⟩ := r2.ge (this aux_sym_7014)
    rwa [aux_sym_3653 a.G a.l i aux_sym_619.1]
  · have e1 := aux_le_lem_9442 a.l n' (aux_sym_8421 aux_sym_1793) s1
    have e2 := ((aux_sym_10759 𝔪 T' (aux_sym_8421 aux_sym_1793)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.fld_1646 g r _ _ _ 𝔲 aux_sym_2540 T T' s u aux_sym_6480 w h_step_52310).2.2]
    exact Set.subset_inter ((s2.trans e2).trans aux_sym_3055.le) (aux_sym_5555.trans (aux_subset_lem_45 (sup_le (h_step_52310.aux_le_lem_7911 a.l) (s.le.2.2.2.trans inf_le_left)) _))

end AuxNs5875.AuxNs5435
