import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq21
import Proofs.Matrix.MatrixSubmoduleLinearMap10

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open aux_sym_6671 aux_sym_6671.L Matrix Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {D : AuxStruct54} {U V : aux_sym_5898 D.n} {y y' : aux_sym_3583 D.n ℝ} {γ : aux_sym_5527 D.n}
theorem aux_mem_lem_2429 (h : D.aux_sym_5787 U y) : ∀ a ∈ D.aux_decl_364 y, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U := by
  let N : aux_sym_5898 D.n :=
    { carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U}
      add_mem' := fun a b x u => by rw [aux_sym_5935, add_mulVec]; exact add_mem (a x u) (b x u)
      zero_mem' := fun x _ => by rw [aux_eq_zero_lem_1359, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a x u => by rw [aux_sym_8511, smul_mulVec]; exact U.smul_mem c (a x u) }
  suffices D.aux_decl_364 y ≤ N from fun a u => this u
  refine sInf_le (show D.Sub N ∧ y ∈ aux_sym_4713 N from ⟨fun a u b v x w => ?_, aux_lem_33201.2 fun φ x w => ?_⟩)
  · rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (v x w)) (v _ (u x w))
  · rw [← aux_eq_lem_3564]; exact aux_lem_33201.1 (h.2.2 x w) φ
theorem aux_eq_lem_9447 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_4062 (aux_sym_5088 γ) *ᵥ y = aux_sym_47 γ y := by
  have : aux_sym_4062 (aux_sym_5088 γ) = γ.1.map (Int.cast : ℤ → ℝ) := by ext i j; simp [aux_sym_4062, aux_sym_5088]
  rw [this]; rfl
theorem aux_subset_lem_219 (h : U ≤ V) : D.aux_sym_179 U y ⊆ D.aux_sym_179 V y := fun _ a => ⟨a.1, aux_sym_2070.2 h a.2⟩
variable (x : AuxStruct44)
include x
theorem aux_le_lem_10471 (h : D.aux_sym_5787 U y) (h' : D.aux_sym_5787 V y) (s : D.aux_sym_179 U y ⊆ D.aux_sym_179 V y) : D.aux_sym_5355 U y ≤ D.aux_sym_5355 (U ⊓ V) y :=
  ((x.aux_sym_5791 D U y h).2.1 _ (aux_lem_24833 h h') fun _ a => ⟨a.1, by rw [aux_eq_lem_7561]; exact ⟨a.2, (s a).2⟩⟩).1
theorem aux_lem_11270 (h : D.aux_sym_5787 U y) (h' : D.aux_sym_5787 V y) (s : D.aux_sym_5355 U y ≤ D.aux_sym_5355 (U ⊓ V) y) : D.aux_sym_179 U y ⊆ D.aux_sym_179 V y :=
  (((x.aux_sym_5791 D _ y (aux_lem_24833 h h')).2.1 U h (aux_subset_lem_219 inf_le_left)).2 s).ge.trans (aux_subset_lem_219 inf_le_right)
omit x in
theorem aux_le_lem_10185 (h : D.aux_sym_5787 U y) (h' : D.aux_sym_5787 V y) (s : D.aux_sym_5355 U y ≤ D.aux_sym_5355 (U ⊓ V) y) : aux_sym_4713 U ⊓ D.pp y ≤ aux_sym_4713 V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (aux_sym_2070.2 inf_le_left))
    (by rw [finrank_eq_lem_40 h, finrank_eq_lem_40 (aux_lem_24833 h h')]; omega)).ge.trans (inf_le_left.trans (aux_sym_2070.2 inf_le_right))
theorem aux_eq_lem_4146 (g : aux_sym_6671.auxDef_4889 D.L D.y₀ γ) (h : D.aux_sym_5787 U y) : D.aux_sym_5787 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) ∧
    aux_sym_47 γ '' D.aux_sym_179 U y = D.aux_sym_179 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) ∧ D.aux_sym_5355 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) = D.aux_sym_5355 U y ∧
    D.aux_decl_364 (aux_sym_47 γ y) = (D.aux_decl_364 y).map (aux_sym_5088 γ).mulVecLin ∧ (D.AuxNs458 U y → D.AuxNs458 (U.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y)) := by
  have := x.aux_sym_6849 D D _ U y ((x.lv D 1).2 γ g) h
  rwa [show (aux_sym_4062 (aux_sym_5088 γ)).mulVec = aux_sym_47 γ from funext (aux_eq_lem_9447 γ)] at this
theorem aux_lem_13846 (g : aux_sym_6671.auxDef_4889 D.L D.y₀ γ) (h : y ∈ D.X) : D.sd (aux_sym_47 γ y) = D.sd y := by
  obtain ⟨-, -, a, b, -⟩ := aux_eq_lem_4146 x g (aux_lem_4423 (aux_lem_32166 h))
  rw [AuxStruct54.sd, b, a]; rfl
omit x in
theorem aux_eq_lem_259 (γ : aux_sym_5527 D.n) (U : aux_sym_5898 D.n) : (U.map (aux_sym_5088 γ).mulVecLin).map (aux_sym_5088 γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show aux_sym_5088 γ⁻¹ * aux_sym_5088 γ = 1 from (aux_eq_lem_10532 (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem aux_lem_6083 (aux_sym_3763 : aux_sym_4730.auxDef_3040) (g : γ ∈ D.aux_sym_5807 3) (h : D.aux_sym_5787 U y) {n : ℕ} (d : D.AuxNs313 U n) : D.AuxNs313 (U.map (aux_sym_5088 γ).mulVecLin) n := by
  obtain ⟨v, aux_sym_6589⟩ := ((x.aux_sym_10256 D U y h).2.1 n).1 d
  exact ((x.aux_sym_10256 D _ _ (aux_eq_lem_4146 x (((x.lv D 3).1 γ).1 g).1 h).1).2.1 n).2 ⟨_, ((aux_sym_3763 D).choose_spec U y n v h aux_sym_6589).2.2 γ g⟩
theorem aux_lem_28735 (aux_sym_3763 : aux_sym_4730.auxDef_3040) (g : γ ∈ D.aux_sym_5807 3) {c : ℝ} (h : H.aux_sym_270 D y c) : H.aux_sym_270 D (aux_sym_47 γ y) c := by
  obtain ⟨U, X, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := h
  obtain ⟨-, -, -, aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_4146 x (((x.lv D 3).1 γ).1 g).1 a2.1
  exact ⟨_, X, fun e => a1 (by rw [← aux_eq_lem_259 γ U, e, Submodule.map_bot]), aux_sym_6691 a2, aux_sym_8407 ▸ Submodule.map_mono a3, aux_lem_6083 x aux_sym_3763 g a2.1 aux_sym_6438, aux_sym_6135⟩
theorem aux_lem_26717 (aux_sym_3763 : aux_sym_4730.auxDef_3040) (D : AuxStruct54) (N : ℕ) : ∃ N', ∀ (U V : aux_sym_5898 D.n) y, D.aux_sym_5787 U y → D.aux_sym_5787 V y → D.aux_sym_5787 (U ⊔ V) y →
    (∃ n ≤ N, D.AuxNs313 U n) → (∃ n ≤ N, D.AuxNs313 V n) → ∃ n ≤ N', D.AuxNs313 (U ⊔ V) n := by
  classical
  obtain ⟨c, PP, c0, hr⟩ := x.red D
  have f := PP.finite_toSet.biUnion fun P _ => (Set.finite_Iic N).biUnion fun n _ => x.find D P c n c0
  obtain ⟨N', hN⟩ := ((f.prod f).image fun p => if h : ∃ n, D.AuxNs313 (p.1 ⊔ p.2) n then h.choose else 0).bddAbove
  refine ⟨N', fun U V y a b s ⟨n, n1, aux_sym_6544⟩ ⟨m, m1, aux_sym_1112⟩ => ?_⟩
  obtain ⟨γ, g, P, p, r⟩ := hr y a.1
  have g' := (((x.lv D 3).1 γ).1 g).1
  have s' := (aux_eq_lem_4146 x g' s).1
  have e := (x.aux_sym_10256 D _ _ s').1
  have d := aux_lem_6083 x aux_sym_3763 (inv_mem g) s' e.choose_spec
  rw [aux_eq_lem_259] at d
  refine ⟨_, hN ⟨(U.map (aux_sym_5088 γ).mulVecLin, V.map (aux_sym_5088 γ).mulVecLin), ⟨Set.mem_biUnion p (Set.mem_biUnion n1 ⟨aux_lem_6083 x aux_sym_3763 g a aux_sym_6544, _, r, (aux_eq_lem_4146 x g' a).1⟩),
    Set.mem_biUnion p (Set.mem_biUnion m1 ⟨aux_lem_6083 x aux_sym_3763 g b aux_sym_1112, _, r, (aux_eq_lem_4146 x g' b).1⟩)⟩, ?_⟩, d⟩
  simp only [← Submodule.map_sup, dif_pos e]
theorem aux_le_lem_8964 (aux_sym_3763 : aux_sym_4730.auxDef_3040) (aux_sym_9828 : aux_sym_2902.auxDef_11408) (D : AuxStruct54) (N c : ℕ) : ∃ N', ∀ (U : aux_sym_5898 D.n) y y' t, D.aux_sym_5787 U y →
    D.aux_sym_179 U y ⊆ D.aux_sym_179 (D.aux_decl_364 y) y → y' ∈ D.aux_sym_179 U y → aux_sym_2902.AuxNs2409 D U t y' → (∃ n ≤ N, D.AuxNs313 U n) → H.aux_sym_270 D y' c →
      ∃ V, D.aux_sym_5787 V y ∧ D.aux_sym_179 V y ⊆ D.aux_sym_179 (D.aux_decl_364 y) y ∧ D.aux_sym_5355 U y < D.aux_sym_5355 V y ∧ ∃ n ≤ N', D.AuxNs313 V n := by
  obtain ⟨N', hN⟩ := aux_lem_26717 x aux_sym_3763 D (max N c)
  refine ⟨N', fun U y y' t h s w p ⟨n, n1, aux_sym_6544⟩ ⟨V, m, v0, v1, v2, v3, aux_sym_5719⟩ => ?_⟩
  have h' := aux_lem_1286 h w
  have nm := aux_lem_4423 (aux_lem_32166 h.1)
  have am := ((x.aux_sym_9088 D _ y).1 (aux_lem_32166 h.1)).1 y' (s w)
  have aux_sym_10539 : V ≤ D.aux_decl_364 y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.aux_sym_5787 (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, aux_sym_8407, b', aux_sym_6691, rfl⟩ := Submodule.mem_sup.1 hb
      rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_eq_lem_10312 a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b aux_sym_8407) (neg_mem (aux_mem_lem_2429 h' b' (v2 aux_sym_6691) a a1))))
        (add_mem (Submodule.mem_sup_left (aux_mem_lem_2429 h' a' (v2 a2) b aux_sym_8407)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' aux_sym_6691)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [aux_eq_lem_16176, mulVec_add, aux_eq_lem_6613]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.aux_sym_5787 (U ⊔ V) y := aux_lem_1286 k ⟨h.1, aux_sym_2070.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', aux_subset_lem_134 x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k ⟨n, le_max_of_le_left n1, aux_sym_6544⟩ ⟨m, le_max_of_le_right (by exact_mod_cast aux_sym_5719), v3⟩⟩
  · obtain ⟨a, a1, b, aux_sym_8407, rfl⟩ := Submodule.mem_sup.1 (aux_eq_lem_6613.le hz.1)
    rw [← neg_mem_iff, ← aux_eq_lem_12914 h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (aux_le_lem_10185 h nm (aux_le_lem_10471 x h nm s) ⟨aux_sym_10238 h.2.2 _ (aux_sym_10238 h.2.2 a a1), _, rfl⟩)
      (aux_sym_10238 nm.2.2 _ (aux_sym_10238 nm.2.2 b (aux_sym_2070.2 aux_sym_10539 aux_sym_8407)))
  · have e := ((x.aux_sym_5791 D U y' h').2.1 _ k (aux_subset_lem_219 le_sup_left)).2 (((aux_le_lem_1167 k' w.1).trans le).trans (aux_le_lem_1167 h' h.1))
    have aux_sym_7407 := ((x.aux_sym_5655 D V y').2 v1).2.2 U y' h' ((aux_subset_lem_219 le_sup_right).trans e.ge)
    have aux_sym_6077 := aux_iff_lem_1823.1 ((((aux_sym_9828 D).2 y' w.1).1 _).2 (p.2 _ p.1 (aux_sym_6513 _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := aux_sym_10238 (W := ⊥) (fun a ha => p.2 a (aux_sym_7407 ha) (aux_sym_6077 a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← aux_eq_lem_12914 w.1 hz.2, this, mulVec_zero]; exact zero_mem _
end

section
open aux_sym_2832 aux_sym_9078
variable {g r M : ℕ} {𝔩 𝔨 𝔪 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (a : AuxStruct182)
theorem aux_lem_6522 (l : aux_sym_3875) (𝔲 : Sub r) (h : ∀ A ∈ 𝔩, auxDef_2505 A) : 𝔩 ≤ (aux_decl_215 g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.aux_sym_1008 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, aux_sym_8407, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', aux_sym_6691, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) aux_sym_6691, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 aux_sym_8407 (by simp [aux_sym_2941])).trans (by simp [aux_sym_6869])⟩
theorem aux_le_lem_7238 (h : 𝔩 ≤ 𝔨) (T : aux_sym_3628 (g + r)) : aux_sym_5617 𝔩 T ≤ aux_sym_5617 𝔨 T := Submodule.span_mono (Set.image_mono h)
include a
theorem aux_iff_lem_1812 (h : aux_sym_2832.aux_sym_5787 𝔩 T) (h' : aux_sym_2832.aux_sym_5787 𝔨 T) : aux_sym_2832.aux_sym_179 𝔩 T ⊆ aux_sym_2832.aux_sym_179 𝔨 T ↔ aux_sym_5617 𝔩 T ≤ aux_sym_5617 𝔨 T := by
  obtain ⟨-, -, e, i, -⟩ := (a.l.fld_256 g r 𝔩 T h).2.2.2.1 𝔨 h'
  rw [i]
  show finrank ℂ (aux_sym_5617 𝔩 T) ≤ finrank ℂ (aux_sym_5617 (𝔩 ⊓ 𝔨) T) ↔ _
  rw [e]
  exact ⟨fun u => (Submodule.eq_of_le_of_finrank_le inf_le_left u).ge.trans inf_le_right, fun u => by rw [inf_eq_left.2 u]⟩
theorem aux_lem_15110 (h : aux_sym_2832.aux_sym_5787 𝔩 T) (h' : aux_sym_2832.aux_sym_5787 𝔨 T) (n : 𝔨 ≤ 𝔩.normalizer) (m : aux_sym_2832.aux_sym_5787 𝔪 T) (s : aux_sym_2832.aux_sym_179 𝔩 T ⊆ aux_sym_2832.aux_sym_179 𝔪 T)
    (s' : aux_sym_2832.aux_sym_179 𝔨 T ⊆ aux_sym_2832.aux_sym_179 𝔪 T) : aux_sym_2832.aux_sym_179 (𝔩 ⊔ 𝔨) T ⊆ aux_sym_2832.aux_sym_179 𝔪 T := by
  obtain ⟨-, -, e, -, i⟩ := (a.l.fld_256 g r 𝔩 T h).2.2.2.1 𝔨 h'
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := i n
  have aux_sym_5959 : finrank ℂ (aux_sym_5617 (𝔩 ⊔ 𝔨) T) + finrank ℂ (aux_sym_5617 (𝔩 ⊓ 𝔨) T) = finrank ℂ (aux_sym_5617 𝔩 T) + finrank ℂ (aux_sym_5617 𝔨 T) := aux_sym_4725
  have aux_sym_6145 := Submodule.finrank_sup_add_finrank_inf_eq (aux_sym_5617 𝔩 T) (aux_sym_5617 𝔨 T)
  rw [e] at aux_sym_5959
  exact (aux_iff_lem_1812 a aux_sym_7635 m).2 ((Submodule.eq_of_le_of_finrank_le (sup_le (aux_le_lem_7238 le_sup_left T) (aux_le_lem_7238 le_sup_right T)) (by omega)).ge.trans
    (sup_le ((aux_iff_lem_1812 a h m).1 s) ((aux_iff_lem_1812 a h' m).1 s')))
theorem aux_lem_6031 {𝔲 : Sub r} (aux_sym_4960 : aux_sym_7288.aux_sym_9860 𝔲) {γ : aux_sym_5458 (g + r)} (i : AuxNs3229 γ) {c : ℕ} (h : aux_sym_7288.auxDef_12950 𝔲 c T) : aux_sym_7288.auxDef_12950 𝔲 c (aux_sym_9078.aux_sym_47 γ.1 T) := by
  obtain ⟨𝔫, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := h
  obtain ⟨h_step_31483, c1⟩ := aux_exists_lem_379 a.G γ 𝔫
  obtain ⟨t1, -, t2⟩ := aux_lem_4573 a.G a.l i c1
  obtain ⟨aux_sym_9222, -, aux_sym_8421, -⟩ := t2 T n1.1
  have aux_sym_9739 := ((aux_lem_4573 a.G a.l i (aux_lem_30314 a.G a.l i 𝔲 n1.1)).2.2 T n1.1).2.2.1
  have aux_sym_7625 := ((aux_lem_4573 a.G a.l i ((a.l.fld_664 g r _ ((a.l.fld_164 g r).2.2.1 γ i).1).2.1 𝔲)).2.2 T n1.1).2.2.1
  refine ⟨h_step_31483, aux_sym_9222 n1, by rw [← aux_sym_8421, ← aux_sym_9739]; exact Set.image_mono aux_sym_6544, fun u => aux_sym_1186 fun Z z => ?_, t1 c aux_sym_9071⟩
  obtain ⟨Z', aux_sym_7014, aux_sym_619⟩ := aux_sym_7625.ge (u (aux_sym_8421.le ⟨Z, z, rfl⟩))
  rwa [← aux_sym_3653 a.G a.l i z.1, ← aux_sym_619, aux_sym_3653 a.G a.l i aux_sym_7014.1]
theorem aux_le_lem_6466 (g r N c : ℕ) : ∃ N', ∀ (𝔮 𝔫 h_step_15204 : Lie (g + r)) (𝔲 aux_sym_2540 : Sub r) T T', aux_sym_7288.aux_sym_9860 𝔲 → aux_sym_7288.aux_sym_9860 aux_sym_2540 → AuxNs386 𝔮 𝔫 h_step_15204 aux_sym_2540 → aux_decl_215 g 𝔲 ≤ 𝔫 → aux_sym_2832.aux_sym_7570 𝔮 T →
    aux_sym_2832.aux_sym_5787 𝔫 T → T' ∈ aux_sym_2832.aux_sym_179 𝔫 T → aux_sym_2832.aux_sym_7570 h_step_15204 T' → aux_sym_2832.aux_sym_179 𝔫 T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T) T → aux_sym_1601 𝔫 N → aux_sym_7288.auxDef_12950 aux_sym_2540 c T' →
      ∃ 𝔪, aux_sym_2832.aux_sym_5787 𝔪 T ∧ aux_decl_215 g 𝔲 ≤ 𝔪 ∧ aux_sym_2832.aux_sym_179 𝔪 T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T) T ∧ aux_sym_2832.aux_sym_5355 𝔫 T < aux_sym_2832.aux_sym_5355 𝔪 T ∧ aux_sym_1601 𝔪 N' := by
  obtain ⟨c₀, c0, red⟩ := a.G.red g
  obtain ⟨𝒩, f, hN⟩ := (a.l.aux_sym_3307 g r).2.1 c₀ (max N c) c0
  choose z hz using (a.l.aux_sym_3307 g r).1
  obtain ⟨N', b⟩ := ((f.prod f).image fun p => z (p.1 ⊔ p.2 ⊓ p.1.normalizer)).bddAbove
  refine ⟨N', fun 𝔮 𝔫 h_step_15204 𝔲 aux_sym_2540 T T' aux_sym_4960 h_step_49459 s u aux_sym_6480 n w h_step_52310 aux_sym_1573 sz ⟨𝔨, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ => ?_⟩
  have aux_sym_10759 := a.l.fld_256 g r
  have aux_sym_3740 := (a.l.fld_1691 g r).2.2
  obtain ⟨n', aux_sym_3055, aux_sym_2416⟩ := (aux_sym_10759 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.fld_558 g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := aux_lem_7420 a.l i
  have back : ∀ 𝔩, aux_sym_2832.aux_sym_5787 𝔩 T' → aux_sym_1601 𝔩 (max N c) → ∃ h_step_4254 ∈ 𝒩, ∃ h_step_32465, aux_sym_8668 (aux_sym_345 γ⁻¹.1) h_step_4254 h_step_32465 ∧ aux_sym_2832.aux_sym_5787 h_step_4254 (aux_sym_9078.aux_sym_47 γ.1 T') ∧
      aux_sym_2832.aux_sym_179 h_step_4254 (aux_sym_9078.aux_sym_47 γ.1 T') = aux_sym_9078.aux_sym_47 γ.1 '' aux_sym_2832.aux_sym_179 𝔩 T' ∧ ∀ 𝔲, aux_decl_215 g 𝔲 ≤ 𝔩 → aux_decl_215 g 𝔲 ≤ h_step_4254 := fun 𝔩 h z => by
    obtain ⟨h_step_24355, c1⟩ := aux_exists_lem_379 a.G γ 𝔩
    obtain ⟨t1, t2, aux_sym_9222⟩ := aux_lem_4573 a.G a.l i c1
    obtain ⟨h_step_4254, m, -, x1, aux_sym_9368, aux_sym_9616⟩ := (hN _ _ hr (t1 _ z)).2 ((aux_sym_9222 T' w.1).1 h)
    exact ⟨h_step_4254, m, _, (aux_exists_lem_379 a.G γ⁻¹ h_step_4254).choose_spec, x1, aux_sym_9368.trans (aux_sym_9222 T' w.1).2.2.1.symm, fun 𝔲 e => aux_sym_9616 𝔲 (t2 𝔲 e)⟩
  obtain ⟨h_step_7808, m1, -, -, x1, aux_sym_9368, aux_sym_9616⟩ := back 𝔫 n' (aux_lem_21235 sz (le_max_left _ _))
  obtain ⟨h_step_7430, aux_sym_1112, -, -, aux_sym_2778, y2, -⟩ := back 𝔨 aux_sym_5336 (aux_lem_21235 aux_sym_9236 (le_max_right _ _))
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
  refine ⟨𝔪, aux_sym_1323, t2 _ ((aux_sym_9616 _ u).trans le_sup_left), ?_, not_le.1 fun le => aux_sym_3657 ?_, aux_lem_21235 (t1 _ (hz _)) (b ⟨(h_step_7808, h_step_7430), ⟨m1, aux_sym_1112⟩, rfl⟩)⟩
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
end
end AuxNs1671
