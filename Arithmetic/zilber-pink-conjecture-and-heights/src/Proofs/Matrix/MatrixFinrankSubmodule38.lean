import Proofs.Scheme.SchemeMvpolyIdeal12
import Proofs.General.Subgroup5
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankLe3
import Proofs.Matrix.MatrixSubmoduleLinearMapIff16
import Proofs.MvPolynomial.MvpolyMatrixDet207
import Proofs.Matrix.MatrixSubmoduleLinearMap16
import Proofs.Matrix.MatrixSubmoduleSubgroupSubset

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10271
open Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 Set
open aux_sym_9078.F (aux_sym_4243)
variable {D : AuxStruct54} {U V W : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ}

def finrankDef_5 (S : aux_sym_10109) (D : AuxStruct54) : Prop := ∃ c : ℕ, ∀ y k, (S.C D).AuxStruct101 k y → D.aux_sym_3590 y → ∃ N, D.AuxStruct232 y N ∧ N ≤ (finrank ℚ k + 2) ^ c

theorem aux_sym_6990 (h : D.aux_sym_5787 U y) (h' : D.aux_sym_5787 V y) (l : V ≤ U) (m : D.aux_sym_5355 U y ≤ D.aux_sym_5355 V y) : aux_sym_4713 U ⊓ D.pp y ≤ aux_sym_4713 V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (aux_sym_2070.2 l)) (by rw [finrank_eq_lem_40 h, finrank_eq_lem_40 h']; omega)).ge.trans inf_le_left
theorem aux_le_lem_7687 (h : D.aux_sym_5787 U y) (t : D.AuxNs458 V y) (l : V ≤ U) (m : D.aux_sym_5355 U y ≤ D.aux_sym_5355 V y) : V ≤ aux_sym_6519 D U V := by
  have p := aux_sym_6990 h t.1 l m
  have i : ∀ v, v ∈ aux_sym_6519 D U V ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ v ∈ V := fun v => by simp [aux_sym_6519, Submodule.mem_iInf]
  refine (t.2 (V ⊓ aux_sym_6519 D U V) (fun a a1 b aux_sym_8407 => ⟨t.1.2.1 a a1.1 b aux_sym_8407.1, (i _).2 fun u c => ?_⟩) fun w a =>
    aux_eq_lem_7561.ge ⟨a.1, aux_lem_33201.2 fun φ => (i _).2 fun u c => ?_⟩).trans inf_le_right
  · rw [aux_sym_211]
    exact add_mem (t.1.2.1 _ ((i a).1 a1.2 u c) b aux_sym_8407.1) (t.1.2.1 a a1.1 _ ((i b).1 aux_sym_8407.2 u c))
  · rw [← eq_of_matrix_linear_map_lem_13, ← aux_eq_lem_11692]
    have n := aux_sym_10238 h.2.2 _ (h.2.2 u c)
    obtain ⟨a1, w, rfl : ad D.L ℝ y *ᵥ w = _⟩ := a
    have z : ad D.L ℝ (aux_sym_8218 u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ aux_sym_8218 u) *ᵥ y = 0 := by
      rw [aux_eq_lem_10312, mulVec_add, aux_eq_lem_12914 h.1 (x := ad D.L ℝ y *ᵥ aux_sym_8218 u) ⟨_, rfl⟩, add_neg_cancel, neg_zero]
    have j := aux_sym_211 (L := D.L) (aux_sym_8218 u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ aux_sym_8218 u) y w
    rw [z, aux_eq_zero_lem_1359, zero_mulVec, zero_add] at j
    have k := p ⟨aux_lem_13239 h.2.1 _ (add_mem (aux_sym_7515 c) n) _ (aux_sym_2070.2 l a1), _, j.symm⟩
    rw [Lie.aux_sym_1028, aux_sym_5935, add_mulVec] at k
    exact aux_lem_33201.1 ((add_mem_cancel_right (aux_lem_13239 t.1.2.1 _ (p ⟨n, _, rfl⟩) _ a1)).1 k) φ
theorem aux_sym_3801 (aux_sym_10256 : F.aux_sym_3740) (h : D.aux_sym_5787 U y) (t : D.AuxNs458 V y) (l : V ≤ U) (m : D.aux_sym_5355 U y ≤ D.aux_sym_5355 V y) (h' : D.aux_sym_5787 U x)
    (t' : D.AuxNs458 W x) (l' : W ≤ U) : W ≤ V := by
  have ir := mem_of_submodule_lem_51 (L := D.L) (U := U) (V := V) (W := aux_sym_4713 V) fun u a v b =>
    aux_sym_7515 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (aux_le_lem_7687 h t l m b) u) a)
  have n : D.aux_sym_5787 V x := ⟨h'.1, t.1.2.1, fun v b => by
    obtain ⟨a, a1, a2⟩ := (aux_sym_10256 D U x h').2.2.1
    have := aux_iff_lem_1689.1 a2 _ (aux_sym_7515 (l b))
    rw [aux_eq_lem_10312, neg_eq_zero, aux_sym_6328, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (aux_sym_7515 b)⟩
  exact t'.2 V t.1.2.1 ((inf_le_inf_right _ (aux_sym_2070.2 l')).trans (aux_sym_6990 h' n l ((aux_le_lem_1167 h h'.1).trans (m.trans (aux_le_lem_1167 n h.1)))))
theorem aux_eq_lem_8051 {Γ : Subgroup (aux_sym_5527 D.n)} {γ} (g : γ ∈ Γ) (S : Set (aux_sym_3583 D.n ℝ)) : aux_sym_1032 Γ (aux_sym_47 γ '' S) = aux_sym_1032 Γ S := Subset.antisymm
  (by rintro _ ⟨δ, a, _, ⟨z, b, rfl⟩, rfl⟩; exact ⟨δ * γ, mul_mem a g, z, b, (aux_sym_122.aux_sym_10662 _ _ _).symm⟩)
  (by rintro _ ⟨δ, a, z, b, rfl⟩; exact ⟨δ * γ⁻¹, mul_mem a (inv_mem g), _, ⟨z, b, rfl⟩, by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel_right]⟩)
theorem aux_mem_lem_492 {Γ : Subgroup (aux_sym_5527 D.n)} {γ} (g : γ ∈ Γ) {S : Set (aux_sym_3583 D.n ℝ)} (h : x ∈ aux_sym_1032 Γ S) : aux_sym_47 γ x ∈ aux_sym_1032 Γ S :=
  let ⟨δ, a, z, b, e⟩ := h; ⟨γ * δ, mul_mem g a, z, b, by rw [aux_sym_122.aux_sym_10662, e]⟩
theorem aux_lem_2655 (lv : F.aux_sym_3085) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (h : D.aux_sym_5787 U y) (a : x ∈ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y)) : ∃ V, D.aux_sym_5787 V x ∧
    aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 V x) = aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y) ∧ (D.AuxNs458 U y → D.AuxNs458 V x) ∧ ∀ N, D.AuxNs313 U N → D.AuxNs313 V N := by
  obtain ⟨γ, g, z, b, rfl⟩ := a
  have aux_sym_1524 := (((lv D 3).1 γ).1 g).1
  obtain ⟨c1, c2, -⟩ := aux_sym_122.aux_sym_79 lv aux_sym_6849 aux_sym_1524 (aux_lem_1286 h b)
  refine ⟨_, c1, by rw [← c2, aux_eq_lem_8051 g, aux_sym_122.aux_eq_lem_15017 b.2], fun t => ?_, fun N => aux_sym_122.aux_lem_17073 aux_sym_1524⟩
  have := (aux_sym_6849 D D _ U z ((lv D 3).2 γ aux_sym_1524) (aux_lem_1286 h b)).2.2.2.2 (((aux_sym_5655 D U y).2 t).1 z b)
  rwa [aux_sym_122.aux_eq_lem_9447] at this
theorem aux_lem_21528 {t} (h : D.aux_sym_5787 U y) (a : D.aux_sym_7570 V y) (l : U ≤ V) (m : D.aux_sym_5355 V y ≤ D.aux_sym_5355 U y) (p : AuxNs2409 D U t y) : D.aux_sym_3590 y := by
  refine (aux_iff_lem_1408 h.1).2 (eq_bot_iff.2 fun w b => neg_eq_zero.1 ?_)
  have c := (aux_sym_6501.aux_iff_lem_372 h.1).2 (p.2 _ p.1 (aux_sym_6513 _))
  have : ad D.L ℝ y *ᵥ w = 0 := aux_sym_10238 (W := ⊥) (U := U ⊓ D.aux_decl_364 y) (fun z e => p.2 z e.1 (aux_iff_lem_1823.1 c z e.2)) w
    (aux_eq_lem_7561.ge ⟨aux_sym_6990 (aux_lem_4423 a) h l m ⟨aux_sym_2070.2 (sInf_le a.2) b.1, b.2⟩, b.1⟩)
  rw [← aux_eq_lem_12914 h.1 b.2, this, mulVec_zero]

theorem finrank_le_lem_15 (re : auxDef_12687) (aux_sym_2767 : auxDef_1901) (m0 : aux_sym_67) (pt : normDef_19) (t1 : AuxNs475) (t2 : aux_sym_1183) (aux_sym_9222 : aux_sym_6445) (aux_sym_8421 : aux_sym_3388) (C : D.AuxNs171) (X : ℕ) :
    ∃ c : ℕ, ∀ y₀ k, C.AuxStruct101 k y₀ → ∃ γ ∈ D.aux_sym_5807 3, ∀ U, D.AuxNs458 U (aux_sym_47 γ y₀) → D.AuxNs313 U X → ∃ y₁ ∈ D.aux_sym_179 U (aux_sym_47 γ y₀), ∃ t k₁,
      AuxNs2409 D U t y₁ ∧ C.AuxStruct101 k₁ y₁ ∧ finrank ℚ k₁ ≤ finrank ℚ k * c := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose A aux_sym_2767 using fun P => aux_sym_2767 D P c c0
  choose κ aux_sym_9222 using fun P P' => aux_sym_9222 D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := aux_sym_6501.aux_sym_9357 D t
  refine ⟨PP.sup fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P', fun y₀ k hk => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk.1
  replace hk := (aux_sym_8421 D _ k y₀ hk).1 γ hγ
  refine ⟨γ, hγ, fun U aux_sym_1530 de => ?_⟩
  generalize aux_sym_47 γ y₀ = y at *
  obtain ⟨v, aux_sym_6589, aux_sym_2167⟩ := aux_sym_2767 P U y X hr aux_sym_1530.1 de
  obtain ⟨y₁, w, aux_sym_6069⟩ := t1 D t U y X v pt aux_sym_1530.1 ⟨de.1, aux_sym_2167⟩
  choose Q aux_sym_5078 hQ using fun P' => aux_sym_9222 P P' y U X (B * ⌈A P * X ^ 2⌉₊ ^ 2) hr aux_sym_1530 de
  have tr := hB v ⌈A P * X ^ 2⌉₊ fun p q => by exact_mod_cast (aux_sym_6589 p q).trans (Nat.le_ceil _)
  obtain ⟨k₁, i₁, d₁⟩ := (aux_sym_8421 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (aux_sym_8421 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, aux_sym_6438⟩ := t2 D _ σ y u U _ y₁ mk aux_sym_1530 w aux_sym_6069
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (aux_sym_6438 ▸ tr) r'⟩, _,
      ((m0 D (auxDef_13783 C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  exact ⟨y₁, w, _, k₁, aux_sym_6069, i₁, d₁.trans (Nat.mul_le_mul_left _ ((Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun P' _ => aux_sym_5078 P')).trans (Finset.le_sup 
      (f := fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P') hP)))⟩
theorem aux_sym_2354 {a b d e : ℕ} (d0 : 0 < d) (c : ℕ) : (a * d ^ e + b) ^ c ≤ (a + b) ^ c * d ^ (e * c) := by
  rw [pow_mul, ← mul_pow, add_mul]
  exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos d0 e)) _) c

def auxDef_11243 (S : aux_sym_10109) (D : AuxStruct54) : Prop := ∀ V, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 ((S.C D).θ 3)) V → {Q | aux_sym_9930 D.aux_sym_1043 V Q}.Finite
theorem aux_lem_14462 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (p2 : aux_sym_9078.F.aux_sym_3199) (aux_sym_838 : aux_sym_9078.F.aux_sym_7320) (a0 : schemeComplexDef) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759)
    (aux_sym_5655 : F.AuxNs5713) (aux_sym_9088 : F.AuxNs5361) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_1033 : F.auxDef_6035) (aux_sym_3939 : F.compactDef_3) (t0 : F.auxDef_4846) (re : auxDef_12687) (aux_sym_2767 : auxDef_1901) (al : auxDef_9491)
    (aux_sym_6407 : auxDef_13518) (sc : auxDef_10148) (aux_sym_6643 : G.iUnionDef_9) (ge : G.auxDef_11478) (m0 : aux_sym_67) (pt : normDef_19) (t1 : AuxNs475) (t2 : aux_sym_1183) (aux_sym_9222 : aux_sym_6445) (aux_sym_8421 : aux_sym_3388) (aux_sym_9739 : AuxNs81)
    (aux_sym_7625 : aux_sym_9099) (S : aux_sym_10109) (aux_sym_822 : finrankDef_5 S D) : auxDef_11243 S D := fun V v => by
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨s1, s2⟩ := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  replace al := al D 3 _ _ _ three_pos dvd_rfl B
  obtain ⟨𝒰, f, ge⟩ := ge D 3 _ _ _ three_pos dvd_rfl B V v
  have f' := f.biUnion (t := fun U => {W | ∃ y, D.aux_sym_5787 U y ∧ W ≤ U ∧ D.AuxNs458 W y ∧ D.aux_sym_5355 U y ≤ D.aux_sym_5355 W y}) fun U _ =>
    Set.Subsingleton.finite fun W ⟨x, a1, a2, a3, aux_sym_6438⟩ W' ⟨y, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ =>
      (aux_sym_3801 aux_sym_10256 aux_sym_8407 aux_sym_5404 aux_sym_6691 aux_sym_9087 a1 a3 a2).antisymm (aux_sym_3801 aux_sym_10256 a1 a3 a2 aux_sym_6438 aux_sym_8407 aux_sym_5404 aux_sym_6691)
  choose! X hX using fun (W : aux_sym_5898 D.n) (h : ∃ y, D.aux_sym_5787 W y) => (aux_sym_10256 D W _ h.choose_spec).1
  choose c pd using finrank_le_lem_15 re aux_sym_2767 m0 pt t1 t2 aux_sym_9222 aux_sym_8421 (S.C D)
  obtain ⟨M, hM⟩ := (f'.image fun W => X W + c (X W)).bddAbove
  obtain ⟨e, fl⟩ := aux_sym_6501.aux_sym_4696 (κ := Fin ((S.C D).r 3)) hζ
  obtain ⟨c₁, aux_sym_822⟩ := aux_sym_822
  obtain ⟨c₂, aux_sym_7625⟩ := aux_sym_7625 D
  refine a0 _ _ _ _ _ _ _ _ _ B.model (sc S D) (aux_sym_6407 D _ _ _ B) V v.1
    ⟨((e * M + 2) ^ c₁ + (M + 2)) ^ c₂, 1 * c₁ * c₂, fun Q q d x hx g => ?_⟩
  obtain ⟨U₂, y₂, h_step_23381, e₂⟩ := (s1 Q).1 q.1.1
  have ws : G.aux_sym_10315 D 3 Q := ⟨U₂, y₂, aux_lem_4423 h_step_23381, e₂⟩
  obtain ⟨U, u, y, n, i⟩ := ge Q (aux_lem_7003 n1 (aux_sym_6806 _ _ _ _ _ B.model).1 (aux_sym_6643 D 3 _ _ _ three_pos dvd_rfl B).1 ⟨⟨ws, q.1.2⟩, by
    rintro _ ⟨⟨U, y, n, rfl⟩, t⟩ l
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := closure_nonempty_iff.1 ⟨_, (aux_sym_1033 D).2.2 U₂ y₂ h_step_23381⟩
    obtain ⟨W, n', e', -⟩ := aux_lem_2655 lv aux_sym_5655 aux_sym_6849 n (l (e₂.ge (aux_sym_122.subset_of_subgroup_lem_4 _ _ aux_sym_7014)))
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := (aux_sym_9088 D W z).2 n'
    rw [((aux_sym_1033 D).2.1 z aux_sym_7014.1).1 aux_sym_619] at aux_sym_5555
    exact q.2 ⟨(s1 _).2 ⟨_, z, aux_sym_5336, by rw [← e', ((aux_sym_5791 D W z n').2.1 _ (aux_lem_4423 aux_sym_5336) fun w a =>
      ⟨a.1, aux_sym_2070.2 le_sup_left a.2⟩).2   (by omega)]⟩, t⟩ l⟩)
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := (aux_sym_5655 D U y).1 n
  have aux_sym_1855 : Q = aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 W y) := aux_sym_9490 ▸ i.1.2.antisymm (i.2 ⟨ws, subset_rfl⟩)
  have hm : X W + c (X W) ≤ M := hM ⟨W, mem_biUnion u ⟨y, n, aux_sym_3055, aux_sym_2416, ((aux_sym_5791 D U y n).2.1 W aux_sym_2416.1 aux_sym_9490.ge).1⟩, rfl⟩
  obtain ⟨d0, k, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_6987⟩ := fl d _ g
  obtain ⟨γ, hγ, pd⟩ := pd (X W) x k ⟨(AuxNs383.aux_sym_5238.aux_sym_9434.1 v.1).1 (q.1.2 hx), aux_sym_5336, aux_sym_5555, aux_sym_3657⟩
  obtain ⟨W', n', e', aux_sym_1530, de⟩ := aux_lem_2655 lv aux_sym_5655 aux_sym_6849 aux_sym_2416.1 (aux_mem_lem_492 hγ (aux_sym_1855.le hx))
  replace aux_sym_1530 := aux_sym_1530 aux_sym_2416
  replace de := de _ (hX W ⟨y, aux_sym_2416.1⟩)
  obtain ⟨y₁, a1, t, k₁, a2, a3, aux_sym_6438⟩ := pd W' aux_sym_1530 de
  generalize aux_sym_47 γ x = x' at *
  rw [← aux_sym_1855] at e'
  obtain ⟨δ, hδ, aux_sym_6682⟩ := (aux_sym_3939 D U₂ y₂ (aux_lem_4423 h_step_23381)).2 3 W' x' n' ((aux_sym_122.subset_of_subgroup_lem_4 _ _).trans (e'.trans e₂).le)
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_122.aux_sym_79 lv aux_sym_6849 (((lv D 3).1 δ).1 hδ).1 (aux_lem_4423 h_step_23381)
  rw [aux_sym_6691] at aux_sym_6682
  have le := ((aux_sym_5655 D W' x').2 aux_sym_1530).2.2 _ _ aux_sym_8407 aux_sym_6682
  have h_step_30564 := fun z (a : z ∈ D.aux_sym_179 W' x') => ((aux_sym_9088 D _ _).1 ⟨aux_sym_8407.1, aux_sym_8407.2.1, aux_sym_122.aux_mem_lem_127 h_step_23381.2.2⟩).1 z (aux_sym_6682 a)
  have m₃ := fun z (a : z ∈ D.aux_sym_179 W' x') => (((aux_sym_5791 D _ _ aux_sym_8407).1 z (aux_sym_6682 a)).2.trans aux_sym_5404).trans (al _ _ (aux_lem_4423 h_step_23381)).2.symm
  rw [← e₂] at m₃
  obtain ⟨N₁, c1, c2⟩ := aux_sym_822 y₁ k₁ a3 (aux_lem_21528 (aux_lem_1286 n' a1) (h_step_30564 _ a1) le (by
    rw [m₃ _ a1, ((aux_sym_5791 D _ _ n').1 _ a1).2, ← (al _ _ n').2, e']) a2)
  obtain ⟨p, p1, -, p2⟩ := gen p2 aux_sym_838 B.model (sc S D) aux_sym_5581 q.1.1
  obtain ⟨β, hβ, p₀, aux_sym_838, rfl⟩ := e'.ge p1
  have e₀ : D.aux_sym_3023 p₀ = Q := ((s2 p₀ aux_sym_838.1).1.2 ⟨q.1.1, e'.le (aux_sym_122.subset_of_subgroup_lem_4 _ _ aux_sym_838)⟩).antisymm (p2.ge.trans
    ((s2 _ ((AuxNs383.aux_sym_5238.aux_sym_9434.1 v.1).1 (q.1.2 p1))).1.2 ⟨(s2 p₀ aux_sym_838.1).1.1.1, aux_mem_lem_492 hβ (s2 p₀ aux_sym_838.1).1.1.2⟩))
  obtain ⟨N, aux_sym_10146, aux_sym_10046⟩ := aux_sym_7625 W' p₀ y₁ _ N₁ (aux_lem_1286 n' aux_sym_838) ((((aux_sym_5655 D W' x').2 aux_sym_1530).1 p₀ aux_sym_838).2 _ (aux_lem_32166 aux_sym_838.1).2.1
    ((inf_le_inf_right _ (aux_sym_2070.2 le)).trans (aux_sym_6990 (aux_lem_4423 (h_step_30564 _ aux_sym_838)) (aux_lem_4423 (aux_lem_32166 aux_sym_838.1)) (sInf_le (h_step_30564 _ aux_sym_838).2)
      (by rw [m₃ _ aux_sym_838, ← e₀]; exact (s2 p₀ aux_sym_838.1).2.1.le)))) ((aux_sym_122.aux_eq_lem_15017 aux_sym_838.2).ge a1) de c1
  refine ⟨N, aux_sym_10046.trans (le_trans (Nat.pow_le_pow_left ?_ _) (aux_sym_2354 d0 c₂)),
    e₀ ▸ ((s2 p₀ aux_sym_838.1).2.2 N).2 (((aux_sym_9739 D).2 p₀ aux_sym_838.1).2 N aux_sym_10146).2⟩
  have : N₁ ≤ (e * M + 2) ^ c₁ * d ^ (1 * c₁) := c2.trans (le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (aux_sym_6438.trans
    ((Nat.mul_le_mul aux_sym_6987 (show _ ≤ M by omega)).trans_eq (by ring))) 2) _) (aux_sym_2354 d0 c₁))
  omega

open AuxStruct23 in
theorem aux_sym_5807 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_7971 : aux_sym_9078.F.subgroupComplexDef_8) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (p2 : aux_sym_9078.F.aux_sym_3199) (lv : F.aux_sym_3085) (aux_sym_10622 : auxDef_4396) (aux_sym_9982 : auxDef_13616) (ho : complexContinuousNormDef_2) (aux_sym_6886 : auxDef_11677)
    (fr : AuxStruct23.auxDef_12162) (sp : AuxStruct23.auxDef_12418) (aux_sym_7584 : auxDef_12220) (S : aux_sym_10109) (h : ∀ D, auxDef_11243 S D) : auxDef_5437 := by
  suffices k : ∀ (D : AuxStruct54) Γ, AuxNs326 D.L D.y₀ Γ → ∀ V, auxDef_14139 D.L D.y₀ Γ V → {Q | aux_sym_9930 (AuxNs5216 D.L D.y₀ Γ) V Q}.Finite ∧
      ∀ T, AuxNs5216 D.L D.y₀ Γ T → T ⊆ V → ∃ Q, aux_sym_9930 (AuxNs5216 D.L D.y₀ Γ) V Q ∧ T ⊆ Q from
    fun n L J Γ m ar => ⟨aux_sym_7584 n L J Γ m ar, k ⟨n, L, J, m⟩ Γ ar⟩
  intro D Γ ar V v
  obtain ⟨Λ, g1, aux_sym_2187, le, aux_sym_4912, nm, c, c', n0, n', -, sp, e⟩ := aux_sym_6199 (D := D) n1 aux_sym_6806 p2 lv aux_sym_10622 aux_sym_9982 ho aux_sym_6886 fr sp
    ((S.C D).base 3 three_pos dvd_rfl).1 ar
  have s : ∀ Q, AuxNs5216 D.L D.y₀ Λ Q → aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Λ) Q := by
    rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_lem_13982 (D := D) ⟨b.1, a, b.2⟩
    exact (congrArg (fun W => aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Λ) (aux_sym_1032 Λ W)) aux_sym_5555).mpr (sp U x aux_sym_5336)
  have s2 : ∀ Q, AuxNs5216 D.L D.y₀ Γ Q ↔ ∃ T, AuxNs5216 D.L D.y₀ Λ T ∧ Q = aux_sym_9078.F.aux_decl_279 (fun γ : Γ => aux_sym_47 γ.1) ⊤ T := fun Q => by
    simpa only [aux_sym_4919 (D := D)] using aux_lem_31090 (D := D) le Q
  have aux_sym_6544 := (aux_sym_7971 _ _ (fun γ : Γ => aux_sym_47 γ.1) ⊤ D.X (aux_sym_3597 D Λ) (aux_sym_3597 D Γ) _ (fun Q => ∃ T, _ ∧ Q = _) n' c'.act c'.aux_sym_6762 c'.cl
    (fun T t γ g => AuxNs383.aux_sym_5238.aux_lem_12374 c'.act c'.aux_sym_6762 g t) (fun _ => Iff.rfl)
    ⟨fun _ t => t, fun W w => ⟨W, ⟨w, subset_rfl⟩, fun _ t => t.2⟩⟩).1
  refine ⟨aux_lem_31763 n1 n' c' s s2 (aux_lem_8199 n1 n' c s
    (fun Q => by simpa only [aux_sym_4919 (D := D)] using aux_lem_31090 (D := D) aux_sym_4912 Q) n0 ?_ (h D)) (e ▸ v.1), fun T => aux_lem_17793 n1 aux_sym_6544 fun Q q => ?_⟩
  · rintro _ ⟨U, a, b, rfl⟩ γ
    obtain ⟨U', a', e⟩ := aux_eq_lem_7843 (D := D) lv (aux_sym_2187 γ.2) a
    exact ⟨U', a', e ▸ b.image _, (aux_eq_lem_16542 nm (aux_sym_2187 γ.2) _).trans (congrArg _ e)⟩
  · obtain ⟨T, t, rfl⟩ := (s2 Q).1 q
    exact c'.aux_sym_60 (s T t)
end aux_sym_6671.aux_sym_10271
