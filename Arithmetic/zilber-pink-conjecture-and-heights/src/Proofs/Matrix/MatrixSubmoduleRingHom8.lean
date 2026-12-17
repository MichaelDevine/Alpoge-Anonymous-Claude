import Proofs.Scheme.SchemeIntermediateFieldNumberField38
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankLe3
import Proofs.Matrix.MatrixSubmoduleLinearMapIff16

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs236
open Matrix Module aux_sym_6671 aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2902
open aux_sym_2832.aux_sym_7288 (aux_sym_638)

variable {D : AuxStruct54} {x y x' y' : aux_sym_3583 D.n ℝ} {U b : aux_sym_5898 D.n}

theorem aux_lem_405 (hb : D.Sub b) (hU : D.Sub U) (c : U ≤ D.aux_sym_5619 b) : D.Sub (b ⊔ U) := fun p hp q hq => by
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a', ha', z', hz', rfl⟩ := Submodule.mem_sup.1 hq
  rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_iff_lem_1823.1 (c hz') a ha, aux_eq_lem_10312 z a', aux_iff_lem_1823.1 (c hz) a' ha', neg_zero,
    add_zero, zero_add]
  exact Submodule.add_mem_sup (hb a ha a' ha') (hU z hz z' hz')

theorem aux_le_lem_1761 (aux_sym_10256 : F.aux_sym_3740) {t : aux_sym_3583 D.n ℤ} (nb : D.aux_sym_5787 b x) (p : AuxNs2409 D b t x) (hU : U ≤ D.aux_decl_364 x) : D.aux_sym_1508 U ≤ D.aux_sym_5619 b := by
  obtain ⟨-, -, ⟨a, ha, hz⟩, aux_sym_6833, am, -⟩ := aux_sym_10256 D b x nb
  have nm := (aux_sym_10256 D _ x (aux_lem_4423 am)).2.2.2.1
  have e : ad D.L ℝ a *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 := by
    have h1 : ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 := p.2 _ p.1 (aux_sym_6513 _)
    have h2 := aux_iff_lem_1689.1 hz _ (aux_sym_7515 p.1)
    rwa [aux_eq_lem_10312, aux_sym_6328, sub_mulVec, h1, zero_sub, neg_neg] at h2
  have le : D.aux_decl_364 x ≤ (b ⊓ D.aux_sym_5619 (D.aux_decl_364 x)) ⊔ D.aux_sym_5619 b := sInf_le ⟨aux_lem_405 (aux_lem_24833 nb nm).2.1 aux_sym_6833.2.1 fun z hz =>
      aux_iff_lem_1823.2 fun a ha => aux_iff_lem_1823.1 hz a ha.1, by
    rw [aux_eq_lem_6613]
    refine Submodule.mem_sup.2 ⟨a, aux_lem_33201.2 fun φ => ⟨aux_lem_33201.1 ha φ, (aux_sym_6501.aux_iff_lem_372 nb.1).2 (p.2 _ (aux_lem_33201.1 ha φ) ?_)⟩, _, hz,
      add_sub_cancel _ _⟩
    rw [← aux_eq_lem_3564, e]; exact funext fun _ => φ.map_zero⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, hm, m', hm', rfl⟩
  obtain ⟨a', ha', z', hz', e'⟩ := Submodule.mem_sup.1 (le (hU hm'))
  obtain ⟨a, ha, z, hz, e⟩ := Submodule.mem_sup.1 (le (hU hm))
  rw [← e', mulVec_add, aux_iff_lem_1823.1 ha'.2 m (hU hm), zero_add, ← e, aux_sym_5935, add_mulVec, aux_iff_lem_1823.1 hz' a ha.1, zero_add]
  exact aux_sym_6833.2.1 z hz z' hz'

theorem aux_sym_302 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_9828 : auxDef_11408) {t : aux_sym_3583 D.n ℤ} {N N' : ℕ} (tb : D.AuxNs458 b y) (lb : b ≤ D.aux_decl_364 y)
    (w : x ∈ D.aux_sym_179 b y) (p : AuxNs2409 D b t x) (h_step_23122 : D.AuxNs458 U x) (h_step_731 : U ≤ D.aux_decl_364 x) (ne : U ≠ ⊥) (aux_sym_3338 : D.AuxNs313 b N) (aux_sym_1596 : D.AuxNs313 U N') :
    D.AuxNs458 (b ⊔ U) y ∧ b ⊔ U ≤ D.aux_decl_364 y ∧ b < b ⊔ U ∧ D.AuxNs313 (b ⊔ U) (N * N') := by
  obtain ⟨aux_sym_4382, aux_sym_8738, -⟩ := (aux_sym_5655 D b y).2 tb
  replace aux_sym_4382 := aux_sym_4382 x w
  have c : U ≤ D.aux_sym_5619 b := ((aux_sym_5655 D U x).2 h_step_23122).2.1.ge.trans (aux_le_lem_1761 aux_sym_10256 aux_sym_4382.1 p h_step_731)
  have o : ∀ a ∈ b, ∀ z ∈ U, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ z = 0 := fun a ha z hz => by
    have := ((aux_sym_9828 D).2 x w.1).2.2 b aux_sym_8738 _ (aux_sym_7515 ha) _ (aux_sym_7515 (c hz))
    rw [aux_decl_12, aux_sym_122.aux_eq_lem_5730] at this
    exact_mod_cast this
  have aux_sym_7758 : D.AuxNs458 (b ⊔ U) x := ⟨⟨w.1, aux_lem_405 aux_sym_4382.1.2.1 h_step_23122.1.2.1 c, fun q hq => by
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
      rw [aux_eq_lem_16176, mulVec_add, aux_eq_lem_6613]
      exact Submodule.add_mem_sup (aux_sym_4382.1.2.2 a ha) (h_step_23122.1.2.2 z hz)⟩, fun V s h => sup_le
    (aux_sym_4382.2 V s ((inf_le_inf_right _ (aux_sym_2070.2 le_sup_left)).trans h))
    (h_step_23122.2 V s ((inf_le_inf_right _ (aux_sym_2070.2 le_sup_right)).trans h))⟩
  refine ⟨((aux_sym_5655 D _ x).2 aux_sym_7758).1 y ⟨tb.1.1, aux_sym_2070.2 le_sup_left (neg_sub x y ▸ neg_mem w.2)⟩,
    sup_le lb (h_step_731.trans (sInf_le ⟨(aux_lem_32166 tb.1.1).2.1, ?_⟩)), left_lt_sup.2 fun h => ne ?_, mul_pos aux_sym_3338.1 aux_sym_1596.1, fun a => ?_⟩
  · exact sub_add_cancel x y ▸ add_mem (aux_sym_2070.2 lb w.2) (aux_lem_32166 tb.1.1).2.2
  · exact le_bot_iff.1 fun z hz => aux_sym_122.aux_sym_5360 h_step_23122.1 hz fun q hq => o z (h hz) q hq
  · obtain ⟨p1, m1, aux_sym_9003⟩ := aux_sym_3338.2 a
    obtain ⟨p2, aux_sym_1112, aux_sym_6212⟩ := aux_sym_1596.2 a
    have e : aux_sym_7755 ((N' : ℤ) • p1 + (N : ℤ) • p2) = (N' : ℚ) • aux_sym_7755 p1 + (N : ℚ) • aux_sym_7755 p2 := by ext i; simp [aux_sym_7755]
    refine ⟨_, e ▸ Submodule.add_mem_sup (b.smul_mem _ m1) (U.smul_mem _ aux_sym_1112), fun q hq => ?_⟩
    obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
    have a1 := aux_sym_9003 r hr
    have a2 := aux_sym_6212 z hz
    have a3 := o _ m1 z hz
    have aux_sym_6438 := (aux_eq_lem_3627 _ _).trans (o r hr _ aux_sym_1112)
    rw [e]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, mulVec_add, dotProduct_add, smul_eq_mul, Nat.cast_mul] at a1 a2 ⊢
    linear_combination (N' : ℚ) * a1 + N * a2 - N' * a3 - N * aux_sym_6438

theorem aux_sym_6069 (re : auxDef_12687) (aux_sym_2767 : auxDef_1901) (m0 : aux_sym_67) (pt : normDef_19) (t1 : AuxNs475) (t2 : aux_sym_1183) (aux_sym_9222 : aux_sym_6445) (C : D.AuxNs171) :
    ∃ (κ : ℕ) (R : Set (aux_sym_3583 D.n ℝ)), (∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3, aux_sym_47 γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.AuxNs458 U y → D.AuxNs313 U X →
      ∃ x ∈ D.aux_sym_179 U y, ∃ t, AuxNs2409 D U t x ∧ ∃ Q : Finset (aux_sym_3583 D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.AuxNs1714 σ y y u → ∃ x' ∈ Q, ∃ v, C.AuxNs1714 σ x x' v := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose E aux_sym_2767 using fun P => aux_sym_2767 D P c c0
  choose κ aux_sym_9222 using fun P P' => aux_sym_9222 D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := aux_sym_6501.aux_sym_9357 D t
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, E P ≤ A := ⟨PP.sup fun P => ⌈E P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈E P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K, {y | ∃ P ∈ PP, D.aux_sym_22 P c y}, re, fun y ⟨P, hP, hr⟩ U X aux_sym_1530 de => ?_⟩
  obtain ⟨v, aux_sym_6589, aux_sym_2167⟩ := aux_sym_2767 P U y X hr aux_sym_1530.1 de
  obtain ⟨y₁, w, aux_sym_6069⟩ := t1 D t U y X v pt aux_sym_1530.1 ⟨de.1, aux_sym_2167⟩
  choose Q aux_sym_5078 hQ using fun P' => aux_sym_9222 P P' y U X (B * (A * X ^ 2) ^ 2) hr aux_sym_1530 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (aux_sym_6589 p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  refine ⟨y₁, w, _, aux_sym_6069, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ fun P' h => (aux_sym_5078 P').trans
    (Nat.pow_le_pow_right (by omega) (hK P hP P' h))).trans (aux_sym_6501.aux_lem_451 le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, aux_sym_6438⟩ := t2 D _ σ y u U _ y₁ mk aux_sym_1530 w aux_sym_6069
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (aux_sym_6438 ▸ tr) r'⟩, _, ((m0 D (auxDef_13783 C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem aux_lem_16043 (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) {γ : aux_sym_5527 D.n} (hγ : γ ∈ D.aux_sym_5807 3) {X : ℝ} : aux_sym_2733 D X y y' → aux_sym_2733 D X (aux_sym_47 γ y) y' := by
  rintro ⟨U, N, aux_sym_1530, le, de, hN, δ, hδ, w, hw, rfl⟩
  have aux_sym_1524 := (((lv D 3).1 γ).1 hγ).1
  obtain ⟨-, im, -, cm, t⟩ := aux_sym_6849 D D _ U y ((lv D 3).2 γ aux_sym_1524) aux_sym_1530.1
  rw [aux_sym_122.aux_eq_lem_9447] at im cm t
  exact ⟨_, N, t aux_sym_1530, (Submodule.map_mono le).trans cm.ge, aux_sym_122.aux_lem_17073 aux_sym_1524 de, hN, δ * γ⁻¹, mul_mem hδ (inv_mem hγ), _,
    im.le ⟨w, hw, rfl⟩, by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel_right]⟩

variable {C : D.AuxNs171} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}
theorem aux_eq_lem_1983 (h : σ (C.ζ 3) = C.ζ 3) (m : C.AuxNs1714 σ x x' u) : aux_sym_638 (C.θ 3 x') = fun i => σ (aux_sym_638 (C.θ 3 x) i) :=
  funext fun _ => (aux_sym_6501.aux_lem_26092 ((C.ex 3 σ three_pos dvd_rfl h).2 x x' u m (C.wf _ _ _ _ m).2.2.1).2.2 _ _).trans
    (map_div₀ σ _ _).symm

theorem aux_iff_lem_145 (hx : x ∈ D.X) (hy : y ∈ D.X) : aux_sym_638 (C.θ 3 y) = aux_sym_638 (C.θ 3 x) ↔ y ∈ aux_sym_1032 (D.aux_sym_5807 3) {x} := by
  have B := (C.base 3 three_pos dvd_rfl).1
  refine ⟨fun h => ?_, fun ⟨γ, hγ, _, e, e'⟩ => funext fun i => aux_sym_6501.aux_lem_26092 ((B.sep x hx y hy).2 ⟨γ, hγ, e ▸ e'⟩) _ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne x hx)
  replace hj : C.θ 3 x j ≠ 0 := hj
  have e : ∀ i, C.θ 3 x i / C.θ 3 x j = C.θ 3 y i / C.θ 3 y j := fun i => (congrFun h (i, j)).symm
  have aux_sym_3336 : C.θ 3 y j ≠ 0 := fun z => by
    have := e j
    rw [div_self hj, z, div_zero] at this
    exact one_ne_zero this
  obtain ⟨γ, hγ, e'⟩ := (B.sep x hx y hy).1 ⟨C.θ 3 y j / C.θ 3 x j, div_ne_zero aux_sym_3336 hj, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ aux_sym_3336]⟩
  exact ⟨γ, hγ, x, rfl, e'⟩

theorem aux_sym_6215 (m0 : aux_sym_67) (h : σ (C.ζ 3) = C.ζ 3) (hx : x ∈ D.X) (hy : y ∈ D.X) (e : aux_sym_638 (C.θ 3 y) = fun i => σ (aux_sym_638 (C.θ 3 x) i)) :
    ∃ u, C.AuxNs1714 σ x y u := by
  obtain ⟨z, u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 x hx
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (aux_iff_lem_145 (C.wf _ _ _ _ m).2.1 hy).1 (e.trans (aux_eq_lem_1983 h m).symm)
  exact ⟨_, ((m0 D (auxDef_13783 C) σ _ _ u m).2.2.1 γ hγ).1⟩

theorem aux_decl_445 (aux_sym_4629 : finrankDef_51) (m0 : aux_sym_67) (hK : K) (aux_sym_5630 : auxDef_10222) {S : aux_sym_10109} (aux_sym_4382 : D.AuxNs458 b x) (hy : y ∈ D.aux_sym_179 b x)
    (h : σ ((S.C D).ζ 3) = (S.C D).ζ 3) (m : (S.C D).AuxNs1714 σ x x u) (hy' : y' ∈ D.X)
    (e : aux_sym_638 ((S.C D).θ 3 y') = fun i => σ (aux_sym_638 ((S.C D).θ 3 y) i)) : y' ∈ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 b x) := by
  obtain ⟨V, -, aux_sym_741, fr, -, H⟩ := (aux_sym_4629 S D σ x x u m).2.2 b aux_sym_4382
  obtain ⟨u', wf, -⟩ := (m0 D (auxDef_13783 (S.C D)) σ x x u m).1
  have c := ((hK D u u' wf b b (aux_sym_5630 D _ σ x u b m aux_sym_4382)).2.1 b V aux_sym_741).1
  rw [inf_idem] at c
  have le : V ≤ b := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (fr ▸ (hK D u u' wf _ _ c).1))
  obtain ⟨z, hz, v, aux_sym_7331, -⟩ := H y hy
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (aux_iff_lem_145 hz.1 hy').1 (e.trans (aux_eq_lem_1983 h aux_sym_7331).symm)
  exact ⟨γ, hγ, _, ⟨hz.1, aux_sym_2070.2 le hz.2⟩, rfl⟩
end AuxNs1671.AuxNs236
