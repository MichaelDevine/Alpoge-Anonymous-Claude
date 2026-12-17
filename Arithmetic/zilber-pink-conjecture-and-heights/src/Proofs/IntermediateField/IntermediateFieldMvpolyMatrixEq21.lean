import Proofs.General.AuxDefs62
import Proofs.MvPolynomial.MvpolyRingHomSubfield3

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open aux_sym_6671 AuxNs6218 aux_sym_9078.F Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}

theorem aux_eq_lem_1825 {n : ℕ} (γ δ : aux_sym_5527 n) (y : aux_sym_3583 n ℝ) : aux_sym_47 (δ * γ) y = aux_sym_47 δ (aux_sym_47 γ y) := by
  have : (δ * γ).1.map (Int.cast : ℤ → ℝ) = δ.1.map Int.cast * γ.1.map Int.cast := Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [aux_sym_47, this, mulVec_mulVec]
theorem aux_eq_lem_12840 {n : ℕ} (y : aux_sym_3583 n ℝ) : aux_sym_47 1 y = y := by
  have : (1 : aux_sym_5527 n).1.map (Int.cast : ℤ → ℝ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [aux_sym_47, this, one_mulVec]
theorem aux_sym_1759 (x : B.P r) : aux_sym_192 1 1 x = x := Prod.ext (aux_sym_2832.aux_sym_324 _) (aux_eq_lem_12840 _)
theorem aux_lem_29333 (a : AuxStruct182) {γ γ' : aux_sym_9078.aux_sym_5458 (g + r)} (h : aux_sym_2832.AuxNs3229 γ) (h' : aux_sym_2832.AuxNs3229 γ') (δ δ' : aux_sym_5527 B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    aux_sym_192 (γ' * γ) (δ' * δ) x = aux_sym_192 γ' δ' (aux_sym_192 γ δ x) := Prod.ext (aux_sym_2832.aux_sym_10662 a.G a.l h h' hx.1) (aux_eq_lem_1825 _ _ _)
theorem aux_lem_25809 (a : AuxStruct182) {γ : aux_sym_9078.aux_sym_5458 (g + r)} (h : aux_sym_2832.AuxNs3229 γ) (δ : aux_sym_5527 B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    aux_sym_192 γ⁻¹ δ⁻¹ (aux_sym_192 γ δ x) = x := by rw [← aux_lem_29333 a h (aux_sym_2832.aux_lem_7420 a.l h) _ _ hx, inv_mul_cancel, inv_mul_cancel, aux_sym_1759]
theorem aux_sym_10111 (lv : F.aux_sym_3085) (D : AuxStruct54) {M' : ℕ} (h : M' ∣ M) : D.aux_sym_5807 M ≤ D.aux_sym_5807 M' := fun γ u =>
  ((lv D M').1 γ).2 ⟨(((lv D M).1 γ).1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((((lv D M).1 γ).1 u).2 i j)⟩
theorem aux_mem_lem_2483 {W : Set (B.P r)} {x : B.P r} (h : x ∈ W) : x ∈ aux_sym_1032 M W := ⟨1, one_mem _, 1, one_mem _, x, h, (aux_sym_1759 x).symm⟩
theorem aux_subset_lem_64 {W W' : Set (B.P r)} (h : W ⊆ W') : aux_sym_1032 M W ⊆ aux_sym_1032 M W' := fun _ ⟨γ, a, δ, b, x, c, e⟩ => ⟨γ, a, δ, b, x, h c, e⟩
theorem aux_mem_lem_1600 (a : AuxStruct182) {W : Set (B.P r)} (hW : W ⊆ B.X r) {z : B.P r} (h : z ∈ aux_sym_1032 M W) : ∃ x ∈ W, x ∈ aux_sym_1032 M {z} ∧ z ∈ aux_sym_1032 M {x} :=
  let ⟨γ, u, δ, v, x, c, e⟩ := h
  ⟨x, c, ⟨γ⁻¹, inv_mem u, δ⁻¹, inv_mem v, z, rfl, by rw [e]; exact (aux_lem_25809 a (aux_sym_2832.aux_sym_9218 a.l u) δ (hW c)).symm⟩, γ, u, δ, v, x, rfl, e⟩
theorem aux_lem_19605 (a : AuxStruct182) {W : Set (B.P r)} (hW : W ⊆ B.X r) : aux_sym_1032 M (aux_sym_1032 M W) ⊆ aux_sym_1032 M W := by
  rintro _ ⟨γ, u, δ, v, _, ⟨γ', u', δ', v', x, c, rfl⟩, rfl⟩
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', x, c, (aux_lem_29333 a (aux_sym_2832.aux_sym_9218 a.l u') (aux_sym_2832.aux_sym_9218 a.l u) _ _ (hW c)).symm⟩
theorem aux_le_lem_6824 (a : AuxStruct182) {l : B.L r} {x : B.P r} (h : aux_sym_7570 l x) (u : aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1) : aux_sym_2974 𝔲 x ≤ l :=
  ⟨sup_le (h.1.aux_le_lem_7911 a.l) u, sInf_le ⟨h.2.2.1, h.2.2.2⟩⟩
theorem aux_eq_lem_825 (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) {γ : aux_sym_9078.aux_sym_5458 (g + r)} (h : aux_sym_2832.AuxNs3229 γ) {δ : aux_sym_5527 B.D.n} (h' : δ ∈ B.D.aux_sym_5807 3)
    {x : B.P r} (hx : x ∈ B.X r) : aux_sym_192 γ δ x ∈ B.X r ∧ aux_sym_192 γ δ '' aux_sym_179 (aux_sym_2974 𝔲 x) x = aux_sym_179 (aux_sym_2974 𝔲 (aux_sym_192 γ δ x)) (aux_sym_192 γ δ x) ∧
      aux_sym_5355 (aux_sym_2974 𝔲 (aux_sym_192 γ δ x)) (aux_sym_192 γ δ x) = aux_sym_5355 (aux_sym_2974 𝔲 x) x := by
  obtain ⟨η, -, -, t1, t2⟩ := (aux_sym_8424 g r B).1 γ h δ h'
  obtain ⟨l', -, -, -, aux_sym_9222⟩ := t2 (aux_sym_2974 𝔲 x)
  obtain ⟨-, -, aux_sym_8421, aux_sym_9739, aux_sym_7625⟩ := aux_sym_9222 x (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 aux_sym_4960 x hx).1).1
  rw [aux_sym_7625 𝔲 rfl] at aux_sym_8421 aux_sym_9739
  exact ⟨(t1 x hx).1, aux_sym_8421, aux_sym_9739⟩
theorem AuxNs6218.aux_sym_9112.move {l : B.L r} {h_step_15204 t} {x z : B.P r} {x'} (l1 : finrankDef_40) (h : aux_sym_9112 l h_step_15204 t x x') (hz : z ∈ aux_sym_179 l x) : aux_sym_9112 l h_step_15204 t z x' :=
  ⟨((((l1 g r B).2 l x).2 h.1).2.2.1 z hz).1, ⟨h.2.1.1, by simpa using sub_mem h.2.1.2 hz.1.2⟩, h.2.2.1,
    ⟨h.2.2.2.1.1, by simpa using sub_mem h.2.2.2.1.2 hz.2.2⟩, h.2.2.2.2⟩

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {aux_sym_1043 : Set A → Prop} (n1 : aux_sym_10678) (no : AuxStruct322 X 𝓕)
theorem aux_le_lem_1790 {W Z : Set A} (h : aux_sym_1043 Z) (s : W ⊆ Z) : aux_sym_3781 X 𝓕 aux_sym_1043 W ≤ dim X 𝓕 Z - dim X 𝓕 W :=
  sub_le_sub_right (by exact_mod_cast Nat.sInf_le (s := {n | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨Z, h, s, rfl⟩) _
include n1 no
theorem aux_eq_lem_8918 {W Z : Set A} (h : IsLeast {Z | aux_sym_1043 Z ∧ W ⊆ Z} Z) : aux_sym_3781 X 𝓕 aux_sym_1043 W = dim X 𝓕 Z - dim X 𝓕 W := by
  refine le_antisymm (aux_le_lem_1790 h.1.1 h.1.2) (sub_le_sub_right ?_ _)
  obtain ⟨Z', u, v, e⟩ := Nat.sInf_mem (s := {n | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, Z, h.1.1, h.1.2, rfl⟩
  exact_mod_cast ((n1 A X 𝓕 no).2.2.2.1 _ _ (h.2 ⟨u, v⟩)).trans e.le
theorem aux_le_lem_9893 (aux_sym_1043 : Set A → Prop) {V W₀ : Set A} (h : auxDef_14139 X 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ auxDef_1201 X 𝓕 aux_sym_1043 V W ∧ aux_sym_3781 X 𝓕 aux_sym_1043 W ≤ aux_sym_3781 X 𝓕 aux_sym_1043 W₀ := by
  have aux_sym_2926 : BddAbove (dim X 𝓕 '' {W | auxDef_14139 X 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ aux_sym_3781 X 𝓕 aux_sym_1043 W ≤ aux_sym_3781 X 𝓕 aux_sym_1043 W₀}) :=
    ⟨dim X 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 A X 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) aux_sym_2926
  refine ⟨W, aux_sym_2416, ⟨aux_sym_3055, aux_sym_9490, fun W' u v w => lt_of_le_of_lt aux_sym_4648 (not_le.1 fun z => ?_)⟩, aux_sym_4648⟩
  exact absurd (((n1 A X 𝓕 no).2.2.2.2 W aux_sym_3055).2 W' u v) (not_lt.2 ((le_csSup aux_sym_2926 ⟨W', ⟨u, aux_sym_2416.trans v.le, w, z⟩, rfl⟩).trans e.ge))
end

theorem AuxNs576.aux_eq_zero_lem_808 (G : aux_sym_2832.AuxStruct184) (k : aux_sym_2832.aux_sym_6675) (S : AuxNs576) {p : S.A} (hp : p ∈ S.X) : ∃ w ∈ S.aux_decl_322 aux_sym_4014 p, S.aux_sym_7125 w = 0 := by
  classical
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (S.model.ne p hp)
  obtain ⟨T, hT, h0⟩ := S.model.aux_sym_4076 p hp
  obtain ⟨e, he⟩ := G.f.fld_2587 (Finset.univ.image (aux_sym_138 S.θ c₀ p))
  have m : ∀ c, aux_sym_138 S.θ c₀ p c ∈ Subfield.closure ((Finset.univ.image (aux_sym_138 S.θ c₀ p) : Finset ℂ) : Set ℂ) := fun c =>
    Subfield.subset_closure (by simp)
  obtain ⟨x, x1, aux_sym_9368, L, f1, -, f2⟩ := he _ (aux_sym_138 S.θ c₀ p) c₀ 1 (∏ i ∈ T, MvPolynomial.X i) (div_self hc)
    ⟨⊥, inferInstance, by simp, fun c c' => IntermediateField.algebraMap_mem _ (⟨_, div_mem (m c') (m c)⟩ : Subfield.closure _)⟩
    (aux_sym_2832.prod_mem_of_complex_finset_lem_3 aux_sym_4014 T) (by
      simp only [map_prod, eval_X, aux_sym_138]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 h0 i hi) hc)
  have z : ∀ P, aux_sym_2832.Over aux_sym_4014 P → eval (aux_sym_138 S.θ c₀ p) P = 0 → eval x P = 0 := fun P o u => x1 P (Ideal.subset_span ⟨o, u⟩)
  have aux_sym_2648 : ∀ j (P : MvPolynomial S.κ ℂ), P.IsHomogeneous j → aux_sym_2832.Over aux_sym_4014 P → eval (S.θ p) P = 0 → eval x P = 0 := fun j P u o v =>
    z P o (by rw [aux_sym_2832.aux_lem_31831, aux_sym_2832.aux_lem_5346 u, v, mul_zero])
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_2832.ne_zero_of_mvpoly_complex_lem_4 (c₀ := c₀) S.model S.aux_decl_452
    (by
      have := z (MvPolynomial.X c₀ - 1) (aux_sym_2832.aux_iff_lem_10.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩) (by simp [aux_sym_138, show S.θ p c₀ ≠ 0 from hc])
      rwa [map_sub, eval_X, map_one, sub_eq_zero] at this)
    ⟨T, hT, by simpa only [map_prod, eval_X] using aux_sym_9368⟩ fun j P u o v => aux_sym_2648 j P u o (v p hp)
  refine ⟨w, ⟨aux_sym_3055, ?_⟩, (aux_sym_2832.iff_of_subfield_complex_lem_3 k.hRK (S.model.ne w aux_sym_3055)).2 fun c i => ?_⟩
  · rintro _ ⟨j, P, u, o, rfl⟩ v
    have := aux_sym_2648 j P u o v
    rw [← aux_sym_9490, aux_sym_2832.aux_lem_31831, aux_sym_2832.aux_lem_5346 u] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero aux_sym_2416))
  · have e1 : S.θ w i / S.θ w c = x i / x c := by rw [← aux_sym_9490]; exact (div_div_div_cancel_right₀ aux_sym_2416 _ _).symm
    have al : IsAlgebraic (⊥ : Subfield ℂ) (x i / x c) :=
      (IsAlgebraic.of_finite (⊥ : Subfield ℂ) (⟨_, f2 c i⟩ : L)).algebraMap
    rw [e1]
    exact aux_sym_2832.mem_of_subfield_complex_lem_15 (al.ringHom_of_comp_eq (Subfield.inclusion (bot_le (a := aux_sym_4014))) (RingHom.id ℂ) (RingHom.injective _) rfl)
end AuxNs1671
