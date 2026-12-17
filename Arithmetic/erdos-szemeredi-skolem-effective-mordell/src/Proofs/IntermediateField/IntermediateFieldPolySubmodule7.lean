module
public import Proofs.IntermediateField.IntermediateFieldPolyTrace3
public import Proofs.IntermediateField.IntermediateFieldPolyTrace6

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

theorem AuxNs1784.AuxNs5487.aux_lem_30547 {s : AuxNs1294} {φ A : Type} [Finite φ] [CommRing A] {t : AuxNs1784 s φ A}
    {c : AuxNs6733 s φ} (h : t.AuxNs5487 c) : primeDef_55 (t.aux_sym_69 c) (t.aux_sym_199 c) := by
  classical
  rcases isEmpty_or_nonempty φ with hφ | ⟨⟨f₀⟩⟩
  · exact ⟨0, fun p _ _ _ => ⟨1, one_ne_zero, fun f => (IsEmpty.false f).elim⟩⟩
  have := Fintype.ofFinite φ
  obtain ⟨D, hD⟩ := h.classes.sum_lem_68 h.base
  set K₀ := Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911 with hK₀
  refine ⟨s.σ.auxDef_1669 + c.A + 13 + D * (3 + K₀), fun p _ hp x₀ => ?_⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨m, j, hM, hj, hj', hmp⟩ := aux_le_lem_1351 (n := 4) (by norm_num) hp3
  have hg := s.σ.two_le
  let w : AuxNs175 s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  have hC : ∀ x : AuxNs2342 p A, Nonempty (aux_decl_720 (t.ringHomDef_94 x.aux_sym_269).base.core) := fun x =>
    (h.map x.aux_sym_269).base.core.aux_nonempty_lem_95 (aux_lem_32392 _ (by omega))
  let AuxStruct232 : ∀ x : AuxNs2342 p A, aux_decl_720 (t.ringHomDef_94 x.aux_sym_269).base.core := fun x => (hC x).some
  have hf : ∀ x : AuxNs2342 p A, submoduleDef_147 (aux_sym_1256.aux_sym_7932 p) (AuxStruct232 x).ξ 4 ≤
      Submodule.span (aux_sym_1256.aux_sym_7932 p) (Set.range ((t.ringHomDef_94 x.aux_sym_269).auxDef_5818 (AuxStruct232 x))) :=
    fun x =>
    (h.map x.aux_sym_269).base.submodule_le_lem_26 (AuxStruct232 x) (AuxNs175.aux_decl_324 s.σ.g s.σ.two_le)
  have hα : ∀ x : AuxNs2342 p A, ∀ f, AuxNs4556 (aux_sym_1256.aux_sym_7932 p) (AuxStruct232 x).ξ ((t.ringHomDef_94 x.aux_sym_269).auxDef_5818 (AuxStruct232 x))
      (fun a => if a = c.pivot then 1 else 0) ((t.ringHomDef_94 x.aux_sym_269).auxDef_13458 c (AuxStruct232 x) f) := fun x f =>
    (h.map x.aux_sym_269).aux_eq_lem_413 (AuxStruct232 x) f
  have hη : submoduleDef_147 (aux_sym_1256.aux_sym_7932 p) (AuxStruct232 x₀).ξ j ≤ Submodule.span (aux_sym_1256.aux_sym_7932 p)
      (Set.range fun a => (t.ringHomDef_94 x₀.aux_sym_269).base.auxDef_1122 (AuxStruct232 x₀) ⟨w, a⟩) :=
    (h.map x₀.aux_sym_269).base.submodule_le_lem_26 (AuxStruct232 x₀) w
  have h_step_42657 := (t.ringHomDef_94 x₀.aux_sym_269).base.aux_mem_lem_2194 (AuxStruct232 x₀) ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, c.pivot⟩
  have hδ : (if c.pivot = c.pivot then (1 : aux_sym_1256.aux_sym_7932 p) else 0) ≠ 0 := by simp
  obtain ⟨τ, a, aux_sym_8036⟩ := AuxNs4556.prod_ne_zero_of_submodule_lem
    ((t.ringHomDef_94 x₀.aux_sym_269).base.aux_lem_20657 (AuxStruct232 x₀))
    ((t.ringHomDef_94 x₀.aux_sym_269).base.aux_sym_5899 (AuxStruct232 x₀)) (n := 4) (m := m) (j := j) (by norm_num) hj hM (hf x₀)
    hη (hα x₀ f₀) h_step_42657 hδ
  let Φ : primeDef_94 p A := fun x => sumDef_32 (aux_sym_1256.aux_sym_7932 p) (AuxStruct232 x).ξ
    (((∏ n, (t.ringHomDef_94 x.aux_sym_269).auxDef_5818 (AuxStruct232 x) (τ n)) *
      (t.ringHomDef_94 x.aux_sym_269).base.auxDef_1122 (AuxStruct232 x) ⟨w, a⟩) • (t.ringHomDef_94 x.aux_sym_269).auxDef_13458 c (AuxStruct232 x) f₀ ^ p)
  refine ⟨Φ, aux_sym_8036, fun f => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, 8 * p = 8 * m + c.A + p + r := ⟨8 * p - (8 * m + c.A + p), by omega⟩
  choose Q h_step_56023 hQ using fun l => hD p f (c.line f l) (c.aux_sym_1865 f l) (c.sumDef_156 p f l τ ⟨w, a⟩)
  have aux_sym_5944 : t.classes.aux_sym_69 c.toAuxStruct161 t.base f ⊆ t.aux_sym_69 c f := fun z hz =>
    Set.mem_union_left _ (Set.mem_union_left _ hz)
  have h_step_21305 : ∀ z ∈ t.aux_sym_69 c f, aux_decl_236 p z ∈ submoduleDef_114 p (t.aux_sym_69 c f) 1 := fun z hz => aux_mem_lem_2674 hz
  have hcoeff : ∀ l, (Q l).coeff (p * (c.index f l + 1) - 1) ∈
      submoduleDef_114 p (t.aux_sym_69 c f) (D * (m + 1 + p + p * K₀ + 1)) := by
    intro l
    have hle : D * (∑ i, c.sumDef_156 p f l τ ⟨w, a⟩ i + 1) ≤ D * (m + 1 + p + p * K₀ + 1) :=
      Nat.mul_le_mul_left D (by have := c.card_sum_le_lem p f l τ ⟨w, a⟩; rw [← hK₀] at this; omega)
    by_cases hi : p * (c.index f l + 1) - 1 ≤ D * (∑ i, c.sumDef_156 p f l τ ⟨w, a⟩ i + 1)
    · exact aux_lem_8859 aux_sym_5944 (by omega) (((h_step_56023 l) _).1 hi)
    · rw [((h_step_56023 l) _).2 (by omega)]
      exact Submodule.zero_mem _
  refine ⟨aux_decl_236 p (t.base.aux_sym_4614 ^ c.ε f) ^ r * (∏ n, aux_decl_236 p (t.θ f (τ n))) *
      ∑ l, aux_decl_236 p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1), ?_, ?_⟩
  · have h1 : aux_decl_236 p (t.base.aux_sym_4614 ^ c.ε f) ^ r ∈ submoduleDef_114 p (t.aux_sym_69 c f) (r * 1) :=
      aux_lem_4412 (h_step_21305 _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _)))) r
    have h2 : ∏ n, aux_decl_236 p (t.θ f (τ n)) ∈ submoduleDef_114 p (t.aux_sym_69 c f) (∑ _n : Fin m, 1) :=
      prod_mem_lem_14 _ fun n _ => h_step_21305 _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨τ n, rfl⟩))
    have h3 : ∑ l, aux_decl_236 p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1) ∈
        submoduleDef_114 p (t.aux_sym_69 c f) (p * 1 + D * (m + 1 + p + p * K₀ + 1)) :=
      Submodule.sum_mem _ fun l _ =>
        aux_mem_lem_1003 (aux_lem_4412 (h_step_21305 _ (Set.mem_union_right _ ⟨l, rfl⟩)) p) (hcoeff l)
    refine aux_lem_8859 subset_rfl ?_ (aux_mem_lem_1003 (aux_mem_lem_1003 h1 h2) h3)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hN : D * (m + 1 + p + p * K₀ + 1) ≤ D * (3 + K₀) * p := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left D (by nlinarith)
    nlinarith
  · funext x
    have hx := (t.ringHomDef_94 x.aux_sym_269).base.aux_lem_20657 (AuxStruct232 x)
    have hmono := prod_mem_lem_32 (k := aux_sym_1256.aux_sym_7932 p) (x := (AuxStruct232 x).ξ) (n := 4) (j := j)
      (f := fun n => (t.ringHomDef_94 x.aux_sym_269).auxDef_5818 (AuxStruct232 x) (τ n))
      (fun n => (t.ringHomDef_94 x.aux_sym_269).base.aux_mem_lem_2194 (AuxStruct232 x) ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, τ n⟩)
      ((t.ringHomDef_94 x.aux_sym_269).base.aux_mem_lem_2194 (AuxStruct232 x) ⟨w, a⟩)
    have h4 : 4 * m + j + p = p * 4 + 1 := hM
    have h_step_5457 : (t.ringHomDef_94 x.aux_sym_269).aux_sym_199 c f = x.aux_sym_269 (t.aux_sym_199 c f) := by
      simp only [AuxNs1784.aux_sym_199, AuxNs1784.ringHomDef_94, AuxNs1848.ringHomDef_94, map_mul, map_pow]
    change sumDef_32 _ _ _ = _
    rw [AuxNs4556.eq_of_submodule_lem_33 hx h4 (hf x) (hα x f₀) (hα x f) hmono,
      (h.map x.aux_sym_269).coeff_sum_of_poly_lem_2 (AuxStruct232 x) f τ ⟨w, a⟩ (show 6 ≤ j by omega) (show j ≤ 9 by omega)
        (show 4 * m + j + p = p * 4 + 1 from hM) hr (fun l => hQ l x (AuxStruct232 x)), h_step_5457]
    have hL : ∀ z, aux_decl_236 p z x = x.aux_sym_269 z := fun _ => rfl
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, Finset.sum_apply, coeff_map, Pi.evalRingHom_apply, hL,
      map_pow]
    rfl

end aux_sym_5167.aux_sym_3096
