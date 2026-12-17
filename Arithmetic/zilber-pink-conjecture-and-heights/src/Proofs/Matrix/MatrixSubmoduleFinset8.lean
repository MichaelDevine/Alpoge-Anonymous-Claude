import Proofs.Matrix.MatrixSubmoduleLinearMapIff16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_6501
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)

variable {D : AuxStruct54}

theorem aux_lem_33123 {u u' : ℕ → aux_sym_5046 D.n ℤ} (h : aux_sym_7879 D u u') : aux_sym_7879 D u' u :=
  ⟨fun N N' a b => (h.aux_sym_6375 N N' a b).symm, fun N a x => (h.aux_sym_1028 N a x).symm, fun N a => (h.inv N a).symm⟩

theorem submodule_iff_lem_14 {t z : aux_sym_3583 D.n ℚ} : z ∈ D.aux_sym_5619 (Submodule.span ℚ {t}) ↔ ad D.L ℚ z *ᵥ t = 0 := by
  rw [aux_iff_lem_1823, aux_eq_lem_10312, neg_eq_zero]
  refine ⟨fun h => h t (Submodule.mem_span_singleton_self t), fun h x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [aux_sym_8511, smul_mulVec, h, smul_zero]

theorem aux_eq_lem_4819 (a b : aux_sym_3583 D.n ℤ) : aux_decl_12 D (aux_sym_7755 a) (aux_sym_7755 b) = (aux_decl_12 D a b : ℤ) := by
  simp [aux_decl_12, aux_sym_7755, aux_sym_9261, mulVec, dotProduct]

theorem aux_decl_177 (c2 : F.aux_sym_2246) (m0 : aux_sym_67) (k : K) (aux_sym_3262 : aux_sym_7836) (c1 : AuxNs335) (aux_sym_1771 : aux_sym_9258) (pc : aux_sym_5976) (aux_sym_1338 : auxDef_6274) (aux_sym_7413 : auxDef_10222) : aux_sym_1183 := by
  intro D C σ y u U t y₁ m aux_sym_1530 hw p
  obtain ⟨U', -, a1, a2, -, a3⟩ := aux_sym_1771 D (auxDef_13783 C) σ y y u U (c1 D C) m aux_sym_1530
  obtain ⟨u', aux_sym_4892, -⟩ := (m0 D (auxDef_13783 C) σ y y u m).1
  have aux_sym_1945 := aux_sym_7413 D C σ y u U m aux_sym_1530
  obtain rfl : U = U' := by
    have b := (k D u u' aux_sym_4892 _ _ ((k D u u' aux_sym_4892 U U' a1).2.1 U U aux_sym_1945).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x, hx, v, mv, aux_sym_6438⟩ := a3 y₁ hw
  have aux_sym_3836 : AuxNs339 v U U := fun N hN a ha => by
    obtain ⟨γ, hγ, e1, e2⟩ := aux_sym_6438 N hN
    obtain ⟨b, hb, aux_sym_7858⟩ := aux_sym_1945 N hN a ha
    refine ⟨γ.1 *ᵥ b, (c2 D U y γ hγ aux_sym_1530 e1).1.le ⟨_, hb, (aux_sym_122.aux_eq_lem_11509 _ _).symm⟩, fun i => ?_⟩
    rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
    refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
    · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
    · exact Finset.dvd_sum fun j _ => (aux_sym_7858 j).mul_left _
  obtain ⟨v', aux_sym_5312, -⟩ := (m0 D (auxDef_13783 C) σ y₁ x v mv).1
  obtain ⟨l1, aux_sym_1247, -⟩ := aux_sym_3262 D v v' aux_sym_5312
  have hd := fun a h => aux_sym_1338 D (auxDef_13783 C) σ y₁ x v a (pc D D C C) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (aux_sym_6513 _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', x, v, hx, mv, ⟨(l1 _ _ lt).2.2.2.1 U U aux_sym_3836 p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : AuxNs339 v (Submodule.span ℚ {aux_sym_7755 t}) (Submodule.span ℚ {aux_sym_7755 t'}) := aux_sym_1247 _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (aux_lem_33123 aux_sym_5312) _ _ ((k D v' v (aux_lem_33123 aux_sym_5312) U U ((k D v v' aux_sym_5312 U U aux_sym_3836).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' aux_sym_5312 _ _ d1).2.2.2.1).1).1
    have d3 : AuxNs339 v (U ⊓ D.aux_sym_5619 (Submodule.span ℚ {aux_sym_7755 t})) (U ⊓ D.aux_sym_5619 (Submodule.span ℚ {aux_sym_7755 t'}) ⊓ D.aux_sym_5619 (D.aux_decl_364 x)) :=
      aux_sym_1247 _ _ fun b hb => by
        have e := submodule_iff_lem_14.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 U U aux_sym_3836 hb.1, submodule_iff_lem_14.2 ?_⟩, (aux_iff_lem_372 hx.1).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have aux_sym_5663 := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' aux_sym_5312 _ _ d3).1)
    exact (aux_iff_lem_372 hx.1).1 (aux_sym_5663.ge ⟨ha, submodule_iff_lem_14.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [aux_eq_lem_4819, aux_eq_lem_4819] at this
    exact_mod_cast this.symm

end aux_sym_6671.aux_sym_2902.aux_sym_6501
