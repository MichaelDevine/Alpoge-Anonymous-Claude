import Proofs.Scheme.SchemeIntermediateFieldNumberFieldLe4

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open aux_sym_9078 Matrix MvPolynomial AuxNs893 AuxNs893.aux_sym_220
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le aux_eq_lem_9873 aux_le_lem_7464 aux_le_lem_9176 aux_le_lem_6896 aux_sym_8093 aux_sym_10407)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_4269 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (aux_sym_10622 : complexDef_390) (go : auxDef_9242) (sp : auxDef_10148) (z : auxDef_2178) : mvpolySubgroupComplexDef_4 := by
  intro g r M hM hd Γ h1 hN V aux_sym_3048
  classical
  have H : AuxNs165 := ⟨G.f.fld_1768, G.f.fld_1605, l.aux_sym_1008, l.fld_164, l.fld_558, l.aux_sym_8447⟩
  have lv := aux_lem_22754 hM hd
  have aux_sym_6523 : AuxNs34 6 g M := lv.mono (by norm_num) le_rfl
  have aux_sym_1573 := (go g M aux_sym_6523).good
  have aux_sym_9404 := b.aux_sym_9596 g r M _ _ aux_sym_1573
  obtain ⟨⟨h_step_53088, md'⟩, -⟩ := b.aux_sym_4840 g r M _ _ aux_sym_1573
  obtain ⟨D, e, d1, d2⟩ := aux_lem_26175 l.fld_1691 aux_sym_9404 md'
  obtain ⟨aux_sym_4538, aux_sym_7769⟩ := eq_of_scheme_subgroup_lem G.f l.aux_sym_1008 l.fld_164 l.fld_558 l.aux_sym_8447 l.fld_1691 l.fld_664 l.fld_2226 k.fld_2122 b.hB1 b.aux_sym_9596 b.aux_sym_4840 b.aux_sym_10487 aux_sym_10622 aux_sym_1573 hM
    dvd_rfl D (sp g M aux_sym_6523 r ⊥ D) h1 hN
  obtain ⟨⟨𝒮, s1, s2⟩, aux_sym_7769⟩ := aux_sym_7769 V aux_sym_3048
  obtain ⟨e1, e2⟩ := eq_of_complex_lem_759 aux_sym_4538 D.aux_sym_1043
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨⟨{P | (∃ k, P.IsHomogeneous k) ∧ (fun T => eval (AuxNs893.aux_sym_6817 M T) P) ∈ 𝒮}, fun P h => h.1, s2.trans (Set.ext fun T =>
    and_congr_right fun _ => ⟨fun h P x => h _ x.2, fun h f x => ?_⟩)⟩, ?_⟩
  · obtain ⟨j, P, p1, -, rfl⟩ := s1 x
    simpa only [aux_eq_lem_5414] using h P ⟨⟨j, p1⟩, by simpa only [aux_eq_lem_5414] using x⟩
  rintro δ Dg aux_sym_4554 h0 ⟨K, _, 𝒢, aux_sym_5336, aux_sym_5555, aux_sym_10544⟩
  obtain ⟨ω, ⟨n1, aux_sym_6544, aux_sym_1186⟩, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := le_of_intermediate_field_number_field_lem_8 z lv D e d1 d2 h0 aux_sym_5336 aux_sym_5555
    (Z := up (aux_sym_10858 g r) (co M) (aux_sym_43 (M : ℚ)⁻¹) V) (Set.ext fun T => and_congr_right fun t => by
      rw [aux_sym_10544]
      refine ⟨fun ⟨p, hp, aux_sym_4847⟩ P x => ?_, fun h => ⟨aux_sym_43 (M : ℚ) T, ⟨(H.complex_eq_lem_593 _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := (aux_sym_5555 P x).1
        exact aeval_eq_zero_of_mvpoly_complex_lem_5 y aux_sym_4847 (aux_eq_lem_5414 M p ▸ hp.2 P x)
      · rwa [aux_eq_lem_5414, aux_sym_10883 (inv_mul_cancel₀ n)]
      · rw [aux_sym_10883 (inv_mul_cancel₀ n)]; exact aux_sym_10057 _)
  rw [e2] at aux_sym_3055 aux_sym_2416 aux_sym_9490
  have sub : {W | aux_sym_2832.auxDef_1201 (aux_sym_10858 g r) (aux_decl_776 Γ) (subgroupDef_45 Γ) V W} ⊆ (fun W' => aux_decl_443 (subgroupDef_14 Γ)
      {p ∈ aux_sym_10858 g r | aux_sym_43 (M : ℚ)⁻¹ p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := aux_sym_7769 W o; ⟨W', x, y.symm⟩
  refine ⟨(aux_sym_3055.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (aux_sym_3055.image _)).trans (Set.ncard_image_le aux_sym_3055)).trans aux_sym_2416) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, aux_sym_9616⟩, aux_sym_647⟩ := aux_sym_7769 W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, P, p1, p2, aux_sym_838, aux_sym_2364⟩ := mvpoly_complex_ne_zero_lem_42 (x := fun T => co M T ∘ c) (aux_sym_3055.subset (Set.sep_subset _ fun W' =>
      F.dim (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) W' = aux_sym_2832.dim (aux_sym_10858 g r) (aux_decl_776 Γ) W))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) aux_sym_3055).trans aux_sym_2416) fun W' h => by
        have := (aux_sym_9490 W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, P, le_trans (by exact_mod_cast p1) aux_sym_6544, p2, aux_sym_838, fun T t => ?_⟩
    obtain ⟨W', aux_sym_2778, y2, h_step_28263⟩ := aux_sym_647 T t
    rw [aux_eq_lem_5414]; exact aux_sym_2364 _ ⟨W', ⟨aux_sym_2778, h_step_28263⟩, y2⟩
  · obtain ⟨_, aux_sym_2778, 𝔥, T, y2, h_step_28263, rfl⟩ := (aux_sym_9490 W' x1).2
    obtain ⟨h_step_36266, aux_sym_9215, h_step_20990⟩ := aux_eq_lem_15521 H l.fld_1691 l.fld_2226 M y2
    refine ⟨_, aux_sym_9616 _ ⟨h_step_36266, _, aux_sym_9215, h_step_20990⟩ ?_, of_subgroup_lem_26 G l hM Γ y2 h_step_28263 aux_sym_1186⟩
    rw [aux_eq_lem_2055 H aux_sym_9404 (by rintro _ ⟨T, t, rfl⟩; rw [aux_sym_10883 (inv_mul_cancel₀ n)]; exact t.1), Set.image_image]
    simpa only [aux_sym_10883 (inv_mul_cancel₀ n), Set.image_id'] using aux_sym_2778
end aux_sym_2832.aux_sym_220
