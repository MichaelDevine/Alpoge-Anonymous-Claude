import Proofs.MvPolynomial.MvpolyMatrix5
import Proofs.MvPolynomial.MvpolyMatrixSubfield5

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open aux_sym_9078 Matrix MvPolynomial AuxNs893 AuxNs893.aux_sym_220
open aux_sym_2832.aux_sym_604 (auxDef_3406 auxDef_9234 aux_sym_4123)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_18179 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (aux_sym_10622 : complexDef_390) (go : auxDef_9242) (sp : auxDef_10148) (z : auxDef_3406) : mvpolySubgroupComplexDef_5 := by
  intro g r M hM hd Γ h1 hN V aux_sym_3048 δ 𝒢 aux_sym_5555 aux_sym_10544
  classical
  have H : AuxNs165 := ⟨G.f.fld_1768, G.f.fld_1605, l.aux_sym_1008, l.fld_164, l.fld_558, l.aux_sym_8447⟩
  have lv := aux_lem_22754 hM hd
  have aux_sym_6523 : AuxNs34 6 g M := lv.mono (by norm_num) le_rfl
  have aux_sym_1573 := (go g M aux_sym_6523).good
  have aux_sym_9404 := b.aux_sym_9596 g r M _ _ aux_sym_1573
  obtain ⟨⟨h_step_53088, md'⟩, -⟩ := b.aux_sym_4840 g r M _ _ aux_sym_1573
  obtain ⟨D, -⟩ := aux_lem_26175 l.fld_1691 aux_sym_9404 md'
  obtain ⟨-, aux_sym_7769⟩ := eq_of_scheme_subgroup_lem G.f l.aux_sym_1008 l.fld_164 l.fld_558 l.aux_sym_8447 l.fld_1691 l.fld_664 l.fld_2226 k.fld_2122 b.hB1 b.aux_sym_9596 b.aux_sym_4840 b.aux_sym_10487 aux_sym_10622 aux_sym_1573 hM
    dvd_rfl D (sp g M aux_sym_6523 r ⊥ D) h1 hN
  obtain ⟨-, aux_sym_7769⟩ := aux_sym_7769 V aux_sym_3048
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨ω, aux_sym_6544, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := z g M lv r δ (up (aux_sym_10858 g r) (co M) (aux_sym_43 (M : ℚ)⁻¹) V)
    ⟨𝒢, fun P x => ⟨aux_sym_5555 P x, fun _ => trivial⟩, Set.ext fun T => and_congr_right fun t => by
      rw [aux_sym_10544]
      refine ⟨fun ⟨p, hp, aux_sym_4847⟩ P x => ?_, fun h => ⟨aux_sym_43 (M : ℚ) T, ⟨(H.complex_eq_lem_593 _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := aux_sym_5555 P x
        exact aeval_eq_zero_of_mvpoly_complex_lem_5 y aux_sym_4847 (aux_eq_lem_5414 M p ▸ hp.2 P x)
      · rwa [aux_eq_lem_5414, aux_sym_10883 (inv_mul_cancel₀ n)]
      · rw [aux_sym_10883 (inv_mul_cancel₀ n)]; exact aux_sym_10057 _⟩
  have sub : {W | aux_sym_2832.auxDef_1201 (aux_sym_10858 g r) (aux_decl_776 Γ) (subgroupDef_45 Γ) V W} ⊆ (fun W' => aux_decl_443 (subgroupDef_14 Γ)
      {p ∈ aux_sym_10858 g r | aux_sym_43 (M : ℚ)⁻¹ p ∈ W'}) '' {W | aux_sym_4123 M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := aux_sym_7769 W o; ⟨W', x, y.symm⟩
  refine ⟨(aux_sym_3055.image _).subset sub, ((Set.ncard_le_ncard sub (aux_sym_3055.image _)).trans (Set.ncard_image_le aux_sym_3055)).trans
    (aux_sym_2416.trans ((Nat.le_mul_self ω).trans aux_sym_6544)), fun W o c => ?_⟩
  obtain ⟨-, aux_sym_647⟩ := aux_sym_7769 W o
  obtain ⟨j, P, p1, p2, aux_sym_838, aux_sym_2364⟩ := mvpoly_complex_ne_zero_lem_42 (x := fun T => co M T ∘ c) (aux_sym_3055.subset (Set.sep_subset _ fun W' =>
    F.dim (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) W' = aux_sym_2832.dim (aux_sym_10858 g r) (aux_decl_776 Γ) W))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) aux_sym_3055).trans aux_sym_2416) fun W' h => by
      have := aux_sym_9490 W' h.1
      rw [aux_sym_604.aux_sym_3558, h.2] at this
      exact this c
  refine ⟨j, P, by exact_mod_cast p1.trans aux_sym_6544, p2, aux_sym_838, fun T t => ?_⟩
  obtain ⟨W', aux_sym_2778, y2, h_step_28263⟩ := aux_sym_647 T t
  rw [aux_eq_lem_5414]; exact aux_sym_2364 _ ⟨W', ⟨aux_sym_2778, h_step_28263⟩, y2⟩

theorem aux_decl_634 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) (aux_sym_10622 : complexDef_390) (go : auxDef_9242) (sp : auxDef_10148) (mu' : auxDef_3514) (z : auxDef_3406) :
    mvpolySubgroupComplexDef_17 := by
  intro g n M hM hd Γ hN V aux_sym_3048 δ 𝒢 aux_sym_5555 aux_sym_10544
  have H : AuxNs165 := ⟨G.f.fld_1768, G.f.fld_1605, l.aux_sym_1008, l.fld_164, l.fld_558, l.aux_sym_8447⟩
  have aux_sym_2324 := aux_lem_14128 G.f.fld_1768
  have us := aux_sym_9922 G.f l.aux_sym_1008 l.fld_164 l.fld_558 l.aux_sym_8447 l.fld_1691 l.fld_664 l.fld_2166 l.fld_1393 l.fld_2917 b.hB1 b.aux_sym_9596
  have lv := aux_lem_22754 hM hd
  have aux_sym_6523 : AuxNs34 6 g M := lv.mono (by norm_num) le_rfl
  have aux_sym_1573 := (go g M aux_sym_6523).good
  have aux_sym_9404 := b.aux_sym_9596 g (n + 1) M _ _ aux_sym_1573
  obtain ⟨⟨h_step_53088, md'⟩, -⟩ := b.aux_sym_4840 g (n + 1) M _ _ aux_sym_1573
  obtain ⟨D₀, -⟩ := aux_lem_26175 l.fld_1691 aux_sym_9404 md'
  obtain ⟨D⟩ := mu' g M aux_sym_6523 (n + 1) (aux_sym_1326 n) aux_mem_lem_51
  have s1 := sp g M aux_sym_6523 _ _ D
  obtain ⟨P, hP⟩ := (l.fld_164 g (n + 1)).2.1
  obtain ⟨aux_sym_4538, -⟩ := eq_of_scheme_subgroup_lem G.f l.aux_sym_1008 l.fld_164 l.fld_558 l.aux_sym_8447 l.fld_1691 l.fld_664 l.fld_2226 k.fld_2122 b.hB1 b.aux_sym_9596 b.aux_sym_4840 b.aux_sym_10487 aux_sym_10622 aux_sym_1573 hM
    dvd_rfl D₀ (sp g M aux_sym_6523 _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  have aux_sym_4919 := (eq_of_complex_lem_789 aux_sym_4538 D₀.aux_sym_1043).2.1 (G.f.fld_2746 _ _ _ _ _ _ _ _ _ D₀.model (sp g M aux_sym_6523 _ _ D₀)).1
  obtain ⟨c1, aux_sym_7769⟩ := subset_of_scheme_subgroup_lem H aux_sym_2324 l.fld_1691 G.f l.fld_664 k.fld_2122 b.hB1 b.aux_sym_9596 b.aux_sym_10487 aux_sym_10622 us
    (aux_lem_15998 H G.f.fld_245 G.f.fld_1586 l.fld_1691 b.hB1 b.aux_sym_9596 aux_sym_2324) aux_sym_1573 hM dvd_rfl D s1 hN V aux_sym_3048
  obtain ⟨-, 𝔶, aux_sym_6522, v1, v2, v3, -⟩ := us g n M _ _ aux_sym_1573 D
  have sY : D.aux_sym_1043 (up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 (aux_decl g n)) := ⟨𝔶, aux_sym_6522, v1, v2, v3⟩
  have aux_sym_10448 := fun p (h : p ∈ aux_decl g n) => (aux_sym_3387 H aux_sym_2324 h).1
  have c2 := aux_lem_20289 (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.aux_sym_223 (aux_sym_10858 g (n + 1)) D.aux_sym_4243 W → ∀ p ∈ aux_decl g n, ∀ t, aux_sym_178 p + aux_sym_119 g n t ∈ W ↔ aux_sym_178 p ∈ W :=
    fun W c p hp t => aux_lem_14402 c (aux_sym_10448 p hp) (aux_sym_2460 H (aux_sym_10448 p hp) t)
      ((aux_iff_lem_1136 H l.fld_1691 D (aux_sym_10448 p hp) (aux_sym_2460 H (aux_sym_10448 p hp) t)).2 ⟨1, one_mem _, t, (aux_sym_324 _).symm⟩)
  simp only [mvpolyComplexEvalDef_8, eq_of_complex_lem_714] at aux_sym_10544 ⊢
  have am : ∀ (x : aux_sym_3063 g (n + 1) M → ℂ) β β', eval x (monomial β (1 : ℂ) - monomial β' 1) = 0 ↔ aux_sym_6281 x β = aux_sym_6281 x β' :=
    fun x β β' => by simp only [map_sub, eval_monomial, one_mul, sub_eq_zero, aux_sym_6281]
  have aux_sym_3657 : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', auxDef_148 g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      ∃ j ≤ δ + n + 1, Q.IsHomogeneous j := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact (aux_sym_5555 Q h).imp fun j y => ⟨by omega, y.2⟩
    · exact ⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩
  obtain ⟨ω, aux_sym_6544, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := z g M lv (n + 1) (δ + n + 1) (up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 V)
   ⟨_, fun Q x => ⟨aux_sym_3657 Q x, fun _ => trivial⟩, by
    rw [aux_sym_1975 H aux_sym_2324 l.fld_1691 aux_sym_9404 D (aux_sym_840 aux_sym_3048)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := aux_sym_2460 H (aux_sym_10448 p (aux_sym_840 aux_sym_3048 hp)) t
      refine ⟨H.aux_sym_7798 ((aux_sym_9404.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := aux_sym_3657 Q h
      refine aeval_eq_zero_of_mvpoly_complex_lem_5 y (((aux_sym_9404.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(aux_sym_10544 p (aux_sym_840 aux_sym_3048 hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (aux_sym_840 aux_sym_3048 hp) t)]
    · obtain ⟨p, hp, t, x⟩ := aux_sym_10810 H aux_sym_2324 b.hB1 h.1 (aux_sym_9404.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := aux_sym_9404.sep _ (aux_sym_2460 H (aux_sym_10448 p hp) t) T h.1 (x ▸ aux_sym_10057 _)
      exact ⟨γ, a, _, ⟨p, (aux_sym_10544 p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩⟩
  rw [show δ + n + 1 + M + (n + 1) = δ + M + 2 * n + 2 by omega] at aux_sym_6544
  have of := fun W => eq_of_scheme_lem_344 G l k b aux_sym_1573 s1 aux_sym_4919 c2 (W := W)
  have sub : {W | aux_sym_2832.auxDef_1201 (aux_decl g n) (subgroupComplexFinsetDef Γ n) (submoduleSubgroupComplexDef Γ) V W} ⊆ (fun W' => aux_decl_443 (subgroupDef_53 Γ)
      {p ∈ aux_decl g n | aux_sym_178 p ∈ W'}) '' {W | aux_sym_4123 M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := aux_sym_7769 W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(aux_sym_3055.image _).subset sub, ((Set.ncard_le_ncard sub (aux_sym_3055.image _)).trans (Set.ncard_image_le aux_sym_3055)).trans
    (aux_sym_2416.trans ((Nat.le_mul_self ω).trans aux_sym_6544)), fun W o c => ?_⟩
  obtain ⟨-, aux_sym_647⟩ := aux_sym_7769 W o
  obtain ⟨j, Q, p1, p2, aux_sym_838, aux_sym_2364⟩ := mvpoly_complex_ne_zero_lem_42 (x := fun T => co M T ∘ c) (aux_sym_3055.subset (Set.sep_subset _ fun W' =>
    F.dim (aux_sym_10858 g (n + 1)) (F.aux_sym_4243 (co M)) W' = aux_sym_2832.dim (aux_decl g n) (subgroupComplexFinsetDef Γ n) W + 1))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) aux_sym_3055).trans aux_sym_2416) fun W' h => by
      have := aux_sym_9490 W' h.1
      rw [aux_sym_604.aux_sym_3558, h.2] at this
      exact this c
  refine ⟨j, Q, by exact_mod_cast p1.trans aux_sym_6544, p2, aux_sym_838, fun p hp t => ?_⟩
  obtain ⟨W', aux_sym_2778, y2, h_step_28263⟩ := aux_sym_647 p hp
  exact aux_sym_2364 _ ⟨W', ⟨(of W' aux_sym_2778).1, (aux_eq_lem_2194 G l k b aux_sym_1573 aux_sym_2778.1).2.trans (congrArg (· + 1) h_step_28263)⟩,
    (st W' aux_sym_2778.1.1 p (aux_sym_840 o.1.1 hp) t).2 y2⟩

theorem pass (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) : auxDef_9234 := fun aux_sym_10622 go al mu' z =>
  have sp : auxDef_10148 := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨aux_lem_18179 G l k b aux_sym_10622 go sp z, aux_decl_634 G l k b aux_sym_10622 go sp mu' z⟩
end aux_sym_2832.aux_sym_220
