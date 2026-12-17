import Proofs.Matrix.MatrixSubmoduleComplex14
import Proofs.Matrix.MatrixSubmoduleFinset5

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxStruct23
section
open Matrix Complex aux_sym_6671 aux_sym_6671.L Set Module
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_sym_280)
open aux_sym_9078.F (aux_decl_279)
theorem linear_map_iff_of_submodule_lem_3 {ι R : Type} [Fintype ι] [Field R] [CharZero R] {U : Submodule ℚ (ι → ℚ)} {y : ι → R} :
    y ∈ aux_sym_2832.submoduleDef_84 R (U : Set (ι → ℚ)) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  unfold aux_sym_2832.submoduleDef_84
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ a x : aux_sym_3583 n ℂ} {Γ : Subgroup (aux_sym_5527 n)} {γ : aux_sym_5527 n} {G : Submodule ℚ (Fin n ⊕ Fin n → ℚ)}
theorem aux_sym_2755 : Countable (Submodule ℚ (Fin n ⊕ Fin n → ℚ)) := Function.Surjective.countable
  (f := fun s : Finset (Fin n ⊕ Fin n → ℚ) => Submodule.span ℚ (s : Set (Fin n ⊕ Fin n → ℚ))) fun U => IsNoetherian.noetherian U
theorem aux_mem_lem_831 (u : x ∈ aux_sym_94 D μ₀) :
    ∃ G, aux_sym_3127 D G ∧ x ∈ aux_sym_347 D μ₀ a G ∧ ∀ G', aux_sym_3127 D G' → x ∈ aux_sym_347 D μ₀ a G' → aux_sym_347 D μ₀ a G ⊆ aux_sym_347 D μ₀ a G' :=
  ⟨sInf {G | aux_sym_3127 D G ∧ x ∈ aux_sym_347 D μ₀ a G}, ⟨fun y v z w => Submodule.mem_sInf.2 fun _ h => h.1.1 y (sInf_le h v) z (sInf_le h w),
    fun s m => ⟨Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).1, Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).2⟩⟩,
    ⟨u, linear_map_iff_of_submodule_lem_3.2 fun φ => Submodule.mem_sInf.2 fun _ h => linear_map_iff_of_submodule_lem_3.1 h.2.2 φ⟩,
    fun G' t m _ h => ⟨h.1, linear_map_iff_of_submodule_lem_3.2 fun φ => Submodule.mem_sInf.1 (linear_map_iff_of_submodule_lem_3.1 h.2 φ) G' ⟨t, m⟩⟩⟩
theorem aux_eq_lem_3103 (h : aux_sym_5908 D μ₀ γ⁻¹) (u : aux_sym_3127 D G) : ∃ G', aux_sym_3127 D G' ∧ ac γ '' aux_sym_347 D μ₀ a G = aux_sym_347 D μ₀ a G' := by
  let L := (fromBlocks (1 : aux_sym_5046 n ℚ) 0 0 (aux_sym_7426 ℚ γ⁻¹)).mulVecLin
  have e : ∀ y, L y = Sum.elim (y ∘ .inl) (aux_sym_7426 ℚ γ⁻¹ *ᵥ y ∘ .inr) := fun y => by simp [L, fromBlocks_mulVec]
  have k : ∀ μ, μ ∈ aux_sym_347 D μ₀ a (G.comap L) ↔ ac γ⁻¹ μ ∈ aux_sym_347 D μ₀ a G := fun μ =>
    and_congr ⟨h.aux_sym_208, fun v => aux_eq_lem_16411 γ⁻¹ μ ▸ h.mem' v⟩ (linear_map_iff_of_submodule_lem_3.trans (.trans (forall_congr' fun φ => iff_of_eq (congrArg (· ∈ G)
      ((e _).trans (funext fun o => by
        cases o <;> simp [ac, mulVec, dotProduct, ← zsmul_eq_mul])))) linear_map_iff_of_submodule_lem_3.symm))
  refine ⟨G.comap L, ⟨fun y v z w => ?_, fun s m => ⟨?_, ?_⟩⟩, Subset.antisymm (forall_mem_image.2 fun μ m =>
    (k _).2 ((aux_eq_lem_16411 γ μ).symm ▸ m)) fun μ m => ⟨_, (k μ).1 m, aux_eq_lem_16411 γ⁻¹ μ⟩⟩ <;> rw [Submodule.mem_comap, e]
  · simpa only [e, Sum.elim_comp_inl, Sum.elim_comp_inr, (h.aux_sym_41 ℚ).aux_sym_1028] using u.1 _ v _ w
  · exact (congrArg (Sum.elim s · ∈ G) (mulVec_zero _)).mpr (u.2 s m).1
  · exact (congrArg (Sum.elim (fun _ => 0) · ∈ G) (funext fun i => Rat.cast_injective (α := ℂ) (congrFun
      ((complex_eq_lem_68 s).symm.trans (h.aux_sym_35 (complex_mem_lem_27 (Submodule.subset_span ⟨s, m, rfl⟩)))) i))).mpr (u.2 s m).2
variable (aut : auxDef_11238) (aux_sym_6886 : auxDef_8653) (p : μ₀ ∈ aux_sym_8060 D)
include aut p
theorem aux_lem_9939 (u : aux_sym_3127 D G) : aux_sym_744 D (aux_sym_347 D μ₀ a G) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (complex_mem_lem_27 c), by
  let j := (fromRows (0 : aux_sym_5046 n ℂ) (1 : aux_sym_5046 n ℂ)).mulVecLin
  have e : ∀ y, j y = Sum.elim (0 : aux_sym_3583 n ℂ) y := fun y => by simp [j, fromRows_mulVec]
  rw [show Sum.elim a ((1 + ad D.L ℂ s) *ᵥ x) = Sum.elim a x + j (ad D.L ℂ s *ᵥ x) by
    rw [e, add_mulVec, one_mulVec]; ext o; cases o <;> simp]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (j ∘ₗ toLin' (ad D.L ℂ s) ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)
    (aux_sym_2832.submoduleDef_84 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap (j ∘ₗ (mulVecBilin ℂ ℂ).flip (aux_decl_221 ℂ (y ∘ .inr)) ∘ₗ aux_sym_5248 D.L ℂ)
    (aux_sym_2832.submoduleDef_84 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  refine Submodule.subset_span ⟨_, u.1 _ (u.2 z d).2 y b, (((congrArg j (complex_eq_lem_35 z _)).trans (e _)).trans (funext fun o => ?_)).symm⟩
  cases o
  · exact ((congrArg (fun A => ((A *ᵥ _) _ : ℚ) : aux_sym_5046 n ℚ → ℂ) aux_eq_zero_lem_1359).trans (by simp)).symm
  · rfl⟩
theorem aux_iff_lem_1337 {S} : submoduleComplexDef_32 D μ₀ Γ a S ↔ ∃ G, aux_sym_3127 D G ∧ (aux_sym_347 D μ₀ a G).Nonempty ∧ S = aux_decl_279 ac Γ (aux_sym_347 D μ₀ a G) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by
    rw [← aux_eq_lem_9818 (aux_lem_9939 aut p u)]
    exact and_congr_left fun e => e ▸ ⟨fun ⟨_, x, m, _⟩ => ⟨x, m⟩, fun ⟨x, m⟩ => ⟨x, x, m, aux_sym_1001 x⟩⟩)
include aux_sym_6886
theorem aux_sym_9607 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_6544 : aux_sym_9078.F.AuxNs197) (aux_sym_7971 : aux_sym_9078.F.subgroupComplexDef_8) {a₁ : aux_sym_3583 n ℂ}
    (sp : ∀ Λ S, AuxNs326 D μ₀ Λ → submoduleComplexDef_32 D μ₀ Λ a₁ S → aux_sym_9078.F.auxDef_14139 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Λ) S) {Γ₀ N} (a₀ : AuxNs326 D μ₀ Γ₀) (a : AuxNs326 D μ₀ Γ)
    (n0 : aux_sym_9078.F.AuxStruct322 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀)) (aux_sym_6713 : AuxNs383.aux_sym_5238.AuxStruct27 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀))
    (o : aux_sym_9078.F.auxDef_7149 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀) (submoduleComplexDef_32 D μ₀ Γ₀ a₁))
    (d : IsGreatest (aux_sym_9078.F.aux_decl_20 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀) (aux_sym_94 D μ₀)) N) :
    aux_sym_2832.AuxNs6434 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) (submoduleComplexDef_32 D μ₀ Γ a₁) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := AuxNs334 aut aux_sym_6886 p a₀ b (l.trans inf_le_right) nm
  have c' := AuxNs334 aut aux_sym_6886 p a b (l.trans inf_le_left) nm
  have no := c.aux_sym_3806 n0.wf n0.bdd
  have mv : ∀ {G}, AuxNs326 D μ₀ G → ∀ S, submoduleComplexDef_32 D μ₀ Λ a₁ S → ∀ γ ∈ (⊤ : Subgroup G), submoduleComplexDef_32 D μ₀ Λ a₁ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (aux_iff_lem_1337 aut p).1 h
    obtain ⟨U', u', e⟩ := aux_eq_lem_3103 (a := a₁) (g.1 _ γ⁻¹.2) u
    refine (aux_iff_lem_1337 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [aux_eq_lem_7710, aux_eq_lem_16411, aux_eq_lem_7710]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← aux_eq_lem_7710]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', submoduleComplexDef_32 D μ₀ G a₁ S' ↔ ∃ S, submoduleComplexDef_32 D μ₀ Λ a₁ S ∧ S' = aux_decl_279 (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [aux_iff_lem_1337 aut p, aux_sym_4919]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (aux_eq_lem_3367 l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, aux_eq_lem_3367 l]⟩⟩
  have := aux_sym_2755 (n := n)
  have aux_sym_7098 := AuxNs383.aux_sym_5238.aux_sym_218 (c.gen n1 no aux_sym_6713) ((countable_range fun U => aux_sym_2832.aux_decl_443 (Eqv D Λ) (aux_sym_347 D μ₀ a₁ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp Λ S b) fun x u => by
    obtain ⟨U₀, u₀, m, lt⟩ := aux_mem_lem_831 (a := a₁) u
    refine ⟨_, ⟨(aux_iff_lem_1337 aut p).2 ⟨U₀, u₀, ⟨x, m⟩, rfl⟩, aux_subset_lem_202 m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (aux_iff_lem_1337 aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := aux_eq_lem_3103 (a := a₁) (b.1 _ (inv_mem v)) a
    obtain ⟨z, w, rfl⟩ := e'.ge (lt U' a' (e'.le ⟨y, t, e.symm⟩) t')
    exact ⟨δ * γ, mul_mem v' v, z, w, (aux_eq_lem_7710 _ _ z).symm⟩
  obtain ⟨aux_sym_1323, -, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := aux_sym_7971 _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (submoduleComplexDef_32 D μ₀ Γ a₁) no c'.act c'.aux_sym_6762 c'.cl (mv a)
    (up (l.trans inf_le_left)) aux_sym_7098
  have op := aux_sym_4065 (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) aux_sym_7098 o)
  have hl := fun W h => (((aux_sym_6886 _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) Y → x ∈ Y → aux_sym_2832.aux_decl_443 (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [AuxNs383.aux_sym_5238.aux_eq_lem_3999 c.cl n1 no c.act c.aux_sym_6762 (AuxNs383.aux_sym_5238.aux_subset_lem_46 c.act subset_rfl), ← aux_sym_4257] at d
  refine ⟨⟨fun x u => ⟨aux_sym_9434.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, aux_decl_23 (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, aux_sym_1001 x⟩).imp (k y) (k z)⟩, hl, aux_sym_9620.1, d, aux_sym_9620.2⟩, op, aux_sym_6544 _ _ _ _ aux_sym_1323 aux_sym_9620 op⟩
  obtain ⟨F, f1, f2, aux_sym_2616⟩ := (aux_sym_6886 _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ aux_sym_2616 x rfl⟩ m).2 F rfl⟩

end
open Matrix aux_sym_6671 Set aux_sym_2832.aux_sym_220
open AuxNs6218 hiding up
open aux_sym_9078.F (aux_sym_4243)
theorem aux_sym_3807 (A : AuxStruct182) (lv : F.aux_sym_3085) (pd : aux_sym_2902.AuxNs217) : auxDef_11323 := by
  rintro aux_sym_8424 l1 aux_sym_6643 emb h_step_21256 aut aux_sym_6886 grp aux_sym_1796 aux_sym_1389 ta aux_sym_7125 aux_sym_10650 aux_sym_4070 mod alg ⟨S, zp⟩ n D μ₀ Γ p a a₁ ha
  obtain ⟨n1, aux_sym_6544, aux_sym_7971, aux_sym_6806, tr, mu⟩ : aux_sym_9078.F.aux_sym_10678 ∧ aux_sym_9078.F.AuxNs197 ∧ aux_sym_9078.F.subgroupComplexDef_8 ∧ aux_sym_9078.F.aux_sym_8323 ∧ aux_sym_2832.auxDef_13267 ∧ aux_sym_2832.auxDef_8166 :=
    ⟨A.G.f.fld_1254, A.G.f.fld_476, A.G.f.fld_2446, A.G.f.fld_1818, A.k.fld_2122, A.b.fld_2600⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := aux_sym_5807 (aux_sym_5807 (aux_sym_5807 (aux_sym_6643 g) (grp n D μ₀ p g r B 𝔲 e)) (aux_sym_5807 (aux_sym_1796 g) (aux_sym_1389 g)))
    (aux_sym_5807 (aux_sym_5807 (mod g) (aux_sym_5807 (alg g) (zp g))) (mu g))
  have aux_sym_9946 := dvd_mul_right 3 M
  obtain ⟨⟨⟨aux_sym_6643, Γ₀, gp⟩, aux_sym_1796, aux_sym_1389⟩, ⟨mod, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.aux_sym_4960.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) aux_sym_9946).1
  have gen := (aux_sym_6643 r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs).2
  replace aux_sym_1796 := aux_sym_1796 r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace aux_sym_1389 := aux_sym_1389 r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨⟨𝒯, aux_sym_5355⟩, par⟩ := mod r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 aux_sym_9946 B
  beta_reduce at aux_sym_1796 aux_sym_1389 alg zp
  generalize aux_sym_2838 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen aux_sym_1796 aux_sym_1389 aux_sym_5355 par alg zp
  clear aux_sym_6643 mod mu bs h
  obtain ⟨l1, aux_sym_1247⟩ := l1 g r B
  replace l1 := l1 𝔲 e.aux_sym_4960.1
  obtain ⟨d1, d2, d3, -⟩ := h_step_21256 n D μ₀ p g r B 𝔲 e
  have no := (aux_sym_6806 _ _ _ _ _ aux_sym_5355).1
  have m : ∀ μ ∈ aux_sym_94 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have aux_sym_9551 : ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, aux_sym_9078.aux_sym_5591 (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have aux_sym_8599 : ∀ 𝓕, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) 𝓕 (aux_sym_94 D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((aux_sym_6886 _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4243 fun μ => θ (e.σ μ)) W → aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀) W := fun W c =>
    ((aux_sym_6886 _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨aux_sym_1796 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (aux_sym_8599 _)).le ⟨x, aux_sym_840 c u, q⟩
      (aux_lem_14402 c (aux_sym_840 c u) v ((aux_sym_9551 _ (aux_sym_840 c u) _ v).2 q)).2 u) fun x u => ⟨x, u, aux_sym_1001 x⟩⟩
  have ul : ∀ {W Z}, W ⊆ aux_sym_94 D μ₀ → aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (aux_lem_14402 c (m x (s u)) t q).2 (h x u)
  have aux_sym_2578 : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  obtain ⟨E₂, e₂, pr⟩ := pd B.E B.E
  obtain ⟨aux_sym_4919, zp⟩ := zp _ (m a₁ ha)
  have uo : ∀ W ⊆ aux_sym_94 D μ₀, aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) (aux_sym_1032 (3 * M) (e.σ '' W)) → up (B.X r) θ e.σ W = aux_sym_1032 (3 * M) (e.σ '' W) := fun W s c =>
    Subset.antisymm (ul s c fun x t => aux_mem_lem_2483 ⟨x, t, rfl⟩) fun T t => by
      obtain ⟨γ, b, δ, b', _, ⟨x, y, rfl⟩, q⟩ := id t
      exact ⟨aux_sym_840 c t, x, y, (par _ (m x (s y)) _ (aux_sym_840 c t)).2 ⟨γ, b, δ, b', _, ((aux_sym_1247 _ _).2 (l1 _ (m x (s y))).2.1).1, q⟩⟩
  have sU : ∀ U, aux_sym_3127 D U → (aux_sym_347 D μ₀ a₁ U).Nonempty → aux_sym_9788 (3 * M) 𝔲 (e.σ a₁) (up (B.X r) θ e.σ (aux_sym_347 D μ₀ a₁ U)) := fun U u v => by
    obtain ⟨𝔥, G, aux_sym_5336, aux_sym_5555⟩ := (aux_sym_7125 n D μ₀ p g r B 𝔲 e a₁ ha E₂ e₂ pr).1 U u v
    have : aux_sym_9788 (3 * M) 𝔲 (e.σ a₁) (aux_sym_1032 (3 * M) (e.σ '' aux_sym_347 D μ₀ a₁ U)) :=
      ⟨E₂, e₂, 𝔥, G, pr, (v.image _).mono fun _ => aux_mem_lem_2483, aux_sym_5336, by rw [aux_sym_5555]⟩
    rwa [uo _ (fun _ x => x.1) (aux_sym_4919.1 _ this).1]
  have aux_sym_9054 : ∀ Z, aux_sym_9788 (3 * M) 𝔲 (e.σ a₁) Z → ∀ x ∈ aux_sym_94 D μ₀, e.σ x ∈ Z → ∃ U, aux_sym_3127 D U ∧ x ∈ aux_sym_347 D μ₀ a₁ U ∧ ∀ y ∈ aux_sym_347 D μ₀ a₁ U, e.σ y ∈ Z := by
    intro Z s x u v
    have c := aux_sym_840 (aux_sym_4919.1 _ s).1
    obtain ⟨E', e', 𝔥, G, aux_sym_7211, -, k, rfl⟩ := s
    obtain ⟨γ, b, δ, b', z, t, q⟩ := v
    have i := aux_sym_2832.aux_sym_9218 A.l b
    have i' := aux_sym_2832.aux_lem_7420 A.l i
    obtain ⟨h_step_36266, G', k', w⟩ := ta g r B 𝔲 E' e' 𝔥 G γ δ (aux_sym_10111 lv _ aux_sym_9946 b') aux_sym_7211 i k
    have x' : AuxNs21 B B e' h_step_36266 G' (e.σ a₁) (e.σ x) := q ▸ (w _ z (c (aux_mem_lem_2483 t))).1 t
    obtain ⟨U, u', f⟩ := (aux_sym_7125 n D μ₀ p g r B 𝔲 e a₁ ha E' e' aux_sym_7211).2 h_step_36266 G' k' x u x'
    refine ⟨U, u', f.ge ⟨u, x'⟩, fun y h => ?_⟩
    obtain ⟨_, -, -, mm, -⟩ := (aux_sym_8424 g r B).1 _ i' _ (aux_sym_10111 lv _ aux_sym_9946 (inv_mem b'))
    have aux_sym_6869 : aux_sym_192 γ δ (aux_sym_192 γ⁻¹ δ⁻¹ (e.σ y)) = e.σ y := by simpa using aux_lem_25809 A i' δ⁻¹ (m y h.1)
    exact ⟨γ, b, δ, b', _, (w _ _ (mm _ (m y h.1)).1).2 (aux_sym_6869.symm ▸ (f.le h).2), aux_sym_6869.symm⟩
  have aux_sym_5862 : aux_sym_108 D μ₀ ⊤ = aux_sym_94 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => aux_sym_6671.L.aux_sym_4674.2 fun _ => trivial
  have aux_sym_2003 : aux_sym_347 D μ₀ a₁ ⊤ = aux_sym_94 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => linear_map_iff_of_submodule_lem_3.2 fun _ => trivial
  have h_step_34083 : aux_sym_3127 D ⊤ := ⟨fun _ _ _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  have m0 : μ₀ ∈ aux_sym_108 D μ₀ ⊤ := aux_sym_5862.ge (mem_connectedComponentIn p)
  have sY := aux_sym_2003 ▸ sU ⊤ h_step_34083 ⟨_, aux_sym_2003.ge ha⟩
  have aux_sym_6591 := fun Λ Z b h => aux_sym_10650 _ D μ₀ p Λ Z b ((aux_sym_4070 _ D μ₀ p Λ a₁ ha).1 Z h)
  have aux_sym_10152 := fun {W} c => aux_lem_20289 (aux_sym_4919.1 _ sY).1 (aux_sym_1389 W c)
  have mu := fun {W} c {x} => aux_lem_25174 m (aux_sym_1389 W c) (p := x)
  have aux_sym_1904 : ∀ W, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀) W → {x ∈ aux_sym_94 D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨aux_sym_840 c h, (mu c (aux_sym_840 c h)).2 h⟩⟩
  have := aux_sym_2755 (n := n)
  obtain ⟨aux_sym_1323, -, aux_sym_4257, aux_sym_9620⟩ := tr _ _ _ (aux_sym_4531 D μ₀ Γ₀) (submoduleComplexDef_32 D μ₀ Γ₀ a₁) _ _ _ (up (B.X r) θ e.σ) no aux_sym_4919
    ⟨⊤, h_step_34083.1, h_step_34083.2, ⟨_, ha⟩, ((congrArg _ aux_sym_2003).trans (hl _ (aux_sym_8599 _))).symm⟩
    (fun W W₁ => by ext T; simp only [aux_sym_2832.aux_sym_220.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [aux_sym_2832.aux_sym_220.up]) ⟨fun W c => ⟨aux_sym_10152 c, aux_sym_2578 (aux_sym_840 c)⟩, fun W c W₁ c₁ e => by rw [← aux_sym_1904 W c, e, aux_sym_1904 W₁ c₁],
      fun W' c => ⟨_, cl _ (aux_decl_44 m c.1), aux_eq_lem_127 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (aux_decl_44 m (no.union _ _ (aux_sym_10152 c) (aux_sym_10152 c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [aux_sym_1904 W c, aux_sym_1904 W₁ c₁] at this)
    (by simpa using cl _ (aux_decl_44 m no.empty)) fun Z => ⟨fun h => ⟨(aux_sym_6591 Γ₀ Z gp.1 h).1, by
      have c := aux_sym_840 (aux_sym_6591 Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      obtain ⟨_, t, t', -⟩ := t
      have s := sU U ⟨u, u'⟩ ⟨t, t'⟩
      rwa [Subset.antisymm (ul c (aux_sym_4919.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (aux_sym_9551 _ q.1.1 _ (c v)).2 q.2⟩)
        (aux_sym_2578 fun x v => ⟨x, v, aux_sym_1001 x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (aux_sym_347 D μ₀ a₁ U)) ''
        {U | aux_sym_3127 D U ∧ (aux_sym_347 D μ₀ a₁ U).Nonempty ∧ aux_sym_347 D μ₀ a₁ U ⊆ Z}) (aux_sym_4919.1 _ s) ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (aux_sym_4919.1 _ (sU U u.1 u.2.1)).1) fun T ⟨t, x, v, q⟩ => by
          obtain ⟨U, u, i, k⟩ := aux_sym_9054 _ s x (aux_sym_840 c v) ((mu c (aux_sym_840 c v)).2 v)
          exact ⟨_, ⟨U, ⟨u, ⟨x, i⟩, fun y z => (mu c z.1).1 (k y z)⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t.mono l, Subset.antisymm (fun x v => (q ((mu c (aux_sym_840 c v)).2 v)).2.imp fun y z =>
        ⟨z.1, (aux_sym_9551 _ z.1.1 _ (aux_sym_840 c v)).1 z.2⟩) fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine aux_sym_9607 aut aux_sym_6886 p n1 aux_sym_6544 aux_sym_7971 aux_sym_6591 gp.1 a aux_sym_1323 (fun V v 𝒵 aux_sym_7014 aux_sym_619 u => ?_) (aux_sym_9620 fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨aux_sym_10152 v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (aux_sym_840 v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (aux_decl_44 m y)) (cl _ (aux_decl_44 m y')) fun x t => (s ((mu v.1 (aux_sym_840 v.1 t)).2 t)).imp
        (And.intro (aux_sym_840 v.1 t)) (And.intro (aux_sym_840 v.1 t))).imp (fun h => ul (aux_sym_840 v.1) y fun x t => (h t).2)
        fun h => ul (aux_sym_840 v.1) y' fun x t => (h t).2⟩ (aux_sym_7014.image _) (forall_mem_image.2 fun Z z => aux_sym_10152 (aux_sym_619 Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (aux_sym_619 Z z) (aux_sym_840 v.1 t)).1 (q ((mu v.1 (aux_sym_840 v.1 t)).2 t))⟩
  · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := d3 ⊤ (fun _ _ _ _ => trivial) _ m0
    have := alg _ _ ((aux_sym_1247 _ _).1 aux_sym_5336).1 (aux_sym_5555 le_top)
    rw [aux_sym_3657, aux_sym_5862] at this
    rw [← uo _ subset_rfl this.1.1, d1, d2] at this
    rw [aux_sym_4257, ← this.2, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ this.1).1

end AuxNs1671.AuxStruct23
