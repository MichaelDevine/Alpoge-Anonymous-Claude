import Proofs.Finset.FinsetIff2
import Proofs.General.AuxLemmas511
import Proofs.General.CardLe7
import Proofs.Metric.ZmodDistNnreal4

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E
open aux_sym_4249.aux_sym_1256 (aux_sym_352 aux_sym_9859)

theorem aux_lem_31701 {Γ : Type} {E : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn E (I : Set aux_sym_247)) : aux_sym_1256.auxDef_10189 E (aux_sym_9859 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem AuxNs5301.eq_of_finset_lem_117 {Γ : Type} {E : aux_sym_1797 → Γ} {I : Finset aux_sym_247} {g : aux_sym_4202} (k : AuxNs5301 I g) (h : DependsOn E (I : Set aux_sym_247)) :
    aux_decl_574 g E = E := funext fun ω => aux_lem_31701 h _ _ (congrFun k ω)

theorem AuxNs5301.mono {I I' : Finset aux_sym_247} {g : aux_sym_4202} (k : AuxNs5301 I g) (h : I' ⊆ I) : AuxNs5301 I' g :=
  k.eq_of_finset_lem_117 ((aux_sym_1256.aux_sym_1069.of_finset_lem_354 I').mono (Finset.coe_subset.2 h))

theorem AuxNs5301.mul {I : Finset aux_sym_247} {g h : aux_sym_4202} (k : AuxNs5301 I g) (k' : AuxNs5301 I h) : AuxNs5301 I (g * h) :=
  (congrArg (aux_decl_574 g) k').trans k

theorem AuxNs5301.aux_decl_130 {I : Finset aux_sym_247} {g : aux_sym_4202} (k : AuxNs5301 I g) : AuxNs5301 I g⁻¹ :=
  (congrArg (aux_decl_574 g⁻¹) k).symm.trans (funext fun ω => congrArg (aux_sym_9859 I) (g.1.symm_apply_apply ω))

theorem aux_sym_5186 : finsetDef_430 := by
  intro Γ E I K K' g hI hK dep aux_sym_8974 ind
  have aux_sym_2286 := aux_sym_1256.aux_sym_1069.of_finset_lem_354 I
  have keep : AuxNs5301 I g := aux_sym_1256.Renaming.eq_of_finset_lem_117 (aux_sym_1256.AuxNs4454.renaming aux_sym_8974).1 hI.symm aux_sym_2286
  have aux_sym_864 : Indep (aux_decl_574 g E) (aux_sym_9859 I) := keep ▸ ind.aux_decl_574 g
  have both : DependsOn (aux_sym_352 (aux_decl_574 g E) (aux_sym_9859 I)) ((I ∪ K' : Finset aux_sym_247) : Set aux_sym_247) := fun _ _ e =>
    Prod.ext (aux_sym_8974.finset_lem hI dep e) (aux_sym_2286 fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
  have aux_sym_6434 := aux_sym_1256.of_finset_lem_76 (aux_sym_1256.aux_sym_1069.of_finset_lem_354 K) both
    (Finset.disjoint_union_right.2 ⟨(hI.mono_right Finset.subset_union_left).symm, hK.symm⟩)
  refine ⟨keep, (aux_sym_6434.aux_lem_58 aux_sym_864).2.mono (fun _ _ e => e) fun _ _ e => funext fun n => ?_⟩
  rcases Finset.mem_union.1 n.2 with h | h
  exacts [congrFun (congrArg Prod.snd e) ⟨n, h⟩, congrFun (congrArg Prod.fst e) ⟨n, h⟩]

theorem aux_sym_2294 : zmodFinsetDef_30 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_36607, -⟩ := aux_lem_24737
  intro σ _ _ q _ V I I' E₀ p h_step_51990 h_step_336 h_step_35869
  obtain ⟨⟨J, aux_sym_5952⟩, -⟩ := h_step_35869.1
  obtain ⟨g, K, hK, hex⟩ := aux_sym_1256.finset_exists_lem_3 (J \ I') (I ∪ I')
  have h_step_55918 := (aux_sym_1256.AuxNs4454.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : auxDef_1178 g V = V := funext fun α => aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 hdisj (h_step_51990 α)
  have h_step_24901 := h_step_36607 q V E₀ p h_step_35869 (fun α => ⟨I', h_step_51990 α⟩) g
  rw [hfix] at h_step_24901
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset aux_sym_247)) : Set aux_sym_247) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact aux_sym_5952
  have h_step_27322 : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have h_step_29843 := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 h_step_29843
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ h_step_29843))
  have h_step_32633 : DependsOn (fun ω α => aux_decl_574 g (E₀ α) ω) (((J ∩ I' ∪ K : Finset aux_sym_247)) : Set aux_sym_247) :=
    aux_sym_1256.AuxNs4454.finset_lem hex h_step_27322 hJ'
  refine ⟨fun α => aux_decl_574 g (E₀ α), J ∩ I' ∪ K, h_step_24901, ?_, fun α ω ω' e => congrFun (h_step_32633 e) α⟩
  rw [Finset.disjoint_left] at hK h_step_336 ⊢
  intro x hxI hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact h_step_336 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

private theorem aux_eq_lem_4066 {K : Type} [Field K] (W : AuxStruct53 K) (g : aux_sym_4202) (z : W.M.F) :
    aux_sym_2804 (W.aux_sym_192 g z).aux_sym_2728 = aux_sym_2804 z.aux_sym_2728 := by
  have e : (W.aux_sym_192 g z).aux_sym_2728 = W.aux_sym_192 g z.aux_sym_2728 := by rw [aux_sym_6440.aux_sym_2728, W.aux_eq_lem_14757]; rfl
  rw [e, aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804, ← (W.aux_lem_11934 g).dist_eq z.aux_sym_2728 0, W.aux_sym_4690]

private theorem dist_le_lem_371 {K : Type} [Field K] (W : AuxStruct53 K) (g : aux_sym_4202) (z : W.M.F) :
    dist z (W.aux_sym_192 g z) ≤ 2 * aux_sym_2804 z.aux_sym_2728 := by
  have e : dist z (W.aux_sym_192 g z) = dist z.aux_sym_2728 (W.aux_sym_192 g z.aux_sym_2728) := by
    rw [← aux_sym_6440.dist_eq_lem_94 z (W.aux_sym_192 g z) (-z.aux_sym_181)]
    rfl
  have e0 : dist 0 (W.aux_sym_192 g z.aux_sym_2728) = aux_sym_2804 z.aux_sym_2728 := by
    rw [← W.aux_sym_4690 g, (W.aux_lem_11934 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.aux_sym_2728 (W.aux_sym_192 g z.aux_sym_2728) ≤ dist z.aux_sym_2728 0 + dist 0 (W.aux_sym_192 g z.aux_sym_2728) := dist_triangle _ _ _
    _ = 2 * aux_sym_2804 z.aux_sym_2728 := by rw [e0, two_mul]; rfl

private theorem aux_eq_lem_16067 {A : AuxStruct6} (P : A.aux_sym_7730) (y : A.M.F) :
    aux_sym_2804 (A.auxDef_6224 P y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := by
  change aux_sym_2804 ((A.auxDef_6224 P y).aux_sym_366 (-(A.auxDef_6224 P y).aux_sym_181)) = aux_sym_2804 (y.aux_sym_366 (-y.aux_sym_181))
  rw [AuxStruct6.aux_eq_lem_3563, ← AuxStruct6.aux_eq_lem_16622, AuxStruct6.aux_eq_lem_7953]

theorem aux_lem_8578 : auxDef_14067 := by
  intro aux_sym_1167 A n S 𝒜 _ _ F I₀ I g y e p m m' aux_sym_1785 free
  refine (aux_sym_1167 S).mono ((aux_sym_1167 S).and aux_sym_1785 free) le_rfl fun P _ ⟨hx, E, hE, Γ, V, hV, fix⟩ => ?_
  obtain ⟨x, hfix, hd⟩ := hx E hE
  have hr : A.auxDef_6224 P (g • y) = g • A.auxDef_6224 P y := AuxStruct6.aux_lem_31005 P g y
  have hd' : dist (g • A.auxDef_6224 P y) (g • x) ≤ e := by rwa [_root_.dist_smul]
  refine ⟨Γ, V, g • x, hV, fun h k e => ?_, fun h _ _ => ?_, hr ▸ hd'⟩
  · have := hfix (g⁻¹ * h * g) fun α =>
      (congrArg (aux_decl_574 g⁻¹) (fix h k e α)).trans (funext fun ω => congrArg (E α) (g.1.symm_apply_apply ω))
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  · have hz : dist (g • A.auxDef_6224 P y) (h • g • A.auxDef_6224 P y) ≤ _ := dist_le_lem_371 (A.aux_sym_81 P) h (g • A.auxDef_6224 P y)
    have hc : aux_sym_2804 (g • A.auxDef_6224 P y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := (aux_eq_lem_4066 (A.aux_sym_81 P) g (A.auxDef_6224 P y)).trans (aux_eq_lem_16067 P y)
    have h₁ := dist_triangle4 (g • x) (g • A.auxDef_6224 P y) (h • g • A.auxDef_6224 P y) (h • g • x)
    have h₂ : dist (h • g • A.auxDef_6224 P y) (h • g • x) ≤ e := by rwa [_root_.dist_smul]
    rw [dist_comm] at hd'
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887
