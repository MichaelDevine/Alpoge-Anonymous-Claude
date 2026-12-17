import Proofs.Matrix.MatrixFinrankSubmoduleEq8
import Proofs.Matrix.MatrixDetLinearMap21
import Proofs.Matrix.MatrixSubmoduleLinIndepEq9
import Proofs.Matrix.MatrixSubmoduleLinearMap89

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_1764
open Matrix aux_sym_6671 Filter Topology AuxNs1671.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} (a : AuxStruct182)
include a
section
open aux_sym_9078 (aux_sym_3628 aux_sym_5458 aux_sym_8668 aux_sym_345 AuxNs143)
open aux_sym_2832
variable {K : Set (aux_sym_3628 (g + r))} (s : K ⊆ aux_sym_10858 g r) (k : IsCompact K)
include s k
theorem aux_mem_lem_307 (N : ℕ) : {𝔨 | aux_sym_1601 𝔨 N ∧ ∃ T ∈ K, aux_sym_7570 𝔨 T}.Finite := by
  obtain ⟨c, G, c0, hG⟩ := (a.G.f.fld_268 g).2.2.2.1 (aux_sym_358 '' K) (Set.image_subset_iff.2 fun T m => (s m).2)
    (k.image (continuous_id.matrix_submatrix _ _))
  obtain ⟨𝒩, f, h⟩ := (a.l.aux_sym_3307 g r).2.1 c N c0
  refine k.induction_on (p := fun K => {𝔨 | aux_sym_1601 𝔨 N ∧ ∃ T ∈ K, aux_sym_7570 𝔨 T}.Finite) (by simp)
    (fun _ _ u v => v.subset fun _ ⟨i, T, m, j⟩ => ⟨i, T, u m, j⟩)
    (fun _ _ u v => (u.union v).subset fun _ ⟨i, T, m, j⟩ => m.imp (fun m => ⟨i, T, m, j⟩) fun m => ⟨i, T, m, j⟩) fun T₀ m => ?_
  choose δ hδ aux_sym_5513 using fun γ => aux_sym_6390.aux_sym_3679 a.G.f.fld_1768 a.l.aux_sym_1008 a.l.fld_164 a.l.fld_558 γ (s m)
  refine ⟨_, (((G.eventually_all.2 fun γ _ => aux_sym_5513 γ).filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin),
    (G.finite_toSet.biUnion fun γ _ => f.biUnion (t := fun 𝔫 => {𝔨 | aux_sym_8668 (aux_sym_345 (δ γ).1) 𝔨 𝔫}) fun 𝔫 _ => Set.Subsingleton.finite
      fun 𝔨 h h_step_22272 h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm).subset fun 𝔨 ⟨i, T, ⟨u, v⟩, j⟩ => ?_⟩
  obtain ⟨γ, g1, g2⟩ := hG _ ⟨T, v, rfl⟩
  obtain ⟨𝔫, e⟩ := aux_exists_lem_379 a.G (δ γ) 𝔨
  obtain ⟨t, -, t'⟩ := aux_lem_4573 a.G a.l (hδ γ) e
  exact Set.mem_biUnion g1 (Set.mem_biUnion ((h 𝔫 _ (u γ g1 c g2) (t N i)).1 ((t' T j.1).2.1 j)) e)
theorem aux_eq_lem_1194 {𝔩 : aux_sym_9078.Lie (g + r)} {T : aux_sym_3628 (g + r)} (n : aux_sym_5787 𝔩 T) :
    {Z | (∃ γ, AuxNs3229 γ ∧ Z = aux_sym_9078.aux_sym_47 γ.1 '' aux_sym_179 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite := by
  obtain ⟨aux_sym_8407, aux_sym_6691, -, aux_sym_5404⟩ := a.l.fld_172 g r g r
  obtain ⟨𝔭, p, q⟩ := (a.l.fld_1691 g r).2.1
  have m := (q T n.1).1.aux_lem_23197 a.l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  obtain ⟨𝔥, h⟩ := aux_sym_5404 _ 𝔩 _ m.2.1 le inf_le_right le_rfl
  obtain ⟨N, z⟩ := (a.l.aux_sym_3307 _ _).1 𝔥
  have h' : ∀ X ∈ aux_sym_179 𝔩 T, aux_sym_7570 𝔥 (aux_sym_2836 T X) := fun X u => (h _).2 ⟨T, X, rfl, m, m.aux_lem_26489.1 (aux_subset_lem_45 le T u), u⟩
  refine ((aux_mem_lem_307 a (K := aux_sym_2836 T '' K) (Set.image_subset_iff.2 fun X u => (aux_sym_8407 T X).1.2 ⟨n.1, s u⟩) (k.image
    ((continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_id).matrix_reindex _ _)) N).image
      fun 𝔪 => {X | aux_sym_7570 𝔪 (aux_sym_2836 T X)}).subset ?_
  rintro _ ⟨⟨γ, u, rfl⟩, X, v, v'⟩
  obtain ⟨δ, d, -, d'⟩ := aux_sym_6691 1 γ (fun _ => one_mulVec _) u
  simp only [aux_sym_324] at d'
  obtain ⟨𝔪, e⟩ := aux_exists_lem_379 a.G δ 𝔥
  obtain ⟨t, -, t'⟩ := aux_lem_4573 a.G a.l d e
  have w : ∀ X ∈ aux_sym_9078.aux_sym_47 γ.1 '' aux_sym_179 𝔩 T, aux_sym_7570 𝔪 (aux_sym_2836 T X) := Set.forall_mem_image.2 fun X u =>
    d' T n.1 X u.1 ▸ (t' _ (h' X u).1).2.1 (h' X u)
  refine ⟨𝔪, ⟨t N z, _, ⟨X, v', rfl⟩, w X v⟩, Set.ext fun X => ⟨fun u => ?_, w X⟩⟩
  have i := h' T (aux_mem_lem_1481 𝔩 n.1)
  obtain ⟨Y, j, e⟩ := (t' _ i.1).2.2.1.ge (((t' _ i.1).2.1 i).aux_lem_26489.2 u)
  obtain ⟨T₁, T₂, rfl, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := (h _).1 (i.aux_lem_26489.1 j)
  rw [d' _ aux_sym_7167.1 _ aux_sym_4350.1] at e
  obtain ⟨rfl, -, -, rfl⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨_, aux_sym_725, rfl⟩
end
open AuxNs6218
theorem continuous_lem_42 (B : AuxNs6218 g) : ContinuousOn B.aux_decl_311 (B.X r) := by
  obtain ⟨b, -, s⟩ := aux_sym_2902.AuxNs2056.eq_of_linear_map_lem_29 B.aux_sym_10830
  obtain ⟨l, hl⟩ := (aux_sym_2902.AuxNs2056.aux_sym_74 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 s.toAuxStruct24.aux_sym_9417)
  refine (aux_sym_2902.aux_sym_6279.linearMapDef_122 ℝ B.e).continuous_of_finiteDimensional.comp_continuousOn (.prodMk (.congr
    (((2 : ℝ)⁻¹ • l).continuous_of_finiteDimensional.comp_continuousOn ((a.G.f.fld_267 g).2.2.1.comp (f := fun z : B.P r => aux_sym_2832.aux_sym_358 z.1)
      (continuous_fst.matrix_submatrix _ _).continuousOn fun z m => m.1.2)) fun z m => ?_) continuousOn_snd)
  simp [s.aux_sym_822 (aux_sym_2832.aux_sym_358 z.1) m.1.2, ← LinearMap.comp_apply l, hl]

theorem aux_sym_5013 (y : AuxStruct44) (t : auxDef_6380) : compactDef_2 := fun g r B M l x _ n K s k => by
  have c := (continuous_lem_42 a B).mono s
  refine ⟨((aux_eq_lem_1194 a (K := Prod.fst '' K) (Set.image_subset_iff.2 fun z m => (s m).1) (k.image continuous_fst) n.1).image2
    (fun Z Z' => {z | z.1 ∈ Z ∧ B.aux_decl_311 z ∈ Z'}) ((y.aux_lem_14111 _ _ _ n.2).1 _ (Set.image_subset_iff.2 fun z m => aux_lem_4089 (s m))
      (k.image_of_continuousOn c))).subset ?_, ?_⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, z, w, w'⟩
    replace u := aux_sym_2832.aux_sym_9218 a.l u
    replace v := (((y.lv _ M).1 δ).1 v).1
    obtain ⟨η, e1, -, e2, -⟩ := (t g r B).1 γ u 1 (one_mem _)
    have i : ∀ (D : AuxStruct54) γ, γ ∈ D.aux_sym_5807 1 ↔ aux_sym_6671.auxDef_4889 D.L D.y₀ γ := fun D γ => ((y.lv D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
    have aux_sym_7858 := (i _ _).1 (mul_mem ((i _ _).2 ((aux_sym_2902.aux_sym_6279.aux_iff_lem_1739 B.aux_sym_10405 1 δ).2 ⟨(i _ _).1 (one_mem _), v⟩)) ((i _ _).2 e1))
    have o : ∀ {n} (u : aux_sym_3583 n ℝ), aux_sym_47 1 u = u := fun u => (congrArg (· *ᵥ u) aux_sym_6671.L.aux_eq_lem_9070).trans (one_mulVec u)
    have mu : ∀ γ δ (u : aux_sym_3583 B.E.n ℝ), aux_sym_47 (γ * δ) u = aux_sym_47 γ (aux_sym_47 δ u) := fun γ δ u =>
      (congrArg (· *ᵥ u) (aux_sym_6671.L.aux_eq_lem_4990 γ δ)).trans (mulVec_mulVec _ _ _).symm
    have aux_sym_755 : ∀ z ∈ B.X r, B.aux_decl_311 (aux_sym_192 γ δ z) = aux_sym_47 (aux_sym_2902.aux_sym_6279.aux_sym_352 B.e 1 δ * η) (B.aux_decl_311 z) := fun z m => by
      rw [mu, ← (e2 z m).2]
      exact ((aux_sym_2902.aux_sym_6279.aux_eq_lem_1239 1 δ _ _).trans (congrArg₂ _ (o _) (congrArg _ (o _)))).symm
    generalize aux_sym_2902.aux_sym_6279.aux_sym_352 B.e 1 δ * η = η at aux_sym_7858 aux_sym_755
    have j : ∀ z ∈ aux_sym_192 γ δ '' aux_sym_179 l x, z.1 ∈ aux_sym_9078.aux_sym_47 γ.1 '' aux_sym_2832.aux_sym_179 l.1 x.1 ∧ B.aux_decl_311 z ∈ aux_sym_47 η '' B.E.aux_sym_179 l.2 (B.aux_decl_311 x) :=
      Set.forall_mem_image.2 fun z m => ⟨⟨_, m.1, rfl⟩, _, m.2, (aux_sym_755 z (aux_mem_lem_1638 m.1.1 m.2.1)).symm⟩
    refine ⟨_, ⟨⟨γ, u, rfl⟩, _, (j z w).1, z, w', rfl⟩, _, ⟨⟨η, aux_sym_7858, rfl⟩, _, (j z w).2, z, w', rfl⟩,
      Set.ext fun z => ⟨fun ⟨⟨T, p, e⟩, q, p', e'⟩ => ?_, j z⟩⟩
    obtain ⟨b, m, f⟩ := v.2.ge ((B.aux_sym_10405.2.1 _ _).1 (e'.subst (motive := (· ∈ B.E.X)) (aux_sym_7858.2.le ⟨q, p'.1, rfl⟩))).2
    obtain rfl : aux_sym_192 γ δ (T, b) = z := Prod.ext e f
    replace e' := congrArg (aux_sym_47 η⁻¹) (e'.trans (aux_sym_755 _ ⟨p.1, m⟩))
    rw [← mu, ← mu, inv_mul_cancel, o, o] at e'
    exact ⟨_, ⟨p, e' ▸ p'⟩, rfl⟩
  · convert (isClosed_closure.preimage continuous_fst (t := closure (aux_sym_2832.aux_sym_179 l.1 x.1))).inter
      ((c.sub (continuousOn_const (c := B.aux_decl_311 x))).preimage_isClosed_of_isClosed k.isClosed (aux_sym_4713 l.2).closed_of_finiteDimensional) using 1
    exact Set.ext fun z => ⟨fun u => ⟨subset_closure u.1.1, u.2, u.1.2.2⟩,
      fun u => ⟨⟨(a.l.fld_256 g r _ _ n.1).2.2.1 _ (s u.2.1).1 u.1, aux_lem_4089 (s u.2.1), u.2.2⟩, u.2.1⟩⟩
end AuxNs1671.aux_sym_1764
