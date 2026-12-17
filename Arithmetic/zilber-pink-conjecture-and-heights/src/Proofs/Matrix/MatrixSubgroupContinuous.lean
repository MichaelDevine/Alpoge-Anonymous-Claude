import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.Matrix.MatrixSubgroupContinuousEq

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1671.AuxNs6376
open aux_sym_6671 AuxNs6218 Matrix
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {V W : Set (B.P r)} {l l' : B.L r} {p q : B.P r}
theorem _root_.AuxNs5269.aux_lem_19881 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (a : AuxStruct182) (x : AuxStruct44) : AuxNs5269.auxDef_14132 aux_sym_6518 := by
  intro aux_sym_4629 t aux_sym_3555 l1 _ _ fx _ _ al aux_sym_10903 cm S mk g
  refine AuxNs893.AuxNs873.mono (AuxNs893.AuxNs873.aux_decl_400 (lb.good g) (AuxNs893.AuxNs873.aux_decl_400 (al g) (mk g))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, al, mk⟩ r 𝔲 𝒟 aux_sym_9946 B
  obtain ⟨aux_sym_10261, az⟩ := (S.C B.D).base M M0 aux_sym_9946
  replace al := al r 𝔲 𝒟 aux_sym_9946 B _ _ _ aux_sym_10261
  obtain ⟨ζ₁, aux_sym_7014, mk⟩ := mk r 𝔲 𝒟 aux_sym_9946 B
  obtain ⟨h_step_10285, z0, aux_sym_1305⟩ := aux_sym_168 (aux_sym_2832.iff_of_complex_lem_70.1 (aux_sym_2832.aux_mem_lem_50 M0)) az
  obtain ⟨ζ, z, f⟩ := aux_sym_168 z0 aux_sym_7014
  have b := a.b.aux_sym_9596 g r M c 𝒯 hg
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, aux_sym_7570 l p → aux_sym_5787 l p := fun h => ((L2 _ _).1 h).1
  have h_step_53111 : ∀ {l : B.L r} {p}, aux_sym_7570 l p → aux_sym_179 l p ⊆ B.X r := fun h => ((L2 _ _).2 (no h)).2.1
  have h_step_29963 : ∀ {l : B.L r} {p}, aux_sym_7570 l p → AuxNs6218.aux_sym_1032 M (aux_sym_179 l p) ⊆ B.X r := fun h _ u =>
    let ⟨_, k, _⟩ := aux_le_lem_7532 a t l1 aux_sym_9946 h u
    h_step_53111 k.1 ((L2 _ _).2 (no k.1)).1
  refine ⟨ζ, z, ?_, ?_, fun p hp => ⟨⟨⟨_, p, (L1 p hp).1, le_sup_right, rfl⟩, aux_mem_lem_2483 ((L2 _ _).2 (no (L1 p hp).1)).1⟩, ?_⟩,
    fun σ s p hp => ?_, fun N => ?_⟩
  · obtain ⟨𝔭, hp, h⟩ := (a.l.fld_1691 g r).2.1
    obtain ⟨τ, hτ⟩ := (a.G.f.fld_267 g).2.2.2
    have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.fld_558 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
    have A : ∀ p ∈ B.X r, aux_sym_7570 (𝔭, ⊤) p := fun p u => ⟨(h p.1 u.1).1, aux_lem_4089 u, fun _ _ _ _ => trivial, L.aux_lem_29828⟩
    exact ⟨_, _, A _ m, fun Y u => (hp Y).2 ((L1 _ m).2.1.1.2.1 Y u),
      Set.Subset.antisymm (fun p u => aux_mem_lem_2483 ((((L2 _ _).1 (A _ m)).2 p).2 (A p u))) (h_step_29963 (A _ m))⟩
  · rintro _ ⟨l, q, h, u, rfl⟩
    obtain ⟨N, hN⟩ := aux_eq_lem_16590 𝒟
    have cc : ∀ k, ContinuousOn (fun T => aux_sym_2832.co M T k) (aux_sym_2832.aux_sym_10858 g r) := fun k T v =>
      (((a.b.hB1 g r).1 T v).2.2.1 _).continuousAt.continuousWithinAt
    refine ⟨(al l q (no h) u).1, of_complex_continuous_lem_11 a.G.f.fld_560 (fun i => ContinuousOn.mul (continuousOn_finset_prod _ fun k _ =>
      ((cc k).comp continuousOn_fst fun p v => (h_step_29963 h v).1).pow _)
      (((x.aux_lem_9062 B.D).2.1 _ (aux_sym_10261.aux_sym_5811 i.2).1).1.comp continuousOn_snd fun p v => (h_step_29963 h v).2))
      (fun p v => aux_ne_zero_lem_73 (𝒟.aux_sym_82 (h_step_29963 h v).1) (aux_sym_10261.model.ne _ (h_step_29963 h v).2)) fun p v => ?_⟩
    obtain ⟨l', k, -⟩ := aux_le_lem_7532 a t l1 aux_sym_9946 h v
    refine closure_mono (fun w m => ?_) (aux_sym_10903 g r B M c 𝒯 hg l' p k.1)
    refine ⟨k.2 m.1, fun i j => ?_⟩
    obtain ⟨o, ho⟩ := (b.off w.1 m.1.1.1).2 none
    exact (aux_eq_lem_2766 (x := 𝒟.θ w.1) (x' := (S.C B.D).θ M w.2) j i).symm ▸
      mul_mem (mem_of_subfield_complex_lem_4 hN (Function.ne_iff.2 ⟨_, ho⟩) m.2.1 _ _) (cm _ _ M _ M0 aux_sym_9946 m.2.2 _ _)
  · rintro _ ⟨⟨l, q, h, u, rfl⟩, m⟩
    obtain ⟨l', k, k'⟩ := aux_le_lem_7532 a t l1 aux_sym_9946 h m
    exact aux_lem_19605 a (h_step_53111 h) ((aux_subset_lem_45 (l := aux_sym_2974 𝔲 p) ⟨sup_le (k.1.1.aux_le_lem_7911 a.l) (k' 𝔲 u), sInf_le k.1.2.2⟩ p).trans k.2)
  · obtain ⟨s1, s2⟩ := aux_sym_1305 σ (f σ s).1
    obtain ⟨T, u, m, c1⟩ := a.b.aux_sym_1388 g r M M0 hg.aux_sym_7594 σ s1 p.1 hp.1
    obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 aux_sym_9946 s2
    obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
    have c0 := of_complex_lem_422 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
    obtain ⟨w, n⟩ := (mk σ (f σ s).2 p hp).2 _ c0
    have aux_sym_5336 := (L1 p hp).2.2.2
    have aux_sym_5555 := (L1 _ c0.2.1).2.2.2
    rw [(a.b.fld_2635 g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (aux_sym_4629 S B.E σ _ _ w n).1, ← aux_sym_5336] at aux_sym_5555
    exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel aux_sym_5555).trans
      (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
  · obtain ⟨c', F, c0, aux_sym_5389, aux_sym_3555⟩ := aux_sym_3555 g r B
    choose 𝒩 h_step_2036 h_step_34408 using fun p : aux_sym_5527 B.E.n × B.D.AuxNs3719 => (fx g r B).2 p.1 p.2 c' N c0
    obtain ⟨s, hs⟩ := b.fin
    have aux_sym_4494 := ((x.idx B.D).1 M M0).2
    refine ((s.finite_toSet.prod ((Set.finite_range fun k : _ ⧸ (B.D.aux_sym_5807 M).subgroupOf (B.D.aux_sym_5807 1) => k.out.1).prod
      (aux_sym_5389.biUnion fun p _ => h_step_2036 p))).image fun k => AuxNs6218.aux_sym_1032 M (aux_sym_192 k.1⁻¹ k.2.1⁻¹ '' {z | aux_sym_7570 k.2.2 z})).subset ?_
    rintro _ ⟨-, l, q, h, sz, rfl⟩
    obtain ⟨γ, g1, δ, g2, k, aux_sym_5336, aux_sym_5555⟩ := aux_sym_3555 q (h_step_53111 h ((L2 _ _).2 (no h)).1)
    obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ g1 δ g2
    obtain ⟨l', -, -, aux_sym_9222, aux_sym_8421⟩ := t2 l
    obtain ⟨-, aux_sym_9739, aux_sym_7625, -⟩ := aux_sym_8421 q (no h)
    obtain ⟨γ', aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := (hs γ g1).2
    have aux_sym_4651 := QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := (B.D.aux_sym_5807 M).subgroupOf (B.D.aux_sym_5807 1))
      (QuotientGroup.mk ⟨δ, aux_sym_2902.aux_sym_10111 (one_dvd 3) g2⟩))
    refine ⟨(γ', _, l'), ⟨aux_sym_8244, ⟨QuotientGroup.mk ⟨δ, aux_sym_2902.aux_sym_10111 (one_dvd 3) g2⟩, rfl⟩, Set.mem_biUnion aux_sym_5336 ((h_step_34408 k l' _ aux_sym_5555 (aux_sym_9222 N sz)).1 (aux_sym_9739 h))⟩,
      .trans (congrArg _ ?_) (aux_eq_lem_8051 a (h_step_53111 h) aux_sym_1654 aux_sym_4651)⟩
    rw [show {z | aux_sym_7570 l' z} = aux_sym_192 γ δ '' aux_sym_179 l q from aux_sym_7625 ▸ Set.ext fun z => (((L2 _ _).1 (aux_sym_9739 h)).2 z).symm, Set.image_image]
    exact Set.image_congr fun z u => aux_lem_29333 a g1 (aux_sym_2832.aux_lem_7420 a.l aux_sym_10718) _ _ (h_step_53111 h u)
end AuxNs1671.AuxNs6376
end
