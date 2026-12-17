import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.Submodule.SubmoduleLinearMapAlgHomNeZero
set_option autoImplicit false

open CategoryTheory aux_sym_3085.P.AuxStruct27

theorem aux_sym_3085.P.gen (aux_sym_1184 : aux_sym_3085.auxDef_13933) (hul : aux_sym_3085.auxDef_7185) (aux_sym_6682 : aux_sym_3085.auxDef_6731) (aux_sym_951 : aux_sym_3085.matrixComplexDef_176) : aux_sym_3085.aux_sym_8992 := by
  intro K _ A m c s S ⟨n₀, n0, den⟩ p n pp aux_sym_2030 P hP
  obtain ⟨H, ϑ, t1, -, t2, aux_sym_9222, aux_sym_8421, -⟩ := s.emb.aux_sym_5344
  have b := s.emb.base
  choose ad eqv h_step_9104 N hN using fun f : {f : aux_decl_845 A // IsMonHom f} => aux_sym_951 K A m c s f.1 f.2
  let φ : {f : aux_decl_845 A // IsMonHom f} → AuxStruct92 A →+ AuxStruct92 A := fun f => .mk' (push f.1) (ad f)
  have hN' : ∀ f z P, (z, P) ∈ s.u → ((N f).mulVecLin z, φ f P) ∈ s.u := hN
  obtain ⟨U, n₁, n1, u1, aux_sym_8753⟩ := hul _ _ s.e s.Λ s.u b _ H s.y (AddSubgroup.closure (up A '' S)) ⟨ϑ, t1, t2, aux_sym_9222⟩
  have s1 := aux_sym_60 (fun f => (N f).mulVecLin) φ U b.ker.1 hN'
  have s2 := aux_sym_4680 (fun f => (N f).mulVecLin) U u1
  have top := aux_sym_6682 _ _ s.e s.Λ s.u b _ H ϑ s.y _ (n₁ * n₀) t1 t2 aux_sym_9222 aux_sym_8421 (mul_ne_zero n1 n0) (fun z hz => Submodule.span_mono s1 (s2 z hz)) fun a e q hq =>
    ((aux_sym_1184 K A m c).2.2 s.y s.emb.aux_sym_1184).2.2.2.2 {Q | n₀ • Q ∈ aux_sym_3085.module S} den a e q (by
      rintro _ ⟨Q, hQ, rfl⟩
      refine hq _ (aux_sym_3679 (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.aux_sym_1139 (up A '' S) n₁ (fun z a ha h => (aux_sym_8753 z a h).2 (AddSubgroup.subset_closure ha)) n₀ _ ?_)
      rw [← map_nsmul]
      refine AddSubgroup.mem_comap.1 ((AddSubgroup.closure_le ((AddSubgroup.closure {b | ∃ f, ∃ c ∈ up A '' S, b = φ f c}).comap (up A))).2 ?_ hQ)
      rintro _ ⟨R, hR, f, hf, rfl⟩
      exact AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨⟨f, hf⟩, _, ⟨R, hR, rfl⟩, h_step_9104 ⟨f, hf⟩ R⟩))
  obtain ⟨z, hz⟩ := b.aux_sym_1139 P
  have hl : n • z ∈ s.Λ := (b.ker.1 _).1 (by
    have h := nsmul_mem hz n
    rwa [Prod.smul_mk, hP] at h)
  obtain ⟨k, aux_sym_5270, hk⟩ := aux_decl_279 s.Λ b.aux_sym_5846.1 b.aux_sym_5846.2 _ (fun w hw => (s1 hw).2) _ hl (s2 _ (top.ge Submodule.mem_top))
  refine aux_decl_348 (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.ker.2 b.tor _ pp aux_sym_2030 (fun f z a n' h1 h2 h3 h4 => ?_) hz hP aux_sym_5270 hk
  apply AddSubgroup.subset_closure
  exact ⟨f.1, a, n', f.2, (aux_sym_8753 z a h2).1 h1, h3, h4, rfl⟩
