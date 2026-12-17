import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.Matrix.MatrixLinearMapRingHom13
set_option autoImplicit false

open AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix aux_sym_3085 aux_sym_3085.P.AuxNs292 in
theorem aux_sym_3085.P.aux_sym_294 (aux_sym_1796 : aux_sym_3085.auxDef_8021) (alg : aux_sym_3085.auxDef_9491) (aux_sym_2096 : aux_sym_3085.auxDef_9101) (aux_sym_951 : aux_sym_3085.matrixComplexDef_176) : aux_sym_3085.auxDef_3543 := by
  intro K _ A m c s T _ x τ ρ aux_sym_8060
  have B := s.emb.base
  have sg := s.emb.tr.sg
  have h_step_24422 := s.aux_sym_5355.sg
  have hπ : ∀ a, (aux_sym_5201 s.X.Ω (aux_sym_152 a), s.π a) ∈ s.u := fun a => (s.emb.aux_sym_8744.2 _ _).2 (s.aux_sym_5420 a).symm
  have hΛ : ∀ a, aux_sym_5201 s.X.Ω a ∈ s.Λ → a ∈ aux_sym_5109 A.dim := fun a h => s.emb.tr.ker.1 ((s.emb.aux_sym_8744.1 a).1 h)
  obtain ⟨H, ϑ, t0, -, t1, t2, aux_sym_9222, aux_sym_8421⟩ := s.emb.aux_sym_5344
  obtain ⟨P', hP'⟩ := aux_sym_68 h_step_24422
  have aux_sym_625 : ∀ z, ∃ b, aux_sym_5201 s.W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have ex : ∀ ψ : aux_sym_8736 A.dim (8 * A.dim), ∃ F : AuxStruct92 A →+ T, ψ ∈ s.Hom → aux_sym_3085.AuxNs292 s ρ ψ F ∧ aux_sym_8954 s.y (x ∘ F) := fun ψ => by
    by_cases h : ψ ∈ s.Hom
    · obtain ⟨N, hN⟩ := h.1
      obtain ⟨F, a, b⟩ := aux_sym_216 aux_sym_1796 alg aux_sym_2096 B sg h_step_24422 aux_sym_8060 hπ hΛ t0 t1 t2 aux_sym_9222 aux_sym_8421 hN h.2
      exact ⟨F, fun _ => ⟨fun N' hN' z p v w e => a z p v w (e.trans (aux_sym_1952 sg (fun r => (hN' r).symm.trans (hN r)) z)), b⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose F hF using ex
  refine ⟨F, fun ψ h => ?_⟩
  obtain ⟨N, hN⟩ := h.1
  have u := (hF ψ h).1 N hN
  refine ⟨(hF ψ h).1, (hF ψ h).2, fun a => aux_sym_8060.inj ((u _ _ _ (hπ a) (hN a)).trans (aux_sym_8060.tor _).symm), fun k => inj B sg h_step_24422 hπ hΛ hN k u,
    fun ψ' h' => AddMonoidHom.ext fun p => aux_sym_8060.inj ?_, fun f a aux_sym_2417 ha hf p => aux_sym_8060.inj ?_⟩
  · obtain ⟨N', hN'⟩ := h'.1
    have e : ∀ a, aux_sym_5201 s.W (aux_sym_152 ((ψ - ψ') a)) = (N - N') *ᵥ aux_sym_5201 s.X.Ω (aux_sym_152 a) := fun a => by
      rw [sub_mulVec, ← hN, ← hN', hP', hP', hP', ← map_sub]
      exact congrArg P' ((aux_sym_1168 _).map_sub _ _)
    obtain ⟨z, w⟩ := B.aux_sym_1139 p
    obtain ⟨b, hb⟩ := aux_sym_625 (N *ᵥ z)
    obtain ⟨b', hb'⟩ := aux_sym_625 (N' *ᵥ z)
    rw [AddMonoidHom.sub_apply, map_sub, u z p b w hb, (hF ψ' h').1 N' hN' z p b' w hb',
      (hF _ ⟨⟨_, e⟩, fun a k => sub_mem (h.2 a k) (h'.2 a k)⟩).1 _ e z p (b - b') w (by rw [sub_mulVec, ← hb, ← hb', hP', hP', hP', map_sub]),
      QuotientAddGroup.mk_sub]
  · obtain ⟨M, hM⟩ := (aux_sym_951 K A m c s f aux_sym_2417).2.2.2
    have e := aux_sym_105 B sg hπ hΛ (M := M) (a := a) fun b => by rw [← hf]; exact hM _ _ (hπ b)
    obtain ⟨z, w⟩ := B.aux_sym_1139 p
    obtain ⟨b, hb⟩ := aux_sym_625 (N *ᵥ (M *ᵥ z))
    rw [u _ _ b (hM z p w) hb]
    exact (hF _ ha).1 (N * M) (fun r => by rw [← mulVec_mulVec, ← e]; exact hN _) z p b w (by rw [← mulVec_mulVec, hb])
