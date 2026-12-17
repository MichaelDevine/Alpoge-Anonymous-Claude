import Proofs.NumberField.NumberFieldMatrixFinrank28
set_option autoImplicit false

theorem aux_sym_3085.P.aux_decl_336 (aux_sym_1184 : aux_sym_3085.auxDef_13933) (aux_sym_6125 : aux_sym_3085.auxDef_578) : aux_sym_3085.auxDef_11640 := by
  intro K _ A m c s
  obtain ⟨H, ϑ, t1, -, t2, aux_sym_9222, -⟩ := s.emb.aux_sym_5344
  have q := (aux_sym_6125 _ _ s.e s.Λ s.u s.emb.base (Fin m) H s.y ⟨ϑ, t1, t2, aux_sym_9222⟩).1
  have e : ∀ P, aux_sym_3085.ht (s.y (aux_sym_3085.up A P)) = c.aux_decl_136 P := ((aux_sym_1184 K A m c).2.2 s.y s.emb.aux_sym_1184).2.2.2.1
  have e1 : ∀ P, (fun n : ℕ => c.aux_decl_136 (n • P) / (n : ℝ) ^ 2) = fun n : ℕ => (aux_sym_3085.ht ∘ s.y) (n • aux_sym_3085.up A P) / (n : ℝ) ^ 2 := fun P => funext fun n =>
    congrArg (· / (n : ℝ) ^ 2) ((e _).symm.trans (congrArg (aux_sym_3085.ht ∘ s.y) (map_nsmul (aux_sym_3085.up A) n P)))
  have e2 : ∀ P, aux_sym_3085.aux_sym_7115 c.aux_decl_136 P = aux_sym_3085.aux_sym_7115 (aux_sym_3085.ht ∘ s.y) (aux_sym_3085.up A P) := fun P => congrArg (Filter.limUnder Filter.atTop) (e1 P)
  refine ⟨⟨fun a => ?_, fun a => (q.2.1 _).trans_eq (e2 a).symm, fun a b => ?_⟩, e2⟩
  · rw [e1, e2]
    exact q.1 _
  · rw [e2, e2, e2, e2, map_add, map_sub]
    exact q.2.2 _ _
