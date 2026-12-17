import Proofs.LinearMap.LinearMapNnrealFinset

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem aux_lem_8937 : auxDef_13833 := by
  intro cl co la aux_sym_4032 aux_sym_9323 sg L ι _ S f π D z N hD hp
  have := (S.aux_sym_5632 S.pos.some).fld_2218
  let α : (∀ i, S.K i) → S.aux_sym_10325 → ℤ → L := fun g β i => β.2.aux_decl_4 (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(aux_sym_7843 (α 1) (α (x * f)) + aux_sym_7843 (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := aux_sym_9323 L S n z fun β => (hp β).1
  choose T hT aux_sym_4960 using hT
  obtain ⟨Γ, aux_sym_8265⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
  have := aux_sym_4032 L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ aux_sym_8265 (aux_sym_4960 f) (aux_sym_4960 1) (aux_sym_4960 x) (aux_sym_4960 (x * f))
    (LinearMap.ext fun g => funext fun i => by
      simpa [hT, auxDef_10302] using LinearMapNnrealNs.split la (S.X i) n (f i) (g i))
    (fun β i hi => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2 i (by convert hi)) (by
      convert hτ using 1
      simp only [finsetDef_237, matrixTraceFinsetDef, hY, hT, aux_sym_10202])
  simp only [aux_sym_10202]
  push_cast at this ⊢
  linear_combination this / 6

end aux_sym_5167.AuxNs6291.AuxNs253
