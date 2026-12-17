import Proofs.LinearMap.LinearMapRingHomNnreal

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem LinearMapNnrealNs.split (la : derivationDef_52) {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (X : Frame k F) (n : ℤ) (f q : F) : aux_decl_27 X n (aux_sym_31 X f) q + aux_decl_27 X n (aux_sym_31 X f) q =
      aux_decl_27 X n (aux_sym_31 X 1) (aux_decl_27 X n (aux_sym_31 X (X.x * f)) q) - aux_decl_27 X n (aux_sym_31 X (X.x * f)) (aux_decl_27 X n (aux_sym_31 X 1) q) +
        (aux_decl_27 X n (aux_sym_31 X f) (aux_decl_27 X n (aux_sym_31 X X.x) q) - aux_decl_27 X n (aux_sym_31 X X.x) (aux_decl_27 X n (aux_sym_31 X f) q)) := by
  rw [(la k F X).2.2.1, (la k F X).2.2.1]
  simp [aux_decl_27, X.hD]
  ring

theorem aux_lem_11436 : auxDef_8976 := by
  intro cl co la aux_sym_4032 cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.fld_2218
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : aux_sym_9762 k F → F, (∀ P : aux_sym_9762 k F, P.aux_sym_61 (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.aux_sym_350 := by
    refine ⟨fun P => if P ∈ D then z P else P.aux_sym_350, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.aux_eq_lem_12895 cl.fld_1474
  let α : F → aux_sym_9762 k F → ℤ → k := fun g P i => P.aux_decl_4 (z' P) i (g * X.D (z' P))
  refine ⟨(aux_sym_7843 (α 1) (α (X.x * f)) + aux_sym_7843 (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT aux_sym_4960 using hT
  have := aux_sym_4032 k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [hq.2, aux_iff_lem_444 cl, hG], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, fun v => ?_⟩
    (aux_sym_4960 f) (aux_sym_4960 1) (aux_sym_4960 X.x) (aux_sym_4960 (X.x * f)) (LinearMap.ext fun g => by simpa [hT] using LinearMapNnrealNs.split la X n f g)
    (fun P i hi => ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi) ⟨m, fun i => ?_, ?_⟩
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (aux_iff_lem_444 cl).1 (he x hx j).1 P) _
        (by rw [aux_sym_6568]; omega)
  · obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by simp [h, hQ])⟩
  · by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  · rw [hT]
    refine (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx]
  · refine hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx, hT]

end aux_sym_5167.AuxNs6291.AuxNs253
