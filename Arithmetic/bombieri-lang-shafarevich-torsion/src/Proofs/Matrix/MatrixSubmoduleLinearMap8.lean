import Proofs.Matrix.MatrixFinrankSubmoduleDefs
import Proofs.Polynomial.PolyMatrixSubmoduleIff

open Filter Topology UniformSpace
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_3155 : algHomComplexListDef → normDef_6 → auxDef_59 → auxDef_1936 → finrankComplexNormDef_3 := by
  intro aux_sym_2780 aux_sym_3444 str aux_sym_3958 S _ _ P hP r b ⟨hb, sp⟩
  obtain ⟨aux_sym_5702, e, e', -, -, -, aux_sym_442, -, -, -, -, -, -, -, -, ad, -⟩ := aux_sym_3444 S P hP.1
  obtain ⟨s1, s2⟩ := str S P hP
  have aux_sym_4919 := aux_sym_3958 S P hP
  have aux_sym_4684 : AuxStruct17 P.d P.d' := fun u v => by
    rw [e', LinearMap.add_apply, inner_add_right, ← aux_sym_5702.fld_9 u v, ← aux_sym_5702.adj u v, ← inner_add_left]
    exact congrArg (⟪·, v⟫_ℂ) (LinearMap.congr_fun e u)
  have aux_sym_9404 : ∀ y ∈ P.aux_sym_299, ∀ i, y.completion (b i) ∈ Submodule.span ℂ (Set.range b) := fun y m i =>
    sp.ge (s2 y m _ (sp.le (Submodule.subset_span ⟨i, rfl⟩)))
  have mu := fun y (m : y ∈ P.aux_sym_299) => (ad y m).elim fun y' h => AuxNs3085.mul hb (y := y) (y' := y') h.2.symm (aux_sym_9404 y m) (aux_sym_9404 y' h.1) (auxDef_10385 b) fun _ => rfl
  have m1 : auxDef_10385 b 1 = 1 := Matrix.ext fun i j => (congrArg (⟪b i, ·⟫_ℂ) (AuxNs3085.aux_eq_lem_10203 (b j))).trans (orthonormal_iff_ite.1 hb i j)
  have aux_sym_1412 : P.N ∈ P.aux_sym_299 := Algebra.subset_adjoin (Or.inl rfl)
  have aux_sym_3102 : P.L ∈ P.aux_sym_299 := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have h_step_23467 : P.Λ ∈ P.aux_sym_299 := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have aux_sym_5665 := (AuxNs3085.aux_decl_80 (auxDef_10385 b) m1 (T := P.T) fun x => ((mu _ (add_mem aux_sym_1412 (P.aux_sym_299.smul_mem (sub_mem aux_sym_3102 h_step_23467) _))).1 x).2).2
  have wt : ∀ X c, aux_sym_7418 P.h X c → aux_sym_7418 (auxDef_10385 b P.h) (auxDef_10385 b X) c := fun X c h => by
    unfold aux_sym_7418 at h ⊢
    rw [← ((mu _ aux_sym_442).1 X).1, ← ((mu _ aux_sym_442).1 X).2, ← map_sub, h, map_smul]
  have st : ∀ k ∈ Submodule.span ℂ (Set.range b), ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 k) ∧
      (Tendsto (fun j => P.aux_sym_310 (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.complexDef_409 (s j)) atTop (𝓝 0)) ∧
        Tendsto (fun j => P.aux_sym_2528 (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.complexDef_181 (s j)) atTop (𝓝 0) := fun k m => by
    obtain ⟨s, h1, h2⟩ := (s1 k).1.1 (sp.le m)
    exact ⟨s, h1, ⟨h2 _ (by simp), h2 _ (by simp)⟩, h2 _ (by simp), h2 _ (by simp)⟩
  have aux_sym_8367 : ∀ X ∈ [(P.d, P.d'), (P.aux_sym_310, P.complexDef_409), (P.aux_sym_2528, P.complexDef_181)], ∀ a ∈ (Submodule.span ℂ (Set.range b))ᗮ, AuxNs1780.AuxNs2332 X.2 a →
      ∃ s : ℕ → S, Tendsto (fun j => ((X.1 (s j) : S) : Completion S)) atTop (𝓝 a) := fun X m a aux_sym_9440 p => by
    obtain ⟨u, -, s, -, h⟩ := aux_sym_4919 a (sp ▸ aux_sym_9440) X m p
    exact ⟨s, h⟩
  refine ⟨?_, m1, mu, fun x x' h => Matrix.ext fun i j => (AuxNs3085.complex_eq_lem_222 h (b i) (b j)).symm.trans (inner_conj_symm _ _).symm, ?_, ?_,
    ⟨?_, wt _ _ hP.1.sl.hL, wt _ _ hP.1.sl.hΛ, ?_⟩, fun u => ?_, fun x β => AuxNs3085.bound hb _ _ (AuxNs3085.norm_le_of_complex_lem_104 x) β, ?_, fun s z t => ⟨AuxNs3085.aux_sym_9696 aux_sym_4684 ?_, AuxNs3085.aux_sym_9696 aux_sym_4684.symm z⟩⟩
  · rw [← sp, finrank_span_eq_card hb.linearIndependent, Fintype.card_fin]
  · exact (aux_sym_5665 _).symm.trans ((congrArg (auxDef_10385 b) hP.1.aux_sym_8744).trans (map_zero _))
  · exact (map_sum (auxDef_10385 b) _ _).trans (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (aux_sym_5665 _)))
  · rw [← ((mu _ aux_sym_3102).1 _).1, ← ((mu _ aux_sym_3102).1 _).2, ← map_sub, hP.1.sl.aux_sym_10223]
  · obtain ⟨n, hn⟩ := hP.1.sl.nil
    exact ⟨n, by rw [← (AuxNs3085.aux_decl_80 (auxDef_10385 b) m1 fun x => ((mu _ h_step_23467).1 x).2).1, hn, map_zero]⟩
  · rw [← sp]
    exact ⟨(AuxNs3085.size hb u).1, (AuxNs3085.size hb u).2, AuxNs3085.aux_iff_lem_1589 u⟩
  · refine List.forall_mem_cons.2 ⟨AuxNs3085.aux_sym_162 hb aux_sym_4684 (fun k m => (st k m).imp fun s h => ⟨h.1, ?_, ?_⟩) (aux_sym_8367 (P.d, P.d') (.head _)), List.forall_mem_cons.2
      ⟨AuxNs3085.aux_sym_162 hb aux_sym_5702.fld_9 (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.1⟩) (aux_sym_8367 (P.aux_sym_310, P.complexDef_409) (.tail _ (.head _))), List.forall_mem_singleton.2
        (AuxNs3085.aux_sym_162 hb aux_sym_5702.adj (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.2⟩) (aux_sym_8367 (P.aux_sym_2528, P.complexDef_181) (.tail _ (.tail _ (.head _)))))⟩⟩
    · have := h.2.1.1.add h.2.2.1
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e _).symm
    · have := h.2.1.2.add h.2.2.2
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e' _).symm
  · have : P.σ s = (-1 : ℂ) ^ 0 • s := ((aux_sym_2780 _ P.n P.T).2.2.2 S AuxNs3085.aux_sym_7793 0 s (Nat.zero_le _) (t.trans (by simp [aux_sym_118]))).2
    show -(P.σ (P.d (P.σ s))) = 0
    rw [this, map_smul, z, smul_zero, map_zero, neg_zero]

end aux_sym_7646.aux_sym_8701
