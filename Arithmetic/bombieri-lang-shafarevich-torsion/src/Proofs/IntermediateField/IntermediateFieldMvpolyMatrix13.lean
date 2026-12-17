import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom3
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly37
set_option autoImplicit false

open MvPolynomial Set

namespace AuxNs2186.AuxNs3602
open AuxNs2186.IntermediateFieldDerivationNs47 (auxDef_1707)
theorem aux_sym_9758 {L μ ν : Type} [Field L] {C : ℕ} {y : ν → L} {e : μ → ν} (he : Function.Injective e) {x : μ → L} (h : y ∘ e = x) {t : L} (v : auxDef_1707 C x t) : auxDef_1707 C y t := by
  obtain ⟨Q, ⟨d, c⟩, v⟩ := v
  refine ⟨rename e Q, ⟨(totalDegree_rename_le _ _).trans d, fun β => ?_⟩, by rw [aeval_rename, h, v]⟩
  by_cases z : (rename e Q).coeff β = 0
  · rw [z]
    exact Nat.zero_le _
  · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero e Q β z
    rw [coeff_rename_mapDomain e he]
    exact c u

open aux_sym_9017 AuxNs5267.aux_sym_2504.J IntermediateField in
theorem aux_lem_1734 (rel : AuxNs2186.auxDef_3761) (aux_sym_4886 : AuxNs2186.auxDef_14138) (aux_sym_882 : AuxNs2186.auxDef_8046) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9394 : aux_sym_9017.cardDef_144) (wd : aux_sym_4033.aux_sym_7037.mvpolyEventuallyFilterDef_2) (aux_sym_8874 : AuxNs2186.mvpolyAlgHomAevalDef_40) : AuxNs2186.intermediateFieldAlgHomDef_22 := by
  obtain ⟨c₀, h₀, aux_sym_8874⟩ := aux_sym_8874
  obtain ⟨c₁, h₁, rel⟩ := rel
  obtain ⟨c₂, h₂, aux_sym_4886⟩ := aux_sym_4886
  refine ⟨fun σ => 4 * (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1) ^ (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1), (IntermediateFieldDerivationNs47.aux_sym_158 h₁ h₂).comp h₀, fun σ => ?_⟩
  obtain ⟨le, aux_sym_8874⟩ := aux_sym_8874 σ
  beta_reduce
  generalize c₀ σ = τ at le aux_sym_8874 ⊢
  have lc : τ ≤ 4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) := by
    have := IntermediateFieldDerivationNs47.aux_sym_117 (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) le_rfl
    omega
  refine ⟨le.trans lc, ?_⟩
  intro k _ _ _ L W _ _ _ _ N hN X ξ cut gen h_step_53533 aux_sym_5807 ne aux_sym_5737
  obtain ⟨w, top, H⟩ := aux_sym_8874 k L W N hN X ξ cut gen h_step_53533 aux_sym_5807 ne
  obtain ⟨j₀⟩ := ne
  have aux_sym_2268 : ¬ Algebra.IsAlgebraic k W := fun _ => aux_sym_5737 (eq_bot_of_isAlgClosed_of_isAlgebraic ⊤)
  obtain ⟨n, z, D₀, m, g, aux_sym_3795, du, m0, hm, aux_sym_6713, aux_sym_6612, r1⟩ := aux_sym_5807
  have nN : n ≤ N := by
    obtain ⟨Y, hY⟩ := AuxStruct38.aux_decl_33 ξ h_step_53533
    simpa using ((aux_sym_3795.1.map' j₀.injective).cardinalMk_le_trdeg.trans hY.cardinalMk_eq_trdeg.ge).trans (Cardinal.mk_set_le Y)
  have fg : AuxNs15 k W := AuxStruct38.aux_lem_433 top
  obtain ⟨Y, hY⟩ := AuxStruct38.aux_decl_33 w top
  obtain ⟨hn, s, ty⟩ := IntermediateFieldDerivationNs47.aux_sym_204 hY aux_sym_3795
  obtain ⟨D, aux_sym_4243, -⟩ := (aux_sym_7649 k W fg (Fin n) _ ty).1
  obtain ⟨aux_sym_9461, aux_sym_5952⟩ := (aux_sym_7649 k W fg (Fin n) z aux_sym_3795).2 _ D aux_sym_4243
  replace aux_sym_5952 := aux_sym_5952 D₀ ⟨fg, aux_sym_3795, fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply⟩
  have aux_sym_1573 : ∀ o : Option (Fin n), AuxStruct77 D m (fun _ => 1) (o.elim g (fun i => g * z i) * aux_sym_7980 D z ^ m) := fun o =>
    IntermediateFieldDerivationNs47.aux_sym_7737 (by cases o; exacts [aux_sym_6612, r1 _]) aux_sym_5952
  have aux_sym_1305 := mul_ne_zero aux_sym_6713 (pow_ne_zero m aux_sym_9461)
  have : Nonempty (Fin τ) := ⟨⟨0, by omega⟩⟩
  obtain ⟨π, li⟩ := (Fin.castLE_injective lc).hasLeftInverse
  refine ⟨n, nN.trans hN, m, hm, Sum.elim (w ∘ π) (w ∘ s), fun o => o.elim g (fun i => g * z i) * aux_sym_7980 D z ^ m, fun j => ?_⟩
  obtain ⟨a, b, ha, hb, hw⟩ := H j
  have aux_sym_1168 := rel τ k N (hN.trans le) X L ξ a b (cut.imp fun T h => ⟨fun A u => (h.1 A u).trans le, h.2⟩) gen ha hb
  have aux_sym_3389 : aeval ξ b ≠ 0 := fun e => aux_sym_5737 (top.symm.trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [(_root_.map_eq_zero j).1 ((hw i).trans (by rw [e, div_zero]))]
    exact zero_mem _)))
  have aux_sym_4713 : ∀ θ ∈ aux_sym_251 k w, ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ c₁ τ ∧
      aeval (Fin.cons θ (w ∘ s) : Fin (n + 1) → W) A = 0 := fun θ h_step_49861 => by
    have sp : ∀ x ∈ aux_sym_251 k w, j x ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) := fun x h =>
      Submodule.mem_comap.1 <| (Submodule.span_le (p := Submodule.comap j.toLinearMap (Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b)))).2 (range_subset_iff.2 fun i =>
        show j (w i) ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) from Submodule.subset_span ⟨i, (hw i).symm⟩) h
    obtain ⟨A, aux_sym_2105, dA, eA⟩ := aux_sym_1168 (n + 1) (by simpa using hn) (j ∘ Fin.cons θ (w ∘ s))
      (Fin.cases (sp _ h_step_49861) fun i => sp _ (Submodule.subset_span ⟨s i, rfl⟩)) (IntermediateFieldDerivationNs47.aux_sym_242 j ty _)
    exact ⟨A, aux_sym_2105, dA, (_root_.map_eq_zero j).1 ((comp_aeval_apply _ j A).trans eA)⟩
  obtain ⟨d, d0, hd⟩ := aux_sym_4886 (τ + c₁ τ) τ (by omega) m (by omega) k W fg (Fin n) _ D aux_sym_4243 w (range_comp_subset_range _ _) top fun θ h_step_49861 =>
    let ⟨_, aux_sym_2105, dA, eA⟩ := aux_sym_4713 θ h_step_49861
    IntermediateFieldDerivationNs47.opt _ _ aux_sym_2105 (dA.trans (Nat.le_add_left _ _)) eA
  obtain ⟨κ, -, h1, h2⟩ := IntermediateFieldDerivationNs47.aux_sym_265 (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) j (hN.trans le) hn (by omega) 0 ξ a b ha hb aux_sym_3389 w hw s ty.1
    (fun l => (aux_sym_4713 _ (Submodule.subset_span ⟨l, rfl⟩)).imp fun A h => ⟨h.1, h.2.1.trans (by omega), h.2.2⟩)
    (fun o => o.elim g (fun i => g * z i) * aux_sym_7980 D z ^ m) d0 fun o => (IntermediateFieldDerivationNs47.aux_sym_5331 w _ _ (hd _ fun O aux_sym_8177 => by
      rcases o with _ | o
      · have := (aux_sym_9394 k W fg (Fin n) _ D aux_sym_4243 O aux_sym_8177).1.pow m
        rw [mul_one, one_pow, ← pow_mul, Fintype.card_fin] at this
        exact this.mono ((pow_le_pow_left' (aux_lem_31587 (range_comp_subset_range _ _)) _).trans
          (pow_le_pow_right' (aux_le_lem_338 _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))))
      · exact (aux_sym_1573 o O aux_sym_8177).mono (one_le_pow_of_one_le' (aux_le_lem_338 _ _) _))).imp fun P h => ⟨h.1.trans (by omega), h.2⟩
  have aux_sym_10744 : ∀ {μ : Type} [Fintype μ] {C : ℕ} {y : μ → L} {t : L}, auxDef_1707 C y t → aux_sym_4033.aux_sym_7037.Val C y t := fun ⟨Q, h, e⟩ =>
    ⟨Q, (wd _ Q _).1 h.1 h.2, e⟩
  have h3 := fun l => (h1 l).imp (fun ⟨c, c0, v, e⟩ => (⟨c, c0, fun l => aux_sym_10744 (v l), e⟩ : aux_sym_4033.aux_sym_7037.aux_sym_9507 _ _ _))
    fun ⟨t, t0, v, v'⟩ => (⟨t, t0, aux_sym_10744 v, aux_sym_10744 v'⟩ : aux_sym_4033.aux_sym_7037.auxDef_11332 _ _ _)
  have he := Function.injective_id.sumMap ((Fin.castLE_injective lc).sumMap (Function.injective_id (α := Fin n)))
    (α := Fin (4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1)))
  have hx : Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim (w ∘ π) (w ∘ s)) ∘ Sum.map id (Sum.map (Fin.castLE lc) id) =
      Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim w (w ∘ s)) := funext fun i => by
    rcases i with i | i | i
    exacts [rfl, congrArg (fun l => j (w l)) (li i), rfl]
  refine ⟨κ, top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨.inl (i.castLE lc), congrArg w (li i)⟩))), ty, ?_,
    ⟨Nat.pos_of_ne_zero fun e => aux_sym_2268 (aux_sym_3795.isEmpty_iff_isAlgebraic.1 ⟨fun i => by have := i.2; omega⟩), m0, (_root_.map_ne_zero j).2 aux_sym_1305,
      Sum.forall.2 ⟨fun i => h3 (π i), fun i => h3 (s i)⟩, fun o => let ⟨t, t0, v, v'⟩ := h2 o; ⟨t, t0, aux_sym_10744 (aux_sym_9758 he hx v), aux_sym_10744 (aux_sym_9758 he hx v')⟩⟩,
    fun o p => aux_sym_882 k W fg (Fin n) _ D aux_sym_4243 m _ p (aux_sym_1573 o)⟩
  convert aux_sym_3795.1 using 2 with i
  exact (div_eq_iff aux_sym_1305).2 (show g * z i * aux_sym_7980 D z ^ m = _ by ring)
end AuxNs2186.AuxNs3602
