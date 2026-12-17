import Proofs.NumberField.NumberFieldPlaceMvpoly35
import Proofs.NumberField.NumberFieldDerivationMvpoly7

noncomputable section
namespace aux_sym_5167.AuxNs409
open AuxNs2565 aux_sym_4157 NumberField Height MvPolynomial Module V V.AuxNs417 V.AuxNs417.AuxNs100

theorem aux_lem_22297 : auxDef_5002 := by
  intro 𝒟 err h_step_41594 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := h_step_41594 M.P
    {k : S.Frame // (∀ i, aux_sym_313 M k i ≠ 0) ∧ M.P.aux_sym_10671 (aux_sym_313 M k) ≠ 0} (fun k => aux_sym_313 M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aux_sym_1508 p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (aux_sym_313 M p.1 p.2)⁻¹), fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d hd
  refine ⟨C, ?_⟩
  intro F _ _ h_step_23571 x v z hx _ hG hq hX a b ha hb
  have h_step_12402 : ∀ l, AuxNs2277 z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have h_step_39502 : ∀ j l, M.P.aux_sym_1508 j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aux_sym_1508 p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (aux_sym_313 M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (aux_sym_313 M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have aux_sym_2511 : ∀ j l, AuxNs2277 z (M.P.aux_sym_1508 j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, h_step_39502 j l⟩) = v (M.free j).1 := by
      refine eq_of_mvpoly_aeval_lem_2 S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, h_step_39502 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, h_step_39502 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have aux_sym_6589 := AuxNs2277.aux_sym_39 Finset.univ fun l =>
          (AuxNs2277.aeval h_step_12402 (pderiv l (S.ρ i))).mul (AuxNs2277.aux_lem_528 (z := z) ⟨_, h_step_39502 j l⟩)
        rw [← aeval_eq_of_derivation_lem_3, M.zero i, map_zero] at aux_sym_6589
        rw [← aux_sym_6589.aux_eq_zero_lem_13]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨h_step_39502 j l, congrFun hw l⟩
  have hU : ∀ k i, AuxNs2277 z (aux_sym_313 M k i) (S.aux_sym_8902 lead x k (M.free i)) := by
    intro k i
    simp only [aux_sym_313, System.aux_sym_8902, div_eq_mul_inv]
    exact ((h_step_12402 _).mul ((h_step_12402 _).aux_decl_130 (hinv _))).add (AuxNs2277.natCast _)
  have aux_sym_5952 : ∀ k, AuxNs2277 z (M.P.aux_sym_10671 (aux_sym_313 M k)) (S.matrixDetDef_8 lead x v k) := by
    intro k
    have h := AuxNs2277.det (z := z) (M := Matrix.of fun i j => M.P.aux_sym_1508 j (aux_sym_313 M k i) / aux_sym_313 M k i)
      fun i j => of_derivation_lem_70 (M.P.aux_sym_1508 j) (k.2.2 (M.free i) : ℕ) (h_step_12402 _) (h_step_12402 _) (hinv _) (aux_sym_2511 j _)
        (aux_sym_2511 j _) (hUinv k i)
    refine h.aux_lem_308 ?_
    rw [System.matrixDetDef_8, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_step_47818 : ∀ k, (S.matrixDetDef_8 lead x v k ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x k t ≠ 0) →
      (∀ i, aux_sym_313 M k i ≠ 0) ∧ M.P.aux_sym_10671 (aux_sym_313 M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.aux_eq_zero_lem_13
    · have h := aux_sym_5952 k
      rw [h0] at h
      exact h.aux_eq_zero_lem_13
  have key := hC F h_step_23571 z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_step_47818 _ (ha w)⟩) (fun w => ⟨b w, h_step_47818 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold aux_sym_5267
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(aux_sym_5952 (a w)).aux_lem_611]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.aux_sym_8902 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (aux_sym_313 M (b w) i)) ≠ 1 := by
      have aux_sym_6589 : ∀ i, z.val (aux_sym_313 M (b w) i) = S.aux_sym_8902 lead x (b w) (M.free i) := fun i => (hU (b w) i).aux_lem_611
      simp only [aux_sym_6589]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(aux_sym_5952 (b w)).aux_lem_611]
    by_cases h : ∃ t, w (S.aux_sym_8902 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end aux_sym_5167.AuxNs409
