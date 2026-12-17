import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956 in
theorem eq_of_complex_lem_626 (aux_sym_2805 : AuxNs1781) {K : Type} [Field K] [Algebra ℂ K]
    {X : AuxNs400 ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : auxDef_6025 X P) {r : K} {v v' : ℂ}
    (h : AuxNs2277 X r P v) (h' : AuxNs2277 X r P v') : v = v' := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, aux_sym_398⟩ := aux_sym_2805 ℂ K X P b hP hb
  obtain ⟨m, rfl⟩ := (aux_sym_398 r v).1 h
  obtain ⟨m', rfl⟩ := (aux_sym_398 r v').1 h'
  rfl

open aux_sym_5167.V.aux_sym_956 in
theorem of_complex_lem_883 (aux_sym_2805 : AuxNs1781) {K : Type} [Field K] [Algebra ℂ K]
    {X : AuxNs400 ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : auxDef_6025 X P) {r : K} {v : ℂ} (hr : r ≠ 0)
    (h0 : AuxNs2277 X r P 0) (h1 : AuxNs2277 X r⁻¹ P v) : False := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, aux_sym_398⟩ := aux_sym_2805 ℂ K X P b hP hb
  obtain ⟨m, hm⟩ := (aux_sym_398 r 0).1 h0
  obtain ⟨m', hm'⟩ := (aux_sym_398 _ v).1 h1
  have e : (⟨r, m⟩ : aux_decl_367 q) * ⟨r⁻¹, m'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hr)
  have := congrArg ev e
  rw [map_mul, map_one, hm, hm', zero_mul] at this
  exact zero_ne_one this

open aux_sym_5167.V.aux_sym_956 in
theorem of_complex_lem_782 (scale : AuxStruct286) {K : Type} [Field K] [Algebra ℂ K] {X : AuxNs400 ℂ K}
    {r : K} {P : Fin (X.M + 1) → ℂ} {a v : ℂ} (ha : a ≠ 0) (aux_sym_6589 : AuxNs2277 X r (a⁻¹ • P) v) :
    AuxNs2277 X r P v := by
  have := (scale ℂ K X _ a ha).2 r v aux_sym_6589
  rwa [smul_inv_smul₀ ha] at this

open aux_sym_5167.V.aux_sym_956 in
theorem sum_eq_of_complex_lem_70 {n : ℕ} (f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ)
    (l : Fin n) : f v l = ∑ a, v a * f (Pi.single a 1) l := by
  have e : v = ∑ a, v a • (Pi.single a 1 : Fin n → ℂ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, Finset.sum_apply]

open aux_sym_5167.V.aux_sym_956 in
theorem of_complex_lem_931 {K : Type} [Field K] [Algebra ℂ K] (X : AuxNs400 ℂ K) :
    IsClosed (insert 0 {P | auxDef_6025 X P}) := by
  have e : insert 0 {P | auxDef_6025 X P} = ⋂ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ)
      (_ : G.IsHomogeneous e) (_ : MvPolynomial.aeval X.x G = 0),
        {P | MvPolynomial.eval P G = 0} := by
    ext P
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro (rfl | hP) G e hG hx
      · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        by_contra h0
        have he : e = 0 := by simpa [eq_comm] using hG h0
        subst he
        have hC : G = MvPolynomial.C (G.coeff 0) := by
          by_cases h_step_41509 : G = 0
          · subst h_step_41509
            simp
          · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (hG.totalDegree h_step_41509)
        rw [hC, MvPolynomial.aeval_C] at hx
        exact h0 ((algebraMap ℂ K).injective (by simpa using hx))
      · simpa [MvPolynomial.coe_aeval_eq_eval] using hP.2 G e hG hx
    · intro h
      by_cases h0 : P = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, fun G e hG hx => by
          simpa [MvPolynomial.coe_aeval_eq_eval] using h G e hG hx⟩
  rw [e]
  exact isClosed_iInter fun G => isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (MvPolynomial.continuous_eval G) continuous_const

open aux_sym_5167.V.aux_sym_956 in
theorem derivation_complex_ne_zero_lem (aux_sym_2805 : AuxNs1781) (scale : AuxStruct286) (aux_sym_2018 : auxDef_11713)
    {K : Type} [Field K] [Algebra ℂ K] {X : AuxNs400 ℂ K} {p t : ℕ} {c : Fin t → K}
    {y : Fin t → Fin p → K} (aux_sym_6778 : HasTrdeg2 ℂ K (p + 1)) (hX : auxDef_92 X)
    (hB : AuxNs314 X c y) {P : Fin (X.M + 1) → ℂ} (hP : auxDef_6025 X P) :
    ∃ (b : Fin (X.M + 1)) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
      (U : Set (Fin (p + 1) → ℂ)) (W : Set (Fin (X.M + 1) → ℂ))
      (ψ : (Fin (p + 1) → ℂ) → Fin (X.M + 1) → ℂ),
      P b ≠ 0 ∧ AuxStruct170 X b D z U W ψ ∧ (P b)⁻¹ • P ∈ W ∧ ∀ w ∈ U,
        (∃ v, AuxNs2277 X (aux_decl_205 D c y) (ψ w) v) ∧
          ∀ l, ∃ v, AuxNs2277 X (derivationSumDef_15 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) v := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  have hb' : ((P b)⁻¹ • P) b = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hb
  have hP' := (scale ℂ K X P (P b)⁻¹ (inv_ne_zero hb)).1 hP
  obtain ⟨q, ev, hq, aux_sym_398⟩ := aux_sym_2805 ℂ K X _ b hP' (by rw [hb']; exact one_ne_zero)
  have val : ∀ r ∈ X.aux_sym_5398 b q, ∃ v, AuxNs2277 X r ((P b)⁻¹ • P) v :=
    fun r hr => ⟨_, (aux_sym_398 r _).2 ⟨hr, rfl⟩⟩
  obtain ⟨z, D, hD, hz, hs, hf⟩ := hB b q hq
  obtain ⟨U, W, ψ, hψ, hW, hT⟩ := aux_sym_2018 K X (p + 1) b _ D z
    (insert (aux_decl_205 D c y)
      (Finset.univ.image fun l => derivationSumDef_15 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    aux_sym_6778 hX hP' hb' hD (fun i => val _ (hz i).1)
    (fun i l => val _ ((hz i).2 _ (aux_mem_lem_2205 q (aux_mem_lem_2109 X b l))))
    (by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact val _ hs
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hr
        exact val _ (hf l))
  exact ⟨b, D, z, U, W, ψ, hb, hψ, hW, fun w hw =>
    ⟨hT _ (Finset.mem_insert_self _ _) w hw, fun l => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ l))) w hw⟩⟩

theorem aux_lem_23294 : auxDef_1543 := by
  intro aux_sym_9194 partition aux_sym_6442 aux_sym_2805 scale aux_sym_5148 aux_sym_2018 aux_sym_3112 transition
    aux_sym_5758 overlap K _ _ X p t c y D aux_sym_6778 hX hB
  classical
  choose aux_sym_1749 aux_sym_687 aux_sym_5578 aux_sym_604 prodDef_38 h_step_46534 hb hch hW hreg using fun P : {P | auxDef_6025 X P} =>
    derivation_complex_ne_zero_lem aux_sym_2805 scale aux_sym_2018 aux_sym_6778 hX hB P.2
  obtain ⟨r, s, χ, hsum, hχ⟩ := partition (X.M + 1) {P | auxDef_6025 X P} aux_sym_1749 prodDef_38
    (of_complex_lem_931 X) (fun P hP a ha => (scale ℂ K X P a ha).1 hP)
    fun P => ⟨hb P, (hch P).isOpen.2, hW P⟩
  choose C h_step_41414 hC h_step_24300 using fun j => (hχ j).2.2
  have h_step_11660 := fun i j => transition K X (p + 1) (aux_sym_1749 (s j)) (aux_sym_1749 (s i)) (aux_sym_687 (s j)) (aux_sym_687 (s i))
    (aux_sym_5578 (s j)) (aux_sym_5578 (s i)) (aux_sym_604 (s j)) (aux_sym_604 (s i)) (prodDef_38 (s j)) (prodDef_38 (s i)) (h_step_46534 (s j)) (h_step_46534 (s i))
    (hch (s j)) (hch (s i))
  choose T hT using fun i j => (h_step_11660 i j).2
  have pt := fun j => (hch (s j)).point
  have inj : ∀ j, ∀ w ∈ aux_sym_604 (s j), ∀ w' ∈ aux_sym_604 (s j), h_step_46534 (s j) w = h_step_46534 (s j) w' → w = w' := by
    intro j w hw w' hw' he
    funext l
    refine eq_of_complex_lem_626 aux_sym_2805 (pt j w hw).1 ((hch (s j)).value w hw l) ?_
    rw [he]
    exact (hch (s j)).value w' hw' l
  obtain ⟨V, hV⟩ : ∃ V : Fin r → Fin r → Set (Fin (p + 1) → ℂ), ∀ i j, V i j =
      {w ∈ aux_sym_604 (s j) | h_step_46534 (s j) w (aux_sym_1749 (s i)) ≠ 0 ∧
        (h_step_46534 (s j) w (aux_sym_1749 (s i)))⁻¹ • h_step_46534 (s j) w ∈ prodDef_38 (s i)} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin r → (Fin (p + 1) → ℂ) → ℂ, ∀ j, ∀ w ∈ aux_sym_604 (s j),
      AuxNs2277 X (aux_decl_205 (aux_sym_687 (s j)) c y) (h_step_46534 (s j) w) (h j w) :=
    ⟨fun j w => Classical.epsilon (AuxNs2277 X (aux_decl_205 (aux_sym_687 (s j)) c y) (h_step_46534 (s j) w)),
      fun j w hw => Classical.epsilon_spec (hreg (s j) w hw).1⟩
  obtain ⟨aux_sym_3597, hbf⟩ : ∃ aux_sym_3597 : Fin r → Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ, ∀ j l, ∀ w ∈ aux_sym_604 (s j),
      AuxNs2277 X (derivationSumDef_15 (aux_sym_687 (s j)) c y (aux_sym_5578 (s j) l) * ∏ i ∈ Finset.univ.erase l, aux_sym_5578 (s j) i)
        (h_step_46534 (s j) w) (aux_sym_3597 j l w) :=
    ⟨fun j l w => Classical.epsilon (AuxNs2277 X
        (derivationSumDef_15 (aux_sym_687 (s j)) c y (aux_sym_5578 (s j) l) * ∏ i ∈ Finset.univ.erase l, aux_sym_5578 (s j) i) (h_step_46534 (s j) w)),
      fun j l w hw => Classical.epsilon_spec ((hreg (s j) w hw).2 l)⟩
  have h_step_18509 : ∀ i j, ∀ w ∈ V i j, h j w = (fderiv ℂ (T i j) w).det * h i (T i j w) ∧
      ((∀ l, w l ≠ 0 ∧ T i j w l ≠ 0) → ∀ l, ∑ a, aux_sym_3597 j a w / auxDef_259 a w *
        fderiv ℂ (T i j) w (Pi.single a 1) l =
          (fderiv ℂ (T i j) w).det * (aux_sym_3597 i l (T i j w) / auxDef_259 l (T i j w))) := by
    intro i j w hw
    rw [hV] at hw
    obtain ⟨h_step_34755, aux_sym_8036, hmem⟩ := hw
    obtain ⟨hTU, h_step_1411, -, aux_sym_6395, hA⟩ := hT i j w h_step_34755 aux_sym_8036 hmem
    have sc : ∀ r v, AuxNs2277 X r (h_step_46534 (s i) (T i j w)) v → AuxNs2277 X r (h_step_46534 (s j) w) v := by
      intro r v aux_sym_6589
      refine of_complex_lem_782 scale aux_sym_8036 ?_
      rw [← h_step_1411]
      exact aux_sym_6589
    exact overlap K X p t (h_step_46534 (s j) w) (aux_sym_687 (s j)) (aux_sym_687 (s i)) (aux_sym_5578 (s j)) (aux_sym_5578 (s i)) c y w (T i j w)
      (fun l => aux_sym_3597 j l w) (fun l => aux_sym_3597 i l (T i j w)) (h j w) (h i (T i j w)) _
      (fun a l => fderiv ℂ (T i j) w (Pi.single a 1) l) (pt j w h_step_34755).1 (hch (s j)).dual
      (hch (s i)).dual (fun l => ⟨(hch (s j)).value w h_step_34755 l, sc _ _ ((hch (s i)).value _ hTU l),
        hbf j l w h_step_34755, sc _ _ (hbf i l _ hTU), fun a => hA a l⟩) (hh j w h_step_34755)
      (sc _ _ (hh i _ hTU)) aux_sym_6395

  have hA : aux_decl_856 (fun j => aux_sym_604 (s j)) V T (fun k j w => χ k (h_step_46534 (s j) w)) h aux_sym_3597 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine ⟨(hch (s j)).isOpen.1, ?_, ?_⟩
      · rw [hV]
        exact (h_step_11660 i j).1
      · rw [hV]
        exact Set.sep_subset _ _
    · intro i j w hw
      rw [hV] at hw
      obtain ⟨h_step_34755, aux_sym_8036, hmem⟩ := hw
      obtain ⟨hTU, h_step_1411, h_step_23456, -, -⟩ := hT i j w h_step_34755 aux_sym_8036 hmem
      have aux_sym_2202 := pt j w h_step_34755
      have aux_sym_5336 : h_step_46534 (s i) (T i j w) (aux_sym_1749 (s j)) ≠ 0 := by
        rw [h_step_1411, Pi.smul_apply, smul_eq_mul, aux_sym_2202.2.1]
        simpa using aux_sym_8036
      have aux_sym_5555 : (h_step_46534 (s i) (T i j w) (aux_sym_1749 (s j)))⁻¹ • h_step_46534 (s i) (T i j w) = h_step_46534 (s j) w := by
        rw [h_step_1411, Pi.smul_apply, smul_eq_mul, aux_sym_2202.2.1, mul_one, inv_inv, smul_inv_smul₀ aux_sym_8036]
      have aux_sym_3657 : (h_step_46534 (s i) (T i j w) (aux_sym_1749 (s j)))⁻¹ • h_step_46534 (s i) (T i j w) ∈ prodDef_38 (s j) := by
        rw [aux_sym_5555]
        exact aux_sym_2202.2.2
      refine ⟨?_, ?_, h_step_23456⟩
      · rw [hV]
        exact ⟨hTU, aux_sym_5336, aux_sym_3657⟩
      · obtain ⟨h_step_42325, h_step_38459, -⟩ := hT j i (T i j w) hTU aux_sym_5336 aux_sym_3657
        exact inj j _ h_step_42325 w h_step_34755 (by rw [h_step_38459, aux_sym_5555])
    · intro k j
      exact ⟨(hχ k).1.comp ((hch (s j)).smooth.restrict_scalars ℝ)
        (fun w hw => (pt j w hw).1.1), fun w _ => ((hχ k).2.1 _).1⟩
    · intro k i j w hw
      rw [hV] at hw
      obtain ⟨h_step_34755, aux_sym_8036, hmem⟩ := hw
      obtain ⟨-, h_step_1411, -⟩ := hT i j w h_step_34755 aux_sym_8036 hmem
      show χ k (h_step_46534 (s i) (T i j w)) = χ k (h_step_46534 (s j) w)
      rw [h_step_1411]
      exact ((hχ k).2.1 _).2 _ (inv_ne_zero aux_sym_8036)
    · intro i j w hw
      by_contra aux_sym_8036
      apply hw.2
      obtain ⟨h1, h2⟩ := h_step_24300 i _ aux_sym_8036
      rw [hV]
      exact ⟨hw.1, h1, h_step_41414 i h2⟩
    · intro j
      refine ⟨{w ∈ aux_sym_604 (s j) | h_step_46534 (s j) w ∈ C j}, Set.sep_subset _ _,
        (hch (s j)).compact _ (h_step_41414 j) (hC j), ?_⟩
      intro w hw
      by_contra aux_sym_8036
      apply hw.2
      obtain ⟨-, h2⟩ := h_step_24300 j _ aux_sym_8036
      refine ⟨hw.1, ?_⟩
      rwa [(pt j w hw.1).2.1, inv_one, one_smul] at h2
    · intro j w hw
      exact hsum _ (pt j w hw).1
    · intro j
      exact ⟨(aux_sym_3112 K X (p + 1) _ _ _ _ _ _ (aux_sym_604 (s j)) _ (h j) (hch (s j))
        (hch (s j)).isOpen.1 subset_rfl (hh j)).1, fun l => (aux_sym_3112 K X (p + 1) _ _ _ _ _ _
          (aux_sym_604 (s j)) _ (aux_sym_3597 j l) (hch (s j)) (hch (s j)).isOpen.1 subset_rfl (hbf j l)).1⟩
    · intro j w hw hnz
      exact aux_sym_5758 K X p t _ _ _ _ _ _ c y (h j w) (aux_sym_3597 j) (hch (s j)) (hbf j) w hw
        (hh j w hw) hnz
    · intro i j w hw
      exact (h_step_18509 i j w hw).1
    · intro i j w hw hnz
      funext l
      rw [Pi.smul_apply, smul_eq_mul, ← (h_step_18509 i j w hw).2 hnz l, sum_eq_of_complex_lem_70]

  have h0 := aux_sym_9194 (p + 1) (Fin r) _ _ _ _ _ _ hA
  by_contra hs
  have hsj : ∀ j, aux_decl_205 (aux_sym_687 (s j)) c y ≠ 0 := by
    intro j hj
    apply hs
    rw [((aux_sym_6442 ℂ K p t D c y 0).2 (aux_sym_687 (s j)) (aux_sym_5578 (s j)) (hch (s j)).dual).2.2, hj, mul_zero]
  obtain ⟨P0, hP0, aux_sym_10642⟩ :=
    (aux_sym_5148 K X).2 (Finset.univ.image fun j => (aux_decl_205 (aux_sym_687 (s j)) c y)⁻¹)
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hsum P0 hP0]; exact one_ne_zero)
  obtain ⟨aux_sym_989, aux_sym_9176⟩ := h_step_24300 k P0 hk
  have hP1 := (scale ℂ K X P0 _ (inv_ne_zero aux_sym_989)).1 hP0
  obtain ⟨w, h_step_34755, h_step_39040⟩ := (hch (s k)).aux_sym_1139 _ (h_step_41414 k aux_sym_9176) hP1 (by simp [aux_sym_989])
  have aux_sym_1515 := hh k w h_step_34755
  rw [h0 k w h_step_34755, h_step_39040] at aux_sym_1515
  obtain ⟨v, aux_sym_6589⟩ := aux_sym_10642 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  exact of_complex_lem_883 aux_sym_2805 hP1 (hsj k) aux_sym_1515
    ((scale ℂ K X P0 _ (inv_ne_zero aux_sym_989)).2 _ _ aux_sym_6589)


end aux_sym_5167.AuxNs4944
