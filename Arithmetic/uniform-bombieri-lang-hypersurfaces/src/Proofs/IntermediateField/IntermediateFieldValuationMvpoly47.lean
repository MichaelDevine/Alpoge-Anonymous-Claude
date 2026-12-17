import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

namespace AuxNs4298

theorem aux_sym_10705 {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 (Option ι) PUnit g g' H H).1 h hB, hz⟩

theorem of_mvpoly_option_lem_18 {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g : ℕ} (hg : 2 ≤ g)
    (H : MvPolynomial (Option ι) ℤ) (hH : H ≠ 0) (hB : aux_sym_388 2 H)
    (hz : aeval (fun o : Option ι => o.elim x y) H = 0) : aux_sym_9536 g y x :=
  ⟨H, hH, (aux_lem_31905 (Option ι) PUnit 2 g H H).1 hg hB, hz⟩

theorem aux_lem_5830 {ι L : Type} [CommRing L] {y : ι → L} {g : ℕ} (hg : 2 ≤ g) (i : ι) :
    aux_sym_9536 g y (y i) := by
  refine of_mvpoly_option_lem_18 hg (X none - X (some i)) ?_ ?_ ?_
  · exact sub_ne_zero.2 ((MvPolynomial.X_injective (σ := Option ι) (R := ℤ)).ne (by simp))
  · rw [sub_eq_add_neg]
    have h1 := (aux_lem_31905 (Option ι) PUnit 1 1 (X none) (X none)).2.2.1
    exact (aux_lem_31905 (Option ι) PUnit 1 1 (X none) (-X (some i))).2.2.2.2.2.1 (h1 none)
      ((aux_lem_31905 (Option ι) PUnit 1 1 (X (some i)) 0).2.2.2.2.1 (h1 (some i)))
  · simp

theorem aux_lem_27905 {ι L : Type} [CommRing L] {y : ι → L} {g : ℕ} (hg : 2 ≤ g) (c : ℤ)
    (hc : c.natAbs ≤ 2) : aux_sym_9536 g y (c : L) := by
  refine of_mvpoly_option_lem_18 hg (X none - C c) ?_ ?_ ?_
  · intro h
    have := congrArg (MvPolynomial.eval (fun _ : Option ι => (c + 1 : ℤ))) h
    simp at this
  · rw [sub_eq_add_neg]
    have h1 := (aux_lem_31905 (Option ι) PUnit 1 1 (X none) (X none)).2.2.1
    exact (aux_lem_31905 (Option ι) PUnit 1 1 (X none) (-C c)).2.2.2.2.2.1 (h1 none)
      ((aux_lem_31905 (Option ι) PUnit 1 1 (C c) 0).2.2.2.2.1
        ((aux_lem_31905 (Option ι) PUnit 1 1 (X none) 0).2.2.2.1 c (by simpa using hc)))
  · simp

abbrev auxDef_4941 {n : ℕ} (X : aux_sym_6047 n) : AuxNs1828 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

theorem aux_ne_zero_lem_93 {n : ℕ} (X : aux_sym_6047 n) : auxDef_13294 X.D X.τ ≠ 0 := by
  have hM : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) =
      Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, Matrix.diagonal_apply,
      show X.D a (X.τ i) = if a = i then 1 else 0 from X.dual a i]
    split_ifs with h
    · subst h; rw [one_div]
    · rw [zero_div]
  unfold auxDef_13294
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (X.basis.1.ne_zero i)

theorem aux_iff_lem_393 {K : Type} [Field K] (O : ValuationSubring K) {x y : K} (hy : y ≠ 0) :
    x * y⁻¹ ∈ O ↔ O.valuation x ≤ O.valuation y := by
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
  have aux_sym_6589 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  constructor
  · intro h
    calc O.valuation x = O.valuation x * (O.valuation y)⁻¹ * O.valuation y := by
          rw [inv_mul_cancel_right₀ aux_sym_6589]
      _ ≤ 1 * O.valuation y := mul_le_mul_left h _
      _ = O.valuation y := one_mul _
  · intro h
    calc O.valuation x * (O.valuation y)⁻¹ ≤ O.valuation y * (O.valuation y)⁻¹ :=
          mul_le_mul_left h _
      _ = 1 := mul_inv_cancel₀ aux_sym_6589

variable {G : ℕ → ℕ}

theorem aux_lem_33067 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {n s : ℕ} (X : aux_sym_6047 n)
    (hn : n ≤ s) (u : Fin n → X.K) (hu : ∀ i, aux_sym_9536 (G s) X.τ (u i)) :
    aux_sym_9536 (G^[4] s) X.τ (auxDef_13294 X.D u) := by
  obtain ⟨h_step_32240, hR, -, -, -, -, -, hD, -⟩ := hL
  have h2 : 2 ≤ G s := le_trans (Nat.le_add_left 2 s) (hG.aux_le_lem_2123 s)
  have hn1 : n ≤ G s := hn.trans (hG.aux_sym_117 s).le
  have hc : ∀ j i, aux_sym_9536 (G s) X.τ (X.D j (X.τ i)) := by
    intro j i
    rw [show X.D j (X.τ i) = if j = i then 1 else 0 from X.dual j i]
    split_ifs
    · simpa using aux_lem_27905 (y := X.τ) h2 1 (by norm_num)
    · simpa using aux_lem_27905 (y := X.τ) h2 0 (by norm_num)
  have aux_sym_2511 : ∀ j i, aux_sym_9536 (G (G s)) X.τ (X.D j (u i)) := fun j i =>
    hD (auxDef_4941 X) (G s) (X.D j) (u i)
      ⟨by show Fintype.card (Fin n) ≤ _; simpa using hn1,
        by show Fintype.card (Fin n) ≤ _; simpa using hn1, fun l => hc j l⟩ (hu i)
  have h_step_1308 : ∀ j i, aux_sym_9536 (G (G (G s))) X.τ (X.D j (u i) / u i) := fun j i => by
    have h1 := (h_step_32240 (auxDef_4941 X) (G s) (u i) (u i) (hu i) (hu i)).2.2.2.1
    have h2 := (h_step_32240 (auxDef_4941 X) (G (G s)) (X.D j (u i)) (u i)⁻¹ (aux_sym_2511 j i)
      (aux_sym_10705 (le_refl _) h1)).2.1
    rw [div_eq_mul_inv]
    exact h2
  have hn3 : n ≤ G (G (G s)) := hn.trans (hG.aux_sym_582 3 s)
  exact (hR (auxDef_4941 X) (G (G (G s))) (Fin n)).2 (Matrix.of fun a i => X.D a (u i) / u i)
    (by simpa using hn3) (fun a i => h_step_1308 a i)

end AuxNs4298

theorem AuxNs4298 : auxDef_4666 := by
  classical
  have mono := @AuxNs4298.aux_sym_10705
  have mem_iff := @AuxNs4298.aux_iff_lem_393
  intro G G' hGG' hL hC h_step_27164 h_step_51027 s n m N r X e t b aux_sym_2720 he ht hm hb
  have hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G := hGG'.1
  obtain ⟨h_step_32240, hR, -⟩ := id hL
  have hn : n ≤ s := aux_sym_2720.2.1
  have h2 : 2 ≤ G s := le_trans (Nat.le_add_left 2 s) (hG.aux_le_lem_2123 s)
  obtain ⟨h_step_47882, -, ht₀, h_step_5748⟩ : ∃ O, mvpolyAlgHomAevalDef_18 n O ∧ AuxNs711 O t ∧ ∀ u, ¬ X.Le O m b u := by
    unfold aux_sym_6047.AuxNs4408 at hb
    push_neg at hb
    exact hb
  obtain ⟨hfin, hcard⟩ := hC (AuxNs4298.auxDef_4941 X) (G s)
    (by show Fintype.card (Fin n) ≤ _; simpa using hn.trans (hG.aux_sym_117 s).le)
  obtain ⟨aux_sym_2504, h_step_34781, h_step_21583⟩ : ∃ aux_sym_2504 : Finset (Fin n → X.K),
      (∀ u, u ∈ aux_sym_2504 ↔ ∀ i, aux_sym_9536 (G s) X.τ (u i)) ∧ aux_sym_2504.card ≤ G^[3] s := by
    refine ⟨Fintype.piFinset fun _ => hfin.toFinset, fun u => ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      rfl
    · rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hG.aux_sym_32 (i := 2) hcard (hn.trans (hG.aux_sym_582 2 s))
  have h_step_52148 : ∀ i, aux_sym_9536 (G s) X.τ (X.τ i) := fun i =>
    AuxNs4298.aux_lem_5830 h2 i
  have h_step_9328 : X.τ ∈ aux_sym_2504 := (h_step_34781 _).2 h_step_52148
  obtain ⟨u₀, h_step_22970, hmax⟩ := aux_sym_2504.exists_max_image (fun u => h_step_47882.valuation (auxDef_13294 X.D u))
    ⟨_, h_step_9328⟩
  set J := auxDef_13294 X.D u₀ with aux_sym_5952
  have h_step_35628 : J ≠ 0 := by
    intro h0
    have h1 := hmax _ h_step_9328
    rw [h0, map_zero] at h1
    exact AuxNs4298.aux_ne_zero_lem_93 X
      ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hJs : aux_sym_9536 (G^[4] s) X.τ J :=
    AuxNs4298.aux_lem_33067 hG hL X hn u₀ ((h_step_34781 _).1 h_step_22970)
  have hls : aux_sym_9536 (G^[5] s) X.τ (J ^ m)⁻¹ := by
    have hXm : aux_sym_388 (G^[4] s) (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℤ) := by
      have h1 :=
        (aux_lem_31905 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.2.2.2.2.2.1
        ((aux_lem_31905 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.1 0) m
      exact (aux_lem_31905 (Fin 1) PUnit _ _ (MvPolynomial.X 0 ^ m) 0).1
        (by rw [mul_one]; exact hm.trans (hG.aux_sym_582 4 s)) h1
    have h1 : aux_sym_388 (G^[4] s) (1 : MvPolynomial (Fin 1) ℤ) := by
      have := (aux_lem_31905 (Fin 1) PUnit (G^[4] s) 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow)
      simpa using this
    have := (hR (AuxNs4298.auxDef_4941 X) (G^[4] s) (Fin 1)).1 (fun _ => J) (J ^ m)⁻¹
      (fun _ => hJs) ⟨1, MvPolynomial.X 0 ^ m, h1, hXm, by simp [pow_ne_zero _ h_step_35628],
        by simp [pow_ne_zero _ h_step_35628]⟩
    exact this
  let tt : Fin n → X.K := fun i => if X.τ i ∈ h_step_47882 then X.τ i else (X.τ i)⁻¹
  let wf : {u // u ∈ aux_sym_2504} ⊕ (Fin n ⊕ Fin r) → X.K :=
    Sum.elim (fun u => auxDef_13294 X.D u.1 * J⁻¹) (Sum.elim tt t)
  let eqv := Fintype.equivFin ({u // u ∈ aux_sym_2504} ⊕ (Fin n ⊕ Fin r))
  let w : Fin (Fintype.card ({u // u ∈ aux_sym_2504} ⊕ (Fin n ⊕ Fin r))) → X.K := wf ∘ eqv.symm
  have hwf : ∀ c, ∃ k, w k = wf c := fun c => ⟨eqv c, by simp [w]⟩
  have hcont : AuxNs711 h_step_47882 w := by
    refine ⟨ht₀.1, fun k => ?_⟩
    show wf (eqv.symm k) ∈ h_step_47882
    rcases eqv.symm k with u | i | j
    · exact (mem_iff h_step_47882 h_step_35628).2 (hmax _ u.2)
    · show (if X.τ i ∈ h_step_47882 then X.τ i else (X.τ i)⁻¹) ∈ h_step_47882
      split_ifs with h
      · exact h
      · exact (h_step_47882.mem_or_inv_mem (X.τ i)).resolve_left h
    · exact ht₀.2 j
  have hgen : ∀ i, X.τ i ∈ gen w := by
    intro i
    obtain ⟨k, hk⟩ := hwf (Sum.inr (Sum.inl i))
    have ht' : tt i ∈ gen w := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
    by_cases h : X.τ i ∈ h_step_47882
    · rwa [show tt i = X.τ i by simp only [tt, h, ↓reduceIte]] at ht'
    · rw [show tt i = (X.τ i)⁻¹ by simp only [tt, h, ↓reduceIte]] at ht'
      have := inv_mem ht'
      rwa [inv_inv] at this
  have hsize : X.AuxStruct302 (G^[6] s) w := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
        Fintype.card_fin]
      have hnr : n + r ≤ G^[1] s := hG.aux_sym_266 (i := 0) hn ht.1
      exact hG.up (hG.aux_sym_266 (i := 3) h_step_21583 (hG.up hnr (by norm_num))) (by norm_num)
    · show aux_sym_9536 _ X.τ (wf (eqv.symm k))
      rcases eqv.symm k with u | i | j
      · have h1 := AuxNs4298.aux_lem_33067 hG hL X hn u.1 ((h_step_34781 _).1 u.2)
        have h2' := (h_step_32240 (AuxNs4298.auxDef_4941 X) (G^[4] s) J J hJs hJs).2.2.2.1
        exact (h_step_32240 (AuxNs4298.auxDef_4941 X) (G^[5] s) _ _
          (mono (hG.aux_sym_3857 (by norm_num) le_rfl) h1) h2').2.1
      · have h2' := (h_step_32240 (AuxNs4298.auxDef_4941 X) (G s) _ _ (h_step_52148 i) (h_step_52148 i)).2.2.2.1
        show aux_sym_9536 _ X.τ (if X.τ i ∈ h_step_47882 then X.τ i else (X.τ i)⁻¹)
        split_ifs
        · exact mono (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl) (h_step_52148 i)
        · exact mono (hG.aux_sym_3857 (i := 2) (by norm_num) le_rfl) h2'
      · exact mono (hG.aux_sym_582 6 s) (ht.2 j)
  have h_step_19194 : AuxNs4866 (G^[6] s) X.τ := by
    obtain ⟨k, hk, w', hw', h_step_41060⟩ := aux_sym_2720.2.2
    exact ⟨aux_sym_2720.1, hn.trans (hG.aux_sym_582 6 s), k, hk.trans (hG.aux_sym_582 6 s), w',
      fun l => mono (hG.aux_sym_582 6 s) (hw' l), h_step_41060⟩
  have hbl : b * (J ^ m)⁻¹ ∉ h_step_47882 := fun h =>
    h_step_5748 u₀ ((mem_iff h_step_47882 (pow_ne_zero _ h_step_35628)).1 h |>.trans_eq (map_pow _ _ _))
  obtain ⟨O', h_step_41736, hcont', h_step_22171⟩ :=
    ((h_step_27164 (G^[6] s) n X h_step_19194).2.2 _ w h_step_47882 hsize).1 hgen hcont _ hbl
  have h7 : G (G^[6] s) ≤ G' s := hGG'.le (i := 7) (le_of_eq rfl) (by norm_num)
  refine ⟨O', (J ^ m)⁻¹, ?_, mono (hGG'.le le_rfl (by norm_num)) hls, h_step_22171, ?_⟩
  · obtain ⟨z, hz, hzs, hind⟩ := h_step_41736
    exact ⟨z, hz, fun i => mono h7 (hzs i), hind⟩
  · rintro f ⟨hfe, h_step_1112⟩
    have hct : AuxNs711 O' t := ⟨hcont'.1, fun j => by
      obtain ⟨k, hk⟩ := hwf (Sum.inr (Sum.inr j))
      have := hcont'.2 k
      rw [hk] at this
      exact this⟩
    obtain ⟨u, hu, hle⟩ := h_step_51027 s n m N r X e t aux_sym_2720 he ht hm f hfe h_step_1112 O' hct
    obtain ⟨k, hk⟩ := hwf (Sum.inl ⟨u, (h_step_34781 _).2 hu.2⟩)
    have aux_sym_8683 := hcont'.2 k
    rw [hk] at aux_sym_8683
    have h_step_8379 := (mem_iff O' h_step_35628).1 aux_sym_8683
    refine (mem_iff O' (pow_ne_zero _ h_step_35628)).2 ?_
    rw [map_pow]
    exact hle.trans (pow_le_pow_left' h_step_8379 m)

end aux_sym_5167.aux_sym_7962.Cone
