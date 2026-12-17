import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.Derivation.DerivationMvpolySubmoduleDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs5828

theorem aux_sym_10705 {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 (Option ι) PUnit g g' H H).1 h hB, hz⟩

abbrev auxDef_4941 {d : ℕ} (X : AuxNs6477 d) : AuxNs1828 where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem aux_sym_9024 {d s : ℕ} (X : AuxNs6477 d) (hy : X.AuxStruct302 s X.y) : X.n ≤ s := by
  have hinj : Function.Injective X.T := X.basis.1.injective.of_comp
  have := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem aux_ne_zero_lem_93 {d : ℕ} (X : AuxNs6477 d) : auxDef_13294 X.D X.τ ≠ 0 := by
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

theorem aux_lem_33067 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {d s : ℕ} (X : AuxNs6477 d)
    (hy : X.AuxStruct302 s X.y) (u : Fin X.n → X.K) (hu : ∀ i, aux_sym_9536 (G s) X.τ (u i)) :
    aux_sym_9536 (G^[4] s) X.τ (auxDef_13294 X.D u) := by
  obtain ⟨h_step_32240, hR, -, -, -, -, -, hD, -⟩ := hL
  have hn : X.n ≤ s := aux_sym_9024 X hy
  have hn1 : X.n ≤ G s := hn.trans (hG.aux_sym_117 s).le
  have hc : ∀ j i, aux_sym_9536 (G s) X.τ (X.D j (X.τ i)) := by
    intro j i
    have hk := (h_step_32240 (auxDef_4941 X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
    rw [show X.D j (X.τ i) = if j = i then 1 else 0 from X.dual j i]
    split_ifs
    · simpa using hk 1 (by simpa using Nat.one_le_two_pow)
    · simpa using hk 0 (by simp)
  have aux_sym_2511 : ∀ j i, aux_sym_9536 (G (G s)) X.τ (X.D j (u i)) := fun j i =>
    hD (auxDef_4941 X) (G s) (X.D j) (u i)
      ⟨by show Fintype.card (Fin X.n) ≤ _; simpa using hn1,
        by show Fintype.card (Fin X.n) ≤ _; simpa using hn1, fun l => hc j l⟩ (hu i)
  have h_step_1308 : ∀ j i, aux_sym_9536 (G (G (G s))) X.τ (X.D j (u i) / u i) := fun j i => by
    have h1 := (h_step_32240 (auxDef_4941 X) (G s) (u i) (u i) (hu i) (hu i)).2.2.2.1
    have h2 := (h_step_32240 (auxDef_4941 X) (G (G s)) (X.D j (u i)) (u i)⁻¹ (aux_sym_2511 j i)
      (aux_sym_10705 (le_refl _) h1)).2.1
    rw [div_eq_mul_inv]
    exact h2
  have hn3 : X.n ≤ G (G (G s)) := hn.trans (hG.aux_sym_582 3 s)
  exact (hR (auxDef_4941 X) (G (G (G s))) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i)
    (by simpa using hn3) (fun a i => h_step_1308 a i)

end AuxNs5828

theorem AuxNs5828 : auxDef_9724 := by
  classical
  have mono := @AuxNs5828.aux_sym_10705
  have mem_iff := @AuxNs5828.aux_iff_lem_393
  intro G G' hGG' hL hC h_step_2522 h_step_42658 s d m N X e b hy he hm hb
  have hG : aux_sym_8606 G := hGG'.1
  have hL' := hL
  obtain ⟨h_step_32240, hR, -⟩ := hL'
  have hn : X.n ≤ s := AuxNs5828.aux_sym_9024 X hy
  obtain ⟨h_step_47882, h_step_26703, h_step_5748⟩ : ∃ O, mvpolyAlgHomAevalDef_18 X.n O ∧ ∀ u, ¬ X.Le O m b u := by
    unfold AuxNs6477.AuxNs4408 at hb
    push_neg at hb
    exact hb
  obtain ⟨hfin, hcard⟩ := hC (AuxNs5828.auxDef_4941 X) (G s)
    (by show Fintype.card (Fin X.n) ≤ _; simpa using hn.trans (hG.aux_sym_117 s).le)
  obtain ⟨aux_sym_2504, h_step_34781, h_step_21583⟩ : ∃ aux_sym_2504 : Finset (Fin X.n → X.K),
      (∀ u, u ∈ aux_sym_2504 ↔ ∀ i, aux_sym_9536 (G s) X.τ (u i)) ∧ aux_sym_2504.card ≤ G^[3] s := by
    refine ⟨Fintype.piFinset fun _ => hfin.toFinset, fun u => ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      rfl
    · rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hG.aux_sym_32 (i := 2) hcard (hn.trans (hG.aux_sym_582 2 s))
  have hy0 := h_step_32240 (AuxNs5828.auxDef_4941 X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)
  have h_step_52148 : ∀ i, aux_sym_9536 (G s) X.τ (X.τ i) := fun i => hy0.2.2.2.2.1 i
  have h_step_9328 : X.τ ∈ aux_sym_2504 := (h_step_34781 _).2 h_step_52148
  obtain ⟨u₀, h_step_22970, hmax⟩ := aux_sym_2504.exists_max_image (fun u => h_step_47882.valuation (auxDef_13294 X.D u))
    ⟨_, h_step_9328⟩
  set J := auxDef_13294 X.D u₀ with aux_sym_5952
  have h_step_35628 : J ≠ 0 := by
    intro h0
    have h1 := hmax _ h_step_9328
    rw [h0, map_zero] at h1
    exact AuxNs5828.aux_ne_zero_lem_93 X
      ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hJs : aux_sym_9536 (G^[4] s) X.τ J :=
    AuxNs5828.aux_lem_33067 hG hL X hy u₀ ((h_step_34781 _).1 h_step_22970)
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
    have := (hR (AuxNs5828.auxDef_4941 X) (G^[4] s) (Fin 1)).1 (fun _ => J) (J ^ m)⁻¹
      (fun _ => hJs) ⟨1, MvPolynomial.X 0 ^ m, h1, hXm, by simp [pow_ne_zero _ h_step_35628],
        by simp [pow_ne_zero _ h_step_35628]⟩
    exact this
  let t : Fin X.n → X.K := fun i => if X.τ i ∈ h_step_47882 then X.τ i else (X.τ i)⁻¹
  let wf : {u // u ∈ aux_sym_2504} ⊕ Fin X.n → X.K := Sum.elim (fun u => auxDef_13294 X.D u.1 * J⁻¹) t
  let eqv := Fintype.equivFin ({u // u ∈ aux_sym_2504} ⊕ Fin X.n)
  let w : Fin (Fintype.card ({u // u ∈ aux_sym_2504} ⊕ Fin X.n)) → X.K := wf ∘ eqv.symm
  have hwf : ∀ c, ∃ k, w k = wf c := fun c => ⟨eqv c, by simp [w]⟩
  have hQ : ∀ q : ℚ, (q : X.K) ∈ h_step_47882 := fun q => by simpa using h_step_26703.1 q
  have hcont : AuxNs711 h_step_47882 w := by
    refine ⟨hQ, fun k => ?_⟩
    show wf (eqv.symm k) ∈ h_step_47882
    rcases eqv.symm k with u | i
    · exact (mem_iff h_step_47882 h_step_35628).2 (hmax _ u.2)
    · show (if X.τ i ∈ h_step_47882 then X.τ i else (X.τ i)⁻¹) ∈ h_step_47882
      split_ifs with h
      · exact h
      · exact (h_step_47882.mem_or_inv_mem (X.τ i)).resolve_left h
  have hgen : ∀ i, X.τ i ∈ gen w := by
    intro i
    obtain ⟨k, hk⟩ := hwf (Sum.inr i)
    have ht : t i ∈ gen w := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
    by_cases h : X.τ i ∈ h_step_47882
    · rwa [show t i = X.τ i by simp only [t, h, ↓reduceIte]] at ht
    · rw [show t i = (X.τ i)⁻¹ by simp only [t, h, ↓reduceIte]] at ht
      have := inv_mem ht
      rwa [inv_inv] at this
  have hsize : X.AuxStruct302 (G^[6] s) w := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      exact hG.up (hG.aux_sym_266 (hG.up h_step_21583 (by norm_num)) (hn.trans (hG.aux_sym_582 3 s)))
        (by norm_num)
    · show aux_sym_9536 _ X.τ (wf (eqv.symm k))
      rcases eqv.symm k with u | i
      · have h1 := AuxNs5828.aux_lem_33067 hG hL X hy u.1 ((h_step_34781 _).1 u.2)
        have h2 := (h_step_32240 (AuxNs5828.auxDef_4941 X) (G^[4] s) J J hJs hJs).2.2.2.1
        exact (h_step_32240 (AuxNs5828.auxDef_4941 X) (G^[5] s) _ _
          (mono (hG.aux_sym_3857 (by norm_num) le_rfl) h1) h2).2.1
      · have h2 := (h_step_32240 (AuxNs5828.auxDef_4941 X) (G s) _ _ (h_step_52148 i) (h_step_52148 i)).2.2.2.1
        show aux_sym_9536 _ X.τ (if X.τ i ∈ h_step_47882 then X.τ i else (X.τ i)⁻¹)
        split_ifs
        · exact mono (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl) (h_step_52148 i)
        · exact mono (hG.aux_sym_3857 (i := 2) (by norm_num) le_rfl) h2
  have aux_sym_3988 : X.AuxStruct302 (G^[6] s) X.y :=
    ⟨hy.1.trans (hG.aux_sym_582 6 s), fun i => mono (hG.aux_sym_582 6 s) (hy.2 i)⟩
  have hbl : b * (J ^ m)⁻¹ ∉ h_step_47882 := fun h =>
    h_step_5748 u₀ ((mem_iff h_step_47882 (pow_ne_zero _ h_step_35628)).1 h |>.trans_eq (map_pow _ _ _))
  obtain ⟨O', h_step_41736, hcont', h_step_22171⟩ := h_step_42658 (G^[6] s) d _ X w _ h_step_47882 aux_sym_3988 hsize hgen hcont hbl
  have h7 : G (G^[6] s) ≤ G' s := hGG'.le (i := 7) (le_of_eq rfl) (by norm_num)
  refine ⟨O', (J ^ m)⁻¹, ?_, mono (hGG'.le le_rfl (by norm_num)) hls, h_step_22171, ?_⟩
  · obtain ⟨z, hz, hzs, hind⟩ := h_step_41736
    exact ⟨z, hz, fun i => mono h7 (hzs i), hind⟩
  · rintro f ⟨hfe, h_step_1112⟩
    obtain ⟨u, hu, hle⟩ := h_step_2522 s d m N X e hy he hm f hfe h_step_1112 O' hcont'.1
    obtain ⟨k, hk⟩ := hwf (Sum.inl ⟨u, (h_step_34781 _).2 hu.2⟩)
    have aux_sym_8683 := hcont'.2 k
    rw [hk] at aux_sym_8683
    have h_step_8379 := (mem_iff O' h_step_35628).1 aux_sym_8683
    refine (mem_iff O' (pow_ne_zero _ h_step_35628)).2 ?_
    rw [map_pow]
    exact hle.trans (pow_le_pow_left' h_step_8379 m)

end aux_sym_5167.aux_sym_7962.AuxNs2938
