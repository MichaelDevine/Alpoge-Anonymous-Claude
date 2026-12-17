module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation22

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs4047

private theorem aux_sym_1317 {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] (h_step_54047 : numberFieldDerivationMatrixDef_2) (hS : numberFieldKaehlerSumDef)
    (hR : subalgebraDef_18) (h_step_49295 : kaehlerSubalgebraSumDef) {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (h_step_40194 : AuxNs32.AuxNs263 G) (h_step_11635 : cardDef_105 G) (h_step_47016 : AuxNs890.auxDef_13057 G) {ι : Type}
    [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, aux_sym_9536 g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, AuxNs6360 g w (f i)) (h_step_34892 : BigDivisorialInternal k m (fun l => w (T l)) f)
    (h_step_51228 : HasTrdeg2 k K n) (aux_sym_8993 : IsTranscendenceBasis ℚ fun l => w (T l))
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) (hι : Fintype.card ι ≤ g + 2) (aux_sym_6613 : m ≤ g)
    (h_step_40366 : n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : AuxNs3351 w w') :
    aux_sym_6190 (G (G (G (G (G (G (G (G g)))))))) (fun l => w' (T l)) ∨
      Height.logHeight (aux_sym_313 w w') / finrank ℚ F ≤
        G (G (G (G (G (G (G (G g)))))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l) with h_step_26333
  have h_step_15035 : matrixDetDef_14 aux_sym_1508 t ≠ 0 := ne_zero_of_derivation_lem_35 aux_sym_1508 t aux_sym_8993
  set P := aux_decl_605 w hgen aux_sym_1508 with hP
  set f' : Fin (P.n + 1) → P.K := fun i => f i * matrixDetDef_14 aux_sym_1508 t ^ m with hf'
  have h2 : ∀ b', b' ≤ G b' := fun b' => (by omega : b' ≤ b' + 2).trans (aux_le_lem_8671 hG b')
  have h_step_2695 : g + 2 ≤ G g := aux_le_lem_8671 hG g
  have h_step_39004 : G g ≤ G (G g) := h2 _
  set s := G (G (G g)) with hs
  have aux_sym_4074 : G (G g) ≤ s := h2 _
  have hgs : g ≤ s := by omega
  have hcard : 0 + n + Fintype.card ι ≤ s := by
    have := aux_le_lem_2290 hG (a := n) (b := Fintype.card ι) (c := G g) (by omega) (by omega)
    omega
  have hmn : g + m * n ≤ s := by
    have h1 := aux_le_lem_802 hG (a := m) (b := n) (c := G g) (by omega) (by omega)
    exact aux_le_lem_2290 hG (a := g) (b := m * n) (c := G (G g)) (by omega) h1
  set e0 := Equiv.emptySum (Fin 0) (Fin n) with he0
  set Y : Fin 0 ⊕ Fin n → K := t ∘ e0 with hY
  have h_step_39829 : Y ∘ e0.symm = t := by funext l; simp [hY]
  have h_step_2830 : AlgebraicIndependent ℚ Y := ht.comp _ e0.injective
  have h_step_35996 : ∀ o, aux_sym_9536 s Y (w o) := fun o =>
    aux_sym_10705 (aux_lem_15362 e0 (hw o)) hgs
  have h_step_24932 : gen (Sum.elim Y w) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨o, rfl⟩; exact ⟨.inr o, rfl⟩)
  obtain ⟨J, aux_sym_5952, A, hcomp, hA⟩ := h_step_11635 s K (ι) 0 n Y w hcard
    h_step_2830 h_step_35996 h_step_24932
  obtain ⟨h_step_32240, h_step_50180, -, -, h_step_20468, -⟩ := h_step_40194
  let E : AuxNs1828 := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with h_step_4906
  set aux_sym_7098 := G s2 with h_step_49251
  set aux_sym_9858 := G aux_sym_7098 with h_step_6837
  have h_step_1496 : s ≤ s1 := h2 s
  have h_step_17362 : s + 2 ≤ s1 := aux_le_lem_8671 hG s
  have h_step_33626 : s1 + 2 ≤ s2 := aux_le_lem_8671 hG s1
  have h_step_18128 : s2 + 2 ≤ aux_sym_7098 := aux_le_lem_8671 hG s2
  have h_step_31860 : aux_sym_7098 + 2 ≤ aux_sym_9858 := aux_le_lem_8671 hG aux_sym_7098
  have h_step_25224 : s1 ≤ s2 := h2 s1
  have h_step_13929 : s2 ≤ aux_sym_7098 := h2 s2
  have h_step_36840 : aux_sym_7098 ≤ aux_sym_9858 := h2 aux_sym_7098
  have h_step_4338 : G g ≤ s1 := hG.1 hgs
  have h_step_45224 := h_step_32240 E g (w i0) (w i0) (hw i0) (hw i0)
  have aux_sym_3753 : aux_sym_9536 s1 t (1 : K) := by
    have h := h_step_45224.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact aux_sym_10705 (by simpa using h) h_step_4338
  have aux_sym_3877 : ∀ l, aux_sym_9536 s1 t (t l) := fun l => aux_sym_10705 (h_step_45224.2.2.2.2.1 l) h_step_4338
  have h_step_206 : ∀ j i, aux_sym_9536 s1 t ((A j).x (.inl i)) := by
    intro j i
    have h := aux_lem_15362 e0.symm ((hA j).2.1 (.inl i))
    rwa [h_step_39829] at h
  have hfr : ∀ p, aux_sym_9536 aux_sym_7098 t (aux_sym_288 A t p) := by
    rintro (⟨j, i, c⟩ | ⟨l, c⟩)
    · cases c
      · exact aux_sym_10705 (h_step_206 j i) (by omega)
      · exact aux_sym_10705 (h_step_32240 E s1 1 _ aux_sym_3753 (h_step_206 j i)).1 h_step_13929
    · fin_cases c
      · exact aux_sym_10705 (aux_sym_3877 l) (by omega)
      · exact aux_sym_10705 (h_step_32240 E s1 1 _ aux_sym_3753 (aux_sym_3877 l)).1 h_step_13929
      · have hinv := (h_step_32240 E s1 (t l) (t l) (aux_sym_3877 l) (aux_sym_3877 l)).2.2.2.1
        exact (h_step_32240 E s2 1 _ (aux_sym_10705 aux_sym_3753 h_step_25224) hinv).1
  have h_step_31127 : P.M ≤ Fintype.card ι := by
    exact card_le_of_derivation_lem w hgen aux_sym_1508
  have hPx : ∀ l, aux_sym_9536 s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact aux_sym_3753
    · exact aux_sym_10705 (hw _) (by omega)
  have aux_sym_10797 : E.AuxStruct302 aux_sym_7098 P.x := by
    refine ⟨?_, ?_, fun l => aux_sym_10705 (hPx l) (by omega)⟩
    · change Fintype.card (Fin n) ≤ aux_sym_7098
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have h_step_7877 : ∀ z : K, z ∈ gen (aux_sym_313 w w) := fun z => by
    rw [aux_eq_lem_2042, hgen]; trivial
  have h_step_44074 : ∀ p, AuxNs6360 aux_sym_9858 (aux_sym_313 w w) (aux_sym_288 A t p) := fun p =>
    h_step_20468 E aux_sym_7098 (Fin (P.M + 1)) P.x _ aux_sym_10797 (hfr p) (h_step_7877 _)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', h_step_51764, h_step_29527⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, aux_sym_313 w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), aux_sym_313 w w' (T' l) = w' (T l) :=
    ⟨fun l => cardDef_124 w (T l) (htne l), fun l => aux_eq_lem_12153 w w _ (htne l),
      fun _ _ w' l => aux_eq_lem_12153 w w' _ (htne l)⟩
  have h_step_44540 : (P.x ∘ T' : Fin P.n → P.K) = t := funext h_step_51764
  have h_step_16391 : ∏ l, t l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => htne l
  have aux_sym_4336 : ∀ i, f' i / P.aux_sym_10671 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [aux_lem_19218, show matrixDetDef_14 P.aux_sym_1508 (P.x ∘ T') = matrixDetDef_14 aux_sym_1508 t from congrArg (matrixDetDef_14 aux_sym_1508) h_step_44540]
    change f i * matrixDetDef_14 aux_sym_1508 t ^ m / (matrixDetDef_14 aux_sym_1508 t / ∏ l, aux_sym_313 w w (T' l)) ^ m = _
    simp only [h_step_51764]
    exact aux_eq_lem_6782 h_step_15035
  have h_step_40260 : ∀ i, AuxNs6360 aux_sym_9858 P.x (f' i / P.aux_sym_10671 (P.x ∘ T') ^ m) := by
    intro i
    rw [aux_sym_4336 i]
    obtain ⟨a, b', ha, hb', aux_sym_989, hab⟩ := hf i
    have hq : AuxNs6360 s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', aux_sym_6714 (prod_of_mvpoly_lem_4 ha _ m) hmn,
        aux_sym_6714 hb' (by omega), aux_sym_989, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, aux_sym_9536 s t (w l) := fun l => aux_sym_10705 (hw l) hgs
    have h1 := (h_step_50180 E s (ι)).1 w _ hwt hq
    exact h_step_20468 E aux_sym_7098 (Fin (P.M + 1)) P.x _ aux_sym_10797 (aux_sym_10705 h1 (by omega)) (h_step_7877 _)
  have h_step_43326 : AuxNs890.auxDef_12992 aux_sym_9858 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => aux_sym_413 _⟩, ?_, h_step_40260⟩
    · change P.M + 1 ≤ aux_sym_9858; omega
    · rw [h_step_44540]; exact ht
    · intro l; rw [h_step_44540]; exact aux_sym_10705 (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ aux_sym_9858
      have h_step_16670 : m + (n + 1) ≤ G (G g) := aux_le_lem_2290 hG (by omega) (by omega)
      omega
  have h_step_55314 : Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ aux_sym_9858 :=
    (card_le_lem_6 hG aux_sym_5952 (by
      have h_step_15421 : G g + 2 ≤ G (G g) := aux_le_lem_8671 hG _
      have := aux_le_lem_2290 hG (a := n + 1) (b := n + 2) (c := G (G g)) (by omega) (by omega)
      omega)).trans h_step_36840
  have hfb := of_number_field_derivation_lem h_step_54047 hS hR h_step_49295 w hgen h_step_51228 aux_sym_1508 t aux_sym_8993 f h_step_34892 (Y ∘ Sum.inl) A hcomp
  have h_step_54598 : AuxNs890.AuxNs3507 aux_sym_9858 P m 0 f' :=
    ⟨Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)), h_step_55314,
      (cardDef_43 A t : _ → K), fun l => h_step_44074 _,
      hfb⟩
  have h_step_28292 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    of_number_field_lem_18 h_step_34892 (pow_ne_zero m h_step_15035)
  rcases h_step_47016 aux_sym_9858 P T' m f' h_step_43326 h_step_54598 h_step_28292 F (aux_sym_313 w w') (aux_sym_3909 hspec) with
    hE | hH
  · left
    exact aux_lem_9384 (fun l => h_step_29527 F w' l) hE
  · right
    have h0 : P.logSumDef_13 (aux_sym_313 w w') = 0 := eq_zero_of_number_field_derivation_lem w hgen aux_sym_1508 _
    have h1 : (G aux_sym_9858 : ℝ) * P.logSumDef_13 (aux_sym_313 w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

theorem aux_lem_25114 : auxDef_2822 := by
  intro h_step_19766 h_step_10585 h_step_54047 hS hR h_step_49295 G G' hL h_step_40194 h_step_11635 h_step_47016 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_step_34892 F
    _ _ _ x hx hxb
  have hG := hL.1
  have hgen : gen w = ⊤ := eq_of_intermediate_field_number_field_lem_6 V θ hb hθ
  have h_step_51228 : HasTrdeg2 k V.auxDef_212 n := of_number_field_lem_88 t w ht hw hgen
  have aux_sym_8993 : IsTranscendenceBasis ℚ t := aux_lem_31877 t w ht hw hgen
  obtain ⟨aux_sym_1508⟩ := h_step_10585 _ n (h_step_19766 k _ n h_step_51228)
  have h_step_38620 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have h_step_40366 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T h_step_38620
  obtain ⟨aux_sym_5996, h_step_35565⟩ : ∃ aux_sym_5996 : Option (Fin (V.M + 1)) → F,
      aux_sym_5996 = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : AuxNs3351 w aux_sym_5996 := h_step_35565 ▸ alg_hom_lem_149 V θ hb x hx hxb
  rcases aux_sym_1317 h_step_54047 hS hR h_step_49295 hG h_step_40194 h_step_11635 h_step_47016 w hgen (fun l => some (T l)) ht hw none f
    hf h_step_34892 h_step_51228 aux_sym_8993 aux_sym_1508 (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega)
    (by omega) F aux_sym_5996 hspec with hE | hH
  · left
    have hyT : (fun l => aux_sym_5996 (some (T l))) = fun l => x (T l) / x b := by subst h_step_35565; rfl
    rw [hyT] at hE
    refine aux_lem_7501 hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact aux_le_lem_5421 hG (i := 8) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F with hd
    have h_step_21006 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
    have h_step_14704 : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have hxy : Height.logHeight x ≤ Height.logHeight (aux_sym_313 w aux_sym_5996) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine le_of_number_field_lem_2 w aux_sym_5996 _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, aux_iff_lem_1876]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [h_step_35565, div_eq_inv_mul]
    have hG' : G (G^[7] g + d) ≤ G' (g + d) := by
      have ha : G^[7] g ≤ G^[7] (g + d) := aux_le_lem_5421 hG (i := 7) (j := 7) le_rfl (Nat.le_add_right g d)
      have h_step_34718 : d ≤ G^[7] (g + d) :=
        aux_le_lem_5421 hG (i := 0) (j := 7) (by norm_num) (Nat.le_add_left d g)
      have hsum := aux_le_lem_2290 hG ha h_step_34718
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[7] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact aux_le_lem_5421 hG (i := 9) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (aux_sym_313 w aux_sym_5996) / d :=
          div_le_div_of_nonneg_right hxy h_step_21006.le
      _ ≤ G (G^[7] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') h_step_14704

end aux_sym_5167.V.aux_sym_956
