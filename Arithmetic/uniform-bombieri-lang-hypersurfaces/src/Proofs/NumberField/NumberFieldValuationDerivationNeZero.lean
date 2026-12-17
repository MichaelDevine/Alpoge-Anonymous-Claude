module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation22

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.aux_sym_956.AuxNs4047 aux_sym_4157

namespace AuxNs4570

theorem prod_ne_zero_of_derivation_sum_lem {K : Type} [Field K] [CharZero K] {n m r : ℕ}
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) (τ : Fin n → K)
    (hτ : ∀ l, O.valuation (τ l) = 1) (h_step_41477 : matrixDetDef_14 aux_sym_1508 τ ≠ 0) (c : Fin r → K)
    (z : Fin r → Fin m → Fin n → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a e l, z a e l ∈ O) (a : K)
    (ha : a = ∑ i, c i * ∏ e, matrixDetDef_14 aux_sym_1508 (z i e)) :
    ∃ u : Fin n → K, (∀ l, O.valuation (u l) = 1) ∧ matrixDetDef_14 aux_sym_1508 u ≠ 0 ∧
      a / (matrixDetDef_14 aux_sym_1508 u / ∏ l, u l) ^ m ∈ O := by
  classical
  let cand : Option (Fin r × Fin m) → Fin n → K := fun p => p.elim τ fun q => z q.1 q.2
  have h_step_30 : ∀ p l, cand p l ∈ O := by
    rintro (_ | ⟨i, e⟩) l
    · exact (O.valuation_le_one_iff _).1 (hτ l).le
    · exact hz i e l
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => O.valuation (matrixDetDef_14 aux_sym_1508 (cand p))) ⟨none, Finset.mem_univ _⟩
  set y := cand p
  have h_step_51342 : matrixDetDef_14 aux_sym_1508 y ≠ 0 := by
    intro h0
    have h1 := hp none (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact h_step_41477 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le'))
  have aux_sym_6589 : O.valuation (matrixDetDef_14 aux_sym_1508 y) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_51342
  let u : Fin n → K := fun l => if O.valuation (y l) = 1 then y l else 1 + y l
  have hu : ∀ l, O.valuation (u l) = 1 := by
    intro l
    by_cases h : O.valuation (y l) = 1
    · simp only [u, if_pos h]; exact h
    · simp only [u, if_neg h]; exact (aux_eq_lem_5528 O (h_step_30 p l)).resolve_left h
  have h_step_8379 : matrixDetDef_14 aux_sym_1508 u = matrixDetDef_14 aux_sym_1508 y := by
    refine (congrArg (matrixDetDef_14 aux_sym_1508) (funext fun l => ?_)).trans
      (eq_of_derivation_lem_343 aux_sym_1508 y fun l => !decide (O.valuation (y l) = 1))
    by_cases h : O.valuation (y l) = 1 <;> simp [u, h]
  have aux_sym_8200 : ∏ l, u l ∈ O := prod_mem fun l _ => (O.valuation_le_one_iff _).1 (hu l).le
  refine ⟨u, hu, h_step_8379 ▸ h_step_51342, ?_⟩
  rw [h_step_8379, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  refine O.mul_mem _ _ ?_ (pow_mem aux_sym_8200 _)
  rw [ha, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_assoc, ← Fin.prod_const m (matrixDetDef_14 aux_sym_1508 y), ← Finset.prod_div_distrib]
  refine O.mul_mem _ _ (hc i) (prod_mem fun e _ => ?_)
  rw [← O.valuation_le_one_iff, map_div₀]
  have h1 : O.valuation (matrixDetDef_14 aux_sym_1508 (z i e)) ≤ O.valuation (matrixDetDef_14 aux_sym_1508 y) :=
    hp (some (i, e)) (Finset.mem_univ _)
  exact (div_le_one₀ (zero_lt_iff.2 aux_sym_6589)).2 h1

theorem of_number_field_derivation_lem_3 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (h_step_54047 : numberFieldDerivationMatrixDef_2) (h_step_35767 : AuxNs416.AuxNs4368.AuxNs1115) {ι : Type}
    [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m : ℕ} (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K))
    (t : Fin n → K) (ht : ∀ l, t l ≠ 0) (hJt : matrixDetDef_14 aux_sym_1508 t ≠ 0) (f : Fin (n + 1) → K)
    (hf : BigDivisorialInternal k m t f) (i : Fin (n + 1)) :
    aevalDef_11 (aux_decl_605 w hw aux_sym_1508) m 0 (f i * matrixDetDef_14 aux_sym_1508 t ^ m) := by
  intro O b hO _
  have h_step_1921 : mvpolyAlgHomAevalDef_18 k n (show ValuationSubring K from O) := h_step_35767 k K n _ hO
  obtain ⟨r, c, z, hc, hz, he⟩ := hf.2 i O h_step_1921
  obtain ⟨ev, -, aux_sym_398⟩ := h_step_54047 k K n m aux_sym_1508
  have ha : f i * matrixDetDef_14 aux_sym_1508 t ^ m = ∑ a, c a * ∏ e, matrixDetDef_14 aux_sym_1508 (z a e) := by
    have h1 := congrArg ev he
    simp only [map_sum, map_smul, smul_eq_mul] at h1
    rw [aux_sym_398 fun _ => t] at h1
    simp only [aux_sym_398] at h1
    simpa [matrixDetDef_14, Finset.prod_const] using h1
  choose d hd using fun l => aux_eq_lem_11468 O (t l)
  obtain ⟨u, hu, h_step_8379, hmem⟩ := prod_ne_zero_of_derivation_sum_lem aux_sym_1508 O (fun l => auxDef_12486 (t l) (d l)) hd
    (ne_zero_of_derivation_lem_13 aux_sym_1508 t ht d hJt) c z hc hz _ ha
  refine ⟨u, ?_, ?_, fun _ l => hu l⟩
  · rw [aux_lem_19218 (aux_decl_605 w hw aux_sym_1508) u]
    exact div_ne_zero h_step_8379 (Finset.prod_ne_zero_iff.2 fun l _ => aux_ne_zero_lem_408 O (hu l))
  · rw [aux_lem_19218 (aux_decl_605 w hw aux_sym_1508) u, pow_zero, one_mul]
    exact hmem

theorem aux_sym_3638 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (h_step_54047 : numberFieldDerivationMatrixDef_2) (h_step_35767 : AuxNs416.AuxNs4368.AuxNs1115) {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (h_step_40194 : AuxNs32.AuxNs263 G) (h_step_47016 : aux_sym_6159.auxDef_13057 G) {ι : Type} [Fintype ι] (w : ι → K)
    (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι) (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, aux_sym_9536 g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, AuxNs6360 g w (f i)) (h_step_34892 : BigDivisorialInternal k m (fun l => w (T l)) f)
    (aux_sym_8993 : IsTranscendenceBasis ℚ fun l => w (T l)) (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (aux_sym_6613 : m ≤ g) (h_step_40366 : n ≤ g + 1) (F : Type) [Field F]
    [NumberField F] (w' : ι → F) (hspec : AuxNs3351 w w') :
    aux_sym_6190 (G (G (G (G (G (G g)))))) (fun l => w' (T l)) ∨
      Height.logHeight (aux_sym_313 w w') / finrank ℚ F ≤
        G (G (G (G (G (G g)))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have h_step_15035 : matrixDetDef_14 aux_sym_1508 t ≠ 0 := ne_zero_of_derivation_lem_35 aux_sym_1508 t aux_sym_8993
  set P := aux_decl_605 w hgen aux_sym_1508
  set f' : Fin (P.n + 1) → P.K := fun i => f i * matrixDetDef_14 aux_sym_1508 t ^ m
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
  obtain ⟨h_step_32240, h_step_50180, -, -, h_step_20468, -⟩ := h_step_40194
  let E : AuxNs1828 := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with h_step_4906
  have h_step_1496 : s + 2 ≤ s1 := aux_le_lem_8671 hG s
  have h_step_25224 : s1 + 2 ≤ s2 := aux_le_lem_8671 hG s1
  have h_step_4338 : G g ≤ s1 := hG.1 hgs
  have h_step_45224 := h_step_32240 E g (w i0) (w i0) (hw i0) (hw i0)
  have aux_sym_3753 : aux_sym_9536 s1 t (1 : K) := by
    have h := h_step_45224.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact aux_sym_10705 (by simpa using h) h_step_4338
  have h_step_31127 : P.M ≤ Fintype.card ι := card_le_of_derivation_lem w hgen aux_sym_1508
  have hPx : ∀ l, aux_sym_9536 s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact aux_sym_3753
    · exact aux_sym_10705 (hw _) (by omega)
  have aux_sym_10797 : E.AuxStruct302 s1 P.x := by
    refine ⟨?_, ?_, fun l => hPx l⟩
    · change Fintype.card (Fin n) ≤ s1
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have h_step_7877 : ∀ z : K, z ∈ gen (aux_sym_313 w w) := fun z => by
    rw [aux_eq_lem_2042, hgen]; trivial
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', h_step_51764, h_step_29527⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, aux_sym_313 w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), aux_sym_313 w w' (T' l) = w' (T l) :=
    ⟨fun l => cardDef_124 w (T l) (htne l), fun l => aux_eq_lem_12153 w w _ (htne l),
      fun _ _ w' l => aux_eq_lem_12153 w w' _ (htne l)⟩
  have h_step_44540 : (P.x ∘ T' : Fin P.n → P.K) = t := funext h_step_51764
  have aux_sym_4336 : ∀ i, f' i / P.aux_sym_10671 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [aux_lem_19218, show matrixDetDef_14 P.aux_sym_1508 (P.x ∘ T') = matrixDetDef_14 aux_sym_1508 t from
      congrArg (matrixDetDef_14 aux_sym_1508) h_step_44540]
    change f i * matrixDetDef_14 aux_sym_1508 t ^ m / (matrixDetDef_14 aux_sym_1508 t / ∏ l, aux_sym_313 w w (T' l)) ^ m = _
    simp only [h_step_51764]
    exact aux_eq_lem_6782 h_step_15035
  have h_step_40260 : ∀ i, AuxNs6360 s2 P.x (f' i / P.aux_sym_10671 (P.x ∘ T') ^ m) := by
    intro i
    rw [aux_sym_4336 i]
    obtain ⟨a, b', ha, hb', aux_sym_989, hab⟩ := hf i
    have hq : AuxNs6360 s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', aux_sym_6714 (prod_of_mvpoly_lem_4 ha _ m) hmn,
        aux_sym_6714 hb' (by omega), aux_sym_989, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, aux_sym_9536 s t (w l) := fun l => aux_sym_10705 (hw l) hgs
    have h1 := (h_step_50180 E s ι).1 w _ hwt hq
    exact h_step_20468 E s1 (Fin (P.M + 1)) P.x _ aux_sym_10797 (aux_sym_10705 h1 (by omega)) (h_step_7877 _)
  have h_step_43326 : AuxNs890.auxDef_12992 s2 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => aux_sym_413 _⟩, ?_, h_step_40260⟩
    · change P.M + 1 ≤ s2; omega
    · rw [h_step_44540]; exact ht
    · intro l; rw [h_step_44540]; exact aux_sym_10705 (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ s2
      have h_step_16670 : m + (n + 1) ≤ G (G g) := aux_le_lem_2290 hG (by omega) (by omega)
      omega
  have aux_sym_2075 : ∀ i, aux_sym_6159.aevalDef_11 P m 0 (f' i) :=
    of_number_field_derivation_lem_3 h_step_54047 h_step_35767 w hgen aux_sym_1508 t htne h_step_15035 f h_step_34892
  have h_step_28292 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    of_number_field_lem_18 h_step_34892 (pow_ne_zero m h_step_15035)
  rcases h_step_47016 s2 P T' m f' h_step_43326 aux_sym_2075 h_step_28292 F (aux_sym_313 w w') (aux_sym_3909 hspec) with hE | hH
  · left
    exact aux_lem_9384 (fun l => h_step_29527 F w' l) hE
  · right
    have h0 : P.logSumDef_13 (aux_sym_313 w w') = 0 := eq_zero_of_number_field_derivation_lem w hgen aux_sym_1508 _
    have h1 : (G s2 : ℝ) * P.logSumDef_13 (aux_sym_313 w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

end AuxNs4570

open AuxNs4570 in
theorem aux_lem_1554 : AuxNs4570 := by
  intro h_step_19766 h_step_10585 h_step_54047 h_step_35767 G G' hL h_step_40194 h_step_47016 g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_step_34892 F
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
  rcases aux_sym_3638 h_step_54047 h_step_35767 hG h_step_40194 h_step_47016 w hgen (fun l => some (T l)) ht hw none f hf h_step_34892 aux_sym_8993 aux_sym_1508
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) (by omega) F aux_sym_5996 hspec
    with hE | hH
  · left
    have hyT : (fun l => aux_sym_5996 (some (T l))) = fun l => x (T l) / x b := by subst h_step_35565; rfl
    rw [hyT] at hE
    refine aux_lem_7501 hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact aux_le_lem_5421 hG (i := 6) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F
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
    have hG' : G (G^[5] g + d) ≤ G' (g + d) := by
      have ha : G^[5] g ≤ G^[5] (g + d) :=
        aux_le_lem_5421 hG (i := 5) (j := 5) le_rfl (Nat.le_add_right g d)
      have h_step_53896 : d ≤ G^[5] (g + d) :=
        aux_le_lem_5421 hG (i := 0) (j := 5) (by norm_num) (Nat.le_add_left d g)
      have hsum := aux_le_lem_2290 hG ha h_step_53896
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[5] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact aux_le_lem_5421 hG (i := 7) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (aux_sym_313 w aux_sym_5996) / d :=
          div_le_div_of_nonneg_right hxy h_step_21006.le
      _ ≤ G (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') h_step_14704

end aux_sym_5167.aux_sym_6159
