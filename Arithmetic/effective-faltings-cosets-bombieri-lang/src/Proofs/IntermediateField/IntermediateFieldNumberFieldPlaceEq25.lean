module
public import Proofs.MvPolynomial.MvpolyAlgHomFinset6
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly96
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs1931

section Values
variable {K F : Type} [Field K] [Field F]

private lemma aux_lem_585 (z : aux_sym_5167.V.AuxStruct13 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [aux_sym_5167.V.AuxStruct13.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma aux_sym_290 (z : aux_sym_5167.V.AuxStruct13 K F) : z.val 0 = 0 := by
  simp only [aux_sym_5167.V.AuxStruct13.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma aux_lem_517 (z : aux_sym_5167.V.AuxStruct13 K F) {x y : K} (hxy : x / y ∈ z.A) (hy : y ∈ z.A) (h0 : y ≠ 0)
    (h_step_18726 : z.val y ≠ 0) : z.val (x / y) = z.val x / z.val y := by
  rw [eq_div_iff h_step_18726, ← aux_lem_585 z hxy hy, div_mul_cancel₀ x h0]

end Values

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : MvPolynomial σ ℤ} (hq : aux_sym_388 g q) :
    aux_sym_388 g' q :=
  ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.AuxNs1344 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private lemma aux_lem_24726 {g' : ℕ} (hΦ : Φ.AuxNs3915 g c U T) (h : g ≤ g') : Φ.AuxNs3915 g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => AuxNs4442.aux_sym_10705 h (aux_sym_10106 j),
    fun l => ⟨AuxNs4442.aux_sym_10705 h (h7 l).1, fun i => AuxNs4442.aux_sym_10705 h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, e⟩ := h3 a b l
  exact ⟨q, aux_sym_6714 h hq, e⟩

private lemma aux_le_lem_9622 (hΦ : Φ.AuxNs3915 g c U T) : Φ.n + 1 ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra aux_sym_8036
    have h1 := ha i i
    have h2 := ha i j
    rw [if_pos rfl] at h1
    rw [← hij, h1, if_neg aux_sym_8036] at h2
    exact one_ne_zero h2
  have := Fintype.card_le_of_injective a hinj
  simp only [Fintype.card_fin] at this
  have := hΦ.2.1
  omega

private lemma card_le_lem_90 (hΦ : Φ.AuxNs3915 g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have := hΦ.2.1
  have h1 := Finset.card_le_univ U
  have h2 := Finset.card_le_univ T
  simp only [Fintype.card_fin] at h2
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private lemma log_option_le_of_number_field_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (aux_sym_403 : F) (hf : aux_sym_403 ≠ 0) (d : ι₀ → F) (hP : ∀ i, d i ≠ 0 → P i) (N : ℝ)
    (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w aux_sym_403) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim aux_sym_403 d)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / aux_sym_403)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => aux_sym_403) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w aux_sym_403 := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim aux_sym_403 d)) := (Set.finite_range _).bddAbove
  have hSM : w aux_sym_403 ≤ ⨆ j : Option ι₀, w (j.elim aux_sym_403 d) := le_ciSup hbdd none
  obtain ⟨j₀, aux_sym_1391⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim aux_sym_403 d))
  cases j₀ with
  | none =>
    change w aux_sym_403 = _ at aux_sym_1391
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false,
      sub_zero, add_zero]
    rw [← aux_sym_1391]
    linarith
  | some i =>
    change w (d i) = _ at aux_sym_1391
    have h_step_21006 : 0 < w (d i) := by rw [aux_sym_1391]; exact hS.trans_le hSM
    have aux_sym_6653 : d i ≠ 0 := fun h => by rw [h, map_zero] at h_step_21006; exact lt_irrefl _ h_step_21006
    refine ⟨some ⟨i, hP i aux_sym_6653⟩, ?_⟩
    have hl : Real.log (w ((some ⟨i, hP i aux_sym_6653⟩ : Option {i // P i}).elim 1 fun β => d β.1 / aux_sym_403)) =
        Real.log (w (d i)) - Real.log (w aux_sym_403) := by
      rw [Option.elim_some, map_div₀, Real.log_div h_step_21006.ne' hS.ne']
    rw [hl, ← aux_sym_1391]
    split <;> linarith

open Classical in
private lemma ideal_log_ne_of_number_field_lem {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    aux_sym_5167.V.aux_sym_5267 j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [aux_sym_5167.V.aux_sym_5267]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra h_step_41654
  apply hw
  simp [hc w h_step_41654, hj, hu]

private lemma le_of_number_field_finrank_lem_17 {F : Type} [Field F] [NumberField F] (ω : AuxNs3590 ρ) {G G' : ℕ → ℕ}
    {g₁ : ℕ} (h₁ : 2 * (g + 1) ≤ g₁ + 1) (h₂ : 2 * G g₁ ≤ G' g)
    (h₃ : 2 * G (g₁ + finrank ℚ F) ≤ G' (g + finrank ℚ F)) (c : γ → F) (x : Fin (r + 1) → F) :
    2 * ω.numberFieldMvpolyFinrankDef_63 G g₁ c x ≤ ω.numberFieldMvpolyFinrankDef_63 G' g c x := by
  have hh : 0 ≤ logHeight x := logHeight_nonneg x
  have hA : 0 ≤ ω.aux_sym_2182 x + ∑ j, logHeight₁ (c j) :=
    add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hB : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have e₁ : 2 * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / ((g : ℝ) + 1) := by
    have h : (2 * ((g : ℝ) + 1)) ≤ (g₁ : ℝ) + 1 := by exact_mod_cast h₁
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have e₂ : (2 * G g₁ : ℝ) ≤ G' g := by exact_mod_cast h₂
  have e₃ : (2 * G (g₁ + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast h₃
  unfold AuxNs3590.numberFieldMvpolyFinrankDef_63
  nlinarith [mul_le_mul_of_nonneg_right e₁ hh, mul_le_mul_of_nonneg_right e₂ hA, mul_le_mul_of_nonneg_right e₃ hB]

private lemma aux_sym_5639 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (d : ℕ) :
    G^[4] g ≤ G' g ∧ 2 * (g + 1) ≤ G^[3] g + 1 ∧ 2 * G (G^[3] g) ≤ G' g ∧
      2 * G (G^[3] g + d) ≤ G' (g + d) := by
  have hG := aux_sym_5952.1
  have hj : ∀ b, aux_sym_1727 G b ≤ G' b := fun b => by simpa using aux_sym_5952.2 b
  have h_step_40805 : ∀ b n, n ≤ 6 → G^[n] b ≤ G' b := fun b n hn =>
    (hG.aux_le_lem_5661 (le_trans (by linarith [hG.aux_le_lem_4309 b])
      (hG.aux_sym_3857 (by norm_num : 2 ≤ 99) le_rfl))).trans (hj b)
  refine ⟨h_step_40805 g 4 (by norm_num), ?_, ?_, ?_⟩
  · have h1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; exact hG.aux_sym_117 g
    have h2 : g + 1 + (g + 1) ≤ G^[2] g := hG.aux_sym_266 h1 h1
    have h3 : G^[2] g ≤ G^[3] g := hG.aux_sym_3857 (by norm_num) le_rfl
    omega
  · show 2 * G^[4] g ≤ G' g
    have h2 : 2 ≤ G^[4] g := le_trans (by omega) (hG.aux_le_lem_9459 4 g)
    exact (hG.aux_sym_351 h2 le_rfl : 2 * G^[4] g ≤ G^[5] g).trans (h_step_40805 g 5 (by norm_num))
  · have ha : G^[3] g ≤ G^[3] (g + d) := hG.aux_sym_3857 le_rfl (Nat.le_add_right g d)
    have hb : d ≤ G^[3] (g + d) := le_trans (Nat.le_add_left d g) (hG.aux_sym_582 3 _)
    have hd : G (G^[3] g + d) ≤ G^[5] (g + d) := hG.aux_le_lem_6 (hG.aux_sym_266 ha hb)
    have h2 : 2 ≤ G^[5] (g + d) := le_trans (by omega) (hG.aux_le_lem_9459 5 _)
    exact (hG.aux_sym_351 h2 hd : 2 * G (G^[3] g + d) ≤ G^[6] (g + d)).trans (h_step_40805 _ 6 (by norm_num))

end AuxNs1931

open AuxNs1931 in
theorem aux_lem_14601 : AuxNs1931 := by
  classical
  intro G G' aux_sym_5952 hT h_step_6363 h_step_20231 g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hb h_step_29888 s hs hs0 h_step_3470 F _ _ z hz V hV
  have hG : aux_sym_8606 G := aux_sym_5952.1
  obtain ⟨aux_sym_5852, hB1, aux_sym_4104, aux_sym_8842⟩ := aux_sym_5639 (g := g) aux_sym_5952 (finrank ℚ F)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  set y := finsetDef_443 c U ξ T
  let E : AuxNs1828 := AuxNs4442.auxDef_3569 hΦ
  have h_step_32240 : AuxNs32.AuxNs2804 G := hT.1.1
  have h_step_10585 : AuxNs32.derivationDef_3 G := hT.1.2.2.2.2.2.2.2.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.aux_sym_3857 h le_rfl
  have hf2 : aux_sym_9536 (G^[2] g) y f := AuxNs4442.aeval_of_mvpoly_lem_77 hT hG hΦ h_step_29888 hs
  have h0 : aux_sym_9536 (G g) y 0 := by
    have h := (h_step_32240 E g (ξ b) (ξ b) (hΦ.2.2.2.2.2.2 b).1 (hΦ.2.2.2.2.2.2 b).1).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have aux_sym_10797 : ∀ i, E.AuxStruct302 (G^[2] g) (fun j => ((Φ.D i).restrictScalars ℚ) (E.y j)) := fun i => by
    have hc := card_le_lem_90 hΦ
    have hg2 : g ≤ G^[2] g := hG.aux_sym_582 2 g
    refine ⟨hc.trans hg2, hc.trans hg2, fun j => ?_⟩
    rcases j with j | t
    · change aux_sym_9536 _ y (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]
      exact AuxNs4442.aux_sym_10705 (hle (i := 1) (by norm_num)) h0
    · exact AuxNs4442.aux_sym_10705 hg2 ((hΦ.2.2.2.2.2.2 t).2 i)
  have hDf : ∀ i, aux_sym_9536 (G^[3] g) y (Φ.D i f) := fun i =>
    h_step_10585 E (G^[2] g) ((Φ.D i).restrictScalars ℚ) f (aux_sym_10797 i) hf2
  have hfi : aux_sym_9536 (G^[3] g) y f⁻¹ := (h_step_32240 E (G^[2] g) f f hf2 hf2).2.2.2.1
  have hq : ∀ i, aux_sym_9536 (G^[4] g) y (Φ.D i f / f) := fun i => by
    rw [div_eq_mul_inv]
    exact (h_step_32240 E (G^[3] g) _ _ (hDf i) hfi).2.1
  have h_step_45035 : ∀ {a}, aux_sym_9536 (G^[4] g) y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun ha =>
    hz _ (AuxNs4442.aux_sym_10705 aux_sym_5852 ha)
  have hfA : f ∈ z.A := (h_step_45035 (AuxNs4442.aux_sym_10705 (hle (by norm_num)) hf2)).1
  have hfz : z.val f ≠ 0 := (h_step_45035 (AuxNs4442.aux_sym_10705 (hle (by norm_num)) hf2)).2 hs0
  have h_step_24935 : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := fun i =>
    aux_lem_517 z (h_step_45035 (hq i)).1 hfA hs0 hfz
  obtain ⟨h, hh⟩ := AuxNs5698.aux_lem_477 Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => AuxNs5698.derivationMvpolySumDef_2 (h i)
  have hδ : ∀ i p, aeval x (δ i p) = Φ.D i (aeval x p) := fun i p =>
    AuxNs5698.aeval_eq_of_derivation_mvpoly_lem_3 (Φ.D i) (hh i) p
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), AuxNs2546 k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n :=
    fun L _ _ x' hx' h0 =>
      AuxNs5698.intermediate_field_le_of_mvpoly_aeval_lem hρ Φ hb h_step_29888 hh hs0 h_step_3470 L x' hx' (h0 none) fun i => h0 (some i)
  have hτ : ∀ j, aeval x (τ j) = j.elim f fun i => Φ.D i f := by
    intro j
    cases j with
    | none => rfl
    | some i => exact hδ i s
  have h_step_52148 : ∀ j, aux_sym_9536 (G^[3] g) y (aeval x (τ j)) := by
    intro j
    rw [hτ]
    cases j with
    | none => exact AuxNs4442.aux_sym_10705 (hle (by norm_num)) hf2
    | some i => exact hDf i
  have h_step_7447 : Φ.AuxNs3915 (G^[3] g) c U T := aux_lem_24726 hΦ (hG.aux_sym_582 3 g)
  have aux_sym_10234 : auxDef_6647 (G (G^[3] g)) y z := fun a ha => hz a (AuxNs4442.aux_sym_10705 aux_sym_5852 ha)
  have hcard : Fintype.card (Option (Fin Φ.n)) ≤ G^[3] g := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact (aux_le_lem_9622 hΦ).trans (hG.aux_sym_582 3 g)
  have h₁ := h_step_20231 (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T h_step_7447 b hb h_step_29888 (Option (Fin Φ.n)) τ hcard h_step_52148 hcodim
    F z aux_sym_10234 V hV
  have h₂ := h_step_6363 (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T h_step_7447 F z aux_sym_10234
  have key : ∀ w ∈ V, ∃ aux_sym_4323 : Option {β : K × Fin Φ.n // aux_sym_9536 (G^[3] g) y β.1 ∧ Φ.D β.2 β.1 ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (aux_sym_4323.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))) -
            if ∃ _ : Unit, w (aux_sym_4323.elim 1 fun β => z.val β.1.1) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w _
    have hP : ∀ i, z.val (Φ.D i f) ≠ 0 → Φ.D i f ≠ 0 := fun i hi hD => hi (by rw [hD, aux_sym_290])
    obtain ⟨c₀, hc₀⟩ := log_option_le_of_number_field_lem w (fun i => Φ.D i f ≠ 0) (z.val f) hfz (fun i => z.val (Φ.D i f)) hP
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c₀.map fun i => ⟨(f, i.1), AuxNs4442.aux_sym_10705 (hle (by norm_num)) hf2, i.2⟩, ?_⟩
    have e₁ : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (Φ.D i f)) := by
      funext j
      rw [hτ]
      cases j <;> rfl
    rw [e₁]
    cases c₀ with
    | none => simpa using hc₀
    | some i => simpa [h_step_24935] using hc₀
  choose! aux_sym_4323 h_step_19795 using key
  refine le_trans ?_ ((add_le_add h₁ (h₂ (fun _ => none) fun w => if w ∈ V then aux_sym_4323 w else none)).trans ?_)
  · rw [ideal_log_ne_of_number_field_lem _ _ rfl (fun _ => rfl) V _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    simp only [hw, ↓reduceIte]
    convert h_step_19795 w hw
  · have hE := le_of_number_field_finrank_lem_17 (g := g) ω hB1 aux_sym_4104 aux_sym_8842 (fun j => z.val (algebraMap k K (c j)))
      fun l => z.val (ξ l)
    linarith

end AuxNs3019.AuxNs3294
