module
public import Proofs.General.AuxLtLemmas12
public import Proofs.MvPolynomial.MvpolyPolyRingHom51
public import Proofs.NumberField.NumberFieldPlaceMvpolyEq23
public import Proofs.MvPolynomial.MvpolyAlgHomFinset6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs5518
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

section AuxNs6858
variable {τ R : Type} [CommRing R] {y : τ → R}

theorem aux_lem_3156 {x : R} {a b : ℕ} (h : a ≤ b) (hx : aux_sym_9536 a y x) : aux_sym_9536 b y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem aux_lem_19447 {s : ℕ} (hs : 1 ≤ s) : aux_sym_9536 s y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]; exact hs
  · rw [support_X]; simpa using Nat.one_le_two_pow

end AuxNs6858

section Values
variable {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)

theorem aux_sym_6400 {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := dif_pos h

theorem aux_sym_290 : z.val 0 = 0 := by rw [aux_sym_6400 z (zero_mem _)]; exact map_zero z.φ

theorem aux_lem_319 : z.val 1 = 1 := by rw [aux_sym_6400 z (one_mem _)]; exact map_one z.φ

theorem aux_lem_530 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hb, aux_sym_6400 z (add_mem ha hb), ← map_add]; rfl

theorem aux_lem_585 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hb, aux_sym_6400 z (mul_mem ha hb), ← map_mul]; rfl

theorem aux_sym_63 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [inv_zero, aux_sym_290, inv_zero]
  · have h : z.val a * z.val a⁻¹ = 1 := by rw [← aux_lem_585 z ha ha', mul_inv_cancel₀ h0, aux_lem_319]
    exact (inv_eq_of_mul_eq_one_right h).symm

end Values

theorem eq_of_number_field_place_lem_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {x : F} (hx : w x < 1) :
    w (1 + x) = 1 := by
  apply le_antisymm
  · exact (w.add_le 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  · by_contra h
    push_neg at h
    have h' := w.add_le (1 + x) (-x)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h'
    exact absurd h' (not_le.2 (max_lt h hx))

section auxDef_2810
variable {K F : Type} [Field K] [Field F] [NumberField F] (z : aux_sym_5167.V.AuxStruct13 K F) (w : FinitePlace F)

open Classical in
def aux_sym_10037 (u : K) : K := if w (z.val u) ≤ 1 then u else u⁻¹

open Classical in
def auxDef_851 (v : K) : K := if w (z.val v) = 1 then v else 1 + v

theorem aux_sym_10250 (u : K) : aux_sym_10037 z w u = u ∨ aux_sym_10037 z w u = u⁻¹ := by
  unfold aux_sym_10037; split_ifs <;> simp

theorem aux_sym_8844 (v : K) : auxDef_851 z w v = v ∨ auxDef_851 z w v = 1 + v := by
  unfold auxDef_851; split_ifs <;> simp

theorem aux_le_lem_3960 {u : K} (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A) : w (z.val (aux_sym_10037 z w u)) ≤ 1 := by
  unfold aux_sym_10037
  split_ifs with h
  · exact h
  · rw [aux_sym_63 z hu hu', map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 h).le

theorem aux_eq_lem_1450 {v : K} (aux_sym_6589 : v ∈ z.A) (h : w (z.val v) ≤ 1) : w (z.val (auxDef_851 z w v)) = 1 := by
  unfold auxDef_851
  split_ifs with h1
  · exact h1
  · rw [aux_lem_530 z (one_mem _) aux_sym_6589, aux_lem_319]; exact eq_of_number_field_place_lem_3 w (lt_of_le_of_ne h h1)

theorem eq_of_derivation_lem_656 {k : Type} [Field k] [Algebra k K] (D : Derivation k K K) (v : K) :
    D (auxDef_851 z w v) = D v := by
  unfold auxDef_851; split_ifs <;> simp

end auxDef_2810

section Data
variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.AuxNs1344 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem aux_lem_8450 (hΦ : Φ.AuxNs3915 g c U T) {g' : ℕ} (h : g ≤ g') : Φ.AuxNs3915 g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => aux_lem_3156 h (aux_sym_10106 j),
    fun l => ⟨aux_lem_3156 h (h7 l).1, fun i => aux_lem_3156 h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, hq'⟩ := h3 a b l
  exact ⟨q, ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hq'⟩

theorem aux_sym_9024 (hΦ : Φ.AuxNs3915 g c U T) : Φ.n ≤ ω.g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra aux_sym_8036
    have h1 := ha i i
    have h2 := ha i j
    rw [← hij, if_neg aux_sym_8036] at h2
    rw [h2, if_pos rfl] at h1
    exact zero_ne_one h1
  simpa using Fintype.card_le_of_injective a hinj

theorem card_le_lem_90 (hΦ : Φ.AuxNs3915 g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU := U.card_le_univ
  have hT := T.card_le_univ
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at *
  omega

theorem alg_hom_mem_lem_3 (hc : gen c = ⊤) (a : k) :
    algebraMap k K a ∈ gen (fun j => algebraMap k K (c j)) := by
  have h : algebraMap k K a ∈ (gen c).map (algebraMap k K).toRatAlgHom :=
    (IntermediateField.mem_map _).2 ⟨a, by rw [hc]; trivial, rfl⟩
  rw [gen, IntermediateField.adjoin_map, ← Set.range_comp] at h
  exact h

end Data

end AuxNs5518

open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

open AuxNs5518 in
theorem aux_lem_16604 : AuxNs5518 := by
  intro G G' aux_sym_5952 hT hP h_step_6363 h_step_33826 g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hΛ hb ι' _ τ hcard h_step_52148 hcodim
    F _ _ z hz V hV
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  let E : AuxNs1828 := AuxNs4442.auxDef_3569 hΦ
  have h_step_32240 : AuxNs32.AuxNs2804 G := hT.1.1
  have h_step_50180 : AuxNs32.aux_sym_309 G := hT.1.2.1
  have h_step_10585 : AuxNs32.derivationDef_3 G := hT.1.2.2.2.2.2.2.2.1
  have h_step_26224 : numberFieldSumDef_3 G := hT.2.2.2.2.2.1
  have h_step_13612 := card_le_lem_90 hΦ
  have hg1 : 1 ≤ g := by have := hΦ.2.1; omega
  have hγ : Fintype.card γ ≤ g := by have := hΦ.2.1; omega
  have hn : Φ.n ≤ g := by have := hΦ.2.1; have := aux_sym_9024 hΦ; omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have it : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have h_step_43750 : ∀ {i}, i ≤ 12 → G^[i] g ≤ G' g := fun hi => aux_le_lem_10398 aux_sym_5952 (by omega) g
  have aux_sym_4341 : ∀ i, g ≤ G^[i] g := fun i => (aux_le_lem_9459 hG g i).trans' (by omega)
  have mono : ∀ {i j}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => aux_le_lem_5421 hG g h
  have hinv : ∀ {s : ℕ} {a : K}, aux_sym_9536 s (finsetDef_443 c U ξ T) a → aux_sym_9536 (G s) (finsetDef_443 c U ξ T) a⁻¹ :=
    fun ha => (h_step_32240 E _ _ _ ha ha).2.2.2.1
  have hmul : ∀ {s : ℕ} {a a' : K}, aux_sym_9536 s (finsetDef_443 c U ξ T) a → aux_sym_9536 s (finsetDef_443 c U ξ T) a' →
      aux_sym_9536 (G s) (finsetDef_443 c U ξ T) (a * a') := fun ha ha' => (h_step_32240 E _ _ _ ha ha').2.1
  have aux_sym_1264 : ∀ {s : ℕ} {a a' : K}, aux_sym_9536 s (finsetDef_443 c U ξ T) a → aux_sym_9536 s (finsetDef_443 c U ξ T) a' →
      aux_sym_9536 (G s) (finsetDef_443 c U ξ T) (a + a') := fun ha ha' => (h_step_32240 E _ _ _ ha ha').1
  have aux_sym_3753 : ∀ {s : ℕ}, 1 ≤ s → aux_sym_9536 (G s) (finsetDef_443 c U ξ T) 1 := fun hs => by
    have := (h_step_32240 E _ _ _ (aux_lem_19447 hs) (aux_lem_19447 hs)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at this
    exact this
  have hderiv : ∀ {s : ℕ}, g ≤ s → ∀ (i : Fin Φ.n) {v : K}, aux_sym_9536 s (finsetDef_443 c U ξ T) v →
      aux_sym_9536 (G s) (finsetDef_443 c U ξ T) (Φ.D i v) := by
    intro s hs i v aux_sym_6589
    refine h_step_10585 E s ((Φ.D i).restrictScalars ℚ) v ⟨h_step_13612.trans hs, h_step_13612.trans hs, ?_⟩ aux_sym_6589
    rintro (⟨j, hj⟩ | ⟨l, hl⟩)
    · show aux_sym_9536 s (finsetDef_443 c U ξ T) (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]; exact aux_lem_19447 (hg1.trans hs)
    · show aux_sym_9536 s (finsetDef_443 c U ξ T) (Φ.D i (ξ l))
      exact aux_lem_3156 hs ((hΦ.2.2.2.2.2.2 l).2 i)
  have hmem : ∀ {i : ℕ} {a : K}, i ≤ 12 → aux_sym_9536 (G^[i] g) (finsetDef_443 c U ξ T) a → a ∈ z.A :=
    fun hi ha => (hz _ (aux_lem_3156 (h_step_43750 hi) ha)).1
  let t : ι' → K := fun i => aeval (fun l => ξ l / ξ b) (τ i)
  have hxs : ∀ l, aux_sym_9536 (G^[2] g) (finsetDef_443 c U ξ T) (ξ l / ξ b) := by
    intro l
    rw [div_eq_mul_inv, ← it 1]
    exact hmul (aux_lem_3156 (aux_sym_4341 1) (hΦ.2.2.2.2.2.2 l).1) (hinv (hΦ.2.2.2.2.2.2 b).1)
  have aux_sym_1270 : ∀ i, aux_sym_9536 g (finsetDef_443 c U ξ T) (t i) := h_step_52148
  have h_step_1825 : ∀ i, aux_sym_9536 (G g) (finsetDef_443 c U ξ T) (t i)⁻¹ := fun i => hinv (aux_sym_1270 i)
  have hqs : ∀ i i0, aux_sym_9536 (G^[2] g) (finsetDef_443 c U ξ T) (t i / t i0) := fun i i0 => by
    rw [div_eq_mul_inv]; exact hmul (aux_lem_3156 (aux_sym_4341 1) (aux_sym_1270 i)) (h_step_1825 i0)
  have ht : ∀ i, t i ∈ z.A := fun i => hmem (i := 0) (by omega) (aux_sym_1270 i)
  have hti : ∀ i, (t i)⁻¹ ∈ z.A := fun i => hmem (i := 1) (by omega) (h_step_1825 i)
  obtain ⟨S0, h_step_306, hS0⟩ := MvpolyPolyNs7.finset_card_le_lem_75 hG (finsetDef_443 c U ξ T) hΦ.2.2.2.2.1 (G g)
    (h_step_13612.trans (aux_lt_lem_1121 hG g).le)
  let S' := S0.filter fun u => aux_sym_9536 (G g) (finsetDef_443 c U ξ T) u
  have h_step_13181 : S'.card ≤ G^[4] g := (Finset.card_filter_le _ _).trans h_step_306
  have hus : ∀ p : S', aux_sym_9536 (G g) (finsetDef_443 c U ξ T) p.1 := fun p => (Finset.mem_filter.1 p.2).2
  have hps : ∀ w (p : S'), aux_sym_9536 (G^[2] g) (finsetDef_443 c U ξ T) (aux_sym_10037 z w p.1) := fun w p => by
    rcases aux_sym_10250 z w p.1 with h | h <;> rw [h]
    · exact aux_lem_3156 (mono (by omega : 1 ≤ 2)) (hus p)
    · exact hinv (hus p)
  have hss : ∀ w (p : S'), aux_sym_9536 (G^[4] g) (finsetDef_443 c U ξ T) (auxDef_851 z w (aux_sym_10037 z w p.1)) :=
    fun w p => by
    rcases aux_sym_8844 z w (aux_sym_10037 z w p.1) with h | h <;> rw [h]
    · exact aux_lem_3156 (mono (by omega : 2 ≤ 4)) (hps w p)
    · rw [← it 3]
      refine aux_sym_1264 ?_ (aux_lem_3156 (mono (by omega : 2 ≤ 3)) (hps w p))
      rw [← it 2]; exact aux_sym_3753 (le_trans hg1 (aux_sym_4341 2))
  have hds : ∀ w (p : S') (i : Fin Φ.n), aux_sym_9536 (G^[3] g) (finsetDef_443 c U ξ T) (Φ.D i (aux_sym_10037 z w p.1)) :=
    fun w p i => by rw [← it 2]; exact hderiv (aux_sym_4341 2) i (hps w p)
  have aux_sym_6094 : ∀ p : S', p.1 ∈ z.A ∧ p.1⁻¹ ∈ z.A := fun p =>
    ⟨hmem (i := 1) (by omega) (hus p), hmem (i := 2) (by omega) (by rw [← it 1]; exact hinv (hus p))⟩
  have hvm : ∀ w (p : S'), aux_sym_10037 z w p.1 ∈ z.A := fun w p => hmem (i := 2) (by omega) (hps w p)
  have aux_sym_4595 : ∀ w (p : S'), auxDef_851 z w (aux_sym_10037 z w p.1) ∈ z.A ∧
      (auxDef_851 z w (aux_sym_10037 z w p.1))⁻¹ ∈ z.A := fun w p =>
    ⟨hmem (i := 4) (by omega) (hss w p), hmem (i := 5) (by omega) (by rw [← it 4]; exact hinv (hss w p))⟩
  have hdm : ∀ w (p : S') (i : Fin Φ.n), Φ.D i (aux_sym_10037 z w p.1) ∈ z.A :=
    fun w p i => hmem (i := 3) (by omega) (hds w p i)
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = (g + 1) * G (G^[6] g) := ⟨_, rfl⟩
  have h_step_22993 : g2 ≤ G^[8] g := by
    rw [hg2]; exact (aux_le_lem_5683 hG ((aux_le_lem_9459 hG g 7).trans' (by omega) : g + 1 ≤ G^[7] g) (it 6).le).2
  have h_step_51164 : G^[4] g ≤ g2 := by
    rw [hg2, it 6]
    exact (mono (by omega : 4 ≤ 7)).trans (Nat.le_mul_of_pos_left _ (by omega))
  let aux_sym_9256 : Option {β : K × Fin Φ.n // aux_sym_9536 g2 (finsetDef_443 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → F :=
    fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  let aux_sym_1959 : Option {β : K × Fin Φ.n // aux_sym_9536 g2 (finsetDef_443 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → Unit → F :=
    fun β _ => β.elim 1 fun β => z.val β.1.1
  let cand : FinitePlace F → S' × Fin Φ.n →
      Option {β : K × Fin Φ.n // aux_sym_9536 g2 (finsetDef_443 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} := fun w p =>
    if h : aux_sym_9536 g2 (finsetDef_443 c U ξ T) (auxDef_851 z w (aux_sym_10037 z w p.1.1)) ∧
        Φ.D p.2 (auxDef_851 z w (aux_sym_10037 z w p.1.1)) ≠ 0 then
      some ⟨(auxDef_851 z w (aux_sym_10037 z w p.1.1), p.2), h⟩ else none
  let h_step_1553 : FinitePlace F → Finset _ := fun w => insert none (Finset.univ.image (cand w))
  have h_step_7410 : ∀ w, ∃ β ∈ h_step_1553 w, ∀ β' ∈ h_step_1553 w, w (aux_sym_9256 β') ≤ w (aux_sym_9256 β) := fun w =>
    Finset.exists_max_image (h_step_1553 w) (fun β => w (aux_sym_9256 β)) ⟨none, Finset.mem_insert_self _ _⟩
  choose h_step_18717 h_step_34097 hbmax using h_step_7410
  let μ : FinitePlace F → ℝ := fun w => w (aux_sym_9256 (h_step_18717 w))
  have hμ1 : ∀ w, 1 ≤ μ w := fun w => by
    have := hbmax w none (Finset.mem_insert_self _ _)
    simpa [aux_sym_9256] using this
  have h_step_19909 : ∀ w (p : S' × Fin Φ.n), w (z.val (Φ.D p.2 (aux_sym_10037 z w p.1.1))) ≤ μ w := by
    intro w p
    by_cases hD0 : Φ.D p.2 (aux_sym_10037 z w p.1.1) = 0
    · rw [hD0, aux_sym_290, map_zero]; exact zero_le_one.trans (hμ1 w)
    have h_step_38058 : Φ.D p.2 (auxDef_851 z w (aux_sym_10037 z w p.1.1)) ≠ 0 := by rw [eq_of_derivation_lem_656]; exact hD0
    have aux_sym_2965 : aux_sym_9536 g2 (finsetDef_443 c U ξ T) (auxDef_851 z w (aux_sym_10037 z w p.1.1)) :=
      aux_lem_3156 h_step_51164 (hss w p.1)
    have hc : cand w p = some ⟨(auxDef_851 z w (aux_sym_10037 z w p.1.1), p.2), aux_sym_2965, h_step_38058⟩ := dif_pos ⟨aux_sym_2965, h_step_38058⟩
    have hm : cand w p ∈ h_step_1553 w := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have h := hbmax w _ hm
    rw [hc] at h
    refine le_trans (le_of_eq ?_) h
    show w (z.val (Φ.D p.2 (aux_sym_10037 z w p.1.1))) =
      w (z.val (Φ.D p.2 (auxDef_851 z w (aux_sym_10037 z w p.1.1)) / auxDef_851 z w (aux_sym_10037 z w p.1.1)))
    rw [eq_of_derivation_lem_656, div_eq_mul_inv, aux_lem_585 z (hdm w p.1 p.2) (aux_sym_4595 w p.1).2, aux_sym_63 z (aux_sym_4595 w p.1).1 (aux_sym_4595 w p.1).2,
      map_mul, map_inv₀, aux_eq_lem_1450 z w (hvm w p.1)
        (aux_le_lem_3960 z w (aux_sym_6094 p.1).1 (aux_sym_6094 p.1).2), inv_one, mul_one]
  have hunit : ∀ w, ∀ β ∈ h_step_1553 w, ∀ i, w (aux_sym_1959 β i) = 1 := by
    intro w β hβ i
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · simp [aux_sym_1959]
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hβ
    simp only [cand]
    split_ifs
    · exact aux_eq_lem_1450 z w (hvm w p.1) (aux_le_lem_3960 z w (aux_sym_6094 p.1).1 (aux_sym_6094 p.1).2)
    · simp [aux_sym_1959]
  let aux_sym_2567 : FinitePlace F → Option {β : K × Fin Φ.n // aux_sym_9536 g2 (finsetDef_443 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} :=
    fun w => if w ∈ V then h_step_18717 w else none
  have hframe : aux_sym_5167.V.aux_sym_5267 aux_sym_9256 aux_sym_1959 (fun _ => none) aux_sym_2567 = ∑ w ∈ V, Real.log (μ w) := by
    unfold aux_sym_5167.V.aux_sym_5267
    have h0 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (aux_sym_9256 none)) = 0 := by simp [aux_sym_9256]
    rw [h0, zero_add, finsum_eq_sum_of_support_subset _ (s := V) ?_]
    · refine Finset.sum_congr rfl fun w hw => ?_
      simp only [aux_sym_2567, if_pos hw]
      rw [if_neg, sub_zero]
      push_neg
      exact hunit w (h_step_18717 w) (h_step_34097 w)
    · intro w hw
      by_contra hwV
      have hV' : w ∉ V := fun h => hwV (Finset.mem_coe.2 h)
      apply hw
      simp [aux_sym_2567, hV', aux_sym_9256, aux_sym_1959]
  have h_step_21641 : auxDef_6647 (G g2) (finsetDef_443 c U ξ T) z := fun a ha =>
    hz a (aux_lem_3156 ((hG.1 h_step_22993).trans ((it 8).le.trans (h_step_43750 (by omega)))) ha)
  have h_step_48129 : ∑ w ∈ V, Real.log (μ w) ≤
      ω.numberFieldMvpolyFinrankDef_63 G g2 (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l) := by
    rw [← hframe]
    exact h_step_6363 g2 γ k c r ι ρ hρ ω K o ξ Φ U T (aux_lem_8450 hΦ (le_trans (aux_sym_4341 4) h_step_51164)) F z h_step_21641
      (fun _ => none) aux_sym_2567
  let c' : γ → K := fun j => algebraMap k K (c j)
  have hcs : ∀ j, aux_sym_9536 g (finsetDef_443 c U ξ T) (c' j) := fun j => AuxNs4442.alg_hom_lem_79 hΦ j
  have hden : ∀ q : MvPolynomial γ ℤ, aux_sym_388 (G (G^[6] g)) q → aeval c' q ≠ 0 → z.val (aeval c' q) ≠ 0 := by
    intro q hq aux_sym_2439
    have hQ : AuxNs6360 (G (G^[6] g)) c' (aeval c' q) :=
      ⟨q, 1, hq, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    have hqs : aux_sym_9536 (G (G (G^[6] g))) (finsetDef_443 c U ξ T) (aeval c' q) :=
      (h_step_50180 E _ γ).1 c' (aeval c' q) (fun j => aux_lem_3156 ((aux_sym_4341 7).trans (it 6).ge) (hcs j)) hQ
    rw [it 6, it 7] at hqs
    exact (hz _ (aux_lem_3156 (h_step_43750 (by omega)) hqs)).2 aux_sym_2439
  obtain ⟨ν, h_step_31800, h_step_52292, h_step_35112⟩ := NumberFieldPlaceNs4.place_finrank_le_of_number_field_lem_5 hG h_step_26224 (G (G^[6] g)) c' z
    (fun j => hmem (i := 0) (by omega) (hcs j)) hden
  have h_step_12597 : ∀ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) := by
    intro w hw
    have hR : 0 ≤ Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) :=
      add_nonneg (Real.log_nonneg (h_step_31800 _)) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hμ1 w)))
    rcases isEmpty_or_nonempty ι' with hι | hι
    · rw [Real.iSup_of_isEmpty, Real.log_zero, neg_zero]; exact hR
    obtain ⟨i0, aux_sym_8999⟩ := Finite.exists_max fun i => w (z.val (t i))
    have hsup : (⨆ i, w (z.val (t i))) = w (z.val (t i0)) :=
      le_antisymm (ciSup_le aux_sym_8999) (le_ciSup (f := fun i => w (z.val (t i))) (Finite.bddAbove_range _) i0)
    rw [hsup]
    by_cases h0 : z.val (t i0) = 0
    · rw [h0, map_zero, Real.log_zero, neg_zero]; exact hR
    let aux_sym_9856 : Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n)) → K :=
      Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => t i / t i0) fun p => Φ.D p.2 (aux_sym_10037 z w p.1.1))
    have h_step_53120 : Fintype.card (Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n))) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      have h_step_2337 : G^[4] g + G^[4] g ≤ G^[5] g := (aux_le_lem_5683 hG le_rfl le_rfl).1
      have h_step_35621 : G^[4] g * G^[4] g ≤ G^[5] g := (aux_le_lem_5683 hG le_rfl le_rfl).2
      have aux_sym_10106 : G^[4] g + G^[4] g + G^[4] g * G^[4] g ≤ G^[6] g := (aux_le_lem_5683 hG h_step_2337 h_step_35621).1
      have hp : S'.card * Φ.n ≤ G^[4] g * G^[4] g := Nat.mul_le_mul h_step_13181 (hn.trans (aux_sym_4341 4))
      have := aux_sym_4341 4
      generalize S'.card * Φ.n = P at *
      generalize G^[4] g * G^[4] g = Q at *
      omega
    have h_step_7493 : E.AuxStruct302 (G^[6] g) aux_sym_9856 := by
      refine ⟨h_step_13612.trans (aux_sym_4341 6), h_step_53120, ?_⟩
      rintro (l | i | p)
      · exact aux_lem_3156 (mono (by omega)) (hxs l)
      · exact aux_lem_3156 (mono (by omega)) (hqs i i0)
      · exact aux_lem_3156 (mono (by omega)) (hds w p.1 p.2)
    have h_step_14967 : E.AuxStruct302 (G^[6] g) c' :=
      ⟨h_step_13612.trans (aux_sym_4341 6), hγ.trans (aux_sym_4341 6), fun j => aux_lem_3156 (aux_sym_4341 6) (hcs j)⟩
    have h_step_35653 : ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) → (∀ i, aux_sym_9856 i ∈ O) → (t i0)⁻¹ ∈ O := by
      intro O h_step_29086 h_step_33697
      by_contra hf
      have hk : ∀ a : k, algebraMap k K a ∈ O := fun a => h_step_29086 _ (alg_hom_mem_lem_3 hΦ.1 a)
      have hx : ∀ l, ξ l / ξ b ∈ O := fun l => h_step_33697 (Sum.inl l)
      have aux_sym_9449 : t i0 ≠ 0 := by
        rintro h; apply hf; rw [h, inv_zero]; exact O.zero_mem
      have aux_sym_10642 : O.valuation (t i0) < 1 := by
        have h1 : 1 < O.valuation (t i0)⁻¹ := by
          rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hf
        rwa [Valuation.one_lt_val_iff _ (inv_ne_zero aux_sym_9449), inv_inv] at h1
      have h_step_55849 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1 := by
        intro i
        have hq : O.valuation (t i / t i0) ≤ 1 := (O.valuation_le_one_iff _).2 (h_step_33697 (Sum.inr (Sum.inl i)))
        have he : t i = t i / t i0 * t i0 := by field_simp
        show O.valuation (t i) < 1
        rw [he, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) aux_sym_10642
      obtain ⟨u, i, hu, h_step_11422, h_step_48593, hD⟩ :=
        h_step_33826 g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ b hΛ hb ι' τ hcard h_step_52148 hcodim O hk hx h_step_55849
      have h_step_35209 : u ∈ S' := Finset.mem_filter.2 ⟨hS0 u hu, hu⟩
      have h_step_27721 : Φ.D i (aux_sym_10037 z w u) ∈ O := h_step_33697 (Sum.inr (Sum.inr (⟨u, h_step_35209⟩, i)))
      apply hD
      rcases aux_sym_10250 z w u with h | h <;> rw [h] at h_step_27721
      · exact h_step_27721
      · have hu0 : u ≠ 0 := by rintro rfl; exact hD (by simp)
        have h2 : u ^ 2 * u⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        have he : Φ.D i u = -(u ^ 2) * Φ.D i u⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(Φ.D i u)) * h2
        rw [he]
        exact O.mul_mem _ _ (O.neg_mem _ (O.pow_mem h_step_11422 2)) h_step_27721
    have h_step_19448 : ∀ j, w (z.val (aux_sym_9856 j)) ≤ μ w := by
      rintro (l | i | p)
      · exact (hV w hw l).trans (hμ1 w)
      · show w (z.val (t i / t i0)) ≤ μ w
        refine le_trans ?_ (hμ1 w)
        rw [div_eq_mul_inv, aux_lem_585 z (ht i) (hti i0), aux_sym_63 z (ht i0) (hti i0), map_mul, map_inv₀]
        exact mul_inv_le_one_of_le₀ (aux_sym_8999 i) (apply_nonneg w _)
      · exact h_step_19909 w p
    have h_step_25753 : auxDef_6647 (G (G^[6] g)) E.y z := fun a ha =>
      hz a (aux_lem_3156 ((it 6).le.trans (h_step_43750 (by omega))) ha)
    have hfin := (hP E (G^[6] g) γ _ c' aux_sym_9856 (t i0)⁻¹ h_step_14967 h_step_7493
      (aux_lem_3156 (mono (by omega : 1 ≤ 6)) (h_step_1825 i0)) h_step_35653 F z h_step_25753 w.1 (μ w) (ν w.1)
      (hμ1 w) (h_step_31800 _) h_step_19448 (fun a ha hA => h_step_52292 w.1 a ha hA)).2 (fun x y => w.add_le x y)
    have h_step_30417 : w (z.val (t i0))⁻¹ ≤ ν w.1 * μ w ^ G (G^[6] g) := by
      rw [← aux_sym_63 z (ht i0) (hti i0)]; exact hfin
    have hpos : 0 < w (z.val (t i0)) := w.pos_iff.2 h0
    rw [← Real.log_inv, ← map_inv₀]
    calc Real.log (w (z.val (t i0))⁻¹) ≤ Real.log (ν w.1 * μ w ^ G (G^[6] g)) :=
          Real.log_le_log (by rw [map_inv₀]; positivity) h_step_30417
      _ = _ := by
          rw [Real.log_mul (by linarith [h_step_31800 w.1]) (by have := hμ1 w; positivity), Real.log_pow]
  have hsum : ∑ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      ∑ w ∈ V, Real.log (ν w.1) + (G (G^[6] g) : ℝ) * ∑ w ∈ V, Real.log (μ w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum h_step_12597
  have h_step_31228 : ∑ w ∈ V, Real.log (ν w.1) ≤ (G^[3] (G (G^[6] g) + Fintype.card γ) : ℝ) *
      (finrank ℚ F + ∑ j, logHeight₁ (z.val (c' j))) := by
    have h := h_step_35112 V
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (h_step_31800 _))
    linarith
  have aux_sym_8366 : G (G^[6] g) = G^[7] g := it 6
  have hC : G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G^[11] g := by
    have h : G (G^[6] g) + Fintype.card γ ≤ G^[8] g :=
      (aux_le_lem_5683 hG aux_sym_8366.le (hγ.trans (aux_sym_4341 7))).1
    exact (aux_lem_192 hG 3 h).trans_eq (Function.iterate_add_apply G 3 8 g).symm
  have h_step_45637 : G (G^[6] g) * G g2 + G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G' g := by
    have h_step_13018 : G g2 ≤ G^[9] g := (hG.1 h_step_22993).trans (it 8).le
    have h_step_2909 : G (G^[6] g) ≤ G^[9] g := aux_sym_8366.le.trans (mono (by omega))
    have aux_sym_8200 := (aux_le_lem_5683 hG h_step_2909 h_step_13018).2
    exact (aux_le_lem_5683 hG (aux_sym_8200.trans (mono (by omega))) hC).1.trans (h_step_43750 (by omega))
  have h_step_11831 : G^[3] (G (G^[6] g) + Fintype.card γ) * finrank ℚ F + G (G^[6] g) * G (g2 + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    have h_step_234 : g ≤ g + finrank ℚ F := by omega
    have h_step_45764 : ∀ i, finrank ℚ F ≤ G^[i] (g + finrank ℚ F) := fun i =>
      (aux_le_lem_9459 hG (g + finrank ℚ F) i).trans' (by omega)
    have h_step_41877 := (aux_le_lem_5683 hG (hC.trans (aux_lem_192 hG 11 h_step_234)) (h_step_45764 11)).2
    have hs := (aux_le_lem_5683 hG (h_step_22993.trans (aux_lem_192 hG 8 h_step_234)) (h_step_45764 8)).1
    have h_step_22058 : G (g2 + finrank ℚ F) ≤ G^[10] (g + finrank ℚ F) :=
      (hG.1 hs).trans (Function.iterate_succ_apply' G 9 _).ge
    have h_step_16745 : G (G^[6] g) ≤ G^[10] (g + finrank ℚ F) :=
      aux_sym_8366.le.trans (aux_le_lem_43 hG (by omega) h_step_234)
    have h_step_16038 := (aux_le_lem_5683 hG h_step_16745 h_step_22058).2
    exact (aux_le_lem_5683 hG h_step_41877 (h_step_16038.trans (aux_le_lem_5421 hG _ (by omega)))).1.trans
      (aux_le_lem_10398 aux_sym_5952 (by omega) _)
  have hdisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  unfold AuxNs3590.numberFieldMvpolyFinrankDef_63 at h_step_48129 ⊢
  have hmid := add_le_add h_step_31228 (mul_le_mul_of_nonneg_left h_step_48129 (Nat.cast_nonneg (α := ℝ) (G (G^[6] g))))
  refine le_trans hsum (le_trans hmid (aux_le_lem_1514 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdisc ?_ ?_ ?_ ?_ ?_ ?_))
  · positivity
  · positivity
  · positivity
  · positivity
  · exact logHeight_nonneg _
  · unfold AuxNs3590.aux_sym_2182
    exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  · exact Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  · positivity
  · positivity
  · positivity
  · rw [hg2]; push_cast; nlinarith
  · exact_mod_cast h_step_45637
  · exact_mod_cast h_step_11831

end AuxNs3019.AuxNs3294
