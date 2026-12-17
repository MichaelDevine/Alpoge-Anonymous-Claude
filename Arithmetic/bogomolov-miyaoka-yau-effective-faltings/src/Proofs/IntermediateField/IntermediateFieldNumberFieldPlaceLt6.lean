module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.MvPolynomial.MvpolyPolyRingHom51
public import Proofs.NumberField.NumberFieldPlaceMvpolyEq23
public import Proofs.MvPolynomial.MvpolyAlgHomFinset6
public import Proofs.NumberField.NumberFieldPlaceMvpoly103
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe39
public import Proofs.NumberField.NumberFieldMvpolyLe4
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq12

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs1839
open NumberField Height Module MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

variable {G : ℕ → ℕ}

theorem aux_lt_lem_1121 (hG : aux_sym_8606 G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

theorem aux_sym_582 (hG : aux_sym_8606 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_lt_lem_1121 hG _).le

theorem aux_le_lem_9459 (hG : aux_sym_8606 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; have := aux_lt_lem_1121 hG (G^[i] b); omega

theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact (Monotone.iterate hG.1 i hb).trans (aux_sym_582 hG t _)

theorem aux_le_lem_5683 (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  set X := G^[i] b
  have hsq : (X + 2) ^ 2 ≤ (X + 2) ^ (X + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG' : (X + 2) ^ (X + 2) ≤ G^[i + 1] b := by rw [Function.iterate_succ_apply']; exact hG.2 X
  have hxy : x * y ≤ X * X := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

theorem aux_le_lem_10398 {G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h := aux_sym_5952.2 b
  simp only [Function.iterate_one, aux_sym_1727] at h
  refine le_trans (aux_le_lem_5421 aux_sym_5952.1 ?_ le_rfl) h
  have := aux_le_lem_9459 aux_sym_5952.1 99 b
  omega

theorem aux_lem_19447 {τ R : Type} [CommRing R] (y : τ → R) {m : ℕ} (hm : 1 ≤ m) : aux_sym_9536 m y 0 := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hm, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp only [Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem aux_sym_413 {σ : Type} (m : ℕ) : aux_sym_388 m (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one, Finset.sum_singleton, coeff_zero_one]
  exact Nat.one_le_two_pow


theorem aux_sym_6714 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem aux_lem_24726 {Φ : ω.AuxNs1344 o ξ} {g g' : ℕ} (h : g ≤ g') (hΦ : Φ.AuxNs3915 g c U T) : Φ.AuxNs3915 g' c U T :=
  ⟨hΦ.1, hΦ.2.1.trans h, fun a b l => let ⟨q, hq, hq'⟩ := hΦ.2.2.1 a b l; ⟨q, aux_sym_6714 h hq, hq'⟩,
    hΦ.2.2.2.1, hΦ.2.2.2.2.1, fun j => AuxNs4442.aux_sym_10705 h (hΦ.2.2.2.2.2.1 j),
    fun l => ⟨AuxNs4442.aux_sym_10705 h (hΦ.2.2.2.2.2.2 l).1, fun i => AuxNs4442.aux_sym_10705 h ((hΦ.2.2.2.2.2.2 l).2 i)⟩⟩

theorem aeval_lem_77 {τ R : Type} [CommRing R] [Nontrivial R] (w : τ → R) {m : ℕ} {p : MvPolynomial τ ℤ}
    (hp : aux_sym_388 m p) : AuxNs6360 m w (aeval w p) :=
  ⟨p, 1, hp, aux_sym_413 _, by simp, by simp⟩

end AuxNs1839

open NumberField Height Module MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs1839

theorem aux_lem_5836 : AuxNs1839 := by
  intro G G' aux_sym_5952 hT h_step_55255 h_step_6363 hLP g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ h_step_12015 ι' _ σ e h_step_44511 hcard h_step_34880 hNO F _ _ z
    hz V
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  set y := finsetDef_443 c U ξ T
  have hind : AlgebraicIndependent ℚ y := hΦ.2.2.2.2.1
  have hcg := hΦ.2.1
  have h_step_19443 : Fintype.card (U ⊕ T) ≤ g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := Finset.card_le_univ U
    have h2 := Finset.card_le_univ T
    rw [Fintype.card_fin] at h2
    omega
  have hnle : Φ.n ≤ g := by
    have h := Φ.independent.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  have h_step_48368 : r + 1 ≤ g := by omega
  have h_step_8316 : Fintype.card γ ≤ g := by omega
  have h_step_34892 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => aux_le_lem_10398 aux_sym_5952 hi g
  have aux_sym_6565 : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have h_step_45035 : ∀ m a, m ≤ G' g → aux_sym_9536 m y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun m a hm ha =>
    hz a (AuxNs4442.aux_sym_10705 hm ha)
  obtain ⟨S₀, h_step_7164, h_step_11691⟩ := MvpolyPolyNs7.finset_card_le_lem_75 hG y hind (G g)
    (h_step_19443.trans (by simpa using aux_sym_582 hG 1 g))
  let S : Finset K := S₀.filter fun u => aux_sym_9536 (G g) y u
  have h_step_34360 : ∀ u, aux_sym_9536 (G g) y u → u ∈ S := fun u hu => Finset.mem_filter.2 ⟨h_step_11691 u hu, hu⟩
  have h_step_15706 : S.card ≤ G^[4] g :=
    (Finset.card_filter_le _ _).trans (h_step_7164.trans (le_of_eq (Function.iterate_succ_apply G 3 g).symm))
  let s : Fin (r + 1) → ι' → K := fun b i => aeval (fun l => ξ l / ξ b) (σ i)
  let c' : γ → K := fun j => algebraMap k K (c j)
  let E : AuxNs1828 := AuxNs4442.auxDef_3569 hΦ
  let m₂ : ℕ := G^[6] g
  let g₁ : ℕ := G^[8] g
  let h_step_13892 : Fin (r + 1) → ι' → Fin (r + 1) ⊕ ι' ⊕ (S × Fin Φ.n) → K := fun b i₀ =>
    Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => s b i / s b i₀) fun p => Φ.D p.2 p.1.1 / p.1.1)
  have h_step_55180 : ∀ l, aux_sym_9536 g y (ξ l) := fun l => (hΦ.2.2.2.2.2.2 l).1
  have h_step_206 : ∀ b, ξ b ≠ 0 → ∀ l, aux_sym_9536 (G g) y (ξ l / ξ b) := fun b hb l =>
    AuxNs4442.aux_lem_2721 hT hΦ hb l
  have hss : ∀ b, ξ b ≠ 0 → ∀ i, aux_sym_9536 (G^[2] g) y (s b i) := fun b hb i => by
    simpa using AuxNs4442.aeval_of_mvpoly_lem_77 hT hG hΦ hb (h_step_34880 i)
  have h_step_32240 : AuxNs32.AuxNs2804 G := hT.1.1
  have h_step_32981 : ∀ b, ξ b ≠ 0 → ∀ i, aux_sym_9536 (G^[3] g) y (s b i)⁻¹ := fun b hb i => by
    have h := (h_step_32240 E (G^[2] g) (s b i) (s b i) (hss b hb i) (hss b hb i)).2.2.2.1
    rw [aux_sym_6565] at h; exact h
  have hquot : ∀ b, ξ b ≠ 0 → ∀ i i₀, aux_sym_9536 (G^[4] g) y (s b i / s b i₀) := fun b hb i i₀ => by
    have h := (h_step_32240 E (G^[3] g) (s b i) (s b i₀)⁻¹
      (AuxNs4442.aux_sym_10705 (aux_le_lem_5421 hG (by norm_num) le_rfl) (hss b hb i)) (h_step_32981 b hb i₀)).2.1
    rw [aux_sym_6565] at h
    rw [div_eq_mul_inv]; exact h
  have hc' : ∀ j, aux_sym_9536 g y (c' j) := fun j => AuxNs4442.alg_hom_lem_79 hΦ j
  have h_step_10585 : AuxNs32.derivationDef_3 G := hT.1.2.2.2.2.2.2.2.1
  have h_step_47354 : g ≤ G g := (aux_lt_lem_1121 hG g).le
  have h_step_32482 : ∀ u ∈ S, ∀ i, aux_sym_9536 (G^[3] g) y (Φ.D i u / u) := fun u hu i => by
    have h_step_35209 : aux_sym_9536 (G g) y u := (Finset.mem_filter.1 hu).2
    let D : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ
    have aux_sym_10797 : E.AuxStruct302 (G g) fun j => D (E.y j) := by
      refine ⟨h_step_19443.trans h_step_47354, h_step_19443.trans h_step_47354, ?_⟩
      rintro (j | t)
      · show aux_sym_9536 (G g) y (Φ.D i (algebraMap k K (c j)))
        rw [Derivation.map_algebraMap]
        exact aux_lem_19447 y ((Nat.zero_le g).trans_lt (aux_lt_lem_1121 hG g))
      · exact AuxNs4442.aux_sym_10705 h_step_47354 ((hΦ.2.2.2.2.2.2 t).2 i)
    have hD : aux_sym_9536 (G (G g)) y (Φ.D i u) := h_step_10585 E (G g) D u aux_sym_10797 h_step_35209
    have hinv : aux_sym_9536 (G (G g)) y u⁻¹ := (h_step_32240 E (G g) u u h_step_35209 h_step_35209).2.2.2.1
    have h := (h_step_32240 E (G (G g)) _ _ hD hinv).2.1
    rw [div_eq_mul_inv]; exact h
  have hm₂ : ∀ i ≤ 6, G^[i] g ≤ m₂ := fun i hi => aux_le_lem_5421 hG hi le_rfl
  have h_step_600 : E.AuxStruct302 m₂ c' :=
    ⟨h_step_19443.trans (hm₂ 0 (by norm_num)), h_step_8316.trans (hm₂ 0 (by norm_num)),
      fun j => AuxNs4442.aux_sym_10705 (hm₂ 0 (by norm_num)) (hc' j)⟩
  have h_step_44381 : ∀ b, ξ b ≠ 0 → ∀ i₀, E.AuxStruct302 m₂ (h_step_13892 b i₀) := by
    intro b hb i₀
    refine ⟨h_step_19443.trans (hm₂ 0 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have h5 : ∀ x ≤ G^[4] g, x ≤ G^[5] g := fun x hx => hx.trans (aux_le_lem_5421 hG (by norm_num) le_rfl)
      have h_step_28395 : g ≤ G^[4] g := aux_sym_582 hG 4 g
      have hSn : S.card * Φ.n ≤ G^[5] g := (aux_le_lem_5683 hG h_step_15706 (hnle.trans h_step_28395)).2
      have h2 : r + 1 + Fintype.card ι' ≤ G^[5] g := (aux_le_lem_5683 hG (h_step_48368.trans h_step_28395) (hcard.trans h_step_28395)).1
      have aux_sym_10106 : r + 1 + Fintype.card ι' + S.card * Φ.n ≤ G^[6] g := (aux_le_lem_5683 hG h2 hSn).1
      omega
    · rintro (l | i | p)
      · exact AuxNs4442.aux_sym_10705 (hm₂ 1 (by norm_num)) (h_step_206 b hb l)
      · exact AuxNs4442.aux_sym_10705 (hm₂ 4 (by norm_num)) (hquot b hb i i₀)
      · exact AuxNs4442.aux_sym_10705 (hm₂ 3 (by norm_num)) (h_step_32482 p.1.1 p.1.2 p.2)
  have hgen : ∀ a : k, algebraMap k K a ∈ gen c' := by
    intro a
    have ha : a ∈ gen c := by rw [hΦ.1]; exact IntermediateField.mem_top
    have h := (IntermediateField.mem_map (gen c) (f := (algebraMap k K).toRatAlgHom)).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
    exact h
  have hint : ∀ b (hb : ξ b ≠ 0) i₀, s b i₀ ≠ 0 → ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) →
      (∀ q, h_step_13892 b i₀ q ∈ O) → (s b i₀)⁻¹ ∈ O := by
    intro b hb i₀ hs O h_step_29086 h_step_33697
    by_contra hf
    have hk : ∀ a, algebraMap k K a ∈ O := fun a => h_step_29086 _ (hgen a)
    have h_step_16278 : s b i₀ ∈ O := by
      rcases O.mem_or_inv_mem (s b i₀)⁻¹ with h | h
      · exact absurd h hf
      · simpa using h
    have hlt : O.valuation (s b i₀) < 1 := by
      rcases ((O.valuation_le_one_iff _).2 h_step_16278).lt_or_eq with h | h
      · exact h
      · exfalso; apply hf
        rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have h_step_47778 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1 := fun i => by
      have hq : O.valuation (s b i / s b i₀) ≤ 1 := (O.valuation_le_one_iff _).2 (h_step_33697 (Sum.inr (Sum.inl i)))
      have he : aeval (fun l => ξ l / ξ b) (σ i) = (s b i / s b i₀) * s b i₀ := by rw [div_mul_cancel₀ _ hs]
      rw [he, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hlt
    obtain ⟨u, i, hu, hnot⟩ := hLP g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ h_step_12015 ι' σ h_step_34880 hNO O b hk hb
      (fun l => h_step_33697 (Sum.inl l)) h_step_47778
    exact hnot (h_step_33697 (Sum.inr (Sum.inr (⟨u, h_step_34360 u hu⟩, i))))
  have h_step_26224 : numberFieldSumDef_3 G := hT.2.2.2.2.2.1
  obtain ⟨ν, h_step_31800, hν, h_step_35112⟩ := NumberFieldPlaceNs4.place_finrank_le_of_number_field_lem_5 hG h_step_26224 (G m₂) c' z
    (fun j => (h_step_45035 g _ (by simpa using h_step_34892 0 (by norm_num)) (hc' j)).1)
    (fun bp aux_sym_6233 aux_sym_8036 => (h_step_45035 _ _ (show G (G (G^[6] g)) ≤ G' g by rw [aux_sym_6565, aux_sym_6565]; exact h_step_34892 8 (by norm_num))
      ((hT.1.2.1 E (G m₂) γ).1 c' (aeval c' bp) (fun l => AuxNs4442.aux_sym_10705
        ((hm₂ 0 (by norm_num)).trans (aux_lt_lem_1121 hG _).le) (hc' l))
        (aeval_lem_77 c' aux_sym_6233))).2 aux_sym_8036)
  let B : Type := Option {β : K × Fin Φ.n // aux_sym_9536 g₁ y β.1 ∧ Φ.D β.2 β.1 ≠ 0}
  let h_step_27093 : B → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  have h_step_46044 : ∀ v : AbsoluteValue F ℝ, ∃ β : B, 1 ≤ v (h_step_27093 β) ∧
      ∀ u ∈ S, ∀ i, v (z.val (Φ.D i u / u)) ≤ v (h_step_27093 β) := by
    intro v
    let aux_sym_8188 : Finset (K × Fin Φ.n) := (S ×ˢ Finset.univ).filter fun p => Φ.D p.2 p.1 ≠ 0
    have h_step_7877 : ∀ u ∈ S, ∀ i, Φ.D i u ≠ 0 → (u, i) ∈ aux_sym_8188 := fun u hu i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, Finset.mem_univ _⟩, hi⟩
    have aux_sym_6647 : ∀ u i, Φ.D i u = 0 → v (z.val (Φ.D i u / u)) = 0 := fun u i h => by
      rw [h, zero_div, AuxNs6103.AuxNs377.aux_sym_290, map_zero]
    by_cases hP : ∃ p ∈ aux_sym_8188, 1 ≤ v (z.val (Φ.D p.2 p.1 / p.1))
    · obtain ⟨p, hp, hp1⟩ := hP
      obtain ⟨q, hq, h_step_43181⟩ := Finset.exists_max_image aux_sym_8188 (fun p => v (z.val (Φ.D p.2 p.1 / p.1))) ⟨p, hp⟩
      have h_step_32101 := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
      refine ⟨some ⟨q, AuxNs4442.aux_sym_10705 (aux_sym_582 hG 7 (G g)) (Finset.mem_filter.1 h_step_32101).2,
        (Finset.mem_filter.1 hq).2⟩, (hp1.trans (h_step_43181 p hp)), fun u hu i => ?_⟩
      by_cases h_step_44711 : Φ.D i u = 0
      · rw [aux_sym_6647 u i h_step_44711]; exact (zero_le_one.trans hp1).trans (h_step_43181 p hp)
      · exact h_step_43181 (u, i) (h_step_7877 u hu i h_step_44711)
    · push_neg at hP
      refine ⟨none, by simp [h_step_27093], fun u hu i => ?_⟩
      have h1 : v (h_step_27093 none) = 1 := by simp [h_step_27093]
      rw [h1]
      by_cases h_step_44711 : Φ.D i u = 0
      · rw [aux_sym_6647 u i h_step_44711]; exact zero_le_one
      · exact (hP (u, i) (h_step_7877 u hu i h_step_44711)).le
  choose pick h_step_2365 h_step_52750 using h_step_46044
  have h_step_2030 : ∀ v : AbsoluteValue F ℝ,
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (G m₂) + Real.log (ν v) + G m₂ * Real.log (v (h_step_27093 (pick v))) ∧
      (IsNonarchimedean v → Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (ν v) + G m₂ * Real.log (v (h_step_27093 (pick v)))) := by
    intro v
    set μ := v (h_step_27093 (pick v)) with h_step_19596
    have hμ1 : 1 ≤ μ := h_step_2365 v
    have h_step_2720 : (1 : ℝ) ≤ G m₂ := by exact_mod_cast (Nat.zero_le m₂).trans_lt (aux_lt_lem_1121 hG m₂)
    have h_step_11020 : 0 ≤ Real.log μ := Real.log_nonneg hμ1
    have h_step_43566 : 0 ≤ Real.log (ν v) := Real.log_nonneg (h_step_31800 v)
    have h_step_46111 : 0 ≤ Real.log (G m₂) := Real.log_nonneg h_step_2720
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have aux_sym_3753 : z.val (ξ o) = 1 := by rw [Φ.aux_sym_9201.2.1]; exact AuxNs6103.AuxNs377.aux_lem_319 z
    have aux_sym_989 : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [aux_sym_3753, h, map_zero, map_one] at this
      linarith
    have h_step_29888 : ξ b ≠ 0 := fun h => aux_sym_989 (by rw [h]; exact AuxNs6103.AuxNs377.aux_sym_290 z)
    have hg' : g ≤ G' g := by simpa using h_step_34892 0 (by norm_num)
    have h_step_53789 : ξ b ∈ z.A := (h_step_45035 g _ hg' (h_step_55180 b)).1
    have hsA : ∀ i, s b i ∈ z.A := fun i => (h_step_45035 _ _ (h_step_34892 2 (by norm_num)) (hss b h_step_29888 i)).1
    have h_step_43725 : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
      le_antisymm (ciSup_le fun l => hbmax l (Finset.mem_univ _)) (le_ciSup (f := fun l => v (z.val (ξ l))) (Finite.bddAbove_range _) b)
    have aux_sym_1515 : ∀ i, v (z.val (aeval ξ (σ i))) = v (z.val (s b i)) * v (z.val (ξ b)) ^ e := fun i => by
      rw [AuxNs6053.aeval_eq_of_mvpoly_lem_200 σ (h_step_44511 i) h_step_29888]
      show v (z.val (s b i * ξ b ^ e)) = _
      rw [AuxNs6103.AuxNs377.aux_lem_585 z (hsA i) (pow_mem h_step_53789 e), AuxNs6103.AuxNs377.aux_lem_531 z h_step_53789, map_mul, map_pow]
    have h_step_52482 : 0 < v (z.val (ξ b)) ^ e := pow_pos (v.pos aux_sym_989) e
    have h_step_12338 : Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) =
        Real.log (⨆ i, v (z.val (s b i)))⁻¹ := by
      rw [h_step_43725, show (⨆ i, v (z.val (aeval ξ (σ i)))) = (⨆ i, v (z.val (s b i))) * v (z.val (ξ b)) ^ e by
        rw [Real.iSup_mul_of_nonneg h_step_52482.le]; exact iSup_congr aux_sym_1515]
      rw [div_mul_cancel_right₀ h_step_52482.ne']
    rw [h_step_12338]
    by_cases aux_sym_8036 : ∃ i, z.val (s b i) ≠ 0
    swap
    · push_neg at aux_sym_8036
      have h0 : (⨆ i, v (z.val (s b i))) = 0 := by
        simp only [aux_sym_8036, map_zero]; exact Real.iSup_const_zero
      rw [h0, inv_zero, Real.log_zero]
      constructor
      · positivity
      · intro _; positivity
    obtain ⟨i₁, hi₁⟩ := aux_sym_8036
    haveI : Nonempty ι' := ⟨i₁⟩
    obtain ⟨i₀, -, h_step_40060⟩ := Finset.exists_max_image Finset.univ (fun i => v (z.val (s b i))) Finset.univ_nonempty
    have hs0 : z.val (s b i₀) ≠ 0 := fun h => by
      have := h_step_40060 i₁ (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hi₁ (v.eq_zero.1 (le_antisymm this (v.nonneg _)))
    have hsK : s b i₀ ≠ 0 := fun h => hs0 (by rw [h]; exact AuxNs6103.AuxNs377.aux_sym_290 z)
    have h_step_26927 : (⨆ i, v (z.val (s b i))) = v (z.val (s b i₀)) :=
      le_antisymm (ciSup_le fun i => h_step_40060 i (Finset.mem_univ _)) (le_ciSup (f := fun i => v (z.val (s b i))) (Finite.bddAbove_range _) i₀)
    have hfA : (s b i₀)⁻¹ ∈ z.A := (h_step_45035 _ _ (h_step_34892 3 (by norm_num)) (h_step_32981 b h_step_29888 i₀)).1
    have h_step_5558 : z.val (s b i₀)⁻¹ = (z.val (s b i₀))⁻¹ := (AuxNs6103.AuxNs377.aux_sym_63 z (hsA i₀) hfA hsK).1
    have hylt : ∀ q, v (z.val (h_step_13892 b i₀ q)) ≤ μ := by
      rintro (l | i | p)
      · refine le_trans ?_ hμ1
        have h_step_22731 : ξ l / ξ b ∈ z.A := (h_step_45035 _ _ (h_step_34892 1 (by norm_num)) (by simpa using h_step_206 b h_step_29888 l)).1
        have h := AuxNs6103.AuxNs377.aux_lem_585 z h_step_22731 h_step_53789
        rw [div_mul_cancel₀ _ h_step_29888] at h
        have hl := hbmax l (Finset.mem_univ _)
        show v (z.val (ξ l / ξ b)) ≤ 1
        rw [h, map_mul] at hl
        nlinarith [v.pos aux_sym_989, v.nonneg (z.val (ξ l / ξ b))]
      · refine le_trans ?_ hμ1
        show v (z.val (s b i / s b i₀)) ≤ 1
        rw [div_eq_mul_inv, AuxNs6103.AuxNs377.aux_lem_585 z (hsA i) hfA, h_step_5558, map_mul, map_inv₀]
        rw [mul_inv_le_iff₀ (v.pos hs0), one_mul]
        exact h_step_40060 i (Finset.mem_univ _)
      · exact h_step_52750 v p.1.1 p.1.2 p.2
    have h_step_48837 : auxDef_6647 (G m₂) E.y z := fun a ha => hz a (AuxNs4442.aux_sym_10705 (by
      rw [← Function.iterate_succ_apply' G 6 g]; exact h_step_34892 7 (by norm_num)) ha)
    have h_step_15016 := h_step_55255 E m₂ γ _ c' (h_step_13892 b i₀) (s b i₀)⁻¹ h_step_600 (h_step_44381 b h_step_29888 i₀)
      (AuxNs4442.aux_sym_10705 (aux_le_lem_5421 hG (by norm_num) le_rfl) (h_step_32981 b h_step_29888 i₀))
      (hint b h_step_29888 i₀ hsK) F z h_step_48837 v μ (ν v) hμ1 (h_step_31800 v) hylt (fun a ha h_step_43564 => hν v a ha h_step_43564)
    have h_step_34814 : 0 < v (z.val (s b i₀)⁻¹) := by rw [h_step_5558]; exact v.pos (inv_ne_zero hs0)
    have hinv : Real.log (⨆ i, v (z.val (s b i)))⁻¹ = Real.log (v (z.val (s b i₀)⁻¹)) := by
      rw [h_step_26927, h_step_5558, map_inv₀]
    rw [hinv]
    have h_step_40290 : 0 < μ ^ G m₂ := pow_pos (by linarith) _
    constructor
    · calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (G m₂ * ν v * μ ^ G m₂) := Real.log_le_log h_step_34814 h_step_15016.1
        _ = _ := by
          rw [Real.log_mul (ne_of_gt (mul_pos (by linarith) (by linarith [h_step_31800 v]))) h_step_40290.ne',
            Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith [h_step_31800 v])), Real.log_pow]
    · intro hna
      calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (ν v * μ ^ G m₂) := Real.log_le_log h_step_34814 (h_step_15016.2 hna)
        _ = _ := by rw [Real.log_mul (ne_of_gt (by linarith [h_step_31800 v])) h_step_40290.ne', Real.log_pow]
  have hΦ₁ : Φ.AuxNs3915 g₁ c U T := aux_lem_24726 (aux_sym_582 hG 8 g) hΦ
  have h_step_34352 : auxDef_6647 (G g₁) y z := fun a ha => hz a (AuxNs4442.aux_sym_10705 (by
    rw [← Function.iterate_succ_apply' G 8 g]; exact h_step_34892 9 (by norm_num)) ha)
  let a : InfinitePlace F → B := fun v => pick v.1
  let b' : FinitePlace F → B := fun w => if w ∈ V then pick w.1 else none
  have hframe := h_step_6363 g₁ γ k c r ι ρ hρ ω K o ξ Φ U T hΦ₁ F z h_step_34352 a b'
  have h_step_33950 : ∑ v : InfinitePlace F, v.mult * Real.log (v.1 (h_step_27093 (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (h_step_27093 (pick w.1))) - ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      aux_sym_5267 (B := B) h_step_27093 (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b' := by
    have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
      Real.log_natCast_nonneg _
    unfold aux_sym_5267
    rw [finsum_eq_sum_of_support_subset _ (s := V) (fun w hw => by
      by_contra hV
      apply hw
      have h1 : w (1 : F) = 1 := AbsoluteValue.map_one w.1
      have hV' : w ∉ V := fun h => hV (Finset.mem_coe.2 h)
      simp [b', hV', h_step_27093, h1])]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    refine add_le_add (le_of_eq rfl) (Finset.sum_le_sum fun w hw => ?_)
    simp only [b', if_pos hw]
    have h_step_22482 : Real.log (w.1 (h_step_27093 (pick w.1))) = Real.log (w (h_step_27093 (pick w.1))) := rfl
    split_ifs
    · exact le_rfl
    · linarith [hN w]
  have h_step_29258 : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w x y => FinitePlace.add_le w x y
  have h_step_39682 : sumDef_4 e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (h_step_27093 (pick v.1)))) +
      ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (h_step_27093 (pick w.1)))) := by
    unfold sumDef_4
    exact add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_2030 v.1).1 (by positivity))
      (Finset.sum_le_sum fun w _ => (h_step_2030 w.1).2 (h_step_29258 w))
  have h_step_5457 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (h_step_27093 (pick v.1)))) =
      (∑ v : InfinitePlace F, (v.mult : ℝ)) * Real.log (G m₂) + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
        G m₂ * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (h_step_27093 (pick v.1))) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (h_step_27093 (pick w.1)))) =
      ∑ w ∈ V, Real.log (ν w.1) + G m₂ * ∑ w ∈ V, Real.log (w.1 (h_step_27093 (pick w.1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hν' := h_step_35112 V
  have h_step_3871 : ∑ j, logHeight₁ (z.val (c' j)) = ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) := rfl
  have hgd : g ≤ g + finrank ℚ F := Nat.le_add_right _ _
  have n1 : G m₂ ≤ G' g := by rw [aux_sym_6565]; exact h_step_34892 7 (by norm_num)
  have h_step_15763 : G m₂ = G^[7] g := aux_sym_6565 6
  have h_step_45199 : G^[3] (G m₂ + Fintype.card γ) ≤ G^[11] g := by
    have h_step_21241 : G m₂ + Fintype.card γ ≤ G^[8] g :=
      (aux_le_lem_5683 hG h_step_15763.le (h_step_8316.trans (aux_sym_582 hG 7 g))).1
    have := Monotone.iterate hG.1 3 h_step_21241
    rwa [← Function.iterate_add_apply] at this
  have aux_sym_6544 : G m₂ * (g + 1) ≤ g₁ + 1 := by
    have := (aux_le_lem_5683 hG h_step_15763.le ((aux_lt_lem_1121 hG g).trans_le (aux_le_lem_5421 hG (i := 1) (by norm_num) le_rfl))).2
    exact this.trans (Nat.le_succ _)
  have aux_sym_1186 : G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) ≤ G' g := by
    have h_step_36631 : G g₁ = G^[9] g := aux_sym_6565 8
    have hp : G m₂ * G g₁ ≤ G^[10] g :=
      (aux_le_lem_5683 hG (h_step_15763.le.trans (aux_le_lem_5421 hG (by norm_num) le_rfl)) h_step_36631.le).2
    have := (aux_le_lem_5683 hG (hp.trans (aux_le_lem_5421 hG (by norm_num) le_rfl)) h_step_45199).1
    exact this.trans (h_step_34892 12 (by norm_num))
  have aux_sym_9071 : finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    set b := g + finrank ℚ F
    have up : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun h hij =>
      h.trans (aux_le_lem_5421 hG hij le_rfl)
    have gb : ∀ i, G^[i] g ≤ G^[i] b := fun i => aux_le_lem_5421 hG le_rfl hgd
    have hdb : ∀ i, finrank ℚ F ≤ G^[i] b := fun i => (Nat.le_add_left _ _).trans (aux_sym_582 hG i b)
    have h_step_40784 : G m₂ ≤ G^[7] b := h_step_15763.le.trans (gb 7)
    have x1 : finrank ℚ F * G m₂ ≤ G^[8] b := (aux_le_lem_5683 hG (hdb 7) h_step_40784).2
    have aux_sym_9368 : G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F ≤ G^[12] b :=
      (aux_le_lem_5683 hG (h_step_45199.trans (gb 11)) (hdb 11)).2
    have hs : g₁ + finrank ℚ F ≤ G^[9] b := (aux_le_lem_5683 hG (gb 8) (hdb 8)).1
    have h_step_46964 : G (g₁ + finrank ℚ F) ≤ G^[10] b := by
      exact (hG.1 hs).trans_eq (Function.iterate_succ_apply' G 9 b).symm
    have aux_sym_9616 : G m₂ * G (g₁ + finrank ℚ F) ≤ G^[11] b := (aux_le_lem_5683 hG (up h_step_40784 (by norm_num)) h_step_46964).2
    have h_step_22049 := (aux_le_lem_5683 hG (up x1 (by norm_num)) aux_sym_9368).1
    have h_step_45385 := (aux_le_lem_5683 hG h_step_22049 (up aux_sym_9616 (by norm_num))).1
    exact h_step_45385.trans (aux_le_lem_10398 aux_sym_5952 (by norm_num) b)
  unfold AuxNs3590.numberFieldMvpolyFinrankDef_63 at hframe ⊢
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := AuxNs3590.log_le_lem_414 F
  have h_step_34179 : 0 ≤ logHeight fun l => z.val (ξ l) := logHeight_nonneg _
  have h_step_24791 : 0 ≤ ω.aux_sym_2182 fun l => z.val (ξ l) := AuxNs3590.le_of_number_field_lem_72 ω _
  have h_step_30118 : 0 ≤ ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) :=
    Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_step_44478 : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have h_step_18201 : (0 : ℝ) ≤ G m₂ := Nat.cast_nonneg _
  have h_step_19885 : Real.log (G m₂) ≤ G m₂ := (Real.log_le_sub_one_of_pos (by
    exact_mod_cast (Nat.zero_le m₂).trans_lt (aux_lt_lem_1121 hG m₂))).trans (by linarith)
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have aux_sym_9176 : (0 : ℝ) ≤ (G^[3] (G m₂ + Fintype.card γ) : ℕ) := Nat.cast_nonneg _
  have h_step_2533 := h_step_33950.trans hframe
  have r1 : (finrank ℚ F : ℝ) * Real.log (G m₂) ≤ finrank ℚ F * G m₂ * (1 + Real.log |(discr F : ℝ)|) := by
    exact (mul_le_mul_of_nonneg_left h_step_19885 aux_sym_6653).trans (le_mul_of_one_le_right (mul_nonneg aux_sym_6653 h_step_18201) hL)
  have r2 : (G m₂ : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (h_step_27093 (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (h_step_27093 (pick w.1)))) ≤ G m₂ * ((1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) +
      G g₁ * ((ω.aux_sym_2182 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) +
      G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
      ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :=
    mul_le_mul_of_nonneg_left (by linarith) h_step_18201
  have aux_sym_1252 : ((finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_9071) (by linarith)
  have aux_sym_8663 : (G m₂ : ℝ) * (1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) ≤ 1 / ((g : ℝ) + 1) * (logHeight fun l => z.val (ξ l)) := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_34179
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast aux_sym_6544
  have aux_sym_1726 : ((G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * ((ω.aux_sym_2182 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ G' g * ((ω.aux_sym_2182 fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_1186) (by linarith)
  have aux_sym_9842 : (G m₂ : ℝ) * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ G' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_le_mul_of_nonneg_right (by exact_mod_cast n1) h_step_44478
  have aux_sym_6830 : ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F ≤
      ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
    exact le_mul_of_one_le_right (mul_nonneg aux_sym_9176 aux_sym_6653) hL
  have aux_sym_10713 : (0 : ℝ) ≤ ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * (ω.aux_sym_2182 fun l => z.val (ξ l)) := mul_nonneg aux_sym_9176 h_step_24791
  push_cast at aux_sym_1252 aux_sym_1726
  rw [h_step_3871] at hν'
  rw [hA, hB, h_step_5457] at h_step_39682
  linarith [h_step_39682, hν', r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726, aux_sym_9842, aux_sym_6830, aux_sym_10713]

end AuxNs3019.AuxNs3294
