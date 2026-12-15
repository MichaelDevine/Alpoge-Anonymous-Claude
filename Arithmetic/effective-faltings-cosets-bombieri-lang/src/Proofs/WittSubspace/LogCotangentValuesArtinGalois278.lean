module
public import Proofs.CoreArithmetic.LogCotangentPolynomialRingsLt
public import Proofs.CombinatoricsGraph.CombinatoricsGraphCountNCountProdEq2
public import Proofs.WittSubspace.WittSubspaceValuesNsValuesMatrixLinearEq
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace WittSubspaceValuesNs6
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

section ConvexMeasureNs2232
variable {τ R : Type} [CommRing R] {y : τ → R}

theorem artin_galois_prop_lem_278 {x : R} {a b : ℕ} (h : a ≤ b) (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem matrix_linear_le_lem_1434 {s : ℕ} (hs : 1 ≤ s) : AlgOfSize s y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]; exact hs
  · rw [support_X]; simpa using Nat.one_le_two_pow

end ConvexMeasureNs2232

section Values
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := dif_pos h

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]; exact map_zero z.φ

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by rw [polynomial_rings_eq_lem_4206 z (one_mem _)]; exact map_one z.φ

theorem artin_galois_mem_lem_22 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, polynomial_rings_eq_lem_4206 z (add_mem ha hb), ← map_add]; rfl

theorem artin_galois_mem_lem_24 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, polynomial_rings_eq_lem_4206 z (mul_mem ha hb), ← map_mul]; rfl

theorem abs_ne_zero_lem {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [inv_zero, artin_galois_eq_zero_lem_6, inv_zero]
  · have h : z.val a * z.val a⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z ha ha', mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]
    exact (inv_eq_of_mul_eq_one_right h).symm

end Values

theorem witt_subspace_eq_of_fin_place_lem_18 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {x : F} (hx : w x < 1) :
    w (1 + x) = 1 := by
  apply le_antisymm
  · exact (w.add_le 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  · by_contra h
    push_neg at h
    have h' := w.add_le (1 + x) (-x)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h'
    exact absurd h' (not_le.2 (max_lt h hx))

section IsArtinGaloisLePred26
variable {K F : Type} [Field K] [Field F] [NumberField F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) (w : FinitePlace F)

open Classical in
def IsWittSubspaceLePred190 (u : K) : K := if w (z.val u) ≤ 1 then u else u⁻¹

open Classical in
def wittSubspaceDef_84 (v : K) : K := if w (z.val v) = 1 then v else 1 + v

theorem witt_subspace_lt_lem_176 (u : K) : IsWittSubspaceLePred190 z w u = u ∨ IsWittSubspaceLePred190 z w u = u⁻¹ := by
  unfold IsWittSubspaceLePred190; split_ifs <;> simp

theorem witt_subspace_le_lem_1066 (v : K) : wittSubspaceDef_84 z w v = v ∨ wittSubspaceDef_84 z w v = 1 + v := by
  unfold wittSubspaceDef_84; split_ifs <;> simp

theorem witt_subspace_le_lem_486 {u : K} (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A) : w (z.val (IsWittSubspaceLePred190 z w u)) ≤ 1 := by
  unfold IsWittSubspaceLePred190
  split_ifs with h
  · exact h
  · rw [abs_ne_zero_lem z hu hu', map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 h).le

theorem witt_subspace_eq_lem_276 {v : K} (core_arithmetic_eq_lem_15176 : v ∈ z.A) (h : w (z.val v) ≤ 1) : w (z.val (wittSubspaceDef_84 z w v)) = 1 := by
  unfold wittSubspaceDef_84
  split_ifs with h1
  · exact h1
  · rw [artin_galois_mem_lem_22 z (one_mem _) core_arithmetic_eq_lem_15176, tensor_liouville_eq_zero_lem_2]; exact witt_subspace_eq_of_fin_place_lem_18 w (lt_of_le_of_ne h h1)

theorem witt_subspace_eq_lem_2936 {k : Type} [Field k] [Algebra k K] (D : Derivation k K K) (v : K) :
    D (wittSubspaceDef_84 z w v) = D v := by
  unfold wittSubspaceDef_84; split_ifs <;> simp

end IsArtinGaloisLePred26

section Data
variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.SchemesCurvesNs168 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem witt_subspace_eq_lem_918 (hΦ : Φ.PolynomialRingsNs1340 g c U T) {g' : ℕ} (h : g ≤ g') : Φ.PolynomialRingsNs1340 g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => artin_galois_prop_lem_278 h (core_arithmetic_eq_lem_23628 j),
    fun l => ⟨artin_galois_prop_lem_278 h (h7 l).1, fun i => artin_galois_prop_lem_278 h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, hq'⟩ := h3 a b l
  exact ⟨q, ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hq'⟩

theorem inj_le_lem_42 (hΦ : Φ.PolynomialRingsNs1340 g c U T) : Φ.n ≤ ω.g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra coeff_ne_zero_of_val_lem
    have h1 := ha i i
    have h2 := ha i j
    rw [← hij, if_neg coeff_ne_zero_of_val_lem] at h2
    rw [h2, if_pos rfl] at h1
    exact zero_ne_one h1
  simpa using Fintype.card_le_of_injective a hinj

theorem card_le_lem_232 (hΦ : Φ.PolynomialRingsNs1340 g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU := U.card_le_univ
  have hT := T.card_le_univ
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at *
  omega

theorem witt_subspace_mem_lem_20 (hc : gen c = ⊤) (a : k) :
    algebraMap k K a ∈ gen (fun j => algebraMap k K (c j)) := by
  have h : algebraMap k K a ∈ (gen c).map (algebraMap k K).toRatAlgHom :=
    (IntermediateField.mem_map _).2 ⟨a, by rw [hc]; trivial, rfl⟩
  rw [gen, IntermediateField.adjoin_map, ← Set.range_comp] at h
  exact h

end Data

end WittSubspaceValuesNs6

open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

open WittSubspaceValuesNs6 in
theorem witt_subspace_eq_lem_1782 : WittSubspaceValuesNs6 := by
  intro G G' matrix_eq_zero_lem_168 hT hP h_le_hyp_1704 h_le_hyp_9500 g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hΛ hb ι' _ τ hcard h_mem_hyp_4058 hcodim
    F _ _ z hz V hV
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  let E : ArtinGaloisNs758 := CoreArithmeticNs2600.polynomialRingsDef_336 hΦ
  have h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G := hT.1.1
  have h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  have h_step_hyp_12012 : PolynomialRingsNs10.IsArtinGaloisEqPred4 G := hT.1.2.2.2.2.2.2.2.1
  have h_eq_hyp_4530 : IsSumLePred28 G := hT.2.2.2.2.2.1
  have h_eq_hyp_2388 := card_le_lem_232 hΦ
  have hg1 : 1 ≤ g := by have := hΦ.2.1; omega
  have hγ : Fintype.card γ ≤ g := by have := hΦ.2.1; omega
  have hn : Φ.n ≤ g := by have := hΦ.2.1; have := inj_le_lem_42 hΦ; omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have it : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have h_step_hyp_49416 : ∀ {i}, i ≤ 12 → G^[i] g ≤ G' g := fun hi => abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by omega) g
  have ideal_le_lem_56 : ∀ i, g ≤ G^[i] g := fun i => (artin_galois_le_lem_3310 hG g i).trans' (by omega)
  have mono : ∀ {i j}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => combinatorics_graph_le_lem_1586 hG g h
  have hinv : ∀ {s : ℕ} {a : K}, AlgOfSize s (polynomialRingsDef_1208 c U ξ T) a → AlgOfSize (G s) (polynomialRingsDef_1208 c U ξ T) a⁻¹ :=
    fun ha => (h_mem_hyp_2498 E _ _ _ ha ha).2.2.2.1
  have hmul : ∀ {s : ℕ} {a a' : K}, AlgOfSize s (polynomialRingsDef_1208 c U ξ T) a → AlgOfSize s (polynomialRingsDef_1208 c U ξ T) a' →
      AlgOfSize (G s) (polynomialRingsDef_1208 c U ξ T) (a * a') := fun ha ha' => (h_mem_hyp_2498 E _ _ _ ha ha').2.1
  have matrix_linear_le_lem_250 : ∀ {s : ℕ} {a a' : K}, AlgOfSize s (polynomialRingsDef_1208 c U ξ T) a → AlgOfSize s (polynomialRingsDef_1208 c U ξ T) a' →
      AlgOfSize (G s) (polynomialRingsDef_1208 c U ξ T) (a + a') := fun ha ha' => (h_mem_hyp_2498 E _ _ _ ha ha').1
  have matrix_linear_le_lem_796 : ∀ {s : ℕ}, 1 ≤ s → AlgOfSize (G s) (polynomialRingsDef_1208 c U ξ T) 1 := fun hs => by
    have := (h_mem_hyp_2498 E _ _ _ (matrix_linear_le_lem_1434 hs) (matrix_linear_le_lem_1434 hs)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at this
    exact this
  have hderiv : ∀ {s : ℕ}, g ≤ s → ∀ (i : Fin Φ.n) {v : K}, AlgOfSize s (polynomialRingsDef_1208 c U ξ T) v →
      AlgOfSize (G s) (polynomialRingsDef_1208 c U ξ T) (Φ.D i v) := by
    intro s hs i v core_arithmetic_eq_lem_15176
    refine h_step_hyp_12012 E s ((Φ.D i).restrictScalars ℚ) v ⟨h_eq_hyp_2388.trans hs, h_eq_hyp_2388.trans hs, ?_⟩ core_arithmetic_eq_lem_15176
    rintro (⟨j, hj⟩ | ⟨l, hl⟩)
    · show AlgOfSize s (polynomialRingsDef_1208 c U ξ T) (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]; exact matrix_linear_le_lem_1434 (hg1.trans hs)
    · show AlgOfSize s (polynomialRingsDef_1208 c U ξ T) (Φ.D i (ξ l))
      exact artin_galois_prop_lem_278 hs ((hΦ.2.2.2.2.2.2 l).2 i)
  have hmem : ∀ {i : ℕ} {a : K}, i ≤ 12 → AlgOfSize (G^[i] g) (polynomialRingsDef_1208 c U ξ T) a → a ∈ z.A :=
    fun hi ha => (hz _ (artin_galois_prop_lem_278 (h_step_hyp_49416 hi) ha)).1
  let t : ι' → K := fun i => aeval (fun l => ξ l / ξ b) (τ i)
  have hxs : ∀ l, AlgOfSize (G^[2] g) (polynomialRingsDef_1208 c U ξ T) (ξ l / ξ b) := by
    intro l
    rw [div_eq_mul_inv, ← it 1]
    exact hmul (artin_galois_prop_lem_278 (ideal_le_lem_56 1) (hΦ.2.2.2.2.2.2 l).1) (hinv (hΦ.2.2.2.2.2.2 b).1)
  have primeSpectrumIdealPrimeDef : ∀ i, AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (t i) := h_mem_hyp_4058
  have h_step_hyp_2110 : ∀ i, AlgOfSize (G g) (polynomialRingsDef_1208 c U ξ T) (t i)⁻¹ := fun i => hinv (primeSpectrumIdealPrimeDef i)
  have hqs : ∀ i i0, AlgOfSize (G^[2] g) (polynomialRingsDef_1208 c U ξ T) (t i / t i0) := fun i i0 => by
    rw [div_eq_mul_inv]; exact hmul (artin_galois_prop_lem_278 (ideal_le_lem_56 1) (primeSpectrumIdealPrimeDef i)) (h_step_hyp_2110 i0)
  have ht : ∀ i, t i ∈ z.A := fun i => hmem (i := 0) (by omega) (primeSpectrumIdealPrimeDef i)
  have hti : ∀ i, (t i)⁻¹ ∈ z.A := fun i => hmem (i := 1) (by omega) (h_step_hyp_2110 i)
  obtain ⟨S0, h_step_hyp_392, hS0⟩ := CombinatoricsGraphCountNs.card_le_lem_942 hG (polynomialRingsDef_1208 c U ξ T) hΦ.2.2.2.2.1 (G g)
    (h_eq_hyp_2388.trans (polynomial_rings_lt_lem_234 hG g).le)
  let S' := S0.filter fun u => AlgOfSize (G g) (polynomialRingsDef_1208 c U ξ T) u
  have h_card_lt_hyp_2 : S'.card ≤ G^[4] g := (Finset.card_filter_le _ _).trans h_step_hyp_392
  have hus : ∀ p : S', AlgOfSize (G g) (polynomialRingsDef_1208 c U ξ T) p.1 := fun p => (Finset.mem_filter.1 p.2).2
  have hps : ∀ w (p : S'), AlgOfSize (G^[2] g) (polynomialRingsDef_1208 c U ξ T) (IsWittSubspaceLePred190 z w p.1) := fun w p => by
    rcases witt_subspace_lt_lem_176 z w p.1 with h | h <;> rw [h]
    · exact artin_galois_prop_lem_278 (mono (by omega : 1 ≤ 2)) (hus p)
    · exact hinv (hus p)
  have hss : ∀ w (p : S'), AlgOfSize (G^[4] g) (polynomialRingsDef_1208 c U ξ T) (wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1)) :=
    fun w p => by
    rcases witt_subspace_le_lem_1066 z w (IsWittSubspaceLePred190 z w p.1) with h | h <;> rw [h]
    · exact artin_galois_prop_lem_278 (mono (by omega : 2 ≤ 4)) (hps w p)
    · rw [← it 3]
      refine matrix_linear_le_lem_250 ?_ (artin_galois_prop_lem_278 (mono (by omega : 2 ≤ 3)) (hps w p))
      rw [← it 2]; exact matrix_linear_le_lem_796 (le_trans hg1 (ideal_le_lem_56 2))
  have hds : ∀ w (p : S') (i : Fin Φ.n), AlgOfSize (G^[3] g) (polynomialRingsDef_1208 c U ξ T) (Φ.D i (IsWittSubspaceLePred190 z w p.1)) :=
    fun w p i => by rw [← it 2]; exact hderiv (ideal_le_lem_56 2) i (hps w p)
  have matrix_linear_eq_lem_7668 : ∀ p : S', p.1 ∈ z.A ∧ p.1⁻¹ ∈ z.A := fun p =>
    ⟨hmem (i := 1) (by omega) (hus p), hmem (i := 2) (by omega) (by rw [← it 1]; exact hinv (hus p))⟩
  have hvm : ∀ w (p : S'), IsWittSubspaceLePred190 z w p.1 ∈ z.A := fun w p => hmem (i := 2) (by omega) (hps w p)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ w (p : S'), wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1) ∈ z.A ∧
      (wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1))⁻¹ ∈ z.A := fun w p =>
    ⟨hmem (i := 4) (by omega) (hss w p), hmem (i := 5) (by omega) (by rw [← it 4]; exact hinv (hss w p))⟩
  have hdm : ∀ w (p : S') (i : Fin Φ.n), Φ.D i (IsWittSubspaceLePred190 z w p.1) ∈ z.A :=
    fun w p i => hmem (i := 3) (by omega) (hds w p i)
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = (g + 1) * G (G^[6] g) := ⟨_, rfl⟩
  have h_le_hyp_6398 : g2 ≤ G^[8] g := by
    rw [hg2]; exact (abelian_heights_le_lem_614 hG ((artin_galois_le_lem_3310 hG g 7).trans' (by omega) : g + 1 ≤ G^[7] g) (it 6).le).2
  have h_step_hyp_57808 : G^[4] g ≤ g2 := by
    rw [hg2, it 6]
    exact (mono (by omega : 4 ≤ 7)).trans (Nat.le_mul_of_pos_left _ (by omega))
  let detDef_26 : Option {β : K × Fin Φ.n // AlgOfSize g2 (polynomialRingsDef_1208 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → F :=
    fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  let core_arithmetic_eq_lem_4108 : Option {β : K × Fin Φ.n // AlgOfSize g2 (polynomialRingsDef_1208 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → Unit → F :=
    fun β _ => β.elim 1 fun β => z.val β.1.1
  let cand : FinitePlace F → S' × Fin Φ.n →
      Option {β : K × Fin Φ.n // AlgOfSize g2 (polynomialRingsDef_1208 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} := fun w p =>
    if h : AlgOfSize g2 (polynomialRingsDef_1208 c U ξ T) (wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1.1)) ∧
        Φ.D p.2 (wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1.1)) ≠ 0 then
      some ⟨(wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1.1), p.2), h⟩ else none
  let h_fin_place_finite_hyp_2 : FinitePlace F → Finset _ := fun w => insert none (Finset.univ.image (cand w))
  have h_exists_hyp_80 : ∀ w, ∃ β ∈ h_fin_place_finite_hyp_2 w, ∀ β' ∈ h_fin_place_finite_hyp_2 w, w (detDef_26 β') ≤ w (detDef_26 β) := fun w =>
    Finset.exists_max_image (h_fin_place_finite_hyp_2 w) (fun β => w (detDef_26 β)) ⟨none, Finset.mem_insert_self _ _⟩
  choose h_step_hyp_21158 h_step_hyp_38616 hbmax using h_exists_hyp_80
  let μ : FinitePlace F → ℝ := fun w => w (detDef_26 (h_step_hyp_21158 w))
  have hμ1 : ∀ w, 1 ≤ μ w := fun w => by
    have := hbmax w none (Finset.mem_insert_self _ _)
    simpa [detDef_26] using this
  have h_step_hyp_22524 : ∀ w (p : S' × Fin Φ.n), w (z.val (Φ.D p.2 (IsWittSubspaceLePred190 z w p.1.1))) ≤ μ w := by
    intro w p
    by_cases hD0 : Φ.D p.2 (IsWittSubspaceLePred190 z w p.1.1) = 0
    · rw [hD0, artin_galois_eq_zero_lem_6, map_zero]; exact zero_le_one.trans (hμ1 w)
    have h_step_hyp_43102 : Φ.D p.2 (wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1.1)) ≠ 0 := by rw [witt_subspace_eq_lem_2936]; exact hD0
    have log_height_finrank_log_le_lem_8 : AlgOfSize g2 (polynomialRingsDef_1208 c U ξ T) (wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1.1)) :=
      artin_galois_prop_lem_278 h_step_hyp_57808 (hss w p.1)
    have hc : cand w p = some ⟨(wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1.1), p.2), log_height_finrank_log_le_lem_8, h_step_hyp_43102⟩ := dif_pos ⟨log_height_finrank_log_le_lem_8, h_step_hyp_43102⟩
    have hm : cand w p ∈ h_fin_place_finite_hyp_2 w := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have h := hbmax w _ hm
    rw [hc] at h
    refine le_trans (le_of_eq ?_) h
    show w (z.val (Φ.D p.2 (IsWittSubspaceLePred190 z w p.1.1))) =
      w (z.val (Φ.D p.2 (wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1.1)) / wittSubspaceDef_84 z w (IsWittSubspaceLePred190 z w p.1.1)))
    rw [witt_subspace_eq_lem_2936, div_eq_mul_inv, artin_galois_mem_lem_24 z (hdm w p.1 p.2) (polynomial_rings_eq_of_mvpoly_poly_lem_560 w p.1).2, abs_ne_zero_lem z (polynomial_rings_eq_of_mvpoly_poly_lem_560 w p.1).1 (polynomial_rings_eq_of_mvpoly_poly_lem_560 w p.1).2,
      map_mul, map_inv₀, witt_subspace_eq_lem_276 z w (hvm w p.1)
        (witt_subspace_le_lem_486 z w (matrix_linear_eq_lem_7668 p.1).1 (matrix_linear_eq_lem_7668 p.1).2), inv_one, mul_one]
  have hunit : ∀ w, ∀ β ∈ h_fin_place_finite_hyp_2 w, ∀ i, w (core_arithmetic_eq_lem_4108 β i) = 1 := by
    intro w β hβ i
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · simp [core_arithmetic_eq_lem_4108]
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hβ
    simp only [cand]
    split_ifs
    · exact witt_subspace_eq_lem_276 z w (hvm w p.1) (witt_subspace_le_lem_486 z w (matrix_linear_eq_lem_7668 p.1).1 (matrix_linear_eq_lem_7668 p.1).2)
    · simp [core_arithmetic_eq_lem_4108]
  let logFinPlaceDef : FinitePlace F → Option {β : K × Fin Φ.n // AlgOfSize g2 (polynomialRingsDef_1208 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} :=
    fun w => if w ∈ V then h_step_hyp_21158 w else none
  have hframe : Arithmetic2.V.infPlaceFinPlaceDef_4 detDef_26 core_arithmetic_eq_lem_4108 (fun _ => none) logFinPlaceDef = ∑ w ∈ V, Real.log (μ w) := by
    unfold Arithmetic2.V.infPlaceFinPlaceDef_4
    have h0 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (detDef_26 none)) = 0 := by simp [detDef_26]
    rw [h0, zero_add, finsum_eq_sum_of_support_subset _ (s := V) ?_]
    · refine Finset.sum_congr rfl fun w hw => ?_
      simp only [logFinPlaceDef, if_pos hw]
      rw [if_neg, sub_zero]
      push_neg
      exact hunit w (h_step_hyp_21158 w) (h_step_hyp_38616 w)
    · intro w hw
      by_contra hwV
      have hV' : w ∉ V := fun h => hwV (Finset.mem_coe.2 h)
      apply hw
      simp [logFinPlaceDef, hV', detDef_26, core_arithmetic_eq_lem_4108]
  have h_step_hyp_24426 : IsTendstoExistsPred6 (G g2) (polynomialRingsDef_1208 c U ξ T) z := fun a ha =>
    hz a (artin_galois_prop_lem_278 ((hG.1 h_le_hyp_6398).trans ((it 8).le.trans (h_step_hyp_49416 (by omega)))) ha)
  have h_step_hyp_54352 : ∑ w ∈ V, Real.log (μ w) ≤
      ω.mvpolyPolyDef_786 G g2 (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l) := by
    rw [← hframe]
    exact h_le_hyp_1704 g2 γ k c r ι ρ hρ ω K o ξ Φ U T (witt_subspace_eq_lem_918 hΦ (le_trans (ideal_le_lem_56 4) h_step_hyp_57808)) F z h_step_hyp_24426
      (fun _ => none) logFinPlaceDef
  let c' : γ → K := fun j => algebraMap k K (c j)
  have hcs : ∀ j, AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (c' j) := fun j => CoreArithmeticNs2600.polynomial_rings_prop_lem_688 hΦ j
  have hden : ∀ q : MvPolynomial γ ℤ, Bounded2 (G (G^[6] g)) q → aeval c' q ≠ 0 → z.val (aeval c' q) ≠ 0 := by
    intro q hq polynomial_rings_eq_lem_1442
    have hQ : QuotOfSize (G (G^[6] g)) c' (aeval c' q) :=
      ⟨q, 1, hq, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    have hqs : AlgOfSize (G (G (G^[6] g))) (polynomialRingsDef_1208 c U ξ T) (aeval c' q) :=
      (h_step_hyp_56674 E _ γ).1 c' (aeval c' q) (fun j => artin_galois_prop_lem_278 ((ideal_le_lem_56 7).trans (it 6).ge) (hcs j)) hQ
    rw [it 6, it 7] at hqs
    exact (hz _ (artin_galois_prop_lem_278 (h_step_hyp_49416 (by omega)) hqs)).2 polynomial_rings_eq_lem_1442
  obtain ⟨ν, h_le_hyp_8874, h_step_hyp_59094, h_step_hyp_39762⟩ := WittSubspaceValuesNs.inf_place_log_le_of_mvpoly_poly_lem hG h_eq_hyp_4530 (G (G^[6] g)) c' z
    (fun j => hmem (i := 0) (by omega) (hcs j)) hden
  have h_step_hyp_14294 : ∀ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) := by
    intro w hw
    have hR : 0 ≤ Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) :=
      add_nonneg (Real.log_nonneg (h_le_hyp_8874 _)) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hμ1 w)))
    rcases isEmpty_or_nonempty ι' with hι | hι
    · rw [Real.iSup_of_isEmpty, Real.log_zero, neg_zero]; exact hR
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := Finite.exists_max fun i => w (z.val (t i))
    have hsup : (⨆ i, w (z.val (t i))) = w (z.val (t i0)) :=
      le_antisymm (ciSup_le matrix_linear_eq_zero_lem_1390) (le_ciSup (f := fun i => w (z.val (t i))) (Finite.bddAbove_range _) i0)
    rw [hsup]
    by_cases h0 : z.val (t i0) = 0
    · rw [h0, map_zero, Real.log_zero, neg_zero]; exact hR
    let coreArithmeticDef_2608 : Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n)) → K :=
      Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => t i / t i0) fun p => Φ.D p.2 (IsWittSubspaceLePred190 z w p.1.1))
    have h_card_hyp_176 : Fintype.card (Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n))) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      have h_step_hyp_2706 : G^[4] g + G^[4] g ≤ G^[5] g := (abelian_heights_le_lem_614 hG le_rfl le_rfl).1
      have h_step_hyp_40356 : G^[4] g * G^[4] g ≤ G^[5] g := (abelian_heights_le_lem_614 hG le_rfl le_rfl).2
      have core_arithmetic_eq_lem_23628 : G^[4] g + G^[4] g + G^[4] g * G^[4] g ≤ G^[6] g := (abelian_heights_le_lem_614 hG h_step_hyp_2706 h_step_hyp_40356).1
      have hp : S'.card * Φ.n ≤ G^[4] g * G^[4] g := Nat.mul_le_mul h_card_lt_hyp_2 (hn.trans (ideal_le_lem_56 4))
      have := ideal_le_lem_56 4
      generalize S'.card * Φ.n = P at *
      generalize G^[4] g * G^[4] g = Q at *
      omega
    have h_step_hyp_8502 : E.ConvexMeasureNs1988 (G^[6] g) coreArithmeticDef_2608 := by
      refine ⟨h_eq_hyp_2388.trans (ideal_le_lem_56 6), h_card_hyp_176, ?_⟩
      rintro (l | i | p)
      · exact artin_galois_prop_lem_278 (mono (by omega)) (hxs l)
      · exact artin_galois_prop_lem_278 (mono (by omega)) (hqs i i0)
      · exact artin_galois_prop_lem_278 (mono (by omega)) (hds w p.1 p.2)
    have h_step_hyp_16982 : E.ConvexMeasureNs1988 (G^[6] g) c' :=
      ⟨h_eq_hyp_2388.trans (ideal_le_lem_56 6), hγ.trans (ideal_le_lem_56 6), fun j => artin_galois_prop_lem_278 (ideal_le_lem_56 6) (hcs j)⟩
    have h_eq_hyp_6194 : ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) → (∀ i, coreArithmeticDef_2608 i ∈ O) → (t i0)⁻¹ ∈ O := by
      intro O h_mem_hyp_2236 h_mem_hyp_2612
      by_contra hf
      have hk : ∀ a : k, algebraMap k K a ∈ O := fun a => h_mem_hyp_2236 _ (witt_subspace_mem_lem_20 hΦ.1 a)
      have hx : ∀ l, ξ l / ξ b ∈ O := fun l => h_mem_hyp_2612 (Sum.inl l)
      have matrix_linear_exists_lem_1318 : t i0 ≠ 0 := by
        rintro h; apply hf; rw [h, inv_zero]; exact O.zero_mem
      have abs_sum_le_lem_246 : O.valuation (t i0) < 1 := by
        have h1 : 1 < O.valuation (t i0)⁻¹ := by
          rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hf
        rwa [Valuation.one_lt_val_iff _ (inv_ne_zero matrix_linear_exists_lem_1318), inv_inv] at h1
      have h_step_hyp_63080 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1 := by
        intro i
        have hq : O.valuation (t i / t i0) ≤ 1 := (O.valuation_le_one_iff _).2 (h_mem_hyp_2612 (Sum.inr (Sum.inl i)))
        have he : t i = t i / t i0 * t i0 := by field_simp
        show O.valuation (t i) < 1
        rw [he, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) abs_sum_le_lem_246
      obtain ⟨u, i, hu, h_mem_hyp_922, h_mem_hyp_3784, hD⟩ :=
        h_le_hyp_9500 g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ b hΛ hb ι' τ hcard h_mem_hyp_4058 hcodim O hk hx h_step_hyp_63080
      have h_step_hyp_39884 : u ∈ S' := Finset.mem_filter.2 ⟨hS0 u hu, hu⟩
      have h_mem_hyp_2138 : Φ.D i (IsWittSubspaceLePred190 z w u) ∈ O := h_mem_hyp_2612 (Sum.inr (Sum.inr (⟨u, h_step_hyp_39884⟩, i)))
      apply hD
      rcases witt_subspace_lt_lem_176 z w u with h | h <;> rw [h] at h_mem_hyp_2138
      · exact h_mem_hyp_2138
      · have hu0 : u ≠ 0 := by rintro rfl; exact hD (by simp)
        have h2 : u ^ 2 * u⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        have he : Φ.D i u = -(u ^ 2) * Φ.D i u⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(Φ.D i u)) * h2
        rw [he]
        exact O.mul_mem _ _ (O.neg_mem _ (O.pow_mem h_mem_hyp_922 2)) h_mem_hyp_2138
    have h_step_hyp_22000 : ∀ j, w (z.val (coreArithmeticDef_2608 j)) ≤ μ w := by
      rintro (l | i | p)
      · exact (hV w hw l).trans (hμ1 w)
      · show w (z.val (t i / t i0)) ≤ μ w
        refine le_trans ?_ (hμ1 w)
        rw [div_eq_mul_inv, artin_galois_mem_lem_24 z (ht i) (hti i0), abs_ne_zero_lem z (ht i0) (hti i0), map_mul, map_inv₀]
        exact mul_inv_le_one_of_le₀ (matrix_linear_eq_zero_lem_1390 i) (apply_nonneg w _)
      · exact h_step_hyp_22524 w p
    have h_step_hyp_29138 : IsTendstoExistsPred6 (G (G^[6] g)) E.y z := fun a ha =>
      hz a (artin_galois_prop_lem_278 ((it 6).le.trans (h_step_hyp_49416 (by omega))) ha)
    have hfin := (hP E (G^[6] g) γ _ c' coreArithmeticDef_2608 (t i0)⁻¹ h_step_hyp_16982 h_step_hyp_8502
      (artin_galois_prop_lem_278 (mono (by omega : 1 ≤ 6)) (h_step_hyp_2110 i0)) h_eq_hyp_6194 F z h_step_hyp_29138 w.1 (μ w) (ν w.1)
      (hμ1 w) (h_le_hyp_8874 _) h_step_hyp_22000 (fun a ha hA => h_step_hyp_59094 w.1 a ha hA)).2 (fun x y => w.add_le x y)
    have h_prod_hyp_16 : w (z.val (t i0))⁻¹ ≤ ν w.1 * μ w ^ G (G^[6] g) := by
      rw [← abs_ne_zero_lem z (ht i0) (hti i0)]; exact hfin
    have hpos : 0 < w (z.val (t i0)) := w.pos_iff.2 h0
    rw [← Real.log_inv, ← map_inv₀]
    calc Real.log (w (z.val (t i0))⁻¹) ≤ Real.log (ν w.1 * μ w ^ G (G^[6] g)) :=
          Real.log_le_log (by rw [map_inv₀]; positivity) h_prod_hyp_16
      _ = _ := by
          rw [Real.log_mul (by linarith [h_le_hyp_8874 w.1]) (by have := hμ1 w; positivity), Real.log_pow]
  have hsum : ∑ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      ∑ w ∈ V, Real.log (ν w.1) + (G (G^[6] g) : ℝ) * ∑ w ∈ V, Real.log (μ w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum h_step_hyp_14294
  have h_log_sum_mem_hyp_14 : ∑ w ∈ V, Real.log (ν w.1) ≤ (G^[3] (G (G^[6] g) + Fintype.card γ) : ℝ) *
      (finrank ℚ F + ∑ j, logHeight₁ (z.val (c' j))) := by
    have h := h_step_hyp_39762 V
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (h_le_hyp_8874 _))
    linarith
  have val_fld_5110 : G (G^[6] g) = G^[7] g := it 6
  have hC : G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G^[11] g := by
    have h : G (G^[6] g) + Fintype.card γ ≤ G^[8] g :=
      (abelian_heights_le_lem_614 hG val_fld_5110.le (hγ.trans (ideal_le_lem_56 7))).1
    exact (mono_eq_lem hG 3 h).trans_eq (Function.iterate_add_apply G 3 8 g).symm
  have h_step_hyp_51532 : G (G^[6] g) * G g2 + G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G' g := by
    have h_le_hyp_3580 : G g2 ≤ G^[9] g := (hG.1 h_le_hyp_6398).trans (it 8).le
    have h_step_hyp_3350 : G (G^[6] g) ≤ G^[9] g := val_fld_5110.le.trans (mono (by omega))
    have mvpoly_poly_tot_deg_le_lem_206 := (abelian_heights_le_lem_614 hG h_step_hyp_3350 h_le_hyp_3580).2
    exact (abelian_heights_le_lem_614 hG (mvpoly_poly_tot_deg_le_lem_206.trans (mono (by omega))) hC).1.trans (h_step_hyp_49416 (by omega))
  have h_step_hyp_13424 : G^[3] (G (G^[6] g) + Fintype.card γ) * finrank ℚ F + G (G^[6] g) * G (g2 + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    have h_mem_hyp_16 : g ≤ g + finrank ℚ F := by omega
    have h_le_hyp_12744 : ∀ i, finrank ℚ F ≤ G^[i] (g + finrank ℚ F) := fun i =>
      (artin_galois_le_lem_3310 hG (g + finrank ℚ F) i).trans' (by omega)
    have h_eq_hyp_7304 := (abelian_heights_le_lem_614 hG (hC.trans (mono_eq_lem hG 11 h_mem_hyp_16)) (h_le_hyp_12744 11)).2
    have hs := (abelian_heights_le_lem_614 hG (h_le_hyp_6398.trans (mono_eq_lem hG 8 h_mem_hyp_16)) (h_le_hyp_12744 8)).1
    have h_le_hyp_6126 : G (g2 + finrank ℚ F) ≤ G^[10] (g + finrank ℚ F) :=
      (hG.1 hs).trans (Function.iterate_succ_apply' G 9 _).ge
    have h_le_hyp_4618 : G (G^[6] g) ≤ G^[10] (g + finrank ℚ F) :=
      val_fld_5110.le.trans (abs_le_of_mono_lem hG (by omega) h_mem_hyp_16)
    have h_le_hyp_4398 := (abelian_heights_le_lem_614 hG h_le_hyp_4618 h_le_hyp_6126).2
    exact (abelian_heights_le_lem_614 hG h_eq_hyp_7304 (h_le_hyp_4398.trans (combinatorics_graph_le_lem_1586 hG _ (by omega)))).1.trans
      (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by omega) _)
  have hdisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  unfold PolynomialRingsNs1216.mvpolyPolyDef_786 at h_step_hyp_54352 ⊢
  have hmid := add_le_add h_log_sum_mem_hyp_14 (mul_le_mul_of_nonneg_left h_step_hyp_54352 (Nat.cast_nonneg (α := ℝ) (G (G^[6] g))))
  refine le_trans hsum (le_trans hmid (convex_measure_le_lem_604 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdisc ?_ ?_ ?_ ?_ ?_ ?_))
  · positivity
  · positivity
  · positivity
  · positivity
  · exact logHeight_nonneg _
  · unfold PolynomialRingsNs1216.IsPrimeSpectrumIdealNormIdealExistsPred14
    exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  · exact Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  · positivity
  · positivity
  · positivity
  · rw [hg2]; push_cast; nlinarith
  · exact_mod_cast h_step_hyp_51532
  · exact_mod_cast h_step_hyp_13424

end Corollaries.LogCotangent
