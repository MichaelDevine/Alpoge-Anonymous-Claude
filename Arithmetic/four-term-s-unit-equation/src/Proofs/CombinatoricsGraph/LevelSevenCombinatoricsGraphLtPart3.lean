import Proofs.CoreArithmetic.CoreArithmeticNs862CoreArithmeticExists
import Proofs.CoreArithmetic.LevelSevenCoreArithmeticLt

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F}
  {u : Fin 4 → F}

theorem combinatorics_graph_lt_lem_392 (hu : ∀ i, u i ≠ 0) (σ : Equiv.Perm (Fin 4)) (h : polynomial_rings_eq_lem_2 D w (u ∘ σ) < tensor_liouville_eq_lem D w u) : IsCombinatoricsGraphExistsPred20 D w u := by
  rw [polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326, max_lt_iff] at h
  have p : ∀ a b, (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2 →
      pp D w u a b < tensor_liouville_eq_lem D w u := by
    rintro a b ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h.1, (core_arithmetic_eq_lem_15674 w hu _ _).trans_lt h.1, h.2, (core_arithmetic_eq_lem_15674 w hu _ _).trans_lt h.2]
  obtain ⟨i, c⟩ := (by decide : ∀ σ : Equiv.Perm (Fin 4), ∃ i : Fin 3, ∀ a b,
    a = Equiv.swap 1 i.succ 0 ∧ b = Equiv.swap 1 i.succ 1 ∨ a = Equiv.swap 1 i.succ 2 ∧ b = Equiv.swap 1 i.succ 3 →
      (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2) σ
  exact ⟨i, by
    rw [coreArithmeticDef_2112, polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326]; exact max_lt (p _ _ (c _ _ (.inl ⟨rfl, rfl⟩))) (p _ _ (c _ _ (.inr ⟨rfl, rfl⟩)))⟩

theorem combinatorics_graph_lt_lem_180 (s : CoreArithmeticOneNs D u) (convexMeasureDef_642 : w (u 0) < norm_le_lem w u) (l1 : w (u 1) < norm_le_lem w u) : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u := by
  obtain ⟨-, -, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := (combinatorics_graph_lt_lem_792 s (w.map_add_lt convexMeasureDef_642 l1)).resolve_left fun c => convexMeasureDef_642.ne c.1
  have v2 := s.ne 2; have v3 := s.ne 3
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := s.core_arithmetic_eq_zero_lem_1008
  obtain ⟨i, j, n, -, e, n0⟩ := core_arithmetic_exists_lem_948 s w
  have key : ∀ (c x y f : F) k, w x ≤ w y → c * y ^ 7 = f * linearRecurrenceDef D u k 3 3 → w f < 1 → w (c * x ^ 7) < tensor_liouville_eq_lem D w u :=
    fun c x y f k h1 h2 h3 => calc
      _ ≤ w (c * y ^ 7) := by simp only [map_mul, map_pow]; gcongr
      _ ≤ w f * tensor_liouville_eq_lem D w u := by rw [h2, map_mul, ← core_arithmetic_eq_lem_14130 wittMvpolyPolyDef_84]; exact mul_le_mul_right (core_arithmetic_le_lem_5818 _ _ _ _) _
      _ < _ := mul_lt_of_lt_one_left (zero_lt_iff.2 (by rw [e]; simpa using n0)) h3
  have matrix_linear_le_lem_2338 : ∀ {a b : F}, w a < norm_le_lem w u → w b = norm_le_lem w u → w (a / b) < 1 := fun h c => by
    rwa [map_div₀, c, div_lt_one₀ (zero_le'.trans_lt h)]
  have core_arithmetic_eq_lem_5898 : ∀ {a : F}, w a < norm_le_lem w u → w ((a / u 2) ^ 6) < 1 := fun h => by
    rw [map_pow]; exact pow_lt_one₀ zero_le' (matrix_linear_le_lem_2338 h core_arithmetic_eq_lem_20322) (by norm_num)
  rw [polynomial_rings_eq_lem_2, core_arithmetic_eq_lem_14130 wittMvpolyPolyDef_84, core_arithmetic_eq_lem_14130 wittMvpolyPolyDef_84, linearRecurrenceDef, linearRecurrenceDef, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, matrix_linear_le_lem_2040,
    show artinGaloisDef_26 D (u 2 / u 3) = -(u 0 * artinGaloisDef_26 D (u 0 / u 3) / u 2 + u 1 * artinGaloisDef_26 D (u 1 / u 3) / u 2) by
      rw [← add_div, ← neg_div, eq_div_iff v2]; linear_combination polynomial_rings_le_lem_1078]
  refine max_lt ((le_max_iff.1 (w.map_sub _ _)).elim (fun h => key _ _ _ _ 0 h ?_ (matrix_linear_le_lem_2338 l1 wittMvpolyPolyDef_84))
    fun h => key _ _ _ _ 1 h ?_ (matrix_linear_le_lem_2338 convexMeasureDef_642 wittMvpolyPolyDef_84)) ((le_max_iff.1 ((w.map_neg _).trans_le (w.map_add _ _))).elim
      (fun h => key _ _ _ _ 0 h ?_ (core_arithmetic_eq_lem_5898 convexMeasureDef_642)) fun h => key _ _ _ _ 1 h ?_ (core_arithmetic_eq_lem_5898 l1)) <;>
    unfold linearRecurrenceDef <;> generalize artinGaloisDef_26 D _ = x <;> field_simp

theorem combinatorics_graph_le_lem_2072 (ap : ConvexMeasureNs14 2 w δ) (polynomial_rings_not_lem_24 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ}
    (h2 : w (artinGaloisDef_26 D g) ≤ L) (h3 : w (artinGaloisDef_26 D h) ≤ L) : w (combinatoricsGraphDef_306 D δ (-g) (-h) - combinatoricsGraphDef_306 D δ g h) ≤ L := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : ∀ g, g ≠ 0 → w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := fun g hg => by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [polynomial_rings_not_lem_24, hg])), map_mul]; simpa using this
  rw [show combinatoricsGraphDef_306 D δ (-g) (-h) - combinatoricsGraphDef_306 D δ g h = (δ h + δ (-h)) / (2 * h) * artinGaloisDef_26 D g - (δ g + δ (-g)) / (2 * g) * artinGaloisDef_26 D h by
    simp only [combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_neg]; field_simp; ring]
  refine w.map_sub_le ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' (r h hh)).trans h2, (mul_le_of_le_one_left' (r g hg)).trans h3]

theorem combinatorics_graph_eq_lem_1736 (fr : CombinatoricsGraphStruct30 w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ} (h2 : w (artinGaloisDef_26 D g) ≤ L)
    (h3 : w (artinGaloisDef_26 D h) ≤ L) (lt : L < w (combinatoricsGraphDef_306 D δ g h)) : w (sum_eq_lem_32 D δ q g h) = w (combinatoricsGraphDef_306 D δ g h) ^ 2 := by
  have b : ∀ a x, a ≠ 0 → w x ≤ L → w (q a / a ^ 2 * x ^ 2) ≤ L ^ 2 := fun a x ha hx => by
    rw [map_mul, map_pow w x]
    refine (mul_le_of_le_one_left' ?_).trans (pow_le_pow_left₀ zero_le' hx 2)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  rw [← map_pow, sum_eq_lem_32, add_assoc, add_assoc]
  refine w.map_add_eq_of_lt_left (lt_of_le_of_lt (w.map_add_le (b _ _ hg h3) (w.map_add_le (b _ _ hh h2) ?_)) ?_)
  · rw [map_mul, sq]; exact mul_le_mul' h2 h3
  · rw [map_pow]; exact pow_lt_pow_left₀ lt zero_le' two_ne_zero

theorem peel {a b : F} {Y : Γ} (h : w a ≤ Y) (h' : w (a - b) ≤ Y) : w b ≤ Y := by
  simpa using w.map_sub_le h h'

theorem combinatorics_graph_eq_lem_5504 [CharZero K] (s : CoreArithmeticOneNs D u) (h2 : w 2 < 1) (ap : ConvexMeasureNs14 2 w δ)
    (fr : CombinatoricsGraphStruct30 w δ q) (nz : ¬ IsCombinatoricsGraphExistsPred20 D w u) (un : ∀ i, w (u i) = norm_le_lem w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E → nu_2 w (u ∘ σ) E ≤ w 2 ^ 49 * PolynomialRingsNs1248 D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = PolynomialRingsNs1248 D w δ u ∧ (∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ w t) ∧ ∀ σ : Equiv.Perm (Fin 4),
      (w (artinGaloisDef_26 D (u (σ 0) / u (σ 1))) = w t ∨ w (artinGaloisDef_26 D (u (σ 2) / u (σ 3))) = w t) ∧
      w (complexAnalyticDef_2 D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧ size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ≤ w t ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  have polynomial_rings_not_lem_24 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have MatrixLinearNs996 : norm_le_lem w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have abelianHeightsDef_526 := fun i j => div_ne_zero (s.ne i) (s.ne j)
  have P : w (∏ i, u i) = norm_le_lem w u ^ 4 := by simp [un]
  have p : ∀ i j, pp D w u i j = w (artinGaloisDef_26 D (u i / u j)) ^ 7 := fun i j => by
    rw [pp, map_mul, map_mul, un, un, map_pow, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero _ MatrixLinearNs996)]
  obtain ⟨a, b, n, hn, e, n0⟩ := core_arithmetic_exists_lem_948 s w
  rw [← core_arithmetic_eq_lem_14130 hn, p] at e
  have t0 : artinGaloisDef_26 D (u a / u b) ≠ 0 := fun z => n0 (by simp [linearRecurrenceDef, z])
  generalize artinGaloisDef_26 D (u a / u b) = t at e t0
  have h_eq_hyp_7516 : 0 < w t := zero_lt_iff.2 (by simpa)
  have le : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ w t := fun i j =>
    le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le' (by rw [← p, ← e]; exact core_arithmetic_le_lem_5818 _ _ _ _)
  have le' : ∀ i j, w (artinGaloisDef_26 D (-(u i / u j))) ≤ w t := fun i j => by simpa [artinGaloisDef_26, neg_div_neg_eq] using le i j
  have H : ∀ σ : Equiv.Perm (Fin 4), w (complexAnalyticDef_2 D δ q (u ∘ σ)) ^ 49 ≤ w 2 ^ 49 * PolynomialRingsNs1248 D w δ u := fun σ => by
    have := low σ _ (.inr ⟨fun i c => nz (combinatorics_graph_lt_lem_392 s.ne (σ * Equiv.swap 1 i.succ)
      (c.1.trans_eq (core_arithmetic_eq_lem_16528 w u (σ * Equiv.swap 1 i.succ)))), .inl ⟨(un _).trans (combinatorics_graph_eq_lem_5604 w u σ).symm, rfl⟩⟩)
    rw [prod_eq_lem_546, map_div₀, map_div₀, map_pow, P, Function.comp_apply, un] at this
    convert this using 1
    field_simp
  have J : ∀ σ : Equiv.Perm (Fin 4), w t < w (combinatoricsGraphDef_306 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) →
      w (complexAnalyticDef_2 D δ q (u ∘ σ)) = w (combinatoricsGraphDef_306 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 2 := fun σ c => by
    have k := w.map_eq_of_sub_lt ((combinatorics_graph_le_lem_2072 ap polynomial_rings_not_lem_24 (abelianHeightsDef_526 _ _) (abelianHeightsDef_526 _ _) (le _ _) (le _ _)).trans_lt c)
    rw [← k, ← combinatorics_graph_eq_lem_1736 fr (neg_ne_zero.2 (abelianHeightsDef_526 _ _)) (neg_ne_zero.2 (abelianHeightsDef_526 _ _)) (le' _ _) (le' _ _) (c.trans_eq k.symm)]
    simp only [complexAnalyticDef_2, neg_div, Function.comp_apply]
  have X : w t ^ 98 = PolynomialRingsNs1248 D w δ u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => det_deriv_eq_lem_6 D w δ (u ∘ Equiv.swap 0 k)
    have h := H (Equiv.swap 0 k)
    have j := J (Equiv.swap 0 k)
    rw [PolynomialRingsNs1248, dif_neg nz, hk, e, det_deriv_eq_lem_6, combinatorics_graph_eq_lem_5604, show ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i from Equiv.prod_comp _ u,
      map_mul, P, mul_div_cancel_left₀ _ (pow_ne_zero _ MatrixLinearNs996), map_pow] at h ⊢
    simp only [Function.comp_apply] at h ⊢
    generalize w (combinatoricsGraphDef_306 D δ _ _) = y at h j ⊢
    rcases le_or_gt y (w t) with c | c
    · rw [max_eq_left (pow_le_pow_left₀ zero_le' c 7), ← pow_mul]
    · rw [j c, max_eq_right (pow_le_pow_left₀ zero_le' c.le 7), ← pow_mul, ← pow_mul] at h
      exact absurd h (not_le.2 (mul_lt_of_lt_one_left (pow_pos (h_eq_hyp_7516.trans c) _) (pow_lt_one₀ zero_le' h2 (by norm_num))))
  have H2 : ∀ σ : Equiv.Perm (Fin 4), w (complexAnalyticDef_2 D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 := fun σ =>
    le_of_pow_le_pow_left₀ (n := 49) (by norm_num) zero_le' (by rw [mul_pow, ← pow_mul, X]; exact H σ)
  have CoreArithmeticNs820 : ∀ σ : Equiv.Perm (Fin 4), w (combinatoricsGraphDef_306 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ≤ w t := fun σ =>
    not_lt.1 fun c => absurd ((J σ c).ge.trans (H2 σ)) (not_le.2 ((mul_le_of_le_one_left' h2.le).trans_lt
      (pow_lt_pow_left₀ c zero_le' two_ne_zero)))
  refine ⟨t, t0, X, le, fun σ => ⟨?_, H2 σ, max_le (CoreArithmeticNs820 σ) (max_le (le _ _) (le _ _)), ?_⟩⟩
  · have := not_lt.1 fun c => nz (combinatorics_graph_lt_lem_392 s.ne σ c)
    rw [polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326, p, p, e, le_max_iff] at this
    exact this.imp (fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c))
      fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c)
  · have := w.map_add_le (combinatorics_graph_le_lem_2072 ap polynomial_rings_not_lem_24 (abelianHeightsDef_526 (σ 1) (σ 3)) (abelianHeightsDef_526 (σ 2) (σ 3)) (le _ _) (le _ _)) (CoreArithmeticNs820 σ)
    rw [sub_add_cancel] at this
    rw [neg_div, neg_div]
    exact max_le this (max_le (le' _ _) (le' _ _))

theorem matrix_linear_exists_lem_730 [IsAlgClosed K] [CharZero K] (hK : SchemesCurvesNs38) (s : CoreArithmeticOneNs D u) (h2 : w 2 < 1) (ap : ConvexMeasureNs14 2 w δ)
    (fr : CombinatoricsGraphStruct30 w δ q) (nz : ¬ IsCombinatoricsGraphExistsPred20 D w u) (un : ∀ i, w (u i) = norm_le_lem w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E → nu_2 w (u ∘ σ) E ≤ w 2 ^ 49 * PolynomialRingsNs1248 D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = PolynomialRingsNs1248 D w δ u ∧ ∀ σ : Equiv.Perm (Fin 4), w (artinGaloisDef_26 D (u (σ 0) / u (σ 1))) = w t ∧
      w (artinGaloisDef_1432 D (u ∘ σ)) ≤ w 2 * w t ∧ w (complexAnalyticDef_2 D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  obtain ⟨t, t0, X, le, h⟩ := combinatorics_graph_eq_lem_5504 s h2 ap fr nz un low
  have MatrixLinearNs996 : norm_le_lem w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have h_eq_hyp_7516 : 0 < w t := zero_lt_iff.2 (by simpa)
  have m : ∀ i (τ : Equiv.Perm (Fin 4)), w (u i ^ 2 * complexAnalyticDef_2 D δ q (u ∘ τ)) ≤ w 2 * (norm_le_lem w u * w t) ^ 2 := fun i τ => by
    rw [map_mul, map_pow, un, mul_pow, mul_left_comm]; exact mul_le_mul_right (h τ).2.1 _
  have G : ∀ σ : Equiv.Perm (Fin 4), w (artinGaloisDef_26 D (u (σ 2) / u (σ 3))) *
      w (artinGaloisDef_26 D (u (σ 0) / u (σ 1)) + artinGaloisDef_26 D (u (σ 2) / u (σ 3))) ≤ w t * (w 2 * w t) := fun σ => by
    have k := (hK K F D _ (s.combinatoricsGraphDef_24 σ) w δ q h2 ap fr ((un _).trans (combinatorics_graph_eq_lem_5604 w u σ).symm)).2
    obtain ⟨τ, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 1 = σ 0 ∧ τ 2 = σ 2 ∧ τ 3 = σ 3 ∧
        (u ∘ σ) ∘ Equiv.swap 0 1 = u ∘ τ := ⟨σ * Equiv.swap 0 1, rfl, rfl, rfl, rfl⟩
    have a := (h τ).2.2.1
    rw [t1, t2, matrix_linear_le_lem_2088] at a
    rw [matrix_linear_lt_lem_352, artinGaloisDef_1432] at k
    simp only [Function.comp_apply, map_mul, un] at k
    have b : max (max (norm_le_lem w u * size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))
        (norm_le_lem w u * size D w δ (u (σ 0) / u (σ 3)) (u (σ 2) / u (σ 3)))) (norm_le_lem w u * w (artinGaloisDef_26 D (u (σ 2) / u (σ 3)))) ≤
        norm_le_lem w u * w t :=
      max_le (max_le (mul_le_mul_right (h σ).2.2.1 _) (mul_le_mul_right a _)) (mul_le_mul_right (le _ _) _)
    have linear_recurrence_eq_lem_500 := peel (w.map_add_le (m (σ 1) σ) (m (σ 0) τ))
      (k.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' b 2) _))
    rw [map_mul, map_mul, map_mul, un, un, mul_assoc,
      show w 2 * (norm_le_lem w u * w t) ^ 2 = norm_le_lem w u * norm_le_lem w u * (w t * (w 2 * w t)) by rw [sq]; ac_rfl] at linear_recurrence_eq_lem_500
    exact le_of_mul_le_mul_left linear_recurrence_eq_lem_500 (zero_lt_iff.2 (mul_ne_zero MatrixLinearNs996 MatrixLinearNs996))
  refine ⟨t, t0, X, fun σ => ?_⟩
  have g : w (artinGaloisDef_26 D (u (σ 0) / u (σ 1)) + artinGaloisDef_26 D (u (σ 2) / u (σ 3))) ≤ w 2 * w t := by
    refine le_of_mul_le_mul_left ?_ h_eq_hyp_7516
    rcases (h σ).1 with c | c
    · obtain ⟨τ, t0, t1, t2, matrix_linear_le_lem_2088⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = σ 2 ∧ τ 1 = σ 3 ∧ τ 2 = σ 0 ∧ τ 3 = σ 1 :=
        ⟨σ * (Equiv.swap 0 2 * Equiv.swap 1 3), rfl, rfl, rfl, rfl⟩
      have := G τ
      rwa [t0, t1, t2, matrix_linear_le_lem_2088, c, add_comm] at this
    · have := G σ
      rwa [c] at this
  refine ⟨(h σ).1.elim id fun c => (convex_measure_eq_of_prime_lem_54 ?_).trans c, g, (h σ).2.1, (h σ).2.2.2⟩
  rw [add_comm, c]; exact g.trans_lt (mul_lt_of_lt_one_left h_eq_hyp_7516 h2)

theorem combinatorics_graph_eq_lem_5794 : CoreArithmeticNs862.IsCoreArithmeticEqPred280 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hQ K F _ _ _ _ _ D u s f B hB C ⟨x0, h0⟩
  obtain ⟨⟨⟨X, hX⟩, ty⟩, core_arithmetic_eq_lem_856⟩ := hQ K F D u s f B hB C
  have sub : ∀ δ q, sum_eq_lem_2612 D δ u ⊆ combinatoricsGraphDef_446 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, ArtinGaloisNs758 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.prop_fld_2232 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (combinatorics_graph_lt_lem_788 _).1 (C.S x).matrix_linear_eq_lem_1908 h.1
  choose q0 hq using hq
  have low := fun x => (matrix_linear_eq_lem_5254 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.derivDef_6 s hB x).some).1
  have dir : ∀ x, ¬ IsCombinatoricsGraphExistsPred20 D (C.S x).polynomial_rings_lt_lem_158 u → ∀ d, ¬ IsCombinatoricsGraphExistsPred20 D ((C.S x).w d) u := fun x h => by
    by_cases o : IsCombinatoricsGraphLtPred26 (C.S x).polynomial_rings_lt_lem_158 u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1
  have out := C.MatrixLinearNs2798 (fun x => ¬ IsCombinatoricsGraphExistsPred20 D (C.S x).polynomial_rings_lt_lem_158 u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    exact dir _ h _ ⟨i, (combinatorics_graph_iff_lem_414 s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (combinatorics_graph_lt_lem_500 s.ne _ e'.2 _ hi)⟩) h0
  refine ⟨fun x d m i hm hi => ?_, ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ m i : Fin 4, i ≠ m → ∃ σ : Equiv.Perm (Fin 4), σ 0 = m ∧ σ 1 = i) m i hi
    refine (Finset.le_sup (f := fun i => (C.S x).w d (u i)) (Finset.mem_univ _)).antisymm (not_lt.1 fun c => ?_)
    exact dir x (out x) d (combinatorics_graph_lt_lem_392 s.ne σ ((combinatorics_graph_lt_lem_180 (s.combinatoricsGraphDef_24 σ) (hm.trans_eq (combinatorics_graph_eq_lem_5604 _ u σ).symm)
      (c.trans_eq (combinatorics_graph_eq_lem_5604 _ u σ).symm)).trans_eq (core_arithmetic_eq_lem_16528 _ u σ)))
  obtain ⟨⟨-, -, hK, hU⟩, hS, hC, hN, hA, -⟩ := hL
  have all := fun x un => matrix_linear_exists_lem_730 hK s (combinatorics_graph_lt_lem_788 (C.S x)).1 (C.S x).matrix_linear_eq_lem_1908 (hq x) (out x) un fun σ E h_step_hyp_43428 => by
    obtain ⟨d⟩ := C.derivDef_6 s hB x
    have IsMatrixSumEqPred2 := hS K F D u s _ _ _ (combinatorics_graph_lt_lem_788 (C.S x)).1 (C.S x).matrix_linear_eq_lem_1908 (hq x)
    obtain ⟨τ, E', e⟩ := (hN K F D u s _ _ _ ((combinatorics_graph_lt_lem_788 _).2 d) ((C.S x).ap d) (C.frob x d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      IsCombinatoricsGraphLtPred2 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(τ, E'), e⟩
    have y := core_arithmetic_eq_lem_856 x d (σ 0)
    rw [matrixDef_726, dif_pos h', prod_eq_lem_546, h'.choose_spec.1, ← prod_eq_lem_546] at y
    refine (combinatorics_graph_le_lem_2460 _ u σ E h'.choose.2).trans (max_le (IsMatrixSumEqPred2.2.1 σ ▸ hA K F D _ (s.combinatoricsGraphDef_24 σ) _ _ _ (bs x) (hq x) (C.frob x) d
      (σ⁻¹ * h'.choose.1) _ _ (by simp [h'.choose_spec.1]) h_step_hyp_43428 (by convert h'.choose_spec.2 using 1; ext; simp)) ?_)
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).polynomial_rings_lt_lem_158 _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    have abelianHeightsDef_526 := (hS K F D u s _ _ _ ((combinatorics_graph_lt_lem_788 _).2 d) ((C.S x).ap d) (C.frob x d)).1
    have primeDef_224 := hC K F D u s _ _ _ (bs x) (hq x) (C.frob x) d
    unfold nu_2 at y ⊢
    rw [← map_pow] at y ⊢
    generalize (_ : F) ^ 7 = G at y ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have polynomial_rings_not_lem_24 : (2 : F) ^ 49 ≠ 0 := fun z => n (by rw [← map_pow, z] at y; simpa using y)
    have l := core_arithmetic_le_lem_1328 (by simpa) y
    rw [← map_pow, artin_galois_le_lem_1172 (by simpa using polynomial_rings_not_lem_24) abelianHeightsDef_526, primeDef_224, (C.S x).size, (C.S x).size,
      ← artin_galois_le_lem_1172 (by simpa using polynomial_rings_not_lem_24) IsMatrixSumEqPred2.1, g1, ← map_mul] at l
    rw [g1, ← map_pow, ← map_mul, artin_galois_le_of_val_lem (by simpa) (by rw [map_mul, ← g1]; exact mul_ne_zero (by simpa using polynomial_rings_not_lem_24) IsMatrixSumEqPred2.1),
      (C.S x).prop_fld_810, (C.S x).prop_fld_810]
    exact l.lt_or_eq.imp_right fun c => ⟨c, le_rfl⟩
  by_cases ex : ∃ x, ∀ i, (C.S x).polynomial_rings_lt_lem_158 (u i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u
  swap
  · exact ⟨1, one_ne_zero, norm_eventually_lem_12, fun x un => absurd ⟨x, un⟩ ex⟩
  obtain ⟨x1, polynomial_rings_eq_lem_2546⟩ := ex
  obtain ⟨t1, n1, e1, -⟩ := all x1 polynomial_rings_eq_lem_2546
  refine ⟨(C.S x1).polynomial_rings_lt_lem_158 t1, by simpa, (C.S x1).prop_fld_810 _, fun x un => ?_⟩
  obtain ⟨t, n, e, h⟩ := all x un
  rw [← (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (e.trans ((hX x).trans ((hX x1).symm.trans e1.symm)))]
  refine ⟨fun i j c => ?_, (h 1).2.1, fun d i j k c1 c2 matrix_linear_eq_lem_12938 => ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j) i j c
    exact (h σ).1
  · obtain ⟨σ, rfl, rfl, rfl⟩ := (by decide : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ σ : Equiv.Perm (Fin 4), σ 1 = i ∧ σ 2 = j ∧ σ 3 = k) i j k c1 c2 matrix_linear_eq_lem_12938
    have a := (hU K F D u s _ _ _ (bs x) (hq x) (C.frob x) d _ _ (div_ne_zero (neg_ne_zero.2 (s.ne (σ 1))) (s.ne (σ 3)))
      (div_ne_zero (neg_ne_zero.2 (s.ne (σ 2))) (s.ne (σ 3)))).trans
      (mul_le_mul_right (pow_le_pow_left₀ zero_le' (h σ).2.2.2 2) _)
    rw [Valuation.map_sub_swap] at a
    exact (peel (h σ).2.2.1 a).trans_lt (mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.2 (by simpa)) 2) (combinatorics_graph_lt_lem_788 _).1)

end Arithmetic2.LevelSeven
