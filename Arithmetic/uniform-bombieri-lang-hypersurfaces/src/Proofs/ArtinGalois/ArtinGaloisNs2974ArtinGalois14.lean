import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

noncomputable section

namespace Arithmetic2.HeightTransfer.ArtinGaloisNs2974

open MvPolynomial NumberField Height AbcStatement V.EffectiveForm Module Classical

variable {K : Type} [Field K] {M : ℕ} (x : Fin (M + 1) → K)

def artinGaloisDef_14 {R : Type} [One R] (y : Fin (M + 1) → R) (b : Fin (M + 1)) : R := if x b = 0 then 1 else y b

def matrix_linear_eq_zero_of_det_lem : MvPolynomial (Fin (M + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (M + 1)) ℤ :=
  aeval fun b => if x b = 0 then 0 else X b

variable {x}

theorem artin_galois_eq_zero_lem_540 {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b ≠ 0) : artinGaloisDef_14 x y b = y b :=
  if_neg h

theorem artin_galois_ne_zero_lem_444 {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b = 0) : artinGaloisDef_14 x y b = 1 :=
  if_pos h

theorem polynomial_rings_ne_zero_lem_370 (b : Fin (M + 1)) : artinGaloisDef_14 x x b ≠ 0 := by
  unfold artinGaloisDef_14
  split_ifs with h
  exacts [one_ne_zero, h]

theorem artin_galois_exists_lem_28 (hx : x 0 = 1) (b : Fin (M + 1)) :
    ∃ c, x c ≠ 0 ∧ ∀ (R : Type) [One R] (y : Fin (M + 1) → R), y 0 = 1 → artinGaloisDef_14 x y b = y c := by
  by_cases h : x b = 0
  · exact ⟨0, hx ▸ one_ne_zero, fun _ _ y hy => (artin_galois_ne_zero_lem_444 y h).trans hy.symm⟩
  · exact ⟨b, h, fun _ _ y _ => artin_galois_eq_zero_lem_540 y h⟩

theorem artin_galois_eq_of_mvpoly_poly_lem_62 {R : Type} [CommRing R] {y z : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (hz : ∀ b, x b ≠ 0 → z b = y b) (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval z (matrix_linear_eq_zero_of_det_lem x p) = aeval y p := by
  rw [matrix_linear_eq_zero_of_det_lem, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext b
  split_ifs with hb
  · rw [map_zero, h b hb]
  · rw [aeval_X, hz b hb]

theorem artin_galois_eq_of_mvpoly_poly_lem_54 {R : Type} [CommRing R] {y : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval (artinGaloisDef_14 x y) (matrix_linear_eq_zero_of_det_lem x p) = aeval y p :=
  artin_galois_eq_of_mvpoly_poly_lem_62 h (fun _ hb => artin_galois_eq_zero_lem_540 y hb) p

theorem artin_galois_prop_of_mvpoly_poly_lem_8 {p : MvPolynomial (Fin (M + 1)) ℤ} {e : ℕ} (h : p.IsHomogeneous e) :
    (matrix_linear_eq_zero_of_det_lem x p).IsHomogeneous e := by
  have := h.aeval (n := 1) (fun b => if x b = 0 then (0 : MvPolynomial (Fin (M + 1)) ℤ) else X b) fun b => by
    split_ifs
    exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]
  rwa [one_mul] at this

theorem core_arithmetic_eq_lem_270 {p : MvPolynomial (Fin (M + 1)) ℤ} {g : ℕ} (h : Bounded2 g p) : Bounded2 (g + g * 1) (matrix_linear_eq_zero_of_det_lem x p) :=
  (combinatorics_graph_eq_lem_6106 _ _ g 1 p 0).2.2.2.2.2.2.2.2.2.2.2.1 h _ fun b => by
    split_ifs
    exacts [(combinatorics_graph_eq_lem_6106 _ Unit 1 1 0 0).2.1, (combinatorics_graph_eq_lem_6106 _ Unit 1 1 0 0).2.2.1 b]

variable {F : Type} [Field F] {y : Fin (M + 1) → F}

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem (h : Specialises x y) (b : Fin (M + 1)) (hb : x b = 0) : y b = 0 := by
  simpa using h (X b) (by simpa using hb)

theorem matrix_lt_lem_42 (h : Specialises x y) (hx : x 0 = 1) : y 0 = 1 := by
  have := h (X 0 - 1) (by simp [hx])
  simpa [sub_eq_zero] using this

theorem mvpoly_poly_eq_lem_874 (h : Specialises x y) : Specialises (artinGaloisDef_14 x x) (artinGaloisDef_14 x y) := fun f hf => by
  have key : ∀ (R : Type) [CommRing R] (z : Fin (M + 1) → R),
      aeval z (aeval (artinGaloisDef_14 x (X : _ → MvPolynomial (Fin (M + 1)) ℤ)) f) = aeval (artinGaloisDef_14 x z) f := fun R _ z => by
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext b
    unfold artinGaloisDef_14
    split_ifs <;> simp
  rw [← key] at hf ⊢
  exact h _ hf

theorem log_height_eq_lem_12 [NumberField F] (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) :
    logHeight (artinGaloisDef_14 x y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : artinGaloisDef_14 x y = y ∘ fun b => if x b = 0 then 0 else b := funext fun b => by
      simp only [artinGaloisDef_14, Function.comp]
      split_ifs <;> simp [hy]
    rw [this]
    exact logHeight_comp_le _ _
  · have : y = Matrix.vecCons 0 (artinGaloisDef_14 x y) ∘ fun b => if x b = 0 then 0 else b.succ := funext fun b => by
      simp only [Function.comp]
      split_ifs with hb
      · simp [h₀ b hb]
      · simp [artin_galois_eq_zero_lem_540 y hb]
    calc logHeight y = _ := congrArg logHeight this
      _ ≤ _ := logHeight_comp_le _ _
      _ = _ := logHeight_cons_zero _

theorem artin_galois_iff_lem_290 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (hx : x 0 = 1)
    (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) (a : Γ) (e : ℕ) :
    (∃ b, a < v (artinGaloisDef_14 x y b) ^ e) ↔ ∃ b, a < v (y b) ^ e := by
  refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨b, hb.trans_le (pow_le_pow_left' ?_ e)⟩⟩
  · obtain ⟨c, -, hc⟩ := artin_galois_exists_lem_28 hx b
    exact ⟨c, by rwa [hc F y hy] at hb⟩
  · by_cases h : x b = 0
    · simp [h₀ b h]
    · rw [artin_galois_eq_zero_lem_540 y h]

abbrev mvpoly_poly_eq_lem_28 [CharZero K] (hx : x 0 = 1) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) {n r : ℕ}
    (D : Basis (Fin n) K (Derivation ℚ K K)) {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
    (hB : ∀ j, (B j).IsHomogeneous (e j)) (ne : ∃ j, aeval x (B j) ≠ 0) : Pair where
  K := K
  M := M
  x := artinGaloisDef_14 x x
  x_zero := (artin_galois_eq_zero_lem_540 x (hx ▸ one_ne_zero)).trans hx
  x_ne := polynomial_rings_ne_zero_lem_370
  adjoin_x := by
    refine top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨b, rfl⟩
    by_cases h : x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, artin_galois_eq_zero_lem_540 x h⟩
  n := n
  deriv_sum_eq_of_coeff_lem := D
  r := r
  g j := matrix_linear_eq_zero_of_det_lem x (B j)
  deg := e
  homogeneous j := artin_galois_prop_of_mvpoly_poly_lem_8 (hB j)
  proper := ne.imp fun j hj => by rwa [artin_galois_eq_of_mvpoly_poly_lem_54 fun _ h => h]

theorem artin_galois_eq_lem_7100 (hx : x 0 = 1) (O : ValuationSubring K) (b : Fin (M + 1)) (h : ∀ i, artinGaloisDef_14 x x i / artinGaloisDef_14 x x b ∈ O) :
    ∃ c, x c ≠ 0 ∧ artinGaloisDef_14 x x b = x c ∧ (∀ i, x i / x c ∈ O) ∧
      ∀ p, aeval (fun i => artinGaloisDef_14 x x i / artinGaloisDef_14 x x b) (matrix_linear_eq_zero_of_det_lem x p) = aeval (fun i => x i / x c) p := by
  obtain ⟨c, hc, e⟩ := artin_galois_exists_lem_28 hx b
  replace e := e K x hx
  refine ⟨c, hc, e, fun i => ?_, artin_galois_eq_of_mvpoly_poly_lem_62 (fun i hi => by rw [hi, zero_div]) fun i hi => by rw [artin_galois_eq_zero_lem_540 x hi, e]⟩
  by_cases hi : x i = 0
  · rw [hi, zero_div]
    exact zero_mem _
  · simpa only [artin_galois_eq_zero_lem_540 x hi, e] using h i

end Arithmetic2.HeightTransfer.ArtinGaloisNs2974
