import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphFinalNs

variable {F : Type} [Field F]

def CoreArithmeticNs2062 (L : List F) (B : ℕ) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ B) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i}

lemma combinatorics_graph_ne_zero_lem_478 {L : List F} {B : ℕ} {g : F} (hg : g ∈ CoreArithmeticNs2062 L B) : g ≠ 0 := by
  obtain ⟨e, -, he, rfl⟩ := hg
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases h : L.get i = 0
  · rw [he i h, zpow_zero]; exact one_ne_zero
  · exact zpow_ne_zero _ h

lemma combinatorics_graph_le_lem_654 {L : List F} {B B' : ℕ} (h : B ≤ B') : CoreArithmeticNs2062 L B ⊆ CoreArithmeticNs2062 L B' := by
  rintro g ⟨e, hb, he, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), he, rfl⟩

lemma combinatorics_graph_mem_lem_364 {L : List F} {B : ℕ} (h : B ≤ 400) : CoreArithmeticNs2062 L B ⊆ IsPolynomialRingsLePred30 400 L := by
  rintro g ⟨e, hb, -, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), rfl⟩

lemma combinatorics_graph_ne_zero_lem_200 (L : List F) : (1 : F) ∈ CoreArithmeticNs2062 L 0 :=
  ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩

lemma combinatorics_graph_mem_lem_62 {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) : x ∈ CoreArithmeticNs2062 L 1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
    fun j hj => ?_, ?_⟩
  · have : j ≠ i := by rintro rfl; exact h0 hj
    simp [this]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

lemma combinatorics_graph_mem_lem_16 {L : List F} {WittSubspaceNs1172 SchemesCurvesNs650 : ℕ} {g h : F} (hg : g ∈ CoreArithmeticNs2062 L WittSubspaceNs1172) (hh : h ∈ CoreArithmeticNs2062 L SchemesCurvesNs650) :
    g * h ∈ CoreArithmeticNs2062 L (WittSubspaceNs1172 + SchemesCurvesNs650) := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  obtain ⟨f, hb', hf, rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [he i hi, hf i hi], ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hb i) (hb' i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [he i h0, hf i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

lemma combinatorics_graph_mem_lem_394 {L : List F} {B : ℕ} {g : F} (hg : g ∈ CoreArithmeticNs2062 L B) : g⁻¹ ∈ CoreArithmeticNs2062 L B := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using hb i, fun i hi => by simp [he i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

variable (L : List F) (w w' : Valuation F Γ)

def R (B : ℕ) (x x' : Γ) : Prop := (x = 0 ∧ x' = 0) ∨ ∃ g ∈ CoreArithmeticNs2062 L B, x = w g ∧ x' = w' g

def IsCombinatoricsGraphIffPred22 : Prop := ∀ g ∈ IsPolynomialRingsLePred30 400 L, (w g ≤ 1 ↔ w' g ≤ 1)

variable {L w w'}

lemma core_arithmetic_le_lem_4722 {B B' : ℕ} (h : B ≤ B') {x x' : Γ} (hx : R L w w' B x x') : R L w w' B' x x' := by
  rcases hx with h0 | ⟨g, hg, rfl, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, combinatorics_graph_le_lem_654 h hg, rfl, rfl⟩

lemma combinatorics_graph_mem_lem_94 : R L w w' 0 1 1 := Or.inr ⟨1, combinatorics_graph_ne_zero_lem_200 L, by simp, by simp⟩

lemma combinatorics_graph_eq_zero_lem_574 {x : F} (hx : x ∈ L) : R L w w' 1 (w x) (w' x) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  · exact Or.inr ⟨x, combinatorics_graph_mem_lem_62 hx h0, rfl, rfl⟩

lemma artin_galois_mem_lem_16 {WittSubspaceNs1172 SchemesCurvesNs650 : ℕ} {x x' y y' : Γ} (hx : R L w w' WittSubspaceNs1172 x x') (hy : R L w w' SchemesCurvesNs650 y y') :
    R L w w' (WittSubspaceNs1172 + SchemesCurvesNs650) (x * y) (x' * y') := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g * h, combinatorics_graph_mem_lem_16 hg hh, by simp, by simp⟩

lemma abs_eq_lem_1010 {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : R L w w' B x⁻¹ x'⁻¹ := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g⁻¹, combinatorics_graph_mem_lem_394 hg, by simp, by simp⟩

lemma combinatorics_graph_prop_lem_556 {WittSubspaceNs1172 SchemesCurvesNs650 : ℕ} {x x' y y' : Γ} (hx : R L w w' WittSubspaceNs1172 x x') (hy : R L w w' SchemesCurvesNs650 y y') :
    R L w w' (WittSubspaceNs1172 + SchemesCurvesNs650) (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact artin_galois_mem_lem_16 hx (abs_eq_lem_1010 hy)

lemma combinatorics_graph_prop_lem_1304 {B : ℕ} {x x' : Γ} (n : ℕ) (hx : R L w w' B x x') :
    R L w w' (n * B) (x ^ n) (x' ^ n) := by
  induction n with
  | zero => simpa using (combinatorics_graph_mem_lem_94 : R L w w' 0 1 1)
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact artin_galois_mem_lem_16 ih hx

lemma abs_iff_lem_184 {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : x = 0 ↔ x' = 0 := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  · simp [combinatorics_graph_ne_zero_lem_478 hg]

lemma combinatorics_graph_iff_lem_524 (hA : IsCombinatoricsGraphIffPred22 L w w') {WittSubspaceNs1172 SchemesCurvesNs650 : ℕ} (hB : WittSubspaceNs1172 + SchemesCurvesNs650 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' WittSubspaceNs1172 x x') (hy : R L w w' SchemesCurvesNs650 y y') : x ≤ y ↔ x' ≤ y' := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · simp [combinatorics_graph_ne_zero_lem_478 hg]
  have h0 := combinatorics_graph_ne_zero_lem_478 hh
  have key := hA (g * h⁻¹) (combinatorics_graph_mem_lem_364 hB (combinatorics_graph_mem_lem_16 hg (combinatorics_graph_mem_lem_394 hh)))
  rw [← div_eq_mul_inv, map_div₀, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr h0)),
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w').mpr h0))] at key
  exact key

lemma combinatorics_graph_iff_lem_454 (hA : IsCombinatoricsGraphIffPred22 L w w') {WittSubspaceNs1172 SchemesCurvesNs650 : ℕ} (hB : WittSubspaceNs1172 + SchemesCurvesNs650 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' WittSubspaceNs1172 x x') (hy : R L w w' SchemesCurvesNs650 y y') : x < y ↔ x' < y' := by
  rw [← not_le, ← not_le, combinatorics_graph_iff_lem_524 hA (by omega) hy hx]

lemma witt_subspace_eq_lem_1032 (hA : IsCombinatoricsGraphIffPred22 L w w') {WittSubspaceNs1172 SchemesCurvesNs650 : ℕ} (hB : WittSubspaceNs1172 + SchemesCurvesNs650 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' WittSubspaceNs1172 x x') (hy : R L w w' SchemesCurvesNs650 y y') : x = y ↔ x' = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, combinatorics_graph_iff_lem_524 hA hB hx hy, combinatorics_graph_iff_lem_524 hA (by omega) hy hx]

lemma combinatorics_graph_prop_lem_764 {B : ℕ} {x x' y y' : Γ} (hxy : x ≤ y ↔ x' ≤ y')
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, max_eq_right (hxy.mp h)]; exact hy
  · have h' : ¬ x' ≤ y' := fun h' => h (hxy.mpr h')
    rw [max_eq_left (le_of_not_ge h), max_eq_left (le_of_not_ge h')]; exact hx

lemma combinatorics_graph_prop_lem_844 (hA : IsCombinatoricsGraphIffPred22 L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') :=
  combinatorics_graph_prop_lem_764 (combinatorics_graph_iff_lem_524 hA hB hx hy) hx hy

lemma combinatorics_graph_prop_lem_576 (hA : IsCombinatoricsGraphIffPred22 L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (min x y) (min x' y') := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left ((combinatorics_graph_iff_lem_524 hA hB hx hy).mp h)]; exact hx
  · have h' : ¬ x' ≤ y' := fun h' => h ((combinatorics_graph_iff_lem_524 hA hB hx hy).mpr h')
    rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h')]; exact hy

lemma ideal_eq_of_mvpoly_poly_lem_86 (hA : IsCombinatoricsGraphIffPred22 L w w') {B : ℕ} (hB : B + B ≤ 400) {ι : Type} [Fintype ι] [Nonempty ι]
    (f f' : ι → Γ) (hf : ∀ c, R L w w' B (f c) (f' c)) :
    R L w w' B (Finset.univ.sup f) (Finset.univ.sup f') := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  have hle : ∀ d, f' d ≤ f' c := fun d =>
    (combinatorics_graph_iff_lem_524 hA hB (hf d) (hf c)).mp (hc ▸ Finset.le_sup (Finset.mem_univ d))
  have hc' : Finset.univ.sup f' = f' c :=
    le_antisymm (Finset.sup_le fun d _ => hle d) (Finset.le_sup (Finset.mem_univ c))
  rw [hc, hc']; exact hf c

lemma combinatorics_graph_prop_lem_792 {B : ℕ} {p p' : Prop} [Decidable p] [Decidable p'] (hp : p ↔ p') {a a' b b' : Γ}
    (ha : R L w w' B a a') (hb : R L w w' B b b') :
    R L w w' B (if p then a else b) (if p' then a' else b') := by
  by_cases h : p
  · simp only [h, hp.mp h, ↓reduceIte]; exact ha
  · have h' : ¬ p' := fun h' => h (hp.mpr h')
    simp only [h, h', ↓reduceIte]; exact hb

lemma prod_prop_lem_42 {B : ℕ} (f f' : Fin 4 → Γ) (hf : ∀ i, R L w w' B (f i) (f' i)) :
    R L w w' (B + B + B + B) (∏ i, f i) (∏ i, f' i) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  exact artin_galois_mem_lem_16 (artin_galois_mem_lem_16 (artin_galois_mem_lem_16 (hf 0) (hf 1)) (hf 2)) (hf 3)

lemma combinatorics_graph_eq_lem_36 {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a ↔ Q a) (h : ∃ a, P a)
    (h' : ∃ a, Q a) : h.choose = h'.choose := by
  have : P = Q := funext fun a => propext (hPQ a)
  subst this; rfl

section h_step_hyp_31120

variable {K : Type} [Field K] [Algebra K F]

def ArtinGaloisNs636 (D : Derivation K F F) (δ : F → F) (L : List F) (v : Fin 4 → F) : Prop :=
  ∀ i j k, v i ∈ L ∧ v i + v j ∈ L ∧ artinGaloisDef_26 D (v i / v j) ∈ L ∧ combinatoricsGraphDef_306 D δ (v i / v k) (v j / v k) ∈ L

variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}

lemma ArtinGaloisNs636.comp {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ L v) (f : Fin 4 → Fin 4) : ArtinGaloisNs636 D δ L (v ∘ f) :=
  fun i j k => core_arithmetic_eq_lem_15176 (f i) (f j) (f k)

lemma ArtinGaloisNs636.coreArithmeticDef_2112 {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ L v) (i : Fin 3) : ArtinGaloisNs636 D δ L (coreArithmeticDef_2112 i v) :=
  core_arithmetic_eq_lem_15176.comp (Equiv.swap 1 i.succ)

omit [Field F] in
lemma combinatorics_graph_lt_lem_516 (v : Fin 4 → F) : core_arithmetic_prop_lem_170 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

lemma ArtinGaloisNs636.core_arithmetic_prop_lem_170 {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ L v) : ArtinGaloisNs636 D δ L (core_arithmetic_prop_lem_170 v) := by
  rw [combinatorics_graph_lt_lem_516]; exact core_arithmetic_eq_lem_15176.comp _

variable (hA : IsCombinatoricsGraphIffPred22 L w w') {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ L v)
include hA core_arithmetic_eq_lem_15176

lemma combinatorics_graph_eq_lem_1732 : R L w w' 1 (norm_le_lem w v) (norm_le_lem w' v) := by
  unfold norm_le_lem; exact ideal_eq_of_mvpoly_poly_lem_86 hA (by norm_num) _ _ fun i => combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 i i i).1

lemma combinatorics_graph_eq_lem_5900 (i j : Fin 4) : R L w w' 11 (pp D w v i j) (pp D w' v i j) := by
  unfold pp; simp only [map_mul, map_pow]
  exact core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_prop_lem_556 (artin_galois_mem_lem_16 (artin_galois_mem_lem_16 (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 i j i).1) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 j i i).1))
    (combinatorics_graph_prop_lem_1304 7 (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 i j i).2.2.1))) (combinatorics_graph_prop_lem_1304 2 (combinatorics_graph_eq_lem_1732 hA core_arithmetic_eq_lem_15176)))

lemma combinatorics_graph_eq_lem_3402 : R L w w' 11 (tensor_liouville_eq_lem D w v) (tensor_liouville_eq_lem D w' v) := by
  unfold tensor_liouville_eq_lem; exact ideal_eq_of_mvpoly_poly_lem_86 hA (by norm_num) _ _ fun c => combinatorics_graph_eq_lem_5900 hA core_arithmetic_eq_lem_15176 c.1 c.2

lemma combinatorics_graph_eq_lem_1272 : R L w w' 11 (polynomial_rings_eq_lem_2 D w v) (polynomial_rings_eq_lem_2 D w' v) := by
  unfold polynomial_rings_eq_lem_2; exact combinatorics_graph_prop_lem_844 hA (by norm_num) (combinatorics_graph_eq_lem_5900 hA core_arithmetic_eq_lem_15176 0 1) (combinatorics_graph_eq_lem_5900 hA core_arithmetic_eq_lem_15176 2 3)

lemma combinatorics_graph_eq_lem_1778 : R L w w' 15 (det_deriv_eq_lem_6 D w δ v) (det_deriv_eq_lem_6 D w' δ v) := by
  unfold det_deriv_eq_lem_6; simp only [map_mul, map_pow, map_prod]
  exact core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_prop_lem_556 (artin_galois_mem_lem_16 (prod_prop_lem_42 _ _ fun i => combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 i i i).1)
    (combinatorics_graph_prop_lem_1304 7 (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 1 2 3).2.2.2))) (combinatorics_graph_prop_lem_1304 4 (combinatorics_graph_eq_lem_1732 hA core_arithmetic_eq_lem_15176)))

lemma combinatorics_graph_iff_lem_514 : R L w w' 2 (matrix_linear_eq_of_mvpoly_poly_lem_4 w v) (matrix_linear_eq_of_mvpoly_poly_lem_4 w' v) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  exact core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_prop_lem_556 (combinatorics_graph_prop_lem_576 hA (by norm_num)
    (combinatorics_graph_prop_lem_844 hA (by norm_num) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 0 0 0).1) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 1 1 1).1))
    (combinatorics_graph_prop_lem_844 hA (by norm_num) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 2 2 2).1) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 3 3 3).1))) (combinatorics_graph_eq_lem_1732 hA core_arithmetic_eq_lem_15176))

lemma abs_iff_lem_180 : MatrixLinearExpansionNs D w v ↔ MatrixLinearExpansionNs D w' v := by
  unfold MatrixLinearExpansionNs
  rw [combinatorics_graph_iff_lem_454 hA (by norm_num) (combinatorics_graph_eq_lem_1272 hA core_arithmetic_eq_lem_15176) (combinatorics_graph_eq_lem_3402 hA core_arithmetic_eq_lem_15176),
    combinatorics_graph_iff_lem_454 hA (by norm_num) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 0 1 0).2.1) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 1 1 1).1),
    combinatorics_graph_iff_lem_454 hA (by norm_num) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 0 1 0).2.1) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 3 3 3).1)]

lemma combinatorics_graph_eq_lem_4742 (hj : combinatoricsGraphDef_558 D δ v ∈ L) : R L w w' 15 (prodDef_92 D w δ v) (prodDef_92 D w' δ v) := by
  unfold prodDef_92
  refine combinatorics_graph_prop_lem_792 (abs_iff_lem_180 hA core_arithmetic_eq_lem_15176) ?_ (combinatorics_graph_prop_lem_792 (witt_subspace_eq_lem_1032 hA (by norm_num) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 0 0 0).1)
    (combinatorics_graph_eq_lem_1732 hA core_arithmetic_eq_lem_15176)) (combinatorics_graph_eq_lem_1778 hA core_arithmetic_eq_lem_15176) (combinatorics_graph_eq_lem_1778 hA core_arithmetic_eq_lem_15176.core_arithmetic_prop_lem_170))
  simp only [map_mul, map_pow, map_prod]
  exact core_arithmetic_le_lem_4722 (by norm_num) (artin_galois_mem_lem_16 (artin_galois_mem_lem_16 (prod_prop_lem_42 _ _ fun i => combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 i i i).1)
    (combinatorics_graph_prop_lem_1304 7 (combinatorics_graph_eq_zero_lem_574 hj))) (combinatorics_graph_prop_lem_1304 3 (combinatorics_graph_eq_lem_1732 hA core_arithmetic_eq_lem_15176)))

end h_step_hyp_31120

lemma combinatorics_graph_prop_lem_86 {L : List F} {w w' : Valuation F Γ} {B : ℕ} {a1 a2 a3 polynomial_rings_le_lem_1128 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 : Γ}
    (r1 : R L w w' B a1 mvpoly_poly_eq_lem_1986) (r2 : R L w w' B a2 polynomial_rings_eq_lem_4406) (matrix_linear_le_lem_238 : R L w w' B a3 polynomial_rings_eq_lem_3516)
    (matrix_linear_le_lem_1950 : R L w w' B polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_690) (h12 : a1 ≤ a2 ↔ mvpoly_poly_eq_lem_1986 ≤ polynomial_rings_eq_lem_4406) (complex_analytic_lt_lem_12 : a3 ≤ polynomial_rings_le_lem_1128 ↔ polynomial_rings_eq_lem_3516 ≤ polynomial_rings_exists_lem_690)
    (h13 : a1 ≤ a3 ↔ mvpoly_poly_eq_lem_1986 ≤ polynomial_rings_eq_lem_3516) (h_step_hyp_27294 : a1 ≤ polynomial_rings_le_lem_1128 ↔ mvpoly_poly_eq_lem_1986 ≤ polynomial_rings_exists_lem_690) (h23 : a2 ≤ a3 ↔ polynomial_rings_eq_lem_4406 ≤ polynomial_rings_eq_lem_3516)
    (h_le_hyp_12202 : a2 ≤ polynomial_rings_le_lem_1128 ↔ polynomial_rings_eq_lem_4406 ≤ polynomial_rings_exists_lem_690) :
    R L w w' B (max (max a1 a2) (max a3 polynomial_rings_le_lem_1128)) (max (max mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) (max polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690)) := by
  refine combinatorics_graph_prop_lem_764 ?_ (combinatorics_graph_prop_lem_764 h12 r1 r2) (combinatorics_graph_prop_lem_764 complex_analytic_lt_lem_12 matrix_linear_le_lem_238 matrix_linear_le_lem_1950)
  have h_eq_hyp_8098 : (max a1 a2 = a2 ∧ max mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 = polynomial_rings_eq_lem_4406) ∨ (max a1 a2 = a1 ∧ max mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 = mvpoly_poly_eq_lem_1986) := by
    by_cases c : a1 ≤ a2
    · exact Or.inl ⟨max_eq_right c, max_eq_right (h12.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (h12.mpr h))⟩
  have h_eq_hyp_1734 : (max a3 polynomial_rings_le_lem_1128 = polynomial_rings_le_lem_1128 ∧ max polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 = polynomial_rings_exists_lem_690) ∨ (max a3 polynomial_rings_le_lem_1128 = a3 ∧ max polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 = polynomial_rings_eq_lem_3516) := by
    by_cases c : a3 ≤ polynomial_rings_le_lem_1128
    · exact Or.inl ⟨max_eq_right c, max_eq_right (complex_analytic_lt_lem_12.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (complex_analytic_lt_lem_12.mpr h))⟩
  rcases h_eq_hyp_8098 with ⟨h1, h_eq_hyp_8490⟩ | ⟨h1, h_eq_hyp_8490⟩ <;> rcases h_eq_hyp_1734 with ⟨h3, h_eq_hyp_9622⟩ | ⟨h3, h_eq_hyp_9622⟩ <;>
    rw [h1, h_eq_hyp_8490, h3, h_eq_hyp_9622] <;> assumption

lemma combinatorics_graph_iff_lem_258 (T E S J : Γ) :
    (T ^ 7 * E ^ 2 / S ^ 5) ^ 7 ≤ (S * E) ^ 6 * J ^ 8 ↔ T ^ 49 * E ^ 8 / S ^ 41 ≤ J ^ 8 := by
  by_cases hE : E = 0
  · subst hE; simp
  by_cases hS : S = 0
  · subst hS; simp
  rw [div_pow, div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hS))),
    div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ hS))]
  have e1 : (T ^ 7 * E ^ 2) ^ 7 = T ^ 49 * E ^ 8 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  have e2 : (S * E) ^ 6 * J ^ 8 * (S ^ 5) ^ 7 = J ^ 8 * S ^ 41 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, show S ^ 41 = S ^ 6 * S ^ (5 * 7) by rw [← pow_add]]
    ac_rfl
  rw [e1, e2, mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 6 hE))]

lemma combinatorics_graph_iff_lem_370 (P J : Γ) : P ^ 6 * J ^ 8 ≤ J ^ 14 ↔ (J = 0 ∨ P ≤ J) := by
  by_cases matrix_eq_zero_lem_168 : J = 0
  · subst matrix_eq_zero_lem_168; simp
  rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add],
    mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 8 matrix_eq_zero_lem_168)),
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]
  simp [matrix_eq_zero_lem_168]

lemma combinatorics_graph_iff_lem_96 (B J : Γ) : B ^ 7 ≤ J ^ 14 ↔ B ≤ J ^ 2 := by
  rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]

lemma combinatorics_graph_iff_lem_42 (A B : Γ) : A ^ 7 ≤ B ^ 7 ↔ A ≤ B := pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

section SumStruct116

variable {K : Type} [Field K] [Algebra K F]
variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}
variable (hA : IsCombinatoricsGraphIffPred22 L w w')
include hA

lemma combinatorics_graph_prop_lem_254 {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ L v) (hj : combinatoricsGraphDef_558 D δ v ∈ L) :
    R L w w' 322 (combinatoricsGraphDef_342 D w δ v) (combinatoricsGraphDef_342 D w' δ v) := by
  have hE := combinatorics_graph_eq_lem_3402 hA core_arithmetic_eq_lem_15176
  have hN := combinatorics_graph_eq_lem_1272 hA core_arithmetic_eq_lem_15176
  have hS := combinatorics_graph_iff_lem_514 hA core_arithmetic_eq_lem_15176
  have matrix_eq_zero_lem_168 := combinatorics_graph_eq_lem_4742 hA core_arithmetic_eq_lem_15176 hj
  have hT := combinatorics_graph_prop_lem_556 (combinatorics_graph_eq_zero_lem_574 (w := w) (w' := w') (core_arithmetic_eq_lem_15176 0 1 0).2.1) (combinatorics_graph_eq_lem_1732 hA core_arithmetic_eq_lem_15176)
  have hB := combinatorics_graph_prop_lem_556 (artin_galois_mem_lem_16 (combinatorics_graph_prop_lem_1304 7 hT) (combinatorics_graph_prop_lem_1304 2 hE)) (combinatorics_graph_prop_lem_1304 5 hS)
  have hSE := artin_galois_mem_lem_16 hS hE
  have hQ := combinatorics_graph_prop_lem_556 (artin_galois_mem_lem_16 (combinatorics_graph_prop_lem_1304 49 hT) (combinatorics_graph_prop_lem_1304 8 hE)) (combinatorics_graph_prop_lem_1304 41 hS)
  unfold combinatoricsGraphDef_342
  refine combinatorics_graph_prop_lem_86 (core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_prop_lem_1304 7 (artin_galois_mem_lem_16 hE hN))) (core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_prop_lem_1304 7 hB))
    (core_arithmetic_le_lem_4722 (by norm_num) (artin_galois_mem_lem_16 (combinatorics_graph_prop_lem_1304 6 hSE) (combinatorics_graph_prop_lem_1304 8 matrix_eq_zero_lem_168))) (core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_prop_lem_1304 14 matrix_eq_zero_lem_168))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [combinatorics_graph_iff_lem_42, combinatorics_graph_iff_lem_42]; exact combinatorics_graph_iff_lem_524 hA (by norm_num) (artin_galois_mem_lem_16 hE hN) hB
  · rw [combinatorics_graph_iff_lem_370, combinatorics_graph_iff_lem_370]; exact or_congr (abs_iff_lem_184 matrix_eq_zero_lem_168) (combinatorics_graph_iff_lem_524 hA (by norm_num) hSE matrix_eq_zero_lem_168)
  · exact combinatorics_graph_iff_lem_524 hA (by norm_num) (combinatorics_graph_prop_lem_1304 7 (artin_galois_mem_lem_16 hE hN)) (artin_galois_mem_lem_16 (combinatorics_graph_prop_lem_1304 6 hSE) (combinatorics_graph_prop_lem_1304 8 matrix_eq_zero_lem_168))
  · exact combinatorics_graph_iff_lem_524 hA (by norm_num) (combinatorics_graph_prop_lem_1304 7 (artin_galois_mem_lem_16 hE hN)) (combinatorics_graph_prop_lem_1304 14 matrix_eq_zero_lem_168)
  · rw [combinatorics_graph_iff_lem_258, combinatorics_graph_iff_lem_258]; exact combinatorics_graph_iff_lem_524 hA (by norm_num) hQ (combinatorics_graph_prop_lem_1304 8 matrix_eq_zero_lem_168)
  · rw [combinatorics_graph_iff_lem_96, combinatorics_graph_iff_lem_96]; exact combinatorics_graph_iff_lem_524 hA (by norm_num) hB (combinatorics_graph_prop_lem_1304 2 matrix_eq_zero_lem_168)

lemma combinatorics_graph_iff_lem_500 {u : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ L u) : IsCombinatoricsGraphExistsPred20 D w u ↔ IsCombinatoricsGraphExistsPred20 D w' u := by
  unfold IsCombinatoricsGraphExistsPred20
  exact exists_congr fun i => combinatorics_graph_iff_lem_454 hA (by norm_num) (combinatorics_graph_eq_lem_1272 hA (core_arithmetic_eq_lem_15176.coreArithmeticDef_2112 i)) (combinatorics_graph_eq_lem_3402 hA core_arithmetic_eq_lem_15176)

lemma combinatorics_graph_prop_lem_660 {u : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ L u) (hj : ∀ i, combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ∈ L) :
    R L w w' 322 (PolynomialRingsNs1248 D w δ u) (PolynomialRingsNs1248 D w' δ u) := by
  unfold PolynomialRingsNs1248
  by_cases h : IsCombinatoricsGraphExistsPred20 D w u
  · have h' := (combinatorics_graph_iff_lem_500 hA core_arithmetic_eq_lem_15176).mp h
    rw [dif_pos h, dif_pos h',
      combinatorics_graph_eq_lem_36 (fun i => combinatorics_graph_iff_lem_454 hA (by norm_num) (combinatorics_graph_eq_lem_1272 hA (core_arithmetic_eq_lem_15176.coreArithmeticDef_2112 i)) (combinatorics_graph_eq_lem_3402 hA core_arithmetic_eq_lem_15176)) h h']
    exact combinatorics_graph_prop_lem_254 hA (core_arithmetic_eq_lem_15176.coreArithmeticDef_2112 _) (hj _)
  · have h' : ¬ IsCombinatoricsGraphExistsPred20 D w' u := fun h' => h ((combinatorics_graph_iff_lem_500 hA core_arithmetic_eq_lem_15176).mpr h')
    rw [dif_neg h, dif_neg h']
    exact core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_prop_lem_1304 14 (combinatorics_graph_prop_lem_844 hA (by norm_num)
      (core_arithmetic_le_lem_4722 (by norm_num : 11 ≤ 15) (combinatorics_graph_eq_lem_3402 hA core_arithmetic_eq_lem_15176))
      (ideal_eq_of_mvpoly_poly_lem_86 hA (by norm_num) _ _ fun k => combinatorics_graph_eq_lem_1778 hA (core_arithmetic_eq_lem_15176.comp (Equiv.swap 0 k)))))

lemma combinatorics_graph_iff_lem_244 {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ L v) (E : F) :
    IsCombinatoricsGraphLtPred2 D w δ q v E ↔ IsCombinatoricsGraphLtPred2 D w' δ q v E := by
  have h2 : ∀ i, (MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i v) ↔ MatrixLinearExpansionNs D w' (coreArithmeticDef_2112 i v)) :=
    fun i => abs_iff_lem_180 hA (core_arithmetic_eq_lem_15176.coreArithmeticDef_2112 i)
  unfold IsCombinatoricsGraphLtPred2
  rw [abs_iff_lem_180 hA core_arithmetic_eq_lem_15176, witt_subspace_eq_lem_1032 hA (by norm_num) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 0 0 0).1) (combinatorics_graph_eq_lem_1732 hA core_arithmetic_eq_lem_15176),
    combinatorics_graph_iff_lem_454 hA (by norm_num) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 0 0 0).1) (combinatorics_graph_eq_lem_1732 hA core_arithmetic_eq_lem_15176),
    witt_subspace_eq_lem_1032 hA (by norm_num) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 2 2 2).1) (combinatorics_graph_eq_lem_1732 hA core_arithmetic_eq_lem_15176),
    witt_subspace_eq_lem_1032 hA (by norm_num) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 3 3 3).1) (combinatorics_graph_eq_lem_1732 hA core_arithmetic_eq_lem_15176)]
  simp only [h2]

omit hA in
lemma combinatorics_graph_prop_lem_1134 {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ L v) {E : F} (hE : IsCombinatoricsGraphLtPred2 D w δ q v E)
    (hm : ∀ x ∈ combinatoricsGraphDef_6 D δ q v, x ∈ L) : R L w w' 2 (w E) (w' E) := by
  rcases hE with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩
  · simp only [map_div₀]
    exact core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_prop_lem_556 (combinatorics_graph_eq_zero_lem_574 (hm _ (by simp [combinatoricsGraphDef_6]))) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 0 0 0).1))
  · simp only [map_div₀]
    exact core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_prop_lem_556 (combinatorics_graph_eq_zero_lem_574 (hm _ (by simp [combinatoricsGraphDef_6]))) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 0 0 0).1))
  · exact core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_eq_zero_lem_574 (hm _ (by simp [combinatoricsGraphDef_6])))

omit hA in
lemma combinatorics_graph_prop_lem_100 {v : Fin 4 → F} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ L v) {E : F} (hE : R L w w' 2 (w E) (w' E)) :
    R L w w' 161 (nu_2 w v E) (nu_2 w' v E) := by
  unfold nu_2; simp only [map_pow, map_div₀, map_mul, map_prod]
  exact core_arithmetic_le_lem_4722 (by norm_num) (combinatorics_graph_prop_lem_1304 7 (combinatorics_graph_prop_lem_556 (artin_galois_mem_lem_16 (combinatorics_graph_prop_lem_1304 2 (prod_prop_lem_42 _ _ fun i =>
    combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 i i i).1)) (combinatorics_graph_prop_lem_1304 7 hE)) (combinatorics_graph_eq_zero_lem_574 (core_arithmetic_eq_lem_15176 0 0 0).1)))

end SumStruct116

section Final

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

lemma artin_galois_ne_zero_lem_90 (w : Valuation F Γ) {v : Fin 4 → F} (abs_sum_le_lem_246 : ∀ i, v i ≠ 0) : norm_le_lem w v ≠ 0 := by
  intro h
  have := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  change w (v 0) ≤ norm_le_lem w v at this
  rw [h] at this
  exact (Valuation.ne_zero_iff w).mpr (abs_sum_le_lem_246 0) (le_zero_iff.mp this)

lemma artin_galois_ne_zero_lem_492 (w : Valuation F Γ) {v : Fin 4 → F} (abs_sum_le_lem_246 : ∀ i, v i ≠ 0)
    (hm : ∃ i j, D (v i / v j) ≠ 0) : tensor_liouville_eq_lem D w v ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hm
  have hpp : pp D w v i j ≠ 0 := by
    unfold pp
    have hom : artinGaloisDef_26 D (v i / v j) ≠ 0 := div_ne_zero hij (div_ne_zero (abs_sum_le_lem_246 i) (abs_sum_le_lem_246 j))
    refine div_ne_zero ?_ (pow_ne_zero _ (artin_galois_ne_zero_lem_90 w abs_sum_le_lem_246))
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (abs_sum_le_lem_246 i) (abs_sum_le_lem_246 j)) (pow_ne_zero _ hom)
  intro h
  apply hpp
  apply le_zero_iff.mp
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))

lemma combinatorics_graph_ne_zero_lem_114 (w : Valuation F Γ) {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) : PolynomialRingsNs1248 D w δ u ≠ 0 := by
  unfold PolynomialRingsNs1248
  split_ifs with h
  · set s := Equiv.swap (1 : Fin 4) h.choose.succ
    have abs_sum_le_lem_246 : ∀ i, coreArithmeticDef_2112 h.choose u i ≠ 0 := fun i => hu.ne _
    have hm : ∃ i j, D (coreArithmeticDef_2112 h.choose u i / coreArithmeticDef_2112 h.choose u j) ≠ 0 := by
      obtain ⟨i, j, hij⟩ := hu.core_arithmetic_exists_lem_1016
      exact ⟨s i, s j, by simpa [coreArithmeticDef_2112, s] using hij⟩
    have matrix_linear_le_lem_662 : coreArithmeticDef_2112 h.choose u 0 + coreArithmeticDef_2112 h.choose u 1 ≠ 0 :=
      hu.off _ _ (s.injective.ne (by decide))
    have p : ∀ i, 0 < w (coreArithmeticDef_2112 h.choose u i) :=
      fun i => pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr (abs_sum_le_lem_246 i))
    have hS : matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 h.choose u) ≠ 0 := by
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4
      exact div_ne_zero (lt_min (lt_of_lt_of_le (p 0) (le_max_left _ _))
        (lt_of_lt_of_le (p 2) (le_max_left _ _))).ne' (artin_galois_ne_zero_lem_90 w abs_sum_le_lem_246)
    have hX : ((w (coreArithmeticDef_2112 h.choose u 0 + coreArithmeticDef_2112 h.choose u 1) / norm_le_lem w (coreArithmeticDef_2112 h.choose u)) ^ 7 *
        tensor_liouville_eq_lem D w (coreArithmeticDef_2112 h.choose u) ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w (coreArithmeticDef_2112 h.choose u) ^ 5) ^ 7 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
        ((Valuation.ne_zero_iff w).mpr matrix_linear_le_lem_662) (artin_galois_ne_zero_lem_90 w abs_sum_le_lem_246))) (pow_ne_zero _ (artin_galois_ne_zero_lem_492 w abs_sum_le_lem_246 hm)))
        (pow_ne_zero _ hS))
    unfold combinatoricsGraphDef_342
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr hX)
      (le_trans (le_max_right _ _) (le_max_left _ _))).ne'
  · exact pow_ne_zero _ (lt_of_lt_of_le (pos_iff_ne_zero.mpr (artin_galois_ne_zero_lem_492 w hu.ne hu.core_arithmetic_exists_lem_1016))
      (le_max_left _ _)).ne'

omit [Field F] in
lemma mem_ofFn' {n : ℕ} (f : Fin n → F) (i : Fin n) : f i ∈ List.ofFn f := by
  simp

lemma combinatorics_graph_lt_lem_346 (u : Fin 4 → F) : ArtinGaloisNs636 D δ (complex_analytic_eq_lem_98 D δ u) u := by
  intro i j k
  unfold complex_analytic_eq_lem_98
  refine ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (mem_ofFn' u i))), ?_, ?_, ?_⟩ <;>
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_ofFn' _ j))
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_ofFn' _ j))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, mem_ofFn' _ k⟩)

lemma combinatorics_graph_mem_lem_322 (u : Fin 4 → F) (i : Fin 3) : combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u) ∈ complex_analytic_eq_lem_98 D δ u :=
  List.mem_append_right _ (mem_ofFn' (fun i => combinatoricsGraphDef_558 D δ (coreArithmeticDef_2112 i u)) i)

lemma combinatorics_graph_lt_lem_170 (L M : List F) : IsPolynomialRingsLePred30 400 L ⊆ IsPolynomialRingsLePred30 400 (L ++ M) := by
  rintro g ⟨e, hb, rfl⟩
  refine ⟨fun j => if h : j.1 < L.length then e ⟨j.1, h⟩ else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hb _
    · simp
  · let f : ℕ → F := fun j => if h : j < L.length then L.get ⟨j, h⟩ ^ e ⟨j, h⟩ else 1
    have h1 : ∏ i, L.get i ^ e i = ∏ i : Fin L.length, f i :=
      Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have h2 : ∏ j : Fin (L ++ M).length, (L ++ M).get j ^
        (if h : j.1 < L.length then e ⟨j.1, h⟩ else 0) = ∏ j : Fin (L ++ M).length, f j :=
      Finset.prod_congr rfl fun j _ => by
        by_cases hj : j.1 < L.length
        · simp [f, hj, List.getElem_append_left hj]
        · simp [f, hj]
    rw [h1, h2, Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range f]
    exact Finset.prod_subset (Finset.range_subset_range.mpr (by simp))
      fun x _ hx => by simp [f, Finset.mem_range.not.mp hx]

end Final

section WittSubspaceWeightsNs4

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

abbrev IsComputableExistsPred186 (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) : List F :=
  complex_analytic_eq_lem_98 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => combinatoricsGraphDef_6 D δ q (u ∘ σ)

lemma combinatorics_graph_exists_lem_456 {u : Fin 4 → F} {w w' : Valuation F Γ} (hA : IsCombinatoricsGraphIffPred22 (IsComputableExistsPred186 D δ q u) w w') (k : Fin 4) :
    (matrixDef_726 D w δ q u k = 0 ∧ matrixDef_726 D w' δ q u k = 0) ∨
      ∃ g ∈ combinatoricsGraphDef_446 D δ q u, matrixDef_726 D w δ q u k = w g ∧ matrixDef_726 D w' δ q u k = w' g := by
  have core_arithmetic_eq_lem_15176 : ArtinGaloisNs636 D δ (IsComputableExistsPred186 D δ q u) u := fun i j k =>
    let h := combinatorics_graph_lt_lem_346 (D := D) (δ := δ) u i j k
    ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2.1, List.mem_append_left _ h.2.2.1,
      List.mem_append_left _ h.2.2.2⟩
  have hm : ∀ (σ : Equiv.Perm (Fin 4)), ∀ x ∈ combinatoricsGraphDef_6 D δ q (u ∘ σ), x ∈ IsComputableExistsPred186 D δ q u :=
    fun σ x hx => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⇑σ, by simp, hx⟩)
  have hP : ∀ c : Equiv.Perm (Fin 4) × F, (c.1 0 = k ∧ IsCombinatoricsGraphLtPred2 D w δ q (u ∘ c.1) c.2) ↔
      (c.1 0 = k ∧ IsCombinatoricsGraphLtPred2 D w' δ q (u ∘ c.1) c.2) :=
    fun c => and_congr_right' (combinatorics_graph_iff_lem_244 hA (core_arithmetic_eq_lem_15176.comp c.1) c.2)
  have hR : R (IsComputableExistsPred186 D δ q u) w w' 161 (matrixDef_726 D w δ q u k) (matrixDef_726 D w' δ q u k) := by
    unfold matrixDef_726
    by_cases h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ IsCombinatoricsGraphLtPred2 D w δ q (u ∘ c.1) c.2
    · have h' := (exists_congr hP).mp h
      rw [dif_pos h, dif_pos h', ← combinatorics_graph_eq_lem_36 hP h h']
      exact combinatorics_graph_prop_lem_100 (core_arithmetic_eq_lem_15176.comp _) (combinatorics_graph_prop_lem_1134 (core_arithmetic_eq_lem_15176.comp _) h.choose_spec.2 (hm _))
    · rw [dif_neg h, dif_neg (fun h' => h ((exists_congr hP).mpr h'))]
      exact Or.inl ⟨rfl, rfl⟩
  rcases hR with h0 | ⟨g, hg, h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, combinatorics_graph_mem_lem_364 (by norm_num) hg, h1, h2⟩

end WittSubspaceWeightsNs4

end CombinatoricsGraphFinalNs

open CombinatoricsGraphFinalNs in
theorem CombinatoricsGraphFinalNs : IsWittSubspaceIffPred4 := by
  intro K F _ _ _ _ _ D u hu w w' δ q
  refine ⟨fun hA => ?_, combinatorics_graph_lt_lem_170 _ _, fun hA k => combinatorics_graph_exists_lem_456 hA k⟩
  obtain ⟨g, hg, h1, h2⟩ := (combinatorics_graph_prop_lem_660 (L := complex_analytic_eq_lem_98 D δ u) hA (combinatorics_graph_lt_lem_346 u) (combinatorics_graph_mem_lem_322 u)).resolve_left
    fun h => combinatorics_graph_ne_zero_lem_114 w hu h.1
  exact ⟨g, combinatorics_graph_mem_lem_364 (by norm_num) hg, h1, h2⟩

end Arithmetic2.LevelSeven
