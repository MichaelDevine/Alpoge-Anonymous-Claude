import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.PolynomialRings.WittSubspaceNs894PolynomialRingsMem
import Proofs.WittSubspace.WittSubspaceNs894IdealNormIdeal

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module

namespace Arithmetic2.WittSubspaceNs904.WittSubspaceNs296

open Arithmetic2.WittSubspaceNs904.WittSubspaceNs894 (artin_galois_mem_lem_24 artin_galois_eq_zero_lem_8 tensor_liouville_eq_zero_lem_2 abs_ne_zero_lem polynomial_rings_ne_zero_lem_4 ideal_norm_ideal_ne_of_fin_place_lem
  ideal_norm_ideal_le_of_fin_place_lem_18)

inductive CoreArithmeticNs156 (k K : Type) (p M c s : ℕ) where
  | unit (u : Fin p → K)
  | small (u : Fin p → K) (x : K)
  | eqn (u : Fin p → K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | const (a : k)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ArtinGaloisNs80 k K} (Δ : PolynomialRingsNs1372 Y) {p : ℕ}
  (D : Fin p → Derivation k K K) (E : Set K) (m : ℕ) (f : Fin (p + 1) → K)

abbrev ArtinGaloisNs2698 : Type := CoreArithmeticNs156 k K p Y.M Δ.count Δ.size

def wittSubspaceDef_988 (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def wittSubspaceDef_620 (j : Fin Δ.count) (b : Fin (Y.M + 1)) (l : Fin Δ.size) : K := wittSubspaceDef_988 Δ j l / Y.x b ^ Δ.deg j

def coreArithmeticDef_68 (u : Fin p → K) (y : K) (i : Fin (p + 1)) : K := (f i / matrixDetDerivDef D u ^ m) ^ Δ.level / y ^ m

def matrixDef_10 : ArtinGaloisNs2698 Δ (p := p) → Option (Fin p → K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ => some u
  | .const _ => none

def CoreArithmeticModelNs : ArtinGaloisNs2698 Δ (p := p) → Prop
  | .unit u => matrixDetDerivDef D u ≠ 0 ∧ ∀ i, u i ∈ E
  | .small u x => matrixDetDerivDef D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ x ≠ 0
  | .eqn u j _ l => matrixDetDerivDef D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ wittSubspaceDef_988 Δ j l ≠ 0
  | .const a => a ≠ 0

open Classical in
def absDef_276 : ArtinGaloisNs2698 Δ (p := p) → Finset K
  | .unit u => Finset.univ.image (coreArithmeticDef_68 Δ D m f u 1) ∪ Finset.univ.image u ∪ Finset.univ.image (fun i => (u i)⁻¹)
  | .small u x => Finset.univ.image (coreArithmeticDef_68 Δ D m f u (x ^ Δ.level))
  | .eqn u j b l => Finset.univ.image (coreArithmeticDef_68 Δ D m f u (wittSubspaceDef_620 Δ j b l ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪ Finset.univ.image (fun l' => wittSubspaceDef_988 Δ j l' / wittSubspaceDef_988 Δ j l)
  | .const _ => ∅

open Classical in
def absDef_82 : ArtinGaloisNs2698 Δ (p := p) → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ j b l => {wittSubspaceDef_620 Δ j b l}
  | .const a => {algebraMap k K a}

open Classical in
def wittSubspaceDef_550 (c : ArtinGaloisNs2698 Δ (p := p)) : Finset K := if CoreArithmeticModelNs Δ D E c then absDef_276 Δ D m f c else ∅

open Classical in
def IsNormAbsSumExistsPred (c : ArtinGaloisNs2698 Δ (p := p)) : Finset K := if CoreArithmeticModelNs Δ D E c then absDef_82 Δ c else {1}

theorem witt_subspace_ne_zero_lem_80 {c : ArtinGaloisNs2698 Δ (p := p)} {u : Fin p → K} (hc : CoreArithmeticModelNs Δ D E c) (hu : matrixDef_10 Δ c = some u) :
    matrixDetDerivDef D u ≠ 0 ∧ ∀ i, u i ∈ E := by
  cases c <;> simp only [matrixDef_10, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [CoreArithmeticModelNs] at hc <;> first | exact hc | exact ⟨hc.1, hc.2.1⟩

theorem witt_subspace_exists_lem_162 {c : ArtinGaloisNs2698 Δ (p := p)} (hc : matrixDef_10 Δ c = none) : ∃ a, c = .const a := by
  cases c <;> simp only [matrixDef_10, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem val_ne_zero_lem_2 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem witt_subspace_mem_lem_168 {O : ValuationSubring K} {a y : K} {e n : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ n ∈ O) : a ∈ O := by
  refine val_ne_zero_lem_2 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero n hy0)]
  exact mul_mem h (pow_mem hy n)

theorem witt_subspace_mem_of_val_lem_4 {O : ValuationSubring K} {c : ArtinGaloisNs2698 Δ (p := p)} {u : Fin p → K} (hc : CoreArithmeticModelNs Δ D E c)
    (hu : matrixDef_10 Δ c = some u) (hA : ∀ a ∈ wittSubspaceDef_550 Δ D E m f c, a ∈ O) (hB : ∀ b ∈ IsNormAbsSumExistsPred Δ D E c, O.valuation b < 1)
    (i : Fin (p + 1)) : f i / matrixDetDerivDef D u ^ m ∈ O := by
  have hA' : ∀ a ∈ absDef_276 Δ D m f c, a ∈ O := by simpa only [wittSubspaceDef_550, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ absDef_82 Δ c, O.valuation b < 1 := by simpa only [IsNormAbsSumExistsPred, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    have hq := hA' (coreArithmeticDef_68 Δ D m f u' 1 i) (by simp [absDef_276])
    exact witt_subspace_mem_lem_168 Δ.witt_subspace_le_lem_176 (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [absDef_82])).le
    have hq := hA' (coreArithmeticDef_68 Δ D m f u' (x ^ Δ.level) i) (by simp [absDef_276])
    exact witt_subspace_mem_lem_168 Δ.witt_subspace_le_lem_176 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' j b l =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    have he0 : wittSubspaceDef_620 Δ j b l ≠ 0 := div_ne_zero hc.2.2 (pow_ne_zero _ (Y.x_ne b))
    have he : wittSubspaceDef_620 Δ j b l ∈ O := (O.valuation_le_one_iff _).mp (hB' _ (by simp [absDef_82])).le
    have hq := hA' (coreArithmeticDef_68 Δ D m f u' (wittSubspaceDef_620 Δ j b l ^ Δ.weight j) i) (by simp [absDef_276])
    exact witt_subspace_mem_lem_168 Δ.witt_subspace_le_lem_176 (pow_mem he _) (pow_ne_zero _ he0) hq
  | const a => simp [matrixDef_10] at hu

theorem witt_subspace_prop_of_val_lem {O : ValuationSubring K} (hk : ∀ a : k, algebraMap k K a ∈ O) {c : ArtinGaloisNs2698 Δ (p := p)}
    (hc : CoreArithmeticModelNs Δ D E c) (hB : ∀ b ∈ IsNormAbsSumExistsPred Δ D E c, O.valuation b < 1) : (matrixDef_10 Δ c).isSome := by
  cases c with
  | const a =>
    exfalso
    have ha : a ≠ 0 := hc
    have hlt : O.valuation (algebraMap k K a) < 1 := hB _ (by simp [IsNormAbsSumExistsPred, hc, absDef_82])
    have hinv : O.valuation (algebraMap k K a)⁻¹ ≤ 1 := by
      rw [← map_inv₀]
      exact (O.valuation_le_one_iff _).mpr (hk a⁻¹)
    have h1 := (O.valuation.one_lt_val_iff (inv_ne_zero ((map_ne_zero (algebraMap k K)).mpr ha))).mpr
      (by rwa [inv_inv])
    exact (not_lt.mpr hinv) h1
  | _ => rfl

theorem artin_galois_ne_zero_lem_574 (h_le_hyp_8554 : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ E) ∧ matrixDetDerivDef D u ≠ 0 ∧ y ≠ 0 ∧ (∀ i, (f i / matrixDetDerivDef D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.MvpolyPolyStruct58 O j x ∧ y = x ^ Δ.weight j)))
    (O : ValuationSubring K) : ∃ c : ArtinGaloisNs2698 Δ (p := p), CoreArithmeticModelNs Δ D E c ∧ (∀ a ∈ wittSubspaceDef_550 Δ D E m f c, a ∈ O) ∧
      ∀ b ∈ IsNormAbsSumExistsPred Δ D E c, O.valuation b < 1 := by
  classical
  by_cases hk : ∀ a : k, algebraMap k K a ∈ O
  swap
  · obtain ⟨a, ha⟩ := not_forall.mp hk
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha (by rw [map_zero]; exact zero_mem O)
    have hgt : 1 < O.valuation (algebraMap k K a) := not_le.mp fun h => ha ((O.valuation_le_one_iff _).mp h)
    have hlt : O.valuation (algebraMap k K a⁻¹) < 1 := by
      rw [map_inv₀]
      exact (O.valuation.one_lt_val_iff ((map_ne_zero (algebraMap k K)).mpr ha0)).mp hgt
    have hV : CoreArithmeticModelNs Δ D E (.const a⁻¹ : ArtinGaloisNs2698 Δ (p := p)) := inv_ne_zero ha0
    refine ⟨.const a⁻¹, hV, ?_, ?_⟩
    · simp [wittSubspaceDef_550, hV, absDef_276]
    · simpa [IsNormAbsSumExistsPred, hV, absDef_82] using hlt
  obtain ⟨u, y, hE, matrix_eq_zero_lem_168, hy0, hq, h_mem_hyp_3830⟩ := h_le_hyp_8554 O hk
  rcases h_mem_hyp_3830 with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, core_arithmetic_eq_lem_15176, hmax⟩, rfl⟩⟩
  · have hV : CoreArithmeticModelNs Δ D E (.unit u : ArtinGaloisNs2698 Δ (p := p)) := ⟨matrix_eq_zero_lem_168, hE⟩
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [wittSubspaceDef_550, hV, ↓reduceIte, absDef_276, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [IsNormAbsSumExistsPred, hV, absDef_82]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.witt_subspace_le_lem_176.ne')
    have hV : CoreArithmeticModelNs Δ D E (.small u x : ArtinGaloisNs2698 Δ (p := p)) := ⟨matrix_eq_zero_lem_168, hE, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [wittSubspaceDef_550, hV, ↓reduceIte, absDef_276, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [IsNormAbsSumExistsPred, hV, absDef_82] using hx
  · have hv' : O.valuation x = O.valuation (wittSubspaceDef_620 Δ j b l) := core_arithmetic_eq_lem_15176
    have h_step_hyp_4904 : wittSubspaceDef_988 Δ j l ≠ 0 := by
      intro h_step_hyp_4904
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from h_step_hyp_4904, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have hV : CoreArithmeticModelNs Δ D E (.eqn u j b l : ArtinGaloisNs2698 Δ (p := p)) := ⟨matrix_eq_zero_lem_168, hE, h_step_hyp_4904⟩
    refine ⟨.eqn u j b l, hV, ?_, ?_⟩
    · simp only [wittSubspaceDef_550, hV, ↓reduceIte, absDef_276, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨l', rfl⟩)
      · refine (O.valuation_le_one_iff _).mp ?_
        have h := (O.valuation_le_one_iff _).mpr (hq i)
        simpa only [coreArithmeticDef_68, map_div₀, map_pow, hv'] using h
      · exact hb i
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simp only [IsNormAbsSumExistsPred, hV, ↓reduceIte, absDef_82, Finset.mem_singleton, forall_eq]
      rw [← hv']
      exact hx

private theorem log_le_lem_968 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

private theorem witt_subspace_le_of_fin_place_lem_76 {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (w : FinitePlace F)
    (u : Fin p → K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : coreArithmeticDef_68 Δ D m f u y i ∈ z.A) (polynomial_rings_eq_lem_774 : w (z.val (coreArithmeticDef_68 Δ D m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (matrix_eq_zero_lem_168 : matrixDetDerivDef D u ∈ z.A) (h_lt_hyp_1466 : matrixDetDerivDef D u ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (matrixDetDerivDef D u)) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = coreArithmeticDef_68 Δ D m f u y i * y ^ m * matrixDetDerivDef D u ^ (m * Δ.level) := by
    simp only [coreArithmeticDef_68, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← artin_galois_eq_zero_lem_8 z hfi, key, artin_galois_mem_lem_24 z (mul_mem hq (pow_mem hy m)) (pow_mem matrix_eq_zero_lem_168 _),
    artin_galois_mem_lem_24 z hq (pow_mem hy m), artin_galois_eq_zero_lem_8 z hy, artin_galois_eq_zero_lem_8 z matrix_eq_zero_lem_168, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (matrixDetDerivDef D u)) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (coreArithmeticDef_68 Δ D m f u y i)) * (w (z.val y) ^ m * w (z.val (matrixDetDerivDef D u)) ^ (m * Δ.level)) := by
        ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (matrixDetDerivDef D u)) ^ (m * Δ.level)) := mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_774 h0
    _ = _ := by ring

open Classical in
theorem artin_galois_prop_of_galois_matrix_lem {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (w : FinitePlace F)
    (c : ArtinGaloisNs2698 Δ (p := p)) (u : Fin p → K) (hc : CoreArithmeticModelNs Δ D E c) (hu : matrixDef_10 Δ c = some u)
    (hA : ∀ a ∈ wittSubspaceDef_550 Δ D E m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ IsNormAbsSumExistsPred Δ D E c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (core_arithmetic_eq_zero_lem_46 : z.val (f 0) ≠ 0)
    (matrix_eq_zero_lem_168 : matrixDetDerivDef D u ∈ z.A) (hJ' : (matrixDetDerivDef D u)⁻¹ ∈ z.A) (hu' : ∀ i, u i ∈ z.A ∧ (u i)⁻¹ ∈ z.A)
    (h_step_hyp_58940 : Δ.ArtinGaloisNs20 z w) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (matrixDetDerivDef D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := ideal_norm_ideal_ne_of_fin_place_lem w
  have h_log_le_hyp_632 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have h_le_hyp_1950 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have h_lt_hyp_1466 : matrixDetDerivDef D u ≠ 0 := (witt_subspace_ne_zero_lem_80 Δ D E hc hu).1
  have h_ideal_hyp_148 : 0 < w (z.val (matrixDetDerivDef D u)) := FinitePlace.pos_iff.2 (polynomial_rings_ne_zero_lem_4 z matrix_eq_zero_lem_168 hJ' h_lt_hyp_1466)
  have hL : Δ.level ≠ 0 := Δ.witt_subspace_le_lem_176.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_le_hyp_2076 : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (matrixDetDerivDef D u)) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤ m * (Real.log (w (z.val (matrixDetDerivDef D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := log_le_lem_968 w (fun i => z.val (f i)) hL core_arithmetic_eq_zero_lem_46 (mul_pos (pow_pos h_ideal_hyp_148 m) (pow_pos h_le_hyp_1950 m)).le h
    rw [Real.log_mul (pow_pos h_ideal_hyp_148 m).ne' (pow_pos h_le_hyp_1950 m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have hA' : ∀ a ∈ absDef_276 Δ D m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [wittSubspaceDef_550, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ absDef_82 Δ c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [IsNormAbsSumExistsPred, hc, ↓reduceIte] using hb)
  cases c with
  | const a => simp [matrixDef_10] at hu
  | unit u' =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply h_lt_hyp_1466
      unfold matrixDetDerivDef
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hw1 : ∀ i, w (z.val (u' i)) = 1 := by
      intro i
      obtain ⟨ha, polynomial_rings_lt_lem_106⟩ := hA' (u' i) (by simp [absDef_276])
      obtain ⟨hb, hb1⟩ := hA' (u' i)⁻¹ (by simp [absDef_276])
      have coeff_ne_zero_of_val_lem : z.val (u' i) ≠ 0 := polynomial_rings_ne_zero_lem_4 z ha hb (hu0 i)
      rw [abs_ne_zero_lem z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 coeff_ne_zero_of_val_lem)] at hb1
      exact le_antisymm polynomial_rings_lt_lem_106 hb1
    have hno : ¬ ∃ i, w (z.val (u' i)) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
    have hS := log_le_lem_968 w (fun i => z.val (f i)) hL core_arithmetic_eq_zero_lem_46 (pow_pos h_ideal_hyp_148 m).le fun i => by
      have hq := hA' (coreArithmeticDef_68 Δ D m f u' 1 i) (by simp [absDef_276])
      refine (witt_subspace_le_of_fin_place_lem_76 Δ D m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) matrix_eq_zero_lem_168 h_lt_hyp_1466).trans ?_
      rw [tensor_liouville_eq_zero_lem_2, map_one, one_pow, mul_one, pow_mul]
    rw [Real.log_pow] at hS
    simp only [hno, ↓reduceIte, sub_zero]
    exact hS
  | small u' x =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [absDef_82])
    have h_le_hyp_15230 := ideal_norm_ideal_le_of_fin_place_lem_18 w hx1
    refine h_le_hyp_2076 fun i => ?_
    have hq := hA' (coreArithmeticDef_68 Δ D m f u' (x ^ Δ.level) i) (by simp [absDef_276])
    refine (witt_subspace_le_of_fin_place_lem_76 Δ D m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2.2) hq.1 hq.2 (hf i)
      matrix_eq_zero_lem_168 h_lt_hyp_1466).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) h_le_hyp_15230 _
    rw [artin_galois_eq_zero_lem_8 z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg h_ideal_hyp_148.le _) _)
  | eqn u' j b l =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, -, h_eq_hyp_6628⟩ := hc
    have he0 : wittSubspaceDef_620 Δ j b l ≠ 0 := div_ne_zero h_eq_hyp_6628 (pow_ne_zero _ (Y.x_ne b))
    obtain ⟨h_step_hyp_44916, he1⟩ := hB' (wittSubspaceDef_620 Δ j b l) (by simp [absDef_82])
    have hg := h_step_hyp_58940 j b l h_eq_hyp_6628 (fun i => hA' (Y.x i / Y.x b) (by simp [absDef_276]))
      (fun l' => hA' (wittSubspaceDef_988 Δ j l' / wittSubspaceDef_988 Δ j l) (by simp [absDef_276])) h_step_hyp_44916 he1
    have hg' : w (z.val (wittSubspaceDef_620 Δ j b l)) ^ Δ.weight j ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level := by
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (zero_lt_one.trans hN1) _)]
      exact hg
    refine h_le_hyp_2076 fun i => ?_
    have hq := hA' (coreArithmeticDef_68 Δ D m f u' (wittSubspaceDef_620 Δ j b l ^ Δ.weight j) i) (by simp [absDef_276])
    have h := witt_subspace_le_of_fin_place_lem_76 Δ D m f z w u' (wittSubspaceDef_620 Δ j b l ^ Δ.weight j) i (pow_mem h_step_hyp_44916 _)
      (pow_ne_zero _ he0) hq.1 hq.2 (hf i) matrix_eq_zero_lem_168 h_lt_hyp_1466
    rw [artin_galois_eq_zero_lem_8 z h_step_hyp_44916, map_pow] at h
    calc _ ≤ w (z.val (matrixDetDerivDef D u')) ^ (m * Δ.level) * (w (z.val (wittSubspaceDef_620 Δ j b l)) ^ Δ.weight j) ^ m := h
      _ ≤ w (z.val (matrixDetDerivDef D u')) ^ (m * Δ.level) *
            (((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) hg' m)
            (pow_nonneg h_ideal_hyp_148.le _)
      _ = _ := by ring

end Arithmetic2.WittSubspaceNs904.WittSubspaceNs296
