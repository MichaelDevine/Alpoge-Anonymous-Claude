import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308
import Proofs.PolynomialRings.WittSubspaceNs894PolynomialRingsMem
import Proofs.WittSubspace.WittSubspaceNs894IdealNormIdeal
import Proofs.WittSubspace.WittSubspaceNs894WittSubspaceEq

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module

namespace Arithmetic2.WittSubspaceNs904.WittSubspaceNs894

inductive CoreArithmeticNs156 (K L : Type) (n M c s : ℕ) where
  | unit (u : Fin n → L)
  | small (u : Fin n → L) (x : K)
  | eqn (u : Fin n → L) (x : K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | integer (n : ℕ)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ArtinGaloisNs80 k K} (Δ : PolynomialRingsNs1372 Y) (P : AbcStatement.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

abbrev ArtinGaloisNs2698 : Type := CoreArithmeticNs156 K P.K P.n Y.M Δ.count Δ.size

def wittSubspaceDef_988 (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def coreArithmeticDef_68 (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) : K := (f i / ι (P.matrixDetDef_90 u) ^ m) ^ Δ.level / y ^ m

def matrixDef_10 : ArtinGaloisNs2698 Δ P → Option (Fin P.n → P.K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ _ => some u
  | .integer _ => none

def CoreArithmeticModelNs : ArtinGaloisNs2698 Δ P → Prop
  | .unit u => P.matrixDetDef_90 u ≠ 0
  | .small u x => P.matrixDetDef_90 u ≠ 0 ∧ x ≠ 0
  | .eqn u x j _ l => P.matrixDetDef_90 u ≠ 0 ∧ x ≠ 0 ∧ wittSubspaceDef_988 Δ j l ≠ 0
  | .integer _ => True

open Classical in
def absDef_276 : ArtinGaloisNs2698 Δ P → Finset K
  | .unit u => Finset.univ.image (coreArithmeticDef_68 Δ P ι m f u 1) ∪ Finset.univ.image (fun i => ι (u i)) ∪
      Finset.univ.image (fun i => (ι (u i))⁻¹)
  | .small u x => Finset.univ.image (coreArithmeticDef_68 Δ P ι m f u (x ^ Δ.level))
  | .eqn u x j b l => Finset.univ.image (coreArithmeticDef_68 Δ P ι m f u (x ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪
      {x * Y.x b ^ Δ.deg j / wittSubspaceDef_988 Δ j l, wittSubspaceDef_988 Δ j l / (x * Y.x b ^ Δ.deg j)} ∪
      Finset.univ.image (fun l' => wittSubspaceDef_988 Δ j l' / wittSubspaceDef_988 Δ j l)
  | .integer _ => ∅

open Classical in
def absDef_82 : ArtinGaloisNs2698 Δ P → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ x _ _ _ => {x}
  | .integer n => {((n + 2 : ℕ) : K)}

open Classical in
def wittSubspaceDef_550 (c : ArtinGaloisNs2698 Δ P) : Finset K := if CoreArithmeticModelNs Δ P c then absDef_276 Δ P ι m f c else ∅

open Classical in
def IsNormAbsSumExistsPred (c : ArtinGaloisNs2698 Δ P) : Finset K := if CoreArithmeticModelNs Δ P c then absDef_82 Δ P c else {1}

theorem polynomial_rings_ne_zero_lem_134 {c : ArtinGaloisNs2698 Δ P} {u : Fin P.n → P.K} (hc : CoreArithmeticModelNs Δ P c)
    (hu : matrixDef_10 Δ P c = some u) : P.matrixDetDef_90 u ≠ 0 := by
  cases c <;> simp only [matrixDef_10, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [CoreArithmeticModelNs] at hc <;> first | exact hc | exact hc.1

theorem polynomial_rings_exists_lem_624 {c : ArtinGaloisNs2698 Δ P} (hc : matrixDef_10 Δ P c = none) : ∃ n, c = .integer n := by
  cases c <;> simp only [matrixDef_10, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem val_ne_zero_lem_2 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem witt_subspace_mem_lem_168 {O : ValuationSubring K} {a y : K} {e m : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ m ∈ O) : a ∈ O := by
  refine val_ne_zero_lem_2 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero m hy0)]
  exact mul_mem h (pow_mem hy m)

theorem witt_subspace_mem_of_val_lem_4 {O : ValuationSubring K} {c : ArtinGaloisNs2698 Δ P} {u : Fin P.n → P.K} (hc : CoreArithmeticModelNs Δ P c)
    (hu : matrixDef_10 Δ P c = some u) (hA : ∀ a ∈ wittSubspaceDef_550 Δ P ι m f c, a ∈ O)
    (hB : ∀ b ∈ IsNormAbsSumExistsPred Δ P c, O.valuation b < 1) (i : Fin (p + 1)) : f i / ι (P.matrixDetDef_90 u) ^ m ∈ O := by
  have hA' : ∀ a ∈ absDef_276 Δ P ι m f c, a ∈ O := by simpa only [wittSubspaceDef_550, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ absDef_82 Δ P c, O.valuation b < 1 := by simpa only [IsNormAbsSumExistsPred, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    have hq := hA' (coreArithmeticDef_68 Δ P ι m f u' 1 i) (by simp [absDef_276])
    exact witt_subspace_mem_lem_168 Δ.witt_subspace_le_lem_176 (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [absDef_82])).le
    have hq := hA' (coreArithmeticDef_68 Δ P ι m f u' (x ^ Δ.level) i) (by simp [absDef_276])
    exact witt_subspace_mem_lem_168 Δ.witt_subspace_le_lem_176 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' x j b l =>
    simp only [matrixDef_10, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.1
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [absDef_82])).le
    have hq := hA' (coreArithmeticDef_68 Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [absDef_276])
    exact witt_subspace_mem_lem_168 Δ.witt_subspace_le_lem_176 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | integer n => simp [matrixDef_10] at hu

theorem artin_galois_ne_zero_lem_574 [NumberField k] (h_discr_finrank_eq_hyp_2 : ArtinGaloisStruct570) {τ : Fin p → K} (h_step_hyp_26934 : Δ.IsFinPlaceEqZeroPred m τ f)
    {h : P.n = p} {τ₀ : Fin P.n → P.K} {f₀ : Fin (p + 1) → P.K} (hbase : CoreArithmeticValuesNs (k := k) τ f P ι h τ₀ f₀)
    (O : ValuationSubring K) : ∃ c : ArtinGaloisNs2698 Δ P, CoreArithmeticModelNs Δ P c ∧ (∀ a ∈ wittSubspaceDef_550 Δ P ι m f c, a ∈ O) ∧
      ∀ b ∈ IsNormAbsSumExistsPred Δ P c, O.valuation b < 1 := by
  classical
  rcases polynomial_rings_mem_of_val_lem_12 (k := k) O with ⟨n, hn⟩ | hk
  · refine ⟨.integer n, trivial, ?_, ?_⟩
    · simp [wittSubspaceDef_550, CoreArithmeticModelNs, absDef_276]
    · simpa [IsNormAbsSumExistsPred, CoreArithmeticModelNs, absDef_82] using hn
  obtain ⟨u, y, matrix_eq_zero_lem_168, hy0, hq, h_mem_hyp_3830⟩ := h_discr_finrank_eq_hyp_2 k K Y Δ p m τ f P ι h τ₀ f₀ h_step_hyp_26934 hbase O hk
  rcases h_mem_hyp_3830 with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, core_arithmetic_eq_lem_15176, hmax⟩, rfl⟩⟩
  · have hV : CoreArithmeticModelNs Δ P (.unit u) := matrix_eq_zero_lem_168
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
    have hV : CoreArithmeticModelNs Δ P (.small u x) := ⟨matrix_eq_zero_lem_168, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [wittSubspaceDef_550, hV, ↓reduceIte, absDef_276, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [IsNormAbsSumExistsPred, hV, absDef_82] using hx
  · have hxb : Y.x b ^ Δ.deg j ≠ 0 := pow_ne_zero _ (Y.x_ne b)
    have hv' : O.valuation x = O.valuation (wittSubspaceDef_988 Δ j l / Y.x b ^ Δ.deg j) := core_arithmetic_eq_lem_15176
    have hE : wittSubspaceDef_988 Δ j l ≠ 0 := by
      intro hE
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from hE, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have h_le_hyp_5604 : O.valuation (wittSubspaceDef_988 Δ j l / Y.x b ^ Δ.deg j) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (div_ne_zero hE hxb)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv'
      exact h_le_hyp_5604 hv'.symm
    have hV : CoreArithmeticModelNs Δ P (.eqn u x j b l) := ⟨matrix_eq_zero_lem_168, hx0, hE⟩
    have hunit : O.valuation (x * Y.x b ^ Δ.deg j / wittSubspaceDef_988 Δ j l) = 1 := by
      rw [show x * Y.x b ^ Δ.deg j / wittSubspaceDef_988 Δ j l = x / (wittSubspaceDef_988 Δ j l / Y.x b ^ Δ.deg j) by
        field_simp, map_div₀, hv', div_self h_le_hyp_5604]
    refine ⟨.eqn u x j b l, hV, ?_, ?_⟩
    · simp only [wittSubspaceDef_550, hV, ↓reduceIte, absDef_276, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rintro a (((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨l', rfl⟩)
      · exact hq i
      · exact hb i
      · exact (O.valuation_le_one_iff _).mp hunit.le
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [← inv_div, map_inv₀, hunit, inv_one]
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simpa [IsNormAbsSumExistsPred, hV, absDef_82] using hx

end Arithmetic2.WittSubspaceNs904.WittSubspaceNs894
