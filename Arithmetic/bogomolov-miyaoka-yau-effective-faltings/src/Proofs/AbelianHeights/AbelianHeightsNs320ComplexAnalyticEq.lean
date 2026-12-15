import Proofs.PolynomialRings.EffectiveFormPolynomialRingsLePart3

noncomputable section

namespace Arithmetic2.EffectiveForm.AbelianHeightsNs320

open Module DynamicalSetting Parshin SearchHeights
open scoped Classical

def complex_analytic_eq_lem_98 {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (i j u : ℕ) : k :=
  if u % 2 = 0 then core_arithmetic_prop_lem_2 r x u / x (2 * i) else computable_eq_lem_6 1 (core_arithmetic_prop_lem_2 r x) (u / 2) / computable_eq_lem_6 1 x j

def ArtinGaloisNs1958 {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (m n N : ℕ) (f : k) : Prop :=
  ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * computable_eq_lem_6 1 x j = 0 ∨
    CoreArithmeticNs156 N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * computable_eq_lem_6 1 x j ^ n)) (complex_analytic_eq_lem_98 r x i j)

theorem core_arithmetic_iff_lem_14 {k : Type} [Field k] {r : ℕ} {x : ℕ → k} {m n N : ℕ} :
    MatrixLinearProductsNs r x m n N ↔ ∃ f ≠ (0 : k), ArtinGaloisNs1958 r x m n N f := Iff.rfl

section
variable {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {r : ℕ} {x : ℕ → k} {x' : ℕ → k'}

theorem abelian_heights_le_lem_766 (h : ∀ u < 2 * r, x' u = σ (x u)) (u : ℕ) : core_arithmetic_prop_lem_2 r x' u = σ (core_arithmetic_prop_lem_2 r x u) := by
  unfold core_arithmetic_prop_lem_2
  split_ifs with hu
  · exact h u hu
  · simp

theorem mvpoly_poly_lt_lem_28 (h : ∀ u < 2 * r, x' u = σ (x u)) {j : ℕ} (hj : j ≤ 2 * r) : computable_eq_lem_6 1 x' j = σ (computable_eq_lem_6 1 x j) := by
  cases j with
  | zero => exact (map_one σ).symm
  | succ j => exact h j hj

theorem abelian_heights_eq_lem_762 (h : ∀ u < 2 * r, x' u = σ (x u)) {i j : ℕ} (hi : i < r) (hj : j ≤ 2 * r) :
    complex_analytic_eq_lem_98 r x' i j = σ ∘ complex_analytic_eq_lem_98 r x i j := by
  funext u
  simp only [complex_analytic_eq_lem_98, Function.comp]
  split_ifs
  · rw [map_div₀, abelian_heights_le_lem_766 σ h, h _ (by omega)]
  · rw [map_div₀, mvpoly_poly_lt_lem_28 σ h hj]
    congr 1
    cases u / 2 with
    | zero => exact (map_one σ).symm
    | succ j => exact abelian_heights_le_lem_766 σ h j

theorem abelian_heights_iff_lem_144 (hC : ArtinGaloisStruct430) (h : ∀ u < 2 * r, x' u = σ (x u)) {m n N : ℕ} {f : k} :
    ArtinGaloisNs1958 r x' m n N (σ f) ↔ ArtinGaloisNs1958 r x m n N f := by
  refine forall₂_congr fun i hi => forall₂_congr fun j hj => forall₂_congr fun l hl => ?_
  rw [abelian_heights_eq_lem_762 σ h hi hj, mvpoly_poly_lt_lem_28 σ h hj, h (2 * i) (by omega), h (2 * l + 1) (by omega), ← hC.map σ, ← map_mul,
    map_eq_zero]
  simp only [map_div₀, map_mul, map_pow]

end

theorem abelian_heights_eq_lem_1638 {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : j ≤ 2 * r) :
    computable_eq_lem_6 1 (core_arithmetic_prop_lem_2 r x) j = computable_eq_lem_6 1 x j := by
  cases j with
  | zero => rfl
  | succ j => exact ite_eq_left hj

theorem abelian_heights_eq_zero_lem_108 {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : 2 * r < j) :
    computable_eq_lem_6 1 (core_arithmetic_prop_lem_2 r x) j = 0 := by
  cases j with
  | zero => omega
  | succ j => exact ite_eq_right (by omega)

theorem coeff_eq_zero_of_mvpoly_poly_lem_50 (hP : WittSubspaceNs2.WittSubspaceNs188) (ι : Type) [Finite ι] (a : ι → ArtinGaloisStruct462) : ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra E ArtinGaloisStruct462) (_ : Ext E), ∀ i, ArtinGaloisNs846 E (a i) := by
  have := Fintype.ofFinite ι
  obtain ⟨E, _, _, _, -, h⟩ := (hP.plain ℚ).2.1 (Finset.univ.image a)
  obtain ⟨T, -⟩ := hP.ext E
  exact ⟨E, _, inferInstance, _, T, fun i => h _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩

theorem log_card_sum_le_lem_2 (mvpoly_poly_ideal_mem_lem_34 : Data2.IsFinrankLePred) {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] (T : Ext E)
    {A B C : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ} {a b c p q n e : ℝ} {g : ArtinGaloisStruct462} (hg : ArtinGaloisNs846 E g)
    (hA : T.matrix_linear_eq_lem_60 A = finrank ℚ E * a ∧ Data2.mvpolyPolyDef_48 T A) (hB : T.matrix_linear_eq_lem_60 B = finrank ℚ E * b ∧ Data2.mvpolyPolyDef_48 T B)
    (hC : T.matrix_linear_eq_lem_60 C = finrank ℚ E * c ∧ Data2.mvpolyPolyDef_48 T C)
    (h : ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, Real.log (v g) + p * A v ≤ q * B v + n * C v + e ∧
      (IsNonarchimedean v → Real.log (v g) + p * A v ≤ q * B v + n * C v)) : p * a ≤ q * b + n * c + e := by
  obtain ⟨sum_le_lem_288, s1, s2, -, witt_subspace_eq_lem_3180⟩ := mvpoly_poly_ideal_mem_lem_34 E T
  obtain ⟨g1, g2⟩ := witt_subspace_eq_lem_3180 g hg
  obtain ⟨a1, a2⟩ := s2 A p hA.2
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := s2 B q hB.2
  obtain ⟨c1, c2⟩ := s2 C n hC.2
  obtain ⟨l1, sqrtNormIntegralDef, -⟩ := s1 _ _ g1 a1
  obtain ⟨r1, r2, -⟩ := s1 _ _ mvpoly_poly_eq_lem_1986 c1
  have := (s1 _ _ l1 r1).2.2 e (fun v => (h _).1) fun v => (h _).2 (sum_le_lem_288 v)
  rw [sqrtNormIntegralDef, r2, g2, a2, polynomial_rings_eq_lem_4406, c2, hA.1, hB.1, hC.1] at this
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact le_of_mul_le_mul_left (by linarith) hd

theorem sum_le_lem_770 {ι : Type} [Finite ι] (a : ι → ArtinGaloisStruct462) : 0 ≤ height_2 a :=
  div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

end Arithmetic2.EffectiveForm.AbelianHeightsNs320
