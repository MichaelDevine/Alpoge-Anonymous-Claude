module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs2308
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

theorem artin_galois_prop_lem_3028 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem matrix_linear_le_lem_1434 {τ R : Type} [CommRing R] {g : ℕ} (y : τ → R) (hg : 1 ≤ g) : AlgOfSize g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

theorem abelian_heights_exists_lem_134 {ι : Type} [Fintype ι] (b : ι → ℕ) : ∃ g, ∀ i, b i ≤ g :=
  ⟨Finset.univ.sup b, fun i ↦ Finset.le_sup (Finset.mem_univ i)⟩

theorem log_le_lem_946 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

theorem log_eq_lem_230 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) (N : ℕ+) (M : ℕ) :
    Real.log (w.bound (N ^ M)) = M * Real.log (w.bound N) := by
  have hpos : ∀ N' : ℕ+, 0 < w.bound N' := fun N' ↦ lt_of_lt_of_le one_pos ((hL F).2.1 w N' 1).1
  induction M with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    rw [mul_one] at h
    have h1 : w.bound 1 = 1 := by
      have := hpos 1
      nlinarith
    simp [h1]
  | succ M ih =>
    rw [pow_succ, ((hL F).2.1 w _ _).2.1, Real.log_mul (hpos _).ne' (hpos _).ne', ih]
    push_cast
    ring

theorem prod_le_lem_92 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem LogAbsStruct4 (hL : WittSubspaceNs188) (hW : LogAbsStruct2) {k : Type} [Field k] [NumberField k]
    {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) (Y : V.X.IdealSheafData) (l : V.SchemesCurvesNs790) {n : ℕ}
    (h : Fin (q + 1) → Fin n → V.K) (hl : IsLogAbsExistsPred14 Y l) (hh : ∀ i, IsSumIffPred4 Y (𝒜.U i) (h i))
    (N : ℕ+) : ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F)
      (i : Fin (q + 1)), P.pt ∈ (𝒜.U i).1 → P.pt ∉ Y.support → (∀ j, w.norm (P.value_2 (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ j, w.norm (P.value_2 (h i j)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i ↦ hW k V Y l (𝒜.U i) n (h i) s (𝒜.t i) hl (hh i) (𝒜.mvpolyPolyDef_1202 i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hY hb ↦ ?_⟩
  refine (hM i F P w hU hY hb).trans (Real.log_le_log ?_ (prod_le_lem_92 hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

theorem core_arithmetic_mem_lem_502 (hG : SchemesCurvesNs508) {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s)
    (Y : V.X.IdealSheafData) : ∃ (n : ℕ) (h : Fin (q + 1) → ℕ → V.K), (∀ a, ∀ i ≥ n, h a i = 0) ∧
      ∀ a, ∀ m ≥ n, IsSumIffPred4 Y (𝒜.U a) fun i : Fin m ↦ h a i := by
  choose n h h0 hgen using fun a ↦ (hG k V Y).2 (𝒜.U a)
  obtain ⟨n₀, hn₀⟩ := abelian_heights_exists_lem_134 n
  exact ⟨n₀, h, fun a i hi ↦ h0 a i ((hn₀ a).trans hi), fun a m hm ↦ hgen a m ((hn₀ a).trans hm)⟩

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs2308
