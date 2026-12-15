import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit
import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmetic2756
import Proofs.CombinatoricsGraph.CoreArithmeticNs2568CombinatoricsGraphMatrixPart2
import Proofs.LinearRecurrence.CoreArithmeticNs2568AbsLe2350
import Proofs.MatrixLinear.CoreArithmeticNs2568AbsLe1148
import Proofs.MatrixLinear.CoreArithmeticNs2568StrMatrixLinearIff

set_option autoImplicit false

namespace PureShimura.CoreArithmeticNs2568
open Matrix
open L (MatrixLinearNs2814)

section h_step_hyp_35242
variable {Γ : Type} [Group Γ]

theorem card_ne_zero_lem_46 (H H₀ L : Subgroup Γ) (s : Finset Γ)
    (hcov : ∀ g ∈ L, ∃ a ∈ s, a⁻¹ * g ∈ H₀) (hH : ∀ g ∈ L, ∀ g' ∈ L, g⁻¹ * g' ∈ H₀ → g⁻¹ * g' ∈ H) :
    H.relIndex L ≠ 0 ∧ H.relIndex L ≤ s.card := by
  classical
  let f : L ⧸ H.subgroupOf L → s := fun q =>
    ⟨(hcov _ (Quotient.out q).2).choose, (hcov _ (Quotient.out q).2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    have e : (hcov _ (Quotient.out q₁).2).choose = (hcov _ (Quotient.out q₂).2).choose := congrArg Subtype.val h
    have h1 := (hcov _ (Quotient.out q₁).2).choose_spec.2
    have h2 := (hcov _ (Quotient.out q₂).2).choose_spec.2
    rw [e] at h1
    have h3 : ((Quotient.out q₁ : L) : Γ)⁻¹ * (Quotient.out q₂ : L) ∈ H₀ := by
      have := H₀.mul_mem (H₀.inv_mem h1) h2
      simpa [mul_assoc] using this
    have h4 := hH _ (Quotient.out q₁).2 _ (Quotient.out q₂).2 h3
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h4)
  haveI : Finite (L ⧸ H.subgroupOf L) := Finite.of_injective f hf
  refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
  have := Nat.card_le_card_of_injective f hf
  simpa [Subgroup.relIndex, Subgroup.index] using this

theorem card_ncard_le_lem_2 {X ι : Type} (A : Set X) (s : Finset ι) (F : ι → X) (h : ∀ y ∈ A, ∃ a ∈ s, F a = y) :
    A.Finite ∧ A.ncard ≤ s.card := by
  classical
  have sub : A ⊆ F '' (s : Set ι) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := h y hy
    exact ⟨a, ha, rfl⟩
  have fin : (F '' (s : Set ι)).Finite := s.finite_toSet.image F
  refine ⟨fin.subset sub, ?_⟩
  calc A.ncard ≤ (F '' (s : Set ι)).ncard := Set.ncard_le_ncard sub fin
    _ ≤ (s : Set ι).ncard := Set.ncard_image_le s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s

def IsNcardAbsExistsPred26 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) : Set X := {y | ∃ q ∈ Q, q • x = y}

theorem ncard_eq_lem_6 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) :
    (IsNcardAbsExistsPred26 Q x).ncard = (MulAction.stabilizer Γ x).relIndex Q := by
  have e1 : MulAction.stabilizer Q x = (MulAction.stabilizer Γ x).subgroupOf Q := by
    ext q
    simp [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  have e2 : MulAction.orbit Q x = IsNcardAbsExistsPred26 Q x := by
    ext y
    simp only [MulAction.mem_orbit_iff, IsNcardAbsExistsPred26, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  rw [← e2, ← MulAction.index_stabilizer, e1]
  rfl

theorem card_le_lem_550 {X α : Type} (P : Set α) (Y : Finset X) (φ : α → X) (hφ : ∀ k ∈ P, φ k ∈ Y)
    (R : α → α → Prop) (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, φ k = φ k' → R k k') (N : ℕ)
    (hN : ∀ k' ∈ P, ∃ T : Finset X, T.card ≤ N ∧ ∀ k ∈ P, R k k' → φ k ∈ T)
    (hY : ∀ y ∈ Y, ∃ k ∈ P, φ k = y) :
    ∃ S : Finset α, (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k') ∧ Y.card ≤ N * S.card := by
  classical
  let Ind : Finset α → Prop := fun S => (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k')
  have bound : ∀ S, Ind S → S.card ≤ Y.card := by
    intro S hS
    refine Finset.card_le_card_of_injOn φ (fun k hk => hφ k (hS.1 k hk)) ?_
    intro k hk k' hk' h
    exact hS.2 k hk k' hk' (hsep k (hS.1 k hk) k' (hS.1 k' hk') h)
  let p : ℕ → Prop := fun m => ∃ S, Ind S ∧ S.card = m
  have p0 : p 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨S, hS, hc⟩ : ∃ S, Ind S ∧ S.card = Nat.findGreatest p Y.card :=
    Nat.findGreatest_spec (P := p) (Nat.zero_le _) p0
  refine ⟨S, hS.1, hS.2, ?_⟩
  have cover : ∀ k ∈ P, ∃ k' ∈ S, R k k' := by
    intro k hk
    by_contra hno
    push_neg at hno
    have h_step_hyp_19120 : k ∉ S := fun h => hno k h (hrefl k hk)
    have hI : Ind (insert k S) := by
      refine ⟨?_, ?_⟩
      · intro k₁ h₁
        rcases Finset.mem_insert.1 h₁ with rfl | h₁
        · exact hk
        · exact hS.1 k₁ h₁
      · intro k₁ h₁ k₂ h₂ hr
        rcases Finset.mem_insert.1 h₁ with e₁ | m₁ <;> rcases Finset.mem_insert.1 h₂ with e₂ | m₂
        · rw [e₁, e₂]
        · subst e₁; exact absurd hr (hno k₂ m₂)
        · subst e₂; exact absurd (hsymm k₁ (hS.1 k₁ m₁) k₂ hk hr) (hno k₁ m₁)
        · exact hS.2 k₁ m₁ k₂ m₂ hr
    have h1 : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem h_step_hyp_19120
    have h2 : S.card + 1 ≤ Nat.findGreatest p Y.card := by
      apply Nat.le_findGreatest
      · rw [← h1]; exact bound _ hI
      · exact ⟨_, hI, h1⟩
    rw [← hc] at h2
    omega
  let T : α → Finset X := fun k' => if h : k' ∈ P then (hN k' h).choose else ∅
  have hT : ∀ k' ∈ S, (T k').card ≤ N := by
    intro k' hk'
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.1
  have sub : Y ⊆ S.biUnion T := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := hY y hy
    obtain ⟨k', hk', hr⟩ := cover k hk
    refine Finset.mem_biUnion.2 ⟨k', hk', ?_⟩
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.2 k hk hr
  calc Y.card ≤ (S.biUnion T).card := Finset.card_le_card sub
    _ ≤ ∑ k' ∈ S, (T k').card := Finset.card_biUnion_le
    _ ≤ ∑ h_step_hyp_47710 ∈ S, N := Finset.sum_le_sum hT
    _ = N * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem card_sum_mem_of_disjoint_lem {X : Type} [DecidableEq X] (W : Finset X) (O : X → Finset X) (hO : ∀ y ∈ W, y ∈ O y ∧ O y ⊆ W)
    (hdis : ∀ y ∈ W, ∀ y' ∈ W, O y = O y' ∨ Disjoint (O y) (O y')) :
    ∑ o ∈ W.image O, o.card = W.card := by
  have e : (W.image O).biUnion id = W := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨o, ⟨y', hy', rfl⟩, hy⟩
      exact (hO y' hy').2 hy
    · intro hy
      exact ⟨O y, ⟨y, hy, rfl⟩, (hO y hy).1⟩
  rw [← Finset.card_biUnion]
  · exact congrArg Finset.card e
  · intro o₁ h₁ o₂ h₂ coeff_ne_zero_of_val_lem
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 h₂
    rcases hdis y₁ hy₁ y₂ hy₂ with h | h
    · exact absurd h coeff_ne_zero_of_val_lem
    · exact h

end h_step_hyp_35242

section h_step_hyp_38876
open Matrix

theorem norm_le_of_prime_lem_100 {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_1682)).trans h2

theorem matrix_linear_lt_of_prime_lem {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime] {c β : ℕ} (h : ConvexMeasureSitesNs2 L (polynomialRingsDef_1212 l) c ((l : ℝ) ^ β)) :
    l = 3 → 0 < β := by
  intro hl
  subst hl
  rcases Nat.eq_zero_or_pos β with h0 | h0
  · exfalso
    subst h0
    obtain ⟨hc, h1⟩ := h
    have h_det_eq_hyp_8 : (matrix_linear_mem_lem_2370 L ℚ_[3]).det =
        Int.castRingHom ℚ_[3] ((Matrix.of fun i j => (L.c i * L.c j).trace : Matrix (Fin n) (Fin n) ℤ).det) := by
      rw [RingHom.map_det]
      congr 1
    have hd : ‖(matrix_linear_mem_lem_2370 L ℚ_[3]).det‖ ≤ 1 := by
      rw [h_det_eq_hyp_8]
      exact Padic.norm_int_le_one _
    have h_step_hyp_42908 : ((3 : ℕ) : ℤ) ^ 1 ∣ (((2 * c).factorial : ℕ) : ℤ) := by
      rw [pow_one]
      exact_mod_cast Nat.dvd_factorial (by norm_num) (by omega : 3 ≤ 2 * c)
    have hf := (Padic.norm_int_le_pow_iff_dvd (p := 3) (((2 * c).factorial : ℕ) : ℤ) 1).2 h_step_hyp_42908
    have hf' : ‖(((2 * c).factorial : ℕ) : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
      simpa using hf
    have core_arithmetic_eq_lem_15176 : (polynomialRingsDef_1212 3).ν (((2 * c).factorial : ℚ_[3]) * (matrix_linear_mem_lem_2370 L ℚ_[3]).det) ≤ (3 : ℝ)⁻¹ := by
      show ‖(((2 * c).factorial : ℚ_[3]) * (matrix_linear_mem_lem_2370 L ℚ_[3]).det)‖ ≤ (3 : ℝ)⁻¹
      rw [norm_mul]
      calc _ ≤ (3 : ℝ)⁻¹ * 1 := mul_le_mul hf' hd (norm_nonneg _) (by norm_num)
        _ = _ := mul_one _
    have : (1 : ℝ) ≤ (3 : ℝ)⁻¹ := by
      have h_eq_hyp_8490 : (1 : ℝ) ≤ (polynomialRingsDef_1212 3).ν (((2 * c).factorial : ℚ_[3]) * (matrix_linear_mem_lem_2370 L ℚ_[3]).det) := by
        simpa using h1
      exact h_eq_hyp_8490.trans core_arithmetic_eq_lem_15176
    norm_num at this
  · exact h0

theorem matrix_linear_prop_of_matrix_lem_142 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : MatrixLinearNs2280 v r A) (hr : r ≤ r') : MatrixLinearNs2280 v r' A := fun i j => (h i j).trans hr

theorem matrix_linear_prop_lem_460 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {x : IsPolynomialRingsEqPred490 n K}
    (h : ConvexMeasureSitesNs v r x) (hr : r ≤ r') : ConvexMeasureSitesNs v r' x := fun i => (h i).trans hr

theorem matrix_linear_prop_lem_680 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x : IsPolynomialRingsEqPred490 n K}
    (h : ConvexMeasureSitesNs v r x) : ConvexMeasureSitesNs v r (-x) := fun i => by rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i

theorem matrix_linear_prop_lem_152 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x y : IsPolynomialRingsEqPred490 n K}
    (h : ConvexMeasureSitesNs v r x) (h' : ConvexMeasureSitesNs v r y) : ConvexMeasureSitesNs v r (x - y) := by
  rw [sub_eq_add_neg]; exact h.add (matrix_linear_prop_lem_680 h')

theorem matrix_linear_prop_of_matrix_lem_268 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {A B : Matrix (Fin n) (Fin n) K}
    (h : MatrixLinearNs2280 v r A) (h' : MatrixLinearNs2280 v r B) : MatrixLinearNs2280 v r (A - B) := fun i => matrix_linear_prop_lem_152 (h i) (h' i)

theorem prime_abs_le_lem_6 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} (hr : 0 ≤ r) : ConvexMeasureSitesNs v r (0 : IsPolynomialRingsEqPred490 n K) :=
  fun i => by rw [Pi.zero_apply, map_zero]; exact hr

theorem matrix_linear_le_of_prime_abs_lem_2 {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) r ≤ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, matrix_linear_prop_of_matrix_lem_142 a2 h⟩, ⟨mvpoly_poly_eq_lem_1986, matrix_linear_prop_of_matrix_lem_142 polynomial_rings_eq_lem_4406 h⟩⟩⟩

theorem matrix_linear_le_of_prime_abs_lem {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime] (h' : IsPolynomialRingsEqPred490 n ℚ_[l]) {r r' : ℝ} (h : |r| ≤ |r'|) :
    CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) h' r ≤ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) h' r' := by
  intro g hg
  obtain ⟨⟨a1, a2⟩, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩⟩ := (Submonoid.mem_units_iff _ _).1 hg
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x m s p q => ?_⟩, ⟨mvpoly_poly_eq_lem_1986, fun i x m s p q => ?_⟩⟩
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := a2 i x m s p q
    exact ⟨y, core_arithmetic_le_lem_1694, y2, matrix_linear_prop_lem_460 h_val_hyp_172 (mul_le_mul_of_nonneg_right h p)⟩
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := polynomial_rings_eq_lem_4406 i x m s p q
    exact ⟨y, core_arithmetic_le_lem_1694, y2, matrix_linear_prop_lem_460 h_val_hyp_172 (mul_le_mul_of_nonneg_right h p)⟩

theorem matrix_linear_mem_lem_202 {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] {g : CoreArithmeticNs1920 n K} {h : IsPolynomialRingsEqPred490 n K}
    (hc : g * ad L K h = ad L K h * g) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hw : ∀ j, ∀ y ∈ wt L h j, g *ᵥ y ∈ wt L h j := by
    intro j y hy
    rw [wt, Module.End.mem_eigenspace_iff] at hy ⊢
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  intro x hx
  have : lo L h i ≤ (lo L h i).comap g.mulVecLin := by
    refine iSup₂_le fun j hj => ?_
    intro y hy
    exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) (hw j y hy)
  exact this hx

theorem matrix_linear_mem_lem_1646 {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] {g : CoreArithmeticNs1920 n K} (hg : MatrixLinearNs2814 L g) {h : IsPolynomialRingsEqPred490 n K}
    (hh : g *ᵥ h = h) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hc : g * ad L K h = ad L K h * g := by
    have := hg h
    rwa [hh] at this
  exact matrix_linear_mem_lem_202 L hc i

theorem matrix_linear_mem_of_prime_lem_4 {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime] (h : IsPolynomialRingsEqPred490 n ℚ_[l]) (r : ℝ)
    (g : PolynomialRingsNs2040 n l) (hG : g ∈ G L ℚ_[l]) (hf : g ∈ abs_exists_lem h) (core_arithmetic_le_lem_4728 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 g.1) (core_arithmetic_le_lem_2850 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (g⁻¹).1) :
    g ∈ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) h r := by
  obtain ⟨hH, _⟩ := Subgroup.mem_inf.1 hG
  obtain ⟨h1, h2⟩ := (Submonoid.mem_units_iff _ _).1 hH
  obtain ⟨f1, f2⟩ := (Submonoid.mem_units_iff _ _).1 hf
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨core_arithmetic_le_lem_4728, fun i x m s p q => ?_⟩, ⟨core_arithmetic_le_lem_2850, fun i x m s p q => ?_⟩⟩
  · refine ⟨g.1 *ᵥ x, matrix_linear_mem_lem_1646 L h1 f1 i x m, ?_, ?_⟩
    · simpa using core_arithmetic_le_lem_4728.suppCoeffDef q zero_le_one p
    · rw [sub_self]; exact prime_abs_le_lem_6 (by positivity)
  · refine ⟨(g⁻¹).1 *ᵥ x, matrix_linear_mem_lem_1646 L h2 f2 i x m, ?_, ?_⟩
    · simpa using core_arithmetic_le_lem_2850.suppCoeffDef q zero_le_one p
    · rw [sub_self]; exact prime_abs_le_lem_6 (by positivity)

theorem matrix_linear_mem_lem_1218 {n : ℕ} {K : Type} [Field K] {S T : Set (CoreArithmeticNs1920 n K)} (hST : T ⊆ S) {g : GL (Fin n) K}
    (hg : g ∈ sum_iff_lem S) : g ∈ sum_iff_lem T := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hg
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST a, Submonoid.centralizer_le hST b⟩

theorem matrix_linear_mem_lem_1620 {n : ℕ} {K : Type} [Field K] {p q : CoreArithmeticNs1920 n K} {g : GL (Fin n) K}
    (hp : g ∈ sum_iff_lem {p}) (hq : g ∈ sum_iff_lem {q}) : g ∈ sum_iff_lem {p, q} := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hp
  obtain ⟨c, d⟩ := (Submonoid.mem_units_iff _ _).1 hq
  rw [Submonoid.mem_centralizer_iff] at a b c d
  refine (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩ <;> rw [Submonoid.mem_centralizer_iff] <;> intro z hz <;>
    rcases hz with rfl | rfl
  · exact a _ rfl
  · exact c _ rfl
  · exact b _ rfl
  · exact d _ rfl

theorem matrix_linear_mem_of_prime_lem_10 {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime] {g : PolynomialRingsNs2040 n l} (hg : g ∈ PolynomialRingsNs1298 L l) :
    g ∈ G L ℚ_[l] ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 g.1 ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (g⁻¹).1 := by
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, _⟩, ⟨mvpoly_poly_eq_lem_1986, _⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact ⟨hG, a1, mvpoly_poly_eq_lem_1986⟩

theorem matrix_linear_mem_of_prime_lem_22 {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime] {r : ℝ} {g : PolynomialRingsNs2040 n l} (hg : g ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) r) :
    g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hg).1

variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}

theorem matrix_linear_le_lem_1432 (d : ArtinGaloisNs1516 L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) : d.P C ≤ d.K' := by
  have hβ := matrix_linear_lt_of_prime_lem L d.ok.1
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  intro g hg
  obtain ⟨h1, h_step_hyp_17136⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
  obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
  obtain ⟨hKr, _⟩ := Subgroup.mem_inf.1 h3
  refine Subgroup.mem_inf.2 ⟨matrix_linear_le_of_prime_abs_lem_2 L ?_ hKr, matrix_linear_le_of_prime_abs_lem L _ ?_ h_step_hyp_17136⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact norm_le_of_prime_lem_100 _ fun h => Nat.mul_pos (by omega) (hβ h)
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_1682 (by omega))

theorem matrix_linear_le_lem_1012 (d : ArtinGaloisNs1516 L l c a β B δ w t) (m : ℕ) (hm : a ≤ m) :
    IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ m)⁻¹ ≤ d.K' := by
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have ha := d.ok.2
  have mvpoly_poly_tot_deg_exists_lem_18 : |((l : ℝ) ^ m)⁻¹| ≤ |((l : ℝ) ^ a)⁻¹| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_1682 hm)
  intro g hg
  refine Subgroup.mem_inf.2 ⟨matrix_linear_le_of_prime_abs_lem_2 L ?_ hg, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact norm_le_of_prime_lem_100 _ fun _ => by omega
  · obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨⟨a1, a2⟩, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
    refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x IsMatrixLinearLePred76 s p q => ⟨x, IsMatrixLinearLePred76, q, ?_⟩⟩, ⟨mvpoly_poly_eq_lem_1986, fun i x IsMatrixLinearLePred76 s p q => ⟨x, IsMatrixLinearLePred76, q, ?_⟩⟩⟩
    · have := a2.suppCoeffDef q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact matrix_linear_prop_lem_460 this (mul_le_mul_of_nonneg_right mvpoly_poly_tot_deg_exists_lem_18 p)
    · have := polynomial_rings_eq_lem_4406.suppCoeffDef q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact matrix_linear_prop_lem_460 this (mul_le_mul_of_nonneg_right mvpoly_poly_tot_deg_exists_lem_18 p)

theorem matrix_linear_mem_lem_2112 (d : ArtinGaloisNs1516 L l c a β B δ w t) (hB : B) (C : ℕ) (k : PolynomialRingsNs2040 n l) (prop_fld_1940 : k ∈ PolynomialRingsNs1298 L l)
    (h_cont_hyp_248 : k ∈ sum_iff_lem {δ.1, w.1}) (h_le_hyp_5810 : k ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹) : k ∈ d.P C := by
  obtain ⟨h_step_hyp_642, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_linear_mem_of_prime_lem_10 L prop_fld_1940
  have hd : k ∈ sum_iff_lem {δ.1} := matrix_linear_mem_lem_1218 (by simp) h_cont_hyp_248
  have hw : k ∈ sum_iff_lem {w.1} := matrix_linear_mem_lem_1218 (by simp) h_cont_hyp_248
  obtain ⟨_, core_arithmetic_exists_lem_718, h_le_hyp_7358⟩ := d.ww.2.2 k h_step_hyp_642
  obtain ⟨sum_exists_lem_330, h_step_hyp_43412⟩ := Subgroup.mem_inf.1 (core_arithmetic_exists_lem_718 hd)
  have he : k ∈ sum_iff_lem {d.e} := h_le_hyp_7358 hB (Subgroup.mem_inf.2 ⟨hw, sum_exists_lem_330⟩)
  have hx : d.x - d.e *ᵥ d.x = 0 := by rw [(d.ty.1.two hB).1, sub_self]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2
    ⟨h_le_hyp_5810, matrix_linear_mem_lem_1620 he hw⟩, ?_⟩, matrix_linear_mem_of_prime_lem_4 L _ _ k h_step_hyp_642 sum_exists_lem_330 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850⟩, matrix_linear_mem_of_prime_lem_4 L _ _ k h_step_hyp_642 h_step_hyp_43412 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850⟩
  rw [hx]
  exact (Submonoid.mem_units_iff _ _).2 ⟨Matrix.mulVec_zero _, Matrix.mulVec_zero _⟩

end h_step_hyp_38876

section h_step_hyp_61532
open Matrix

theorem matrix_eq_lem_2430 {n : ℕ} {K : Type} [Field K] {A B : CoreArithmeticNs1920 n K} (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun u => by simpa [Matrix.toLin'_apply] using h u)

theorem matrix_linear_eq_lem_14070 {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] (x y : IsPolynomialRingsEqPred490 n K) :
    ad L K (x - y) = ad L K x - ad L K y := by
  simp only [ad, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem matrix_linear_eq_zero_lem_1508 {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] : ad L K (0 : IsPolynomialRingsEqPred490 n K) = 0 := by
  simp [ad]

theorem matrix_linear_eq_lem_12032 {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] {z : CoreArithmeticNs1920 n K} (hz : z ∈ cen L K) (y : IsPolynomialRingsEqPred490 n K) :
    ad L K (z *ᵥ y) = z * ad L K y := by
  apply matrix_eq_lem_2430
  intro u
  calc ad L K (z *ᵥ y) *ᵥ u = -(ad L K u *ᵥ (z *ᵥ y)) := PureShimura.L.matrix_eq_lem_1910 (L := L) _ _
    _ = -((ad L K u * z) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = -((z * ad L K u) *ᵥ y) := by rw [hz u]
    _ = -(z *ᵥ (ad L K u *ᵥ y)) := by rw [Matrix.mulVec_mulVec]
    _ = -(z *ᵥ (-(ad L K y *ᵥ u))) := by rw [PureShimura.L.matrix_eq_lem_1910 (L := L) u y]
    _ = (z * ad L K y) *ᵥ u := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem disjoint_prop_of_prime_lem {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime] (h : IsPolynomialRingsEqPred490 n ℚ_[l]) {i : ℤ} (hi : i < 0) :
    Disjoint (wt L h 0) (lo L h i) := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L ℚ_[l] h).mulVecLin
  have d0 := ind.disjoint_biSup (x := (0 : ℚ_[l])) (y := {μ | μ ≠ 0}) (by simp)
  have e0 : wt L h 0 = Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin (0 : ℚ_[l]) := by
    simp [wt]
  rw [e0]
  refine d0.mono_right (iSup₂_le fun j hj => ?_)
  have hj0 : ((j : ℤ) : ℚ_[l]) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℚ_[l] | μ ≠ 0}) => Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin μ) _ hj0

theorem matrix_linear_eq_lem_12398 {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K)
    {z : CoreArithmeticNs1920 n K} (hz : z ∈ cen L K) : g.1 * z = z * g.1 ∧ (g⁻¹).1 * z = z * (g⁻¹).1 := by
  obtain ⟨_, hc⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hc
  rw [Submonoid.mem_centralizer_iff] at a b
  exact ⟨(a z hz).symm, (b z hz).symm⟩

variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}

theorem matrix_linear_eq_zero_lem_670 (d : ArtinGaloisNs1516 L l c a β B δ w t) :
    ad L ℚ_[l] d.x * (1 - d.e₁) = 0 ∧ ad L ℚ_[l] d.h' * d.e₁ = 0 ∧ d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := by
  obtain ⟨ce, complexAnalyticDef_42, _, ex, artin_galois_eq_lem_8148⟩ := d.cut
  have c1 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
    conv_lhs => rw [← ex]
    exact matrix_linear_eq_lem_12032 L ce _
  have c2 : d.e₁ * ad L ℚ_[l] d.h' = 0 := by
    rw [← matrix_linear_eq_lem_12032 L ce, artin_galois_eq_lem_8148, matrix_linear_eq_zero_lem_1508]
  refine ⟨?_, ?_, ce _⟩
  · rw [c1, ce, mul_assoc, mul_sub, mul_one, complexAnalyticDef_42, sub_self, mul_zero]
  · rw [← ce, c2]

theorem matrix_linear_eq_lem_5122 (d : ArtinGaloisNs1516 L l c a β B δ w t) (hB : B) :
    t.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (t⁻¹).1 * (1 - d.e₁) = 1 - d.e₁ := by
  have h1 : t.1 * (1 - d.e₁) = 1 - d.e₁ := by
    apply matrix_eq_lem_2430
    intro u
    rw [← Matrix.mulVec_mulVec, show (t : CoreArithmeticNs1920 n ℚ_[l]) = d.t₀.1 from congrArg Units.val (d.tt.2.1 hB)]
    have hw : (1 - d.e₁) *ᵥ u ∈ wt L d.x 0 := by
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, (matrix_linear_eq_zero_lem_670 d).1, Matrix.zero_mulVec]
    rw [d.tt.2.2 0 _ hw]
    simp
  refine ⟨h1, ?_⟩
  calc (t⁻¹).1 * (1 - d.e₁) = (t⁻¹).1 * (t.1 * (1 - d.e₁)) := by rw [h1]
    _ = 1 - d.e₁ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem matrix_linear_exists_of_abs_lem_16 (d : ArtinGaloisNs1516 L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) (q p : CoreArithmeticNs1920 n ℚ_[l])
    (hpe : p * d.e₁ = d.e₁ * p) (hpq : p * (1 - d.e₁) = q * (1 - d.e₁)) (hp1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 p)
    (hq : ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) s x →
      ∃ y ∈ lo L d.h' i, ConvexMeasureSitesNs (polynomialRingsDef_1212 l) s y ∧ ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (|((l : ℝ) ^ (a + C * β))⁻¹| * s) (q *ᵥ x - y)) :
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) s x →
      ∃ y ∈ lo L d.h' i, ConvexMeasureSitesNs (polynomialRingsDef_1212 l) s y ∧ ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (|((l : ℝ) ^ a)⁻¹| * s) (p *ᵥ x - y) := by
  intro i x hx s hs hxs
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  obtain ⟨_, h_step_hyp_9068, ce⟩ := matrix_linear_eq_zero_lem_670 d
  have CoreArithmeticNs3744 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) (1 - d.e₁) := matrix_linear_prop_of_matrix_lem_268 (matrix_linear_prop_of_matrix_lem_142 mvpoly_poly_matrix_le_lem_16 (one_le_pow₀ val_fld_1682)) d.IsMvpolyPolyCardExistsPred10.2.2.1
  have c1 : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hx₁ : (1 - d.e₁) *ᵥ x ∈ lo L d.h' i := matrix_linear_mem_lem_202 L c1 i x hx
  have h_step_hyp_62890 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β * s) ((1 - d.e₁) *ᵥ x) := CoreArithmeticNs3744.suppCoeffDef hxs (by positivity) hs
  obtain ⟨y₁, hy₁, _, h_step_hyp_9022⟩ := hq i _ hx₁ _ (by positivity) h_step_hyp_62890
  have key : |((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s) ≤ ((l : ℝ) ^ a)⁻¹ * s := by
    rw [abs_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [pow_add, mul_inv, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ val_fld_1682 (by nlinarith)
  have hq₁ : q *ᵥ ((1 - d.e₁) *ᵥ x) = p *ᵥ x - d.e₁ *ᵥ (p *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hpq, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpe]
  refine ⟨p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁), ?_, ?_, ?_⟩
  · have e : p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁) = d.e₁ *ᵥ (p *ᵥ x) + y₁ := by
      rw [hq₁]; abel
    rw [e]
    refine add_mem ?_ hy₁
    have polynomial_rings_lt_lem_158 : ∀ z, d.e₁ *ᵥ z ∈ wt L d.h' 0 := by
      intro z
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, h_step_hyp_9068, Matrix.zero_mulVec]
    by_cases hi : 0 ≤ i
    · exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L d.h' j) 0 hi) (polynomial_rings_lt_lem_158 _)
    · have m1 : d.e₁ *ᵥ x ∈ lo L d.h' i := matrix_linear_mem_lem_202 L ce i x hx
      have h0 : d.e₁ *ᵥ x = 0 :=
        (Submodule.disjoint_def.1 (disjoint_prop_of_prime_lem L d.h' (by omega : i < 0))) _ (polynomial_rings_lt_lem_158 x) m1
      have : d.e₁ *ᵥ (p *ᵥ x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hpe, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [this]
      exact zero_mem _
  · refine matrix_linear_prop_lem_152 (by simpa using hp1.suppCoeffDef hxs zero_le_one hs) (matrix_linear_prop_lem_460 h_step_hyp_9022 (key.trans ?_))
    exact mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_1682))
  · rw [sub_sub_cancel]
    refine matrix_linear_prop_lem_460 h_step_hyp_9022 (key.trans ?_)
    rw [abs_of_nonneg (by positivity)]

theorem matrix_linear_mem_lem_256 (d : ArtinGaloisNs1516 L l c a β B δ w t) (hB : B) (C : ℕ) (hC : 1 ≤ C) (q : PolynomialRingsNs2040 n l) (hq : q ∈ d.P C)
    (h3 : t⁻¹ * q * t ∈ PolynomialRingsNs1298 L l) : t⁻¹ * q * t ∈ d.K' := by
  obtain ⟨h_dvd_hyp_36, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_linear_mem_of_prime_lem_10 L h3
  have h_le_hyp_7066 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 d.tt.1).1
  obtain ⟨h1, h_eq_hyp_3408⟩ := Subgroup.mem_inf.1 hq
  have h_mem_hyp_362 : q ∈ G L ℚ_[l] := by
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h_eq_hyp_9622, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨h4, _⟩ := Subgroup.mem_inf.1 h_eq_hyp_9622
    exact matrix_linear_mem_of_prime_lem_22 L h4
  obtain ⟨⟨_, core_arithmetic_exists_lem_182⟩, ⟨_, matrix_linear_ne_zero_lem_334⟩⟩ := (Submonoid.mem_units_iff _ _).1 h_eq_hyp_3408
  obtain ⟨h_step_hyp_25996, h_step_hyp_18042⟩ := matrix_linear_eq_lem_5122 d hB
  obtain ⟨h_step_hyp_25178, h_step_hyp_48886⟩ := matrix_linear_eq_lem_12398 L h_mem_hyp_362 d.cut.1
  obtain ⟨h_step_hyp_16740, val_le_of_mvpoly_poly_lem_12⟩ := matrix_linear_eq_lem_12398 L h_dvd_hyp_36 d.cut.1
  have polynomialRingsDef_124 : ∀ M : CoreArithmeticNs1920 n ℚ_[l], M * d.e₁ = d.e₁ * M → M * (1 - d.e₁) = (1 - d.e₁) * M := by
    intro M hM
    rw [mul_sub, sub_mul, mul_one, one_mul, hM]
  refine Subgroup.mem_inf.2 ⟨h3, (Submonoid.mem_units_iff _ _).2 ⟨⟨core_arithmetic_le_lem_4728, ?_⟩, ⟨core_arithmetic_le_lem_2850, ?_⟩⟩⟩
  · refine matrix_linear_exists_of_abs_lem_16 d C hC q.1 _ h_step_hyp_16740 ?_ core_arithmetic_le_lem_4728 core_arithmetic_exists_lem_182
    rw [Units.val_mul, Units.val_mul, mul_assoc, h_step_hyp_25996, mul_assoc, polynomialRingsDef_124 _ h_step_hyp_25178, ← mul_assoc, h_step_hyp_18042]
  · have e : (t⁻¹ * q * t)⁻¹ = t⁻¹ * q⁻¹ * t := by group
    rw [e] at core_arithmetic_le_lem_2850 val_le_of_mvpoly_poly_lem_12 ⊢
    refine matrix_linear_exists_of_abs_lem_16 d C hC (q⁻¹).1 _ val_le_of_mvpoly_poly_lem_12 ?_ core_arithmetic_le_lem_2850 matrix_linear_ne_zero_lem_334
    rw [Units.val_mul, Units.val_mul, mul_assoc, h_step_hyp_25996, mul_assoc, polynomialRingsDef_124 _ h_step_hyp_48886, ← mul_assoc, h_step_hyp_18042]

end h_step_hyp_61532

section h_step_hyp_9662
open Matrix

theorem matrix_linear_prop_of_prime_norm_lem {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime] (x : IsPolynomialRingsEqPred490 n ℚ_[l]) (hx : MatrixLinearNs2588 L 2 x)
    (M : CoreArithmeticNs1920 n ℚ_[l]) (lam : ℤ → ℚ_[l]) (hM : ∀ i, ∀ y ∈ wt L x i, M *ᵥ y = lam i • y)
    (π : ℤ → CoreArithmeticNs1920 n ℚ_[l])
    (hπ : ∀ i j, ∀ y ∈ wt L x j, (j ∈ ({i} : Set ℤ) → π i *ᵥ y = y) ∧ (j ∉ ({i} : Set ℤ) → π i *ᵥ y = 0))
    (R B₀ : ℝ) (hR : ∀ i : ℤ, -2 ≤ i → i ≤ 2 → ‖lam i‖ ≤ R) (hB : ∀ i, MatrixLinearNs2280 (polynomialRingsDef_1212 l) B₀ (π i))
    (h_step_hyp_14068 : 0 ≤ R) (hB0 : 0 ≤ B₀) : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (R * B₀) M := by
  have hx' : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x i) = ⊤ := hx
  let T : CoreArithmeticNs1920 n ℚ_[l] := ∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i
  have hT : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), ∀ y ∈ wt L x j, T *ᵥ y = lam j • y := by
    intro j hj y hy
    simp only [T, Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [Finset.sum_eq_single j]
    · rw [(hπ j j y hy).1 rfl]
    · intro i _ hij
      rw [(hπ i j y hy).2 (by simpa using fun h => hij h.symm), smul_zero]
    · intro hj'
      exfalso
      apply hj'
      simp only [Set.mem_Icc] at hj
      simp only [Finset.mem_Icc]
      push_cast at hj
      omega
  have key : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x j ≤ LinearMap.ker (M.mulVecLin - T.mulVecLin) := by
    intro j hj y hy
    simp [LinearMap.mem_ker, hM j y hy, hT j hj y hy]
  have hle := iSup₂_le key
  rw [hx'] at hle
  have core_arithmetic_eq_lem_7230 : M = T := matrix_eq_lem_2430 fun y => by
    have := hle (Submodule.mem_top (x := y))
    simpa [LinearMap.mem_ker, sub_eq_zero] using this
  rw [core_arithmetic_eq_lem_7230]
  intro p q
  show (polynomialRingsDef_1212 l).ν ((∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i) p q) ≤ R * B₀
  rw [Matrix.sum_apply]
  refine sum_le_lem_10 _ (mul_nonneg h_step_hyp_14068 hB0) fun i hi => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  exact mul_le_mul (hR i h1 h2) (hB i p q) (AbsoluteValue.nonneg _ _) h_step_hyp_14068

theorem matrix_linear_eq_lem_4734 {n : ℕ} {K : Type} [Field K] {M : GL (Fin n) K} {y : IsPolynomialRingsEqPred490 n K} {lam : K} (val_fld_4140 : lam ≠ 0)
    (h : M.1 *ᵥ y = lam • y) : (M⁻¹).1 *ᵥ y = lam⁻¹ • y := by
  have e : (M⁻¹).1 *ᵥ (M.1 *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  calc (M⁻¹).1 *ᵥ y = lam⁻¹ • (lam • ((M⁻¹).1 *ᵥ y)) := by rw [smul_smul, inv_mul_cancel₀ val_fld_4140, one_smul]
    _ = lam⁻¹ • y := by rw [e]

theorem prime_prop_lem_36 (h_step_hyp_28488 : IsFinrankEqPred26) (c : ℕ) : ∃ IsLogSumLePred8 : ℕ, ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : PolynomialRingsNs2040 n l) (d : ArtinGaloisNs1516 L l c a β B δ w t), B → AbelianHeightsNs314 (polynomialRingsDef_1212 l) ((l : ℝ) ^ (2 * a + IsLogSumLePred8 * β)) t := by
  obtain ⟨IsLogSumLePred8, hG⟩ := h_step_hyp_28488 c
  refine ⟨IsLogSumLePred8, fun n L l _ a β B δ w t d hB => ?_⟩
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have norm_le_lem_26 : 2 ≤ c := by have := d.ok.1.1; omega
  have h_step_hyp_30096 := hG n L ℚ_[l] (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : MatrixLinearNs2588 L 2 d.x := d.ty.1.sum_prop_of_coeff_lem.2.1
  have hxc : MatrixLinearNs2588 L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) d.x := d.IsMvpolyPolyCardExistsPred10.1 d.x (by simp)
  choose π _ h_dvd_hyp_116 hπ using fun i : ℤ => h_step_hyp_30096 d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ IsLogSumLePred8 := by positivity
  have h_step_hyp_14068 : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + IsLogSumLePred8 * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ IsLogSumLePred8 := by
    rw [← pow_mul, ← pow_add, mul_comm β IsLogSumLePred8]
  rw [d.tt.2.1 hB, e2]
  refine ⟨matrix_linear_prop_of_prime_norm_lem L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ h_dvd_hyp_116 h_step_hyp_14068 hB0,
    matrix_linear_prop_of_prime_norm_lem L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ h_dvd_hyp_116 h_step_hyp_14068 hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ val_fld_1682 (by push_cast; nlinarith)
  · intro i y hy
    exact matrix_linear_eq_lem_4734 (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ val_fld_1682 (by push_cast; nlinarith)

end h_step_hyp_9662

section h_step_hyp_9410
open Matrix

theorem matrix_linear_mem_of_submodule_lem_76 {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K) {c : ℕ}
    {V : Submodule K (IsPolynomialRingsEqPred490 n K)} {h : IsPolynomialRingsEqPred490 n K} {r : ℝ} {u : GL (Fin n) K} (hu : CoreArithmeticNs1252 L v c V h r u) : u ∈ IsSubmoduleAbsExistsPred80 L K := by
  obtain ⟨s, _, rfl, hs⟩ := hu
  refine (IsSubmoduleAbsExistsPred80 L K).list_prod_mem fun g hg => Subgroup.subset_closure ?_
  obtain ⟨y, _, _, hy⟩ := hs g hg
  exact ⟨y, hy⟩

theorem matrix_linear_mem_lem_1164 {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K]
    (hE : ∀ y g (k : GL (Fin n) K), WittSubspaceNs304 L y g → MatrixLinearNs2814 L k.1 → WittSubspaceNs304 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (m : GL (Fin n) K) (hm : MatrixLinearNs2814 L m.1) : ∀ g ∈ IsSubmoduleAbsExistsPred80 L K, m * g * m⁻¹ ∈ IsSubmoduleAbsExistsPred80 L K := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy⟩ := hx
    exact Subgroup.subset_closure ⟨_, hE y x m hy hm⟩
  | one => simp only [mul_one, mul_inv_cancel]; exact one_mem _
  | mul x y _ _ hx hy =>
    have e : m * (x * y) * m⁻¹ = (m * x * m⁻¹) * (m * y * m⁻¹) := by group
    rw [e]
    exact mul_mem hx hy
  | inv x _ hx =>
    have e : m * x⁻¹ * m⁻¹ = (m * x * m⁻¹)⁻¹ := by group
    rw [e]
    exact inv_mem hx

theorem matrix_linear_le_lem_1122 {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) : MatrixLinearNs2814 L g.1 :=
  ((Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hg).1).1

end h_step_hyp_9410

section h_step_hyp_20002
variable {Γ : Type} [Group Γ]

theorem matrix_linear_iff_lem_578 (A ComplexAnalyticNs18 L : Subgroup Γ) (hL : L ≤ A) : (A ⊓ ComplexAnalyticNs18).relIndex L = ComplexAnalyticNs18.relIndex L := by
  rw [← Subgroup.relIndex_inf_mul_relIndex A ComplexAnalyticNs18 L, Subgroup.relIndex_eq_one.2 (inf_le_right.trans hL), one_mul]

theorem matrix_linear_iff_lem_186 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) {y z : X} (h : z ∈ IsNcardAbsExistsPred26 Q y) :
    ∀ w, w ∈ IsNcardAbsExistsPred26 Q z ↔ w ∈ IsNcardAbsExistsPred26 Q y := by
  obtain ⟨q, hq, rfl⟩ := h
  intro w
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q, Q.mul_mem hq' hq, by rw [mul_smul]⟩
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q⁻¹, Q.mul_mem hq' (Q.inv_mem hq), by rw [mul_smul, inv_smul_smul]⟩

theorem matrix_linear_exists_lem_758 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (y : X) : y ∈ IsNcardAbsExistsPred26 Q y :=
  ⟨1, Q.one_mem, one_smul _ _⟩

theorem matrix_linear_prop_lem_2154 (H PolynomialRingsNs1298 PolynomialRingsNs988 h_step_hyp_43562 P h_step_hyp_53314 : Subgroup Γ) (t : Γ) (CoreArithmeticNs3170 : Γ → Prop) (R : Γ → Γ → Prop)
    (A CombinatoricsGraphNs734 ConvexMeasureNs918 ArtinGaloisNs2224 WittSubspaceWeightNs10 : ℕ) (hA : 0 < A)
    (hHK : H ≤ PolynomialRingsNs1298) (h_step_hyp_35220 : P ≤ H) (h_le_hyp_6272 : t ∈ PolynomialRingsNs988) (h_ne_hyp_420 : h_step_hyp_43562 ≤ PolynomialRingsNs1298) (h_le_hyp_6208 : h_step_hyp_43562 ≤ PolynomialRingsNs988)
    (h_mem_hyp_392 : ∀ g ∈ PolynomialRingsNs1298, g ∈ PolynomialRingsNs988 → g ∈ h_step_hyp_43562)
    (h_exists_hyp_268 : ∀ k ∈ P, ∃ m ∈ h_step_hyp_43562, ∃ u, CoreArithmeticNs3170 u ∧ (m * u * t)⁻¹ * (k * t) ∈ H)
    (hgu : ∀ u, CoreArithmeticNs3170 u → u ∈ h_step_hyp_53314) (hconj : ∀ m ∈ h_step_hyp_43562, ∀ g ∈ h_step_hyp_53314, m * g * m⁻¹ ∈ h_step_hyp_53314)
    (h_step_hyp_40428 : ∀ u, CoreArithmeticNs3170 u →
      A ≤ CombinatoricsGraphNs734 * PolynomialRingsNs1298.relIndex (PolynomialRingsNs988 ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ∧
      (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom).relIndex (PolynomialRingsNs988 ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ≤ ConvexMeasureNs918)
    (h_step_hyp_55818 : ∀ S : Subgroup Γ, S ≤ PolynomialRingsNs988 → h_step_hyp_43562.relIndex S ≠ 0 → S.relIndex h_step_hyp_43562 ≠ 0 →
      S.relIndex (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom) * h_step_hyp_43562.relIndex S =
        S.relIndex h_step_hyp_43562 * (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom).relIndex S)
    (Y : Finset (Γ ⧸ H)) (hY : ∀ y, y ∈ Y ↔ ∃ k ∈ P, ((k * t : Γ) : Γ ⧸ H) = y)
    (witt_subspace_eq_lem_3180 : Finset Γ) (h_card_le_hyp_114 : witt_subspace_eq_lem_3180.card ≤ ArtinGaloisNs2224) (h_le_hyp_1842 : ∀ a ∈ witt_subspace_eq_lem_3180, a ∈ h_step_hyp_43562) (h_exists_hyp_112 : ∀ m ∈ h_step_hyp_43562, ∃ a ∈ witt_subspace_eq_lem_3180, a⁻¹ * m ∈ P)
    (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, ((k * t : Γ) : Γ ⧸ H) = ((k' * t : Γ) : Γ ⧸ H) → R k k')
    (hN1 : ∀ k' ∈ P, ∃ T : Finset (Γ ⧸ H), T.card ≤ WittSubspaceWeightNs10 ∧ ∀ k ∈ P, R k k' → ((k * t : Γ) : Γ ⧸ H) ∈ T)
    (mvpoly_poly_submodule_exists_lem_6 : ∀ k ∈ P, ∃ g ∈ h_step_hyp_53314, t⁻¹ * g * k * t ∈ H) :
    ∃ V : Finset (Γ ⧸ H), ∃ S : Finset Γ, (∀ k ∈ h_step_hyp_43562, ∀ o ∈ V, k • o ∈ V) ∧
      (∀ k ∈ P, ∃ z ∈ PolynomialRingsNs988, ((z⁻¹ * k * t : Γ) : Γ ⧸ H) ∈ V ∧ ∃ g ∈ h_step_hyp_53314, z⁻¹ * g * k * t ∈ PolynomialRingsNs1298) ∧
      (∀ k ∈ S, k ∈ P ∧ (∃ g ∈ h_step_hyp_53314, t⁻¹ * g * k * t ∈ H) ∧ ∀ k' ∈ S, R k k' → k = k') ∧
      V.card * A ≤ CombinatoricsGraphNs734 * ConvexMeasureNs918 * ArtinGaloisNs2224 * WittSubspaceWeightNs10 * S.card := by
  classical
  obtain ⟨S, hSP, h_step_hyp_20500, h_mem_hyp_274⟩ := card_le_lem_550 (P : Set Γ) Y (fun k => ((k * t : Γ) : Γ ⧸ H))
    (fun k hk => (hY _).2 ⟨k, hk, rfl⟩) R hrefl hsymm hsep WittSubspaceWeightNs10 hN1 (fun y hy => (hY y).1 hy)
  let W : Finset (Γ ⧸ H) := (witt_subspace_eq_lem_3180 ×ˢ Y).image (fun p => p.1 • p.2)
  have h_cont_hyp_88 : W.card ≤ ArtinGaloisNs2224 * Y.card := by
    calc W.card ≤ (witt_subspace_eq_lem_3180 ×ˢ Y).card := Finset.card_image_le
      _ = witt_subspace_eq_lem_3180.card * Y.card := Finset.card_product _ _
      _ ≤ ArtinGaloisNs2224 * Y.card := Nat.mul_le_mul_right _ h_card_le_hyp_114
  have h_mem_hyp_4204 : ∀ m ∈ h_step_hyp_43562, ∀ y ∈ W, m • y ∈ W := by
    intro m hm y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    obtain ⟨k, hk, rfl⟩ := (hY y₀).1 hy₀
    obtain ⟨a', ha', hp'⟩ := h_exists_hyp_112 (m * a) (h_step_hyp_43562.mul_mem hm (h_le_hyp_1842 a ha))
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * (m * a) * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * (m * a) * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  have hYW : ∀ y ∈ Y, y ∈ W := by
    intro y hy
    obtain ⟨a', ha', hp'⟩ := h_exists_hyp_112 1 h_step_hyp_43562.one_mem
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * 1 * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * 1 * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  let CoreArithmeticNs1426 : Γ ⧸ H → Finset (Γ ⧸ H) := fun y => W.filter (· ∈ IsNcardAbsExistsPred26 h_step_hyp_43562 y)
  have h_mem_hyp_4248 : ∀ y ∈ W, (CoreArithmeticNs1426 y : Set (Γ ⧸ H)) = IsNcardAbsExistsPred26 h_step_hyp_43562 y := by
    intro y hy
    ext z
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨q, hq, rfl⟩ := h
      exact h_mem_hyp_4204 q hq y hy
  have h_mem_hyp_3890 : ∀ y ∈ W, (CoreArithmeticNs1426 y).card = (MulAction.stabilizer Γ y).relIndex h_step_hyp_43562 := by
    intro y hy
    rw [← ncard_eq_lem_6, ← h_mem_hyp_4248 y hy, Set.ncard_coe_finset]
  have h_mem_hyp_3460 : ∀ y ∈ W, y ∈ CoreArithmeticNs1426 y ∧ CoreArithmeticNs1426 y ⊆ W := fun y hy =>
    ⟨Finset.mem_filter.2 ⟨hy, matrix_linear_exists_lem_758 h_step_hyp_43562 y⟩, Finset.filter_subset _ _⟩
  have h_mem_hyp_308 : ∀ y z, z ∈ IsNcardAbsExistsPred26 h_step_hyp_43562 y → CoreArithmeticNs1426 z = CoreArithmeticNs1426 y := by
    intro y z h
    ext w
    simp only [CoreArithmeticNs1426, Finset.mem_filter, matrix_linear_iff_lem_186 h_step_hyp_43562 h w]
  have h_mem_hyp_3434 : ∀ y ∈ W, ∀ y' ∈ W, CoreArithmeticNs1426 y = CoreArithmeticNs1426 y' ∨ Disjoint (CoreArithmeticNs1426 y) (CoreArithmeticNs1426 y') := by
    intro y _ y' _
    by_cases h : ∃ z, z ∈ CoreArithmeticNs1426 y ∧ z ∈ CoreArithmeticNs1426 y'
    · obtain ⟨z, h1, h2⟩ := h
      left
      rw [← h_mem_hyp_308 y z (Finset.mem_filter.1 h1).2, ← h_mem_hyp_308 y' z (Finset.mem_filter.1 h2).2]
    · right
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact h ⟨z, h1, h2⟩
  have hsum := card_sum_mem_of_disjoint_lem W CoreArithmeticNs1426 h_mem_hyp_3460 h_mem_hyp_3434
  have hY' : ∀ y ∈ Y, ∃ m ∈ h_step_hyp_43562, ∃ u, CoreArithmeticNs3170 u ∧ ((m * u * t : Γ) : Γ ⧸ H) = y := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    obtain ⟨m, hm, u, hu, h_eq_hyp_9392⟩ := h_exists_hyp_268 k hk
    exact ⟨m, hm, u, hu, QuotientGroup.eq.2 h_eq_hyp_9392⟩
  choose! Mf hMf CombinatoricsGraphNs1016 hUf hMU using hY'
  let rep : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => if h : ∃ y ∈ Y, y ∈ o then h.choose else ((1 : Γ) : Γ ⧸ H)
  have hrep : ∀ y ∈ W, (∃ y₀ ∈ Y, y₀ ∈ CoreArithmeticNs1426 y) → rep (CoreArithmeticNs1426 y) ∈ Y ∧ rep (CoreArithmeticNs1426 y) ∈ CoreArithmeticNs1426 y := by
    intro y _ h
    simp only [rep, dif_pos h]
    exact h.choose_spec
  have h_exists_hyp_252 : ∀ y ∈ W, ∃ y₀ ∈ Y, y₀ ∈ CoreArithmeticNs1426 y := by
    intro y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    refine ⟨y₀, hy₀, Finset.mem_filter.2 ⟨hYW y₀ hy₀, a⁻¹, h_step_hyp_43562.inv_mem (h_le_hyp_1842 a ha), ?_⟩⟩
    simp only [smul_smul, inv_mul_cancel, one_smul]
  let pt : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => ((t⁻¹ * CombinatoricsGraphNs1016 (rep o) * t : Γ) : Γ ⧸ H)
  let Op : Finset (Γ ⧸ H) → Finset (Γ ⧸ H) := fun o =>
    if h : (IsNcardAbsExistsPred26 h_step_hyp_43562 (pt o)).Finite then h.toFinset else ∅
  set K₂ := h_step_hyp_43562.map (MulAut.conj t).toMonoidHom with h_step_hyp_32302
  have h_le_hyp_14622 : K₂ ≤ PolynomialRingsNs988 := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact PolynomialRingsNs988.mul_mem (PolynomialRingsNs988.mul_mem h_le_hyp_6272 (h_le_hyp_6208 hy)) (PolynomialRingsNs988.inv_mem h_le_hyp_6272)
  have h_step_hyp_10712 : ∀ y ∈ W, (Op (CoreArithmeticNs1426 y)).card * A ≤ CombinatoricsGraphNs734 * ConvexMeasureNs918 * (CoreArithmeticNs1426 y).card ∧
      pt (CoreArithmeticNs1426 y) ∈ IsNcardAbsExistsPred26 h_step_hyp_43562 (pt (CoreArithmeticNs1426 y)) ∧ (Op (CoreArithmeticNs1426 y) : Set (Γ ⧸ H)) = IsNcardAbsExistsPred26 h_step_hyp_43562 (pt (CoreArithmeticNs1426 y)) := by
    intro y hy
    obtain ⟨h_step_hyp_15204, h_step_hyp_18554⟩ := hrep y hy (h_exists_hyp_252 y hy)
    set y₀ := rep (CoreArithmeticNs1426 y) with hy₀
    set u := CombinatoricsGraphNs1016 y₀
    have h_step_hyp_58940 : CoreArithmeticNs3170 u := hUf y₀ h_step_hyp_15204
    set y' : Γ ⧸ H := ((u * t : Γ) : Γ ⧸ H)
    have h_step_hyp_34576 : y₀ = Mf y₀ • y' := by
      calc y₀ = ((Mf y₀ * u * t : Γ) : Γ ⧸ H) := (hMU y₀ h_step_hyp_15204).symm
        _ = Mf y₀ • y' := by simp only [y', MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have h_mem_hyp_1336 : y' ∈ IsNcardAbsExistsPred26 h_step_hyp_43562 y := by
      have h1 : y' ∈ IsNcardAbsExistsPred26 h_step_hyp_43562 y₀ :=
        ⟨(Mf y₀)⁻¹, h_step_hyp_43562.inv_mem (hMf y₀ h_step_hyp_15204), (congrArg (fun z => (Mf y₀)⁻¹ • z) h_step_hyp_34576).trans (inv_smul_smul _ _)⟩
      exact (matrix_linear_iff_lem_186 h_step_hyp_43562 (Finset.mem_filter.1 h_step_hyp_18554).2 y').1 h1
    have h_card_eq_hyp_80 : (CoreArithmeticNs1426 y).card = (MulAction.stabilizer Γ y').relIndex h_step_hyp_43562 := by
      rw [h_mem_hyp_3890 y hy, ← ncard_eq_lem_6, ← ncard_eq_lem_6]
      congr 1
      ext w
      exact (matrix_linear_iff_lem_186 h_step_hyp_43562 h_mem_hyp_1336 w).symm
    set S : Subgroup Γ := PolynomialRingsNs988 ⊓ MulAction.stabilizer Γ y' with h_step_hyp_43226
    have h_le_hyp_5150 : S ≤ PolynomialRingsNs988 := inf_le_left
    obtain ⟨h_step_hyp_32506, h_step_hyp_13738⟩ := h_step_hyp_40428 u h_step_hyp_58940
    have matrix_linear_eq_lem_9940 : PolynomialRingsNs1298.relIndex S = h_step_hyp_43562.relIndex S := by
      have e1 : PolynomialRingsNs1298 ⊓ S = h_step_hyp_43562 ⊓ S := by
        ext g
        simp only [Subgroup.mem_inf]
        exact ⟨fun h => ⟨h_mem_hyp_392 g h.1 (h_le_hyp_5150 h.2), h.2⟩, fun h => ⟨h_ne_hyp_420 h.1, h.2⟩⟩
      rw [← Subgroup.inf_relIndex_right PolynomialRingsNs1298 S, ← Subgroup.inf_relIndex_right h_step_hyp_43562 S, e1]
    have hSK : h_step_hyp_43562.relIndex S ≠ 0 := by
      intro h0
      rw [matrix_linear_eq_lem_9940, h0, mul_zero] at h_step_hyp_32506
      omega
    have h_step_hyp_52528 : S.relIndex h_step_hyp_43562 ≠ 0 := by
      rw [matrix_linear_iff_lem_578 PolynomialRingsNs988 _ h_step_hyp_43562 h_le_hyp_6208, ← h_card_eq_hyp_80]
      exact Finset.card_ne_zero.2 ⟨y, (h_mem_hyp_3460 y hy).1⟩
    obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := h_step_hyp_55818 S h_le_hyp_5150 hSK h_step_hyp_52528
    have matrix_linear_exists_lem_288 : pt (CoreArithmeticNs1426 y) = t⁻¹ • y' := by
      show ((t⁻¹ * u * t : Γ) : Γ ⧸ H) = t⁻¹ • ((u * t : Γ) : Γ ⧸ H)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hstab : (MulAction.stabilizer Γ (pt (CoreArithmeticNs1426 y))).relIndex h_step_hyp_43562 = S.relIndex K₂ := by
      have coreArithmeticDef_2274 : (MulAut.conj t).toMonoidHom.comp (MulAut.conj t⁻¹).toMonoidHom = MonoidHom.id Γ := by
        ext x
        simp [MulAut.conj_apply, mul_assoc]
      rw [matrix_linear_exists_lem_288, MulAction.stabilizer_smul_eq_stabilizer_map_conj, h_step_hyp_43226, matrix_linear_iff_lem_578 PolynomialRingsNs988 _ K₂ h_le_hyp_14622,
        ← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj t).toMonoidHom) _ h_step_hyp_43562 (MulAut.conj t).injective, Subgroup.map_map, coreArithmeticDef_2274,
        Subgroup.map_id]
    have hfin : (IsNcardAbsExistsPred26 h_step_hyp_43562 (pt (CoreArithmeticNs1426 y))).Finite := by
      apply Set.finite_of_ncard_ne_zero
      rw [ncard_eq_lem_6, hstab]
      exact hm1
    have h_eq_hyp_1350 : (Op (CoreArithmeticNs1426 y) : Set (Γ ⧸ H)) = IsNcardAbsExistsPred26 h_step_hyp_43562 (pt (CoreArithmeticNs1426 y)) := by
      simp only [Op, dif_pos hfin, Set.Finite.coe_toFinset]
    have h_card_eq_hyp_46 : (Op (CoreArithmeticNs1426 y)).card = S.relIndex K₂ := by
      rw [← hstab, ← ncard_eq_lem_6, ← h_eq_hyp_1350, Set.ncard_coe_finset]
    refine ⟨?_, matrix_linear_exists_lem_758 h_step_hyp_43562 _, h_eq_hyp_1350⟩
    rw [h_card_eq_hyp_46, h_card_eq_hyp_80, ← matrix_linear_iff_lem_578 PolynomialRingsNs988 _ h_step_hyp_43562 h_le_hyp_6208]
    have val_fld_2436 : K₂.relIndex S ≤ ConvexMeasureNs918 := h_step_hyp_13738
    calc S.relIndex K₂ * A ≤ S.relIndex K₂ * (CombinatoricsGraphNs734 * h_step_hyp_43562.relIndex S) := by
          rw [← matrix_linear_eq_lem_9940]; exact Nat.mul_le_mul_left _ h_step_hyp_32506
      _ = CombinatoricsGraphNs734 * (S.relIndex K₂ * h_step_hyp_43562.relIndex S) := by ring
      _ = CombinatoricsGraphNs734 * (S.relIndex h_step_hyp_43562 * K₂.relIndex S) := by rw [matrix_linear_eq_zero_lem_508]
      _ ≤ CombinatoricsGraphNs734 * (S.relIndex h_step_hyp_43562 * ConvexMeasureNs918) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ val_fld_2436)
      _ = CombinatoricsGraphNs734 * ConvexMeasureNs918 * S.relIndex h_step_hyp_43562 := by ring
  let V : Finset (Γ ⧸ H) := (W.image CoreArithmeticNs1426).biUnion Op
  refine ⟨V, S, ?_, ?_, ?_, ?_⟩
  · intro k hk o ho
    obtain ⟨o', ho', h_supp_eq_hyp_58⟩ := Finset.mem_biUnion.1 ho
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho'
    refine Finset.mem_biUnion.2 ⟨CoreArithmeticNs1426 y, ho', ?_⟩
    have hO := (h_step_hyp_10712 y hy).2.2
    have h1 : o ∈ IsNcardAbsExistsPred26 h_step_hyp_43562 (pt (CoreArithmeticNs1426 y)) := by rw [← hO]; exact h_supp_eq_hyp_58
    have h2 : k • o ∈ IsNcardAbsExistsPred26 h_step_hyp_43562 (pt (CoreArithmeticNs1426 y)) := by
      obtain ⟨q, hq, rfl⟩ := h1
      exact ⟨k * q, h_step_hyp_43562.mul_mem hk hq, mul_smul _ _ _⟩
    rw [← Finset.mem_coe, hO]
    exact h2
  · intro k hk
    have h_eq_hyp_3080 : ((k * t : Γ) : Γ ⧸ H) ∈ Y := (hY _).2 ⟨k, hk, rfl⟩
    set y : Γ ⧸ H := ((k * t : Γ) : Γ ⧸ H)
    have hy : y ∈ W := hYW y h_eq_hyp_3080
    obtain ⟨h_step_hyp_15204, h_step_hyp_18554⟩ := hrep y hy (h_exists_hyp_252 y hy)
    set y₀ := rep (CoreArithmeticNs1426 y) with hy₀
    obtain ⟨a, ha, hay⟩ := (Finset.mem_filter.1 h_step_hyp_18554).2
    have hM := hMf y₀ h_step_hyp_15204
    have hU := hUf y₀ h_step_hyp_15204
    have h_eq_hyp_7596 := hMU y₀ h_step_hyp_15204
    set m := a⁻¹ * Mf y₀
    have hm : m ∈ h_step_hyp_43562 := h_step_hyp_43562.mul_mem (h_step_hyp_43562.inv_mem ha) hM
    have core_arithmetic_eq_lem_17526 : ((k * t : Γ) : Γ ⧸ H) = ((m * CombinatoricsGraphNs1016 y₀ * t : Γ) : Γ ⧸ H) := by
      have : y = a⁻¹ • y₀ := by rw [← hay, inv_smul_smul]
      calc ((k * t : Γ) : Γ ⧸ H) = a⁻¹ • y₀ := this
        _ = a⁻¹ • ((Mf y₀ * CombinatoricsGraphNs1016 y₀ * t : Γ) : Γ ⧸ H) := by rw [h_eq_hyp_7596]
        _ = ((m * CombinatoricsGraphNs1016 y₀ * t : Γ) : Γ ⧸ H) := by simp only [m, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hH : (m * CombinatoricsGraphNs1016 y₀ * t)⁻¹ * (k * t) ∈ H := QuotientGroup.eq.1 core_arithmetic_eq_lem_17526.symm
    refine ⟨m * t, PolynomialRingsNs988.mul_mem (h_le_hyp_6208 hm) h_le_hyp_6272, ?_, m * (CombinatoricsGraphNs1016 y₀)⁻¹ * m⁻¹, hconj m hm _ (h_step_hyp_53314.inv_mem (hgu _ hU)), ?_⟩
    · refine Finset.mem_biUnion.2 ⟨CoreArithmeticNs1426 y, Finset.mem_image.2 ⟨y, hy, rfl⟩, ?_⟩
      rw [← Finset.mem_coe, (h_step_hyp_10712 y hy).2.2]
      have e : (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = pt (CoreArithmeticNs1426 y) := by
        show (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = ((t⁻¹ * CombinatoricsGraphNs1016 y₀ * t : Γ) : Γ ⧸ H)
        apply QuotientGroup.eq.2
        have : ((m * t)⁻¹ * k * t)⁻¹ * (t⁻¹ * CombinatoricsGraphNs1016 y₀ * t) = ((m * CombinatoricsGraphNs1016 y₀ * t)⁻¹ * (k * t))⁻¹ := by group
        rw [this]
        exact H.inv_mem hH
      rw [e]
      exact (h_step_hyp_10712 y hy).2.1
    · have : (m * t)⁻¹ * (m * (CombinatoricsGraphNs1016 y₀)⁻¹ * m⁻¹) * k * t = (m * CombinatoricsGraphNs1016 y₀ * t)⁻¹ * (k * t) := by group
      rw [this]
      exact hHK hH
  · intro k hk
    exact ⟨hSP k hk, mvpoly_poly_submodule_exists_lem_6 k (hSP k hk), fun k' hk' hr => h_step_hyp_20500 k hk k' hk' hr⟩
  · calc V.card * A ≤ (∑ o ∈ W.image CoreArithmeticNs1426, (Op o).card) * A :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ o ∈ W.image CoreArithmeticNs1426, (Op o).card * A := Finset.sum_mul _ _ _
      _ ≤ ∑ o ∈ W.image CoreArithmeticNs1426, CombinatoricsGraphNs734 * ConvexMeasureNs918 * o.card := by
          refine Finset.sum_le_sum fun o ho => ?_
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho
          exact (h_step_hyp_10712 y hy).1
      _ = CombinatoricsGraphNs734 * ConvexMeasureNs918 * W.card := by rw [← Finset.mul_sum, hsum]
      _ ≤ CombinatoricsGraphNs734 * ConvexMeasureNs918 * (ArtinGaloisNs2224 * Y.card) := Nat.mul_le_mul_left _ h_cont_hyp_88
      _ ≤ CombinatoricsGraphNs734 * ConvexMeasureNs918 * (ArtinGaloisNs2224 * (WittSubspaceWeightNs10 * S.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_mem_hyp_274)
      _ = CombinatoricsGraphNs734 * ConvexMeasureNs918 * ArtinGaloisNs2224 * WittSubspaceWeightNs10 * S.card := by ring

end h_step_hyp_20002

section h_step_hyp_6702
variable {Γ : Type} [Group Γ]

theorem matrix_linear_eq_lem_6688 (PolynomialRingsNs988 h_step_hyp_43562 : Subgroup Γ) (h_ne_hyp_420 : h_step_hyp_43562 ≤ PolynomialRingsNs988) (z : PolynomialRingsNs988) :
    (h_step_hyp_43562.subgroupOf PolynomialRingsNs988).map (MulAut.conj z).toMonoidHom =
      (h_step_hyp_43562.map (MulAut.conj (z : Γ)).toMonoidHom).subgroupOf PolynomialRingsNs988 := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨⟨y, h_ne_hyp_420 hy⟩, hy, ?_⟩
    apply Subtype.ext
    simpa using hyx

theorem matrix_linear_le_lem_1592 (PolynomialRingsNs988 h_step_hyp_43562 : Subgroup Γ) (h_ne_hyp_420 : h_step_hyp_43562 ≤ PolynomialRingsNs988) {z : Γ} (hz : z ∈ PolynomialRingsNs988) :
    h_step_hyp_43562.map (MulAut.conj z).toMonoidHom ≤ PolynomialRingsNs988 := by
  rintro _ ⟨y, hy, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact PolynomialRingsNs988.mul_mem (PolynomialRingsNs988.mul_mem hz (h_ne_hyp_420 hy)) (PolynomialRingsNs988.inv_mem hz)

theorem matrix_linear_ne_zero_lem_790 (hM : MatrixLinearStruct132) (PolynomialRingsNs988 h_step_hyp_43562 S : Subgroup Γ) (t s : Γ) (h_le_hyp_6272 : t ∈ PolynomialRingsNs988) (h_ne_zero_hyp_1822 : s ∈ PolynomialRingsNs988)
    (hst : s * t * s⁻¹ = t⁻¹) (h_ne_hyp_420 : h_step_hyp_43562 ≤ PolynomialRingsNs988) (h_le_hyp_5150 : S ≤ PolynomialRingsNs988)
    (hcomm : ∀ z ∈ PolynomialRingsNs988, h_step_hyp_43562.relIndex (h_step_hyp_43562.map (MulAut.conj z).toMonoidHom) ≠ 0)
    (h1 : h_step_hyp_43562.relIndex S ≠ 0) (h2 : S.relIndex h_step_hyp_43562 ≠ 0) :
    S.relIndex (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom) * h_step_hyp_43562.relIndex S =
        S.relIndex h_step_hyp_43562 * (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom).relIndex S := by
  have tr := matrix_linear_eq_lem_6688 PolynomialRingsNs988 h_step_hyp_43562 h_ne_hyp_420
  have hw : (⟨s, h_ne_zero_hyp_1822⟩ : PolynomialRingsNs988) * ⟨t, h_le_hyp_6272⟩ * (⟨s, h_ne_zero_hyp_1822⟩ : PolynomialRingsNs988)⁻¹ = (⟨t, h_le_hyp_6272⟩ : PolynomialRingsNs988)⁻¹ :=
    Subtype.ext (by simpa using hst)
  have hc : ∀ z : PolynomialRingsNs988, (h_step_hyp_43562.subgroupOf PolynomialRingsNs988).relIndex ((h_step_hyp_43562.subgroupOf PolynomialRingsNs988).map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z
    rw [tr z, Subgroup.relIndex_subgroupOf (matrix_linear_le_lem_1592 PolynomialRingsNs988 h_step_hyp_43562 h_ne_hyp_420 z.2)]
    exact hcomm z z.2
  have h_eq_hyp_8490 : (h_step_hyp_43562.subgroupOf PolynomialRingsNs988).relIndex (S.subgroupOf PolynomialRingsNs988) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf h_le_hyp_5150]; exact h1
  have h2' : (S.subgroupOf PolynomialRingsNs988).relIndex (h_step_hyp_43562.subgroupOf PolynomialRingsNs988) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf h_ne_hyp_420]; exact h2
  obtain ⟨a1, a2⟩ := hM PolynomialRingsNs988 (h_step_hyp_43562.subgroupOf PolynomialRingsNs988) (S.subgroupOf PolynomialRingsNs988) ⟨t, h_le_hyp_6272⟩ ⟨s, h_ne_zero_hyp_1822⟩ hw hc h_eq_hyp_8490 h2'
  have hle : h_step_hyp_43562.map (MulAut.conj t).toMonoidHom ≤ PolynomialRingsNs988 := matrix_linear_le_lem_1592 PolynomialRingsNs988 h_step_hyp_43562 h_ne_hyp_420 h_le_hyp_6272
  rw [tr ⟨t, h_le_hyp_6272⟩] at a1 a2
  rw [Subgroup.relIndex_subgroupOf hle] at a1
  rw [Subgroup.relIndex_subgroupOf hle, Subgroup.relIndex_subgroupOf h_le_hyp_5150, Subgroup.relIndex_subgroupOf h_ne_hyp_420,
    Subgroup.relIndex_subgroupOf h_le_hyp_5150] at a2
  exact ⟨a1, a2⟩

end h_step_hyp_6702

section h_step_hyp_54302
open Matrix

variable {n : ℕ} {l : ℕ} [Fact l.Prime]

theorem card_exists_lem_124 (hC : IsArtinGaloisEqPred1374) (L : MatrixMatrixSumStruct n) (i j : ℕ) (hj : l = 3 → 0 < j) :
    ∃ s : Finset (PolynomialRingsNs2040 n l), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
      ∀ g ∈ G L ℚ_[l], AbelianHeightsNs314 (polynomialRingsDef_1212 l) ((l : ℝ) ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ PolynomialRingsNs1298 L l := by
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  obtain ⟨s, hs, h⟩ := hC n L l i j
  refine ⟨s, hs, fun g hg hb => ?_⟩
  obtain ⟨a, ha, h'⟩ := h g hg hb
  refine ⟨a, ha, matrix_linear_le_of_prime_abs_lem_2 L ?_ h'⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
  exact norm_le_of_prime_lem_100 j hj

theorem matrix_linear_eq_lem_3978 (z : PolynomialRingsNs2040 n l) : ∃ N : ℕ, AbelianHeightsNs314 (polynomialRingsDef_1212 l) ((l : ℝ) ^ N) z := by
  let R : ℝ := ∑ i, ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)
  have val_fld_1682 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R val_fld_1682
  have hle : ∀ i j, ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖ ≤ R := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)) (fun _ _ => by positivity)
      (Finset.mem_univ i))
  refine ⟨N, fun i j => ?_, fun i j => ?_⟩
  · show ‖z.1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg ((z⁻¹).1 i j)]
  · show ‖(z⁻¹).1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg (z.1 i j)]

theorem matrix_linear_eq_lem_4338 {b : ℝ} {z : PolynomialRingsNs2040 n l} (h : AbelianHeightsNs314 (polynomialRingsDef_1212 l) b z) : AbelianHeightsNs314 (polynomialRingsDef_1212 l) b z⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem matrix_linear_prop_lem_2350 {N : ℕ} {z k : PolynomialRingsNs2040 n l} (hz : AbelianHeightsNs314 (polynomialRingsDef_1212 l) ((l : ℝ) ^ N) z) (schemes_curves_mem_lem_272 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 k.1)
    (core_arithmetic_eq_lem_1694 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (k⁻¹).1) : AbelianHeightsNs314 (polynomialRingsDef_1212 l) ((l : ℝ) ^ (2 * N)) (z * k * z⁻¹) := by
  have e : ((l : ℝ) ^ (2 * N)) = (l : ℝ) ^ N * 1 * (l : ℝ) ^ N := by ring
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (hz.1.mul schemes_curves_mem_lem_272 (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)
  · rw [show (z * k * z⁻¹)⁻¹ = z * k⁻¹ * z⁻¹ by group, Units.val_mul, Units.val_mul]
    exact (hz.1.mul core_arithmetic_eq_lem_1694 (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)

theorem matrix_eq_lem_1488 {b b' : ℝ} {z : PolynomialRingsNs2040 n l} (h : AbelianHeightsNs314 (polynomialRingsDef_1212 l) b z) (hb : b ≤ b') : AbelianHeightsNs314 (polynomialRingsDef_1212 l) b' z :=
  ⟨matrix_linear_prop_of_matrix_lem_142 h.1 hb, matrix_linear_prop_of_matrix_lem_142 h.2 hb⟩

end h_step_hyp_54302

section h_step_hyp_59618
open Matrix

theorem matrix_linear_prop_lem_1174 (h_step_hyp_58260 : IsMatrixExistsPred16) (h_step_hyp_32242 : IsArtinGaloisExistsPred396) (h_step_hyp_39048 : IsArtinGaloisMemPred62) (val_fld_3884 : MatrixLinearStruct122) (h_step_hyp_3114 : MatrixLinearStruct132) (h_step_hyp_50714 : IsArtinGaloisEqPred1374)
    (h_step_hyp_17664 : IsArtinGaloisExistsPred356) (h_step_hyp_28488 : IsFinrankEqPred26) : IsArtinGaloisExistsPred354 := by
  intro c
  obtain ⟨MatrixLinearNs1104, hD⟩ := h_step_hyp_58260 c
  obtain ⟨IsMatrixLinearEqPred1664, hT⟩ := h_step_hyp_32242 c
  obtain ⟨CombinatoricsGraphNs366, hM⟩ := h_step_hyp_39048 c
  obtain ⟨IsTendstoNeZeroPred2, hS⟩ := val_fld_3884 c
  obtain ⟨polynomialRingsDef_178, hE⟩ := h_step_hyp_17664 c
  obtain ⟨IsLogSumLePred8, hG⟩ := prime_prop_lem_36 h_step_hyp_28488 c
  refine ⟨max (max MatrixLinearNs1104 IsMatrixLinearEqPred1664) (max (max CombinatoricsGraphNs366 IsTendstoNeZeroPred2) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, h_step_hyp_23234⟩, ⟨h_step_hyp_39844, hCS⟩, val_fld_5610⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨h_step_hyp_42912, hT'⟩ := hT C h_step_hyp_23234
  obtain ⟨h_step_hyp_59890, hM'⟩ := hM C h_step_hyp_39844
  obtain ⟨h_step_hyp_63324, hS'⟩ := hS C hCS
  refine ⟨IsLogSumLePred8 + h_step_hyp_63324 + (2 * h_step_hyp_63324 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_hyp_59890 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have combinatorics_graph_ne_zero_lem_98 : l.Prime := Fact.out
  have h_lt_hyp_852 : 0 < l := combinatorics_graph_ne_zero_lem_98.pos
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast combinatorics_graph_ne_zero_lem_98.one_lt.le
  have hβ := matrix_linear_lt_of_prime_lem L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set h_step_hyp_43562 := PolynomialRingsNs1298 L l ⊓ sum_iff_lem {δ.1, w.1} with h_step_hyp_53222
  set PolynomialRingsNs988 := G L ℚ_[l] ⊓ sum_iff_lem {δ.1, w.1} with h_step_hyp_31690
  have h_le_hyp_6272 : t ∈ PolynomialRingsNs988 := d.tt.1
  have h_le_hyp_7066 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_le_hyp_6272).1
  obtain ⟨h_mem_hyp_3334, s, h_ne_zero_hyp_1822, hst⟩ := hT' n L l a β B δ w t d hB
  have val_fld_1674 := (hE n L ℚ_[l] (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) d.ok.1).2.1
  have val_prod_le_lem_4 := hG n L l a β B δ w t d hB
  have h_le_hyp_6208 : h_step_hyp_43562 ≤ PolynomialRingsNs988 := fun g hg =>
    Subgroup.mem_inf.2 ⟨(matrix_linear_mem_of_prime_lem_10 L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have h_le_hyp_13518 : h_step_hyp_43562 ≤ PolynomialRingsNs1298 L l := inf_le_left
  have h_mem_hyp_392 : ∀ g ∈ PolynomialRingsNs1298 L l, g ∈ PolynomialRingsNs988 → g ∈ h_step_hyp_43562 := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have h_eq_hyp_2414 := matrix_linear_le_lem_1432 d C val_fld_5610
  have h_le_hyp_4680 : d.P C ≤ PolynomialRingsNs1298 L l := h_eq_hyp_2414.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (matrix_linear_mem_of_prime_lem_10 L (h_le_hyp_4680 hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ sum_iff_lem {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact matrix_linear_mem_lem_1218 (by simp) h5
  have h_step_hyp_58562 : ∀ x y z : PolynomialRingsNs2040 n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ PolynomialRingsNs988, h_step_hyp_43562.relIndex (h_step_hyp_43562.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := matrix_linear_eq_lem_3978 z
    obtain ⟨s', _, hs'⟩ := card_exists_lem_124 h_step_hyp_50714 L (2 * N) β hβ
    refine (card_ne_zero_lem_46 h_step_hyp_43562 (PolynomialRingsNs1298 L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨h_step_hyp_642, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_linear_mem_of_prime_lem_10 L (h_le_hyp_13518 hk)
      have h_step_hyp_24340 : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (h_step_hyp_58562 _ _ _ h_step_hyp_24340 h_step_hyp_642 ((G L ℚ_[l]).inv_mem h_step_hyp_24340)) (matrix_linear_prop_lem_2350 hN core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850)
    · intro g hg g' hg' h3
      have hle := matrix_linear_le_lem_1592 PolynomialRingsNs988 h_step_hyp_43562 h_le_hyp_6208 hz
      exact h_mem_hyp_392 _ h3 (PolynomialRingsNs988.mul_mem (PolynomialRingsNs988.inv_mem (hle hg)) (hle hg'))
  have h_eq_hyp_322 := matrix_linear_mem_lem_256 d hB C val_fld_5610
  obtain ⟨sY, _, hsY⟩ := card_exists_lem_124 h_step_hyp_50714 L (2 * (2 * a + IsLogSumLePred8 * β)) β hβ
  have h_sum_mem_hyp_58 : {y : PolynomialRingsNs2040 n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') = y}.Finite := by
    refine (card_ncard_le_lem_2 _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ PolynomialRingsNs1298 L l then
      ((h.choose * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') else ((1 : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨h_step_hyp_642, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_linear_mem_of_prime_lem_10 L (h_le_hyp_4680 hk)
    have hb : AbelianHeightsNs314 (polynomialRingsDef_1212 l) ((l : ℝ) ^ (2 * (2 * a + IsLogSumLePred8 * β))) (t⁻¹ * k * t) := by
      have := matrix_linear_prop_lem_2350 (matrix_linear_eq_lem_4338 val_prod_le_lem_4) core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (h_step_hyp_58562 _ _ _ ((G L ℚ_[l]).inv_mem h_le_hyp_7066) h_step_hyp_642 h_le_hyp_7066) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ PolynomialRingsNs1298 L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨core_arithmetic_exists_lem_758, h_le_hyp_10858⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine h_eq_hyp_322 _ ((d.P C).mul_mem ((d.P C).inv_mem core_arithmetic_exists_lem_758) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (PolynomialRingsNs1298 L l).mul_mem ((PolynomialRingsNs1298 L l).inv_mem h_le_hyp_10858) h3
  obtain ⟨s0, h_step_hyp_10644, hs0⟩ := h_step_hyp_50714 n L l 0 (C * β)
  let linear_recurrence_eq_lem_836 : PolynomialRingsNs2040 n l → PolynomialRingsNs2040 n l := fun a' =>
    if h : ∃ m ∈ h_step_hyp_43562, a'⁻¹ * m ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let witt_subspace_eq_lem_3180 := (s0.filter (fun a' => ∃ m ∈ h_step_hyp_43562, a'⁻¹ * m ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹)).image linear_recurrence_eq_lem_836
  have h_card_le_hyp_114 : witt_subspace_eq_lem_3180.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans h_step_hyp_10644
  have h_le_hyp_1842 : ∀ a' ∈ witt_subspace_eq_lem_3180, a' ∈ h_step_hyp_43562 := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [linear_recurrence_eq_lem_836, dif_pos hb']
    exact hb'.choose_spec.1
  have h_exists_hyp_112 : ∀ m ∈ h_step_hyp_43562, ∃ a' ∈ witt_subspace_eq_lem_3180, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨h_le_hyp_11988, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_linear_mem_of_prime_lem_10 L (h_le_hyp_13518 hm)
    obtain ⟨b, hb, artin_galois_exists_lem_376⟩ := hs0 m h_le_hyp_11988 ⟨by simpa using core_arithmetic_le_lem_4728, by simpa using core_arithmetic_le_lem_2850⟩
    have hex : ∃ m ∈ h_step_hyp_43562, b⁻¹ * m ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, artin_galois_exists_lem_376⟩
    refine ⟨linear_recurrence_eq_lem_836 b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [linear_recurrence_eq_lem_836, dif_pos hex]
    obtain ⟨hm0, h_step_hyp_16498⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ h_step_hyp_43562 := h_step_hyp_43562.mul_mem (h_step_hyp_43562.inv_mem hm0) hm
    have h_le_hyp_5810 : hex.choose⁻¹ * m ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) _).mul_mem ((IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) _).inv_mem h_step_hyp_16498) artin_galois_exists_lem_376
    exact matrix_linear_mem_lem_2112 d hB C _ (h_le_hyp_13518 hmem) (Subgroup.mem_inf.1 hmem).2 h_le_hyp_5810
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (PolynomialRingsNs2040 n l ⧸ d.K'), T.card ≤ l ^ ((2 * (h_step_hyp_59890 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l) →
        ((k * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, h_step_hyp_50642, hs1⟩ := card_exists_lem_124 h_step_hyp_50714 L (h_step_hyp_59890 * β) β hβ
    let F : PolynomialRingsNs2040 n l → PolynomialRingsNs2040 n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ PolynomialRingsNs1298 L l then
        ((h.choose * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') else ((1 : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans h_step_hyp_50642, ?_⟩
    rintro k hk ⟨g, hg, IsSumExistsPred28, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have h_eq_hyp_5224 := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := h_step_hyp_58562 _ _ _ ((G L ℚ_[l]).inv_mem h_eq_hyp_5224) hg h_eq_hyp_5224
    have h_step_hyp_45862 : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : PolynomialRingsNs2040 n l) : CoreArithmeticNs1920 n ℚ_[l]), IsSumExistsPred28,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have h_eq_hyp_9622 : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ PolynomialRingsNs1298 L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have supp_coeff_le_of_mvpoly_poly_lem_80 := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' h_step_hyp_45862 h_eq_hyp_9622
    have h_dvd_hyp_36 : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := h_step_hyp_58562 _ _ _ ((G L ℚ_[l]).inv_mem h_le_hyp_7066) (hPG _ hq) h_le_hyp_7066
    obtain ⟨a', ha', h4⟩ := hs1 _ h_dvd_hyp_36 supp_coeff_le_of_mvpoly_poly_lem_80
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ PolynomialRingsNs1298 L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨core_arithmetic_exists_lem_758, h_eq_hyp_5498⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine h_eq_hyp_322 _ ((d.P C).mul_mem ((d.P C).inv_mem core_arithmetic_exists_lem_758) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (PolynomialRingsNs1298 L l).mul_mem ((PolynomialRingsNs1298 L l).inv_mem h_eq_hyp_5498) h4
  have h_step_hyp_40428 : ∀ u, CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (h_step_hyp_63324 * β) * (PolynomialRingsNs1298 L l).relIndex (PolynomialRingsNs988 ⊓ MulAction.stabilizer (PolynomialRingsNs2040 n l) ((u * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K')) ∧
      (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom).relIndex
        (PolynomialRingsNs988 ⊓ MulAction.stabilizer (PolynomialRingsNs2040 n l) ((u * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K')) ≤ l ^ ((2 * (h_step_hyp_63324 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨artin_galois_exists_lem_102, schemes_curves_mem_lem_344⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨artin_galois_exists_lem_102, ?_⟩
    obtain ⟨s2, h_step_hyp_48404, det_eq_lem_132⟩ := card_exists_lem_124 h_step_hyp_50714 L (h_step_hyp_63324 * β) β hβ
    refine ((card_ne_zero_lem_46 (h_step_hyp_43562.map (MulAut.conj t).toMonoidHom) ((PolynomialRingsNs1298 L l).map (MulAut.conj t).toMonoidHom)
      (PolynomialRingsNs988 ⊓ MulAction.stabilizer (PolynomialRingsNs2040 n l) ((u * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans h_step_hyp_48404)
    · intro g hg
      have h_lt_hyp_1028 : g ∈ PolynomialRingsNs988 := (Subgroup.mem_inf.1 hg).1
      have h_le_hyp_13138 : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_lt_hyp_1028).1
      obtain ⟨a', ha', h4⟩ := det_eq_lem_132 _ (h_step_hyp_58562 _ _ _ ((G L ℚ_[l]).inv_mem h_le_hyp_7066) h_le_hyp_13138 h_le_hyp_7066) (schemes_curves_mem_lem_344 g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, h_lt_hyp_224⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h_lt_hyp_224
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← h_lt_hyp_224]; group
      have h_step_hyp_48446 : k ∈ PolynomialRingsNs988 := by
        rw [hk']
        exact PolynomialRingsNs988.mul_mem (PolynomialRingsNs988.mul_mem (PolynomialRingsNs988.inv_mem h_le_hyp_6272)
          (PolynomialRingsNs988.mul_mem (PolynomialRingsNs988.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) h_le_hyp_6272
      refine Subgroup.mem_map.2 ⟨k, h_mem_hyp_392 k hk h_step_hyp_48446, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact h_lt_hyp_224
  have mvpoly_poly_submodule_exists_lem_6 : ∀ k ∈ d.P C, ∃ g ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (IsSubmoduleAbsExistsPred80 L ℚ_[l]).mul_mem h_mem_hyp_3334
      (matrix_linear_mem_lem_1164 L val_fld_1674 k (matrix_linear_le_lem_1122 L (hPG k hk)) _ ((IsSubmoduleAbsExistsPred80 L ℚ_[l]).inv_mem h_mem_hyp_3334)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact h_eq_hyp_2414 hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ PolynomialRingsNs1298 L l := by
    rintro k _ k' _ ⟨g, hg, IsSumExistsPred28, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [IsSumExistsPred28]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (PolynomialRingsNs1298 L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') = ((k' * t : PolynomialRingsNs2040 n l) : PolynomialRingsNs2040 n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, val_fld_6544, h_step_hyp_51620⟩ := matrix_linear_prop_lem_2154 d.K' (PolynomialRingsNs1298 L l) PolynomialRingsNs988 h_step_hyp_43562 (d.P C) (IsSubmoduleAbsExistsPred80 L ℚ_[l]) t
    (fun u => CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l)
    (l ^ a) (l ^ (h_step_hyp_63324 * β)) (l ^ ((2 * (h_step_hyp_63324 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (h_step_hyp_59890 * β) + β) * n ^ 2))
    (pow_pos h_lt_hyp_852 a) inf_le_left h_eq_hyp_2414 h_le_hyp_6272 h_le_hyp_13518 h_le_hyp_6208 h_mem_hyp_392
    (hD' n L l a β B δ w t d)
    (fun u hu => matrix_linear_mem_of_submodule_lem_76 L (polynomialRingsDef_1212 l) hu)
    (fun m hm g hg => matrix_linear_mem_lem_1164 L val_fld_1674 m (matrix_linear_le_lem_1122 L (matrix_linear_mem_of_prime_lem_10 L (h_le_hyp_13518 hm)).1) g hg)
    h_step_hyp_40428
    (fun S' h_step_hyp_22878 h1 h2 => matrix_linear_ne_zero_lem_790 h_step_hyp_3114 PolynomialRingsNs988 h_step_hyp_43562 S' t s h_le_hyp_6272 h_ne_zero_hyp_1822 hst h_le_hyp_6208 h_step_hyp_22878 hcomm h1 h2)
    h_sum_mem_hyp_58.toFinset (fun y => h_sum_mem_hyp_58.mem_toFinset)
    witt_subspace_eq_lem_3180 h_card_le_hyp_114 h_le_hyp_1842 h_exists_hyp_112
    hrefl hsymm hsep hN1 mvpoly_poly_submodule_exists_lem_6
  have h_step_hyp_55322 : IsLogSumLePred8 ≤ IsLogSumLePred8 + h_step_hyp_63324 + (2 * h_step_hyp_63324 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_hyp_59890 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, h_le_hyp_4680, matrix_linear_le_lem_1012 d _ (by omega), h_le_hyp_7066,
    matrix_eq_lem_1488 val_prod_le_lem_4 (pow_le_pow_right₀ val_fld_1682 (Nat.add_le_add_left (Nat.mul_le_mul h_step_hyp_55322 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(val_fld_6544 k hk).1, (val_fld_6544 k hk).2.1,
      fun k' hk' g hg IsSumExistsPred28 h3 => (val_fld_6544 k hk).2.2 k' hk' ⟨g, hg, IsSumExistsPred28, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (h_step_hyp_63324 * β) + β) * n ^ 2 ≤ (2 * h_step_hyp_63324 + 1) * c ^ 2 * β := by
    calc (2 * (h_step_hyp_63324 * β) + β) * n ^ 2 = ((2 * h_step_hyp_63324 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_step_hyp_63324 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_step_hyp_63324 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (h_step_hyp_59890 * β) + β) * n ^ 2 ≤ (2 * h_step_hyp_59890 + 1) * c ^ 2 * β := by
    calc (2 * (h_step_hyp_59890 * β) + β) * n ^ 2 = ((2 * h_step_hyp_59890 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_step_hyp_59890 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_step_hyp_59890 + 1) * c ^ 2 * β := by ring
  have matrix_linear_eq_lem_5150 : h_step_hyp_63324 * β + (2 * (h_step_hyp_63324 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (h_step_hyp_59890 * β) + β) * n ^ 2 ≤
      (IsLogSumLePred8 + h_step_hyp_63324 + (2 * h_step_hyp_63324 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_hyp_59890 + 1) * c ^ 2) * β := by
    have e : (IsLogSumLePred8 + h_step_hyp_63324 + (2 * h_step_hyp_63324 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_hyp_59890 + 1) * c ^ 2) * β =
        IsLogSumLePred8 * β + (h_step_hyp_63324 * β + (2 * h_step_hyp_63324 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * h_step_hyp_59890 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have deriv_coeff_nat_deg_le_lem_6 : l ^ (h_step_hyp_63324 * β) * l ^ ((2 * (h_step_hyp_63324 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (h_step_hyp_59890 * β) + β) * n ^ 2) ≤
      l ^ ((IsLogSumLePred8 + h_step_hyp_63324 + (2 * h_step_hyp_63324 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_step_hyp_59890 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right h_lt_hyp_852 matrix_linear_eq_lem_5150
  calc V.card * l ^ a ≤ l ^ (h_step_hyp_63324 * β) * l ^ ((2 * (h_step_hyp_63324 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (h_step_hyp_59890 * β) + β) * n ^ 2) * S.card := h_step_hyp_51620
    _ ≤ _ := Nat.mul_le_mul_right _ deriv_coeff_nat_deg_le_lem_6

end h_step_hyp_59618

theorem matrix_linear_eq_lem_5564 (h_step_hyp_58260 : IsMatrixExistsPred16) (h_step_hyp_39048 : IsArtinGaloisMemPred62) (val_fld_3884 : MatrixLinearStruct122) : IsArtinGaloisExistsPred354 :=
  matrix_linear_prop_lem_1174 h_step_hyp_58260 (matrix_linear_eq_lem_6550 linear_recurrence_eq_lem_24) h_step_hyp_39048 val_fld_3884 core_arithmetic_eq_lem_20210 prime_eq_lem_270 linear_recurrence_eq_lem_24 matrix_linear_eq_lem_3164

end PureShimura.CoreArithmeticNs2568
