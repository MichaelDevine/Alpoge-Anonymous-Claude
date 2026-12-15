import Proofs.AbelianHeights.TowerConstantsMvpolyPolyPred112
import Proofs.PolynomialRings.WittSubspaceNs940AbsEq338

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.MatrixLinearNs2516
open Arithmetic2 Arithmetic2.V MvPolynomial Arithmetic2.V.EffectiveForm

def IsAbsLePred82 (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j + 1 => artinGaloisDef_780 A (IsAbsLePred82 A j) + 2

def IsAbsLePred92 (m c : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | r + 1 => (2 * IsAbsLePred92 m c r + 2) ^ c

theorem matrix_linear_le_lem_740 (A L : ℕ) : L + 3 ≤ artinGaloisDef_780 A L := by
  unfold artinGaloisDef_780 PolynomialRingsNs1930.AbelianHeightsNs338.wittSubspaceDef_372
  have h : 0 < 10 ^ 12 * (2 ^ (4 * A + 4) + 1) ^ 3 * 1 := by positivity
  calc L + 3 = 1 * (L + 2 + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

theorem matrix_linear_le_lem_1410 (A L : ℕ) : artinGaloisDef_780 A L + 5 ≤ 2 ^ (12 * A + 56) * (L + 3) := by
  unfold artinGaloisDef_780 PolynomialRingsNs1930.AbelianHeightsNs338.wittSubspaceDef_372
  have e : 2 ^ (12 * A + 56) = 17592186044416 * (2 ^ (4 * A + 4)) ^ 3 := by
    rw [← pow_mul, show (17592186044416 : ℕ) = 2 ^ 44 by norm_num, ← pow_add]
    congr 1
    ring
  rw [e]
  have hP : 1 ≤ 2 ^ (4 * A + 4) := Nat.one_le_two_pow
  generalize 2 ^ (4 * A + 4) = P at hP ⊢
  have h1 : (P + 1) ^ 3 ≤ 8 * P ^ 3 :=
    calc (P + 1) ^ 3 ≤ (2 * P) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * P ^ 3 := by ring
  have h2 : 0 < P ^ 3 * (L + 3) := Nat.mul_pos (pow_pos hP 3) (Nat.succ_pos _)
  have h3 : 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) ≤ 8000000000000 * (P ^ 3 * (L + 3)) := by
    have h := Nat.mul_le_mul_right (L + 3) (Nat.mul_le_mul_left (10 ^ 12) h1)
    calc _ = 10 ^ 12 * (P + 1) ^ 3 * (L + 3) := by ring
      _ ≤ 10 ^ 12 * (8 * P ^ 3) * (L + 3) := h
      _ = _ := by ring
  have h4 : 17592186044416 * P ^ 3 * (L + 3) = 17592186044416 * (P ^ 3 * (L + 3)) := by ring
  rw [h4]
  generalize 10 ^ 12 * (P + 1) ^ 3 * 1 * (L + 2 + 1) = U at h3 ⊢
  generalize P ^ 3 * (L + 3) = Q at h2 h3 ⊢
  omega

theorem matrix_linear_le_lem_1896 (A j : ℕ) : IsAbsLePred82 A j + 3 ≤ IsAbsLePred82 A (j + 1) := by
  have h := matrix_linear_le_lem_740 A (IsAbsLePred82 A j)
  simp only [IsAbsLePred82]
  omega

theorem mono_eq_lem_24 (A : ℕ) : Monotone (IsAbsLePred82 A) :=
  monotone_nat_of_le_succ fun j => by have := matrix_linear_le_lem_1896 A j; omega

theorem matrix_linear_le_lem_2142 (A j : ℕ) : A ≤ IsAbsLePred82 A j := mono_eq_lem_24 A (Nat.zero_le j)

theorem abs_le_lem_1460 (A j : ℕ) : IsAbsLePred82 A j + 3 ≤ 2 ^ ((12 * A + 56) * j) * (A + 3) := by
  induction j with
  | zero => simp [IsAbsLePred82]
  | succ j ih =>
    calc IsAbsLePred82 A (j + 1) + 3 = artinGaloisDef_780 A (IsAbsLePred82 A j) + 5 := by simp only [IsAbsLePred82]
      _ ≤ 2 ^ (12 * A + 56) * (IsAbsLePred82 A j + 3) := matrix_linear_le_lem_1410 A        _
      _ ≤ 2 ^ (12 * A + 56) * (2 ^ ((12 * A + 56) * j) * (A + 3)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem matrix_linear_le_lem_1920 (A : ℕ) : IsAbsLePred82 A A + A + 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
  have h1 := abs_le_lem_1460 A A
  have h2 : A + 2 < 2 ^ (A + 2) := Nat.lt_two_pow_self
  have h3 : A < 2 ^ A := Nat.lt_two_pow_self
  have h4 : 2 ^ A ≤ 2 ^ ((12 * A + 56) * A + A + 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h5 : 2 ^ ((12 * A + 56) * A) * (A + 3) ≤ 2 ^ ((12 * A + 56) * A + A + 2) := by
    rw [add_assoc, pow_add]
    exact Nat.mul_le_mul_left _ h2
  have core_arithmetic_eq_lem_23628 : 2 ^ ((12 * A + 56) * A + A + 2) * 2 ≤ 2 ^ (100 * (A + 1) ^ 2) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  have h7 := h1.trans h5
  clear h1 h5
  generalize 2 ^ ((12 * A + 56) * A + A + 2) = P at h4 core_arithmetic_eq_lem_23628 h7
  generalize 2 ^ (100 * (A + 1) ^ 2) = Q at core_arithmetic_eq_lem_23628
  generalize 2 ^ A = R at h3 h4
  omega

theorem matrix_linear_le_of_abs_lem_26 (m c : ℕ) (hc : c ≠ 0) : ∀ r, m < IsAbsLePred92 m c r
  | 0 => Nat.lt_succ_self m
  | r + 1 => (matrix_linear_le_of_abs_lem_26 m c hc r).trans_le
      ((by omega : IsAbsLePred92 m c r ≤ 2 * IsAbsLePred92 m c r + 2).trans (Nat.le_self_pow hc _))

theorem polynomial_rings_le_lem_278 (q c : ℕ) (hc : 2 ≤ c) : 4 * q ≤ (2 * q + 2) ^ c :=
  calc 4 * q ≤ (2 * q + 2) ^ 2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

theorem abs_le_lem_666 (m c : ℕ) (hc : 1 ≤ c) : ∀ r, IsAbsLePred92 m c r + 1 ≤
    (m + 2) ^ (3 * c) ^ r
  | 0 => by
    show m + 1 + 1 ≤ (m + 2) ^ (3 * c) ^ 0
    rw [pow_zero, pow_one]
  | r + 1 => by
    have ih := abs_le_lem_666 m c hc r
    have e1 : 1 ≤ (3 * c) ^ r := Nat.one_le_pow _ _ (by omega)
    have hY : 2 ≤ m + 2 := by omega
    show (2 * IsAbsLePred92 m c r + 2) ^ c + 1 ≤ _
    rw [pow_succ (3 * c) r]
    generalize IsAbsLePred92 m c r = q at ih
    generalize (3 * c) ^ r = e at ih e1
    generalize m + 2 = Y at hY ih
    have a : 2 * q + 2 ≤ Y ^ (e + 1) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_right (Y ^ e) hY
      omega
    have b : (2 * q + 2) ^ c ≤ Y ^ ((e + 1) * c) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left a c
    have p : 1 ≤ (2 * q + 2) ^ c := Nat.one_le_pow _ _ (by omega)
    have d : 2 * Y ^ ((e + 1) * c) ≤ Y ^ ((e + 1) * c + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hY
    have f : Y ^ ((e + 1) * c + 1) ≤ Y ^ (e * (3 * c)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

theorem matrix_linear_le_lem_88 (A : ℕ) : (3 * 2 ^ 2 ^ IsAbsLePred82 A A) ^ A ≤ IsCoreArithmeticLtPred80 A := by
  have hL := matrix_linear_le_lem_1920 A
  have e : IsCoreArithmeticLtPred80 A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize IsAbsLePred82 A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  have h1 : 3 * 2 ^ 2 ^ L ≤ 2 ^ (2 ^ L + 2) := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have h2 : (2 ^ L + 2) * A ≤ 2 ^ (L + 2 + A) := by
    rw [pow_add, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have h := Nat.one_le_two_pow (n := L)
    have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    generalize 2 ^ L = P at h
    generalize 2 ^ A = Q at hA
    nlinarith [Nat.mul_le_mul (show P + 2 ≤ 4 * P by omega) hA]
  have h3 : L + 2 + A ≤ 2 ^ N := by omega
  calc (3 * 2 ^ 2 ^ L) ^ A ≤ (2 ^ (2 ^ L + 2)) ^ A := Nat.pow_le_pow_left h1 A
    _ = 2 ^ ((2 ^ L + 2) * A) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 2 + A) := Nat.pow_le_pow_right two_pos h2
    _ ≤ 2 ^ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h3)

theorem matrix_linear_le_lem_2370 (A : ℕ) : 2 ^ 2 ^ IsAbsLePred82 A A ≤ IsCoreArithmeticLtPred80 A := by
  have hL := matrix_linear_le_lem_1920 A
  have e : IsCoreArithmeticLtPred80 A = 2 ^ 2 ^ 2 ^ (100 * (A + 1) ^ 2) := rfl
  rw [e]
  generalize IsAbsLePred82 A A = L at hL
  generalize 100 * (A + 1) ^ 2 = N at hL
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem matrix_linear_le_lem_1438 {F s : ℕ} (hs : s ≤ F) : (2 ^ 2 ^ F * s + 1 + 1) ^ 2 ≤ 2 ^ 2 ^ (F + 2) := by
  have h1 : s + 2 ≤ 2 ^ 2 ^ F := by
    have a : F < 2 ^ F := Nat.lt_two_pow_self
    have b : 2 ^ F < 2 ^ 2 ^ F := Nat.lt_two_pow_self
    omega
  have e : (2 ^ 2 ^ F * 2 ^ 2 ^ F) ^ 2 = 2 ^ 2 ^ (F + 2) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    rw [pow_add 2 F 2]
    ring
  rw [← e]
  have hK : 1 ≤ 2 ^ 2 ^ F := Nat.one_le_two_pow
  generalize 2 ^ 2 ^ F = K at h1 hK
  exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left K h1]) 2

theorem core_arithmetic_le_lem_6308 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : WittSubspaceNs940.ConvexMeasurePermNs X b P)
    (hX : 1 ≤ X)
    (h_step_hyp_30444 : X ≤ X') (hb : b ≤ b') : WittSubspaceNs940.ConvexMeasurePermNs X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_step_hyp_30444 b'))⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_816 {X b : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ}
    (h : WittSubspaceNs940.ConvexMeasurePermNs X b P) : WittSubspaceNs940.ConvexMeasurePermNs X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have e : mvpolyPolySuppDef_48 (rename f P) = mvpolyPolySuppDef_48 P := by
    unfold mvpolyPolySuppDef_48
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h =>
        Finsupp.mapDomain_injective hf h]
    exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]
  exact (show WittSubspaceNs940.mvpolyPolySuppDef_48 (rename f P) = WittSubspaceNs940.mvpolyPolySuppDef_48 P from e) ▸ h.2

theorem abelian_heights_prop_lem_492 {X b b' s : ℕ} {u : Fin s → ℚ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : WittSubspaceNs940.IsMvpolyPolyExistsPred246 X b u) : WittSubspaceNs940.IsMvpolyPolyExistsPred246 X b' u := by
  obtain ⟨H, H0, hH, he⟩ := h
  exact ⟨H, H0, core_arithmetic_le_lem_6308 hH hX le_rfl hb, he⟩

def cardDef_6 {ι : Type} (T : Finset ι) : Fin T.card ↪ ι :=
  T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem matrix_linear_mem_of_card_lem_8 {ι : Type} (T : Finset ι) (a : Fin T.card) : cardDef_6 T a ∈ T := (T.equivFin.symm a).2

theorem matrix_linear_eq_lem_2804 {ι : Type} (T : Finset ι) : Finset.univ.map (cardDef_6 T) = T := by
  ext x
  refine ⟨fun hx => ?_, fun hx => Finset.mem_map.2 ⟨T.equivFin ⟨x, hx⟩, Finset.mem_univ _, ?_⟩⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    exact matrix_linear_mem_of_card_lem_8 T a
  · simp [cardDef_6]

end ExplicitBounds.CountingFieldsBounds.TowerConstants.MatrixLinearNs2516

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V MvPolynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs2516 (IsAbsLePred82 IsAbsLePred92)

theorem matrix_linear_exists_lem_1186 : MatrixLinearNs2516 := by
  classical
  intro hC hS A m k ι Φ _ _ y ξ t J hA hk hξ hy matrix_eq_zero_lem_168
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ 2 ^ MatrixLinearNs2516.IsAbsLePred82 A A := ⟨_, rfl⟩
  have c2 : 2 ≤ c := by
    rw [hc]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos
        (Nat.one_le_two_pow (n := MatrixLinearNs2516.IsAbsLePred82 A A)))
  have hP1 : c ≤ IsCoreArithmeticLtPred80 A := by rw [hc]; exact MatrixLinearNs2516.matrix_linear_le_lem_2370 A
  have hP2 : (3 * c) ^ A ≤ IsCoreArithmeticLtPred80 A := by rw [hc]; exact MatrixLinearNs2516.matrix_linear_le_lem_88 A
  have prop_fld_2202 : ∀ n ≤ MatrixLinearNs2516.IsAbsLePred82 A A, 2 ^ 2 ^ n ≤ c := fun n hn => by
    rw [hc]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hn)
  clear hc
  generalize IsCoreArithmeticLtPred80 A = E at matrix_eq_zero_lem_168 hP1 hP2 ⊢
  have card_le_lem_1152 : ∀ r j (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (X : ℕ), j + r = A → T.card ≤ r →
      (∀ a, t a ∈ T) → 2 ≤ X → (∀ i, WittSubspaceNs940.ConvexMeasurePermNs X (2 ^ 2 ^ MatrixLinearNs2516.IsAbsLePred82 A j) (ρ i)) →
          IsMvpolyPolyPropPred238 T ρ y →
      (MatrixLinearNs2516.IsAbsLePred92 m c r : ℝ) * Real.log X ≤ J → IsMvpolyPolyLogExistsPred18 m E J (y ∘ t) ∨
        ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧ LinearIndependent ℚ v ∧ IsMvpolyPolyPropPred112 ξ y v (2 * J) := by
    intro r
    induction r with
    | zero =>
      intro j T ρ X _ hT ht
      exact absurd (Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩) (by omega)
    | succ r ih =>
      intro j T ρ X h_le_hyp_10940 hT ht hX hρ hE h_step_hyp_7972
      have hs : 0 < T.card := Finset.card_pos.2 ⟨_, ht ⟨0, hk⟩⟩
      have L1 : MatrixLinearNs2516.IsAbsLePred82 A (j + 1) ≤ MatrixLinearNs2516.IsAbsLePred82 A A :=
          MatrixLinearNs2516.mono_eq_lem_24 A (by omega)
      have MatrixLinearNs260 := MatrixLinearNs2516.matrix_linear_le_lem_2142 A j
      have PolynomialRingsNs2176 := MatrixLinearNs2516.matrix_linear_le_lem_740 A (MatrixLinearNs2516.IsAbsLePred82 A j)
      have hF : artinGaloisDef_780 A (MatrixLinearNs2516.IsAbsLePred82 A j) + 2 ≤ MatrixLinearNs2516.IsAbsLePred82 A A := L1
      have q0 := MatrixLinearNs2516.matrix_linear_le_of_abs_lem_26 m c (by omega) r
      have convexMeasureDef_642 : 0 ≤ Real.log X := Real.log_natCast_nonneg X
      have IsPolyCoeffNatDegLePred6 : 2 ^ 2 ^ artinGaloisDef_780 A (MatrixLinearNs2516.IsAbsLePred82 A j) ≤ c := prop_fld_2202 _ (by omega)
      have h_le_hyp_6498 : 2 ^ 2 ^ (artinGaloisDef_780 A (MatrixLinearNs2516.IsAbsLePred82 A j) + 2) ≤ c := prop_fld_2202 _ hF
      have mvpoly_poly_ideal_exists_lem_42 : (2 * MatrixLinearNs2516.IsAbsLePred92 m c r + 2) ^ 2 ^ 2 ^ artinGaloisDef_780 A
          (MatrixLinearNs2516.IsAbsLePred82 A j) ≤
          MatrixLinearNs2516.IsAbsLePred92 m c (r + 1) :=
        Nat.pow_le_pow_right (by omega) IsPolyCoeffNatDegLePred6
      have h4 : 4 * MatrixLinearNs2516.IsAbsLePred92 m c r ≤ MatrixLinearNs2516.IsAbsLePred92 m c (r + 1) :=
          MatrixLinearNs2516.polynomial_rings_le_lem_278 _ c c2
      have h_eq_hyp_1048 : ((4 * MatrixLinearNs2516.IsAbsLePred92 m c r : ℕ) : ℝ) ≤ MatrixLinearNs2516.IsAbsLePred92 m c
          (r + 1) := Nat.cast_le.2 h4
      push_cast at h_eq_hyp_1048
      have step := hS A (MatrixLinearNs2516.IsAbsLePred82 A j) (2 * MatrixLinearNs2516.IsAbsLePred92 m c r) X T.card
          ι Φ
          (MatrixLinearNs2516.cardDef_6 T) ρ y ξ J hA MatrixLinearNs260 hs
        hX hρ (by rw [MatrixLinearNs2516.matrix_linear_eq_lem_2804]; exact hE) hξ hy
        (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 mvpoly_poly_ideal_exists_lem_42) convexMeasureDef_642) h_step_hyp_7972)
      rcases step with ⟨v, core_arithmetic_eq_lem_15176, hfr⟩ | hrel
      · right
        refine ⟨T.card, v, ?_, core_arithmetic_eq_lem_15176, hfr⟩
        have h := Finset.card_le_card (s := Finset.univ.map t) (t := T) fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
          exact ht a
        simpa using h
      · obtain ⟨X', h_step_hyp_30444, hX1, hX2⟩ := WittSubspaceNs940.PolynomialRingsNs352.polynomial_rings_exists_lem_776 (J := J)
            (Q := MatrixLinearNs2516.IsAbsLePred92 m c r)
          ((Nat.zero_le m).trans_lt q0) hX (le_trans (mul_le_mul_of_nonneg_right h_eq_hyp_1048 convexMeasureDef_642) h_step_hyp_7972)
        have hX' : 2 ≤ X' := hX.trans h_step_hyp_30444
        obtain ⟨H, H0, hH, MatrixLinearNs2648⟩ := WittSubspaceNs940.PolynomialRingsNs352.polynomial_rings_prop_of_log_lem hs
            (by omega) hX' hX2 hrel
        have hinj := (MatrixLinearNs2516.cardDef_6 T).injective
        have hb : T.card ≤ artinGaloisDef_780 A (MatrixLinearNs2516.IsAbsLePred82 A j) := by omega
        have hb2 := MatrixLinearNs2516.matrix_linear_le_lem_1438 hb
        have cut := hC X' (2 ^ 2 ^ artinGaloisDef_780 A (MatrixLinearNs2516.IsAbsLePred82 A j) * T.card + 1) k ι T ρ y t
            (rename (MatrixLinearNs2516.cardDef_6 T) H)
          hX' hE (fun h => H0 (rename_injective _ hinj (h.trans (map_zero _).symm)))
          ((vars_rename _ H).trans fun x hx => by
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
            exact MatrixLinearNs2516.matrix_linear_mem_of_card_lem_8 T a)
          (MatrixLinearNs2516.polynomial_rings_prop_of_mvpoly_poly_lem_816 hinj hH) (by rw [aeval_rename]; exact MatrixLinearNs2648)
        rcases cut with log_height_finrank_eq_zero_of_mvpoly_poly_lem | ⟨j', h_step_hyp_20028, h_step_hyp_30642, R, hR, h_exp_le_hyp_114⟩
        · left
          refine ⟨X', hX', le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q0.le)
            (Real.log_natCast_nonneg _)) hX1, MatrixLinearNs2516.abelian_heights_prop_lem_492 (by omega) ?_ log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩
          exact ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)).trans
              (hb2.trans (h_le_hyp_6498.trans hP1))
        · refine ih (j + 1) (T.erase j') (Function.update ρ j' R) X' (by omega) ?_ ?_ hX' ?_ h_exp_le_hyp_114 hX1
          · rw [Finset.card_erase_of_mem h_step_hyp_20028]
            omega
          · exact fun a => Finset.mem_erase.2 ⟨fun h => h_step_hyp_30642 ⟨a, h⟩, ht a⟩
          · intro i
            rw [Function.update_apply]
            split_ifs with hi
            · exact MatrixLinearNs2516.core_arithmetic_le_lem_6308 hR (by omega) le_rfl hb2
            · exact MatrixLinearNs2516.core_arithmetic_le_lem_6308 (hρ i) (by omega) h_step_hyp_30444
                (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
                  (MatrixLinearNs2516.mono_eq_lem_24 A (Nat.le_succ j))))
  have hQ : MatrixLinearNs2516.IsAbsLePred92 m c A + 1 ≤ (m + 2) ^ E :=
    (MatrixLinearNs2516.abs_le_lem_666 m c (by omega) A).trans
      (Nat.pow_le_pow_right (by omega) hP2)
  refine card_le_lem_1152 A 0 Finset.univ (fun _ => 0) 2 (by omega) (by rw [Finset.card_univ]; omega)
    (fun a => Finset.mem_univ _) le_rfl (fun _ => ⟨by simp, by simp [WittSubspaceNs940.mvpolyPolySuppDef_48]⟩)
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v core_arithmetic_eq_lem_15176 _ => funext fun l =>
        core_arithmetic_eq_lem_15176 l (Finset.mem_univ l)⟩ ?_
  have h2 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    rw [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  calc (MatrixLinearNs2516.IsAbsLePred92 m c A : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤
      MatrixLinearNs2516.IsAbsLePred92 m c A * 1 :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ ((m + 2) ^ E : ℕ) := by rw [mul_one]; exact Nat.cast_le.2 (by omega)
    _ ≤ J := matrix_eq_zero_lem_168

end ExplicitBounds.CountingFieldsBounds.TowerConstants
