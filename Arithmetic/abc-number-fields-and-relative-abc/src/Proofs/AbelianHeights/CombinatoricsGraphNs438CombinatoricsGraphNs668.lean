import Proofs.WittSubspace.FixedDegreeDefsIndexPart2
import Proofs.WittSubspace.FixedDegreeDefsCoreArithmeticDeg
import Proofs.WittSubspace.WittSubspaceNs360SignWittSubspaceLePart2
import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrixPart2

namespace Arithmetic2.FixedDegree.CombinatoricsGraphNs438
open Fintype (card)

abbrev CombinatoricsGraphNs668 (s r W : ℕ) : Type :=
  Fin 3 × Bool × ((Fin s ⊕ Fin r) → Fin (2 * W + 1)) × (Fin s ⊕ Fin r) ×
      (Fin (s + 1) → Equiv.Perm (Fin (s + r)))

def CombinatoricsGraphNs668.combinatoricsGraphDef_18 {s r W : ℕ} (c : CombinatoricsGraphNs668 s r W) (l : Fin s ⊕ Fin r) : ℤ :=
  if c.1 = 0 then 0 else ((c.2.2.1 l : ℕ) : ℤ) - W

def CombinatoricsGraphNs668.kind {s r W : ℕ} (c : CombinatoricsGraphNs668 s r W) : Fin 3 :=
  if c.1 = 1 ∧ c.combinatoricsGraphDef_18 c.2.2.2.1 = 0 then 2 else c.1

def CombinatoricsGraphNs668.combinatoricsGraphDef {s r W : ℕ} (c : CombinatoricsGraphNs668 s r W) : WittSubspaceNs8 (Fin s ⊕ Fin r) :=
  ⟨c.kind, c.2.1, c.combinatoricsGraphDef_18, c.2.2.2.1⟩

theorem CombinatoricsGraphNs668.combinatorics_graph_eq_lem_6282 {s r W : ℕ} (c : CombinatoricsGraphNs668 s r W) : c.combinatoricsGraphDef.IsLinearRecurrenceEqZeroPred W := by
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [combinatoricsGraphDef, combinatoricsGraphDef_18]
    split_ifs
    · simp
    · have := (c.2.2.1 l).isLt
      omega
  · funext l
    simp only [combinatoricsGraphDef, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · simp [combinatoricsGraphDef_18, h]
  · simp only [combinatoricsGraphDef, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · intro h0
      exact h' ⟨h, h0⟩

theorem combinatorics_graph_eq_lem_4756 (s r W : ℕ) :
    card (CombinatoricsGraphNs668 s r W) = 3 * (2 * ((2 * W + 1) ^ (s + r) *
        ((s + r) * (s + r).factorial ^ (s + 1)))) := by
  simp only [CombinatoricsGraphNs668, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_sum]

private theorem abs_le_lem_156 (K : ℕ) (hK : 2 ≤ K) : 6 * K ≤ 4 ^ (2 * K - 2) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
    rw [h, pow_add]
    omega

theorem combinatorics_graph_le_lem_1238 {K s r W : ℕ} (hs : 0 < s) (hK : s + r ≤ K) (hW : (K + 1) ^ K ≤ W) :
    card (CombinatoricsGraphNs668 s r W) ≤ (W + 2) ^ (4 * K) := by
  rw [combinatorics_graph_eq_lem_4756]
  rcases Nat.lt_or_ge K 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : K = 1 := by omega
    norm_num
    nlinarith [Nat.zero_le W, sq_nonneg (W + 2), Nat.zero_le (W * W), Nat.zero_le (W * W * W)]
  · set n := s + r
    set A := W + 2
    have hA1 : 1 ≤ A := by omega
    have hKA : (K + 1) ^ K ≤ A := by omega
    have hfac : n.factorial ≤ A :=
      (Nat.factorial_le hK).trans ((Nat.factorial_le_pow K).trans
        ((Nat.pow_le_pow_left (by omega) K).trans hKA))
    have htwo : 2 ^ K ≤ A := (Nat.pow_le_pow_left (by omega) K).trans hKA
    have hbase : (2 * W + 1) ^ n ≤ A ^ (K + 1) := by
      calc (2 * W + 1) ^ n ≤ (2 * A) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 * A) ^ K := Nat.pow_le_pow_right (by omega) hK
        _ = 2 ^ K * A ^ K := mul_pow 2 A K
        _ ≤ A * A ^ K := Nat.mul_le_mul_right _ htwo
        _ = A ^ (K + 1) := by ring
    have h_step_hyp_4030 : n.factorial ^ (s + 1) ≤ A ^ (K + 1) :=
      (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right hA1 (by omega))
    have core_arithmetic_eq_lem_23628 : 6 * K ≤ A ^ (2 * K - 2) :=
      (abs_le_lem_156 K h2).trans (Nat.pow_le_pow_left
          ((Nat.pow_le_pow_right (by norm_num) h2).trans htwo) _)
    calc 3 * (2 * ((2 * W + 1) ^ n * (n * n.factorial ^ (s + 1))))
        = 6 * n * ((2 * W + 1) ^ n * n.factorial ^ (s + 1)) := by ring
      _ ≤ 6 * K * (A ^ (K + 1) * A ^ (K + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK) (Nat.mul_le_mul hbase h_step_hyp_4030)
      _ ≤ A ^ (2 * K - 2) * (A ^ (K + 1) * A ^ (K + 1)) := Nat.mul_le_mul_right _ core_arithmetic_eq_lem_23628
      _ = A ^ (4 * K) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega

end Arithmetic2.FixedDegree.CombinatoricsGraphNs438

namespace Arithmetic2.FixedDegree
open Fintype (card)

namespace CoreArithmeticNs3280

private def coreArithmeticDef_992 {s r W : ℕ} (c : CombinatoricsGraphNs438.CombinatoricsGraphNs668 s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem matrix_linear_eq_lem_11928 {s r W : ℕ} (κ : WittSubspaceNs8 (Fin s ⊕ Fin r)) (hκ : κ.IsLinearRecurrenceEqZeroPred W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : CombinatoricsGraphNs438.CombinatoricsGraphNs668 s r W, c.combinatoricsGraphDef = κ ∧ coreArithmeticDef_992 c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have matrix_linear_eq_lem_5150 : CombinatoricsGraphNs438.CombinatoricsGraphNs668.combinatoricsGraphDef_18
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : CombinatoricsGraphNs438.CombinatoricsGraphNs668 s r W) = κ.e := by
      funext l
      simp only [CombinatoricsGraphNs438.CombinatoricsGraphNs668.combinatoricsGraphDef_18]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [CombinatoricsGraphNs438.CombinatoricsGraphNs668.combinatoricsGraphDef, CombinatoricsGraphNs438.CombinatoricsGraphNs668.kind, matrix_linear_eq_lem_5150]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [coreArithmeticDef_992]

end CoreArithmeticNs3280

theorem core_arithmetic_eq_lem_11416 : CoreArithmeticNs3280 := by
  intro s r K W hs hK hW
  refine ⟨CombinatoricsGraphNs438.CombinatoricsGraphNs668 s r W, inferInstance, CombinatoricsGraphNs438.CombinatoricsGraphNs668.combinatoricsGraphDef,
    CoreArithmeticNs3280.coreArithmeticDef_992, CombinatoricsGraphNs438.combinatorics_graph_le_lem_1238 hs hK hW,
    CombinatoricsGraphNs438.CombinatoricsGraphNs668.combinatorics_graph_eq_lem_6282, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := CoreArithmeticNs3280.matrix_linear_eq_lem_11928 κ hκ τ
  exact ⟨c, hc, hτ⟩

end Arithmetic2.FixedDegree

namespace Arithmetic2.FixedDegree
open Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm NumberField Module
open AbcStatement (ht)

private theorem finrank_le_lem_40 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankLogDef_14 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold finrankLogDef_14
  positivity

private theorem sum_le_lem_770 {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ height_2 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold height_2
  linarith

private theorem abelian_heights_le_lem_696 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ coreArithmeticDef_1626 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = coreArithmeticDef_1626 0 b := by simp only [coreArithmeticDef_1626]; ring

private theorem abelian_heights_le_lem_624 (hF : IsCoreArithmeticLePred296) (b : ℕ) : coreArithmeticDef_1626 0 b ≤ artinGaloisDef_40 0 2 b := by
  have h := ((hF 0).2.2 (coreArithmeticDef_1626 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem abelian_heights_le_lem_1066 (hF : IsCoreArithmeticLePred296) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ artinGaloisDef_40 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ coreArithmeticDef_1626 0 g := abelian_heights_le_lem_696 g
    _ ≤ artinGaloisDef_40 0 2 g := abelian_heights_le_lem_624 hF g

theorem abelian_heights_le_lem_480 : IsWittSubspaceEqPred864 := by
  intro hF F _ _ K W g γ _ c J hK hW matrix_eq_zero_lem_168
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (artinGaloisDef_40 0 2 g : ℝ) := by
    exact_mod_cast abelian_heights_le_lem_1066 hF hK hW
  have he := finrank_le_lem_40 F
  have hh := sum_le_lem_770 c
  have hL : (0 : ℝ) ≤ (artinGaloisDef_40 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * finrankLogDef_14 F
      ≤ (artinGaloisDef_40 0 2 g : ℝ) * finrankLogDef_14 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (artinGaloisDef_40 0 2 g : ℝ) * (height_2 c + finrankLogDef_14 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := matrix_eq_zero_lem_168

end Arithmetic2.FixedDegree

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_eq_lem_1370 : MatrixStruct24 :=
  fun _ _ _ _ _ _ _ hs hX hx hV => WittSubspaceSignNs.WittSubspaceNs360.witt_subspace_prop_of_matrix_lem_4 hs hx hV hX

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.RelativeForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs830

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1238 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = abelianHeightsDef_36 c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, abelianHeightsDef_36]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [abelianHeightsDef_36]

theorem deriv_eq_of_mvpoly_poly_lem_6 {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end PolynomialRingsNs830

open PolynomialRingsNs830 in
theorem polynomial_rings_eq_lem_3760 : PolynomialRingsNs830 := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_le_hyp_8720, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [primePrimeDef, Option.elim]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1238]
    exact h_le_hyp_8720.zero i
  · simp only [primePrimeDef, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [matrixMatrixDef_194]
      field_simp [h_le_hyp_8720.ne_zero l]
    simp_rw [hcol, deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_1238, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := h_le_hyp_8720.tangent b i
    calc ∑ l, abelianHeightsDef_36 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, abelianHeightsDef_36 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree

private theorem core_arithmetic_le_lem_3900 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem core_arithmetic_le_lem_5598 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    absDef_480 d n L ≤ absDef_480 d n L' := by
  unfold absDef_480 wittSubspaceDef_362
  exact Nat.mul_le_mul_left _ (by omega)

private theorem core_arithmetic_lt_lem_868 (d n L : ℕ) : L < absDef_480 d n L := by
  unfold absDef_480 wittSubspaceDef_362
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem core_arithmetic_le_lem_2612 (h_step_hyp_55878 : IsCoreArithmeticLePred160) (d L : ℕ) :
    (coreArithmeticDef_2668 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + coreArithmeticDef_2110 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (h_step_hyp_55878 d L)

private theorem core_arithmetic_le_lem_1024 (h_eq_hyp_8428 : IsCoreArithmeticLePred12) (h_step_hyp_55878 : IsCoreArithmeticLePred160) (n d L : ℕ) :
    IsAbsPropPred10 d n 0 L ≤ 2 ^ 2 ^ (L + coreArithmeticDef_2110 d) := by
  have h : IsAbsPropPred10 d n 0 L ≤ coreArithmeticDef_2668 d L := by
    rw [IsAbsPropPred10]
    exact h_eq_hyp_8428 d _ _ (core_arithmetic_le_lem_3900 (Nat.le_add_right L (8 * (d + 3))))
  calc IsAbsPropPred10 d n 0 L ≤ coreArithmeticDef_2668 d L + 2 := by omega
    _ ≤ (coreArithmeticDef_2668 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := h_step_hyp_55878 d L

private theorem core_arithmetic_le_lem_436 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have h_step_hyp_6654 : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem abs_eq_lem_122 : IsCoreArithmeticEqPred1118 := by
  intro h_eq_hyp_8428 h_step_hyp_55878 d n s
  induction s with
  | zero =>
    intro L
    have h := core_arithmetic_lt_lem_868 d n (L + (0 + 1) * coreArithmeticDef_2110 d)
    exact (core_arithmetic_le_lem_1024 h_eq_hyp_8428 h_step_hyp_55878 n d L).trans (core_arithmetic_le_lem_3900 (by omega))
  | succ s ih =>
    intro L
    have h_step_hyp_6282 : L + coreArithmeticDef_2110 d + (s + 1) * coreArithmeticDef_2110 d = L + (s + 1 + 1) * coreArithmeticDef_2110 d := by
      ring
    have h_eq_hyp_2990 := ih (L + coreArithmeticDef_2110 d)
    rw [h_step_hyp_6282] at h_eq_hyp_2990
    have h_le_hyp_930 : L + coreArithmeticDef_2110 d ≤ L + (s + 1 + 1) * coreArithmeticDef_2110 d := by nlinarith
    have h_eq_hyp_5778 := core_arithmetic_lt_lem_868 d n (L + (s + 1 + 1) * coreArithmeticDef_2110 d)
    rw [IsAbsPropPred10]
    exact core_arithmetic_le_lem_436 (core_arithmetic_le_lem_3900 (core_arithmetic_le_lem_5598 d n (by omega)))
      ((core_arithmetic_le_lem_2612 h_step_hyp_55878 d L).trans (core_arithmetic_le_lem_3900 (by omega))) h_eq_hyp_2990

end Arithmetic2.FixedDegree

namespace Arithmetic2.FixedDegree

private theorem abs_le_lem_980 (d : ℕ) : 2 ^ d ≤ (d + 1).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ d + 1 + 1 := by omega
    calc 2 ^ d * 2 ≤ (d + 1).factorial * (d + 1 + 1) := Nat.mul_le_mul ih h2
      _ = (d + 1 + 1) * (d + 1).factorial := Nat.mul_comm _ _

private theorem core_arithmetic_le_lem_6062 (f : ℕ) (hf : 1 ≤ f) : ((f ^ 6) ^ 3 + 1) ^ 7 ≤ 128 * f ^ 126 := by
  have h1 : 1 ≤ f ^ 18 := Nat.one_le_pow _ _ hf
  have h2 : (f ^ 6) ^ 3 + 1 ≤ 2 * f ^ 18 := by
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring]; omega
  calc ((f ^ 6) ^ 3 + 1) ^ 7 ≤ (2 * f ^ 18) ^ 7 := Nat.pow_le_pow_left h2 7
    _ = 128 * f ^ 126 := by ring

private theorem discr_abs_le_of_finrank_lem_2 (d n : ℕ) :
    d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3) ^ 2) := by
  ring_nf
  nlinarith [Nat.zero_le (n * d), Nat.zero_le (n * d ^ 2), Nat.zero_le d, Nat.zero_le n]

private theorem core_arithmetic_le_lem_4436 (d n f A B C : ℕ) (hf : 24 ≤ f) (hd : d + 3 ≤ f)
    (hA : A ≤ 128 * f ^ 126) (hB : B ≤ f ^ 2) (hC : C ≤ (n + 2) * (6010 * f ^ 2)) :
    10 ^ 25 * (2 * (n + 2)) * A * B * C + d + 3 ≤ f ^ 160 * (n + 2) ^ 2 := by
  have h1 : 10 ^ 25 * (2 * (n + 2)) * A * B * C ≤
      10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) := by
    gcongr
  have h2 : 10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) =
      (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 := by ring
  have hK : 10 ^ 25 * 2 * 128 * 6010 ≤ f ^ 29 :=
    calc 10 ^ 25 * 2 * 128 * 6010 ≤ 24 ^ 29 := by norm_num
      _ ≤ f ^ 29 := Nat.pow_le_pow_left hf 29
  have h3 : (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2
        ≤ f ^ 29 * f ^ 130 * (n + 2) ^ 2 := by gcongr
      _ = f ^ 159 * (n + 2) ^ 2 := by ring
  have hf1 : 1 ≤ f := by omega
  have h4 : f ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc f = f ^ 1 * 1 := by ring
      _ ≤ f ^ 159 * (n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hf1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have h5 : 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f ^ 160 * (n + 2) ^ 2 := by
    calc 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f * (f ^ 159 * (n + 2) ^ 2) := by gcongr; omega
      _ = f ^ 160 * (n + 2) ^ 2 := by ring
  omega

theorem core_arithmetic_le_lem_6810 : IsCoreArithmeticLePred326 := by
  intro d n hd
  unfold absDef_480 wittSubspaceDef_362 Arithmetic2.One.wittSubspaceDef_38 coreArithmeticDef_2110
  have hf : 24 ≤ (d + 3).factorial := by
    have : (3 + 1).factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have h_poly_hyp_102 : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  have hB : 2 ^ d * (d + 2).factorial ≤ (d + 3).factorial ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ((abs_le_lem_980 d).trans (Nat.factorial_le (by omega)))
      (Nat.factorial_le (by omega))
  have hC : d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3).factorial ^ 2) :=
    (discr_abs_le_of_finrank_lem_2 d n).trans (by gcongr)
  exact core_arithmetic_le_lem_4436 d n _ _ _ _ hf h_poly_hyp_102 (core_arithmetic_le_lem_6062 _ (by omega)) hB hC

end Arithmetic2.FixedDegree

namespace Arithmetic2.FixedDegree
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1694

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end PolynomialRingsNs1694

theorem polynomial_rings_eq_lem_474 : PolynomialRingsNs1694 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => PolynomialRingsNs1694.witt_subspace_prop_of_mvpoly_poly_lem_190 hg (h.2.1 i),
    fun i => PolynomialRingsNs1694.witt_subspace_prop_of_mvpoly_poly_lem_190 hg (h.2.2 i)⟩

end Arithmetic2.FixedDegree
