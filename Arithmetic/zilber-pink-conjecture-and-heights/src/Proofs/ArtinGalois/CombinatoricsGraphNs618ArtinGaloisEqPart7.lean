module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.WittSubspace.CombinatoricsGraphNs618WittSubspaceLe
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraph328
public import Proofs.WittSubspace.PlacedTensorLiouvilleLogSumLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026
namespace ArtinGaloisNs324
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_of_matrix_lem_32 {D : Type} [Fintype D] (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type} (u : ℤ)
    (t : Matrix m n (𝓞 L)) : matrixDef_8 ω ((u : 𝓞 L) • t) = u • matrixDef_8 ω t := by
  ext p q
  simp only [matrixDef_8, Matrix.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

omit [NumberField L] [IsGalois ℚ L] in
theorem artin_galois_eq_lem_10324 (Q : ℕ) (n : ℕ) :
    toF (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) n) = ConvexMeasureNs2026.matrixDef_770 ((Q : L), (1 : L)) n := by
  ext u i
  simp [toF, ConvexMeasureNs2026.matrixDef_770]

omit [NumberField L] [IsGalois ℚ L] in
theorem artin_galois_eq_lem_5438 (α β : 𝓞 L) (n : ℕ) :
    toF (ConvexMeasureNs2026.matrixDef_328 α β n) = ConvexMeasureNs2026.matrixDef_328 (algebraMap (𝓞 L) L α) (algebraMap (𝓞 L) L β) n := by
  ext i j
  simp only [toF, ConvexMeasureNs2026.matrixDef_328, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem matrix_eq_lem_914 (α β : ℤ) (n : ℕ) :
    (toCoreArithmeticNs16 (ConvexMeasureNs2026.matrixDef_328 α β n) : Matrix _ _ (𝓞 L)) = ConvexMeasureNs2026.matrixDef_328 (α : 𝓞 L) (β : 𝓞 L) n := by
  ext i j
  simp only [toCoreArithmeticNs16, ConvexMeasureNs2026.matrixDef_328, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem artin_galois_eq_lem_2058 (Q v : ℕ) (n : ℕ) :
    ConvexMeasureNs2026.matrixDef_328 (1 : 𝓞 L) (-(Q : 𝓞 L)) n =
      ConvexMeasureNs2026.matrixDef_328 (1 : 𝓞 L) (v : 𝓞 L) n + ((-((Q : ℤ) + (v : ℤ)) : ℤ) : 𝓞 L) • ConvexMeasureNs2026.matrixDef_328 (0 : 𝓞 L) 1 n := by
  ext i j
  simp only [ConvexMeasureNs2026.matrixDef_328, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem artin_galois_eq_zero_lem_724 {h : ConvexMeasureReductionNs L} {k : ℕ} (E : h.ArtinGaloisNs1830 k) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) :
    E.toData2.g v 0 0 = 1 ∧ E.toData2.g v 0 1 = ((v : ℕ) : L) ∧ E.toData2.g v 1 0 = 0 ∧ E.toData2.g v 1 1 = 1 := by
  rw [E.cast v, hg v]
  simp [toF]

theorem artin_galois_prop_lem_1858 {h : ConvexMeasureReductionNs L} {k : ℕ} (E : h.ArtinGaloisNs1830 k) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {c : L} (hc : c ≠ 0) : E.toData2.MatrixLinearNs2764 (c * Q, c) := by
  refine ⟨fun h0 => hc (congrArg Prod.snd h0), fun v => ?_⟩
  obtain ⟨h_step_hyp_49946, matrix_linear_le_lem_662, -, -⟩ := artin_galois_eq_zero_lem_724 E hg v
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_step_hyp_49946, matrix_linear_le_lem_662]
  have coeff_ne_zero_of_val_lem : ((Q + (v : ℕ) : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at coeff_ne_zero_of_val_lem
  have : 1 * (c * (Q : L)) + ((v : ℕ) : L) * c = c * ((Q : L) + ((v : ℕ) : L)) := by ring
  rw [this]
  exact mul_ne_zero hc coeff_ne_zero_of_val_lem

theorem artin_galois_le_lem_888 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) (e : ℕ)
    {m m' : Multiset (Fin k)} (hm : m ≤ m') : IsCardNatDegLePred D e m e ≤ IsCardNatDegLePred D e m' e := by
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 hm
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.add_cons]
    exact (ih (Multiset.le_add_right _ _)).trans (combinatorics_graph_le_of_card_lem_4 D (by omega) a)

theorem artin_galois_eq_lem_2258 {h : ConvexMeasureReductionNs L} {k : ℕ} (E : h.ArtinGaloisNs1830 k) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he : e ≤ 2 * E.PolynomialRingsNs1248 + 1) {m : Multiset (Fin k)} (hm : m ≤ combinatoricsGraphDef_600 E.toData2) :
    (IsCardNatDegLePred E.toData2 e m e).map (ConvexMeasureNs2026.matrixDef_770 ((Q : L), (1 : L)) e) =
      (E.polynomialRingsDef_1168 e).map (ConvexMeasureNs2026.matrixDef_770 ((Q : L), (1 : L)) e) := by
  have hoff : E.toData2.MatrixLinearNs2764 ((Q : L), 1) := by simpa using artin_galois_prop_lem_1858 E hg hQ (one_ne_zero : (1 : L) ≠ 0)
  have htop : (E.toData2.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((Q : L), (1 : L)) e) =
      (E.polynomialRingsDef_1168 e).map (ConvexMeasureNs2026.matrixDef_770 ((Q : L), (1 : L)) e) := by
    rw [← E.toData2.matrix_linear_eq_lem_7538 e hoff.1, E.toData2.matrix_le_lem_62 e hoff]
  refine le_antisymm ?_ ?_
  · rw [← htop, ← card_eq_lem_82 E.toData2 he]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (artin_galois_le_lem_888 E.toData2 e hm)
  · have := artin_galois_le_lem_888 E.toData2 e (Multiset.zero_le m)
    rw [card_le_lem_1102] at this
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ this


theorem artin_galois_eq_of_matrix_lem_20 {ι κ : Type} [Fintype ι] [Fintype κ] (X : Matrix κ ι (𝓞 L)) (S : h.W.M.Sub ι) :
    MatrixLinearNs110.IsAbsExistsPred156 (matrixDef_8 h.ω X) (h.e ι S) = h.e κ (S.map (toF X)) := by
  change CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω X)) (h.e ι S) = _
  rw [show matrixMatrixDef_262 ℚ (matrixDef_8 h.ω X) = matrixDef_8 h.b (toF X) from (sum_eq_of_matrix_lem_196 h.ω h.b h.b_eq X).symm, h.e_map]

theorem padic_val_prop_of_prime_lem {k : ℕ} (E : h.ArtinGaloisNs1830 k) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.PolynomialRingsNs1248 + 1) (ℓ : Nat.Primes) (v : Fin k)
    (m : Multiset (Fin k)) (hm : v ::ₘ m ≤ combinatoricsGraphDef_600 E.toData2) :
    h.A.matrixMatrixPrimeDef ℓ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1))) +
      (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) *
        ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1))) -
          ConvexMeasureNs826.matrixLinearDef_900 (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1)))) ≤
    h.A.matrixMatrixPrimeDef ℓ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))) := by
  classical
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  obtain ⟨h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094⟩ := artin_galois_eq_zero_lem_724 E hg v
  obtain ⟨s0, hs0⟩ := WittSubspaceNs838.matrix_eq_of_coprime_lem (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) d
  have hu : (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := by omega
  have hX : matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_328 (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d) -
      ((Q : ℤ) + ((v : ℕ) : ℤ)) • matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_328 (0 : 𝓞 L) 1 d) =
      matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_328 (1 : 𝓞 L) (-(Q : 𝓞 L)) d) := by
    rw [artin_galois_eq_lem_2058 Q v d, matrix_linear_prop_lem_726, artin_galois_eq_of_matrix_lem_32, neg_smul, ← sub_eq_add_neg]
  refine WittSubspaceNs596.witt_subspace_prop_of_matrix_prime_lem_8 ℓ _ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_328 (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d))
    (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_328 (0 : 𝓞 L) 1 d)) _ hu (matrixDef_8 h.ω (toCoreArithmeticNs16 s0)) ?_
    (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) d)) ?_ ?_ ?_ ?_ ?_
  ·
    have hO : ConvexMeasureNs2026.matrixDef_328 (1 : 𝓞 L) (-(Q : 𝓞 L)) d = toCoreArithmeticNs16 (ConvexMeasureNs2026.matrixDef_328 (1 : ℤ) (-(Q : ℤ)) d) := by
      rw [matrix_eq_lem_914]; simp
    rw [hX, ← matrix_linear_prop_lem_2382, hO, ← Matrix.map_mul, hs0, Matrix.map_one _ (map_zero _) (map_one _), polynomial_rings_le_lem_974]
  · exact OrderHomClass.mono (h.e _) (combinatorics_graph_le_of_card_lem_4 E.toData2 (by omega) v)
  · rw [artin_galois_eq_of_matrix_lem_20, artin_galois_eq_of_matrix_lem_20, artin_galois_eq_lem_10324, artin_galois_eq_lem_2258 E hg hQ hd ((Multiset.le_cons_self m v).trans hm),
      artin_galois_eq_lem_2258 E hg hQ hd hm]
  · rw [hX, artin_galois_eq_of_matrix_lem_20, artin_galois_eq_lem_5438]
    simp only [map_one, map_neg, map_natCast]
    change h.e _ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1)) ⊓
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))) ⊥ = _
    rw [show matrixMatrixDef_262 ℚ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) =
        matrixDef_8 h.b (toF (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) from (sum_eq_of_matrix_lem_196 h.ω h.b h.b_eq _).symm,
      artin_galois_eq_lem_10324]
    have hb : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_8 h.b (ConvexMeasureNs2026.matrixDef_770 ((Q : L), (1 : L)) (d + 1))) (⊥ : h.A.M.Sub (Unit × h.D)) =
        h.e _ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_770 ((Q : L), (1 : L)) (d + 1)) ⊥) := by
      rw [h.matrix_fld_14, map_bot]
    rw [hb, ← map_inf]
    congr 1
    have h_step_hyp_44010 : E.toData2.MatrixLinearNs2764 (-(Q : L), -(1 : L)) := by
      simpa using artin_galois_prop_lem_1858 E hg hQ (neg_ne_zero.2 one_ne_zero : (-1 : L) ≠ 0)
    have hBc := combinatorics_graph_eq_of_card_lem E.toData2 (α := (1 : L)) (β := -(Q : L)) h_step_hyp_44010 hcard
    rw [matrix_linear_prop_lem_1500 (by simp : ((Q : L), (1 : L)) ≠ 0) d]
    dsimp only
    rw [← hBc, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_comm]
  · rw [artin_galois_eq_of_matrix_lem_20, artin_galois_eq_lem_5438]
    apply OrderHomClass.mono (h.e _)
    simp only [map_one, map_natCast]
    rw [combinatorics_graph_eq_lem_5366 E.toData2 (d + 1) v m d, h_step_hyp_49946, matrix_linear_le_lem_662]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_4 _ _
  · rw [artin_galois_eq_of_matrix_lem_20, artin_galois_eq_lem_5438]
    apply OrderHomClass.mono (h.e _)
    simp only [map_zero, map_one]
    exact combinatorics_graph_le_of_card_lem_12 E.toData2 hcard 0 1


theorem prime_prop_of_sum_lem_2 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.PolynomialRingsNs1248 + 1) (m : Multiset (Fin k))
    (hm : m ≤ combinatoricsGraphDef_600 E.toData2) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = ConvexMeasureNs826.matrixLinearDef_900 (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))) - ConvexMeasureNs826.matrixLinearDef_900 (h.e _ (E.polynomialRingsDef_1168 (d + 1))) ∧
      ∀ ℓ : Nat.Primes, h.A.matrixMatrixPrimeDef ℓ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))) +
          ENNReal.ofReal (∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v) ≤
        h.A.matrixMatrixPrimeDef ℓ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.polynomialRingsDef_1168 (d + 1))) := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun _ => le_rfl, ?_, fun ℓ => ?_⟩
    · simp [card_le_lem_1102]
    · simp [card_le_lem_1102]
  | cons v m ih =>
    obtain ⟨c, hc0, hcs, hτ⟩ := ih ((Multiset.le_cons_self m v).trans hm)
    have matrix_linear_le_lem_662 := OrderHomClass.mono (h.e (Fin (d + 1)))
      (combinatorics_graph_le_of_card_lem_4 E.toData2 (e := d + 1) (N := d + 1) (m := m) (by omega) v)
    set Δ : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1))) -
      ConvexMeasureNs826.matrixLinearDef_900 (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))) with hΔ
    have h_le_hyp_10234 : 0 ≤ Δ := by rw [hΔ]; linarith [ConvexMeasureNs826.core_arithmetic_le_lem_1328 matrix_linear_le_lem_662]
    refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, fun ℓ => ?_⟩
    · show 0 ≤ c w + (if w = v then Δ else 0)
      split_ifs <;> linarith [hc0 w]
    · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v,
        if_pos (Finset.mem_univ v), hΔ]
      ring
    · have core_arithmetic_exists_lem_630 := padic_val_prop_of_prime_lem h E hg hQ hd ℓ v m hm
      have hsum : ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * (c w + if w = v then Δ else 0) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ +
            ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
          Finset.mem_univ, if_true]
        ring
      rw [hsum]
      have hq : ENNReal.ofReal ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      calc _ ≤ h.A.matrixMatrixPrimeDef ℓ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1))) +
            ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w)) := by
            rw [← hq]; exact add_le_add le_rfl ENNReal.ofReal_add_le
        _ = (h.A.matrixMatrixPrimeDef ℓ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1))) +
            (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) := by
            rw [add_assoc]
        _ ≤ h.A.matrixMatrixPrimeDef ℓ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) :=
            add_le_add core_arithmetic_exists_lem_630 le_rfl
        _ ≤ _ := hτ ℓ


theorem log_card_le_lem_234 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.PolynomialRingsNs1248) :
    Real.log Q * (ConvexMeasureNs826.matrixLinearDef_900 (E.toData2.matrix_linear_le_lem_2438 e e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) ≤
      h.A.tau_2 (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) e)) (h.e (Fin e) (E.polynomialRingsDef_1168 e)) / Fintype.card h.D := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have hd : d + 1 ≤ 2 * E.PolynomialRingsNs1248 + 1 := by omega
  obtain ⟨c, hc0, hcs, hτ⟩ := prime_prop_of_sum_lem_2 h E hg hQ hd (combinatoricsGraphDef_600 E.toData2) le_rfl
  rw [card_eq_lem_82 E.toData2 hd, h.card_eq_fld, h.card_eq_fld] at hcs
  rw [card_eq_lem_82 E.toData2 hd] at hτ
  have h_le_hyp_4532 : h.W.ConvexMeasureNs104 (E.polynomialRingsDef_1168 (d + 1)) := by
    unfold ConvexMeasureNs2026.Data2.polynomialRingsDef_1168
    exact ConvexMeasureNs2026.MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun v =>
      CoreArithmeticNs170.ConvexMeasureNs104.map _ (ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 fun _ => (E.fin v).2 _)
  have hw : h.A.ConvexMeasureNs104 (h.e _ (E.polynomialRingsDef_1168 (d + 1))) := h.finrank_prop_lem_20 _ h_le_hyp_4532
  have hE := h.deg.summable (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) _ hw
  have h1 : ∀ ℓ : Nat.Primes, ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v ≤
      h.A.matrixMatrixPrimeDef_2 ℓ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.polynomialRingsDef_1168 (d + 1))) := fun ℓ => by
    rw [MatrixLinearNs110.matrix_ne_lem_22]
    exact (ENNReal.ofReal_le_iff_le_toReal (MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ hE)).1 (le_trans le_add_self (hτ ℓ))
  have hu : ∀ v : Fin k, (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := fun v => by omega
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v : Fin k =>
    (WittSubspaceNs838.padic_val_prime_abs_ne_zero_lem_2 (hu v)).toFinset with hs
  have diff_on_diff_exists_lem_8 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v : Fin k, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ := by
    intro v
    rw [WittSubspaceNs838.log_sum_mem_of_prime_lem_4 (s := s) (u := (Q : ℤ) + ((v : ℕ) : ℤ)) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  have h3 : ∑ ℓ ∈ s, Real.log ℓ * h.A.matrixMatrixPrimeDef_2 ℓ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.polynomialRingsDef_1168 (d + 1))) ≤ h.A.tau_2 (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.polynomialRingsDef_1168 (d + 1))) :=
    Summable.sum_le_tsum s (fun ℓ _ => mul_nonneg (diff_on_diff_exists_lem_8 ℓ) (by rw [MatrixLinearNs110.matrix_ne_lem_22]; exact ENNReal.toReal_nonneg))
      (MatrixLinearNs110.log_prime_eq_of_matrix_lem hE)
  have hcard : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.ω.index_nonempty
    exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcard]
  calc Real.log Q * (ConvexMeasureNs826.matrixLinearDef_900 (E.toData2.matrix_linear_le_lem_2438 (d + 1) (d + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (d + 1))) * Fintype.card h.D
      = ∑ v, c v * Real.log Q := by rw [← Finset.sum_mul, hcs]; ring
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * h.A.matrixMatrixPrimeDef_2 ℓ (matrixDef_8 h.ω (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (E.polynomialRingsDef_1168 (d + 1))) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (diff_on_diff_exists_lem_8 ℓ)
    _ ≤ _ := h3

end ArtinGaloisNs324
end AnalyticZeroFree.Field

