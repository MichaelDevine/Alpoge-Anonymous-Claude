module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs1896
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

namespace ArtinGaloisNs244

def wittSubspaceDef_960 (h : ConvexMeasureReductionNs L) (q : ℕ) {r : ℕ} (x : Fin (r - q) → h.W.M.W) : Fin r → h.W.M.W :=
  fun j => if hj : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

open Polynomial in
theorem poly_eq_lem_164 (q r : ℕ) (x : Fin (r - q) → h.W.M.W) :
    PlacedTensorLiouville.arithmeticAction h.W.M.W (toF (𝔽 := L) (ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ q : (𝓞 L)[X]) (r - q) r)) x = wittSubspaceDef_960 h q x := by
  funext j
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12]
  simp only [toF, Matrix.map_apply, ConvexMeasureNs2026.matrixCoeffDef_6, ← pow_add, Polynomial.coeff_X_pow]
  unfold wittSubspaceDef_960
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem convex_measure_eq_lem_4400 {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    PlacedTensorLiouville.arithmeticAction h.W.M.W (toF (𝔽 := L) (ConvexMeasureNs2026.artinGaloisDef_50 (𝓞 L) e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12]
  simp only [toF, Matrix.map_apply, ConvexMeasureNs2026.artinGaloisDef_50]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem core_arithmetic_iff_lem_740 {q r : ℕ} {G : h.W.M.Sub (Fin r)} {x : Fin (r - q) → h.W.M.W} :
    x ∈ (coreArithmeticDef_298 h q G).1 ↔ wittSubspaceDef_960 h q x ∈ G.1 := by
  unfold coreArithmeticDef_298
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, poly_eq_lem_164]

theorem core_arithmetic_iff_lem_968 {i r : ℕ} (hi : i < r) {G : h.W.M.Sub (Fin r)} {c : Unit → h.W.M.W} :
    c ∈ (convexMeasureDef_810 h i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold convexMeasureDef_810
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [core_arithmetic_iff_lem_740] at hx
    refine ⟨wittSubspaceDef_960 h i x, hx, fun j hj => ?_, ?_⟩
    · simp [wittSubspaceDef_960, not_le.mpr hj]
    · rw [convex_measure_eq_lem_4400 (by omega)]
      simp [wittSubspaceDef_960]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [core_arithmetic_iff_lem_740]
      convert hg using 1
      funext j
      unfold wittSubspaceDef_960
      split_ifs with hj
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [convex_measure_eq_lem_4400 (by omega)]
      funext u
      simpa using hc

theorem matrix_linear_ne_lem_76 {κ κ' : Type} [Fintype κ] [DecidableEq κ'] (σ : κ ≃ κ') (x : κ → h.W.M.W) :
    PlacedTensorLiouville.arithmeticAction h.W.M.W (matrixDef_274 L σ) x = x ∘ σ.symm := by
  funext k'
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, Finset.sum_eq_single (σ.symm k')]
  · simp [matrixDef_274]
  · intro b _ hb
    have : σ b ≠ k' := fun e => hb (by rw [← e]; simp)
    simp [matrixDef_274, this]
  · simp

theorem matrix_linear_iff_lem_1054 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ'] (σ : κ ≃ κ') {S : h.W.M.Sub κ}
    {y : κ' → h.W.M.W} : y ∈ (S.map (matrixDef_274 L σ)).1 ↔ y ∘ σ ∈ S.1 := by
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [matrix_linear_ne_lem_76]
    convert hx using 1
    funext i
    simp
  · intro hy
    refine ⟨y ∘ σ, hy, ?_⟩
    rw [matrix_linear_ne_lem_76]
    funext k'
    simp

theorem abs_lt_lem_460 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ' → h.W.M.W) :
    PlacedTensorLiouville.arithmeticAction h.W.M.W ((matrixDef_774 κ κ').map (Int.castRingHom L)) x = Sum.elim (0 : κ → h.W.M.W) x := by
  funext j
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12]
  rcases j with i | k'
  · simp [matrixDef_774]
  · simp [matrixDef_774]

theorem matrix_linear_eq_lem_9434 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ ⊕ κ' → h.W.M.W) :
    PlacedTensorLiouville.arithmeticAction h.W.M.W ((matrixDef_212 κ κ').map (Int.castRingHom L)) x = x ∘ Sum.inl := by
  funext i
  rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, Fintype.sum_sum_type]
  simp [matrixDef_212]

theorem matrix_linear_iff_lem_1040 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {x : κ' → h.W.M.W} : x ∈ (S.tensorLiouvilleDef_10 ((matrixDef_774 κ κ').map (Int.castRingHom L))).1 ↔ Sum.elim (0 : κ → h.W.M.W) x ∈ S.1 := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, abs_lt_lem_460]

theorem abs_iff_lem_30 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {y : κ → h.W.M.W} : y ∈ (S.map ((matrixDef_212 κ κ').map (Int.castRingHom L))).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Sum.inr, ?_⟩
    rw [matrix_linear_eq_lem_9434, Sum.elim_comp_inl_inr]
    exact hx
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [matrix_linear_eq_lem_9434]; rfl⟩

def convexMeasureDef_46 (a r : ℕ) (ha : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem core_arithmetic_eq_lem_23760 {a r : ℕ} (ha : a ≤ r) (i : Fin a) :
    convexMeasureDef_46 a r ha (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [convexMeasureDef_46]

theorem core_arithmetic_eq_lem_1144 {a r : ℕ} (ha : a ≤ r) (k : Fin (r - a)) :
    convexMeasureDef_46 a r ha (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [convexMeasureDef_46]

theorem core_arithmetic_eq_lem_6580 {a r : ℕ} (ha : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (convexMeasureDef_46 a r ha).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, core_arithmetic_eq_lem_23760]

theorem core_arithmetic_eq_lem_23956 {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) :
    (G.map (matrixDef_274 L (convexMeasureDef_46 a r ha).symm)).tensorLiouvilleDef_10 ((matrixDef_774 (Fin a) (Fin (r - a))).map (Int.castRingHom L)) =
      coreArithmeticDef_298 h a G := by
  refine CoreArithmeticNs170.Sub.ext fun x => ?_
  rw [matrix_linear_iff_lem_1040, matrix_linear_iff_lem_1054, core_arithmetic_iff_lem_740]
  suffices e : (Sum.elim (0 : Fin a → h.W.M.W) x ∘ (convexMeasureDef_46 a r ha).symm) = wittSubspaceDef_960 h a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (convexMeasureDef_46 a r ha).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [core_arithmetic_eq_lem_23760, wittSubspaceDef_960]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [core_arithmetic_eq_lem_1144, wittSubspaceDef_960]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem core_arithmetic_eq_lem_23806 {a r i : ℕ} (ha : a ≤ r) (hi : i < a) (G : h.W.M.Sub (Fin r)) :
    convexMeasureDef_810 h i ((G.map (matrixDef_274 L (convexMeasureDef_46 a r ha).symm)).map ((matrixDef_212 (Fin a) (Fin (r - a))).map
      (Int.castRingHom L))) = convexMeasureDef_810 h i G := by
  refine CoreArithmeticNs170.Sub.ext fun c => ?_
  rw [core_arithmetic_iff_lem_968 hi, core_arithmetic_iff_lem_968 (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [abs_iff_lem_30] at hg
    obtain ⟨z, hz⟩ := hg
    rw [matrix_linear_iff_lem_1054] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, core_arithmetic_eq_lem_6580 ha j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, core_arithmetic_eq_lem_6580 ha ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ convexMeasureDef_46 a r ha ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [abs_iff_lem_30]
      refine ⟨g ∘ convexMeasureDef_46 a r ha ∘ Sum.inr, ?_⟩
      rw [matrix_linear_iff_lem_1054]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (convexMeasureDef_46 a r ha).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, core_arithmetic_eq_lem_23760]
      exact h0 _ hj
    · simp only [Function.comp_apply, core_arithmetic_eq_lem_23760]
      exact hc

theorem core_arithmetic_eq_lem_8006 {a r j : ℕ} (ha : a ≤ r) (hj : j < r - a) (G : h.W.M.Sub (Fin r)) :
    convexMeasureDef_810 h j (coreArithmeticDef_298 h a G) = convexMeasureDef_810 h (a + j) G := by
  refine CoreArithmeticNs170.Sub.ext fun c => ?_
  rw [core_arithmetic_iff_lem_968 hj, core_arithmetic_iff_lem_968 (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [core_arithmetic_iff_lem_740] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold wittSubspaceDef_960
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold wittSubspaceDef_960
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [core_arithmetic_iff_lem_740]
      convert hg using 1
      funext t
      unfold wittSubspaceDef_960
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem matrix_le_lem_244 (G : h.W.M.Sub (Fin 1)) : convexMeasureDef_810 h 0 G = G.map (matrixDef_274 L finOneEquiv) := by
  refine CoreArithmeticNs170.Sub.ext fun c => ?_
  rw [core_arithmetic_iff_lem_968 (by norm_num), matrix_linear_iff_lem_1054]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem log_card_le_lem_180 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.ConvexMeasureNs104 S) :
    h.sumDef_304 S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.sumDef_304 (S.tensorLiouvilleDef_10 ((matrixDef_774 κ κ').map (Int.castRingHom L))) +
        h.sumDef_304 (S.map ((matrixDef_212 κ κ').map (Int.castRingHom L))) := by
  have hc := h.log_card_le_lem_242 S hS
  have key : ∀ X : ℝ, 0 ≤ X → h.sumDef_304 S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.sumDef_304 S + X - Fintype.card (κ ⊕ κ') * Real.log 2 := fun X hX => by linarith
  refine le_trans (key _ (div_nonneg ?_ (Nat.cast_nonneg _))) hc
  exact tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem log_sum_le_lem_150 {r : ℕ} {G : h.W.M.Sub (Fin r)} (hG : h.W.ConvexMeasureNs104 G) :
    h.sumDef_304 G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, h.sumDef_304 (convexMeasureDef_810 h i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using h.artin_galois_le_lem_2254 G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [matrix_le_lem_244, h.artin_galois_eq_lem_8022 _ _            hG]
  · set a := (r + 1) / 2 with ha
    have matrix_linear_eq_zero_lem_1486 : a ≤ r := by omega
    have polynomial_rings_lt_lem_106 : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : h.W.ConvexMeasureNs104 (G.map (matrixDef_274 L (convexMeasureDef_46 a r matrix_linear_eq_zero_lem_1486).symm)) := CoreArithmeticNs170.ConvexMeasureNs104.map _ hG
    have IsPolyCoeffNatDegLePred6 : h.sumDef_304 (G.map (matrixDef_274 L (convexMeasureDef_46 a r matrix_linear_eq_zero_lem_1486).symm)) = h.sumDef_304 G := h.artin_galois_eq_lem_8022 _ _ hG
    have h_eq_hyp_4572 := log_card_le_lem_180 _ hG'
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' matrix_linear_eq_zero_lem_1486]
    rw [core_arithmetic_eq_lem_23956, IsPolyCoeffNatDegLePred6, hcard] at h_eq_hyp_4572
    have h1 := ih a polynomial_rings_lt_lem_106 (G := (G.map (matrixDef_274 L (convexMeasureDef_46 a r matrix_linear_eq_zero_lem_1486).symm)).map
      ((matrixDef_212 (Fin a) (Fin (r - a))).map (Int.castRingHom L))) (CoreArithmeticNs170.ConvexMeasureNs104.map _ hG')
    have h2 := ih (r - a) hb1 (G := coreArithmeticDef_298 h a G) (CoreArithmeticNs170.ConvexMeasureNs104.comap _ hG)
    have hs1 : ∑ i ∈ Finset.range a, h.sumDef_304 (convexMeasureDef_810 h i ((G.map (matrixDef_274 L (convexMeasureDef_46 a r matrix_linear_eq_zero_lem_1486).symm)).map
        ((matrixDef_212 (Fin a) (Fin (r - a))).map (Int.castRingHom L)))) =
        ∑ i ∈ Finset.range a, h.sumDef_304 (convexMeasureDef_810 h i G) :=
      Finset.sum_congr rfl fun i hi => by rw [core_arithmetic_eq_lem_23806 matrix_linear_eq_zero_lem_1486 (Finset.mem_range.1 hi)]
    have det_eq_lem_132 : ∑ j ∈ Finset.range (r - a), h.sumDef_304 (convexMeasureDef_810 h j (coreArithmeticDef_298 h a G)) =
        ∑ j ∈ Finset.range (r - a), h.sumDef_304 (convexMeasureDef_810 h (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [core_arithmetic_eq_lem_8006 matrix_linear_eq_zero_lem_1486 (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => h.sumDef_304 (convexMeasureDef_810 h i G)) a (r - a)
    rw [Nat.add_sub_cancel' matrix_linear_eq_zero_lem_1486] at hsplit
    rw [hs1] at h1
    rw [det_eq_lem_132] at h2
    rw [hsplit]
    have h_finrank_le_hyp : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have h_step_hyp_28014 : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_eq_hyp_7126 : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub matrix_linear_eq_zero_lem_1486]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast h_step_hyp_28014
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have matrix_linear_eq_lem_5150 : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [h_finrank_le_hyp]
      push_cast
      rw [h_eq_hyp_7126]
      ring
    linarith

end ArtinGaloisNs244

open ArtinGaloisNs244 in
theorem log_sum_le_lem_166 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.ConvexMeasureNs104 G →
    h.sumDef_304 G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range q, h.sumDef_304 (convexMeasureDef_810 h i G) + h.sumDef_304 (coreArithmeticDef_298 h q G) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro r q hq G hG
  rw [one_mul]
  have hG' : h.W.ConvexMeasureNs104 (G.map (matrixDef_274 L (convexMeasureDef_46 q r hq).symm)) := CoreArithmeticNs170.ConvexMeasureNs104.map _ hG
  have IsPolyCoeffNatDegLePred6 : h.sumDef_304 (G.map (matrixDef_274 L (convexMeasureDef_46 q r hq).symm)) = h.sumDef_304 G := h.artin_galois_eq_lem_8022 _ _ hG
  have h_eq_hyp_4572 := log_card_le_lem_180 _ hG'
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [core_arithmetic_eq_lem_23956, IsPolyCoeffNatDegLePred6, hcard] at h_eq_hyp_4572
  have h1 := log_sum_le_lem_150 (CoreArithmeticNs170.ConvexMeasureNs104.map ((matrixDef_212 (Fin q) (Fin (r - q))).map (Int.castRingHom L)) hG')
  have hs1 : ∑ i ∈ Finset.range q, h.sumDef_304 (convexMeasureDef_810 h i ((G.map (matrixDef_274 L (convexMeasureDef_46 q r hq).symm)).map
      ((matrixDef_212 (Fin q) (Fin (r - q))).map (Int.castRingHom L)))) =
      ∑ i ∈ Finset.range q, h.sumDef_304 (convexMeasureDef_810 h i G) :=
    Finset.sum_congr rfl fun i hi => by rw [core_arithmetic_eq_lem_23806 hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_finrank_le_hyp : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have h_deriv_hyp_28 : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr h_finrank_le_hyp h_deriv_hyp_28 (Nat.cast_nonneg _)) hL.le
  have matrix_linear_eq_lem_5150 : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

end ArtinGaloisNs1896
end AnalyticZeroFree.Field
