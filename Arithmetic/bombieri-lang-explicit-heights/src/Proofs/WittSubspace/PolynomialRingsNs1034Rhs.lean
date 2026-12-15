module
public import Proofs.WittSubspace.PolynomialRingsNs106WeightedHomogEq
public import Proofs.PolynomialRings.MatrixLinearNs1894MvpolyPolyIdeal
public import Proofs.WittSubspace.PolynomialRingsNs106SuppCoeffEq
public import Proofs.ArtinGalois.PolynomialRingsNs106PolynomialRingsEq
public import Proofs.AbelianHeights.PolynomialRingsNs106AbelianHeightsEq
public import Proofs.MatrixLinear.PolynomialRingsNs106Value
public import Proofs.AbelianHeights.PolynomialRingsNs106DiscrAbsLe
public import Proofs.WittSubspace.PolynomialRingsNs106Prod66
public import Proofs.WittSubspace.WittSubspaceNs452FinPlaceNe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs1034
open WittSubspaceNs424 AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.PolynomialRingsNs106

def rhs (S : System) {F : Type} [Field F] [NumberField F] (ε C : ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, logHeightDef S.β x (S.β (.inl s)) + ε * ∑ b, logHeightDef S.β x b + (Real.log |(discr F : ℝ)| + C)

def ConvexMeasureNs48 (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.MatrixLinearNs104 x v → S.Exceptional e x ∨ logHeight (S.wittSubspaceDef_430 v) ≤ rhs S ε C x

variable {d : ℕ} (h_step_hyp_47076 : IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => L + C)
include h_step_hyp_47076

open Frames2 in
theorem inf_place_fin_place_finrank_exists_lem (S : System) (lead : S.B → S.σ) (M : S.ArtinGaloisNs80 lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset M.P.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : CoreArithmeticNs62 M.P.K F), S.MatrixLinearNs104 x v →
        (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
        ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
          (∀ w, S.wittSubspaceDef_178 lead x v (a w) ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x (a w) t ≠ 0) →
          (∀ w, S.wittSubspaceDef_178 lead x v (b w) ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x (b w) t ≠ 0) →
          infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b ≤
            ε * logHeight (fun i => z.val (M.P.x i)) + (Real.log |(discr F : ℝ)| + C) := by
  classical
  obtain ⟨G₀, hG₀⟩ := h_step_hyp_47076 M.P
    {k : S.Frame // (∀ i, combinatorics_graph_eq_of_finrank_lem M k i ≠ 0) ∧ M.P.matrixDetDef_90 (combinatorics_graph_eq_of_finrank_lem M k) ≠ 0} (fun k => combinatorics_graph_eq_of_finrank_lem M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  obtain ⟨C, hC⟩ := hG₀ d rfl
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.deriv_sum_eq_of_coeff_lem p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (combinatorics_graph_eq_of_finrank_lem M p.1 p.2)⁻¹), C, ?_⟩
  intro F _ _ hd x v z hx hG hq hX a b ha hb
  have h_step_hyp_14060 : ∀ l, HasValue z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have h_step_hyp_44744 : ∀ j l, M.P.deriv_sum_eq_of_coeff_lem j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.deriv_sum_eq_of_coeff_lem p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (combinatorics_graph_eq_of_finrank_lem M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (combinatorics_graph_eq_of_finrank_lem M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have diff_deriv_eq_lem_12 : ∀ j l, HasValue z (M.P.deriv_sum_eq_of_coeff_lem j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, h_step_hyp_44744 j l⟩) = v (M.free j).1 := by
      refine matrix_linear_eq_of_deriv_sum_lem S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, h_step_hyp_44744 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, h_step_hyp_44744 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have core_arithmetic_eq_lem_15176 := HasValue.core_arithmetic_prop_lem_8 Finset.univ fun l =>
          (HasValue.aeval h_step_hyp_14060 (pderiv l (S.ρ i))).mul (HasValue.matrix_linear_prop_lem_36 (z := z) ⟨_, h_step_hyp_44744 j l⟩)
        rw [← deriv_eq_of_mvpoly_poly_lem_214, M.zero i, map_zero] at core_arithmetic_eq_lem_15176
        rw [← core_arithmetic_eq_lem_15176.polynomial_rings_eq_zero_lem_8]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨h_step_hyp_44744 j l, congrFun hw l⟩
  have hU : ∀ k i, HasValue z (combinatorics_graph_eq_of_finrank_lem M k i) (S.wittSubspaceDef_840 lead x k (M.free i)) := by
    intro k i
    simp only [combinatorics_graph_eq_of_finrank_lem, System.wittSubspaceDef_840, div_eq_mul_inv]
    exact ((h_step_hyp_14060 _).mul ((h_step_hyp_14060 _).core_arithmetic_eq_lem_90 (hinv _))).add (HasValue.natCast _)
  have matrix_eq_zero_lem_168 : ∀ k, HasValue z (M.P.matrixDetDef_90 (combinatorics_graph_eq_of_finrank_lem M k)) (S.wittSubspaceDef_178 lead x v k) := by
    intro k
    have h := HasValue.det (z := z) (M := Matrix.of fun i j => M.P.deriv_sum_eq_of_coeff_lem j (combinatorics_graph_eq_of_finrank_lem M k i) / combinatorics_graph_eq_of_finrank_lem M k i)
      fun i j => matrix_linear_prop_lem_566 (M.P.deriv_sum_eq_of_coeff_lem j) (k.2.2 (M.free i) : ℕ) (h_step_hyp_14060 _) (h_step_hyp_14060 _) (hinv _) (diff_deriv_eq_lem_12 j _)
        (diff_deriv_eq_lem_12 j _) (hUinv k i)
    refine h.matrix_linear_eq_zero_lem_4 ?_
    rw [System.wittSubspaceDef_178, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_step_hyp_54034 : ∀ k, (S.wittSubspaceDef_178 lead x v k ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x k t ≠ 0) →
      (∀ i, combinatorics_graph_eq_of_finrank_lem M k i ≠ 0) ∧ M.P.matrixDetDef_90 (combinatorics_graph_eq_of_finrank_lem M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.polynomial_rings_eq_zero_lem_8
    · have h := matrix_eq_zero_lem_168 k
      rw [h0] at h
      exact h.polynomial_rings_eq_zero_lem_8
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_step_hyp_54034 _ (ha w)⟩) (fun w => ⟨b w, h_step_hyp_54034 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold infPlaceFinPlaceDef_4
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(matrix_eq_zero_lem_168 (a w)).matrix_linear_eq_lem_226]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.wittSubspaceDef_840 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (combinatorics_graph_eq_of_finrank_lem M (b w) i)) ≠ 1 := by
      have core_arithmetic_eq_lem_15176 : ∀ i, z.val (combinatorics_graph_eq_of_finrank_lem M (b w) i) = S.wittSubspaceDef_840 lead x (b w) (M.free i) := fun i => (hU (b w) i).matrix_linear_eq_lem_226
      simp only [core_arithmetic_eq_lem_15176]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(matrix_eq_zero_lem_168 (b w)).matrix_linear_eq_lem_226]
    by_cases h : ∃ t, w (S.wittSubspaceDef_840 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

theorem log_height_finrank_exists_lem_8 (S : System) (lead : S.B → S.σ) (hl : S.IsWittSubspaceEqPred1426 lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.MatrixLinearNs104 x v → S.IsWittSubspaceNeZeroPred14 lead x →
        S.Exceptional e x ∨ logHeight (S.wittSubspaceDef_430 v) ≤ rhs S ε C x := by
  obtain ⟨k, M, hcov⟩ := witt_subspace_eq_lem_240 mvpoly_poly_ideal_eq_lem_2 exit S lead hl
  choose G MatrixLinearNs730 hCf using fun j => inf_place_fin_place_finrank_exists_lem h_step_hyp_47076 S lead (M j) hε
  obtain ⟨e, H, hH, h_step_hyp_47216, matrix_linear_exists_lem_288⟩ := hcov G
  obtain ⟨c, hc⟩ := log_card_eq_lem_46 S lead hl
  refine ⟨e, ∑ j, |MatrixLinearNs730 j| + c * d, ?_⟩
  intro F _ _ hd x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_step_hyp_47216, hx⟩
  right
  obtain ⟨j, z, h_step_hyp_24340, h_step_hyp_31988, hzx⟩ := matrix_linear_exists_lem_288 F x v hyp hn hx
  obtain ⟨a, b, ha, hb, matrix_linear_eq_lem_8968⟩ := hc F x v hyp hn
  have hfr := hCf j F hd x v z hyp h_step_hyp_24340 h_step_hyp_31988 hzx a b ha hb
  have zmodDef_48 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
  have matrix_linear_le_lem_796 : z.val 1 = 1 := by
    rw [zmodDef_48 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, logHeightDef S.β x b := by
    refine abelian_heights_eq_lem_272 (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, matrix_linear_le_lem_796]
    · intro i
      rcases (M j).polynomial_rings_eq_lem_5546 i with h | ⟨l, h⟩
      · left
        simp only [h, matrix_linear_le_lem_796]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, zmodDef_48 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push_neg at hs
        exact absurd (witt_subspace_eq_lem_1648 S F x v hyp l hs) hxl
  have h1 : MatrixLinearNs730 j ≤ ∑ i, |MatrixLinearNs730 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (MatrixLinearNs730 i)) (Finset.mem_univ j))
  have h2 := mul_le_mul_of_nonneg_left hy hε.le
  rw [hd] at matrix_linear_eq_lem_8968
  simp only [rhs]
  linarith

open WittSubspaceNs962 in
theorem witt_subspace_exists_lem_6 (S : System) {ε : ℝ} (hε : 0 < ε) : ∃ (e : ℕ) (C : ℝ), ConvexMeasureNs48 S d ε e C := by
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, 0, fun F _ _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
    exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)) (discr_abs_le_lem_22 F)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.IsWittSubspaceEqPred1426 lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := log_height_finrank_exists_lem_8 h_step_hyp_47076 S lead hL hε
  refine ⟨max e 1, C, fun F _ _ hd x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, mvpoly_poly_prop_lem_158 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with h_step_hyp_13634
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have diff_deriv_eq_lem_12 : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (prodDef_66 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (deriv_eq_of_mvpoly_poly_lem_54 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h_step_hyp_3106 : S.MatrixLinearNs104 (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_46 (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => prodDef_66 c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, diff_deriv_eq_lem_12]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => mvpoly_poly_ne_zero_lem_322 hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have h_abs_hyp_36 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * prodDef_66 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [diff_deriv_eq_lem_12]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => h_abs_hyp_36 l, ← Finset.mul_sum, h4, mul_zero]
  have h_step_hyp_58122 : S.IsWittSubspaceNeZeroPred14 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_step_hyp_13634]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F hd _ _ h_step_hyp_3106 h_step_hyp_58122 with hE | hle
  ·
    obtain ⟨H, h_ne_zero_hyp_280, hHs, h_step_hyp_24646⟩ := hE
    refine Or.inl ⟨H, h_ne_zero_hyp_280, convex_measure_le_lem_1580 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨polynomialRingsDef_150, h_le_hyp_1824⟩ := hHs.1
    have hs := matrix_linear_eq_of_mvpoly_poly_lem_46 (β := S.β ∘ Sum.inl) h_le_hyp_1824 c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = prodDef_66 c polynomialRingsDef_150 * aeval (x ∘ Sum.inl) H := hs
    rw [h_step_hyp_24646] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (mvpoly_poly_ne_zero_lem_322 hc _)
  · right
    have hP : S.wittSubspaceDef_430 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.wittSubspaceDef_430 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.wittSubspaceDef_430]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, logHeightDef S.β (fun l => c (S.β l) * x l) b = logHeightDef S.β x b := fun b => by
      simp only [logHeightDef]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : rhs S ε C (fun l => c (S.β l) * x l) = rhs S ε C x := by
      simp only [rhs, hH]
    rw [← hP, ← hR]
    exact hle

end Arithmetic2.V.PolynomialRingsNs1034
