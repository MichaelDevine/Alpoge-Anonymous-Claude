module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264 Real
open Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (artin_galois_prop_lem_3028 artin_galois_prop_lem_1126 polynomial_rings_eq_lem_4206 artin_galois_mem_lem_24 polynomial_rings_mem_of_mvpoly_poly_lem_264 witt_subspace_le_lem_236
  combinatorics_graph_le_lem_1586 abelian_heights_le_lem_614)

namespace AbelianHeightsNs226

theorem abelian_heights_eq_lem_1862 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) :
    P.matrixDetDef_90 (P.x ∘ T) = (∏ l, P.x (T l))⁻¹ := by
  have h : (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, hD i j, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [Pair.matrixDetDef_90, h, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem inj_le_lem_42 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) : P.n ≤ P.M + 1 := by
  have hinj : Function.Injective T := hP.2.1.injective.of_comp
  simpa using Fintype.card_le_of_injective T hinj

theorem matrix_linear_le_lem_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ g + 1) : g + m * (n * 1) ≤ G g := by
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 g
  have h3 : m * (n * 1) ≤ g * (g + 1) := by rw [mul_one]; exact Nat.mul_le_mul hm hn
  nlinarith

theorem abelian_heights_prop_lem_606 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} (hf : IsWittSubspaceLePred192 g P T m k f) (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) (i : Fin N) :
    QuotOfSize (G g) P.x (f i) := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hf.2.2 i
  have mvpoly_poly_tot_deg_le_lem_206 : Bounded2 (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := prod_mem_of_mvpoly_poly_lem_12 Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => mvpoly_poly_inj_le_lem_8 (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := polynomial_rings_prop_of_mvpoly_poly_lem_300 hb (polynomial_rings_prop_of_mvpoly_poly_lem_318 mvpoly_poly_tot_deg_le_lem_206 m)
  have hs : g + m * (P.n * 1) ≤ G g := matrix_linear_le_lem_2 hG (by have := hf.2.1; omega)
    (by have := inj_le_lem_42 hf.1; have := hf.1.1; omega)
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨a, b * (∏ l, X (T l)) ^ m, witt_subspace_prop_of_mvpoly_poly_lem_190 (hs.trans' (by omega)) ha, witt_subspace_prop_of_mvpoly_poly_lem_190 hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero polynomial_rings_eq_lem_496 (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hab, abelian_heights_eq_lem_1862 hD, inv_pow, div_inv_eq_mul]
    ring

theorem log_height_eq_of_supp_sum_lem (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (a : F) :
    (Function.support fun w : Place F => log⁺ (w.norm a)).Finite ∧
      ∑ᶠ w : Place F, log⁺ (w.norm a) = logHeight₁ a := by
  obtain ⟨hn, -, mvpoly_poly_tot_deg_le_lem_206, -, h_eq_hyp_7622⟩ := hPL F
  have h1 : ∀ w : Place F, w.norm 1 = 1 := by
    intro w; cases w <;> simp [Place.norm]
  refine ⟨?_, ?_⟩
  · by_cases ha : a = 0
    · subst ha
      convert Set.finite_empty
      ext w
      simp [((hn w 0 0).2.2.2.1).mpr rfl]
    · refine (mvpoly_poly_tot_deg_le_lem_206 a ha).1.subset fun w hw => ?_
      intro h
      exact hw (by simp [show w.norm a = 1 from h])
  · have coeff_ne_zero_of_val_lem : (![a, 1] : Fin 2 → F) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    rw [logHeight₁_eq_logHeight, h_eq_hyp_7622 (Fin 2) ![a, 1] coeff_ne_zero_of_val_lem]
    refine finsum_congr fun w => ?_
    have hsup : (⨆ i : Fin 2, w.norm (![a, 1] i)) = max 1 (w.norm a) := by
      apply le_antisymm
      · exact ciSup_le fun i => by fin_cases i <;> simp [h1]
      · exact max_le (Finite.le_ciSup_of_le 1 (by simp [h1])) (Finite.le_ciSup_of_le 0 (by simp))
    rw [hsup, posLog_eq_log_max_one ((hn w a a).2.2.1)]

theorem log_height_finrank_le_lem_36 {F : Type} [Field F] [NumberField F] {M : ℕ} (y : Fin (M + 1) → F) (hy : y 0 = 1)
    (l : Fin (M + 1)) : logHeight₁ (y l) ≤ logHeight y := by
  have h : (![y l, 1] : Fin 2 → F) = y ∘ ![l, 0] := by
    ext i; fin_cases i <;> simp [hy]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end AbelianHeightsNs226

open AbelianHeightsNs226 in
theorem abelian_heights_eq_lem_2946 : AbelianHeightsNs226 := by
  intro hPL G G' hL hS hQ g P T m k N f hf hD
  have hG := hL.1
  have hP := hf.1
  have core_arithmetic_le_of_exp_norm_lem : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => (combinatorics_graph_le_lem_1586 hG hj g).trans (hL.2 g)
  have hg' : g ≤ G' g := by simpa using core_arithmetic_le_of_exp_norm_lem 0 (by norm_num)
  have h_step_hyp_40434 : G (G g) ≤ G' g := by simpa using core_arithmetic_le_of_exp_norm_lem 2 (by norm_num)
  have h_le_hyp_13138 : g ≤ G g := (Nat.le_add_right g 2).trans (witt_subspace_le_lem_236 hG g)
  let E : ArtinGaloisNs758 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hxE : ∀ b, AlgOfSize (G g) (P.x ∘ T) (P.x b) := fun b => artin_galois_prop_lem_3028 h_le_hyp_13138 (hP.2.2.1 b)
  have log_height_finrank_le_lem_62 : ∀ x, QuotOfSize (G g) P.x x → AlgOfSize (G (G g)) (P.x ∘ T) x :=
    fun x hx => (hS.2.1 E (G g) (Fin (P.M + 1))).1 P.x x hxE hx
  have halg : ∀ i, AlgOfSize (G' g) (P.x ∘ T) (f i) :=
    fun i => artin_galois_prop_lem_3028 h_step_hyp_40434 (log_height_finrank_le_lem_62 _ (abelian_heights_prop_lem_606 hG hf hD i))
  refine ⟨halg, ?_⟩
  intro F _ _ z hz c
  have hc : ∀ w, c w = ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    fun w => rfl
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hxz : ∀ b, P.x b ∈ z.A := fun b => hz _ (artin_galois_prop_lem_3028 hg' (hP.2.2.1 b))
  have h_eq_hyp_5626 : z.val 1 = 1 := by rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]; exact map_one z.φ
  have hy0 : z.val (P.x 0) = 1 := by rw [P.x_zero, h_eq_hyp_5626]
  have matrix_linear_le_lem_796 : Bounded2 (G g) (1 : MvPolynomial (Fin (P.M + 1)) ℤ) := by
    have := mvpoly_poly_tot_deg_le_lem_60 (σ := Fin (P.M + 1)) (g := G g) (m := 1) (by simpa using Nat.one_le_two_pow)
    simpa using this
  have hquot : ∀ i, QuotOfSize (G g) (fun l => z.val (P.x l)) (z.val (f i)) := by
    intro i
    obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := abelian_heights_prop_lem_606 hG hf hD i
    obtain ⟨h_mvpoly_poly_mem_hyp_4, hbv⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxz b
    obtain ⟨-, hav⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxz a
    have hinv : QuotOfSize (G g) P.x (aeval P.x b)⁻¹ :=
      ⟨1, b, matrix_linear_le_lem_796, hb, polynomial_rings_eq_lem_496, by rw [map_one, mul_inv_cancel₀ polynomial_rings_eq_lem_496]⟩
    have h_step_hyp_62490 : (aeval P.x b)⁻¹ ∈ z.A := hz _ (artin_galois_prop_lem_3028 h_step_hyp_40434 (log_height_finrank_le_lem_62 _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have coeff_ne_zero_of_val_lem : z.val (aeval P.x b) ≠ 0 := by
      intro h0
      have := artin_galois_mem_lem_24 z h_mvpoly_poly_mem_hyp_4 h_step_hyp_62490
      rw [mul_inv_cancel₀ polynomial_rings_eq_lem_496, h_eq_hyp_5626, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨a, b, ha, hb, by rwa [← hbv], ?_⟩
    rw [← hbv, ← hav, ← artin_galois_mem_lem_24 z h_mvpoly_poly_mem_hyp_4 hfA, hab]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => log_height_finrank_le_lem_36 (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_step_hyp_16406
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with h_step_hyp_60346
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hQ (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
    simp only [show ∀ y : F, ht y = logHeight₁ y / finrank ℚ F from fun _ => rfl] at h
    rw [← h_step_hyp_16406, ← h_step_hyp_60346] at h
    have hsum : (∑ l, logHeight₁ (z.val (P.x l)) / d) * d ≤ (P.M + 1) * H := by
      rw [← Finset.sum_div, div_mul_cancel₀ _ hd.ne']
      calc ∑ l, logHeight₁ (z.val (P.x l)) ≤ ∑ _l : Fin (P.M + 1), H := Finset.sum_le_sum fun l _ => hx1 l
        _ = (P.M + 1) * H := by simp
    have h2 := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_div_cancel₀ _ hd.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left hsum hA
    have hM : (1 : ℝ) ≤ P.M + 1 := by linarith [(Nat.cast_nonneg P.M : (0 : ℝ) ≤ P.M)]
    have h4 := mul_le_mul_of_nonneg_left hM (mul_nonneg hA hd.le)
    nlinarith
  have h_step_hyp_39566 := fun i => log_height_eq_of_supp_sum_lem hPL (z.val (f i))
  have h_le_hyp_5122 := fun l => log_height_eq_of_supp_sum_lem hPL (z.val (P.x (T l)))
  let S : Set (Place F) := (⋃ i, Function.support fun w : Place F => log⁺ (w.norm (z.val (f i)))) ∪
    ⋃ l, Function.support fun w : Place F => log⁺ (w.norm (z.val (P.x (T l))))
  have h_finite_hyp_166 : S.Finite := (Set.finite_iUnion fun i => (h_step_hyp_39566 i).1).union (Set.finite_iUnion fun l => (h_le_hyp_5122 l).1)
  have h_mem_hyp_1054 : Function.support c ⊆ S := by
    intro w hw
    by_contra h_step_hyp_60128
    apply hw
    simp only [S, Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at h_step_hyp_60128
    rw [hc w]
    simp [h_step_hyp_60128.1, h_step_hyp_60128.2]
  refine ⟨h_finite_hyp_166.subset h_mem_hyp_1054, ?_⟩
  have h_finite_hyp_88 : ∀ i, (Function.support fun w : Place F => log⁺ (w.norm (z.val (f i)))) ⊆ ↑h_finite_hyp_166.toFinset := by
    intro i; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hw⟩)
  have h_sum_hyp_82 : ∀ l, (Function.support fun w : Place F => log⁺ (w.norm (z.val (P.x (T l))))) ⊆ ↑h_finite_hyp_166.toFinset := by
    intro l; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inr (Set.mem_iUnion.mpr ⟨l, hw⟩)
  have h_mem_hyp_1532 : Function.support c ⊆ ↑h_finite_hyp_166.toFinset := by rw [Set.Finite.coe_toFinset]; exact h_mem_hyp_1054
  have s1 : ∑ w ∈ h_finite_hyp_166.toFinset, ∑ i, log⁺ (w.norm (z.val (f i))) = ∑ i, logHeight₁ (z.val (f i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← (h_step_hyp_39566 i).2, finsum_eq_sum_of_support_subset _ (h_finite_hyp_88 i)]
  have s2 : ∑ w ∈ h_finite_hyp_166.toFinset, ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) =
      ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [← (h_le_hyp_5122 l).2, finsum_eq_sum_of_support_subset _ (h_sum_hyp_82 l)]
  have hsplit : ∑ᶠ w, c w = ∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [finsum_eq_sum_of_support_subset c h_mem_hyp_1532, ← s1, ← s2, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsplit]
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ N * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin N, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = N * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have hn := inj_le_lem_42 hP
  have hM : P.M ≤ g := by have := hP.1; omega
  have hN : m + k + N ≤ g := hf.2.1
  have h2 : ∀ x, x ≤ g + 2 → x ≤ G^[2] g := fun x hx =>
    hx.trans ((witt_subspace_le_lem_236 hG g).trans (combinatorics_graph_le_lem_1586 hG (by norm_num : 1 ≤ 2) g))
  have hA2 : G (G g) ≤ G^[2] g := le_of_eq rfl
  have a1 := (abelian_heights_le_lem_614 hG (h2 N (by omega)) hA2).2
  have a2 := (abelian_heights_le_lem_614 hG a1 ((h2 (P.M + 1) (by omega)).trans (combinatorics_graph_le_lem_1586 hG (by norm_num) g))).2
  have mvpoly_poly_eq_lem_1986 := (abelian_heights_le_lem_614 hG (h2 2 (by omega)) (h2 m (by omega))).2
  have polynomial_rings_eq_lem_4406 := (abelian_heights_le_lem_614 hG mvpoly_poly_eq_lem_1986 ((h2 P.n (by omega)).trans (combinatorics_graph_le_lem_1586 hG (by norm_num) g))).2
  have c1 := (abelian_heights_le_lem_614 hG a2 polynomial_rings_eq_lem_4406).1
  have h_le_hyp_2696 : N * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := c1.trans (core_arithmetic_le_of_exp_norm_lem 5 (by norm_num))
  have hC : (N : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [h_step_hyp_60346]; exact_mod_cast h_le_hyp_2696
  have h_le_hyp_11054 : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ N * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((N : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg core_arithmetic_le_lem_1142 hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC h_le_hyp_11054

end Arithmetic2.DivisorialModels
