module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
public import Proofs.AbelianHeights.DivisorialModelsAbelianHeightsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264 Real
open Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (artin_galois_prop_lem_3028 polynomial_rings_eq_lem_4206 artin_galois_mem_lem_24 polynomial_rings_mem_of_mvpoly_poly_lem_264)
open Arithmetic2.DivisorialModels.AbelianHeightsNs226 (abelian_heights_eq_lem_1862 log_height_eq_of_supp_sum_lem log_height_finrank_le_lem_36)

namespace AbelianHeightsNs226

theorem matrix_linear_le_lem_2 {a : ℕ} {G : ℕ → ℕ} (hG : ArtinGaloisNs2378 a G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ a) :
    g + m * (n * 1) ≤ G g := by
  have h₁ : g + m * (n * 1) ≤ (a + g + 2) * (a + g + 2) := by
    have h₀ := Nat.mul_le_mul hm hn
    have h₃ : (g + 1) * (a + 1) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [show (g + 1) * (a + 1) = g * a + g + a + 1 by ring] at h₃
    rw [mul_one]
    omega
  have h₂ : (a + g + 2) * (a + g + 2) ≤ (a + g + 2) ^ 4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  exact h₁.trans (h₂.trans (hG.submodule_mem_lem_284 g))

theorem abelian_heights_prop_lem_606 {a : ℕ} {G : ℕ → ℕ} (hG : ArtinGaloisNs2378 a G) {g m k r : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K} (hT : IsPolynomialRingsLePred166 a P T) (hf : IsWittSubspaceLePred192 g P T m k f)
    (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) (i : Fin r) : QuotOfSize (G g) P.x (f i) := by
  obtain ⟨p, q, hp, hq, polynomial_rings_eq_lem_1442, hpq⟩ := hf.2.2 i
  have mvpoly_poly_tot_deg_le_lem_206 : Bounded2 (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := prod_mem_of_mvpoly_poly_lem_12 Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => mvpoly_poly_inj_le_lem_8 (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := polynomial_rings_prop_of_mvpoly_poly_lem_300 hq (polynomial_rings_prop_of_mvpoly_poly_lem_318 mvpoly_poly_tot_deg_le_lem_206 m)
  have hs : g + m * (P.n * 1) ≤ G g := matrix_linear_le_lem_2 hG (by have := hf.2.1; omega) hT.2.1
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨p, q * (∏ l, X (T l)) ^ m, witt_subspace_prop_of_mvpoly_poly_lem_190 (hs.trans' (by omega)) hp, witt_subspace_prop_of_mvpoly_poly_lem_190 hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero polynomial_rings_eq_lem_1442 (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hpq, abelian_heights_eq_lem_1862 hD, inv_pow, div_inv_eq_mul]
    ring

theorem abelian_heights_le_lem_322 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') {g m k r M n : ℕ} (hr : m + k + r ≤ g)
    (hn : n ≤ a) (hM : M + 1 ≤ a) : r * G (G g) * (M + 1) + 2 * m * n ≤ G' g := by
  have hG := hS.1
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ a + G^[j] g := fun hx hij =>
    (hx.trans (hG.combinatorics_graph_le_lem_1586 hij le_rfl)).trans (Nat.le_add_left _ _)
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.core_arithmetic_le_lem_262 i g
  have h1 : 2 ≤ G^[1] g := by have := hG.log_le_lem_14 g; simp only [Function.iterate_one]; omega
  have a1 : 4 * (r * G^[2] g + r + G^[2] g + 1) ≤ G^[3] g :=
    hG.abelian_heights_le_lem_614 (up ((by omega : r ≤ g).trans (hg 2)) le_rfl) (Nat.le_add_left _ _)
  have h_le_hyp_4932 : r * G^[2] g ≤ G^[3] g := by omega
  have a2 : 4 * (r * G^[2] g * (M + 1) + r * G^[2] g + (M + 1) + 1) ≤ G^[4] g :=
    hG.abelian_heights_le_lem_614 (up h_le_hyp_4932 le_rfl) (by omega)
  have a2' : r * G^[2] g * (M + 1) ≤ G^[4] g := by omega
  have mvpoly_poly_eq_lem_1986 : 4 * (2 * m + 2 + m + 1) ≤ G^[2] g :=
    hG.abelian_heights_le_lem_614 (up h1 le_rfl) (up ((by omega : m ≤ g).trans (hg 1)) le_rfl)
  have h_le_hyp_13800 : 2 * m ≤ G^[2] g := by omega
  have polynomial_rings_eq_lem_4406 : 4 * (2 * m * n + 2 * m + n + 1) ≤ G^[4] g := hG.abelian_heights_le_lem_614 (up h_le_hyp_13800 (by norm_num)) (by omega)
  have h_eq_hyp_4788 : 2 * m * n ≤ G^[4] g := by omega
  have c1 : 4 * (r * G^[2] g * (M + 1) * (2 * m * n) + r * G^[2] g * (M + 1) + 2 * m * n + 1) ≤ G^[5] g :=
    hG.abelian_heights_le_lem_614 (up a2' le_rfl) (up h_eq_hyp_4788 le_rfl)
  have h_eq_hyp_2988 : r * G^[2] g * (M + 1) + 2 * m * n ≤ G^[5] g := by omega
  exact h_eq_hyp_2988.trans (hS.le (by norm_num) le_rfl)

end AbelianHeightsNs226

open AbelianHeightsNs226 in
theorem abelian_heights_eq_lem_2946 : PolynomialRingsNs1842.AbelianHeightsNs226 := by
  intro hPL a G G' hS g P T m k r f hT hf hD
  have hG := hS.1
  have hP := hf.1
  have core_arithmetic_le_of_exp_norm_lem : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => hS.le hj le_rfl
  have hg' : g ≤ G' g := by simpa using core_arithmetic_le_of_exp_norm_lem 0 (by norm_num)
  have h_step_hyp_40434 : G (G g) ≤ G' g := core_arithmetic_le_of_exp_norm_lem 2 (by norm_num)
  have h_le_hyp_13138 : g ≤ G g := by simpa using hG.core_arithmetic_le_lem_262 1 g
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have hxE : ∀ b, AlgOfSize (G g) (P.x ∘ T) (P.x b) := fun b => artin_galois_prop_lem_3028 h_le_hyp_13138 (hP.2.2.1 b)
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    exact (by omega : P.M + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have log_height_finrank_le_lem_62 : ∀ x, QuotOfSize (G g) P.x x → AlgOfSize (G (G g)) (P.x ∘ T) x :=
    fun x hx => law.quot (G g) (Fin (P.M + 1)) P.x x hcard hxE hx
  have halg : ∀ i, AlgOfSize (G' g) (P.x ∘ T) (f i) :=
    fun i => artin_galois_prop_lem_3028 h_step_hyp_40434 (log_height_finrank_le_lem_62 _ (abelian_heights_prop_lem_606 hG hT hf hD i))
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
    obtain ⟨p, q, hp, hq, polynomial_rings_eq_lem_1442, hpq⟩ := abelian_heights_prop_lem_606 hG hT hf hD i
    obtain ⟨h_mem_hyp_18, hqv⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxz q
    obtain ⟨-, h_step_hyp_45388⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxz p
    have hinv : QuotOfSize (G g) P.x (aeval P.x q)⁻¹ :=
      ⟨1, q, matrix_linear_le_lem_796, hq, polynomial_rings_eq_lem_1442, by rw [map_one, mul_inv_cancel₀ polynomial_rings_eq_lem_1442]⟩
    have h_step_hyp_62490 : (aeval P.x q)⁻¹ ∈ z.A := hz _ (artin_galois_prop_lem_3028 h_step_hyp_40434 (log_height_finrank_le_lem_62 _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have coeff_ne_zero_of_val_lem : z.val (aeval P.x q) ≠ 0 := by
      intro h0
      have := artin_galois_mem_lem_24 z h_mem_hyp_18 h_step_hyp_62490
      rw [mul_inv_cancel₀ polynomial_rings_eq_lem_1442, h_eq_hyp_5626, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨p, q, hp, hq, by rwa [← hqv], ?_⟩
    rw [← hqv, ← h_step_hyp_45388, ← artin_galois_mem_lem_24 z h_mem_hyp_18 hfA, hpq]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => log_height_finrank_le_lem_36 (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_step_hyp_16406
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with h_step_hyp_60346
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hG.height (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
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
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ r * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin r, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = r * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have h_le_hyp_2696 : r * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := abelian_heights_le_lem_322 hS hf.2.1 hT.2.1 hT.2.2
  have hC : (r : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [h_step_hyp_60346]; exact_mod_cast h_le_hyp_2696
  have h_le_hyp_11054 : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ r * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((r : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg core_arithmetic_le_lem_1142 hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC h_le_hyp_11054

end Arithmetic2.PolynomialRingsNs1842
