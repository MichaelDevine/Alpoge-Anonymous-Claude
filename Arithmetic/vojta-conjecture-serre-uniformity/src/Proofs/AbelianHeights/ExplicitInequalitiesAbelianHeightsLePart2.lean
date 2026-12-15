import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.AbelianHeights.CoreArithmeticNs3310BoundsWittSubspaceMvpoly

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.WittSubspaceNs1084
open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsBoundsNs
open Fintype (card)

namespace AbelianHeightsNs66

theorem abelian_heights_le_of_log_lem_2 {m k g g₁ R : ℕ} {hp hf H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R)
    (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (h_mem_hyp_3848 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + d * E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have core_arithmetic_exists_lem_828 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have diff_on_diff_exists_lem_8 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT core_arithmetic_exists_lem_828.le
  rw [div_le_iff₀ core_arithmetic_exists_lem_828]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem core_arithmetic_le_lem_4126 (hT : FinrankLogStruct6) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) :
    (m : ℝ) * artinGaloisDef_10 a F + (m + 2) * R ≤ artinGaloisDef_10 b F := by
  obtain ⟨-, hmono, IsSumExistsPred28, -, hmul⟩ := hT F
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * artinGaloisDef_10 a F ≤ artinGaloisDef_10 s F :=
    (hmul a m).trans (hmono _ _ (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ artinGaloisDef_10 s F := by
    have := IsSumExistsPred28 ((m + 2) * R)
    push_cast at this
    exact this.trans (hmono _ s (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * artinGaloisDef_10 s F ≤ artinGaloisDef_10 b F := (hmul s 2).trans (hmono _ _ h)
  push_cast at h3
  linarith

theorem abelian_heights_le_lem_658 {G G' : ℕ → ℕ} (hL : Lift G G') {g m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    2 * (m * G (G g) + (m + 2) * R) ≤ G' g := by
  have hG := hL.1
  have hg : g ≤ G^[0] g := le_rfl
  have h_le_hyp_724 : G g ≤ G^[1] g := abelian_heights_le_lem_2 hG hg
  have h_step_hyp_44150 : G (G g) ≤ G^[2] g := abelian_heights_le_lem_2 hG h_le_hyp_724
  have matrix_linear_eq_zero_lem_508 : m ≤ G^[2] g := hm.trans (combinatorics_graph_le_lem_1586 hG (Nat.zero_le 2) g)
  have h3 : m * G (G g) ≤ G^[3] g := (abelian_heights_le_lem_614 hG matrix_linear_eq_zero_lem_508 h_step_hyp_44150).2
  have hm1 : m + 2 ≤ G^[1] g := (Nat.add_le_add_right hm 2).trans (witt_subspace_le_lem_236 hG g)
  have h2 : (m + 2) * R ≤ G^[3] g :=
    (abelian_heights_le_lem_614 hG hm1 (hR.trans h_le_hyp_724)).2.trans (combinatorics_graph_le_lem_1586 hG (by norm_num) g)
  have h4 := (abelian_heights_le_lem_614 hG h3 h2).1
  have h5 := (abelian_heights_le_lem_614 hG h4 h4).1
  rw [Nat.two_mul]
  exact h5.trans ((combinatorics_graph_le_lem_1586 hG (by norm_num : 5 ≤ 99) g).trans (hL.2 g))

theorem log_height_finrank_le_of_mvpoly_poly_lem_28 (hT : FinrankLogStruct6) (h_eq_hyp_3940 : IsFinrankAbsSumExistsPred2) {B g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : Specialises P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + artinGaloisDef_10 B F := by
  have witt_subspace_eq_zero_lem_174 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [witt_subspace_eq_zero_lem_174, logHeight_zero, zero_div]
  have := (h_eq_hyp_3940 P F y).2.1
  have := logHeight_nonneg y
  have : (0 : ℝ) ≤ artinGaloisDef_10 B F := (Nat.cast_nonneg B).trans ((hT F).2.2.1 B)
  positivity

end AbelianHeightsNs66

open AbelianHeightsNs66 in
theorem abelian_heights_eq_lem_1202 : AbelianHeightsNs66 := by
  classical
  intro hT h_step_hyp_6654 h_eq_hyp_3940 G G' hL h_eq_hyp_746 h_step_hyp_44320 h_step_hyp_42626 h_step_hyp_24588 g P T m k N f 𝒞 p q h_step_hyp_15350 h_le_hyp_15198 hCB _ hpq F _ _ y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, -, h_step_hyp_38566⟩ := abelian_heights_le_lem_130 hL g
  by_cases hf : f = 0
  · exact Or.inr (log_height_finrank_le_of_mvpoly_poly_lem_28 hT h_eq_hyp_3940 hf hpq F y hy)
  obtain ⟨n, R, u, h_step_hyp_5130, hnR, h_step_hyp_40982, h_step_hyp_49320, hR, hu, matrix_eq_zero_lem_168, h_step_hyp_21324⟩ := h_step_hyp_42626 g P T m k N f 𝒞 hf h_le_hyp_15198 h_step_hyp_15350 hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (witt_subspace_le_lem_236 hG g)
  obtain ⟨h_step_hyp_4820, h_step_hyp_56498, h_step_hyp_47716⟩ := h_step_hyp_24588 (G g) P T (Fin n) u (abelian_heights_prop_lem_648 hg₁ h_le_hyp_15198) h_step_hyp_15350
    (by rw [Fintype.card_fin]; omega) (fun β i => artin_galois_prop_lem_1126 hg₁ (hu β i)) matrix_eq_zero_lem_168
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_le_hyp_15198.2.1 }
  have h_step_hyp_40434 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (witt_subspace_le_lem_236 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (h_le_hyp_15198.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := h_le_hyp_15198.1; have := witt_subspace_le_lem_236 hG g; omega
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => artin_galois_prop_lem_3028 (by omega) (h_le_hyp_15198.2.2.1 l)⟩
  have h_step_hyp_39190 : FewOptimal (G g + G (G g)) E.y (h_step_hyp_5130 ∪ h_step_hyp_4820) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add h_step_hyp_40982.1 h_step_hyp_56498.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact artin_galois_prop_lem_3028 (by omega) (h_step_hyp_40982.2 a ha)
    · exact artin_galois_prop_lem_3028 (by omega) (h_step_hyp_56498.2 a ha)
  obtain ⟨h, h_eq_hyp_6446, infPlaceFinPlaceDiscrDef, h_step_hyp_53226⟩ := h_step_hyp_44320 E _ (Fin (P.M + 1)) P.x (h_step_hyp_5130 ∪ h_step_hyp_4820) matrix_linear_le_lem_2438 P.adjoin_x h_step_hyp_39190
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, h_ne_zero_hyp_280, h_le_hyp_3870, h_step_hyp_24646⟩ := h_eq_hyp_746.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => artin_galois_prop_lem_3028 ((hg₁.trans h_step_hyp_40434).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (witt_subspace_le_lem_236 hG _)))) (h_le_hyp_15198.2.2.1 l)) h_eq_hyp_6446 infPlaceFinPlaceDiscrDef
    exact Or.inl ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 hb2 h_le_hyp_3870, h_step_hyp_24646 F y hy hyh⟩
  obtain ⟨z, h_step_hyp_56860, hzx⟩ := h_step_hyp_53226 F y hy hyh
  have zmodDef_48 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases h_step_hyp_47716 F z (fun a ha => h_step_hyp_56860 a (Finset.mem_union_right _ ha)) with hE | h_mem_hyp_3848
  · refine Or.inl (abelian_heights_prop_lem_178 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, h_card_hyp_38, h_eq_hyp_7570, h_ne_zero_hyp_186, IsArtinGaloisLePred110, h_fin_place_finite_hyp_6, h_log_hyp_276⟩ := h_step_hyp_21324 F z (fun a ha => h_step_hyp_56860 a (Finset.mem_union_left _ ha))
  rw [zmodDef_48] at h_log_hyp_276 h_ne_zero_hyp_186
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := h_step_hyp_6654 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ IsArtinGaloisLePred110 h_fin_place_finite_hyp_6 hR hfz hy0 h_card_hyp_38 h_eq_hyp_7570
    ((h_eq_hyp_3940 P F y).2.2 h_ne_zero_hyp_186) h_log_hyp_276
  have hmem : ∀ i, f i ∈ z.A := fun i => h_step_hyp_56860 _ (Finset.mem_union_left _ (h_step_hyp_49320 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine log_height_le_lem_92 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxA (p i)
    have hj := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxA (p j)
    rw [zmodDef_48] at hi hj
    rw [← hi.2, ← hj.2, ← artin_galois_mem_lem_24 z hi.1 (hmem j), ← artin_galois_mem_lem_24 z hj.1 (hmem i), hK]
  have h_sum_hyp_80 : ∑ l : Fin m, infPlaceFinPlaceDef_4 (fun a => z.val (P.matrixDetDef_90 (u a))) (fun a i => z.val (u a i)) (IsArtinGaloisLePred110 l)
      (h_fin_place_finite_hyp_6 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y + finrank ℚ F * artinGaloisDef_10 (G (G g)) F) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => h_mem_hyp_3848 (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zmodDef_48] at this
    exact_mod_cast this
  have ideal_iff_lem_88 : m ≤ g := by have := hCB.1; omega
  rw [(h_eq_hyp_3940 P F y).1]
  exact abelian_heights_le_of_log_lem_2 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR hpf hS h_sum_hyp_80
    (by exact_mod_cast h_step_hyp_38566 m ideal_iff_lem_88) (core_arithmetic_le_lem_4126 hT F (abelian_heights_le_lem_658 hL ideal_iff_lem_88 (by omega)))

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
