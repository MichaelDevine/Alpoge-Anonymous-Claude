module
public import Proofs.CoreArithmetic.AbelianHeightsNs390BoundsAbelianHeightsLe
public import Proofs.WittSubspace.WittSubspaceNs1084IdealNormIdeal
public import Proofs.WittSubspace.WittSubspaceNs1084PrimeSpectrumFin

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.WittSubspaceNs1084

private theorem log_height_discr_le_of_mvpoly_poly_lem {G' : ℕ → ℕ} {g : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y +
      (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  have witt_subspace_eq_zero_lem_174 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [witt_subspace_eq_zero_lem_174, logHeight_zero, zero_div]
  have := (log_eq_lem_46 P F y).2.1
  have := logHeight_nonneg y
  have := discr_abs_le_lem_22 F
  positivity

theorem abelian_heights_prop_of_mvpoly_poly_lem_12 {G G' : ℕ → ℕ}
    (hL : Lift G G') (h_eq_hyp_746 : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_44320 : Field.IsMvpolyPolyExistsPred206 G) (h_step_hyp_44400 : IsWittSubspaceExistsPred222 G)
    (h_step_hyp_24588 : MatrixLinearNs768.TensorLiouvilleTellNs.IsFinrankExistsPred64 G)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T)
    (hB : IsWittSubspaceLePred192 g P T m k f)
    (hF : CoreArithmeticNs2054 g P m k f) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises P.x y) :
    Exceptional (G' (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  classical
  have hG := hL.1
  set d := finrank ℚ F
  obtain ⟨hb1, hb2, h_mem_hyp_4052, h_step_hyp_38566⟩ := core_arithmetic_le_lem_3332 hL g d
  by_cases hf : f = 0
  · exact Or.inr (log_height_discr_le_of_mvpoly_poly_lem hf hq F y hy)
  have h_le_hyp_15198 := hB.1
  have ideal_iff_lem_88 : m ≤ g := by have := hB.2.1; omega
  obtain ⟨n, R, u, h_step_hyp_5130, hnR, h_step_hyp_40982, h_step_hyp_49320, hR, hu, matrix_eq_zero_lem_168, h_step_hyp_21324⟩ := h_step_hyp_44400 g P T m k N f hf hD hB hF
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (witt_subspace_le_lem_236 hG g)
  have hg₂ : g ≤ G g + d := hg₁.trans (Nat.le_add_right _ _)
  obtain ⟨h_step_hyp_4820, h_step_hyp_56498, h_step_hyp_47716⟩ := h_step_hyp_24588 (G g + d) P T (Fin n) u (abelian_heights_prop_lem_648 hg₂ h_le_hyp_15198) hD
    (by rw [Fintype.card_fin]; omega) (fun β i => artin_galois_prop_lem_1126 hg₂ (hu β i)) matrix_eq_zero_lem_168
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_le_hyp_15198.2.1 }
  have h_step_hyp_40434 : G g + d ≤ G (G g + d) := (Nat.le_add_right _ 2).trans (witt_subspace_le_lem_236 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (h_le_hyp_15198.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := h_le_hyp_15198.1; have := witt_subspace_le_lem_236 hG g; omega
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 (G g + G (G g + d)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => artin_galois_prop_lem_3028 (by omega) (h_le_hyp_15198.2.2.1 l)⟩
  have h_step_hyp_39190 : FewOptimal (G g + G (G g + d)) E.y (h_step_hyp_5130 ∪ h_step_hyp_4820) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add h_step_hyp_40982.1 h_step_hyp_56498.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact artin_galois_prop_lem_3028 (by omega) (h_step_hyp_40982.2 a ha)
    · exact artin_galois_prop_lem_3028 (by omega) (h_step_hyp_56498.2 a ha)
  obtain ⟨h, h_eq_hyp_6446, infPlaceFinPlaceDiscrDef, h_step_hyp_53226⟩ := h_step_hyp_44320 E _ (Fin (P.M + 1)) P.x (h_step_hyp_5130 ∪ h_step_hyp_4820) matrix_linear_le_lem_2438 P.adjoin_x h_step_hyp_39190
  by_cases hyh : aeval y h = 0
  · have h_le_hyp_1368 : g ≤ G (G g + G (G g + d)) :=
      (hg₁.trans (Nat.le_add_right _ _)).trans ((Nat.le_add_right _ 2).trans (witt_subspace_le_lem_236 hG _))
    obtain ⟨H, h_ne_zero_hyp_280, h_le_hyp_3870, h_step_hyp_24646⟩ := h_eq_hyp_746.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g + d)))
      (Fin (P.M + 1)) P.x T h rfl (fun l => artin_galois_prop_lem_3028 h_le_hyp_1368 (h_le_hyp_15198.2.2.1 l)) h_eq_hyp_6446 infPlaceFinPlaceDiscrDef
    exact Or.inl ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 hb2 h_le_hyp_3870, h_step_hyp_24646 F y hy hyh⟩
  obtain ⟨z, h_step_hyp_56860, hzx⟩ := h_step_hyp_53226 F y hy hyh
  have zmodDef_48 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases h_step_hyp_47716 F z (Nat.le_add_left _ _) (fun a ha => h_step_hyp_56860 a (Finset.mem_union_right _ ha))
    with hE | h_mem_hyp_3848
  · refine Or.inl (abelian_heights_prop_lem_178 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, h_card_hyp_38, h_eq_hyp_7570, h_ne_zero_hyp_186, IsArtinGaloisLePred110, h_fin_place_finite_hyp_6, h_log_hyp_276⟩ :=
    h_step_hyp_21324 F z (fun a ha => h_step_hyp_56860 a (Finset.mem_union_left _ ha))
  rw [zmodDef_48] at h_log_hyp_276 h_ne_zero_hyp_186
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := witt_subspace_eq_lem_2602 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ IsArtinGaloisLePred110 h_fin_place_finite_hyp_6
    hR hfz hy0 h_card_hyp_38 h_eq_hyp_7570 ((log_eq_lem_46 P F y).2.2 h_ne_zero_hyp_186) h_log_hyp_276
  have hmem : ∀ i, f i ∈ z.A := fun i => h_step_hyp_56860 _ (Finset.mem_union_left _ (h_step_hyp_49320 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine log_height_le_lem_92 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hq i, ← hq j]
      ring
    have hi := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxA (p i)
    have hj := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxA (p j)
    rw [zmodDef_48] at hi hj
    rw [← hi.2, ← hj.2, ← artin_galois_mem_lem_24 z hi.1 (hmem j), ← artin_galois_mem_lem_24 z hj.1 (hmem i), hK]
  have h_sum_hyp_80 : ∑ l : Fin m, infPlaceFinPlaceDef_4 (fun a => z.val (P.matrixDetDef_90 (u a)))
      (fun a i => z.val (u a i)) (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l) ≤
        m * ((1 / ((G g + d : ℕ) + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| +
          (G (G g + d) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _
      fun l _ => h_mem_hyp_3848 (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zmodDef_48] at this
    exact_mod_cast this
  rw [(log_eq_lem_46 P F y).1]
  exact core_arithmetic_le_of_log_lem_32 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR
    (by positivity) hpf hS h_sum_hyp_80 (h_step_hyp_38566 m ideal_iff_lem_88) (by exact_mod_cast h_mem_hyp_4052 m R ideal_iff_lem_88 (by omega))

end Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390
