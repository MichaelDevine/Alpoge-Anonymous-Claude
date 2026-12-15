module
public import Proofs.PolynomialRings.PolynomialRingsNs464ArtinGaloisMem
public import Proofs.WittSubspace.PolynomialRingsNs464ValueWittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs1664
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem witt_subspace_eq_zero_lem_200 {K F' : Type} [Field K] [Field F'] (z : CoreArithmeticNs62 K F') :
    z.val 0 = 0 := by
  simp only [CoreArithmeticNs62.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem witt_subspace_prop_of_fin_place_lem_6 (hG : CoreArithmeticNs3170 G) (h_mem_hyp_3372 : HeightTransfer.IsValExistsPred32 G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : IsMatrixLinearEqPred736 P m k u f) (log_height_finrank_log_le_lem_8 : Sized2 P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : CoreArithmeticNs62 P.K F) (hz : IsWittSubspaceMemPred14 (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P (fun b => z.val (P.x b)) w) :
    ∃ I : Fin P.n → Fin t, P.matrixDetDef_90 (u ∘ I) ≠ 0 ∧ ∀ l, w (z.val (u (I l))) = 1 := by
  classical
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => w (z.val (P.x b))
  obtain ⟨j, hj0, hj1⟩ := witt_subspace_exists_of_fin_place_lem_16 hG log_height_finrank_log_le_lem_8 z hz w hD b hb
  by_contra hcon
  set U : Set (Fin t) := {l | w (z.val (u l)) = 1} with h_step_hyp_7584
  have hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.matrixDetDef_90 (u ∘ I) = 0 := by
    intro I hI
    by_contra matrix_eq_zero_lem_168
    exact hcon ⟨I, matrix_eq_zero_lem_168, hI⟩
  have hUc : Fintype.card U ≤ t := by
    exact (Fintype.card_le_of_injective (Subtype.val : U → Fin t) Subtype.val_injective).trans
      (Fintype.card_fin t).le
  have hcard := log_height_finrank_log_le_lem_8.card
  let a : Fin (P.M + 1) ⊕ Unit ⊕ U ⊕ U → P.K :=
    Sum.elim (fun i => P.x i / P.x b)
      (Sum.elim (fun _ => (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹)
        (Sum.elim (fun l => u l) fun l => (u l)⁻¹))
  let c : ↥Uᶜ → P.K := fun l => if w (z.val (u l)) < 1 then u l else (u l)⁻¹
  have hFa : (wittSubspaceDef_270 P T hind).ConvexMeasureNs1988 g₁ a := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    · rintro (i | _ | l | l)
      · exact log_height_finrank_log_le_lem_8.ratio i b
      · exact (log_height_finrank_log_le_lem_8.form j b).2
      · exact (log_height_finrank_log_le_lem_8.unit l).1
      · exact (log_height_finrank_log_le_lem_8.unit l).2
  have hFc : (wittSubspaceDef_270 P T hind).ConvexMeasureNs1988 g₁ c := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · have : Fintype.card ↥Uᶜ ≤ t := by
        exact (Fintype.card_le_of_injective (Subtype.val : ↥Uᶜ → Fin t) Subtype.val_injective).trans
          (Fintype.card_fin t).le
      omega
    · intro l
      change AlgOfSize g₁ (P.x ∘ T) (if w (z.val (u l)) < 1 then u l else (u l)⁻¹)
      split_ifs
      · exact (log_height_finrank_log_le_lem_8.unit l).1
      · exact (log_height_finrank_log_le_lem_8.unit l).2
  have zmodDef_48 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ i, algebraMap P.K _ (a i) ∈ O) →
      ∃ k, 1 ≤ O.valuation (algebraMap P.K _ (c k)) := by
    intro O hQ ha
    let h_step_hyp_54108 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hmem : ∀ d : P.K, d ∈ h_step_hyp_54108 ↔ algebraMap P.K _ d ∈ O := fun d => ValuationSubring.mem_comap
    have h_step_hyp_43780 : ∀ q : ℚ, (q : P.K) ∈ h_step_hyp_54108 := fun q => by
      rw [hmem, map_ratCast]
      exact hQ q
    have hb₀ : ∀ i, P.x i / P.x b ∈ h_step_hyp_54108 := fun i => (hmem _).2 (ha (Sum.inl i))
    have prop_fld_236 : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ h_step_hyp_54108 :=
      (hmem _).2 (ha (Sum.inr (Sum.inl ())))
    obtain ⟨l, h_le_hyp_14004, h_ne_zero_hyp_608, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := polynomial_rings_exists_lem_696 hF h_step_hyp_54108 h_step_hyp_43780 b hb₀ j hj0 prop_fld_236 U hU
    have key : ∀ d : P.K, d ≠ 0 → d ∈ h_step_hyp_54108 → d⁻¹ ∈ h_step_hyp_54108 → 1 ≤ O.valuation (algebraMap P.K _ d) := by
      intro d hd h1 h2
      rw [val_eq_lem_458 O ((map_ne_zero _).2 hd) ((hmem _).1 h1)
        (by rw [← map_inv₀ (algebraMap P.K _)]; exact (hmem _).1 h2)]
    refine ⟨⟨l, h_le_hyp_14004⟩, ?_⟩
    change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
    split_ifs
    · exact key _ h_ne_zero_hyp_608 val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170
    · exact key _ (inv_ne_zero h_ne_zero_hyp_608) polynomial_rings_mem_of_mvpoly_poly_lem_170 (by rwa [inv_inv])
  have ha : ∀ i, w.1 (z.val (a i)) ≤ 1 := by
    rintro (i | _ | l | l)
    · change w (z.val (P.x i / P.x b)) ≤ 1
      by_cases hxb : P.x b = 0
      · simp [hxb, witt_subspace_eq_zero_lem_200]
      · obtain ⟨hinv, -⟩ := witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.coord b).1 (log_height_finrank_log_le_lem_8.coord b).2 hxb
        rw [div_eq_mul_inv, witt_subspace_eq_lem_806 z hG hz (log_height_finrank_log_le_lem_8.coord i).1 (log_height_finrank_log_le_lem_8.coord b).2, hinv,
          map_mul, map_inv₀, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (hb i) (apply_nonneg w _)
    · exact hj1
    · exact (show w (z.val (u l)) = 1 from l.2).le
    · have h_ne_zero_hyp_608 : u l ≠ 0 := by
        intro h
        have h1 : w (z.val (u l)) = 1 := l.2
        rw [h, witt_subspace_eq_zero_lem_200, map_zero] at h1
        exact zero_ne_one h1
      change w (z.val (u l)⁻¹) ≤ 1
      rw [(witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.unit l).1 (log_height_finrank_log_le_lem_8.unit l).2 h_ne_zero_hyp_608).1, map_inv₀,
        show w (z.val (u l)) = 1 from l.2, inv_one]
  obtain ⟨N₀, hN₀, h_ne_zero_hyp_1206, k, hk⟩ := h_mem_hyp_3372 (wittSubspaceDef_270 P T hind) g₁ _ _ a c hFa hFc zmodDef_48 F z w.1 hz ha
  rw [witt_subspace_eq_of_fin_place_lem_80, one_mul] at hk
  have h1 : 1 ≤ w (z.val (if w (z.val (u k)) < 1 then u k else (u k)⁻¹)) := by
    have hN1 : w.1 (N₀ : F) = 1 := hN N₀ h_ne_zero_hyp_1206 hN₀
    rw [hN1] at hk
    exact hk
  have schemes_curves_mem_lem_272 : w (z.val (u k)) ≠ 1 := k.2
  split_ifs at h1 with hlt
  · linarith
  · have hgt : 1 < w (z.val (u k)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm schemes_curves_mem_lem_272)
    have core_arithmetic_exists_lem_758 : u k ≠ 0 := by
      intro h
      rw [h, witt_subspace_eq_zero_lem_200, map_zero] at hgt
      linarith
    rw [(witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.unit k).1 (log_height_finrank_log_le_lem_8.unit k).2 core_arithmetic_exists_lem_758).1, map_inv₀] at h1
    exact absurd h1 (not_le.2 (inv_lt_one_of_one_lt₀ hgt))

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
