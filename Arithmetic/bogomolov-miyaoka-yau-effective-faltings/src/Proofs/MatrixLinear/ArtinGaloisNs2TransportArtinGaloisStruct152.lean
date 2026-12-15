import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662
open scoped NNReal Classical Matrix

namespace MatrixLinearTransportNs

section Transport

variable {L Ω V₁ V₂ : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  [AddCommGroup V₁] [Module Ω V₁] [AddCommGroup V₂] [Module Ω V₂]

theorem ArtinGaloisStruct152 {E : V₁ →ₗ[Ω] V₂} (hE : Function.Injective E) {U : Submodule Ω V₁} {r : ℕ}
    {f : Fin r → V₂} (hf : Submodule.span Ω (Set.range f) = U.map E) :
    ∃ g : Fin r → V₁, Submodule.span Ω (Set.range g) = U ∧ ∀ i, E (g i) = f i := by
  have hmem : ∀ i, ∃ u ∈ U, E u = f i := fun i =>
    (Submodule.mem_map).1 (hf ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose g _ hg using hmem
  refine ⟨g, Submodule.map_injective_of_injective hE ?_, hg⟩
  rw [Submodule.map_span, ← Set.range_comp, show (E ∘ g) = f from funext hg, hf]

theorem matrix_linear_prop_lem_2104 {b : Valuation Ω ℝ≥0} {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hν : ∀ v, ν₁ v = ν₂ (E v)) {r : ℕ} {g : Fin r → V₁} {f : Fin r → V₂} (hg : ∀ i, E (g i) = f i)
    (h : MatrixLinearNs1310 b ν₂ f) : MatrixLinearNs1310 b ν₁ g := by
  intro a
  rw [hν, map_sum]
  simp only [map_smul, hg]
  exact h a

theorem matrix_linear_prop_of_submodule_inj_lem_4 {ν₁ : ArtinGaloisDefsNs6 L t → V₁ → ℝ≥0} {ν₂ : ArtinGaloisDefsNs6 L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    (h : MatrixLinearLocalNs ν₂ (U.map E)) : MatrixLinearLocalNs ν₁ U := by
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨r, f, hs, hon⟩ := h.1 b
    obtain ⟨g, hgs, hg⟩ := ArtinGaloisStruct152 hE hs
    exact ⟨r, g, hgs, matrix_linear_prop_lem_2104 (hν b) hg hon⟩
  · obtain ⟨N, r, f, hs, log_height_finrank_le_lem_62, a, ha, matrix_linear_ne_zero_lem_686⟩ := h.2
    obtain ⟨g, hgs, hg⟩ := ArtinGaloisStruct152 hE hs
    refine ⟨N, r, g, hgs, ?_, a, ha, fun b hb => matrix_linear_prop_lem_2104 (hν b) hg (matrix_linear_ne_zero_lem_686 b hb)⟩
    intro γ b b' hm c
    rw [hν, hν, map_sum, map_sum]
    simp only [map_smul, hg]
    exact log_height_finrank_le_lem_62 γ b b' hm c

theorem matrix_linear_eq_lem_7780 {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂} (hν : ∀ v, ν₁ v = ν₂ (E v))
    {r : ℕ} (g : Fin r → V₁) : convex_measure_eq_lem_7024 Ω ν₁ g = convex_measure_eq_lem_7024 Ω ν₂ (E ∘ g) := by
  unfold convex_measure_eq_lem_7024
  congr 1
  funext m
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hν, map_sum]
  simp only [map_smul, Function.comp_apply]

theorem matrix_linear_eq_of_submodule_inj_lem_2 (d₁ : LogNormStruct2 L t V₁ V₁ V₁) (d₂ : LogNormStruct2 L t V₂ V₂ V₂)
    {ν₁ : ArtinGaloisDefsNs6 L t → V₁ → ℝ≥0} {ν₂ : ArtinGaloisDefsNs6 L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    [FiniteDimensional Ω U] (h₁ : MatrixLinearLocalNs ν₁ U) (h₂ : MatrixLinearLocalNs ν₂ (U.map E)) : submoduleDef_78 ν₁ U = submoduleDef_78 ν₂ (U.map E) := by
  obtain ⟨hli, mvpoly_poly_submodule_exists_lem_6⟩ := lin_indep_submodule_eq_lem_10 U
  have h_submodule_hyp_18 : Submodule.span Ω (Set.range (E ∘ ArtinGaloisStruct12 U)) = U.map E := by
    rw [Set.range_comp, ← Submodule.map_span, mvpoly_poly_submodule_exists_lem_6]
  have h_lin_indep_hyp_38 : LinearIndependent Ω (E ∘ ArtinGaloisStruct12 U) := hli.map' E (LinearMap.ker_eq_bot.2 hE)
  have a₁ := (d₁.basis ν₁ _ (ArtinGaloisStruct12 U) (by rw [mvpoly_poly_submodule_exists_lem_6]; exact h₁) hli).2.1
  have a₂ := (d₂.basis ν₂ _ (E ∘ ArtinGaloisStruct12 U) (by rw [h_submodule_hyp_18]; exact h₂) h_lin_indep_hyp_38).2.1
  rw [mvpoly_poly_submodule_exists_lem_6] at a₁
  rw [h_submodule_hyp_18] at a₂
  rw [a₁, a₂]
  congr 1
  funext b
  rw [matrix_linear_eq_lem_7780 (hν b)]

end Transport

section ConvexMeasureNs240

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {m : ℕ}

variable (Ω) in
def polynomial_rings_mem_lem_2 (e : Fin m → V) : (Fin m → Ω) →ₗ[Ω] V where
  toFun w := ∑ i, w i • e i
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem sum_eq_lem_2242 (e : Fin m → V) (w : Fin m → Ω) : polynomial_rings_mem_lem_2 Ω e w = ∑ i, w i • e i := rfl

theorem inj_eq_of_lin_indep_lem {e : Fin m → V} (he : LinearIndependent Ω e) : Function.Injective (polynomial_rings_mem_lem_2 Ω e) := by
  intro w w' h
  have h0 := Fintype.linearIndependent_iff.1 he (w - w') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h)
  funext i
  exact sub_eq_zero.1 (h0 i)

theorem submodule_sum_le_lem_8 (e : Fin m → V) : (⊤ : Submodule Ω (Fin m → Ω)).map (polynomial_rings_mem_lem_2 Ω e) = .span Ω (Set.range e) := by
  ext x
  simp [Submodule.mem_span_range_iff_exists_fun, sum_eq_lem_2242]

theorem matrix_eq_lem_670 (i : Fin m) : (1 : Matrix (Fin m) (Fin m) Ω) i = Pi.single i 1 := by
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem submodule_matrix_eq_lem_10 (e : Fin m → V) (i : Fin m) : polynomial_rings_mem_lem_2 Ω e ((1 : Matrix (Fin m) (Fin m) Ω) i) = e i := by
  rw [matrix_eq_lem_670, sum_eq_lem_2242, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem submodule_matrix_eq_lem_26 (e : Fin m → V) (S : Set (Fin m)) :
    (Submodule.span Ω ((1 : Matrix (Fin m) (Fin m) Ω) '' S)).map (polynomial_rings_mem_lem_2 Ω e) = .span Ω (e '' S) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, (submodule_matrix_eq_lem_10 e j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, submodule_matrix_eq_lem_10 e j⟩

end ConvexMeasureNs240


section Line

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem artin_galois_prop_lem_1338 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) :
    submoduleDef_78 ν (⊥ : Submodule Ω V) = 0 := by
  have core_arithmetic_eq_lem_15176 : (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 (⊥ : Submodule Ω V)))) = (0 : ArtinGaloisDefsNs6 L t → ℝ) := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [convex_measure_eq_lem_7024, matrixLinearDef_900]
  unfold submoduleDef_78
  rw [core_arithmetic_eq_lem_15176]
  exact mvpolyPolySumDef_62.val_fld_2324.mvpoly_poly_eq_lem_20

variable (L t) in
def matrixLinearDef_350 (b : ArtinGaloisDefsNs6 L t) (w : Fin 1 → Ω) : ℝ≥0 := b.1 (w 0)

theorem submodule_eq_lem_420 (b : ArtinGaloisDefsNs6 L t) : MatrixLinearNs1310 b.1 (matrixLinearDef_350 L t b) (fun _ : Fin 1 => (1 : Fin 1 → Ω)) := by
  intro a
  simp [matrixLinearDef_350, Finset.univ_unique]

theorem submodule_eq_lem_400 : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Fin 1 → Ω)) = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  have hw : w = w 0 • (1 : Fin 1 → Ω) := by
    funext i
    fin_cases i
    simp
  rw [hw]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem submodule_eq_zero_lem_8 : MatrixLinearLocalNs (matrixLinearDef_350 L t) (⊤ : Submodule Ω (Fin 1 → Ω)) := by
  refine ⟨fun b => ⟨1, _, submodule_eq_lem_400, submodule_eq_lem_420 b⟩, CoreArithmeticNs172.IsWittSubspaceLePred2, 1, _, submodule_eq_lem_400, ?_, 1, one_ne_zero,
    fun b _ => submodule_eq_lem_420 b⟩
  intro γ b b' hm a
  simp only [matrixLinearDef_350, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact hm _

theorem submodule_eq_zero_lem_54 (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) : submoduleDef_78 (matrixLinearDef_350 L t) (⊤ : Submodule Ω (Fin 1 → Ω)) = 0 := by
  have d := k.val_fld_1726.degree L Ω t hB (Fin 1 → Ω) (Fin 1 → Ω) (Fin 1 → Ω)
  have h := (d.line (matrixLinearDef_350 L t) ⊤ 1 submodule_eq_zero_lem_8 Submodule.mem_top one_ne_zero).2
  have hs : (Ω ∙ (1 : Fin 1 → Ω)) = ⊤ := by
    rw [← submodule_eq_lem_400, Set.range_const]
  rw [hs] at h
  rw [h]
  unfold submoduleDef_186
  simp only [matrixLinearDef_350, Pi.one_apply, map_one, matrix_linear_eq_zero_lem_146]
  exact (k.val_fld_1726.mean L Ω t hB).val_fld_2324.mvpoly_poly_eq_lem_20

theorem matrix_linear_prop_lem_1540 (k : ArtinGaloisNs206) (hB : CoreArithmeticValuesNs L t) (i : Fin 1) :
    matrix_linear_eq_lem_192 (Ω := Ω) (matrixLinearDef_350 L t) (1 : Matrix (Fin 1) (Fin 1) Ω) i = 0 := by
  have h1 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j ≤ i}) = ⊤ := by
    rw [eq_top_iff, ← submodule_eq_lem_400]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    refine ⟨0, show (0 : Fin 1) ≤ i from (Subsingleton.elim _ _).le, ?_⟩
    funext x
    rw [Subsingleton.elim x 0]
    exact Matrix.one_apply_eq (0 : Fin 1)
  have h2 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j < i}) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨j, hj, -⟩
    exact absurd (show j < i from hj) (by simp [Subsingleton.elim j i])
  unfold matrix_linear_eq_lem_192
  rw [h1, h2, submodule_eq_zero_lem_54 k hB, artin_galois_prop_lem_1338 (k.val_fld_1726.mean L Ω t hB)]
  ring

end Line

end MatrixLinearTransportNs

open MatrixLinearTransportNs in
theorem matrix_linear_eq_lem_3578 : IsMatrixLinearEqPred734 := by
  intro k hSub h_step_hyp_53320 h_step_hyp_30800 L Ω _ _ _ t hB r ν hν s Ξ κ ε hκ diff_on_diff_exists_lem_8 hε
  have mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t := k.val_fld_1726.mean L Ω t hB
  have derivDef_48 := k.val_fld_1726.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  have IsZmodEqPred32 := k.val_fld_1726.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hμ := (derivDef_48.schemes_curves_prop_lem_1224 ν Ξ.mulVecLin ⊤ hν).1
  have hk := hSub L Ω t hB r ν hν s Ξ
  have core_arithmetic_exists_lem_758 : 0 ≤ integrable_integral_eq_of_tendsto_lem (IsLogPrimeEqPred ν Ξ) := by
    have h := hk ⊥ bot_le
    rwa [artin_galois_prop_lem_1338 mvpolyPolySumDef_62] at h
  have hle : ∀ b v, coreArithmeticDef_68 (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) ≤ ν b v := fun b v =>
    csInf_le (OrderBot.bddBelow _) ⟨v, Submodule.mem_top, Matrix.mulVecLin_apply Ξ v, rfl⟩
  have hfac : ∀ a a', Ξ *ᵥ a = Ξ *ᵥ a' → κ ⬝ᵥ a = κ ⬝ᵥ a' := fun a a' h =>
    sub_eq_zero.1 (by rw [← dotProduct_sub]; exact hκ _ (by rw [Matrix.mulVec_sub, h, sub_self]))
  obtain ⟨n', e, hli, mvpoly_poly_submodule_exists_lem_6, hsum⟩ := h_step_hyp_53320 L Ω t hB (Fin s → Ω) (fun b => coreArithmeticDef_68 (ν b) Ξ.mulVecLin ⊤)
    ((⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin) (integrable_integral_eq_of_tendsto_lem (IsLogPrimeEqPred ν Ξ)) (ε / 2) hμ hk (half_pos hε)
  rcases n' with _ | n
  ·
    have hz : ∀ v, Ξ *ᵥ v = 0 := fun v => by
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := ⟨v, trivial, rfl⟩
      rw [← mvpoly_poly_submodule_exists_lem_6, Set.range_eq_empty, Submodule.span_empty] at h
      exact (Submodule.mem_bot Ω).1 h
    have h_le_hyp_5262 : κ = 0 := funext fun i => by
      have h := hκ (Pi.single i 1) (hz _)
      rwa [dotProduct_single, mul_one] at h
    refine ⟨0, 0, 0, matrixLinearDef_350 L t, submodule_eq_zero_lem_8, fun b v => ?_, by rw [h_le_hyp_5262, Matrix.vecMul_zero],
      ⟨{0}, fun b => ⟨0, by simp, fun v _ => by simp⟩⟩, fun i => (matrix_linear_prop_lem_1540 k hB i).ge, ?_⟩
    · rw [Matrix.zero_mulVec]
      simp [matrixLinearDef_350]
    · rw [submodule_eq_zero_lem_54 k hB]
      linarith
  ·
    have h_lt_hyp_2190 := inj_eq_of_lin_indep_lem hli
    have hrange : (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (polynomial_rings_mem_lem_2 Ω e) =
        (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
      rw [submodule_sum_le_lem_8, mvpoly_poly_submodule_exists_lem_6]
    obtain ⟨h_step_hyp_53394, h_step_hyp_10506⟩ : ∃ h_step_hyp_53394 : ArtinGaloisDefsNs6 L t → (Fin (n + 1) → Ω) → ℝ≥0,
        ∀ b w, h_step_hyp_53394 b w = coreArithmeticDef_68 (ν b) Ξ.mulVecLin ⊤ (polynomial_rings_mem_lem_2 Ω e w) := ⟨_, fun _ _ => rfl⟩
    have hA : MatrixLinearLocalNs h_step_hyp_53394 ⊤ := matrix_linear_prop_of_submodule_inj_lem_4 h_lt_hyp_2190 h_step_hyp_10506 (by rw [hrange]; exact hμ)
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (polynomial_rings_mem_lem_2 Ω e) (LinearMap.ker_eq_bot.2 h_lt_hyp_2190)
    obtain ⟨π, hπ⟩ : ∃ π : Matrix (Fin (n + 1)) (Fin r) Ω, ∀ v, polynomial_rings_mem_lem_2 Ω e (π *ᵥ v) = Ξ *ᵥ v := by
      refine ⟨LinearMap.toMatrix' (P ∘ₗ Ξ.mulVecLin), fun v => ?_⟩
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (polynomial_rings_mem_lem_2 Ω e) := by
        rw [hrange]
        exact ⟨v, trivial, rfl⟩
      obtain ⟨w, -, hw⟩ := h
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, Matrix.mulVecLin_apply, ← hw,
        ← LinearMap.comp_apply P (polynomial_rings_mem_lem_2 Ω e), hP, LinearMap.id_apply]
    have hpre : ∀ j, ∃ u, Ξ *ᵥ u = e j := fun j => by
      have h : e j ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨u, -, hu⟩ := h
      exact ⟨u, hu⟩
    choose u hu using hpre
    obtain ⟨h_step_hyp_61990, h_step_hyp_43720⟩ : ∃ h_step_hyp_61990 : Fin (n + 1) → Ω, ∀ j, h_step_hyp_61990 j = κ ⬝ᵥ u j := ⟨_, fun _ => rfl⟩
    have h_step_hyp_25408 : ∀ w, Ξ *ᵥ (∑ j, w j • u j) = polynomial_rings_mem_lem_2 Ω e w := fun w => by
      rw [← Matrix.mulVecLin_apply, map_sum, sum_eq_lem_2242]
      simp only [map_smul, Matrix.mulVecLin_apply, hu]
    have h_eq_hyp_2950 : ∀ w, κ ⬝ᵥ (∑ j, w j • u j) = h_step_hyp_61990 ⬝ᵥ w := fun w => by
      simp only [dotProduct, h_step_hyp_43720, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have h_eq_hyp_322 : ∀ w a, polynomial_rings_mem_lem_2 Ω e w = Ξ *ᵥ a → h_step_hyp_61990 ⬝ᵥ w = κ ⬝ᵥ a := fun w a h => by
      rw [← h_eq_hyp_2950]
      exact hfac _ _ (by rw [h_step_hyp_25408, h])
    have h_step_hyp_17032 : IsMatrixExistsPred56 h_step_hyp_53394 h_step_hyp_61990 := by
      obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := diff_on_diff_exists_lem_8
      refine ⟨Z, fun b => ?_⟩
      obtain ⟨c, hc, h_exp_le_hyp_16⟩ := IsConvexMeasureExistsPred82 b
      refine ⟨c, hc, fun w hw => ?_⟩
      have hmem : polynomial_rings_mem_lem_2 Ω e w ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
        rw [← hrange]
        exact ⟨w, trivial, rfl⟩
      obtain ⟨a, -, ha, hna⟩ :=
        ((k.val_fld_1726.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).prop_fld_1910 (ν b) Ξ.mulVecLin ⊤ (hν.1 b)).2 _ hmem
      rw [h_eq_hyp_322 w a (by rw [← ha, Matrix.mulVecLin_apply])]
      exact h_exp_le_hyp_16 a (by rw [hna, ← h_step_hyp_10506]; exact hw)
    have cont_eq_lem_108 := k.val_fld_1726.degree L Ω t hB (Fin (n + 1) → Ω) (Fin (n + 1) → Ω) (Fin (n + 1) → Ω)
    have core_arithmetic_exists_lem_630 : ∀ i, matrix_linear_eq_lem_192 (Ω := Ω) h_step_hyp_53394 (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i =
        matrix_linear_eq_lem_192 (Ω := Ω) (fun b => coreArithmeticDef_68 (ν b) Ξ.mulVecLin ⊤) e i := fun i => by
      have hS : ∀ S : Set (Fin (n + 1)),
          submoduleDef_78 h_step_hyp_53394 (Submodule.span Ω ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) '' S)) =
            submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) Ξ.mulVecLin ⊤) (Submodule.span Ω (e '' S)) := fun S => by
        rw [← submodule_matrix_eq_lem_26 (Ω := Ω) e S]
        exact matrix_linear_eq_of_submodule_inj_lem_2 cont_eq_lem_108 IsZmodEqPred32 h_lt_hyp_2190 h_step_hyp_10506 (cont_eq_lem_108.sub _ _ _ hA le_top)
          (IsZmodEqPred32.sub _ _ _ hμ (by rw [← hrange]; exact Submodule.map_mono le_top))
      unfold matrix_linear_eq_lem_192
      rw [hS, hS]
    obtain ⟨ν', hν', hle', h_log_hyp_218, hst', h_step_hyp_25312⟩ := h_step_hyp_30800 L Ω t hB (n + 1) h_step_hyp_53394 hA h_step_hyp_61990 (ε / 2) h_step_hyp_17032 (half_pos hε)
    refine ⟨n, π, h_step_hyp_61990, ν', hν', fun b v => ?_, ?_, h_log_hyp_218, hst', ?_⟩
    · calc ν' b (π *ᵥ v) ≤ h_step_hyp_53394 b (π *ᵥ v) := hle' b _
        _ = coreArithmeticDef_68 (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) := by rw [h_step_hyp_10506, hπ]
        _ ≤ ν b v := hle b v
    · funext i
      have h := h_eq_hyp_322 (π *ᵥ Pi.single i 1) (Pi.single i 1) (hπ _)
      rwa [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at h
    · simp only [core_arithmetic_exists_lem_630] at h_step_hyp_25312
      linarith

end Arithmetic2.Parshin.ArtinGaloisNs2
