module
public import Proofs.MatrixLinear.MatrixLinearNs12PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CoreArithmeticNs24
open Module AbcStatement Filter Matrix Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58

def matrixDef_186 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (f : Fin r → K) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

theorem det_ne_zero_lem_10 {K K' : Type} [Field K] [CharZero K] [Field K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (h : abelianHeightsDef_608 v f ≠ 0) : ((matrixDef_186 v f).map j).det ≠ 0 := by
  have e : ((matrixDef_186 v f).map j).det = j (matrixDef_186 v f).det := (RingHom.map_det j _).symm
  rw [e]
  exact (map_ne_zero j).2 h

theorem matrix_linear_eq_of_sum_lem_70 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (k : Fin r) :
    u (j (f k)) / j (f k) = (c ᵥ* (matrixDef_186 v f).map j) k := by
  simp only [hu, vecMul, dotProduct, Matrix.map_apply, matrixDef_186, Matrix.of_apply, map_div₀, Finset.sum_div,
    mul_div_assoc]

theorem matrix_linear_eq_of_sum_lem_30 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (h : Fin r → K') :
    sumDef_378 (fun k => j (f k)) h u = c ⬝ᵥ ((matrixDef_186 v f).map j *ᵥ h) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  show ∑ k, h k * (u (j (f k)) / j (f k)) = ∑ k, h k * (c ᵥ* (matrixDef_186 v f).map j) k
  exact Finset.sum_congr rfl fun k _ => by rw [matrix_linear_eq_of_sum_lem_70 j v u c hu f k]

theorem matrix_linear_eq_of_matrix_det_lem_106 {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) (hM : M.det ≠ 0) (c d : Fin r → ℚ)
    (h : ∀ a, ∑ k, c k * M a k = ∑ k, M a k * d k) : c = d := by
  refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hM (funext fun a => ?_))
  have e : ∑ k, M a k * (c k - d k) = ∑ k, c k * M a k - ∑ k, M a k * d k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  show ∑ k, M a k * (c k - d k) = 0
  rw [e, h a, sub_self]

theorem core_arithmetic_exists_lem_1176 {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) (S : Finset X.K) :
    ∃ Φ : Finset X.K, X.CombinatoricsGraphNs372 Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ := by
  classical
  have hT : ∀ i, X.T i ≠ 0 ∧ X.T i ≠ -1 := by
    intro i
    have h := X.basis.1.transcendental i
    refine ⟨fun h0 => h (h0 ▸ isAlgebraic_zero), fun h1 => h ?_⟩
    rw [h1]
    simpa using isAlgebraic_algebraMap (R := X.κ) (A := X.K) (-1)
  let Φ := (S ∪ Finset.univ.biUnion fun i => ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K)).filter (· ≠ 0)
  refine ⟨Φ, ⟨fun f hf => (Finset.mem_filter.1 hf).2, fun i => ?_⟩,
    fun f hf h0 => Finset.mem_filter.2 ⟨Finset.mem_union_left _ hf, h0⟩⟩
  have mem : ∀ y ∈ ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K), y ≠ 0 → y ∈ Φ := fun y hy h0 =>
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩), h0⟩
  obtain ⟨h0, h1⟩ := hT i
  refine ⟨mem _ (by simp) h0, mem _ (by simp) fun h => h1 (by linear_combination h), mem _ (by simp) fun h => h1 ?_⟩
  field_simp at h
  linear_combination h

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CoreArithmeticNs24

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Module AbcStatement Filter Matrix Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CoreArithmeticNs24

theorem matrix_linear_eq_lem_9354 : IsMatrixLinearEqPred1728 := by
  intro values adjoin val_fld_5466 mvpolyPolyDef_368 submodule_mem_lem_284 wittSubspaceDef_534 𝒮 X Φ r v μ hΦ core_arithmetic_eq_lem_15176 ⟨θ, hθ, h_step_hyp_61588⟩
  classical
  obtain ⟨-, -, -, h_step_hyp_5878, -, h_step_hyp_33946, -, h_step_hyp_2098⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Fin r → X.K, abelianHeightsDef_608 v f₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := h_step_hyp_61588.exists
    obtain ⟨f, -, -, hf, -⟩ := hi none
    exact ⟨f, hf⟩
  have hB₀ := det_ne_zero_lem_10 X.ι v f₀ hf₀
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin r → 𝒮.𝔸.L, (matrixDef_186 v f₀).map X.ι *ᵥ c₀ = θ :=
    ⟨((matrixDef_186 v f₀).map X.ι)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB₀), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hθ (by rw [← hc₀, show c₀ = 0 from funext h, mulVec_zero])
  obtain ⟨X', j, g, hj, hg, hgen⟩ := adjoin 𝒮 X (Fin r) fun k => c₀ k / c₀ i₀
  have hg₁ : g i₀ = 1 := X'.ι.injective (by rw [hg, map_one, div_self hi₀])
  have h_step_hyp_42924 : c₀ = c₀ i₀ • fun k => X'.ι (g k) := funext fun k => by
    show c₀ k = c₀ i₀ * X'.ι (g k)
    rw [hg]
    field_simp
  have h_step_hyp_61394 : ∀ (f : Fin r → X.K) (h : Fin r → X'.K), (matrixDef_186 v f).map X.ι *ᵥ (fun k => X'.ι (h k)) =
      fun a => X'.ι (((matrixDef_186 v f).map j *ᵥ h) a) := by
    intro f h
    funext a
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hj]
  obtain ⟨W, hW, hsurj, hinv⟩ := val_fld_5466 𝒮 X X' j r v hj core_arithmetic_eq_lem_15176.1
  have hA₀ := det_ne_zero_lem_10 j v f₀ hf₀
  have h_eq_hyp_158 : ∀ y : Fin r → X'.K, ∃ u ∈ W, ∀ k, u (j (f₀ k)) / j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, h_step_hyp_61118⟩ := hsurj (y ᵥ* ((matrixDef_186 v f₀).map j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [matrix_linear_eq_of_sum_lem_70 j v u _ h_step_hyp_61118, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ W, (∀ k, u (j (f₀ k)) / j (f₀ k) = 0 ∧ u (g k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨-, c, hc⟩ := (hW.mem_iff u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← matrix_linear_eq_of_sum_lem_70 j v u c hc]
      exact (h k).1)
    exact hgen u (fun x => by simp [hc, hc0]) fun k => (h k).2
  obtain ⟨finrank_exists_lem_34, cn, b, h_le_hyp_10134, core_arithmetic_mem_lem_832, hb, h_mem_hyp_2074, h_eq_hyp_996, det_exists_lem_30, sumDef_264, h_integral_hyp_2, diff_det_eq_of_matrix_lem_6⟩ :=
    mvpolyPolyDef_368 X'.K (Fin r) W (fun k => j (f₀ k)) g (hinv core_arithmetic_eq_lem_15176) ⟨i₀, hg₁⟩ h_eq_hyp_158 hsep
  have h_step_hyp_14332 : ∀ u ∈ W, ∀ x ∈ X'.κ, u x = 0 := fun u hu => ((hW.mem_iff u).1 hu).1
  have h_step_hyp_63144 : ∀ x, b x ∈ W := fun x => h_mem_hyp_2074 ▸ Submodule.subset_span ⟨x, rfl⟩
  let e := Fintype.equivFin ((Fin finrank_exists_lem_34 ⊕ Fin cn) ⊕ Unit)
  have h_eq_hyp_4730 : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = W := by
    rw [← h_mem_hyp_2074]
    exact congrArg _ (e.symm.surjective.range_comp b)
  have h_step_hyp_58656 : X'.MatrixLinearNs220 fun a => b (e.symm a) := ⟨fun a => h_step_hyp_14332 _ (h_step_hyp_63144 _), hb.comp _ e.symm.injective⟩
  obtain ⟨good, h_step_hyp_58940⟩ : ∃ good : Finset (Fin r → Φ), ∀ F, F ∈ good ↔ abelianHeightsDef_608 v (fun k => (F k : X.K)) ≠ 0 :=
    ⟨Finset.univ.filter fun F => abelianHeightsDef_608 v (fun k => (F k : X.K)) ≠ 0, fun F => by simp⟩
  obtain ⟨diffOnDiffProdDef, constantH⟩ : ∃ diffOnDiffProdDef : (Fin r → Φ) → Fin r → X'.K, ∀ F ∈ good,
      (matrixDef_186 v fun k => (F k : X.K)).map j *ᵥ diffOnDiffProdDef F = (matrixDef_186 v f₀).map j *ᵥ g :=
    ⟨fun F => ((matrixDef_186 v fun k => (F k : X.K)).map j)⁻¹ *ᵥ ((matrixDef_186 v f₀).map j *ᵥ g), fun F hF => by
      dsimp only
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_lem_10 j v _ ((h_step_hyp_58940 F).1 hF))),
        one_mulVec]⟩
  obtain ⟨𝒯, h_step_hyp_14498⟩ : ∃ 𝒯 : Finset ((Fin r → X'.K) × (Fin r → X'.K)),
      ∀ p, p ∈ 𝒯 ↔ ∃ F ∈ good, ((fun k => j (F k : X.K)), diffOnDiffProdDef F) = p := ⟨good.image _, fun p => Finset.mem_image⟩
  obtain ⟨Φ', h_step_hyp_48670, hsub⟩ := core_arithmetic_exists_lem_1176 X' (Φ.image j ∪ 𝒯.biUnion fun p =>
    Finset.univ.biUnion fun kl : Fin r × Fin r => {p.2 kl.1 / p.2 kl.2, 1 + p.2 kl.1 / p.2 kl.2})
  have h_mem_hyp_1876 : ∀ f ∈ Φ, j f ∈ Φ' := fun f hf =>
    hsub _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero j).2 (hΦ.1 f hf))
  have h_mem_hyp_1642 : ∀ p ∈ 𝒯, (∀ x, sumDef_378 p.1 p.2 (b x) = sumDef_378 (fun k => j (f₀ k)) g (b x)) ∧ ∀ k l,
      (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ') ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ') := by
    intro p hp
    refine ⟨fun x => ?_, fun k l => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := (h_step_hyp_14498 p).1 hp
      obtain ⟨-, c, hc⟩ := (hW.mem_iff (b x)).1 (h_step_hyp_63144 x)
      exact (matrix_linear_eq_of_sum_lem_30 j v (b x) c hc _ (diffOnDiffProdDef F)).trans
        ((congrArg (c ⬝ᵥ ·) (constantH F hF)).trans (matrix_linear_eq_of_sum_lem_30 j v (b x) c hc f₀ g).symm)
    · have mem : ∀ y ∈ ({p.2 k / p.2 l, 1 + p.2 k / p.2 l} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (hsub y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (by simp), mem _ (by simp)⟩
  have h_eq_hyp_9320 : ∀ᶠ i in 𝒮.U, ∀ F ∈ good, (∀ a, 𝒮.𝔸.val i (θ a) = ∑ k,
      𝒮.𝔸.val i (((matrixDef_186 v fun k => (F k : X.K)).map X.ι) a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (diffOnDiffProdDef F k))) ∧
      ((((matrixDef_186 v fun k => (F k : X.K)).map X.ι).map (𝒮.𝔸.val i)).det ≠ 0) := by
    refine (Filter.eventually_all_finset good).2 fun F hF => ?_
    have h_step_hyp_52620 : θ = (matrixDef_186 v fun k => (F k : X.K)).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (diffOnDiffProdDef F k)) :=
      calc θ = (matrixDef_186 v f₀).map X.ι *ᵥ c₀ := hc₀.symm
        _ = (matrixDef_186 v f₀).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (g k)) := congrArg _ h_step_hyp_42924
        _ = _ := by rw [mulVec_smul, mulVec_smul, h_step_hyp_61394, h_step_hyp_61394, constantH F hF]
    obtain ⟨B, hB⟩ : ∃ B, B = (matrixDef_186 v fun k => (F k : X.K)).map X.ι := ⟨_, rfl⟩
    rw [← hB] at h_step_hyp_52620 ⊢
    have core_arithmetic_eq_lem_21894 : B.det ≠ 0 := hB ▸ det_ne_zero_lem_10 X.ι v _ ((h_step_hyp_58940 F).1 hF)
    have abs_sum_prod_mem_lem_24 : ∀ᶠ i in 𝒮.U, ∀ a, 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (diffOnDiffProdDef F k))) =
        ∑ k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (diffOnDiffProdDef F k))) :=
      Filter.eventually_all.2 fun a => (h_step_hyp_33946 (Fin r) Finset.univ fun k => B a k * (c₀ i₀ * X'.ι (diffOnDiffProdDef F k))).mono
        fun i h => h.1
    have core_arithmetic_prop_lem_356 : ∀ᶠ i in 𝒮.U, ∀ a k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (diffOnDiffProdDef F k))) =
        𝒮.𝔸.val i (B a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (diffOnDiffProdDef F k)) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun k => 𝒮.𝔸.val_mul _ _
    filter_upwards [abs_sum_prod_mem_lem_24, core_arithmetic_prop_lem_356, h_step_hyp_2098 (Fin r) B, h_step_hyp_5878 _ core_arithmetic_eq_lem_21894] with i hs hm hd hn
    refine ⟨fun a => ?_, by rwa [← hd]⟩
    rw [h_step_hyp_52620]
    show 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (diffOnDiffProdDef F k))) = _
    rw [hs a]
    exact Finset.sum_congr rfl fun k _ => hm a k
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ' ∧ X'.MatrixLinearNs2364 i w (p.1 k) ∧
      padicNormAbsPrimeDef w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (p.2 k))) ≤ bound 𝒮 μ i w := by
    filter_upwards [h_step_hyp_61588, h_eq_hyp_9320] with i hi hl w
    obtain ⟨f, c, hfc, hf, h_cont_hyp_32⟩ := hi w
    let F : Fin r → Φ := fun k => ⟨f k, (hfc k).1⟩
    have hF : F ∈ good := (h_step_hyp_58940 F).2 hf
    have hcd := matrix_linear_eq_of_matrix_det_lem_106 _ (hl F hF).2 c (fun k => 𝒮.𝔸.val i (c₀ i₀ * X'.ι (diffOnDiffProdDef F k)))
      fun a => (h_cont_hyp_32 a).symm.trans ((hl F hF).1 a)
    refine ⟨((fun k => j (f k)), diffOnDiffProdDef F), (h_step_hyp_14498 _).2 ⟨F, hF, rfl⟩, fun k => ⟨h_mem_hyp_1876 _ (hfc k).1, ?_, ?_⟩⟩
    · intro q hq hE
      show padicNormAbsPrimeDef w (𝒮.𝔸.val i (X'.ι (j (f k)))) = 1
      rw [hj]
      exact (hfc k).2.1 q hq hE
    · show padicNormAbsPrimeDef w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (diffOnDiffProdDef F k))) ≤ _
      calc _ = padicNormAbsPrimeDef w (c k) := by rw [hcd]
        _ ≤ _ := (hfc k).2.2
  have h_eq_hyp_1620 := wittSubspaceDef_534 𝒮 X' Φ' r finrank_exists_lem_34 cn _ (fun k => j (f₀ k)) g b (fun a => b (e.symm a)) (c₀ i₀) μ 𝒯 h_step_hyp_48670
    ⟨fun a => h_step_hyp_14332 _ (h_step_hyp_63144 a), hb⟩ h_step_hyp_58656 hi₀ (by rw [h_mem_hyp_2074, h_eq_hyp_4730]) (by rw [h_mem_hyp_2074]; exact hinv core_arithmetic_eq_lem_15176) det_exists_lem_30 sumDef_264 h_integral_hyp_2
    diff_det_eq_of_matrix_lem_6 h_mem_hyp_1642 matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_finrank_le_hyp_142 := submodule_mem_lem_284 𝒮 X X' j Φ Φ' r _ v (fun a => b (e.symm a)) hΦ h_step_hyp_48670 h_mem_hyp_1876 core_arithmetic_eq_lem_15176.1 h_step_hyp_58656 (by rw [h_eq_hyp_4730]; exact hW)
  refine ⟨X', Φ', finrank_exists_lem_34, fun a => b (.inl (.inl a)), by simpa using h_le_hyp_10134, h_step_hyp_48670, ⟨⟨fun a => h_step_hyp_14332 _ (h_step_hyp_63144 _),
    hb.comp _ (Sum.inl_injective.comp Sum.inl_injective)⟩, fun a a' => h_eq_hyp_996 _ (Submodule.subset_span ⟨a, rfl⟩) _
      (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast (by simpa using core_arithmetic_mem_lem_832 : cn + 2 ≤ 2 * r)
  have key : 2 * min μ (r * μ) ≤ (cn + 2) * μ := by
    rcases le_total 0 μ with h | h
    · have := min_le_left μ (r * μ)
      nlinarith [Nat.cast_nonneg (α := ℝ) cn]
    · have := min_le_right μ (r * μ)
      nlinarith
  unfold MatrixLinearNs598.matrixLinearDef_792 at h_finrank_le_hyp_142 ⊢
  linarith

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
