import Proofs.MatrixLinear.LocSumLePrime

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_le_lem_1290 (T : PolynomialRingsNs54) (h2 : IsArtinGaloisLtPred68) : IsArtinGaloisPropPred4 fun _ Ω _ _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω),
    ∀ η ∈ core_arithmetic_mem_lem_4 X β 2, ∀ a, β (mvpoly_poly_eq_lem_28 X b (u a) η) ≤ Real.exp (artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u 1) := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u η hη a
  obtain ⟨-, p1⟩ := T.val.pole Ω (matrix_linear_le_lem_4 β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)
  obtain ⟨Λ, a1, a2⟩ := T.val.val_fld_1668 Ω F X s b hb β.1 η hη.1
  rw [a2]
  refine NNReal.coe_le_coe.mpr (β.1.map_sum_le (g := ⟨_, (Real.exp_pos _).le⟩) fun π _ => ?_)
  have a3 : β.1 (Λ π) ≤ 1 := by
    exact_mod_cast ((a1 π).trans_eq (h2 L Ω F t₀ hB X β hg s b hb 2 two_pos _ hη.1)).trans
      (NNReal.coe_le_coe.mpr hη.2)
  rw [map_mul]
  refine (mul_le_of_le_one_right' a3).trans (NNReal.coe_le_coe.mp ?_)
  have polynomial_rings_le_lem_1128 := (p1 _).mp le_rfl 1 le_rfl (fun _ => a) fun _ => π
  rwa [Matrix.det_unique] at polynomial_rings_le_lem_1128

def IsExpLePred16 : Prop := IsArtinGaloisPropPred4 fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758) (w : Ω) (θ : ℝ), 0 ≤ θ → IsModel X β M →
  S.IsMatrixLinearIffPred42 → P ⊆ S.coreArithmeticDef_324 → (∀ γ ∈ P, S.log_eventually_lem_8 γ ∉ P) → (∀ γ ∈ P, M.CoreArithmeticNs2922 β γ w) →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = mvpoly_poly_eq_lem_28 X b (u a) η) → (∀ η ∈ IsAbsExistsPred42 X β M P w, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    CoreArithmeticStruct400 X β M P ∧ drop (expDef_2 β (IsAbsExistsPred42 X β M P w))
      (expDef_2 β (IsAbsExistsPred42 X β M P w) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η)) (X.R 2 0) ≤
        θ + artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u r - artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u 1

theorem matrix_linear_eq_lem_7118 (T : PolynomialRingsNs54) (hL : ArtinGaloisNs2124) (hc : IsMatrixLinearIffPred8) (hd : IsExpLePred10) : IsExpLePred16 := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ S M P w θ hθ hM hS h1 h2 h3 hξ ho
  have li := hL L Ω F t₀ hB hg X β S M hM hS
  have nd : ∀ γ ∈ P, γ ∈ S.convexMeasureDef_14 := fun γ h => (Finset.mem_filter.mp (h1 h)).1
  have hP : CoreArithmeticStruct400 X β.1 M P := ⟨hM, nd, fun γ => by
    obtain ⟨s, s1, s2⟩ := (li 3).1 le_rfl γ
    exact ⟨s, s1.1, s1.2, s2⟩, fun γ _ => by
    obtain ⟨s, s1, s2⟩ := (li 2).2.1 le_rfl P h1 h2 fun γ' => if γ' = γ then 1 else 0
    exact ⟨s, s1.1, s1.2, s2⟩⟩
  obtain ⟨S', M', P', p1, p2⟩ := hc L Ω F t₀ hB X β S M hM.pre P (fun _ => w) hP
    (fun γ h => ⟨nd γ h, fun h' => ((T.loc.skel L S).2.2.2.2.1 hS γ (nd γ h)).1.mp (h1 h) (h1 h')⟩) h3
  have e : IsAbsExistsPred42 X β.1 M P w = IsAbsExistsPred282 X β.1 M' P' := Set.ext fun φ => ((p2 φ).trans and_assoc).symm
  rw [e] at ho ⊢
  exact ⟨hP, hd L Ω F t₀ hB X β hg s b hb r u ξ S' M' P' θ hθ p1 hξ ho⟩

theorem matrix_linear_eq_lem_4160 (T : PolynomialRingsNs54) (h2 : IsArtinGaloisLtPred68) (hd : IsExpLePred16) : IsCoreArithmeticMemPred10 := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ hξ ε hε
  obtain ⟨C, rfl⟩ := T.matrix_linear_eq_lem_7804.family L Ω F t₀ hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.matrix_linear_eq_lem_7804.schemes_curves_eq_lem_248 L Ω F t₀ hB hg C β
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB C.X β hg s b hb r u ξ S M ∅ 1 _
    (T.val.pole Ω (matrix_linear_le_lem_4 β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)).1 hM hS (by simp) (by simp) (by simp) hξ
    fun η hη a => hξ a η hη.1 ▸ core_arithmetic_le_lem_1290 T h2 L Ω F t₀ hB C.X β hg s b hb r u η ⟨hη.1, hη.2.1⟩ a
  refine ⟨S, M, ∅, 1, hP, by simp, ?_⟩
  have g2 : (0 : ℝ) ≤ 2 * genus Ω F - 2 := by
    have : (2 : ℝ) ≤ genus Ω F := by exact_mod_cast hg
    linarith
  rw [add_sub_cancel_left] at h
  simpa using (mul_le_mul_of_nonneg_left h g2).trans (le_add_of_nonneg_right hε.le)

theorem sum_eq_lem_2116 (T : PolynomialRingsNs54) {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] {X : Frame k K} {s : ℕ}
    {b : Fin s → k} (hb : MatrixLinearNs118 X b) {β : Valuation k ℝ≥0} {w n : ℕ} {e : Fin n → K} {δ : ℝ}
    (h : MatrixLinearExpansionNs (matrix_linear_le_lem_4 β) X b w e δ) : ∃ ρ : K →ₗ[k] Fin n → k, ∀ c, ρ (∑ j, c j • e j) = c := by
  have z := (T.val.IsMvpolyPolySuppLePred16 k K X s b hb (matrix_linear_le_lem_4 β) (fun _ => NNReal.coe_nonneg _) (by simp [matrix_linear_le_lem_4]) (by simp [matrix_linear_le_lem_4]) w 0
    (zero_mem _) 0).2.2
  obtain ⟨ρ, hρ⟩ := (Fintype.linearCombination k e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun c hc => funext fun j => by
      have := (le_ciSup (Finite.bddAbove_range fun j => matrix_linear_le_lem_4 β (c j)) j).trans (h.2 c).1
      rw [← Fintype.linearCombination_apply, hc, show mkPlacedTensor (matrix_linear_le_lem_4 β) X b w 0 = 0 by simpa [matrix_linear_le_lem_4] using z, mul_zero] at this
      exact (map_eq_zero β).mp (NNReal.coe_injective (this.antisymm (NNReal.coe_nonneg _))))
  exact ⟨ρ, fun c => LinearMap.congr_fun hρ c⟩

theorem exp_iff_lem_16 {x : ℝ≥0} (hx : x ≠ 0) (y : ℝ≥0) (θ : ℝ) : y ≤ Real.exp (θ + matrixLinearDef_900 x) ↔ x * y ≤ Real.exp θ := by
  have c : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
  rw [Real.exp_add, matrixLinearDef_900, Real.exp_neg, Real.exp_log c, le_mul_inv_iff₀ c, mul_comm]

theorem matrix_linear_prop_lem_2100 (T : PolynomialRingsNs54) (artin_galois_le_lem_818 : MatrixDetInjStruct) (hb : WittSubspaceNormsNs4) (hm : IsMatrixLinearExistsPred210) (hs : CoreArithmeticNs1004) (hS : Span) (hu : IsMatrixLinearExistsPred110)
    (h2 : IsArtinGaloisLtPred68) (h4 : CoreArithmeticNs3364) (h5 : IsSumIffPred) (hd : IsExpLePred16) : IsCoreArithmeticExistsPred244 := by
  intro g
  refine ⟨7, 17, by norm_num, by norm_num, by decide, (2 * g - 2) * (4 * dim g 2 + 5 : ℕ), ?_⟩
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b h_step_hyp_47926 rfl r ν m u ξ G q α δ θ hν hm' a0 a1 hδ hθ hξ hc ht ε hε
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = 2 * genus Ω F - 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * dim (genus Ω F) 2 + 5 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = tau_2 (matrix_linear_le_lem_4 β.1) q := ⟨_, rfl⟩
  have g2 : 0 < χ := by
    have : (2 : ℝ) ≤ genus Ω F := by exact_mod_cast hg
    linarith
  have mid : ∀ x y : ℝ, x < y → ∃ c : Ω, β.1 c ≠ 0 ∧ x < matrixLinearDef_900 (β.1 c) ∧ matrixLinearDef_900 (β.1 c) < y := fun x y h => by
    obtain ⟨c, c0, c1, c2⟩ := ArtinGaloisDefsNs6.cont_abs_le_of_closed_lem hB β (s := ⟨Real.exp (-y), (Real.exp_pos _).le⟩)
      (s' := ⟨Real.exp (-x), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
    have matrix_linear_eq_lem_12938 : (0 : ℝ) < β.1 c := (Real.exp_pos _).trans c1
    exact ⟨c, (map_ne_zero _).mpr c0, lt_neg.mp ((Real.log_lt_iff_lt_exp matrix_linear_eq_lem_12938).mpr c2),
      neg_lt.mp ((Real.lt_log_iff_exp_lt matrix_linear_eq_lem_12938).mpr c1)⟩
  have lt : ∀ {x y : ℝ≥0}, x ≠ 0 → y ≠ 0 → matrixLinearDef_900 x < matrixLinearDef_900 y → y < x := fun hx hy h =>
    lt_of_not_ge fun h' => h.not_ge ((log_iff_lem_6 hy hx).mpr h')
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = χ * (n + 3) * η := ⟨ε / (χ * (n + 3)), by positivity, by field_simp⟩
  obtain ⟨κ, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := mid δ (δ + η) (by linarith)
  have linear_recurrence_eq_lem_320 : β.1 κ ≤ 1 := ((log_iff_lem_10 linear_recurrence_eq_lem_476).mp (hδ.trans_lt linear_recurrence_eq_lem_486)).le
  have linear_recurrence_eq_lem_844 : β.1 κ * Real.exp δ ≤ 1 :=
    ((exp_iff_lem_16 linear_recurrence_eq_lem_476 ⟨_, (Real.exp_pos δ).le⟩ 0).mp (Real.exp_le_exp.mpr (by linarith))).trans_eq Real.exp_zero
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b h_step_hyp_47926 w _ (G w) δ κ
    (by simp at hw; omega) linear_recurrence_eq_lem_844 (hc.sum_ne_zero_of_abs_lem w hw)
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t₀ hB X β hg η hη
  have matrixLinearDef_486 := hb L Ω F t₀ hB X β S M hM.pre
  have m0 : β.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have m1 := (log_iff_lem_10 m0).mpr hE.small.2
  have sumDef_200 : β.1 κ ^ n * β.1 μ ^ 2 ≠ 0 := by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', linear_recurrence_eq_lem_476, m0]; simp
  obtain ⟨y, hy⟩ : ∃ y, y = matrixLinearDef_900 (β.1 κ ^ n * β.1 μ ^ 2) := ⟨_, rfl⟩
  have core_arithmetic_le_lem_1694 : y = n * matrixLinearDef_900 (β.1 κ) + 2 * matrixLinearDef_900 (β.1 μ) := by
    rw [hy, artin_galois_le_lem_1172 (pow_ne_zero _ linear_recurrence_eq_lem_476) (pow_ne_zero _ m0), card_eq_lem_550, card_eq_lem_550]
    rfl
  have y2 : 0 ≤ y := core_arithmetic_le_lem_1694 ▸ add_nonneg (mul_nonneg n.cast_nonneg (hδ.trans linear_recurrence_eq_lem_486.le)) (by linarith)
  have pl := core_arithmetic_le_lem_1290 T h2 L Ω F t₀ hB X β hg s b h_step_hyp_47926 r u
  have x1 := le_max_left θ (artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β.1) b u 1 - α * τ)
  have core_arithmetic_le_lem_5742 := le_max_right θ (artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β.1) b u 1 - α * τ)
  have core_arithmetic_le_lem_5916 : α * y ≤ y := mul_le_of_le_one_left y2 a1
  obtain ⟨P, w, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ : ∃ (P : Finset S.CoreArithmeticNs3758) (w : Ω), P ⊆ E ∧ (∀ γ ∈ P, M.CoreArithmeticNs2922 β.1 γ w) ∧
      (∀ φ ∈ IsAbsExistsPred42 X β.1 M P w, ∀ a, β.1 (ξ a φ) ≤ Real.exp (max θ (artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β.1) b u 1 - α * τ) + η + y)) ∧
      ∑ γ ∈ P, matrixLinearDef_900 (β.1 w) ^ 2 / M.mvpolyPolySuppDef γ ≤ (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * τ := by
    rcases le_or_gt (α * (τ - y)) 0 with h | h
    · exact ⟨∅, 1, by simp, by simp, fun φ hφ a => hξ a φ hφ.1 ▸ (pl φ ⟨hφ.1, hφ.2.1⟩ a).trans
        (Real.exp_le_exp.mpr (by linarith)), mul_nonneg (by positivity) (hτ ▸ le_max_left _ _)⟩
    have t1 : 0 < τ - y := (pos_iff_pos_of_mul_pos h).mp (a0.lt_of_ne fun e => by simp [← e] at h)
    have q0 : β.1 q ≠ 0 := (map_ne_zero _).mpr hc.ne
    have t2 : τ = matrixLinearDef_900 (β.1 q) := hτ.trans (max_eq_right_of_lt
      ((lt_max_iff.mp ((show 0 < τ by linarith).trans_eq hτ)).resolve_left (lt_irrefl _)))
    obtain ⟨l, c, g, hl⟩ := hm L Ω F t₀ hB hg X β S M hM hE.val_fld_652 E hE.det_eq_lem_278
    have c0 : ∀ γ ∈ E, β.1 (c γ) ≠ 0 := fun γ h => (map_ne_zero _).mpr (hl.size γ h).1
    have c2 : ∀ γ ∈ E, M.mvpolyPolySuppDef γ = matrixLinearDef_900 (β.1 (c γ)) := fun γ h => congrArg matrixLinearDef_900 (hl.size γ h).2.symm
    obtain ⟨ρ, hρ⟩ := sum_eq_lem_2116 T h_step_hyp_47926 (hc.sum_ne_zero_of_abs_lem 32 (by simp))
    have hν' : ν ≤ dim (genus Ω F) 32 := hν.trans (Nat.mul_le_mul_right _ (by norm_num))
    have co : ∀ (t : ℕ → ℝ≥0) φ, ConvexMeasureNs240 (matrix_linear_le_lem_4 β.1) (G 32) ν (fun j => Real.exp δ * t j) φ → ∀ i : Fin ν,
        β.1 (κ * ρ φ (i.castLE hν')) ≤ t i := by
      rintro t _ ⟨c, rfl, hc⟩ i
      rw [hρ, map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
      exact (mul_le_mul_of_nonneg_left (hc _ i.2) (NNReal.coe_nonneg _)).trans
        (mul_assoc (β.1 κ : ℝ) _ _ ▸ mul_le_of_le_one_left (NNReal.coe_nonneg _) linear_recurrence_eq_lem_844)
    have sp := hS L Ω F t₀ hB hg X β S M hM E μ hE
    obtain ⟨σ, σ1, σ2, σ3⟩ := matrix_linear_prop_lem_2274 artin_galois_le_lem_818 hl (matrixLinearDef_486 32).2.2.1 ((matrixLinearDef_486 2).2.2.2 30)
      (fun γ h => (log_iff_lem_10 (c0 γ h)).mp (c2 γ h ▸ m1.trans (hE.len γ h).2)) G q κ μ m
      (fun i => .proj (i.castLE hν') ∘ₗ ρ) (Fin.castLE hν') hν linear_recurrence_eq_lem_320 hE.small.2.le hm'
      (hn ▸ lt sumDef_200 q0 (by linarith)) sc
      (fun i j => by simpa [Pi.single_apply, eq_comm] using congrFun (hρ (Pi.single j 1)) (i.castLE hν'))
      (Fin.castLE_injective _) (fun i j j' k => co (fun j => β.1 q ^ m j) _ (ht.wr j j' k) i)
      (fun i j k hj => co (fun _ => β.1 q) _ (ht.sq j k hj) i) sp
    obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := mid _ _ (max_lt h (sub_lt_self _ hη))
    rw [max_lt_iff] at abelianHeightsDef_260
    have complexAnalyticDef_128 := (log_iff_lem_10 polynomial_rings_lt_lem_158).mp abelianHeightsDef_260.1
    have n1 : ∀ i : Fin ν, (1 : ℝ) ≤ m i := fun i => Nat.one_le_cast.mpr (hm' i)
    have polynomial_rings_not_lem_24 : ∀ i : Fin ν, m i * (τ - y) ≤ M.mvpolyPolySuppDef (σ i) := fun i => by
      have := (log_iff_lem_6 (pow_ne_zero _ q0) (mul_ne_zero sumDef_200 (c0 _ (σ2 i).1))).mpr (hn ▸ (σ2 i).2)
      rw [artin_galois_le_lem_1172 sumDef_200 (c0 _ (σ2 i).1), card_eq_lem_550, ← t2, ← hy, ← c2 _ (σ2 i).1] at this
      nlinarith [n1 i]
    have sub : Finset.univ.image σ ⊆ E := Finset.image_subset_iff.mpr fun i _ => (σ2 i).1
    refine ⟨_, w, sub, Finset.forall_mem_image.mpr fun i _ => ⟨complexAnalyticDef_128, fun _ => ?_⟩, fun φ hφ a => ?_, ?_⟩
    · refine (hl.size _ (σ2 i).1).2 ▸ lt polynomial_rings_lt_lem_158 (c0 _ (σ2 i).1) ?_
      nlinarith [n1 i, polynomial_rings_not_lem_24 i, c2 _ (σ2 i).1]
    · choose! e e1 e2 using hφ.2.2
      obtain ⟨f1, f2⟩ := hl.split le_rfl (matrixLinearDef_486 2).2.2.1 sub e (fun γ h => (e1 γ h).trans complexAnalyticDef_128.le) ⟨hφ.1, hφ.2.1⟩
      obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ - ∑ γ ∈ Finset.univ.image σ, e γ • g 2 γ := ⟨_, rfl⟩
      rw [← hψ] at f1 f2
      have det_le_lem_16 := CoreArithmeticNs720.artin_galois_le_of_nat_deg_lem linear_recurrence_eq_lem_320 (2 * dim (genus Ω F) 2)
      have linear_recurrence_eq_lem_228 := (matrixLinearDef_486 2).2.2.1 (convex_measure_eq_of_zmod_lem_578 det_le_lem_16 (submodule_mem_lem_82 f1))
      have s2 := (sc 2 (by simp)).1
      have matrix_linear_le_lem_2040 := hc.op _ (h5 Ω F X β.1 _ ν G q 0 κ (μ ^ 2) _ linear_recurrence_eq_lem_320 (CoreArithmeticNs720.artin_galois_le_of_nat_deg_lem hE.small.2.le 2) (by simp) sc
        ((matrixLinearDef_486 2).2.2.2 30) linear_recurrence_eq_lem_228 fun z hz => by
        obtain ⟨f, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := hu L Ω F t₀ hB hg X β S M hM hE.val_fld_652 E hE.det_eq_lem_278
          (.range fun j : Fin (dim (genus Ω F) 2) => (if ν ≤ j then κ else 0 * κ) • G 2 j) (by
            rintro _ ⟨j, rfl⟩
            dsimp only
            split_ifs
            exacts [s2 j, mul_smul 0 κ (G 2 j) ▸ (matrixLinearDef_486 2).2.2.1 (convex_measure_eq_of_zmod_lem_578 (by simp) (submodule_mem_lem_82 (s2 j)))]) _ linear_recurrence_eq_lem_228
          (fun γ hγ => by
            have z0 : ∀ a ∈ core_arithmetic_mem_lem_4 X β.1 2, IsMatrixLinearExistsPred226 M γ (a * M.gen X γ ^ 2) ↔ β.1 (l 2 γ a) ≤ β.1 (c γ) := fun a ha => by
              simpa using hl.iff γ hγ 2 a ha 0 (by simp)
            by_cases h : γ ∈ Finset.univ.image σ
            · refine ⟨0, sum_eq_zero_lem_160, ?_⟩
              rw [sub_zero, z0 _ linear_recurrence_eq_lem_228, map_smul, smul_eq_mul, map_mul]
              exact (mul_le_of_le_one_left' det_le_lem_16).trans ((z0 _ f1).mp (f2 γ hγ (by
                rw [if_pos h]
                exact (hl.iff γ hγ 2 φ ⟨hφ.1, hφ.2.1⟩ _ ((e1 γ h).trans complexAnalyticDef_128.le)).mp (e2 γ h))))
            obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := σ3 γ hγ (by simpa using h)
            have prop_fld_68 := (pow_pos (pos_iff_ne_zero.mpr linear_recurrence_eq_lem_476) _).trans_le core_arithmetic_eq_lem_9840
            have prop_fld_1064 : β.1 (κ ^ (2 * dim (genus Ω F) 2) / l 2 γ (κ • G 2 j) * l 2 γ ψ) ≤ 1 :=
              CoreArithmeticNs720.matrix_linear_le_lem_42 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ core_arithmetic_eq_lem_9840 zero_le) (hl.le γ hγ 2 _ f1)
            refine ⟨_, convex_measure_eq_of_zmod_lem_578 prop_fld_1064 (submodule_mem_lem_82 (a := κ • G 2 j) ⟨j, by simp [mvpolyPolyDef_950]⟩), (z0 _ ?_).mpr ?_⟩
            · rw [sub_eq_add_neg, ← neg_smul]
              exact (matrixLinearDef_486 2).2.2.1 (combinatorics_graph_eq_lem_6112 (submodule_mem_lem_82 linear_recurrence_eq_lem_228) (convex_measure_eq_of_zmod_lem_578 (by rwa [β.1.map_neg]) (submodule_mem_lem_82 (s2 j))))
            · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_right_comm,
                div_mul_cancel₀ _ ((map_ne_zero β.1).mp prop_fld_68.ne'), sub_self, map_zero]
              exact zero_le) z hz
        rw [← add_sub_cancel f (_ * z), smul_add]
        exact combinatorics_graph_eq_lem_6112 (matrix_linear_subset_lem_68 (fun _ h => submodule_mem_lem_82 (.inl h)) (sp f u1 core_arithmetic_eq_lem_20322))
          (convex_measure_eq_of_zmod_lem_578 (CoreArithmeticNs720.artin_galois_le_of_nat_deg_lem hE.small.2.le 2) (matrix_linear_subset_lem_68 (fun _ h => submodule_mem_lem_82 (.inr h)) wittMvpolyPolyDef_84))) a
      rw [← hξ a _ (Submodule.smul_mem _ _ linear_recurrence_eq_lem_228.1)] at matrix_linear_le_lem_2040
      rw [eq_sub_iff_add_eq.mp hψ |>.symm, map_add, map_sum]
      refine NNReal.coe_le_coe.mpr (β.1.map_add_le (g := ⟨_, (Real.exp_pos _).le⟩) (NNReal.coe_le_coe.mp ?_)
        (β.1.map_sum_le fun γ h => NNReal.coe_le_coe.mp ?_))
      · refine hy ▸ (exp_iff_lem_16 sumDef_200 _ _).mpr (le_trans ?_ (matrix_linear_le_lem_2040.trans (Real.exp_le_exp.mpr (by linarith))))
        simp only [map_smul, smul_eq_mul, map_mul, map_pow]
        exact_mod_cast (mul_le_mul_left (mul_le_mul_left (pow_le_pow_right_of_le_one' linear_recurrence_eq_lem_320
          (show 4 + 2 * dim (genus Ω F) 2 ≤ n by omega)) _) _).trans_eq (by ring)
      · have d := (hl.dual γ (sub h) 2 le_rfl).1
        rw [map_smul, smul_eq_mul, map_mul, hξ a _ d.1]
        exact (NNReal.coe_le_coe.mpr (mul_le_mul_left (e1 γ h) _)).trans ((exp_iff_lem_16 polynomial_rings_lt_lem_158 _ _).mp
          ((pl _ d a).trans (Real.exp_le_exp.mpr (by linarith [abelianHeightsDef_260.2]))))
    · rw [Finset.sum_image σ1.injOn, Finset.sum_range, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have := n1 i
      refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ abelianHeightsDef_260.1.le complexAnalyticDef_38.le 2) (by positivity) (polynomial_rings_not_lem_24 i)).trans
        (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_self τ y2) (by positivity)))
      field_simp
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB X β hg s b h_step_hyp_47926 r u ξ S M P w _ (by linarith) hM hE.val_fld_652 (p1.trans hE.det_eq_lem_278.1)
    (fun γ h h' => (hE.det_eq_lem_278.2 γ (hE.det_eq_lem_278.1 (p1 h))).mp (p1 h) (p1 h')) p2 hξ core_arithmetic_ne_zero_lem_70
  refine ⟨S, M, P, w, hP, p2, ?_⟩
  rw [← hn, ← hχ, e1, ← hτ]
  have h_val_hyp_172 : y ≤ n * (δ + η) + 2 * η := core_arithmetic_le_lem_1694 ▸ add_le_add (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500.le n.cast_nonneg) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h g2.le, mul_le_mul_of_nonneg_left h_val_hyp_172 g2.le]

end Arithmetic2.Parshin.Loc
