import Proofs.CoreArithmetic.LocCoreArithmeticEqPart8

noncomputable section

namespace Arithmetic2.Parshin.Loc.ExplicitConstantsForm

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

set_option linter.unusedVariables false in
def IsMatrixLinearLePred60 (g n₀ n₁ : ℕ) (A : ℝ) : Prop :=
  IsArtinGaloisPropPred4 fun L Ω F _ _ _ _ _ X β s b => genus Ω F = g → ∀ (r ν : ℕ) (m : ℕ → ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (α δ θ : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    0 ≤ α → α ≤ 1 → 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = mvpoly_poly_eq_lem_28 X b (u a) η) →
    CoreArithmeticNs156 (fun a => β a) X b n₀ n₁ G q ν u δ θ → MatrixLinearReductionNs (fun a => β a) X n₀ n₁ G q ν m δ →
      IsSumExistsPred50 L X β ξ ((2 * g - 2) * (max θ (artin_galois_exists_lem_16 (fun a => β a) b u 1 - α * tau_2 (fun a => β a) q) +
        artin_galois_exists_lem_16 (fun a => β a) b u r - artin_galois_exists_lem_16 (fun a => β a) b u 1) +
          3 * (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * tau_2 (fun a => β a) q + A * δ)

theorem sumDef_256 (T : PolynomialRingsNs54) (artin_galois_le_lem_818 : MatrixDetInjStruct) (hb : WittSubspaceNormsNs4) (hm : IsMatrixLinearExistsPred210) (hs : CoreArithmeticNs1004) (hS : Span) (hu : IsMatrixLinearExistsPred110)
    (h2 : IsArtinGaloisLtPred68) (h4 : CoreArithmeticNs3364) (h5 : IsSumIffPred) (hd : IsExpLePred16) (g : ℕ) :
    IsMatrixLinearLePred60 g 7 17 ((2 * g - 2) * (4 * dim g 2 + 5 : ℕ)) := by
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

theorem matrix_linear_eq_lem_9308 (T : PolynomialRingsNs54) (g : ℕ) : IsMatrixLinearLePred60 g 7 17 ((2 * g - 2) * (4 * dim g 2 + 5 : ℕ)) :=
  have h_step_hyp_62160 : MatrixDetInjStruct := matrix_linear_eq_lem_7208
  have matrix_det_eq_lem_316 : CoreArithmeticNs110 := matrix_linear_eq_lem_2748 T.val.pole h_step_hyp_62160
  have h_step_hyp_16026 : SubmoduleStruct56 := matrix_linear_eq_lem_3038 T.matrix_linear_eq_lem_7804.val_fld_1726
  have h_step_hyp_1022 : MatrixDetSumStruct6 := matrix_linear_eq_lem_10544
  have h_step_hyp_5884 : SubmoduleMatrixDetStruct4 := matrix_linear_eq_lem_7620 T.matrix_linear_eq_lem_7804.val_fld_1726 h_step_hyp_16026 h_step_hyp_1022
  have avoid : MvpolyPolyCoeffStruct46 := ArtinGaloisNs1994
  have abs_iff_lem_210 : WittSubspaceNormsNs4 := core_arithmetic_eq_lem_10390 T
  have ideal : ArtinGaloisNs6 := mvpolyPolyIdealDef_162 T
  have mean : ArtinGaloisNs2264 := matrix_linear_eq_lem_3810 T ideal
  have WittSubspaceNs356 : WittSubspaceNs960 := core_arithmetic_eq_lem_11744 T ideal
  have deriv_sum_eq_of_coeff_lem : PolynomialRingsNs448 := core_arithmetic_eq_lem_17184 T ideal
  have h_step_hyp_34318 : IsMatrixLinearMemPred70 := core_arithmetic_eq_lem_7496 T
  have h_step_hyp_20304 : IsMatrixLinearNeZeroPred26 := core_arithmetic_eq_lem_24074 T abs_iff_lem_210 ideal deriv_sum_eq_of_coeff_lem h_step_hyp_34318
  have h_step_hyp_50118 : MatrixLinearStruct370 := combinatorics_graph_eq_lem_3714 T
  have h_step_hyp_13600 : MatrixLinearStruct244 := matrix_linear_eq_lem_3624 T
  have h_step_hyp_36698 : MatrixLinearStruct68 := combinatorics_graph_eq_lem_146 T h_step_hyp_50118 h_step_hyp_13600
  have matrixLinearDef_1598 : ArtinGaloisNs2124 := core_arithmetic_eq_lem_16984 T h_step_hyp_50118 h_step_hyp_13600 h_step_hyp_36698
  have exact : PolynomialRingsNs34 := core_arithmetic_eq_lem_14990 T abs_iff_lem_210 ideal mean matrixLinearDef_1598
  have h_step_hyp_9752 : IsMatrixLinearExistsPred134 := core_arithmetic_eq_lem_1428 T
  have h_step_hyp_27430 : MatrixLinearStruct358 := combinatorics_graph_iff_lem_62 T.loc.skel
  have h_step_hyp_3248 : IsMatrixLinearExistsPred446 := core_arithmetic_eq_lem_17156 T h_step_hyp_27430
  have short : CoreArithmeticNs1004 := core_arithmetic_eq_lem_1364 T h_step_hyp_9752 h_step_hyp_3248
  have h_step_hyp_30486 : IsMatrixLinearIffPred46 := core_arithmetic_eq_lem_23604 T ideal mean
  have h_step_hyp_566 : IsMatrixLinearNeZeroPred16 := core_arithmetic_eq_lem_22084 T
  have h_step_hyp_50716 : IsMatrixLinearIffPred8 := core_arithmetic_eq_lem_1210 T abs_iff_lem_210 h_step_hyp_30486 h_step_hyp_566
  have h_step_hyp_35368 : IsMatrixLinearLtPred6 := core_arithmetic_eq_lem_14206 T abs_iff_lem_210 ideal
  have coreArithmeticDef_1768 : IsMatrixLinearExistsPred266 := core_arithmetic_eq_lem_9842 T abs_iff_lem_210 ideal WittSubspaceNs356 h_step_hyp_35368
  have combine : IsMatrixLinearExistsPred34 := core_arithmetic_eq_lem_2004 T avoid abs_iff_lem_210 ideal h_step_hyp_20304 matrixLinearDef_1598
  have pick : WittSubspaceNs224 := core_arithmetic_eq_lem_18016 T abs_iff_lem_210 h_step_hyp_20304 combine
  have solve : IsMvpolyPolyMatrixExistsPred := matrix_linear_eq_lem_10772 T abs_iff_lem_210 ideal coreArithmeticDef_1768
  have IsCardSumLtPred2 : IsMatrixLinearExistsPred166 := core_arithmetic_exists_lem_640 T abs_iff_lem_210 ideal
  have span : Span := artin_galois_eq_lem_9884 T abs_iff_lem_210 ideal pick solve IsCardSumLtPred2
  have h_step_hyp_11238 : IsMatrixLinearExistsPred110 := core_arithmetic_eq_lem_1854 T abs_iff_lem_210 ideal mean exact
  have combinatoricsGraphDef_400 : IsMatrixLinearIffPred38 := matrix_linear_eq_lem_4046 T h_step_hyp_16026 abs_iff_lem_210 mean
  have h_step_hyp_17566 : IsArtinGaloisLtPred68 := core_arithmetic_eq_lem_11692 T
  have h_step_hyp_29372 : IsExpLePred10 := core_arithmetic_eq_lem_4756 T matrix_det_eq_lem_316 h_step_hyp_5884 combinatoricsGraphDef_400 h_step_hyp_17566
  have scale : CoreArithmeticNs3364 := wittSubspaceDef_702 T h_step_hyp_17566
  have colon : IsSumIffPred := core_arithmetic_eq_lem_6002
  have wide : IsExpLePred16 := matrix_linear_eq_lem_7118 T matrixLinearDef_1598 h_step_hyp_50716 h_step_hyp_29372
  sumDef_256 T h_step_hyp_62160 abs_iff_lem_210 (artin_galois_eq_lem_4804 T abs_iff_lem_210 ideal mean exact) short span h_step_hyp_11238 h_step_hyp_17566 scale colon wide g

end Arithmetic2.Parshin.Loc.ExplicitConstantsForm
