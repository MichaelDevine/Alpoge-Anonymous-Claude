module

public import Proofs.ArtinGalois.ArtinGaloisNs3140ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs3140ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs3140ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs3140ArtinGalois1162
public import Proofs.ArtinGalois.ArtinGaloisNs3140PolynomialRingsExists
public import Proofs.ArtinGalois.SchemesCurvesNs564Swap
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs676MatrixLinearNs364

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_exists_lem_78 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (n Q : ℕ) [NeZero Q], MatrixLinearNs708 E m r₁ r₂ F F' → (∃ e, Q = E.P ^ e) →
      E.SchemesCurvesNs40 m (r₁ + r₂) Q → E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 4) →
      ConvexMeasureNs1540 E.w E.sc m Q → ConvexMeasureNs1540 E.w E.sc m (Q * E.Υ ^ 2) → ((n + r₂ + 1 : ℕ) : ℝ) ≤ E.Z ^ κ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : ∀ _ : ι, towerBound → convexMeasureDef_696 E.w.D Q), Fintype.card ι = n →
        E.IsArtinGaloisPropPred54 X → E.artinGaloisDef_130 F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ≤
          4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * (3 * (E.Z ^ k)⁻¹) := by
  intro κ k
  obtain ⟨coreArithmeticDef_2748, hA⟩ := card_le_lem_484 hH κ k
  obtain ⟨matrixDef_284, hR⟩ := card_eq_zero_lem_30 hH κ k
  obtain ⟨cont_deriv_norm_eq_lem_4, hD⟩ := artin_galois_prop_of_card_lem_82 hH κ k
  obtain ⟨cS, hS⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.swap hH κ k
  obtain ⟨artinGaloisDef_92, hB⟩ := bound hH κ
  refine ⟨max (max coreArithmeticDef_2748 matrixDef_284) (max (max cont_deriv_norm_eq_lem_4 cS) artinGaloisDef_92), fun E hE => ?_⟩
  have h_step_hyp_8266 : E.ConvexMeasureSitesNs2 coreArithmeticDef_2748 := ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_trans (le_max_left coreArithmeticDef_2748 matrixDef_284) (le_max_left _ _)) hE
  have h_le_hyp_1800 : E.ConvexMeasureSitesNs2 matrixDef_284 := ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_trans (le_max_right coreArithmeticDef_2748 matrixDef_284) (le_max_left _ _)) hE
  have h_le_hyp_2940 : E.ConvexMeasureSitesNs2 cont_deriv_norm_eq_lem_4 :=
    ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_trans (le_trans (le_max_left cont_deriv_norm_eq_lem_4 cS) (le_max_left _ artinGaloisDef_92)) (le_max_right _ _)) hE
  have h_log_sum_mem_hyp_16 : E.ConvexMeasureSitesNs2 cS :=
    ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_trans (le_trans (le_max_right cont_deriv_norm_eq_lem_4 cS) (le_max_left _ artinGaloisDef_92)) (le_max_right _ _)) hE
  have h_eq_hyp_3718 : E.ConvexMeasureSitesNs2 artinGaloisDef_92 := ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_trans (le_max_right _ artinGaloisDef_92) (le_max_right _ _)) hE
  intro m r₁ r₂ F F' n Q _ h_step_hyp_62178 hQ val_fld_1256 h_step_hyp_14312 h_step_hyp_14496 h_eq_hyp_7572 h_step_hyp_17064 hN ι _ _ X hcard hX
  obtain ⟨hm1, h_mem_hyp_2948, hmn, h_le_hyp_5428, val_fld_5610, val_fld_1540, h_mem_hyp_672⟩ := id h_step_hyp_62178
  have prop_fld_1244 : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith [E.prop_fld_1142]) k)
  have h_step_hyp_5664 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ),
      Multiset.card (∑ z, ({t z} : Multiset (ℕ × ℕ))) = Fintype.card ν := by
    intro ν _ t
    classical
    have key : ∀ s : Finset ν, Multiset.card (∑ z ∈ s, ({t z} : Multiset (ℕ × ℕ))) = s.card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.card_insert_of_notMem ha, Multiset.card_singleton]
        ring
    rw [key, Finset.card_univ]
  have h_step_hyp_10406 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (z : ν), t z ∈ ∑ z', ({t z'} : Multiset (ℕ × ℕ)) :=
    fun ν _ t z => Multiset.mem_sum.mpr ⟨z, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  have hPl : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) M →
        WittSubspaceNs360 E m r₁ r₂ t (fun _ => Q) := by
    intro ν _ t M hs hF
    refine ⟨fun z => hF.1 _ ?_, fun _ => val_fld_1256, fun _ => h_eq_hyp_7572⟩
    rw [← hs]
    exact h_step_hyp_10406 ν t z
  have h_step_hyp_60738 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) M →
        (Fintype.card ν : ℝ) ≤ E.Z ^ κ := by
    intro ν _ t M hs hF
    have h1 : Fintype.card ν ≤ n + r₂ + 1 := by rw [← h_step_hyp_5664 ν t, hs]; exact hF.2
    calc (Fintype.card ν : ℝ) ≤ ((n + r₂ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ E.Z ^ κ := hN
  have h_step_hyp_13876 : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (f : ν → ℕ × ℕ) (a : ν) (b : ℕ × ℕ),
      (∑ z, ({Function.update f a b z} : Multiset (ℕ × ℕ))) + {f a} = (∑ z, ({f z} : Multiset (ℕ × ℕ))) + {b} := by
    intro ν _ _ f a b
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun z => ({Function.update f a b z} : Multiset (ℕ × ℕ))) a,
      Fintype.sum_eq_add_sum_subtype_ne (fun z => ({f z} : Multiset (ℕ × ℕ))) a]
    have hr : (∑ z : {z // z ≠ a}, ({Function.update f a b z.1} : Multiset (ℕ × ℕ))) =
        ∑ z : {z // z ≠ a}, ({f z.1} : Multiset (ℕ × ℕ)) :=
      Finset.sum_congr rfl fun z _ => by rw [Function.update_of_ne z.2]
    simp only [Function.update_self]
    rw [hr]
    abel
  let Val : Multiset (ℕ × ℕ) → Set ℝ := fun M => {v | ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν)
    (t : ν → ℕ × ℕ) (Y : ∀ _ : ν, towerBound → convexMeasureDef_696 E.w.D Q), (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M ∧ E.IsArtinGaloisPropPred54 Y ∧
      v = E.artinGaloisDef_130 F F' t (fun _ => Q) Y}
  have hNe : ∀ M, (Val M).Nonempty := by
    intro M
    refine Multiset.induction_on M ?_ ?_
    · exact ⟨_, Empty, inferInstance, inferInstance, fun z => z.elim, fun z => z.elim, by simp,
        artin_galois_prop_lem_2878 E _ _, rfl⟩
    · intro a M ih
      obtain ⟨v, ν, _, _, t, Y, hs, hY, -⟩ := ih
      obtain ⟨Y', hY', -⟩ := polynomial_rings_exists_lem_518 E (fun _ => Q) Y hY
      refine ⟨_, Option ν, inferInstance, inferInstance, fun z => Option.elim z a t, Y', ?_, hY', rfl⟩
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
  obtain ⟨C, hC⟩ := hB E h_eq_hyp_3718 m r₁ r₂ F F' h_step_hyp_62178
  have h_step_hyp_16512 : ∀ M, ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) M → BddAbove (Val M) := by
    intro M hF
    refine ⟨C, ?_⟩
    rintro v ⟨ν, _, _, t, Y, hs, hY, rfl⟩
    exact hC t (fun _ => Q) Y (h_step_hyp_60738 ν t M hs hF) (hPl ν t M hs hF) hY
  let φ : Multiset (ℕ × ℕ) → ℝ := fun M => sSup (Val M) - sSup (Val 0)
  have hcmp : ∀ A B : Multiset (ℕ × ℕ), ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) B → ∀ ε : ℝ,
      (∀ v ∈ Val A, ∃ w ∈ Val B, v ≤ w + ε) → φ A ≤ φ B + ε := by
    intro A B h_step_hyp_48964 ε h
    have h' : sSup (Val A) ≤ sSup (Val B) + ε := csSup_le (hNe A) fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨w, hw, hvw⟩ := h v core_arithmetic_eq_lem_15176
      linarith [le_csSup (h_step_hyp_16512 B h_step_hyp_48964) hw]
    show sSup (Val A) - sSup (Val 0) ≤ sSup (Val B) - sSup (Val 0) + ε
    linarith
  have h_step_hyp_26026 : ∀ (t : ℕ × ℕ) (M : Multiset (ℕ × ℕ)), ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) →
      ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) M := fun t M hF =>
    ⟨fun s hs => hF.1 s (Multiset.mem_cons_of_mem hs), by have := hF.2; rw [Multiset.card_cons] at this; omega⟩
  have matrix_linear_le_lem_250 : ∀ M t, ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF
    apply hcmp M (t ::ₘ M) hF
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨Y', hY', schemes_curves_eq_lem_3492⟩ := polynomial_rings_exists_lem_518 E (fun _ => Q) Y hY
    have hs' : (∑ z, ({Option.elim z t tt} : Multiset (ℕ × ℕ))) = t ::ₘ M := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
    refine ⟨_, ⟨Option ν, inferInstance, inferInstance, fun z => Option.elim z t tt, Y', hs', hY', rfl⟩, ?_⟩
    have h_step_hyp_18690 : (fun z => Y' (some z)) = Y := funext schemes_curves_eq_lem_3492
    subst h_step_hyp_18690
    have h : E.artinGaloisDef_130 F F' tt (fun _ => Q) (fun z => Y' (some z)) ≤
        E.artinGaloisDef_130 F F' (fun z => Option.elim z t tt) (fun _ => Q) Y' + (E.Z ^ k)⁻¹ :=
      hA E h_step_hyp_8266 m r₁ r₂ F F' (fun z => Option.elim z t tt) (fun _ => Q) Y'
        (h_step_hyp_60738 (Option ν) _ _ hs' hF) h_step_hyp_62178 (hPl (Option ν) _ _ hs' hF) hY'
    linarith
  have h_eq_hyp_310 : ∀ M t, ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF h0
    apply hcmp (t ::ₘ M) M (h_step_hyp_26026 t M hF)
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show t ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self t M)
    rw [Multiset.mem_singleton] at hx
    have hs' : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    refine ⟨_, ⟨{z // z ≠ x}, inferInstance, inferInstance, fun z => tt z.1, fun z => Y z.1, hs',
      artin_galois_ne_lem_136 E (fun _ => Q) Y hY x, rfl⟩, ?_⟩
    have h : E.artinGaloisDef_130 F F' tt (fun _ => Q) Y ≤
        E.artinGaloisDef_130 F F' (fun z : {z // z ≠ x} => tt z.1) (fun _ => Q) (fun z => Y z.1) + (E.Z ^ k)⁻¹ :=
      hR E h_le_hyp_1800 m r₁ r₂ F F' tt (fun _ => Q) Y x (h_step_hyp_60738 ν tt _ hs hF) h_step_hyp_62178 (hPl ν tt _ hs hF) hY
        (by rw [← hx]; exact h0)
    linarith
  have h_le_hyp_814 : E.Υ ≠ 0 := by
    unfold ArtinDedekindLSeries.SchemesCurvesNs564.Υ
    exact pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742))
  have h_le_hyp_5894 : Q * E.Υ ^ 2 ≠ 0 := mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ h_le_hyp_814)
  have hswap : ∀ M i j, ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M i j hF
    have ha := hF.1 _ (Multiset.mem_cons_self _ _)
    have h_step_hyp_48964 : ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) := by
      have polynomial_rings_lt_lem_106 : i + 1 ≤ r₁ := ha.1
      have matrix_linear_eq_lem_2406 : j + 1 ≤ r₂ := ha.2
      refine ⟨fun s hs => ?_, by have := hF.2; simp only [Multiset.card_cons] at this ⊢; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨polynomial_rings_lt_lem_106, by show j ≤ r₂; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨by show i ≤ r₁; omega, matrix_linear_eq_lem_2406⟩
      · exact hF.1 s (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs))
    apply hcmp _ _ h_step_hyp_48964
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show (i + 1, j + 1) ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hx
    have h_prod_mem_hyp_4 : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = (i, j) ::ₘ M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    obtain ⟨⟨y, hyx⟩, -, hy⟩ := Multiset.mem_sum.mp
      (show (i, j) ∈ ∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ)) by rw [h_prod_mem_hyp_4]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hy
    have hy' : tt y = (i, j) := hy.symm
    have hxy : x ≠ y := fun h => hyx h.symm
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ν → ℕ, q₁ = Function.update (fun _ => Q) x (Q * E.Υ ^ 2) := ⟨_, rfl⟩
    have h_step_hyp_24408 : q₁ x = Q * E.Υ ^ 2 := by rw [hq₁, Function.update_self]
    have h_ne_hyp_4 : ∀ z, z ≠ x → q₁ z = Q := fun z hz => by rw [hq₁, Function.update_of_ne hz]
    haveI : ∀ z, NeZero (q₁ z) := fun z => ⟨by
      by_cases h : z = x
      · rw [h, h_step_hyp_24408]; exact h_le_hyp_5894
      · rw [h_ne_hyp_4 z h]; exact NeZero.ne Q⟩
    have h_card_le_hyp_428 := hPl ν tt _ hs hF
    have h_step_hyp_1082 : ∀ z, E.SchemesCurvesNs40 m (r₁ + r₂) (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, h_step_hyp_24408]; exact h_step_hyp_14312
      · rw [h_ne_hyp_4 z h]; exact val_fld_1256
    have h_step_hyp_13954 : ∀ z, ConvexMeasureNs1540 E.w E.sc m (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, h_step_hyp_24408]; exact h_step_hyp_17064
      · rw [h_ne_hyp_4 z h]; exact h_eq_hyp_7572
    have h_sqrt_hyp_50 : WittSubspaceNs360 E m r₁ r₂ tt q₁ := ⟨h_card_le_hyp_428.1, h_step_hyp_1082, h_step_hyp_13954⟩
    have h_step_hyp_54538 := h_step_hyp_60738 ν tt _ hs hF
    obtain ⟨Y₁, h_eq_hyp_166, h1⟩ := hD E h_le_hyp_2940 m r₁ r₂ F F' tt (fun _ => Q) q₁ Y h_step_hyp_54538 h_step_hyp_62178 h_card_le_hyp_428 h_sqrt_hyp_50 hY
    obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ν → ℕ × ℕ, t₂ = Function.update (Function.update tt x (i + 1, j)) y (i, j + 1) :=
      ⟨_, rfl⟩
    have h2 := hS E h_log_sum_mem_hyp_16 m r₁ r₂ F F' tt x y i j Q q₁ Y₁ h_step_hyp_54538 hm1 h_mem_hyp_2948 hmn h_le_hyp_5428 val_fld_5610 val_fld_1540 h_mem_hyp_672 hxy hx.symm hy'
      h_card_le_hyp_428.1 hQ val_fld_1256 h_step_hyp_14312 h_step_hyp_14496 h_step_hyp_24408 h_ne_hyp_4 h_step_hyp_13954 h_eq_hyp_166
    rw [← ht₂] at h2
    have h_sum_hyp_226 : (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M := by
      have e1 := h_step_hyp_13876 ν tt x (i + 1, j)
      have e2 := h_step_hyp_13876 ν (Function.update tt x (i + 1, j)) y (i, j + 1)
      rw [Function.update_of_ne hxy.symm, hy', ← ht₂] at e2
      rw [← hx, hs] at e1
      apply add_right_cancel (b := ({(i, j)} : Multiset (ℕ × ℕ)) + {(i + 1, j + 1)})
      calc (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + ({(i, j)} + {(i + 1, j + 1)})
          = ((∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + {(i, j)}) + {(i + 1, j + 1)} := (add_assoc _ _ _).symm
        _ = (∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i, j + 1)} + {(i + 1, j + 1)} := by
          rw [e2]
        _ = ((∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i + 1, j + 1)}) + {(i, j + 1)} :=
          add_right_comm _ _ _
        _ = ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) + {(i + 1, j)} + {(i, j + 1)} := by rw [e1]
        _ = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M + ({(i, j)} + {(i + 1, j + 1)}) := by
          simp only [← Multiset.singleton_add]
          abel
    have h_sqrt_hyp_38 : WittSubspaceNs360 E m r₁ r₂ t₂ (fun _ => Q) := hPl ν t₂ _ h_sum_hyp_226 h_step_hyp_48964
    have h_step_hyp_5286 : WittSubspaceNs360 E m r₁ r₂ t₂ q₁ := ⟨h_sqrt_hyp_38.1, h_step_hyp_1082, h_step_hyp_13954⟩
    obtain ⟨Y₂, h_eq_hyp_428, h3⟩ := hD E h_le_hyp_2940 m r₁ r₂ F F' t₂ q₁ (fun _ => Q) Y₁ h_step_hyp_54538 h_step_hyp_62178 h_step_hyp_5286 h_sqrt_hyp_38 h_eq_hyp_166
    refine ⟨_, ⟨ν, inferInstance, inferInstance, t₂, Y₂, h_sum_hyp_226, h_eq_hyp_428, rfl⟩, ?_⟩
    linarith
  have h_ne_zero_hyp_34 : φ 0 = 0 := sub_self _
  have mvpoly_poly_supp_mem_lem_114 := ArtinDedekindLSeries.CombinatoricsGraphNs676.combinatorics_graph_le_lem_1014 r₁ r₂ n (3 * (E.Z ^ k)⁻¹) (by positivity) φ h_ne_zero_hyp_34 matrix_linear_le_lem_250 h_eq_hyp_310 hswap
  have h_step_hyp_1454 : (∑ _z : ι, ({(r₁, r₂)} : Multiset (ℕ × ℕ))) = n • {(r₁, r₂)} := by
    rw [Finset.sum_const, Finset.card_univ, hcard]
  have hFn : ArtinDedekindLSeries.CombinatoricsGraphNs676.MatrixLinearNs364 r₁ r₂ (n + r₂ + 1) (n • {(r₁, r₂)}) := by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [← h_step_hyp_1454] at hs
      obtain ⟨_, -, hs⟩ := Multiset.mem_sum.mp hs
      rw [Multiset.mem_singleton] at hs
      subst hs
      exact ⟨le_rfl, le_rfl⟩
    · rw [Multiset.card_nsmul, Multiset.card_singleton]
      omega
  have hmem : E.artinGaloisDef_130 F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ∈ Val (n • {(r₁, r₂)}) :=
    ⟨ι, inferInstance, inferInstance, _, X, h_step_hyp_1454, hX, rfl⟩
  have hle := le_csSup (h_step_hyp_16512 _ hFn) hmem
  have h_le_hyp_9718 : sSup (Val 0) ≤ 0 := by
    refine csSup_le (hNe 0) ?_
    rintro v ⟨ν, _, _, t, Y, hs, -, rfl⟩
    have h0 : Fintype.card ν = 0 := by rw [← h_step_hyp_5664 ν t, hs, Multiset.card_zero]
    haveI : IsEmpty ν := Fintype.card_eq_zero_iff.mp h0
    rw [artin_galois_eq_zero_lem_66]
  have h_step_hyp_31066 : φ (n • {(r₁, r₂)}) = sSup (Val (n • {(r₁, r₂)})) - sSup (Val 0) := rfl
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140

end
