module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod38
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogCardNe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreePrimeZmodZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.GeneralPosition
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime]

theorem convex_measure_prop_of_card_zmod_lem_40 (W : primeZmodDef_40 p) {n : ℕ} {I₀ : Finset CombinatoricsGraphNs16} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)}
    (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) {ρ' : Type} [Fintype ρ'] [Nonempty ρ'] [DecidableEq ρ']
    (φ : ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ')
    {ArtinGaloisNs636 : Set ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16)))} (hφ : Set.InjOn φ ArtinGaloisNs636)
    (hc : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))))
    (ℓ val_fld_2370 : ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) → ℤ) (dec : ZMod (p ^ (n + 1)) × ρ' → ℤ)
    (h_exists_hyp_268 : Function.Injective dec) (hℓ : ∀ x ∈ ArtinGaloisNs636, ℓ x = dec ((φ x).1, (φ x).2.2.1))
    (h_le_hyp_8414 : ∀ x ∈ ArtinGaloisNs636, val_fld_2370 x = dec ((φ x).1 + (p : ZMod (p ^ (n + 1))) * (((φ x).2.1.val : ℕ) : ZMod (p ^ (n + 1))),
      (φ x).2.2.2))
    (v : ℤ) {τ₀ : ℝ} (h_step_hyp_15398 : 0 ≤ τ₀)
    (h_eq_hyp_4374 : card_abs_prod_le_lem (fun o => (h_step_hyp_41600 o, h_zmod_hyp_8 o) ≠ ((((φ (IsPrimeLePred116 I₀ o)).1.val : ℕ) : ZMod (p ^ n)) -
      (v : ZMod (p ^ n)) * (φ (IsPrimeLePred116 I₀ o)).2.1, (φ (IsPrimeLePred116 I₀ o)).2.1)) ≤ 2 * τ₀)
    (hτ : 4 * τ₀ + 2 * card_abs_prod_le_lem (fun o => IsPrimeLePred116 I₀ o ∉ ArtinGaloisNs636) ≤ 1) :
    Nonempty (ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ (fun o => ℓ (IsPrimeLePred116 I₀ o)) (fun o => val_fld_2370 (IsPrimeLePred116 I₀ o))
      (2 * artinGaloisDef_72 (4 * τ₀ + 2 * card_abs_prod_le_lem (fun o => IsPrimeLePred116 I₀ o ∉ ArtinGaloisNs636))
        (Real.log (Fintype.card ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16)))) + 2))) := by
  classical
  have hpp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  haveI : Nonempty ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) := by
    refine Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hc)
  let G : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ') → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ' :=
    fun t => (IsPrimeZmodZmodLePred p n t.1.1 t.2.1, t.1.2, t.2.2.1, t.2.2.2)
  have hG : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, d, r, r'⟩ ⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩ h
      simp only [G, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have k := zmod_eq_of_inj_lem_4 (p := p) (n := n)
        (show (fun core_arithmetic_eq_zero_lem_944 : ZMod (p ^ n) × ZMod p => IsPrimeZmodZmodLePred p n core_arithmetic_eq_zero_lem_944.1 core_arithmetic_eq_zero_lem_944.2) (x, d) =
          (fun core_arithmetic_eq_zero_lem_944 : ZMod (p ^ n) × ZMod p => IsPrimeZmodZmodLePred p n core_arithmetic_eq_zero_lem_944.1 core_arithmetic_eq_zero_lem_944.2) (x₂, d₂) from h1)
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      subst h2 h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  let h_le_hyp_10430 := Equiv.ofBijective G hG
  obtain ⟨V, h_step_hyp_56340⟩ : ∃ V : towerBound → (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ'),
      V = fun o => h_le_hyp_10430.symm (φ (IsPrimeLePred116 I₀ o)) := ⟨_, rfl⟩
  have h_mem_hyp_686 : ∀ o, G (V o) = φ (IsPrimeLePred116 I₀ o) := by
    intro o
    rw [h_step_hyp_56340]
    exact Equiv.ofBijective_apply_symm_apply G hG _
  have hc' : Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) ≤
      Fintype.card ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) := by
    rw [Fintype.card_congr h_le_hyp_10430]
    exact hc
  have h_step_hyp_28838 : ∀ A : Finset ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')),
      card_abs_prod_le_lem (fun o => V o ∈ A) ≤ A.card / Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) +
        card_abs_prod_le_lem (fun o => IsPrimeLePred116 I₀ o ∉ ArtinGaloisNs636) := by
    intro A
    rw [h_step_hyp_56340]
    exact card_le_lem_504 (discr_measurable_eq_lem I₀) (fun x => h_le_hyp_10430.symm (φ x)) (h_le_hyp_10430.symm.injective.comp_injOn hφ) hc' A
  have h_step_hyp_29060 : Loc V := by
    rw [h_step_hyp_56340]
    exact (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₀).comp fun x => h_le_hyp_10430.symm (φ x)
  have h_step_hyp_5902 : MatrixLinearNs1134 fun o => (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_59994
      ⟨fun matrixLinearDef_184 => (matrixLinearDef_184.1 + (v : ZMod (p ^ n)) * matrixLinearDef_184.2, matrixLinearDef_184.2), fun matrixLinearDef_184 => (matrixLinearDef_184.1 - (v : ZMod (p ^ n)) * matrixLinearDef_184.2, matrixLinearDef_184.2),
        fun matrixLinearDef_184 => by simp, fun matrixLinearDef_184 => by simp⟩
  have h0 : card_abs_prod_le_lem (fun o => (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) ≠ (V o).1) ≤ 2 * τ₀ := by
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) h_eq_hyp_4374
    intro o coeff_ne_zero_of_val_lem heq
    apply coeff_ne_zero_of_val_lem
    rw [Prod.mk.injEq] at heq
    obtain ⟨ha, hb⟩ := heq
    have g1 : (φ (IsPrimeLePred116 I₀ o)).1 = IsPrimeZmodZmodLePred p n (V o).1.1 (V o).2.1 := (congrArg Prod.fst (h_mem_hyp_686 o)).symm
    have g2 : (φ (IsPrimeLePred116 I₀ o)).2.1 = (V o).1.2 := (congrArg (fun t => t.2.1) (h_mem_hyp_686 o)).symm
    refine Prod.ext ?_ ?_
    · show h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o = (V o).1.1
      rw [ha, hb, g1, zmod_eq_lem_836]
      ring
    · show h_zmod_hyp_8 o = (V o).1.2
      rw [hb, g2]
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_16490⟩ := core_arithmetic_ne_of_card_lem h_step_hyp_29060 h_step_hyp_28838 h_step_hyp_5902 h0
  obtain ⟨e, he, h_eq_hyp_2712⟩ := sum_eq_zero_of_submodule_card_lem (ZMod p) IsConvexMeasureExistsPred82.1
  have h_step_hyp_4640 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o => (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o)) Z) e) :=
    convex_measure_iff_lem_102.2 ⟨IsConvexMeasureExistsPred82, he, h_eq_hyp_2712.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ' × ρ' :=
    fun t => (IsPrimeZmodZmodLePred p n t.1.1.1 t.1.2.1, IsPrimeZmodZmodLePred p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, r, r'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have linear_recurrence_eq_lem_486 := zmod_eq_of_inj_lem_4 (p := p) (n := n)
        (show (fun core_arithmetic_eq_zero_lem_944 : ZMod (p ^ n) × ZMod p => IsPrimeZmodZmodLePred p n core_arithmetic_eq_zero_lem_944.1 core_arithmetic_eq_zero_lem_944.2) (x, d) =
          (fun core_arithmetic_eq_zero_lem_944 : ZMod (p ^ n) × ZMod p => IsPrimeZmodZmodLePred p n core_arithmetic_eq_zero_lem_944.1 core_arithmetic_eq_zero_lem_944.2) (x₂, d₂) from h1)
      have linear_recurrence_eq_lem_500 := zmod_eq_of_inj_lem_4 (p := p) (n := n)
        (show (fun core_arithmetic_eq_zero_lem_944 : ZMod (p ^ n) × ZMod p => IsPrimeZmodZmodLePred p n core_arithmetic_eq_zero_lem_944.1 core_arithmetic_eq_zero_lem_944.2) (y, d') =
          (fun core_arithmetic_eq_zero_lem_944 : ZMod (p ^ n) × ZMod p => IsPrimeZmodZmodLePred p n core_arithmetic_eq_zero_lem_944.1 core_arithmetic_eq_zero_lem_944.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
      obtain ⟨rfl, rfl⟩ := linear_recurrence_eq_lem_486
      obtain ⟨rfl, rfl⟩ := linear_recurrence_eq_lem_500
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  have h_le_hyp_8378 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_4640 (Equiv.ofBijective F hF)
  have key : ∀ A : towerBound → Prop, (∀ o, (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) = (V o).1 → Z o = (V o).2 →
      IsPrimeLePred116 I₀ o ∈ ArtinGaloisNs636 → ¬ A o) → card_abs_prod_le_lem A ≤ 4 * τ₀ + 2 * card_abs_prod_le_lem (fun o => IsPrimeLePred116 I₀ o ∉ ArtinGaloisNs636) := by
    intro A hA
    have s1 : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem (fun o => (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) ≠ (V o).1) +
        card_abs_prod_le_lem (fun o => Z o ≠ (V o).2 ∨ IsPrimeLePred116 I₀ o ∉ ArtinGaloisNs636) := by
      refine ConvexMeasureNs72.convex_measure_le_lem_1206 ?_
      intro o h1 h2 h_step_hyp_48210
      push_neg at h1 h2
      exact hA o h1 h2.1 h2.2 h_step_hyp_48210
    have s2 : card_abs_prod_le_lem (fun o => Z o ≠ (V o).2 ∨ IsPrimeLePred116 I₀ o ∉ ArtinGaloisNs636) ≤
        card_abs_prod_le_lem (fun o => Z o ≠ (V o).2) + card_abs_prod_le_lem (fun o => IsPrimeLePred116 I₀ o ∉ ArtinGaloisNs636) := by
      refine ConvexMeasureNs72.convex_measure_le_lem_1206 ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    linarith
  have h_step_hyp_43052 : ∀ o, (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) = (V o).1 → Z o = (V o).2 →
      (IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1, h_zmod_hyp_8 o, (Z o).2.1, (Z o).2.2) =
        φ (IsPrimeLePred116 I₀ o) := by
    intro o hA hB
    have hA1 : h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o = (V o).1.1 := congrArg Prod.fst hA
    have hA2 : h_zmod_hyp_8 o = (V o).1.2 := congrArg Prod.snd hA
    rw [hA1, hA2, hB]
    exact h_mem_hyp_686 o
  have hτ' : 0 ≤ 4 * τ₀ + 2 * card_abs_prod_le_lem (fun o => IsPrimeLePred116 I₀ o ∉ ArtinGaloisNs636) := by
    have := ConvexMeasureNs72.convex_measure_le_lem_3616 (fun o => IsPrimeLePred116 I₀ o ∉ ArtinGaloisNs636)
    linarith
  have diff_on_diff_exists_lem_8 : ∀ k : ℕ, k ≤ Fintype.card ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) →
      Real.log k ≤ Real.log (Fintype.card ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16)))) + 2 := by
    intro k hk
    have h_deriv_hyp_28 : 0 ≤ Real.log (Fintype.card ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16)))) :=
      Real.log_natCast_nonneg _
    rcases Nat.eq_zero_or_pos k with rfl | core_arithmetic_exists_lem_758
    · simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have := Real.log_le_log (by exact_mod_cast core_arithmetic_exists_lem_758) (Nat.cast_le.mpr hk)
      linarith
  have r₀ : ρ' := Classical.arbitrary ρ'
  have h_step_hyp_8424 : Fintype.card (ZMod (p ^ (n + 1)) × ρ') ≤
      Fintype.card ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) := by
    refine le_trans (Fintype.card_le_of_injective (fun a : ZMod (p ^ (n + 1)) × ρ' => (a.1, (0 : ZMod (p ^ n)),
      a.2, r₀)) ?_) hc
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.1
  have h_step_hyp_4364 : ∀ f : ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) → ℤ,
      Real.log (Finset.univ.image f).card ≤
        Real.log (Fintype.card ((m : I₀) → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16)))) + 2 :=
    fun f => diff_on_diff_exists_lem_8 _ (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  refine ⟨{
    ρ := ρ'
    E₁ := fun o => IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1
    E₂ := fun o => IsPrimeZmodZmodLePred p n (h_zmod_hyp_8 o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    deriv_norm_eventually_lem := h_le_hyp_8378
    zmod_eq_fld_2 := fun o => zmod_eq_lem_836 _ _
    zmod_eq_fld := fun o => zmod_eq_lem_836 _ _
    val_fld_5424 := fun o o' h => congrArg ℓ h
    val_fld_3596 := fun o o' h => congrArg val_fld_2370 h
    sum_ne_zero_of_abs_lem := ?_
    mvpoly_poly_val_iff_lem_2 := ?_
    val_fld_1936 := ?_ }⟩
  · refine combinatorics_graph_le_of_log_card_lem_2 W (show Loc fun o => ℓ (IsPrimeLePred116 I₀ o) from (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₀).comp ℓ)
      (show Loc (mvpoly_poly_eq_lem_28 (fun o => IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1) fun o => (Z o).2.1) from ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_4640.1 (ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) fun t _ => (IsPrimeZmodZmodLePred p n t.1.1.1 t.1.2.1, t.1.2.2.1))
      dec (Function.invFun dec) (Finset.univ.image ℓ) Finset.univ
      (fun o => Finset.mem_image_of_mem ℓ (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (h_step_hyp_4364 ℓ) (diff_on_diff_exists_lem_8 _ (by rw [Finset.card_univ]; exact h_step_hyp_8424))
    · intro o hA hB hG coeff_ne_zero_of_val_lem
      apply coeff_ne_zero_of_val_lem
      rw [hℓ _ hG, ← h_step_hyp_43052 o hA hB]
    · intro o hA hB hG coeff_ne_zero_of_val_lem
      apply coeff_ne_zero_of_val_lem
      have h1 : ℓ (IsPrimeLePred116 I₀ o) = dec (IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1, (Z o).2.1) := by
        rw [hℓ _ hG, ← h_step_hyp_43052 o hA hB]
      show _ = Function.invFun dec (ℓ (IsPrimeLePred116 I₀ o))
      rw [h1, Function.leftInverse_invFun h_exists_hyp_268]
  · refine combinatorics_graph_le_of_log_card_lem_2 W (show Loc fun o => val_fld_2370 (IsPrimeLePred116 I₀ o) from (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₀).comp val_fld_2370)
      (show Loc (mvpoly_poly_eq_lem_28 (fun o => IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * IsPrimeZmodZmodLePred p n (h_zmod_hyp_8 o) (e o)) fun o => (Z o).2.2) from ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_4640.1 (ConvexMeasureNs72.measurable_abs_eq_lem_2 ()) fun t _ => (IsPrimeZmodZmodLePred p n t.1.1.1 t.1.2.1 +
        (p : ZMod (p ^ (n + 1))) * IsPrimeZmodZmodLePred p n t.1.1.2 t.2, t.1.2.2.2))
      dec (Function.invFun dec) (Finset.univ.image val_fld_2370) Finset.univ
      (fun o => Finset.mem_image_of_mem val_fld_2370 (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (h_step_hyp_4364 val_fld_2370) (diff_on_diff_exists_lem_8 _ (by rw [Finset.card_univ]; exact h_step_hyp_8424))
    all_goals
      intro o hA hB hG
      have hm : (p : ZMod (p ^ (n + 1))) * IsPrimeZmodZmodLePred p n (h_zmod_hyp_8 o) (e o) =
          (p : ZMod (p ^ (n + 1))) * (((h_zmod_hyp_8 o).val : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [zmod_eq_lem_680 (Y := ((h_zmod_hyp_8 o).val : ℤ)) (by simp)]
        push_cast
        ring
      have h1 : val_fld_2370 (IsPrimeLePred116 I₀ o) = dec (IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1 +
          (p : ZMod (p ^ (n + 1))) * IsPrimeZmodZmodLePred p n (h_zmod_hyp_8 o) (e o), (Z o).2.2) := by
        rw [h_le_hyp_8414 _ hG, ← h_step_hyp_43052 o hA hB, hm]
      intro coeff_ne_zero_of_val_lem
      apply coeff_ne_zero_of_val_lem
    · exact h1
    · show _ = Function.invFun dec (val_fld_2370 (IsPrimeLePred116 I₀ o))
      rw [h1, Function.leftInverse_invFun h_exists_hyp_268]
  · refine combinatorics_graph_le_of_log_card_lem_2 W (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₀)
      (show Loc fun o => (IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1, h_zmod_hyp_8 o, (Z o).2.1, (Z o).2.2) from
        ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_4640.1 h_step_hyp_59994.1 fun t e' => (IsPrimeZmodZmodLePred p n t.1.1.1 t.1.2.1, e'.2, t.1.2.2.1, t.1.2.2.2))
      (Function.invFunOn φ ArtinGaloisNs636) φ Finset.univ Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (diff_on_diff_exists_lem_8 _ (by rw [Finset.card_univ])) (diff_on_diff_exists_lem_8 _ (by rw [Finset.card_univ]; exact hc))
    · intro o hA hB hG coeff_ne_zero_of_val_lem
      apply coeff_ne_zero_of_val_lem
      have hx := h_step_hyp_43052 o hA hB
      show _ = Function.invFunOn φ ArtinGaloisNs636
        (IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1, h_zmod_hyp_8 o, (Z o).2.1, (Z o).2.2)
      rw [hx]
      exact (hφ.leftInvOn_invFunOn hG).symm
    · intro o hA hB hG coeff_ne_zero_of_val_lem
      exact coeff_ne_zero_of_val_lem (h_step_hyp_43052 o hA hB)

end AnalyticZeroFree.Field.Quantitative.GeneralPosition
