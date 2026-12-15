module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1354
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNePart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart23

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

def coreArithmeticDef_2752 (H N' : ℕ) (v : ℤ) : towerBound → ℤ := fun o => coreArithmeticDef_852 H N' o + v * coreArithmeticDef_2252 N' o

def coreArithmeticDef_112 (H N' : ℕ) : Finset CombinatoricsGraphNs16 := {val_iff_lem_8 H 0, val_iff_lem_8 N' 1, val_iff_lem_8 N' 2}

def zmodDef_372 (p n H N' : ℕ) : ℕ := H * N' / p ^ (n + 1)

structure ConvexMeasureNs1756 (p n H N' : ℕ) [NeZero p] (v : ℤ) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (τ : ℝ) where
  E₁ : towerBound → ZMod (p ^ (n + 1))
  E₂ : towerBound → ZMod (p ^ (n + 1))
  R : towerBound → Fin (zmodDef_372 p n H N')
  R' : towerBound → Fin (zmodDef_372 p n H N')
  deriv_norm_eventually_lem : MatrixLinearNs1134 fun o => (E₁ o, E₂ o, R o, R' o)
  zmod_eq_fld_2 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o
  zmod_eq_fld : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = h_zmod_hyp_8 o
  dec : card_abs_prod_le_lem (fun o => coreArithmeticDef_2752 H N' v o ≠ ((E₁ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R o : ℕ) : ℤ)) ≤ τ
  matrix_linear_eq_zero_lem_1628 : card_abs_prod_le_lem (fun o => coreArithmeticDef_2752 H N' (v + p) o ≠
    ((E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R' o : ℕ) : ℤ)) ≤ τ
  top : ∃ (f : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (zmodDef_372 p n H N') × Fin (zmodDef_372 p n H N') →
      ((m : coreArithmeticDef_112 H N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))))
    (g : ((m : coreArithmeticDef_112 H N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) →
      ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (zmodDef_372 p n H N') × Fin (zmodDef_372 p n H N')),
    card_abs_prod_le_lem (fun o => IsPrimeLePred116 (coreArithmeticDef_112 H N') o ≠ f (E₁ o, h_zmod_hyp_8 o, R o, R' o)) ≤ τ ∧
      card_abs_prod_le_lem (fun o => (E₁ o, h_zmod_hyp_8 o, R o, R' o) ≠ g (IsPrimeLePred116 (coreArithmeticDef_112 H N') o)) ≤ τ

theorem core_arithmetic_nonempty_of_prime_abs_lem {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (core_arithmetic_eq_lem_15176 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hQ : p ^ (n + 1) ≤ H * N') {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)}
    {τ₀ : ℝ} (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) (hi : Indep h_zmod_hyp_8 (mvpoly_poly_eq_lem_28 (coreArithmeticDef_852 H N') h_step_hyp_41600))
    (h₁ : card_abs_prod_le_lem (fun o => h_step_hyp_41600 o ≠ matrixLinearDef_666 (p ^ n) (coreArithmeticDef_852 H N') o) ≤ τ₀)
    (h₂ : card_abs_prod_le_lem (fun o => h_zmod_hyp_8 o ≠ matrixLinearDef_666 (p ^ n) (coreArithmeticDef_2252 N') o) ≤ τ₀) :
    Nonempty (ConvexMeasureNs1756 p n H N' v h_step_hyp_41600 h_zmod_hyp_8
      (4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H)) := by
  classical
  have hpp : p.Prime := Fact.out
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hc : 0 < H * N' / p ^ (n + 1) := Nat.div_pos hQ (pow_pos hpp.pos _)
  have : NeZero (H * N' / p ^ (n + 1)) := ⟨hc.ne'⟩
  have hTU : MatrixLinearNs1134 (IsPrimeLePred116 (coreArithmeticDef_1906 H N')) := discr_measurable_eq_lem _
  have h_step_hyp_28838 := card_le_lem_504 hTU (zmodDef_316 p n H N' v) (abs_prop_lem_26 hH) (card_zmod_le_lem_14 hH hN hHp)
  have h_step_hyp_29060 : Loc fun o => zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) :=
    (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 _).comp (zmodDef_316 p n H N' v)
  have h_step_hyp_5902 : MatrixLinearNs1134 fun o => (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_59994
      ⟨fun matrixLinearDef_184 => (matrixLinearDef_184.1 + (v : ZMod (p ^ n)) * matrixLinearDef_184.2, matrixLinearDef_184.2), fun matrixLinearDef_184 => (matrixLinearDef_184.1 - (v : ZMod (p ^ n)) * matrixLinearDef_184.2, matrixLinearDef_184.2),
        fun matrixLinearDef_184 => by simp, fun matrixLinearDef_184 => by simp⟩
  have h0 : card_abs_prod_le_lem (fun o => (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) ≠
      (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).1) ≤ τ₀ + τ₀ := by
    refine le_trans (ConvexMeasureNs72.convex_measure_le_lem_1206 ?_) (add_le_add h₁ h₂)
    intro o h1 h2 h3
    apply h3
    have hb1 := not_not.mp h1
    have hb2 := not_not.mp h2
    simp only [matrixLinearDef_666] at hb1 hb2
    rw [core_arithmetic_le_lem_5830 hH hN] at hb1
    rw [core_arithmetic_eq_lem_16154 (H := H) hN] at hb2
    refine Prod.ext ?_ hb2
    show h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o = ((IsCoreArithmeticLePred80 v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) : ℤ) : ZMod (p ^ n))
    rw [hb1, hb2]
    unfold IsCoreArithmeticLePred80
    push_cast
    ring
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_16490⟩ := core_arithmetic_ne_of_card_lem h_step_hyp_29060 h_step_hyp_28838 h_step_hyp_5902 h0
  obtain ⟨e, he, h_eq_hyp_2712⟩ := sum_eq_zero_of_submodule_card_lem (ZMod p) IsConvexMeasureExistsPred82.1
  have h_step_hyp_4640 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o => (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o)) Z) e) :=
    convex_measure_iff_lem_102.2 ⟨IsConvexMeasureExistsPred82, he, h_eq_hyp_2712.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) ×
      Fin (H * N' / p ^ (n + 1)))) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
    fun t => (IsPrimeZmodZmodLePred p n t.1.1.1 t.1.2.1, IsPrimeZmodZmodLePred p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, R, R'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, R₂, R₂'⟩, d₂'⟩ h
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
    · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
      ring
  have h_le_hyp_8378 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_4640 (Equiv.ofBijective F hF)
  have hg := core_arithmetic_le_of_abs_lem_46 (n := n) hH hN core_arithmetic_eq_lem_15176 hv'
  have h_step_hyp_23030 : card_abs_prod_le_lem (fun o => Z o ≠ (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).2) ≤
      card_abs_prod_le_lem (fun o => ¬ IsCoreArithmeticLePred356 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)) + (τ₀ + τ₀) := h_step_hyp_16490
  have key : ∀ A : towerBound → Prop, (∀ o, (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) =
      (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).1 → Z o = (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).2 →
      IsCoreArithmeticLePred356 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) → ¬ A o) →
      card_abs_prod_le_lem A ≤ 4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H := by
    intro A hA
    have s1 : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem (fun o => (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) ≠
        (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).1) +
        card_abs_prod_le_lem (fun o => Z o ≠ (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).2 ∨
          ¬ IsCoreArithmeticLePred356 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)) := by
      refine ConvexMeasureNs72.convex_measure_le_lem_1206 ?_
      intro o h1 h2 h_step_hyp_48210
      refine hA o (not_not.mp h1) ?_ ?_ h_step_hyp_48210
      · by_contra h
        exact h2 (Or.inl h)
      · by_contra h
        exact h2 (Or.inr h)
    have s2 : card_abs_prod_le_lem (fun o => Z o ≠ (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).2 ∨
        ¬ IsCoreArithmeticLePred356 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)) ≤
        card_abs_prod_le_lem (fun o => Z o ≠ (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).2) +
        card_abs_prod_le_lem (fun o => ¬ IsCoreArithmeticLePred356 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)) := by
      refine ConvexMeasureNs72.convex_measure_le_lem_1206 ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    have e1 : 6 * (H' : ℝ) / H = 6 * ((H' : ℝ) / H) := by ring
    have e2 : 16 * (H' : ℝ) / H = 16 * ((H' : ℝ) / H) := by ring
    have matrix_linear_eq_lem_9940 : 2 * (p : ℝ) ^ (n + 1) / (H * N') = 2 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have matrix_linear_eq_lem_662 : 4 * (p : ℝ) ^ (n + 1) / (H * N') = 4 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have hnn : 0 ≤ (H' : ℝ) / H := by positivity
    rw [e1, matrix_linear_eq_lem_9940] at hg
    rw [e2, matrix_linear_eq_lem_662]
    linarith
  have hL : ∀ o w, coreArithmeticDef_2752 H N' w o = IsCoreArithmeticLePred80 w (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) := by
    intro o w
    unfold coreArithmeticDef_2752 IsCoreArithmeticLePred80
    rw [core_arithmetic_le_lem_5830 hH hN, core_arithmetic_eq_lem_16154 hN]
  have h_step_hyp_43052 : ∀ o, (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o, h_zmod_hyp_8 o) = (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).1 →
      Z o = (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).2 → IsCoreArithmeticLePred356 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) →
      (IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1, h_zmod_hyp_8 o, (Z o).2.1, (Z o).2.2) =
        zmodDef_354 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) := by
    intro o hA hB hG
    have hA1 : h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o = (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).1.1 :=
      congrArg Prod.fst hA
    have hA2 : h_zmod_hyp_8 o = (zmodDef_316 p n H N' v (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o)).1.2 := congrArg Prod.snd hA
    rw [hA1, hB, zmod_eq_lem_684 hG.1, hA2]
    rfl
  refine ⟨{
    E₁ := fun o => IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1
    E₂ := fun o => IsPrimeZmodZmodLePred p n (h_zmod_hyp_8 o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    deriv_norm_eventually_lem := h_le_hyp_8378
    zmod_eq_fld_2 := fun o => zmod_eq_lem_836 _ _
    zmod_eq_fld := fun o => zmod_eq_lem_836 _ _
    dec := ?_
    matrix_linear_eq_zero_lem_1628 := ?_
    top := ?_ }⟩
  · refine key _ ?_
    intro o hA hB hG coeff_ne_zero_of_val_lem
    apply coeff_ne_zero_of_val_lem
    have h := congrArg (fun t => t.1) (h_step_hyp_43052 o hA hB hG)
    have h' := congrArg (fun t => t.2.2.1) (h_step_hyp_43052 o hA hB hG)
    simp only at h h'
    rw [h, h', hL o v]
    have := zmod_eq_lem_1070 (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.1 hG.2.1
    push_cast at this
    exact this.symm
  · refine key _ ?_
    intro o hA hB hG coeff_ne_zero_of_val_lem
    apply coeff_ne_zero_of_val_lem
    have h := congrArg (fun t => t.1) (h_step_hyp_43052 o hA hB hG)
    have h' := congrArg (fun t => t.2.2.2) (h_step_hyp_43052 o hA hB hG)
    have hY : h_zmod_hyp_8 o = (coreArithmeticDef_1340 (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) : ZMod (p ^ n)) := congrArg Prod.snd hA
    simp only at h h'
    have hsum : IsPrimeZmodZmodLePred p n (h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * IsPrimeZmodZmodLePred p n (h_zmod_hyp_8 o) (e o) =
        (IsCoreArithmeticLePred80 (v + p) (IsPrimeLePred116 (coreArithmeticDef_1906 H N') o) : ZMod (p ^ (n + 1))) := by
      rw [h, zmod_eq_lem_680 hY, zmod_eq_lem_402]
      unfold zmodDef_354
      push_cast
      ring
    rw [hsum, h', hL o (v + p)]
    have := zmod_eq_lem_1070 (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.2.2.1 hG.2.2.2
    push_cast at this
    exact this.symm
  · refine ⟨zmodDef_398 p n H N' v, zmodDef_354 p n H N' v, key _ ?_, key _ ?_⟩
    · intro o hA hB hG coeff_ne_zero_of_val_lem
      apply coeff_ne_zero_of_val_lem
      exact ((congrArg (zmodDef_398 p n H N' v) (h_step_hyp_43052 o hA hB hG)).trans (core_arithmetic_eq_lem_6646 hH hG)).symm
    · intro o hA hB hG coeff_ne_zero_of_val_lem
      exact coeff_ne_zero_of_val_lem (h_step_hyp_43052 o hA hB hG)

end AnalyticZeroFree
