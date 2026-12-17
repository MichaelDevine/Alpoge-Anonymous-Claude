module
public import Proofs.Derivation.DerivationLinearMapSubringEq
public import Proofs.NumberField.NumberFieldIdealPrime2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs816
open NumberField IsDedekindDomain
open scoped Nat

theorem aux_lem_28057 : numberFieldDerivationRingHomDef_3 := by
  intro L K _ _ _ _ g l E w R u D ev hl h_step_45958 hR aux_sym_398 h_step_32482 hstab
  classical
  have hmem := mem_of_derivation_subring_lem_2 R D hstab
  let h_step_6635 : (Fin g →₀ ℕ) → R → R := fun α r => ⟨derivationLinearMapListDef_2 D α r, hmem α r r.2⟩
  have h_step_42351 : ∀ α r, (h_step_6635 α r : K) = derivationLinearMapListDef_2 D α r := fun _ _ => rfl
  let fac : (Fin g →₀ ℕ) → L := fun α => (l : L) ^ (2 * α.degree) / ∏ j, ((α j)! : L)
  have h_step_41598 : ∀ α : Fin g →₀ ℕ, (∏ j, ((α j)! : L)) ≠ 0 := fun α =>
    Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_step_27443 : fac 0 = 1 := by simp [fac]
  have h_step_5691 : ∀ (α : Fin g →₀ ℕ) (p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)), p ∈ Finset.antidiagonal α →
      ((∏ j, (α j).choose (p.1 j) : ℕ) : L) * fac α = fac p.1 * fac p.2 := by
    intro α p hp
    rw [Finset.mem_antidiagonal] at hp
    subst hp
    have key : ∀ j, ((p.1 j + p.2 j).choose (p.1 j) : L) * (((p.1 j)! : L) * ((p.2 j)! : L)) =
        ((p.1 j + p.2 j)! : L) := by
      intro j
      rw [← mul_assoc]
      have := Nat.add_choose_mul_factorial_mul_factorial (p.1 j) (p.2 j)
      rw [← Nat.choose_symm_add] at this
      exact_mod_cast this
    have aux_sym_8200 : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) * ((∏ j, ((p.1 j)! : L)) * ∏ j, ((p.2 j)! : L)) =
        ∏ j, ((p.1 j + p.2 j)! : L) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => key j
    have hc0 : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
    have h1 := h_step_41598 p.1
    have h2 := h_step_41598 p.2
    simp only [fac, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_prod]
    rw [← aux_sym_8200, mul_add, pow_add]
    field_simp
  let h_step_35649 : R → MvPowerSeries (Fin g) L := fun r => fun α => ev (h_step_6635 α r) * fac α
  have h_step_26793 : ∀ r α, MvPowerSeries.coeff α (h_step_35649 r) = ev (h_step_6635 α r) * fac α := fun _ _ => rfl
  let τ : R →+* MvPowerSeries (Fin g) L :=
    { toFun := h_step_35649
      map_one' := by
        refine MvPowerSeries.ext fun α => ?_
        rw [MvPowerSeries.coeff_one, h_step_26793]
        split_ifs with h0
        · subst h0
          have : h_step_6635 0 1 = 1 := Subtype.ext (by simp [h_step_42351, eq_of_derivation_lem_693])
          rw [this, map_one, h_step_27443, mul_one]
        · have : h_step_6635 α 1 = 0 :=
            Subtype.ext (by simpa [h_step_42351] using eq_zero_of_derivation_lem_106 D (fun j => (D j).map_one_eq_zero) h0)
          rw [this, map_zero, zero_mul]
      map_mul' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (h_step_35649 (r * s)) = MvPowerSeries.coeff α (h_step_35649 r * h_step_35649 s)
        rw [MvPowerSeries.coeff_mul, h_step_26793]
        simp only [h_step_26793]
        have hL : h_step_6635 α (r * s) = ∑ p ∈ Finset.antidiagonal α,
            ((∏ j, (α j).choose (p.1 j) : ℕ) : R) * (h_step_6635 p.1 r * h_step_6635 p.2 s) := by
          apply Subtype.ext
          push_cast
          simpa [h_step_42351] using aux_lem_15593 L K g D α (r : K) (s : K)
        rw [hL, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [map_mul, map_mul, map_natCast]
        linear_combination (ev (h_step_6635 p.1 r) * ev (h_step_6635 p.2 s)) * h_step_5691 α p hp
      map_zero' := by
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (h_step_35649 0) = _
        rw [h_step_26793]
        have : h_step_6635 α 0 = 0 := Subtype.ext (by simp [h_step_42351])
        rw [this, map_zero, zero_mul, map_zero]
      map_add' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (h_step_35649 (r + s)) = MvPowerSeries.coeff α (h_step_35649 r + h_step_35649 s)
        rw [map_add, h_step_26793, h_step_26793, h_step_26793]
        have : h_step_6635 α (r + s) = h_step_6635 α r + h_step_6635 α s := Subtype.ext (by simp [h_step_42351])
        rw [this, map_add, add_mul] }
  have hcoeff : ∀ r α, MvPowerSeries.coeff α (τ r) = ev (h_step_6635 α r) * fac α := fun _ _ => rfl
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro c h hc
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, MvPowerSeries.coeff_C]
    split_ifs with h0
    · subst h0
      have : h_step_6635 0 ⟨_, h⟩ = ⟨_, h⟩ := Subtype.ext (by simp [h_step_42351, eq_of_derivation_lem_693])
      obtain ⟨h', h_step_33668⟩ := hR c hc
      rw [this, h_step_27443, mul_one]
      exact h_step_33668
    · have : h_step_6635 α ⟨_, h⟩ = 0 := Subtype.ext (by
        simpa [h_step_42351] using eq_zero_of_derivation_lem_106 D (fun j => (D j).map_algebraMap c) h0)
      rw [this, map_zero, zero_mul]
  · intro i
    have hx : ∀ j k, D k (D j (u i : K)) = 0 := by
      intro j k
      rw [h_step_32482]
      split_ifs <;> simp [Derivation.leibniz_pow, Derivation.map_natCast]
    have hsne : ∀ j : Fin g, (Finsupp.single j 1 : Fin g →₀ ℕ) ≠ 0 := fun j =>
      Finsupp.single_ne_zero.2 one_ne_zero
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
    by_cases h0 : α = 0
    · subst h0
      have : h_step_6635 0 (u i) = u i := Subtype.ext (by simp [h_step_42351, eq_of_derivation_lem_693])
      rw [this, h_step_27443, if_pos rfl, if_neg (hsne i).symm]
      ring
    by_cases h1 : α.degree = 1
    · obtain ⟨j, rfl⟩ := finsupp_eq_lem_104 h1
      have h_step_51622 : (∏ k, (((Finsupp.single j 1 : Fin g →₀ ℕ) k)! : L)) = 1 :=
        Finset.prod_eq_one fun k _ => by
          rw [Finsupp.single_apply]
          split_ifs <;> simp
      have aux_sym_6822 : fac (Finsupp.single j 1) = (l : L) ^ 2 := by
        simp only [fac, h_step_51622, Finsupp.degree_single, div_one, mul_one]
      have aux_sym_6565 : h_step_6635 (Finsupp.single j 1) (u i) = if i = j then (l : R) ^ E else 0 := by
        apply Subtype.ext
        rw [h_step_42351, finsupp_eq_of_derivation_lem_3, h_step_32482]
        split_ifs <;> simp
      rw [aux_sym_6565, aux_sym_6822, if_neg h0]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, map_pow, map_natCast]
        ring
      · rw [if_neg hij, if_neg (fun h => hij ((Finsupp.single_left_inj one_ne_zero).1 h).symm), map_zero]
        ring
    · have h2 : 2 ≤ α.degree := by
        have : α.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff _).1 h)
        omega
      have : h_step_6635 α (u i) = 0 := Subtype.ext (by
        simpa [h_step_42351] using eq_zero_of_derivation_lem_99 D hx h2)
      have aux_sym_8036 : α ≠ Finsupp.single i 1 := fun h => h1 (by rw [h, Finsupp.degree_single])
      rw [this, map_zero, zero_mul, if_neg h0, if_neg aux_sym_8036]
      ring
  · intro r α
    rw [hcoeff, map_mul]
    have hpos : 0 < w.valuation L (∏ j, ((α j)! : L)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h_step_41598 α))
    calc w.valuation L (ev (h_step_6635 α r)) * w.valuation L (fac α) ≤ 1 * w.valuation L (l : L) ^ α.degree := by
          refine mul_le_mul' (aux_sym_398 _) ?_
          simp only [fac, map_div₀]
          exact (div_le_iff₀ hpos).2 (aux_lem_5504 L g l w hl h_step_45958 α)
      _ = _ := one_mul _

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs816
