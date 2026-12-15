module
public import Proofs.CoreArithmetic.ArtinGaloisNs258DegExists2
public import Proofs.WittSubspace.ArtinGaloisNs258WittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258
open NumberField IsDedekindDomain
open scoped Nat

theorem combinatorics_graph_eq_lem_5326 : PrimeSpectrumIdealPrimeStruct4 := by
  intro L K _ _ _ _ g l E w R u D ev hl h_log_height_eq_hyp_10 hR matrix_linear_eq_of_mvpoly_poly_lem_12 h_step_hyp_36800 hstab
  classical
  have hmem := core_arithmetic_mem_lem_428 R D hstab
  let h_eq_hyp_1156 : (Fin g →₀ ℕ) → R → R := fun α r => ⟨artinGaloisDef_1332 D α r, hmem α r r.2⟩
  have h_step_hyp_47874 : ∀ α r, (h_eq_hyp_1156 α r : K) = artinGaloisDef_1332 D α r := fun _ _ => rfl
  let fac : (Fin g →₀ ℕ) → L := fun α => (l : L) ^ (2 * α.degree) / ∏ j, ((α j)! : L)
  have h_le_hyp_11566 : ∀ α : Fin g →₀ ℕ, (∏ j, ((α j)! : L)) ≠ 0 := fun α =>
    Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_step_hyp_31100 : fac 0 = 1 := by simp [fac]
  have h_step_hyp_6516 : ∀ (α : Fin g →₀ ℕ) (p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)), p ∈ Finset.antidiagonal α →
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
    have mvpoly_poly_tot_deg_le_lem_206 : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) * ((∏ j, ((p.1 j)! : L)) * ∏ j, ((p.2 j)! : L)) =
        ∏ j, ((p.1 j + p.2 j)! : L) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => key j
    have hc0 : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
    have h1 := h_le_hyp_11566 p.1
    have h2 := h_le_hyp_11566 p.2
    simp only [fac, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_prod]
    rw [← mvpoly_poly_tot_deg_le_lem_206, mul_add, pow_add]
    field_simp
  let h_matrix_hyp_52 : R → MvPowerSeries (Fin g) L := fun r => fun α => ev (h_eq_hyp_1156 α r) * fac α
  have h_le_hyp_7494 : ∀ r α, MvPowerSeries.coeff α (h_matrix_hyp_52 r) = ev (h_eq_hyp_1156 α r) * fac α := fun _ _ => rfl
  let τ : R →+* MvPowerSeries (Fin g) L :=
    { toFun := h_matrix_hyp_52
      map_one' := by
        refine MvPowerSeries.ext fun α => ?_
        rw [MvPowerSeries.coeff_one, h_le_hyp_7494]
        split_ifs with h0
        · subst h0
          have : h_eq_hyp_1156 0 1 = 1 := Subtype.ext (by simp [h_step_hyp_47874, core_arithmetic_mem_lem_1156])
          rw [this, map_one, h_step_hyp_31100, mul_one]
        · have : h_eq_hyp_1156 α 1 = 0 :=
            Subtype.ext (by simpa [h_step_hyp_47874] using core_arithmetic_eq_zero_lem_954 D (fun j => (D j).map_one_eq_zero) h0)
          rw [this, map_zero, zero_mul]
      map_mul' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (h_matrix_hyp_52 (r * s)) = MvPowerSeries.coeff α (h_matrix_hyp_52 r * h_matrix_hyp_52 s)
        rw [MvPowerSeries.coeff_mul, h_le_hyp_7494]
        simp only [h_le_hyp_7494]
        have hL : h_eq_hyp_1156 α (r * s) = ∑ p ∈ Finset.antidiagonal α,
            ((∏ j, (α j).choose (p.1 j) : ℕ) : R) * (h_eq_hyp_1156 p.1 r * h_eq_hyp_1156 p.2 s) := by
          apply Subtype.ext
          push_cast
          simpa [h_step_hyp_47874] using abs_eq_zero_lem_216 L K g D α (r : K) (s : K)
        rw [hL, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [map_mul, map_mul, map_natCast]
        linear_combination (ev (h_eq_hyp_1156 p.1 r) * ev (h_eq_hyp_1156 p.2 s)) * h_step_hyp_6516 α p hp
      map_zero' := by
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (h_matrix_hyp_52 0) = _
        rw [h_le_hyp_7494]
        have : h_eq_hyp_1156 α 0 = 0 := Subtype.ext (by simp [h_step_hyp_47874])
        rw [this, map_zero, zero_mul, map_zero]
      map_add' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (h_matrix_hyp_52 (r + s)) = MvPowerSeries.coeff α (h_matrix_hyp_52 r + h_matrix_hyp_52 s)
        rw [map_add, h_le_hyp_7494, h_le_hyp_7494, h_le_hyp_7494]
        have : h_eq_hyp_1156 α (r + s) = h_eq_hyp_1156 α r + h_eq_hyp_1156 α s := Subtype.ext (by simp [h_step_hyp_47874])
        rw [this, map_add, add_mul] }
  have hcoeff : ∀ r α, MvPowerSeries.coeff α (τ r) = ev (h_eq_hyp_1156 α r) * fac α := fun _ _ => rfl
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro c h hc
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, MvPowerSeries.coeff_C]
    split_ifs with h0
    · subst h0
      have : h_eq_hyp_1156 0 ⟨_, h⟩ = ⟨_, h⟩ := Subtype.ext (by simp [h_step_hyp_47874, core_arithmetic_mem_lem_1156])
      obtain ⟨h', h_step_hyp_38134⟩ := hR c hc
      rw [this, h_step_hyp_31100, mul_one]
      exact h_step_hyp_38134
    · have : h_eq_hyp_1156 α ⟨_, h⟩ = 0 := Subtype.ext (by
        simpa [h_step_hyp_47874] using core_arithmetic_eq_zero_lem_954 D (fun j => (D j).map_algebraMap c) h0)
      rw [this, map_zero, zero_mul]
  · intro i
    have hx : ∀ j k, D k (D j (u i : K)) = 0 := by
      intro j k
      rw [h_step_hyp_36800]
      split_ifs <;> simp [Derivation.leibniz_pow, Derivation.map_natCast]
    have hsne : ∀ j : Fin g, (Finsupp.single j 1 : Fin g →₀ ℕ) ≠ 0 := fun j =>
      Finsupp.single_ne_zero.2 one_ne_zero
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
    by_cases h0 : α = 0
    · subst h0
      have : h_eq_hyp_1156 0 (u i) = u i := Subtype.ext (by simp [h_step_hyp_47874, core_arithmetic_mem_lem_1156])
      rw [this, h_step_hyp_31100, if_pos rfl, if_neg (hsne i).symm]
      ring
    by_cases h1 : α.degree = 1
    · obtain ⟨j, rfl⟩ := core_arithmetic_exists_of_deg_lem_2 h1
      have h_prod_eq_hyp_18 : (∏ k, (((Finsupp.single j 1 : Fin g →₀ ℕ) k)! : L)) = 1 :=
        Finset.prod_eq_one fun k _ => by
          rw [Finsupp.single_apply]
          split_ifs <;> simp
      have matrix_eq_lem_1888 : fac (Finsupp.single j 1) = (l : L) ^ 2 := by
        simp only [fac, h_prod_eq_hyp_18, Finsupp.degree_single, div_one, mul_one]
      have core_arithmetic_le_of_exp_norm_lem : h_eq_hyp_1156 (Finsupp.single j 1) (u i) = if i = j then (l : R) ^ E else 0 := by
        apply Subtype.ext
        rw [h_step_hyp_47874, core_arithmetic_eq_lem_19994, h_step_hyp_36800]
        split_ifs <;> simp
      rw [core_arithmetic_le_of_exp_norm_lem, matrix_eq_lem_1888, if_neg h0]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, map_pow, map_natCast]
        ring
      · rw [if_neg hij, if_neg (fun h => hij ((Finsupp.single_left_inj one_ne_zero).1 h).symm), map_zero]
        ring
    · have h2 : 2 ≤ α.degree := by
        have : α.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff _).1 h)
        omega
      have : h_eq_hyp_1156 α (u i) = 0 := Subtype.ext (by
        simpa [h_step_hyp_47874] using core_arithmetic_eq_zero_of_deg_lem D hx h2)
      have coeff_ne_zero_of_val_lem : α ≠ Finsupp.single i 1 := fun h => h1 (by rw [h, Finsupp.degree_single])
      rw [this, map_zero, zero_mul, if_neg h0, if_neg coeff_ne_zero_of_val_lem]
      ring
  · intro r α
    rw [hcoeff, map_mul]
    have hpos : 0 < w.valuation L (∏ j, ((α j)! : L)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h_le_hyp_11566 α))
    calc w.valuation L (ev (h_eq_hyp_1156 α r)) * w.valuation L (fac α) ≤ 1 * w.valuation L (l : L) ^ α.degree := by
          refine mul_le_mul' (matrix_linear_eq_of_mvpoly_poly_lem_12 _) ?_
          simp only [fac, map_div₀]
          exact (div_le_iff₀ hpos).2 (witt_subspace_eq_lem_570 L g l w hl h_log_height_eq_hyp_10 α)
      _ = _ := one_mul _

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258
