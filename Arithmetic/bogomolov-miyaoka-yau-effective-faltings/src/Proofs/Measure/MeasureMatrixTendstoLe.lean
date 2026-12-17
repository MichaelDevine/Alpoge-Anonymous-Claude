module

public import Proofs.Measure.MeasureMatrixTendstoIff
public import Proofs.Measure.MeasureTendstoNhdsLt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

theorem aux_le_lem_6113 (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : expDef_84 u (-φ) ≤ 1 := by
  unfold expDef_84
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))

theorem AuxNs4239.tendsto_nhds_lem_10 (σ : AuxNs4239) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.aux_sym_6638.const_div_atTop c

theorem AuxNs4239.tendsto_nhds_of_eventually_lem_4 (σ : AuxNs4239) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendsto_nhds_lem_10 c))
  filter_upwards [h, σ.eventually_filter_lt_lem_2] with J aux_sym_5952 pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr

theorem AuxNs4239.tendsto_nhds_lem_148 (σ : AuxNs4239) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expDef_84 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendsto_nhds_of_eventually_lem_4 (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.eventually_filter_lt_lem_2.mono fun J aux_sym_5952 => log_le_lem_356 aux_sym_5952.le ϑ)
  filter_upwards [σ.eventually_filter_lt_lem_2] with J aux_sym_5952 using (mul_div_cancel_right₀ _ aux_sym_5952.ne').symm

namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239}

theorem matrix_log_le_lem_2 (d : AuxNs273 A) {S : A.M.Sub Unit} (hS : A.AuxNs457 S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.matrixLogDef_4 (aux_decl_764 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - aux_sym_3844.aux_sym_6360 S) * Real.log n| ≤ 3 * aux_sym_9945 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have aux_sym_10069 : ∀ {U : A.M.Sub Unit}, A.AuxNs457 U → d.matrixLogDef_4 U (n • (1 : Matrix Unit Unit ℚ)) = aux_sym_3844.aux_sym_6360 U * Real.log n :=
    fun hU => by rw [d.log_eq_of_matrix_lem_2 hU _ h₀.ne', d.matrix_eq_zero_lem_4 hU, AuxStruct26.Sub.aux_lem_78, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.matrixLogDef_4 (aux_decl_764 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.matrixLogDef_4 (aux_decl_764 (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    eq_of_matrix_lem_34 d (Equiv.sumComm _ _) (aux_lem_33532 aux_sym_5968 hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.log_card_le_lem_99 (t := n • (1 : Matrix Unit Unit ℚ)) aux_sym_5968
    (by rw [AuxStruct26.Sub.eq_of_matrix_lem_555 unit, AuxStruct26.Sub.aux_lem_78]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [AuxNs273.aux_decl_785, top_inf_eq, AuxStruct26.Sub.eq_of_matrix_lem_911 unit, AuxStruct26.Sub.aux_lem_27450, aux_sym_10069 hS, aux_sym_10069 aux_sym_5968,
    ← swap] at key
  have mass : aux_sym_3844.aux_sym_6360 (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring

theorem aux_le_lem_37 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) (h' : ∀ J, A.AuxNs457 (S' J))
    (le : ∀ J, S J ≤ S' J) : (aux_sym_60 S h : AuxNs2098 A σ) ≤ aux_sym_60 S' h' :=
  aux_iff_lem_924.2 ⟨fun _ => aux_sym_10991 ℚ id, aux_lem_11020 _, .of_forall fun J x hx => by
    rw [aux_eq_lem_8387]
    exact ⟨le J hx, rfl⟩⟩

theorem aux_le_lem_6626 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) : (aux_sym_60 S h : AuxNs2098 A σ) ≤ o :=
  aux_le_lem_37 h _ fun _ => le_top

theorem tendsto_nhds_lem_231 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => aux_sym_3844.aux_sym_6360 (S J)) σ.𝒰 (𝓝 (aux_sym_10758 σ.𝒰 fun J => aux_sym_3844.aux_sym_6360 (S J))) :=
  tendsto_nhds_lem_109 σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (aux_sym_3844.aux_le_lem_9167 _), ← A.mass]
    exact aux_sym_3844.aux_le_lem_1915 le_top)

variable {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)

theorem aux_le_lem_7518 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) : R.U (aux_sym_60 S h) ≤ R.C.o.pow Unit := by
  rw [aux_sym_223.aux_eq_lem_16223, ← R.fld_718]
  exact R.mono (aux_le_lem_6626 h)

theorem aux_eq_lem_15334 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.aux_sym_3447 (R.U (aux_sym_60 S h)) φ = φ * aux_sym_10758 σ.𝒰 fun J => aux_sym_3844.aux_sym_6360 (S J) := by
  have lim := σ.tendsto_nhds_of_eventually_lem_4 (a := (1 - aux_sym_10758 σ.𝒰 fun J => aux_sym_3844.aux_sym_6360 (S J)) * -φ) ?_
    (.of_forall fun J => matrix_log_le_lem_2 d (h J) (aux_lt_lem_1351 (σ.u J) (-φ)) (aux_le_lem_6113 _ hφ))
  · have aux_sym_10069 := tendsto_nhds_unique (matrix_tendsto_lem_2 R φ (w := h) (r := card_lem_29 σ) (n := matrix_eventually_exists_lem_3 σ)) lim
    have h_step_41564 := R.C.aux_sym_2712 Unit
    rw [aux_sym_223.aux_sym_3447, ← AuxStruct318.aux_eq_lem_15046, aux_sym_223.aux_eq_lem_9079 (R.C.fld_2495 φ _ (R.mem _))
      (aux_sym_223.aux_mem_lem_1060 φ h_step_41564) le_sup_right, aux_sym_223.card_eq_lem_172 φ h_step_41564, AuxStruct262.aux_eq_zero_lem_1065]
    refine (congrArg (· - _) aux_sym_10069).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (tendsto_nhds_lem_231 S)).mul (σ.tendsto_nhds_lem_148 (-φ))

theorem aux_eq_lem_9965 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) :
    R.C.aux_sym_332 (R.U (aux_sym_60 S h)) = aux_sym_10758 σ.𝒰 fun J => aux_sym_3844.aux_sym_6360 (S J) :=
  (aux_eq_lem_15334 R h zero_le_one).trans (one_mul _)

theorem aux_lem_5845 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) : R.C.AuxNs94 (R.U (aux_sym_60 S h)) :=
  (aux_sym_223.aux_iff_lem_1072 (R.mem _) (aux_le_lem_7518 R h)).2 fun φ hφ => by rw [aux_eq_lem_15334 R h hφ, aux_eq_lem_9965]

theorem eq_of_tendsto_nhds_lem_14 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) (h' : ∀ J, A.AuxNs457 (S' J))
    (e : Tendsto (fun J => AuxStruct315.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (aux_sym_60 (fun J => S J ⊓ S' J) fun J => aux_lem_2807 (h J) (h' J)) = R.U (aux_sym_60 S h) := by
  refine (aux_lem_5845 R _).aux_eq_lem_154 (aux_lem_5845 R h) (R.mono (aux_le_lem_37 _ _ fun _ => inf_le_left)) ?_
  rw [aux_eq_lem_9965, aux_eq_lem_9965]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((tendsto_nhds_lem_231 S).sub (tendsto_nhds_lem_231 fun J => S J ⊓ S' J)) e)).le

end AuxNs2098
end aux_sym_4249
