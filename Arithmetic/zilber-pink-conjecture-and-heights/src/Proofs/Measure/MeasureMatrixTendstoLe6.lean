module

public import Proofs.Measure.MeasureMatrixTendstoIff2
public import Proofs.Measure.MeasureFilterDistLt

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
  tendsto_const_nhds.div_atTop σ.aux_sym_6638
theorem AuxNs4239.tendsto_nhds_of_eventually_lem_4 (σ : AuxNs4239) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a))
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine AuxNs1252.tendsto_nhds_lem_250 (fun ε hε => ?_) (fun ε hε => ?_) hg <;>
  filter_upwards [h, AuxNs1252.eventually_filter_le_lem_8 σ c hε] with J h h' <;> linarith [abs_le.1 h]
theorem AuxNs4239.tendsto_nhds_lem_148 (σ : AuxNs4239) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expDef_84 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) :=
  AuxNs1252.tendsto_nhds_lem_105 σ ϑ
namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239}

theorem matrix_log_le_lem_2 (d : AuxNs273 A) {S : A.M.Sub Unit} (hS : A.AuxNs457 S)
    {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.matrixLogDef_4 (aux_decl_764 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - aux_sym_3844.aux_sym_6360 S) * Real.log n| ≤ 3 * aux_sym_9945 3 := by
  have hn := h₀.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast h₀
  have key := d.log_card_le_lem_99 (S₀ := (⊤ : A.M.Sub Unit)) (t := 1) aux_sym_5968 (AuxStruct26.Sub.aux_lem_78 _) hS
    (inv_pos.2 h₀) fun _ _ => by simpa using (one_le_inv₀ hnR).2 (by exact_mod_cast h₁)
  rw [AuxNs273.aux_decl_785, AuxStruct26.Sub.aux_lem_27450, top_inf_eq, d.matrix_eq_zero_lem_4 hS, d.matrix_eq_zero_lem_4 aux_sym_5968] at key
  have aux_sym_2220 : d.matrixLogDef_4 (aux_decl_764 S ⊤) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.matrixLogDef_4 (aux_decl_764 ⊤ S) (n • Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) :=
    eq_of_matrix_lem_34 d (Equiv.sumComm Unit Unit) (aux_lem_33532 aux_sym_5968 hS) (fun _ => and_comm)
      (by rintro _ (_ | _) <;> simp [hn])
  have aux_sym_4418 :
      (aux_decl_764 (⊤ : A.M.Sub Unit) S).map (Matrix.fromCols (1 : Matrix Unit Unit ℚ) (n⁻¹ • 1)) = ⊤ :=
    top_le_iff.1 fun y _ => ⟨Sum.elim y 0, AuxStruct26.Sub.aux_iff_lem_1132.2 ⟨trivial, S.1.zero_mem⟩, by
      funext k; cases k; simp [aux_sym_9294, Fintype.sum_sum_type]⟩
  rw [aux_sym_2220, d.log_eq_of_matrix_lem_2 (aux_lem_33532 aux_sym_5968 hS) _ hn, aux_sym_4418, aux_sym_3844.aux_eq_lem_930, A.mass, abs_of_pos hnR]
  simp only [Fintype.card_unit, Nat.cast_one, mul_one, Nat.reduceAdd, Real.log_inv,
    Rat.cast_inv] at key ⊢
  convert key using 2
  ring
theorem aux_le_lem_37 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) (h' : ∀ J, A.AuxNs457 (S' J))
    (le : ∀ J, S J ≤ S' J) : (aux_sym_60 S h : AuxNs2098 A σ) ≤ aux_sym_60 S' h' :=
  aux_iff_lem_924.2 ⟨fun _ => 1, of_matrix_lem_303 fun J k i => by cases k; cases i; simp,
    .of_forall fun J x hx => ⟨by rw [aux_sym_324]; exact AuxStruct26.Sub.aux_iff_lem_16.1 (le J) hx, by simp [aux_sym_324]⟩⟩
theorem aux_le_lem_6626 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) : (aux_sym_60 S h : AuxNs2098 A σ) ≤ o :=
  aux_le_lem_37 h (fun _ => aux_sym_5968) fun _ => le_top
theorem tendsto_nhds_lem_231 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => aux_sym_3844.aux_sym_6360 (S J)) σ.𝒰 (𝓝 (aux_sym_10758 σ.𝒰 fun J => aux_sym_3844.aux_sym_6360 (S J))) := by
  refine tendsto_nhds_lem_109 σ.𝒰 (C := 1) (.of_forall fun J => abs_le.2 ⟨?_, ?_⟩)
  · exact neg_one_lt_zero.le.trans ENNReal.toReal_nonneg
  · exact (aux_sym_3844.aux_sym_4351.monotone le_top).trans (by rw [aux_sym_3844.aux_eq_lem_930, A.mass, mul_one]; simp)
variable {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)

theorem aux_le_lem_7518 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) :
    R.U (aux_sym_60 S h) ≤ R.C.o.pow Unit := by
  rw [aux_sym_223.aux_eq_lem_16223]
  exact (R.mono (aux_le_lem_6626 h)).trans R.fld_718.le
theorem aux_eq_lem_15334 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.aux_sym_3447 (R.U (aux_sym_60 S h)) φ = φ * aux_sym_10758 σ.𝒰 fun J => aux_sym_3844.aux_sym_6360 (S J) := by
  have v := tendsto_nhds_unique (matrix_tendsto_lem_2 R φ (S := S) (t := fun _ => 1) (w := h)
    (r := card_lem_29 σ) (n := matrix_eventually_exists_lem_3 σ)) (σ.tendsto_nhds_of_eventually_lem_4
      (((tendsto_const_nhds.sub (tendsto_nhds_lem_231 S)).mul (σ.tendsto_nhds_lem_148 (-φ))).congr fun J =>
        (mul_div_assoc _ _ _).symm)
      (.of_forall fun J => matrix_log_le_lem_2 d (h J) (aux_lt_lem_1351 _ _) (aux_le_lem_6113 _ hφ)))
  rw [aux_sym_223.aux_sym_3447, ← R.C.aux_eq_lem_15046, aux_sym_223.aux_eq_lem_9079 (R.C.fld_2495 φ _ (R.mem _))
    (aux_sym_223.aux_mem_lem_1060 φ (R.C.aux_sym_2712 Unit)) le_sup_right, aux_sym_223.card_eq_lem_172 φ (R.C.aux_sym_2712 Unit),
    R.C.toAuxStruct262.aux_eq_zero_lem_1065 Unit]
  erw [v]
  simp only [Fintype.card_unit, Nat.cast_one]
  ring
theorem aux_eq_lem_9965 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) :
    R.C.aux_sym_332 (R.U (aux_sym_60 S h)) = aux_sym_10758 σ.𝒰 fun J => aux_sym_3844.aux_sym_6360 (S J) :=
  (aux_eq_lem_15334 R h zero_le_one).trans (one_mul _)
theorem aux_lem_5845 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) : R.C.AuxNs94 (R.U (aux_sym_60 S h)) :=
  (aux_sym_223.aux_iff_lem_1072 (R.mem _) (aux_le_lem_7518 R h)).2 fun φ hφ => by rw [aux_eq_lem_15334 R h hφ, aux_eq_lem_9965 R h]
theorem eq_of_tendsto_nhds_lem_14 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) (h' : ∀ J, A.AuxNs457 (S' J))
    (e : Tendsto (fun J => AuxStruct315.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (aux_sym_60 (fun J => S J ⊓ S' J) fun J => aux_lem_2807 (h J) (h' J)) = R.U (aux_sym_60 S h) := by
  refine (aux_lem_5845 R _).aux_eq_lem_154 (aux_lem_5845 R h) (R.mono (aux_le_lem_37 _ h fun J => inf_le_left))
    (le_of_eq ?_)
  rw [aux_eq_lem_9965 R h, aux_eq_lem_9965 R]
  exact sub_eq_zero.1 (tendsto_nhds_unique ((tendsto_nhds_lem_231 S).sub (tendsto_nhds_lem_231 fun J => S J ⊓ S' J)) e)
end AuxNs2098
end aux_sym_4249
