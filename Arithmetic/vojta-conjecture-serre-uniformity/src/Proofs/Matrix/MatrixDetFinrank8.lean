module
public import Proofs.Matrix.MatrixDetFinrankEq16
public import Proofs.Matrix.MatrixDetSubmoduleEq14
public import Proofs.NumberField.NumberFieldMatrixLinearMap14

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace AuxNs3512.aux_sym_10280
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def aux_sym_317 (S : matrixZmodDef_42 p → Prop) (m : ℕ) : ℕ × matrixZmodDef_42 p →₀ ℚ :=
  ∑ X, if S X ∧ (m : ZMod p) = X.det then Finsupp.single (m, X) 1 else 0

theorem aux_lem_20703 (S : matrixZmodDef_42 p → Prop) (k m : ℕ) (X : matrixZmodDef_42 p) :
    aux_sym_317 S k (m, X) = if k = m ∧ S X ∧ (m : ZMod p) = X.det then 1 else 0 := by
  rw [aux_sym_317, Finsupp.finsetSum_apply, Finset.sum_eq_single X]
  · by_cases h : k = m
    · subst h
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · intro Y _ hY
    split_ifs <;> simp [hY]
  · simp

theorem complex_sum_eq_of_linear_map_lem_2 {lam : (ℕ × matrixZmodDef_42 p →₀ ℚ) →ₗ[ℚ] ℚ}
    (aux_sym_6910 : ∀ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p, lam P = 0) (S : matrixZmodDef_42 p → Prop) (m : ℕ) :
    (∑ X, if S X then matrixDef_7 lam m X else 0) = ((lam (aux_sym_317 S m) : ℝ) : ℂ) := by
  rw [aux_sym_317, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : (m : ZMod p) = X.det
  · by_cases h' : S X <;> simp [h, h', matrixDef_7]
  · have := aux_sym_6910 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))
    simp [h, matrixDef_7, this]

def aux_sym_205 (U : Sub p) (j : ℕ) : ℕ × matrixZmodDef_42 p →₀ ℚ :=
  if j % 2 = 0 then aux_sym_317 (· ∈ U) (j / 2 + 1) else aux_sym_317 (AuxNs2332 U) (j / 2 + 1)
def aux_decl_765 (p i y j : ℕ) : ℝ := if j % 2 = 0 then aux_sym_4203 y (j / 2 + 1) else aux_sym_9191 p i y (j / 2 + 1)

theorem aux_eq_lem_9267 (U : Sub p) (k : ℕ) : aux_sym_205 U (2 * k) = aux_sym_317 (· ∈ U) (k + 1) := by simp [aux_sym_205]
theorem aux_eq_lem_8097 (U : Sub p) (k : ℕ) : aux_sym_205 U (2 * k + 1) = aux_sym_317 (AuxNs2332 U) (k + 1) := by
  rw [aux_sym_205, ite_eq_right (by omega)]; congr 1; omega
theorem aux_eq_lem_319 (p i y k : ℕ) : aux_decl_765 p i y (2 * k) = aux_sym_4203 y (k + 1) := by simp [aux_decl_765]
theorem aux_eq_lem_1944 (p i y k : ℕ) : aux_decl_765 p i y (2 * k + 1) = aux_sym_9191 p i y (k + 1) := by
  rw [aux_decl_765, ite_eq_right (by omega)]; congr 1; omega

theorem mem_of_finrank_linear_map_lem {lam : (ℕ × matrixZmodDef_42 p →₀ ℚ) →ₗ[ℚ] ℚ}
    (aux_sym_6910 : ∀ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p, lam P = 0) {G : matrixZmodDef_42 p → ℍ → ℂ}
    (hG : AuxNs3277 G (matrixDef_7 lam)) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    HasSum (fun j => aux_decl_765 p i y j * (lam (aux_sym_205 U j) : ℝ))
      (-(lam (aux_sym_317 (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • aux_sym_317 (AuxNs2332 U) 0) : ℝ)) := by
  obtain ⟨s, h1, h2⟩ := aux_sym_282 hG hi hy hU
  simp only [complex_sum_eq_of_linear_map_lem_2 aux_sym_6910] at h1 h2
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  rw [← Complex.hasSum_ofReal]
  have h := HasSum.even_add_odd (f := fun j => ((aux_decl_765 p i y j * (lam (aux_sym_205 U j) : ℝ) : ℝ) : ℂ))
    (by simpa only [aux_eq_lem_9267, aux_eq_lem_319, Complex.ofReal_mul] using h1)
    (by simpa only [aux_eq_lem_8097, aux_eq_lem_1944, Complex.ofReal_mul] using h2)
  convert h using 1
  simp [aux_sym_4203, aux_sym_9191]
  ring

theorem finset_sum_eq_lem_15 {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem aux_lem_32523 (hL : matrixZmodPrimeDef_12) (hT : finsetSumDef_134) [FiniteDimensional ℚ (matrixZmodDef_30 p)]
    (h_step_35907 : ∀ lam : (ℕ × matrixZmodDef_42 p →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p, lam P = 0) →
      ∃ G, AuxNs3277 G (matrixDef_7 lam)) {i y : ℕ} (hi : i ≤ 4) (hy : 1 ≤ y) :
    ∃ (M : ℕ) (a b : ℕ → ℚ), p ^ 2 ≤ M ∧ a 0 = 1 ∧ b 0 = y / p ^ (4 - i) ∧ (∀ m, M < m → a m = 0 ∧ b m = 0) ∧
      (∀ m, 0 < m → m ≤ M → (aux_sym_4203 y m / 2 ≤ a m ∧ a m ≤ 2 * aux_sym_4203 y m) ∧
        aux_sym_9191 p i y m / 2 ≤ b m ∧ b m ≤ 2 * aux_sym_9191 p i y m) ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, AuxNs6511 F ∧ AuxNs2393 F P ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det →
          P (m, X) = (if X ∈ U then a m else 0) + if AuxNs2332 U X then b m else 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  let I := {U : Sub p // finrank (ZMod p) U = i}
  have : Fintype I := Fintype.ofFinite _
  let mk := (matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p).mkQ
  have hpos : ∀ j, 0 < aux_decl_765 p i y j := fun j => by
    unfold aux_decl_765 aux_sym_4203 aux_sym_9191
    split_ifs <;> positivity
  obtain ⟨m₀, hm₀, ⟨M, hM⟩, w, hw, hrel⟩ := hT (I → matrixZmodDef_30 p)
    (fun U => mk (aux_sym_317 (· ∈ U.1) 0 + (y / p ^ (4 - i) : ℚ) • aux_sym_317 (AuxNs2332 U.1) 0)) (fun j U => mk (aux_sym_205 U.1 j))
    (aux_decl_765 p i y) hpos (fun f => by
      have e : ∀ v : I → matrixZmodDef_30 p, (f v : ℝ) = ∑ U, (f (Pi.single U (v U)) : ℝ) := fun v => by
        conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
        push_cast; rfl
      rw [e, ← Finset.sum_neg_distrib]
      conv => enter [1, j]; rw [e, Finset.mul_sum]
      refine hasSum_sum fun U _ => ?_
      have aux_sym_6910 : ∀ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p,
          (f ∘ₗ LinearMap.single ℚ (fun _ : I => matrixZmodDef_30 p) U ∘ₗ mk) P = 0 := fun P hP => by
        have : mk P = 0 := (Submodule.Quotient.mk_eq_zero _).2 hP
        simp [this]
      obtain ⟨G, hG⟩ := h_step_35907 _ aux_sym_6910
      exact mem_of_finrank_linear_map_lem aux_sym_6910 hG hi hy U.2) (2 * p ^ 2) 2 (by norm_num)
  refine ⟨M, fun m => if m = 0 then 1 else if m ≤ M then w (2 * (m - 1)) else 0,
    fun m => if m = 0 then y / p ^ (4 - i) else if m ≤ M then w (2 * (m - 1) + 1) else 0, ?_, by simp, by simp,
    fun m hm => ?_, fun m hm hmM => ?_, fun U hU => ?_⟩
  · generalize p ^ 2 = x at hm₀ ⊢
    omega
  · have h1 : m ≠ 0 := by omega
    have h2 : ¬ m ≤ M := by omega
    simp [h1, h2]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := hw (2 * k) (by omega)
    have h2 := hw (2 * k + 1) (by omega)
    have h3 := hpos (2 * k)
    have h4 := hpos (2 * k + 1)
    rw [aux_eq_lem_319] at h1 h3
    rw [aux_eq_lem_1944] at h2 h4
    simp only [Nat.succ_ne_zero, hmM, ite_true, ite_false, Nat.add_sub_cancel]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · set P : ℕ × matrixZmodDef_42 p →₀ ℚ := aux_sym_317 (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • aux_sym_317 (AuxNs2332 U) 0 +
      ∑ k ∈ Finset.range M, (w (2 * k) • aux_sym_317 (· ∈ U) (k + 1) + w (2 * k + 1) • aux_sym_317 (AuxNs2332 U) (k + 1)) with hP
    have hmem : P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p := by
      have h := congrFun hrel ⟨U, hU⟩
      rw [hM, finset_sum_eq_lem_15] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, aux_eq_lem_9267, aux_eq_lem_8097, Pi.zero_apply] at h
      rw [← Submodule.Quotient.mk_eq_zero]
      change mk P = 0
      rw [← h, hP, map_add mk _ (Finset.sum _ _), map_sum]
      simp only [map_add, map_smul]
    have aux_sym_6395 : ∀ X : matrixZmodDef_42 p, (-X).det = X.det := fun X => by simp [Matrix.det_neg]
    obtain ⟨F, hF, h_step_10666⟩ := exists_of_matrix_det_lem_3 hL (P := P) (fun m X => by
        simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, aux_lem_20703, aux_sym_6395,
          aux_iff_lem_1063, neg_mem_iff])
      (fun m X aux_sym_8036 => by
        by_contra hc
        apply aux_sym_8036
        simp [hP, aux_lem_20703, hc]) hmem
    refine ⟨F, P, hF, h_step_10666, fun m X hX => ?_⟩
    simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, aux_lem_20703, hX, and_true,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases m with _ | k
    · simp
    · by_cases h1 : X ∈ U <;> by_cases h2 : AuxNs2332 U X <;> by_cases h3 : k < M <;>
        simp [h1, h2, h3, Finset.sum_add_distrib]

end
end AuxNs3512.aux_sym_10280
