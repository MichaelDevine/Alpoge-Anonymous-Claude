import Proofs.CoreArithmetic.LevelSevenArtinGaloisMem
import Proofs.CombinatoricsGraph.LevelSevenCombinatoricsGraphLt

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem combinatorics_graph_eq_lem_4784 {w : Valuation F Γ} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (w (a / b)) = IsPolynomialRingsIffPred48 (w a) - IsPolynomialRingsIffPred48 (w b) := by
  have := artin_galois_ne_zero_lem_252 (a := w (a / b)) (b := w b) (by simp [ha, hb]) (by simpa)
  rw [← map_mul, div_mul_cancel₀ _ hb] at this; omega

theorem combinatorics_graph_eq_lem_5604 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  obtain ⟨n, hn⟩ := core_arithmetic_exists_lem_818 w u
  rw [← hn, ← (core_arithmetic_iff_lem_402 (u := u ∘ σ) (i := σ.symm n)).2 fun j => by simpa using core_arithmetic_iff_lem_402.1 hn (σ j)]; simp

theorem combinatorics_graph_iff_lem_402 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) :
    polynomial_rings_eq_lem_2 D w (u ∘ σ) < tensor_liouville_eq_lem D w u ↔ ∃ k l, w (linearRecurrenceDef D u (σ 0) (σ 1) 0) < w (linearRecurrenceDef D u k l 0) ∧
      w (linearRecurrenceDef D u (σ 2) (σ 3) 0) < w (linearRecurrenceDef D u k l 0) := by
  obtain ⟨n, hn⟩ := core_arithmetic_exists_lem_818 w u
  have c0 : 0 < w ((u 0 / u n) ^ 2) := zero_lt_iff.2 (by simp [hu])
  have e : ∀ i j, pp D w u i j = w (linearRecurrenceDef D u i j 0) * w ((u 0 / u n) ^ 2) := fun i j => by
    rw [core_arithmetic_eq_lem_14130 hn, ← map_mul]; congr 1; unfold linearRecurrenceDef; field_simp [hu 0, hu n]
  have p : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := fun i j => by unfold pp; rw [combinatorics_graph_eq_lem_5604]; rfl
  unfold polynomial_rings_eq_lem_2 tensor_liouville_eq_lem
  rw [Finset.lt_sup_iff, p, p]
  simp only [max_lt_iff, e, mul_lt_mul_iff_left₀ c0, Finset.mem_univ, true_and, Prod.exists]

theorem combinatorics_graph_lt_lem_500 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (σ : Equiv.Perm (Fin 4))
    (h : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 u) : polynomial_rings_eq_lem_2 D (S.w d) (u ∘ σ) < tensor_liouville_eq_lem D (S.w d) u :=
  have ⟨k, l, a, b⟩ := (combinatorics_graph_iff_lem_402 hu _ σ).1 h
  (combinatorics_graph_iff_lem_402 hu _ σ).2 ⟨k, l, CoreArithmeticNs212.combinatorics_graph_lt_lem_84 S d a, CoreArithmeticNs212.combinatorics_graph_lt_lem_84 S d b⟩

theorem combinatorics_graph_iff_lem_222 {L : List F} {w w' : Valuation F Γ} (t : ∀ g ∈ IsPolynomialRingsLePred30 400 L, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F}
    (ha : a ∈ IsPolynomialRingsLePred30 200 L) (hb : b ∈ IsPolynomialRingsLePred30 200 L) : w a ≤ w b ↔ w' a ≤ w' b := by
  rcases eq_or_ne b 0 with rfl | matrix_linear_eq_lem_4104
  · simp
  have := t _ (core_arithmetic_mem_lem_270 (inv_ne_zero matrix_linear_eq_lem_4104) (core_arithmetic_mem_lem_838 hb) ha)
  rwa [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
    div_le_one₀ (zero_lt_iff.2 (by simpa))] at this

theorem combinatorics_graph_iff_lem_414 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w w' : Valuation F Γ} {δ : F → F}
    (t : ∀ g ∈ sum_eq_lem_2612 D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) (σ : Equiv.Perm (Fin 4)) :
    polynomial_rings_eq_lem_2 D w (u ∘ σ) < tensor_liouville_eq_lem D w u ↔ polynomial_rings_eq_lem_2 D w' (u ∘ σ) < tensor_liouville_eq_lem D w' u := by
  have m := fun i j => artin_galois_mem_lem_70 (M := 200) (by norm_num) (core_arithmetic_mem_lem_864 (D := D) δ hu i j 0)
  simp only [combinatorics_graph_iff_lem_402 hu, ← not_le, combinatorics_graph_iff_lem_222 t (m _ _) (m _ _)]

theorem combinatorics_graph_le_lem_2460 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E E' : F) :
    nu_2 w (u ∘ σ) E ≤ max (nu_2 w (u ∘ σ) (E - E')) (nu_2 w (u ∘ σ) E') := by
  have := w.map_add (E - E') E'
  rw [sub_add_cancel] at this
  simp only [prod_eq_lem_546]
  rcases le_max_iff.1 this with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem combinatorics_graph_lt_lem_788 [CharZero K] (S : CoreArithmeticNs212 2 K F D) : S.polynomial_rings_lt_lem_158 2 < 1 ∧ ∀ d, S.w d 2 < 1 :=
  have s0 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  ⟨s0, fun d => by simpa using CoreArithmeticNs212.combinatorics_graph_lt_lem_84 S d (g := 2) (h := 1) (by simpa using s0)⟩

theorem matrix_linear_eq_lem_5254 [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : IsWittSubspaceIffPred4) {u : Fin 4 → F} (s : CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {q0 q}
    (b : ∃ t, ArtinGaloisNs758 S t) (h0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (h : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)) (ty : Type' u S q ∅)
    (d : S.Dir) : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u ∧ AbelianHeightsNs112 D (S.w d) (S.δ d) (q d) u := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := combinatorics_graph_lt_lem_788 S
  have IsMatrixSumEqPred2 := hS K F D u s _ _ _ s0 S.matrix_linear_eq_lem_1908 h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have matrix_linear_le_lem_2338 : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have form : ∀ σ : Equiv.Perm (Fin 4), ∃ (τ : Equiv.Perm (Fin 4)) (E : F), τ 0 = 0 ∧
      IsCombinatoricsGraphLtPred2 D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ τ) E ∧ ∃ Y, IsPolynomialRingsIffPred48 Y = 0 ∧ nu_2 (S.w d) (u ∘ σ) E ≤ Y ∧
        Y < PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := fun σ => by
    obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧ IsCombinatoricsGraphLtPred2 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
    obtain ⟨Y, y⟩ := (ty.2 (σ 0) d).2 (Set.notMem_empty _)
    rw [matrixDef_726, dif_pos h', prod_eq_lem_546, h'.choose_spec.1, ← prod_eq_lem_546] at y
    exact ⟨σ⁻¹ * h'.choose.1, _, by simp [h'.choose_spec.1], by convert h'.choose_spec.2 using 1; ext; simp, Y, y⟩
  have zmodDef_180 : PolynomialRingsNs1248 D (S.w d) (S.δ d) u = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.polynomial_rings_lt_lem_158 _ S.δ0 q0).1 fun _ _ => Iff.rfl
    exact combinatorics_graph_iff_lem_46 sd.1 IsMatrixSumEqPred2.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans (by rw [g1, S.prop_fld_810]))
  constructor <;> intro σ E h_exp_le_hyp_114 <;> obtain ⟨τ, E', t0, i', Y, h_card_subset_hyp, core_arithmetic_le_lem_1694, y2⟩ := form σ <;>
    refine (combinatorics_graph_le_lem_2460 _ u σ E E').trans_lt (max_lt ?_ ?_)
  · exact (hA K F D _ (s.combinatoricsGraphDef_24 σ) S _ _ b h0 h d τ E E' t0 h_exp_le_hyp_114 i').trans_lt (by rw [IsMatrixSumEqPred2.2.1]; exact matrix_linear_le_lem_2338 s0 IsMatrixSumEqPred2.1)
  · refine lt_of_le_of_lt ?_ y2
    unfold nu_2 at core_arithmetic_le_lem_1694 ⊢
    rw [← map_pow] at core_arithmetic_le_lem_1694 ⊢
    generalize (_ : F) ^ 7 = G at core_arithmetic_le_lem_1694 ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have IsPolynomialRingsExistsPred146 : Y ≠ 0 := fun z => n (by simpa [z] using core_arithmetic_le_lem_1694)
    rw [artin_galois_le_of_val_lem (by simpa) IsPolynomialRingsExistsPred146] at core_arithmetic_le_lem_1694 ⊢
    rw [S.size] at core_arithmetic_le_lem_1694
    exact core_arithmetic_le_lem_1694.imp_right fun c => ⟨c.1, by rw [h_card_subset_hyp, S.prop_fld_810]⟩
  · exact (((hN K F D _ (s.combinatoricsGraphDef_24 σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E h_exp_le_hyp_114).2 τ E' t0 i').trans_lt
      (by rw [sd.2.1]; exact matrix_linear_le_lem_2338 (s2 d) sd.1)
  · exact core_arithmetic_le_lem_1694.trans_lt (zmodDef_180 ▸ y2)

theorem combinatorics_graph_eq_zero_lem_278 {S : CoreArithmeticNs212 2 K F D} {q : F → F} {B : Set F} {d : S.Dir} (h : IsCoreArithmeticExistsPred272 S q B d) {a : F} (ha : a ∈ B) :
    IsPolynomialRingsIffPred48 (S.w d a) = 0 := by
  obtain ⟨R, h1, h2⟩ := h
  rcases eq_or_ne a 0 with rfl | n
  · simp [IsPolynomialRingsIffPred48]
  have := combinatorics_graph_eq_lem_4784 (w := S.w d) one_ne_zero n
  rw [map_one, norm_eventually_lem_12, one_div] at this
  have := (h2 _ (h1 a ha).1).2.2.2; have := (h2 _ (h1 a ha).2).2.2.2
  omega

end Arithmetic2.LevelSeven
