import Proofs.CombinatoricsGraph.LevelSevenCombinatoricsGraphEq
import Proofs.CombinatoricsGraph.LevelSevenIdealSumIdeal

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem combinatorics_graph_le_lem_2162 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : IsPolynomialRingsIffPred48 (v (u n)) = IsPolynomialRingsIffPred48 (norm_le_lem v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → 0 ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ -1 ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g))
    (f : ∀ i, nat_deg_exists_lem v u i = 0 ∨ 7 ≤ nat_deg_exists_lem v u i) (n0 : linearRecurrenceDef D u i j n ≠ 0) :
    nat_deg_exists_lem v u i + nat_deg_exists_lem v u j - 7 ≤ IsPolynomialRingsIffPred48 (v (linearRecurrenceDef D u i j n)) := by
  have artin_galois_eq_lem_252 : artinGaloisDef_26 D (u i / u j) ≠ 0 := fun z => n0 (by simp [linearRecurrenceDef, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => artin_galois_eq_lem_252 (by simp [artinGaloisDef_26, z])
  have abelianHeightsDef_526 := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → IsPolynomialRingsIffPred48 (v (a * b)) = IsPolynomialRingsIffPred48 (v a) + IsPolynomialRingsIffPred48 (v b) := fun a b ha hb => by
    rw [map_mul, artin_galois_ne_zero_lem_252 (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → IsPolynomialRingsIffPred48 (v (a ^ k)) = k * IsPolynomialRingsIffPred48 (v a) := fun a k ha => by
    rw [map_pow, abs_ne_zero_lem_230 (by simpa)]
  have a1 := M _ _ abelianHeightsDef_526 (hu j)
  have a2 := M _ _ artin_galois_eq_lem_252 abelianHeightsDef_526
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show artinGaloisDef_26 D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ abelianHeightsDef_526] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, norm_eventually_lem_12] at a3
  have := h1 _ d0; have artin_galois_mem_lem_526 := f i; have fj := f j
  unfold nat_deg_exists_lem at artin_galois_mem_lem_526 fj ⊢
  rw [linearRecurrenceDef, M _ _ (by simp [hu]) (by simp [hu, artin_galois_eq_lem_252]), M _ _ (hu i) (by simp [hu, artin_galois_eq_lem_252]), M _ _ (hu j) (by simp [artin_galois_eq_lem_252]),
    P _ _ (inv_ne_zero (hu n)), P _ _ artin_galois_eq_lem_252]
  push_cast; omega

theorem combinatorics_graph_exists_lem_208 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (f : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F}
    (hB : ArtinGaloisStruct12 u ⊆ B) (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (sub : ∀ δ q, sum_eq_lem_2612 D δ u ⊆ combinatoricsGraphDef_446 D δ q u)
    (e : Σ x, (C.S x).Dir) : (∃ e', C.Edge e e') ∨ ((∀ i, nat_deg_exists_lem ((C.S e.1).w e.2) u i = 0 ∨ 7 ≤ nat_deg_exists_lem ((C.S e.1).w e.2) u i) ∧
      ∀ i j n, (C.S e.1).w e.2 (u n) = norm_le_lem ((C.S e.1).w e.2) u → linearRecurrenceDef D u i j n ≠ 0 →
        0 ≤ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (linearRecurrenceDef D u i j n)) ∧
        nat_deg_exists_lem ((C.S e.1).w e.2) u i + nat_deg_exists_lem ((C.S e.1).w e.2) u j - 7 ≤ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (linearRecurrenceDef D u i j n))) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (h | ⟨v, coreArithmeticDef_584, matrixDef_726, h1, -, h3⟩)
  · have o : ∀ i, nat_deg_exists_lem ((C.S e.1).w e.2) u i = 0 := fun i => by
      obtain ⟨n, hn⟩ := core_arithmetic_exists_lem_818 ((C.S e.1).w e.2) u
      rw [nat_deg_exists_lem, ← hn, combinatorics_graph_eq_zero_lem_278 h (hB (.inl ⟨i, rfl⟩)), combinatorics_graph_eq_zero_lem_278 h (hB (.inl ⟨n, rfl⟩))]; rfl
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨fun i => .inl (o i), fun i j n _ _ => ?_⟩
    have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
    have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
    have : artinGaloisDef_26 D (u i / u j) ∈ R := by
      rw [artinGaloisDef_26, div_eq_mul_inv (D _), inv_div]; exact R.mul_mem (h2 _ (q i j)).1 (q j i)
    have : 0 ≤ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (linearRecurrenceDef D u i j n)) :=
      (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem this 7))))).2.2.2
    rw [o, o]; omega
  · have o := card_eq_lem_2 hu fun g hg => h3 g (sub _ _ hg)
    refine ⟨fun i => o i ▸ f v coreArithmeticDef_584 matrixDef_726 i, fun i j n hn n0 => ?_⟩
    have := o n
    rw [nat_deg_exists_lem, nat_deg_exists_lem, hn] at this
    rw [o, o, (h3 _ (sub _ _ (artin_galois_mem_lem_70 (by norm_num) (core_arithmetic_mem_lem_864 _ hu i j n)))).1]
    exact ⟨core_arithmetic_le_lem_482 hu (by omega) h1 (f v coreArithmeticDef_584 matrixDef_726) n0, combinatorics_graph_le_lem_2162 hu (by omega) h1 (f v coreArithmeticDef_584 matrixDef_726) n0⟩

theorem combinatorics_graph_not_lem_60 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : CoreArithmeticNs212 2 K F D) {i : Fin 4}
    (h : ∀ d, S.w d (u i) = norm_le_lem (S.w d) u) : ¬ ConvexMeasureNs1152 u S := by
  rintro ⟨n, j, hn, mv⟩
  have le : ∀ d, matrixLinearDef_900 (S.w d (u n)) = matrixLinearDef_900 (S.w d (u i)) ∧ IsPolynomialRingsIffPred48 (S.w d (u i)) ≤ IsPolynomialRingsIffPred48 (S.w d (u n)) := fun d => by
    have := (artin_galois_le_of_val_lem (by simp [hu]) (by simp [hu])).1 (core_arithmetic_iff_lem_402.1 (h d) n)
    have e : S.polynomial_rings_lt_lem_158 (u n) = S.polynomial_rings_lt_lem_158 (u i) := le_antisymm (CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d (core_arithmetic_iff_lem_402.1 (h d) n)) (core_arithmetic_iff_lem_402.1 hn i)
    rw [S.size, S.size, e] at this ⊢
    exact this.resolve_left (lt_irrefl _)
  have z := combinatorics_graph_eq_zero_of_supp_sum_lem (S.fin (u n / u i)) (fun d => by rw [combinatorics_graph_eq_lem_4784 (hu n) (hu i)]; have := (le d).2; omega)
    (S.sum _).le
  obtain ⟨c, hc⟩ := S.regular (u j / u n) fun d => by
    have := z d
    rw [combinatorics_graph_eq_lem_4784 (hu n) (hu i)] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu])), combinatorics_graph_iff_lem_46 (by simp [hu]) (by simp [hu]) (le d).1 (by omega)]
    exact core_arithmetic_iff_lem_402.1 (h d) j
  exact mv c hc

theorem combinatorics_graph_iff_lem_174 [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : IsWittSubspaceIffPred4) {u : Fin 4 → F} (s : CoreArithmeticOneNs D u)
    (S : CoreArithmeticNs212 2 K F D) {q0 q I} (b : ∃ t, ArtinGaloisNs758 S t) (h0 : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 S.δ0 q0) (h : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d))
    (ty : Type' u S q I) (d : S.Dir) (k : Fin 4) :
    (IsIdealSumIdealFrequentlyPred D S.polynomial_rings_lt_lem_158 S.δ0 q0 u k ↔ k ∈ I) ∧ (IsIdealSumIdealFrequentlyPred D (S.w d) (S.δ d) (q d) u k ↔ k ∈ I) := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := combinatorics_graph_lt_lem_788 S
  have IsMatrixSumEqPred2 := hS K F D u s _ _ _ s0 S.matrix_linear_eq_lem_1908 h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have matrix_linear_le_lem_2338 : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have h_card_subset_hyp_2 : IsPolynomialRingsIffPred48 (PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u) = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.polynomial_rings_lt_lem_158 _ S.δ0 q0).1 fun _ _ => Iff.rfl
    rw [g1, S.prop_fld_810]
  have zmodDef_180 := combinatorics_graph_iff_lem_46 sd.1 IsMatrixSumEqPred2.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans h_card_subset_hyp_2.symm)
  obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 k
  have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ IsCombinatoricsGraphLtPred2 D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
  have t := ty.2 k d
  rw [matrixDef_726, dif_pos h'] at t
  obtain ⟨linear_recurrence_eq_lem_486, core_arithmetic_le_lem_4728⟩ := h'.choose_spec
  generalize h'.choose.1 = ρ at t linear_recurrence_eq_lem_486 core_arithmetic_le_lem_4728
  generalize h'.choose.2 = G at t core_arithmetic_le_lem_4728
  have mv : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → (σ⁻¹ * ρ) 0 = 0 ∧ IsCombinatoricsGraphLtPred2 D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ ⇑(σ⁻¹ * ρ)) G ∧
      ∀ w, nu_2 w (u ∘ σ) G = nu_2 w (u ∘ ρ) G := fun σ c =>
    ⟨by simp [linear_recurrence_eq_lem_486, ← c], by convert core_arithmetic_le_lem_4728 using 1; ext; simp, fun w => by rw [prod_eq_lem_546, prod_eq_lem_546, c, linear_recurrence_eq_lem_486]⟩
  have statement_type_bridge : ∀ (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) E X, nu_2 w (u ∘ σ) (E - G) < X →
      (nu_2 w (u ∘ σ) E = X ↔ nu_2 w (u ∘ σ) G = X) := fun w σ E X lt => by
    simp only [prod_eq_lem_546] at lt ⊢
    constructor <;> intro c
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (x := E) (y := G) (by rw [Valuation.map_sub_swap]; exact combinatorics_graph_lt_lem_76 lt)]
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (combinatorics_graph_lt_lem_76 lt)]
  have id : nu_2 (S.w d) (u ∘ ρ) G = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ↔ k ∈ I :=
    ⟨fun c => by by_contra n; obtain ⟨Y, -, core_arithmetic_le_lem_1694, y2⟩ := t.2 n; exact (core_arithmetic_le_lem_1694.trans_lt y2).ne c, t.1⟩
  have i0 : nu_2 S.polynomial_rings_lt_lem_158 (u ∘ ρ) G = PolynomialRingsNs1248 D S.polynomial_rings_lt_lem_158 S.δ0 u ↔ k ∈ I := by
    unfold nu_2 at t ⊢
    rw [← map_pow] at t ⊢
    generalize (_ : F) ^ 7 = G at t ⊢
    refine ⟨fun c => ?_, fun c => ?_⟩
    · by_contra n
      obtain ⟨Y, h_card_subset_hyp, core_arithmetic_le_lem_1694, y2⟩ := t.2 n
      have matrixLinearDef_936 : G ≠ 0 := fun z => IsMatrixSumEqPred2.1 (by simp [← c, z])
      have IsPolynomialRingsExistsPred146 : Y ≠ 0 := fun z => matrixLinearDef_936 (by simpa [z] using core_arithmetic_le_lem_1694)
      rw [artin_galois_le_of_val_lem (by simpa) IsPolynomialRingsExistsPred146, S.size, c] at core_arithmetic_le_lem_1694
      rw [combinatorics_graph_iff_lem_280 IsPolynomialRingsExistsPred146 IsMatrixSumEqPred2.1, h_card_subset_hyp_2, h_card_subset_hyp] at y2
      rcases core_arithmetic_le_lem_1694 with core_arithmetic_le_lem_1694 | core_arithmetic_le_lem_1694 <;> rcases y2 with y2 | y2 <;> first | linarith [core_arithmetic_le_lem_1694.1] | linarith | exact y2.2.false
    · have matrixLinearDef_936 : G ≠ 0 := fun z => IsMatrixSumEqPred2.1 (by simp [← t.1 c, z])
      exact combinatorics_graph_iff_lem_46 (by simpa) IsMatrixSumEqPred2.1 (by rw [← t.1 c, S.size]) (by rw [h_card_subset_hyp_2, S.prop_fld_810])
  have a0 := fun σ c E h_step_hyp_43428 => statement_type_bridge S.polynomial_rings_lt_lem_158 σ E _ ((hA K F D _ (s.combinatoricsGraphDef_24 σ) S _ _ b h0 h d _ E G (mv σ c).1 h_step_hyp_43428
    (mv σ c).2.1).trans_lt (by rw [IsMatrixSumEqPred2.2.1]; exact matrix_linear_le_lem_2338 s0 IsMatrixSumEqPred2.1))
  refine ⟨⟨fun ⟨σ, E, c, h_step_hyp_43428, r⟩ => i0.1 ((mv σ c).2.2 _ ▸ (a0 σ c E h_step_hyp_43428).1 r), fun c => ?_⟩,
    ⟨fun ⟨σ, E, c, h_step_hyp_43428, r⟩ => id.1 ?_, fun c => ⟨ρ, G, linear_recurrence_eq_lem_486, core_arithmetic_le_lem_4728, zmodDef_180 ▸ id.2 c⟩⟩⟩
  · obtain ⟨σ, E, c0, h_step_hyp_43428⟩ := (hN K F D u s _ _ _ s0 S.matrix_linear_eq_lem_1908 h0).1 k
    exact ⟨σ, E, c0, h_step_hyp_43428, (a0 σ c0 E h_step_hyp_43428).2 (((mv σ c0).2.2 _).trans (i0.2 c))⟩
  · rw [← zmodDef_180, ← (mv σ c).2.2]
    exact (statement_type_bridge _ σ E _ ((((hN K F D _ (s.combinatoricsGraphDef_24 σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E h_step_hyp_43428).2 _ G (mv σ c).1
      (mv σ c).2.1).trans_lt (by rw [sd.2.1]; exact matrix_linear_le_lem_2338 (s2 d) sd.1))).1 r

theorem combinatorics_graph_iff_lem_116 {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (τ : Equiv.Perm (Fin 4))
    (h : PolynomialRingsNs1248 D w δ (u ∘ τ) = PolynomialRingsNs1248 D w δ u) (k : Fin 4) : IsIdealSumIdealFrequentlyPred D w δ q (u ∘ τ) k ↔ IsIdealSumIdealFrequentlyPred D w δ q u (τ k) := by
  refine ⟨fun ⟨σ, E, c, i, r⟩ => ⟨τ * σ, E, by simp [c], i, h ▸ r⟩, fun ⟨σ, E, c, i, r⟩ => ?_⟩
  have e : (u ∘ τ) ∘ ⇑(τ⁻¹ * σ) = u ∘ σ := by ext; simp
  exact ⟨τ⁻¹ * σ, E, by simp [c], e ▸ i, by rw [e, h]; exact r⟩

theorem combinatorics_graph_eq_lem_1326 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by unfold pp; rw [combinatorics_graph_eq_lem_5604]; rfl
theorem core_arithmetic_eq_lem_16528 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u :=
  le_antisymm (Finset.sup_le fun c _ => (combinatorics_graph_eq_lem_1326 w u σ _ _).trans_le (core_arithmetic_le_lem_5818 w u _ _)) <| Finset.sup_le fun c _ => by
    simpa [combinatorics_graph_eq_lem_1326] using core_arithmetic_le_lem_5818 (D := D) w (u ∘ σ) (σ.symm c.1) (σ.symm c.2)
theorem core_arithmetic_eq_zero_lem_898 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : artinGaloisDef_26 D (a / b) = D a / a - D b / b := by
  rw [artinGaloisDef_26, D.leibniz_div]; simp only [smul_eq_mul]; field_simp
theorem core_arithmetic_eq_lem_15674 (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [core_arithmetic_eq_zero_lem_898 (hu i) (hu j), core_arithmetic_eq_zero_lem_898 (hu j) (hu i), map_mul, map_mul w (u j * u i), mul_comm (u j), map_pow, map_pow,
    Valuation.map_sub_swap]

end Arithmetic2.LevelSeven
