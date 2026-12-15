module
public import Proofs.MatrixLinear.WittSubspaceNs1048MatrixLinearLe
public import Proofs.MatrixLinear.WittSubspaceNs1048ArtinGaloisNePart2
public import Proofs.PolynomialRings.WittSubspaceNs1048CoreArithmetic16Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open MvPolynomial WittSubspaceNs1048
open scoped NNReal

def IsAbelianHeightsLePred24 (m r₀ B l s κ : ℕ) (val_fld_1590 TensorLiouvilleStruct34 : ℝ≥0) (t : ℝ) : PolynomialRingsPointsNs where
  n := m + 1
  r₀ := r₀
  B := B
  θ := t / (20 * (m + 1))
  g e := t * ((e - 1) * l - (s + 2) * e)
  val_fld_1590 := val_fld_1590
  TensorLiouvilleStruct34 := TensorLiouvilleStruct34
  γ₁ := t * ((val_fld_1590 + TensorLiouvilleStruct34) * (l + s) + 1)
  g₂ := t * (2 * κ + 4 - 1 / 2)
  γ₂ := t * (3 / 5 * (3 * κ + 5))
  absDef_232 := (t / (20 * (m + 1)) / 2) ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 (wittSubspaceDef_1006 (m + 1)))

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {N : ℝ}

theorem polynomial_rings_eq_zero_of_zmod_lem {x y : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 (ZMod (p ^ (m + 1)))))}
    (h : x.eval (submoduleAbsDef_8 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) N) ≤ y.eval (submoduleAbsDef_8 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) N)) : finrankDef_10 p (m + 1) N x y = 0 := by
  rw [finrankDef_10, submodule_eq_zero_lem_32 h, zero_div]

theorem matrix_linear_le_lem {K : Type} [Field K] [CharP K p] {d B : ℕ} {Ξ : (Fin d → ℤ) → ArtinGaloisNs1088 ℤ} {T : Finset (Fin 7)} {θ θ' : ℝ}
    {y : ArtinGaloisNs1088 (ZMod (p ^ (m + 1)))} {z : Fin d → ℤ} (hy : ∀ l, y l = (Ξ z l : ZMod (p ^ (m + 1))))
    (h : ∀ Q ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_1006 (m + 1)) K 1 N, (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      Q ∈ submoduleDef_36 _ K (wittDef_82 p K (Ξ ω)) (wittSubspaceDef_564 T) (θ * N)) → Q ∈ submoduleDef_36 _ K (wittDef_82 p K (Ξ z)) (wittSubspaceDef_564 T) (θ' * N)) :
    (ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t y T θ')).eval (submoduleAbsDef_8 p K (m + 1) N) ≤
      (up _ (ArtinGaloisJoinNs.coreArithmeticDef_30 (.atom (.t (Ξ 0) T θ)) ((measurableDef_6 d B).map fun ω => .atom (.t (Ξ ω) T θ)))).eval
        (submoduleAbsDef_8 p K (m + 1) N) := by
  rw [mvpoly_poly_deriv_exists_lem_48, submodule_iff_lem_162]
  intro Q hQ
  have hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleDef_36 _ K (wittDef_82 p K (Ξ ω)) (wittSubspaceDef_564 T) (θ * N) ⊓ submoduleDef_258 p _ K N := by
    intro ω hb
    have := (matrix_linear_iff_of_submodule_lem_10.1 hQ).2 _ (List.mem_map.2 ⟨ω, matrix_linear_mem_lem_316 hb, rfl⟩)
    rwa [ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, zmodSubmoduleAbsDef, submodule_eq_lem_38] at this
  have hO := (hω 0 fun _ => ⟨le_rfl, Int.natCast_nonneg B⟩).2
  rw [ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, submoduleAbsDef_8, submodule_eq_lem_38, matrix_linear_eq_of_zmod_lem_178 fun l _ => hy l]
  exact ⟨h Q (matrix_linear_le_lem_688 hO) fun ω hb => (hω ω hb).1, hO⟩

theorem polynomial_rings_dvd_of_zmod_lem {z : ℤ} (h : IsUnit (z : ZMod (p ^ (m + 1)))) : ¬ (p : ℤ) ∣ z := by
  intro hz
  have h1 := h.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p))
  rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 hz] at h1
  exact not_isUnit_zero h1

theorem polynomial_rings_le_lem_178 {l κ δ T₁ : ℕ} {T : ℝ} (val_fld_5822 : 1 ≤ T₁) (hδ : δ ≤ κ) (hT : T₁ * (l + 1) + 20 ≤ T) :
    20 ≤ T ∧ ∃ k G G' : ℕ, (k : ℝ) * T₁ ≤ T ∧ (T - k * T₁) * l ≤ T ∧ δ * k ≤ G' ∧ δ * k + G ≤ 2 * G' ∧
      (2 * κ + 4) * T ≤ G ∧ 2 * (G' : ℝ) ≤ (3 * κ + 4) * T + 3 := by
  have h1 : (1 : ℝ) ≤ T₁ := by exact_mod_cast val_fld_5822
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h_step_hyp_25952 : (δ : ℝ) ≤ κ := by exact_mod_cast hδ
  have h_le_hyp_12366 : 20 ≤ T := by nlinarith
  have hq : 0 ≤ T / T₁ := div_nonneg (by linarith) (by linarith)
  set k := ⌊T / T₁⌋₊
  set G := ⌈(2 * κ + 4) * T⌉₊
  have schemes_curves_mem_lem_272 : (k : ℝ) * T₁ ≤ T := (le_div_iff₀ (by linarith)).1 (Nat.floor_le hq)
  have core_arithmetic_eq_lem_1694 : T < (k + 1) * T₁ := (div_lt_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_mem_hyp_2636 : (k : ℝ) ≤ T := by nlinarith
  have val_fld_2938 : (2 * κ + 4) * T ≤ G := Nat.le_ceil _
  have val_fld_4718 : (G : ℝ) < (2 * κ + 4) * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdk : (δ : ℝ) * k ≤ κ * T := mul_le_mul h_step_hyp_25952 h_mem_hyp_2636 core_arithmetic_exists_lem_758 (Nat.cast_nonneg κ)
  have h_le_hyp_9746 : δ * k ≤ G := by
    have : ((δ * k : ℕ) : ℝ) ≤ G := by push_cast; nlinarith
    exact_mod_cast this
  refine ⟨h_le_hyp_12366, k, G, (δ * k + G + 1) / 2, schemes_curves_mem_lem_272, ?_, by omega, by omega, val_fld_2938, ?_⟩
  · have : (T - k * T₁) * l ≤ T₁ * l := mul_le_mul_of_nonneg_right (by linarith) hl
    nlinarith
  · have h2 : 2 * ((δ * k + G + 1) / 2) ≤ δ * k + G + 1 := Nat.mul_div_le _ _
    have h3 : ((2 * ((δ * k + G + 1) / 2) : ℕ) : ℝ) ≤ ((δ * k + G + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    nlinarith

theorem polynomial_rings_prop_of_mvpoly_poly_lem_728 {r₀ B₀ l s κ : ℕ} {val_fld_1590 TensorLiouvilleStruct34 : ℝ≥0} {t : ℝ} (ha : val_fld_1590 ≤ 3 / 5) (hb : TensorLiouvilleStruct34 ≤ 3 / 5) (ht : 0 < t)
    (hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = 1)
    (hN : (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20 ≤ t * N) (hN' : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 (wittSubspaceDef_1006 (m + 1))) : ℝ) ≤ N)
    {h : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)} {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (hc : IsPolynomialRingsExistsPred102 p _ _ h ∈ IsSubmoduleAbsIffPred14 p (MatrixLinearNs370.AlgClosureLoc6 p) m (r₀ ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (x y : ZMod (p ^ (m + 1))) (hy : IsUnit y) (hxy : IsUnit (x + y)) :
    (IsAbelianHeightsLePred24 m r₀ B₀ l (s + 1) κ val_fld_1590 TensorLiouvilleStruct34 t).absDef_232 ≤ finrankDef_10 p (m + 1) N
      (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ (IsAbelianHeightsLePred24 m r₀ B₀ l (s + 1) κ val_fld_1590 TensorLiouvilleStruct34 t).θ))
      (up _ (IsAbelianHeightsLePred24 m r₀ B₀ l (s + 1) κ val_fld_1590 TensorLiouvilleStruct34 t).k₂) := by
  set c := IsAbelianHeightsLePred24 m r₀ B₀ l (s + 1) κ val_fld_1590 TensorLiouvilleStruct34 t
  obtain ⟨hu, k, G, G', schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62, hG, hG'⟩ :=
    polynomial_rings_le_lem_178 (T₁ := 8 * (m + 1) ^ 2) (Nat.one_le_iff_ne_zero.2 (by positivity)) hδ hN
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have val_fld_4070 : 0 < N := by nlinarith
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have hw : 0 < c.θ * N := mul_pos hθ val_fld_4070
  have h_le_hyp_7372 : 20 * ((m + 1) * (c.θ * N)) = t * N := by
    show 20 * ((m + 1) * (t / (20 * (m + 1)) * N)) = t * N
    field_simp
  have hw1 : c.θ * N ≤ (m + 1) * (c.θ * N) := by nlinarith
  have hKN : t * N * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = N := by
    rw [mul_comm t N, mul_assoc, hK, mul_one]
  have h_eq_hyp_9468 : IsPolynomialRingsExistsPred102 p _ _ (h ^ k) ∈ IsSubmoduleAbsIffPred14 p (MatrixLinearNs370.AlgClosureLoc6 p) m (r₀ ^ 2) l (t * N) (s + 1) (δ * k : ℕ) := by
    have := submodule_abs_le_lem_26 hc k
    rw [← map_pow] at this
    refine witt_subspace_le_lem_1190 (witt_subspace_le_lem_122 hl (Nat.cast_nonneg s) (by positivity) schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694) (le_of_eq (by push_cast; ring)) this
  have key : ∀ Q ∈ IsSubmoduleAbsLtPred2 p (wittSubspaceDef_1006 (m + 1)) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (c.θ * N),
      coreArithmeticDef_2528 p _ m G' * Q ∈ matrix_linear_prop_lem_1924 p _ _ N (c.k₂.eval (zmodSubmoduleAbsDef p (MatrixLinearNs370.AlgClosureLoc6 p) m N)) := fun Q hQ =>
    matrix_linear_prop_of_mvpoly_poly_lem_520 c (pow_ne_zero k h0) (hh.pow k) core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 h_eq_hyp_9468 hw.le ha hb (by positivity)
      (fun e he _ => by
        have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) ≤ e := by exact_mod_cast he
        have h2 : (m + 1) * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := le_mul_of_one_le_left (by positivity) matrix_linear_eq_zero_lem_1192
        have h3 : e * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := mul_le_mul_of_nonneg_left hw1 (by positivity)
        show (t * ((e - 1) * l - ((s + 1 : ℕ) + 2) * e) + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤ _
        push_cast
        nlinarith)
      (by
        show (val_fld_1590 + TensorLiouvilleStruct34 : ℝ) * (t * N * (l + (s + 1))) + 4 * (c.θ * N) < t * ((val_fld_1590 + TensorLiouvilleStruct34) * (l + (s + 1 : ℕ)) + 1) * N
        push_cast
        nlinarith)
      (by
        simp only [show c.r₀ = r₀ from rfl]
        push_cast at hKN ⊢
        nlinarith)
      (by
        show (t * (2 * κ + 4 - 1 / 2) + 2 * c.θ) * N + 3 * (c.θ * N) < G
        nlinarith)
      (by
        show 3 / 5 * (2 * (G' : ℝ)) + c.θ * N ≤ t * (3 / 5 * (3 * κ + 5)) * N
        nlinarith) hQ
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hF : ev _ _ (submodulePrimeAbsDef p (MatrixLinearNs370.AlgClosureLoc6 p) ![x, y, x, y, 0, 0, 0]) (coreArithmeticDef_2528 p _ m G') ≠ 0 :=
    matrix_linear_ne_zero_lem_286 G' (polynomial_rings_dvd_of_zmod_lem (m := m) (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.cons_val_one,
                                                     Matrix.head_cons, Matrix.cons_val_zero] using hy)) (polynomial_rings_dvd_of_zmod_lem (m := m) (by simpa only [Int.cast_add, Int.cast_natCast,
                                                                         ZMod.natCast_zmod_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hxy))
  have hpos : (0 : ℝ) < Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p (wittSubspaceDef_1006 (m + 1)) (MatrixLinearNs370.AlgClosureLoc6 p) N) := by
    have hfin : {a : CombinatoricsGraphNs4 (wittSubspaceDef_1006 (m + 1)) | deg_ne_lem p 1 a < N}.Finite :=
      (abs_le_lem_1396 (p := p) (dep := wittSubspaceDef_1006 (m + 1)) N).subset fun a (h : deg_ne_lem p 1 a < N) => le_of_lt h
    have h0 : (0 : CombinatoricsGraphNs4 (wittSubspaceDef_1006 (m + 1))) ∈ {a : CombinatoricsGraphNs4 (wittSubspaceDef_1006 (m + 1)) | deg_ne_lem p 1 a < N} := by
      show Finsupp.weight _ 0 < N
      rw [map_zero]
      exact val_fld_4070
    rw [Subspace.dual_finrank_eq, finrank_ncard_abs_lt_lem]
    exact Nat.cast_pos.2 ((Set.ncard_pos hfin).2 ⟨0, h0⟩)
  have hr := finrank_le_of_submodule_lem_16 hF key
  rw [finrankDef_10, mvpoly_poly_deriv_exists_lem_48, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, le_div_iff₀ hpos]
  exact (finrank_card_le_lem_20 hθ val_fld_4070 hN').trans hr

theorem mvpoly_poly_exists_of_ideal_prime_lem : IsCoreArithmeticExistsPred74 finrankDef_10 := by
  obtain ⟨s₀, hs₀⟩ := artin_galois_ne_zero_lem_574
  refine ⟨2 * s₀ + 3, fun r₀ L val_fld_1590 TensorLiouvilleStruct34 _ ha _ hb => ?_⟩
  have ha' : (val_fld_1590 : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (TensorLiouvilleStruct34 : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hs : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  obtain ⟨m, κ, h_eq_hyp_6184⟩ := hs₀ ⌈L⌉₊
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set l := ⌈L⌉₊
  have hden : (0 : ℝ) < 2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6 := by positivity
  set t : ℝ := 1 / (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6)
  have ht : 0 < t := one_div_pos.2 hden
  have hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6) = 1 := one_div_mul_cancel hden.ne'
  set M := ⌈20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t⌉₊
  obtain ⟨B₁, hB₁⟩ := sum_eq_lem_274 3 (m + 1) M
  obtain ⟨B₂, hB₂⟩ := sum_eq_lem_274 2 (m + 1) M
  set c := IsAbelianHeightsLePred24 m r₀ (max B₁ B₂) l (s₀ + 1) κ val_fld_1590 TensorLiouvilleStruct34 t
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have h_step_hyp_11902 : ((r₀ ^ 2 + 1 : ℕ) : ℝ) ≤ M * c.θ := by
    push_cast
    have hM : 20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t ≤ (M : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ ht] at hM
    show _ ≤ (M : ℝ) * (t / (20 * (m + 1)))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast at hM
    linarith
  set artinGaloisDef_1172 : ℝ := (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20
  refine ⟨c, t, l, artinGaloisDef_1172 / t + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 (wittSubspaceDef_1006 (m + 1))), (max B₁ B₂ + r₀ ^ 2 + κ + 1 : ℕ),
    rfl, rfl, rfl, Nat.succ_pos m, ht, Nat.le_ceil L, hθ, by show 0 < (c.θ / 2) ^ _; positivity, fun e he _ => ?_,
    by show 0 ≤ t * _; positivity, ?_, by show 0 ≤ t * _; positivity, ?_, fun p _ N hp hN _ => ?_⟩
  · have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    show t * ((e - 1) * l - (2 * s₀ + 3) * e) ≤ t * ((e - 1) * l - ((s₀ + 1 : ℕ) + 2) * e)
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * ((val_fld_1590 + TensorLiouvilleStruct34) * (l + (s₀ + 1 : ℕ)) + 1) ≤ t * ((val_fld_1590 + TensorLiouvilleStruct34) * l + (2 * s₀ + 3))
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * (3 / 5 * (3 * κ + 5)) < t * (2 * κ + 4 - 1 / 2)
    exact mul_lt_mul_of_pos_left (by linarith) ht
  have hp' : max B₁ B₂ + r₀ ^ 2 + κ + 1 ≤ p := by exact_mod_cast hp
  have h_le_hyp_11880 : 0 < artinGaloisDef_1172 := by positivity
  have hN' : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 (wittSubspaceDef_1006 (m + 1))) : ℝ) ≤ N := by
    have := div_pos h_le_hyp_11880 ht
    linarith
  have val_fld_4070 : 0 < N := by
    have := div_pos h_le_hyp_11880 ht
    have := (Nat.cast_nonneg (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 (wittSubspaceDef_1006 (m + 1)))) : (0 : ℝ) ≤ _)
    linarith
  have h_step_hyp_47464 : artinGaloisDef_1172 ≤ t * N := by
    have : artinGaloisDef_1172 / t ≤ N := by linarith
    rw [div_le_iff₀ ht] at this
    linarith
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h_le_hyp_7372 : 0 < c.θ * N := mul_pos hθ val_fld_4070
  have zmodDef_48 : ∀ {d : ℕ} (z : Fin d → ZMod (p ^ (m + 1))), (fun i => (((z i).val : ℤ) : ZMod (p ^ (m + 1)))) = z :=
    fun z => funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun z z' T T' θ' hT hz _ => polynomial_rings_eq_zero_of_zmod_lem ?_, fun z z' T T' θ' hT hz _ => polynomial_rings_eq_zero_of_zmod_lem ?_,
    fun q hq z => polynomial_rings_eq_zero_of_zmod_lem ?_, fun v z => polynomial_rings_eq_zero_of_zmod_lem ?_, fun x y hy hxy => ?_⟩
  · exact matrix_linear_le_of_zmod_lem_8 hT hz
  · exact matrix_linear_le_of_zmod_lem_6 hT hz
  · have he : q.2 ≤ r₀ ^ 2 := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2).2
    rw [PolynomialRingsPointsNs.a]
    refine matrix_linear_le_lem (Ξ := sig q.1 q.2) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => sig q.1 q.2 w l) (zmodDef_48 z)).symm.trans (matrix_linear_eq_lem_3688 _ _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 3 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₁) → Q ∈ submoduleDef_36 _ _
        (wittDef_82 p _ fun l => eval ω (sig q.1 q.2 X l)) (wittSubspaceDef_564 mvpoly_poly_eq_lem) (4 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [mvpoly_poly_eq_lem_2256, show 4 * c.θ * N + c.θ * N = 5 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_left B₁ B₂)⟩
    have := hB₁ p (by omega) _ (Fin 7) (wittSubspaceDef_1006 (m + 1)) (fun l => sig q.1 q.2 X l) (r₀ ^ 2 + 1) mvpoly_poly_eq_lem N (c.θ * N)
      (4 * c.θ * N) Q (witt_subspace_le_lem_692 m) (fun l => (mvpoly_poly_tot_deg_le_lem_218 _ _ l).trans (by omega)) h_le_hyp_7372
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_step_hyp_11902 val_fld_4070.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [mvpoly_poly_eq_lem_2256] at this
  · rw [PolynomialRingsPointsNs.d]
    refine matrix_linear_le_lem (Ξ := coreArithmeticDef_2004 v) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => coreArithmeticDef_2004 v w l) (zmodDef_48 z)).symm.trans (matrix_linear_eq_lem_8766 _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 2 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₂) → Q ∈ submoduleDef_36 _ _
        (wittDef_82 p _ fun l => eval ω (coreArithmeticDef_2004 v X l)) (wittSubspaceDef_564 Finset.univ) (2 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [mvpoly_poly_eq_lem_42, show 2 * c.θ * N + c.θ * N = 3 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_right B₁ B₂)⟩
    have := hB₂ p (by omega) _ (Fin 7) (wittSubspaceDef_1006 (m + 1)) (fun l => coreArithmeticDef_2004 v X l) 1 Finset.univ N (c.θ * N)
      (2 * c.θ * N) Q (witt_subspace_le_lem_692 m) (mvpoly_poly_tot_deg_le_lem_254 v) h_le_hyp_7372
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((by simp : ((1 : ℕ) : ℝ) ≤ ((r₀ ^ 2 + 1 : ℕ) : ℝ)).trans h_step_hyp_11902) val_fld_4070.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [mvpoly_poly_eq_lem_42] at this
  · obtain ⟨h, δ, h0, hh, hδ, hc⟩ := h_eq_hyp_6184 p (MatrixLinearNs370.AlgClosureLoc6 p) (r₀ ^ 2) (by omega) (by omega)
    exact polynomial_rings_prop_of_mvpoly_poly_lem_728 ha hb ht hK h_step_hyp_47464 hN' h0 hh hδ hc x y hy hxy

end PlacedTensorLiouville.MatrixLinearNs1650
