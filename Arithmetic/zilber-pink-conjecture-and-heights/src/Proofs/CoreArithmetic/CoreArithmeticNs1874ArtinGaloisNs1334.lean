import Proofs.CoreArithmetic.CoreArithmeticNs1874ConvexMeasureExists
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2 IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs1734 (WittSubspaceNs282)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ Λ' : ArtinGaloisFramesNs l} {ν μ : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : WittSubspaceNs282 p ε K F)
  {g b : CoreArithmeticNs1920 n K} {ϱ h_step_hyp_29182 : CoreArithmeticNs1920 n F}
variable (H) in
def ArtinGaloisNs1334 : Prop := ∀ Λ, ∀ g ∈ G H Λ E.O.toSubring, ((List.range ε).map fun j => g.map (E.τ ^ j : F ≃+* F)).prod = 1 →
  ∃ k ∈ G H Λ E.O.toSubring, ∃ ν, k * g = H.tensorPower ν E.ζ * k.map E.τ
variable (H) in
def IsCoreArithmeticExistsPred94 : Prop := ∀ Λ, ∀ g ∈ G H Λ E.W.toSubring, ∃ h ∈ G H Λ E.W.toSubring, h * g = h.map E.σ
theorem core_arithmetic_mem_lem_1062 (a) (h : a ∈ E.W.toSubring) : E.σ a ∈ E.W.toSubring := (E.int _).1 (E.galois_mem_lem_4.1 a ▸ (E.iso _).1.2 ((E.int a).2 h))
theorem LinearRecurrenceNs138 (g : CoreArithmeticNs1920 n K) : (g.map E.σ).map E.ι = (g.map E.ι).map E.s := Matrix.ext fun _ _ => (E.galois_mem_lem_4.1 _).symm
theorem CoreArithmeticNs3552 (g : CoreArithmeticNs1920 n K) : (g.map E.ι).map E.τ = g.map E.ι := Matrix.ext fun _ _ => (E.galois_mem_lem_4.2.2.2.2.2.2.1 _).2 ⟨_, rfl⟩
theorem core_arithmetic_le_lem_22 : Units.map (E.s : F →+* F) E.v = 1 * E.v := Units.ext (E.galois_mem_lem_4.2.1.trans (one_mul _).symm)
theorem complexAnalyticDef_140 : Units.map (E.τ : F →+* F) E.v = E.ζ * E.v := Units.ext E.galois_mem_lem_4.2.2.1
theorem core_arithmetic_eq_lem_11712 : Units.map (E.σ : K →+* K) E.ϖ = E.ϖ := Units.ext (show E.σ E.ϖ.1 = _ by rw [E.val_exists_of_mvpoly_poly_lem.2.2.1, map_natCast])
theorem combinatorics_graph_eq_lem_2142 (ν) : (H.tensorPower ν E.v).map E.s = H.tensorPower ν E.v := (convex_measure_eq_of_matrix_lem_154 (E.s : F →+* F) ν _).trans (by rw [core_arithmetic_le_lem_22, one_mul])
theorem core_arithmetic_eq_lem_15034 (ν) : (H.tensorPower ν E.v).map E.τ = H.tensorPower ν E.ζ * H.tensorPower ν E.v := (convex_measure_eq_of_matrix_lem_154 (E.τ : F →+* F) ν _).trans (by rw [complexAnalyticDef_140, core_arithmetic_eq_lem_826])
theorem core_arithmetic_mem_lem_1306 (ν) : (H.tensorPower ν E.ϖ).map E.σ = H.tensorPower ν E.ϖ := (convex_measure_eq_of_matrix_lem_154 (E.σ : K →+* K) ν _).trans (by rw [core_arithmetic_eq_lem_11712])
theorem ideal_matrix_ne_zero_lem : absDef_436 H ν E (g.map E.σ) = (absDef_436 H ν E g).map E.s := by simp only [inj_card_abs_le_lem, Matrix.map_mul, combinatorics_graph_eq_lem_2142, LinearRecurrenceNs138]
variable (γ : CoreArithmeticNs1036 H E.W.toSubring)
include γ
theorem core_arithmetic_prop_of_ideal_lem {c} (u : IsUnit (c.factorial : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : CoreArithmeticNs1920 _ O), 2 ≤ q →
    ConvexMeasureSitesNs2 c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → Lie.MatrixLinearNs34 H.L θ → (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ) : IsCoreArithmeticExistsPred94 H E := fun Λ g a => by
  obtain ⟨M, m, rfl⟩ := MatrixLinearNs2.matrix_exists_lem_8 γ.d.two a
  have := E.val_exists_of_mvpoly_poly_lem.1.1
  have := E.tendsto_eq_lem_400.1
  have := E.tendsto_eq_lem_400.2.2.1
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := h Λ E.W (((E.σ : K →+* K).comp E.W.subtype).codRestrict E.W fun a => core_arithmetic_mem_lem_1062 E _ a.2) p 1
    E.val_exists_of_mvpoly_poly_lem.2.2.2.2.1.two_le (core_arithmetic_le_lem_408 u) (fun a => (val_lt_of_mvpoly_poly_lem_10 E.val_exists_of_mvpoly_poly_lem.1 _).2 (matrix_linear_exists_lem_686 E (r := ε - 1) (by
      have := ((E.iso _).2.2 ((E.int _).2 a.2)).1
      rw [E.galois_mem_lem_4.1, ← map_pow, ← map_sub, div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← _root_.zpow_neg_one] at this
      rwa [map_mul, ← _root_.zpow_neg_one, core_arithmetic_eq_lem_630, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, mul_comm,
        show (ε : ℤ) * -1 + (ε - 1) = -1 by ring]) (by omega))) ⟨isUnit_one, core_arithmetic_eq_lem_19852⟩
    (fun i j f => by rw [show i = j from by_contra fun z => f (one_apply_ne z)]) M m
  rw [mul_one, one_mul] at y2
  exact ⟨_, matrix_linear_mem_lem_1398 γ.d.two core_arithmetic_le_lem_1694, (map_mul _ _ _).symm.trans (congrArg E.W.toSubring.subtype.mapMatrix y2)⟩
theorem core_arithmetic_eq_lem_23120 {c} (u : IsUnit (c.factorial : E.W.toSubring)) (u' : IsUnit (ε : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ),
    ConvexMeasureSitesNs2 c (⊤ : Subring O) → IsUnit (e : O) → IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 →
    (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O), ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 →
    ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.tensorPower ν ζ * k.map τ) : ArtinGaloisNs1334 H E := fun Λ g a b => by
  obtain ⟨M, m, rfl⟩ := MatrixLinearNs2.matrix_exists_lem_8 (core_arithmetic_eq_lem_11810 E γ).d.two a
  have := E.tendsto_eq_lem_400.2.1
  have := E.tendsto_eq_lem_400.2.2.2
  obtain ⟨τ, t1⟩ : ∃ τ : E.O →+* E.O, ∀ a, (τ a).1 = E.τ a :=
    ⟨((E.τ : F →+* F).comp E.O.subtype).codRestrict E.O fun a => (E.iso _).2.1.2 a.2, fun _ => rfl⟩
  have t2 : ∀ (j : ℕ) a, ((τ ^ j) a).1 = (E.τ ^ j : F ≃+* F) a := fun j a => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ']; exact (t1 _).trans (congrArg _ ih)
  obtain ⟨ζ, matrix_linear_mem_lem_1776⟩ : ∃ ζ : E.Oˣ, Units.map (E.O.subtype : E.O →* F) ζ = E.ζ := ⟨⟨⟨_, (zmod_mem_lem_8 E).1⟩, ⟨_, (zmod_mem_lem_8 E).2⟩,
    Subtype.ext E.ζ.mul_inv, Subtype.ext E.ζ.inv_mul⟩, rfl⟩
  have matrix_linear_ne_zero_lem_38 : ζ ^ ε = 1 := Units.map_injective (f := (E.O.subtype : E.O →* F)) Subtype.val_injective (by
    rw [map_pow, matrix_linear_mem_lem_1776, map_one, E.galois_mem_lem_4.2.2.2.2.2.1])
  obtain ⟨k, linear_recurrence_eq_lem_486, ν, linear_recurrence_eq_lem_500⟩ := h Λ E.O τ ε ζ (core_arithmetic_le_lem_408 (map_natCast (injDef_42 E) _ ▸ u.map (injDef_42 E) :)) (map_natCast (injDef_42 E) _ ▸ u'.map (injDef_42 E) :)
    ⟨by rw [← map_pow, ← Units.val_pow_eq_pow_val, matrix_linear_ne_zero_lem_38, Units.val_one, map_one], fun i f => E.galois_mem_lem_4.2.2.2.2.2.2.2 i (by
      rw [← map_pow, ← sub_eq_zero, ← map_one (residue E.O), ← map_sub, residue_eq_zero_iff, val_lt_of_mvpoly_poly_lem_10 E.val_exists_of_mvpoly_poly_lem.2.1] at f
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← matrix_linear_mem_lem_1776])⟩ matrix_linear_ne_zero_lem_38
    (RingHom.ext fun a => Subtype.ext ((t2 ε a).trans (by rw [E.galois_mem_lem_4.2.2.2.2.1]; rfl))) (fun a => (val_lt_of_mvpoly_poly_lem_10 E.val_exists_of_mvpoly_poly_lem.2.1 _).2 (by
      have := ((E.iso _).2.2 a.2).2.1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← t1] at this)) M m
    (map_injective Subtype.val_injective (show E.O.subtype.mapMatrix _ = E.O.subtype.mapMatrix _ by
      rw [map_list_prod, List.map_map, map_one, ← b]
      exact congrArg _ (List.map_congr_left fun j _ => Matrix.ext fun _ _ => t2 j _)))
  refine ⟨_, matrix_linear_mem_lem_1398 (core_arithmetic_eq_lem_11810 E γ).d.two linear_recurrence_eq_lem_486, ν, (map_mul _ _ _).symm.trans ((congrArg E.O.subtype.mapMatrix linear_recurrence_eq_lem_500).trans ?_)⟩
  rw [map_mul, convex_measure_eq_of_matrix_lem_154, matrix_linear_mem_lem_1776]
  exact congrArg _ (Matrix.ext fun _ _ => t1 _)
theorem matrixDef_10 (ta : ArtinGaloisNs1334 H E) (le : Λ' ≤ Λ) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * h_step_hyp_29182 = 1) (a : h_step_hyp_29182 * ϱ.map E.τ ∈ G H Λ' E.O.toSubring) :
    ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ ∃ k ∈ G H Λ' E.O.toSubring, ϱ = g.map E.ι * (H.tensorPower ν E.v * k) := by
  have c : ∀ N, ((List.range N).map fun j => (h_step_hyp_29182 * ϱ.map E.τ).map (E.τ ^ j : F ≃+* F)).prod = h_step_hyp_29182 * ϱ.map (E.τ ^ N : F ≃+* F) :=
    fun N => by
      induction N with
      | zero => exact (mul_eq_one_comm.1 e).symm
      | succ N ih => rw [List.prod_range_succ, ih, Matrix.map_mul, mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 _ e), pow_succ]; rfl
  obtain ⟨k, linear_recurrence_eq_lem_486, ν, linear_recurrence_eq_lem_500⟩ := ta _ _ a (by rw [c, E.galois_mem_lem_4.2.2.2.2.1]; exact mul_eq_one_comm.1 e)
  obtain ⟨η, b⟩ := polynomial_rings_eq_lem_2086 γ.d.submodule_eq_lem_354 (absDef_32 E) ν
  rw [← sub_add_cancel ν ((ε : ℤ) • η), ← core_arithmetic_eq_lem_15122, witt_subspace_eq_lem_2484, zpow_natCast, E.galois_mem_lem_4.2.2.2.2.2.1, core_arithmetic_eq_lem_22838, mul_one] at linear_recurrence_eq_lem_500
  generalize ν - (ε : ℤ) • η = ν at b linear_recurrence_eq_lem_500
  obtain ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := core_arithmetic_mem_lem_852 (diffOnDiffProdDef E γ).d.toArtinGaloisNs636 linear_recurrence_eq_lem_486
  obtain ⟨g, hg⟩ := deriv_norm_integral_le_lem_2 E (M := ϱ * (k⁻¹ * H.tensorPower (-ν) E.v)) (by
    rw [Matrix.map_mul, Matrix.map_mul, core_arithmetic_eq_lem_15034, ← matrix_linear_eq_of_ideal_lem e (ϱ.map _), ← matrix_linear_eq_of_ideal_lem linear_recurrence_eq_lem_372 (h_step_hyp_29182 * _), linear_recurrence_eq_lem_500]
    simp only [mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.τ linear_recurrence_eq_lem_844), matrix_linear_eq_of_ideal_lem (combinatorics_graph_eq_lem_540 ν E.ζ)])
  exact ⟨g, sum_eq_zero_lem_152 (convexMeasureDef_680 E γ) E.ι (hg ▸ mul_mem h (mul_mem (matrix_linear_le_lem_906 le (convex_measure_prop_lem_922 le_top linear_recurrence_eq_lem_320)) (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 _ _)))), ν, b, k, linear_recurrence_eq_lem_486, by
    simp only [hg, mul_assoc, matrix_linear_eq_of_ideal_lem (core_arithmetic_eq_lem_15172 ν E.v), linear_recurrence_eq_lem_372, mul_one]⟩
theorem core_arithmetic_exists_lem_764 (L : ∀ v ∈ Λ', (ε : ℤ) ∣ v ⬝ᵥ ν) (h : g ∈ G H Λ' ⊤) : ∃ j ∈ G H Λ' (⊤ : Subring K), absDef_436 H ν E j = g.map E.ι := by
  obtain ⟨j, hj⟩ := deriv_norm_integral_le_lem_2 E (M := H.tensorPower ν E.v * g.map E.ι * H.tensorPower (-ν) E.v) (Matrix.ext fun a b => by
    rw [map_apply, core_arithmetic_eq_lem_988, dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, map_apply]
    refine (E.galois_mem_lem_4.2.2.2.2.2.2.1 _).2 ((eq_or_ne (g a b) 0).elim (fun z => ⟨0, by simp [z]⟩) fun z => ?_)
    obtain ⟨r, e⟩ := L _ (by_contra fun f => z (matrix_linear_mem_lem_1222 h a b f))
    exact ⟨_, by rw [e, ← core_arithmetic_eq_lem_630, ← map_mul]⟩)
  exact ⟨j, sum_eq_zero_lem_152 (convexMeasureDef_680 E γ) E.ι (hj ▸ mul_mem (mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 _ _)) (core_arithmetic_mem_lem_968 E γ h)) (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 _ _))), by
    simp only [inj_card_abs_le_lem, hj, mul_assoc, matrix_linear_eq_of_ideal_lem (core_arithmetic_eq_lem_15172 ν E.v), core_arithmetic_eq_lem_15172, mul_one]⟩
theorem core_arithmetic_exists_of_abs_lem_6 (la : IsCoreArithmeticExistsPred94 H E) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (h : WittSubspaceNs754 H Λ E.W.toSubring E.ϖ g 0) (c : absDef_436 H ν E g ∈ matrixLinearDef_1312 E.O.toSubring) :
    ∃ j ∈ G H Λ (⊤ : Subring K), absDef_436 H ν E j ∈ G H Λ E.O.toSubring ∧ j⁻¹ * g * j.map E.σ ∈ G H Λ E.W.toSubring := by
  have h_zmod_eq_hyp_30 := (convexMeasureDef_680 E γ).d.toArtinGaloisNs636
  obtain ⟨Λ', L⟩ : ∃ Λ' : ArtinGaloisFramesNs l, ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν := ⟨Λ ⊓ (AddSubgroup.zmultiples (ε : ℤ)).comap
    (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν), fun v => and_congr_right' Int.mem_zmultiples_iff⟩
  have le : Λ' ≤ Λ := fun v a => ((L v).1 a).1
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_eq_of_matrix_lem_4 E γ hν L h c
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := la _ k linear_recurrence_eq_lem_486
  obtain ⟨h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 core_arithmetic_le_lem_1694
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := core_arithmetic_exists_lem_764 E γ (ν := ν) (fun v a => ((L v).1 a).2) (convex_measure_prop_lem_922 le_top h_val_hyp_172)
  replace mvpolyPolyDef_950 := matrix_linear_le_lem_906 le mvpolyPolyDef_950
  obtain ⟨prop_fld_68, prop_fld_1064, h_eq_hyp_8928⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 mvpolyPolyDef_950
  refine ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840 ▸ core_arithmetic_mem_lem_1224 E γ (matrix_linear_le_lem_906 le h_val_hyp_172), sum_eq_lem_52 E γ hν (mul_mem (mul_mem prop_fld_68 h.convex_measure_mem_lem_12)
    (combinatorics_graph_mem_lem_60 (E.σ : K →+* K) h_zmod_eq_hyp_30.two (fun _ _ => trivial) mvpolyPolyDef_950)) ?_⟩
  have := linear_recurrence_eq_lem_500.val_lt_lem_128 ((core_arithmetic_iff_lem_430 E).2 (core_arithmetic_mem_lem_400 γ core_arithmetic_le_lem_1694)) ((core_arithmetic_iff_lem_430 E).2 (core_arithmetic_mem_lem_400 γ (combinatorics_graph_mem_lem_60 (E.σ : K →+* K) h_zmod_eq_hyp_30.two (core_arithmetic_mem_lem_1062 E) h_val_hyp_172)))
  rw [← Matrix.map_mul, ← Matrix.map_mul, y2, RingHom.coe_coe, matrix_prime_eq_lem_4 E.σ IsWittSubspaceLtPred50, Matrix.map_one _ E.ι.map_zero E.ι.map_one] at this
  rwa [map_mul, map_mul, ideal_matrix_ne_zero_lem, core_arithmetic_eq_lem_9840, ← LinearRecurrenceNs138, left_inv_eq_right_inv (show absDef_436 H ν E j⁻¹ * y⁻¹.map E.ι = 1 by
    rw [← core_arithmetic_eq_lem_9840, ← map_mul, h_eq_hyp_8928, map_one]) (matrix_prime_eq_lem_4 E.ι h_eventually_hyp_96)]
theorem schemes_curves_exists_lem_216 (ta : ArtinGaloisNs1334 H E) (la : IsCoreArithmeticExistsPred94 H E) (hp : 2 * ε < p) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hb : ArtinGaloisNs1064.ConvexMeasureNs1968 H Λ E.W.toSubring E.ϖ μ b) (bs : b.map E.σ = b) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * h_step_hyp_29182 = 1)
    (d : h_step_hyp_29182 * b.map E.ι * ϱ ∈ T H ⊤) (a : h_step_hyp_29182 * ϱ.map E.s ∈ N H Λ E.O.toSubring) (a' : h_step_hyp_29182 * ϱ.map E.τ ∈ N H Λ E.O.toSubring) :
    ∃ (w : coreArithmeticDef_664 l) (m : ℕ → Fin l → ℤ), CombinatoricsGraphNs4 H w (h_step_hyp_29182 * ϱ.map E.τ) ∧ (∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) ∧ m ε = m 0 ∧
      (∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1) ∧ (∃ s ∈ G H Λ E.W.toSubring, ∃ w, CombinatoricsGraphNs4 H w s ∧ ∀ v, w v ⬝ᵥ m 0 = v ⬝ᵥ μ) ∧
      ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ (∃ k ∈ G H (polynomial_rings_eq_lem_776 Λ (∑ i ∈ Finset.range ε, m i)) E.O.toSubring,
        ϱ = g.map E.ι * (H.tensorPower ν E.v * k)) ∧ ∃ y : CoreArithmeticNs1920 n K, g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring ∧
        h_step_hyp_29182 * y.map E.ι * ϱ ∈ T H E.O.toSubring ∧ h_step_hyp_29182 * y.map E.ι * ϱ * artin_galois_eq_lem_1714 H (coeff_abs_eq_zero_lem E m) = h_step_hyp_29182 * b.map E.ι * ϱ := by
  have σ := γ.d.submodule_eq_lem_354
  have h_zmod_eq_hyp_30 := (convexMeasureDef_680 E γ).d.toArtinGaloisNs636
  have h_matrix_hyp_46 := (diffOnDiffProdDef E γ).d.toArtinGaloisNs636
  have h_eq_hyp_7368 := core_arithmetic_eq_lem_11810 E γ
  have φ := core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1
  have ψ := core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.1
  obtain ⟨w, hw⟩ := abs_exists_lem_422 h_eq_hyp_7368 a'
  obtain ⟨w', hw'⟩ := abs_exists_lem_422 h_eq_hyp_7368 a
  have o : matrix_linear_eq_lem_166 w ^ ε = 1 := core_arithmetic_eq_lem_23046 σ fun i => by_contra fun f => one_ne_zero ((one_apply_eq i).symm.trans
    ((artinGaloisDef_934 (show 1 = h_step_hyp_29182 * ϱ.map (E.τ ^ ε : F ≃+* F) by rw [E.galois_mem_lem_4.2.2.2.2.1]; exact (mul_eq_one_comm.1 e).symm) i i).trans
      (computable_eq_lem_826 E.τ e hw ε i i (Ne.symm f))))
  obtain ⟨χ, x1, core_arithmetic_le_lem_5742⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 (H := H) E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2 o
  have lv : ∀ {M : CoreArithmeticNs1920 n F} {w η}, M ∈ N H Λ E.O.toSubring → CombinatoricsGraphNs4 H w M → (∀ v, w v ⬝ᵥ η = v ⬝ᵥ η) → M ∈ G H (polynomial_rings_eq_lem_776 Λ η) E.O.toSubring :=
    fun a b c => derivDef_60 h_eq_hyp_7368.x h_eq_hyp_7368.d a.1 fun i j f => b i j fun z => f (by rw [z, c])
  obtain ⟨g, matrixLinearDef_936, ν, hν, k, linear_recurrence_eq_lem_486, r⟩ := matrixDef_10 E γ ta (Λ' := polynomial_rings_eq_lem_776 Λ χ) inf_le_left h e (lv a' hw x1)
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 matrixLinearDef_936
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = H.tensorPower ν E.v * k := ⟨_, rfl⟩
  have h_le_hyp_7984 : θ ∈ G H (polynomial_rings_eq_lem_776 Λ χ) ⊤ := hθ ▸ mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 _ _)) (convex_measure_prop_lem_922 le_top linear_recurrence_eq_lem_486)
  obtain ⟨h_step_hyp_47404, h_step_hyp_20378, h_step_hyp_52408⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 h_le_hyp_7984
  rw [← hθ] at r
  obtain rfl : h_step_hyp_29182 = θ⁻¹ * g⁻¹.map E.ι := left_inv_eq_right_inv (mul_eq_one_comm.1 e) (r ▸ matrix_linear_exists_lem_1462 (matrix_prime_eq_lem_4 E.ι g2) h_step_hyp_20378)
  have linear_recurrence_eq_lem_96 : ∀ y : CoreArithmeticNs1920 n K, θ⁻¹ * g⁻¹.map E.ι * y.map E.ι * ϱ = θ⁻¹ * (g⁻¹ * y * g).map E.ι * θ := fun y => by
    simp only [r, Matrix.map_mul, mul_assoc]
  obtain ⟨μ', t1, t2, matrix_linear_le_lem_2088⟩ := core_arithmetic_le_lem_90 γ ψ c hb matrixLinearDef_936 (η := χ) (sum_eq_zero_lem_152 (convexMeasureDef_680 E γ) E.ι (by
    have := mul_mem (mul_mem h_le_hyp_7984 (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 d)) h_step_hyp_47404
    rwa [linear_recurrence_eq_lem_96, mul_assoc θ⁻¹, matrix_linear_eq_of_ideal_lem h_step_hyp_20378, mul_assoc _ θ, h_step_hyp_20378, mul_one] at this))
  choose D hD using det_sum_exists_lem w
  have m1 : ∀ i v, w v ⬝ᵥ D^[i + 1] μ' = v ⬝ᵥ D^[i] μ' := fun i v => by rw [Function.iterate_succ_apply', hD]
  have log_sum_prod_exists_lem : D^[ε] μ' = D^[0] μ' := by
    have : ∀ i v, (matrix_linear_eq_lem_166 w ^ i) v ⬝ᵥ D^[i] μ' = v ⬝ᵥ μ' := fun i v => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', ← ih]; exact m1 i _
    exact dotProduct_eq _ _ fun v => by rw [dotProduct_comm, dotProduct_comm _ v]; exact (o ▸ this ε v :)
  have abelian_heights_eq_lem_2914 : ∀ i a, |H.wt a ⬝ᵥ D^[i] μ'| ≤ 1 := fun i => by
    induction i with
    | zero => exact t2
    | succ i ih =>
      intro j
      obtain ⟨j', f, -⟩ := (hw.core_arithmetic_eq_lem_90 (core_arithmetic_mem_lem_852 h_matrix_hyp_46 a'.1).2.1).ex h_matrix_hyp_46 (core_arithmetic_mem_lem_852 h_matrix_hyp_46 a'.1).1 j
      rw [← w.apply_symm_apply (H.wt j), m1, ← f]
      exact ih j'
  refine ⟨w, fun i => D^[i] μ', hw, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, matrix_linear_le_lem_2088, ?_⟩
  change WittSubspaceNs754 _ _ _ _ _ ((fun i => D^[i] μ') 0) at t1
  change ∀ i v, _ ⬝ᵥ (fun i => D^[i] μ') (i + 1) = _ ⬝ᵥ (fun i => D^[i] μ') i at m1
  change (fun i => D^[i] μ') ε = (fun i => D^[i] μ') 0 at log_sum_prod_exists_lem
  change ∀ i a, |_ ⬝ᵥ (fun i => D^[i] μ') i| ≤ 1 at abelian_heights_eq_lem_2914
  generalize (fun i => D^[i] μ') = m at *
  have val_fld_1812 : ∀ v, w v ⬝ᵥ ∑ i ∈ Finset.range ε, m i = v ⬝ᵥ ∑ i ∈ Finset.range ε, m i := fun v => by
    conv_lhs => rw [← add_shift m log_sum_prod_exists_lem]
    simp only [dotProduct_sum, m1]
  obtain ⟨t, s1, s2, k₀, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, -⟩ := absDef E h_step_hyp_20378 (w := w) (by
    rwa [r, Matrix.map_mul, CoreArithmeticNs3552, mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.ι coreArithmeticDef_2204)] at hw) γ hν linear_recurrence_eq_lem_486 hθ m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (fun i f => core_arithmetic_le_lem_5742 _ val_fld_1812 i f.2) hp
  obtain ⟨witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898, val_mem_lem_44⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 s1
  have matrix_linear_lt_lem_352 : WittSubspaceNs754 H (polynomial_rings_eq_lem_776 Λ χ) E.W.toSubring E.ϖ (g⁻¹ * b * g * t⁻¹) 0 := add_neg_cancel (m 0) ▸ t1.mul (WittSubspaceNs754.core_arithmetic_eq_lem_90 h_zmod_eq_hyp_30 (by
    have := ((WittSubspaceNs754.G witt_subspace_eq_lem_3180).artin_galois_eq_lem_766 (.tensorPower (ϖ := E.ϖ) (m 0))).core_arithmetic_mem_lem_500 (.G (core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 witt_subspace_eq_lem_2272).1)
    rwa [mul_assoc _ (H.tensorPower (-m 0) _), core_arithmetic_eq_lem_15172, mul_one, mul_assoc, (core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 witt_subspace_eq_lem_2272).2.1, mul_one] at this) core_arithmetic_eq_lem_5898)
  have f1 : θ⁻¹ * (g⁻¹ * b * g * t⁻¹).map E.ι * θ * artin_galois_eq_lem_1714 H (coeff_abs_eq_zero_lem E m) = θ⁻¹ * g⁻¹.map E.ι * b.map E.ι * ϱ := by
    rw [linear_recurrence_eq_lem_96, mul_assoc _ θ, ← mul_one (θ * _), ← h_step_hyp_52408, ← mul_assoc (θ * _), ← s2, ← mul_assoc, mul_assoc θ⁻¹, ← Matrix.map_mul,
      mul_assoc _ t⁻¹, val_mem_lem_44, mul_one]
  generalize g⁻¹ * b * g * t⁻¹ = y at matrix_linear_lt_lem_352 f1
  obtain ⟨η, u, u1, core_arithmetic_eq_lem_20322⟩ := core_arithmetic_exists_lem_508 φ d
  have core_arithmetic_le_lem_4728 := IsConvexMeasureLePred h_eq_hyp_7368 φ (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (zmod_mem_lem_8 E) (complexAnalyticDef_140 E) e (CoreArithmeticNs3552 E b) a'.1 hw u1 core_arithmetic_eq_lem_20322
  have core_arithmetic_le_lem_2850 := IsConvexMeasureLePred h_eq_hyp_7368 φ (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (core_arithmetic_le_lem_22 E) e ((LinearRecurrenceNs138 E b).symm.trans (by rw [bs])) a.1 hw' u1 core_arithmetic_eq_lem_20322
  obtain ⟨u', wittMvpolyPolyDef_84, u4⟩ : ∃ u' ∈ T H E.O.toSubring, θ⁻¹ * y.map E.ι * θ = u' * H.tensorPower (η - ∑ i ∈ Finset.range ε, m i) E.v := by
    refine ⟨_, mul_mem u1 (coeff_iff_lem_50.2 ⟨fun s => (∏ i ∈ Finset.range ε, (-E.ζ ^ i) ^ m i s)⁻¹, fun s => inv_mem (prod_mem fun i _ =>
      zpow_mem (show -E.ζ ^ i ∈ E.O.toSubring.toSubmonoid.units from ⟨E.O.toSubring.neg_mem (pow_mem (zmod_mem_lem_8 E) i).1,
        E.O.toSubring.neg_mem (pow_mem (zmod_mem_lem_8 E) i).2⟩) _), rfl⟩),
      (IsUnit.of_mul_eq_one _ (matrix_linear_eq_lem_11394 (H := H) (coeff_abs_eq_zero_lem E m))).mul_right_cancel ?_⟩
    rw [f1, core_arithmetic_eq_lem_20322, matrix_linear_iff_lem_662, matrix_linear_iff_lem_662, mul_assoc, mul_assoc, matrix_linear_eq_lem_1886, matrix_linear_eq_lem_1886]
    refine congrArg (u * artin_galois_eq_lem_1714 H ·) (funext fun s => ?_)
    simp only [Pi.mul_apply, coeff_abs_eq_zero_lem, submoduleDef_176, ← neg_mul, mul_zpow, Finset.prod_mul_distrib, Pi.sub_apply, Finset.sum_apply]
    rw [mul_left_comm (E.v ^ _), inv_mul_cancel_left, show ∏ i ∈ Finset.range ε, E.v ^ m i s = E.v ^ ∑ i ∈ Finset.range ε, m i s by
      induction Finset.range ε using Finset.cons_induction <;> simp [*, _root_.zpow_add], ← _root_.zpow_add, sub_add_cancel]
  obtain rfl : η = ∑ i ∈ Finset.range ε, m i := sub_eq_zero.1 (combinatorics_graph_eq_zero_lem_34 (Λ := polynomial_rings_eq_lem_776 Λ χ) σ (sub_zero (η - _) ▸ core_arithmetic_mem_lem_1134 φ h_eq_hyp_7368
    ((WittSubspaceNs754.G (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 wittMvpolyPolyDef_84)).artin_galois_eq_lem_766 (.tensorPower _)) (u4 ▸ WittSubspaceNs754.val_lt_lem_128 φ h_matrix_hyp_46 h_le_hyp_7984 h_step_hyp_20378 (matrix_linear_lt_lem_352.map E.ι h_zmod_eq_hyp_30.two fun a => (E.int a).2).mvpoly_poly_eq_lem_20))
      fun i f => core_arithmetic_le_lem_5742 _ (fun v => by rw [dotProduct_sub, dotProduct_sub]; exact congrArg₂ _ (core_arithmetic_le_lem_4728 v) (val_fld_1812 v)) i f.2)
  rw [sub_self, core_arithmetic_eq_lem_12000, mul_one] at u4
  have le : ∀ i, H.wt i ∈ polynomial_rings_eq_lem_776 Λ χ → H.wt i ∈ polynomial_rings_eq_lem_776 Λ (∑ i ∈ Finset.range ε, m i) := fun i f => core_arithmetic_iff_lem_902.2 ⟨f.1, core_arithmetic_le_lem_5742 _ val_fld_1812 i f.2⟩
  have n1 := lv a hw' core_arithmetic_le_lem_2850
  have f2 : (g⁻¹ * g.map E.σ).map E.ι = θ * (θ⁻¹ * g⁻¹.map E.ι * ϱ.map E.s) * θ⁻¹.map E.s := by
    simp only [r, Matrix.map_mul, LinearRecurrenceNs138, mul_assoc, matrix_linear_eq_of_ideal_lem h_step_hyp_20378, matrix_prime_eq_lem_4 E.s h_step_hyp_20378, mul_one]
  obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 linear_recurrence_eq_lem_486
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := core_arithmetic_exists_of_abs_lem_6 E γ la hν ((core_arithmetic_prop_lem_2488 γ ψ (E.σ : K →+* K) (core_arithmetic_mem_lem_1062 E) (core_arithmetic_eq_lem_11712 E) matrixLinearDef_936 (sum_eq_zero_lem_152 (convexMeasureDef_680 E γ) E.ι (f2.symm ▸
    mul_mem (mul_mem (core_arithmetic_le_lem_2802 h_le_hyp_7984 le) (convex_measure_prop_lem_922 le_top n1)) (combinatorics_graph_mem_lem_60 (E.s : F →+* F) h_matrix_hyp_46.two (fun _ _ => trivial) (core_arithmetic_le_lem_2802 h_step_hyp_47404 le))))).artin_galois_eq_lem_766
      ((matrix_linear_lt_lem_352.mono le).map (E.σ : K →+* K) h_zmod_eq_hyp_30.two (core_arithmetic_mem_lem_1062 E)).mvpoly_poly_eq_lem_20) (by
    convert core_arithmetic_mem_lem_400 h_eq_hyp_7368 (mul_mem (mul_mem (core_arithmetic_le_lem_2802 linear_recurrence_eq_lem_486 le) n1) (combinatorics_graph_mem_lem_60 (E.s : F →+* F) h_matrix_hyp_46.two (fun a => (E.iso a).1.2)
      (mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 wittMvpolyPolyDef_84) (core_arithmetic_le_lem_2802 linear_recurrence_eq_lem_500 le)))) using 1
    rw [RingHom.coe_coe, RingHom.coe_coe, inj_card_abs_le_lem, Matrix.map_mul, f2, LinearRecurrenceNs138, ← u4, mul_assoc _ θ k⁻¹,
      show θ * k⁻¹ = H.tensorPower ν E.v by rw [hθ, mul_assoc, linear_recurrence_eq_lem_320, mul_one], show k = H.tensorPower (-ν) E.v * θ by rw [hθ, matrix_linear_eq_of_ideal_lem (core_arithmetic_eq_lem_15172 _ _)]]
    simp only [Matrix.map_mul, combinatorics_graph_eq_lem_2142, mul_assoc])
  obtain ⟨prop_fld_1064, h_eq_hyp_8928, h_eq_hyp_8372⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 core_arithmetic_eq_lem_9840
  have linear_recurrence_eq_lem_228 : g⁻¹ * (g * y * g⁻¹) * g = y := by rw [mul_assoc g, matrix_linear_eq_of_ideal_lem coreArithmeticDef_2204, mul_assoc, coreArithmeticDef_2204, mul_one]
  refine ⟨_, mul_mem matrixLinearDef_936 (matrix_linear_le_lem_906 inf_le_left mvpolyPolyDef_950), ν, hν, ⟨_, mul_mem prop_fld_1064 (core_arithmetic_le_lem_2802 linear_recurrence_eq_lem_486 le), ?_⟩, g * y * g⁻¹, ?_,
    by rw [linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_228, u4]; exact wittMvpolyPolyDef_84, by rw [linear_recurrence_eq_lem_96, linear_recurrence_eq_lem_228, f1]⟩
  · rw [r, hθ, Matrix.map_mul, mul_assoc, ← mul_assoc (j.map _), ← matrix_linear_eq_of_ideal_lem (combinatorics_graph_eq_lem_540 ν E.v) (j.map E.ι * _), ← mul_assoc (H.tensorPower (-ν) _),
      ← inj_card_abs_le_lem, mul_assoc, matrix_linear_eq_of_ideal_lem h_eq_hyp_8928]
  · convert matrix_linear_le_lem_906 inf_le_left prop_fld_68 using 1
    simp only [Matrix.mul_inv_rev, mul_assoc, matrix_linear_eq_of_ideal_lem coreArithmeticDef_2204, Matrix.map_mul, RingHom.coe_coe]
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
