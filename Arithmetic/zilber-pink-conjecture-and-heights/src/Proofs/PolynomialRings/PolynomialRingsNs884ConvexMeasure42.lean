import Proofs.ArtinGalois.CoreArithmeticNs3718PolynomialRingsNs852
import Proofs.PolynomialRings.PolynomialRingsNs1908PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3718.PolynomialRingsNs884
open PureShimura MvPolynomial PolynomialRingsNs2102 TensorLiouvilleNs194.PolynomialRingsNs1908
open TensorLiouvilleNs194 (ArtinGaloisNs2926 MatrixLinearNs98 MatrixLinearNs92)
open AbelianHeightsNs16 (CoreArithmeticNs1810)
variable {D : PolynomialRingsNs280} {M k r : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))}
theorem convexMeasureDef_42 (wt : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k) (i) : CoreArithmeticNs1810 D (D.core_arithmetic_eq_of_matrix_lem_476 M) k (θ · i) := fun γ g y v => by
  have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
  rw [Nat.mul_one] at this
  exact this
theorem IsMvpolyPolyCardExistsPred10 (lv : PureShimura.F.CanonicalHeights) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (nu : AbelianHeightsNs16.CoreArithmeticNs938) (M0 : 0 < M) (bs : D.Base M θ 𝒯) (wt : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k) {p} (v : {p} ∈ 𝒯) {n : ℕ}
    {f : _ → ℂ} {E : ℝ} (h : ∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ n)) : CombinatoricsGraphNs1064.AbelianHeightsNs314 D (k * (n + 1)) f := by
  have : ∀ i, CombinatoricsGraphNs1064.AbelianHeightsNs314 D (k * (n + 1)) fun y => θ y p * θ y i ^ n := fun i => AbelianHeightsNs16.MatrixLinearNs1644.matrix_linear_le_of_mvpoly_poly_lem_2 lv ch nu M0 bs v (AbelianHeightsNs16.mvpoly_poly_mem_lem_102 bs.artin_galois_prop_lem_1672 (X i ^ n)).2
    (fun γ g y v => by have := fun i => convexMeasureDef_42 wt i γ g y v; simp only [this]; ring) fun y => by simp
  choose c hc using fun i => AbelianHeightsNs16.val_abs_le_lem_4.1 (this i)
  refine AbelianHeightsNs16.val_abs_le_lem_4.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
  have : Nonempty (Fin r) := ⟨p⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
  refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
  rw [norm_mul, norm_pow]
  ring
theorem mvpoly_poly_eq_lem {B ι μ : Type} [Finite ι] {Y : Set B} {ξ : B → ι → ℂ} {Θ : B → μ → ℂ} {N : ℕ} (h : ∀ x ∈ Y, Θ x ≠ 0 ∧ ξ x ≠ 0 ∧ ∃ χ : B → ℂ, χ x ≠ 0 ∧
    ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial μ ℂ), P.IsHomogeneous (e + N) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
      ∀ y ∈ Y, χ y * ξ y i * eval (Θ y) Q = eval (Θ y) P) : MatrixLinearNs92 Y ξ Θ := fun x u => by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, b, χ, o, h⟩ := h x u
  obtain ⟨t, b⟩ := Function.ne_iff.1 b
  choose e P Q s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 using h
  have q : ∀ y ∈ Y, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) = χ y * ξ y i * ∏ j, eval (Θ y) (Q j) := fun y w i => by
    rw [map_mul, map_prod, ← witt_subspace_eq_lem_3180 i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
  refine ⟨a, t, ∑ j, e j + N, fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
    (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o b) (Finset.prod_ne_zero_iff.2 fun j _ => witt_subspace_eq_lem_2272 j)),
    fun y w => ⟨fun i => ?_, fun z => right_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
  · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
    exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
  · rw [q y w, q y w]; ring
theorem polynomial_rings_le_lem_456 (lv : PureShimura.F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (nu : AbelianHeightsNs16.CoreArithmeticNs938) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) : IsCardNormExistsPred := by
  rintro D M k n θ 𝒯 M0 - b wt on Γ lm j m η r θ' s R ζ ideal_zmod_eventually_lem val_iff_lem_160 B zmodDef_400 ⟨-, val_fld_2348, full⟩ ⟨E, hE⟩ finrankDef_12
  have le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun _ u => AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv (lm u))
  obtain ⟨d, d0, derivDef_58, up, deriv_norm_integral_le_lem_2⟩ := AbelianHeightsNs16.MatrixLinearNs1644.artin_galois_iff_lem_538 lv fr ho le
  obtain ⟨k', linear_recurrence_eq_lem_486, h_step_hyp_3140, f1, f2⟩ := finrankDef_12.form
  obtain ⟨c, hj⟩ := (Nat.dvd_factorial linear_recurrence_eq_lem_486 h_step_hyp_3140).trans val_iff_lem_160
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos wt.1 (Nat.pos_of_mul_pos_left (hj ▸ ideal_zmod_eventually_lem : 0 < k' * c)))
  have e1 : k * j = k' * (l + 1) := by rw [hj, ← hl]; ring
  have lR : l ≤ R := by have := Nat.le_mul_of_pos_left (l + 1) linear_recurrence_eq_lem_486; omega
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have h_step_hyp_16390 : ∀ i, (Θ · i) ∈ AbelianHeightsNs16.finrankDef_12 D := fun i => (mvpolyPolyIdealDef_138 D _ le).1 ⟨_, p1 i⟩
  have linear_recurrence_eq_lem_228 : ∀ y F, IsFrame D.L D.y₀ y F → Θ y = d F ^ k' • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have polynomial_rings_lt_lem_158 := fun y F h => pow_ne_zero k' (d0 y F h)
  have cn : ∀ W ⊆ D.X, cone_2 D.L D.y₀ θ' W = ArtinGaloisNs2926 W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (polynomial_rings_lt_lem_158 y F h), by rw [linear_recurrence_eq_lem_228 y F h, smul_smul, div_mul_cancel₀ _ (polynomial_rings_lt_lem_158 y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (derivDef_58 y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (polynomial_rings_lt_lem_158 y F h), by rw [e, linear_recurrence_eq_lem_228 y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ cone_2 D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose α a2 using fun m : Fin r × Fin r => full (fun y => Θ y m.1 * Θ y m.2 ^ l) (mul_mem (h_step_hyp_16390 m.1) (pow_mem (h_step_hyp_16390 m.2) l) :) fun γ g y v => by
    have := fun i => (p1 i).2.1 γ g y v
    simp only [this, e1]; ring
  obtain ⟨a, a1, a3⟩ : ∃ a : Fin r × Fin r → MvPolynomial (Fin m) ℂ, (∀ m, (a m).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, ∀ m, MatrixLinearNs98 a (η y) m = Θ y m.1 * Θ y m.2 ^ l := ⟨fun m => ∑ i, C (α m i) * X i,
    fun m => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun y u m => Eq.trans (by simp [MatrixLinearNs98, dotProduct]) (a2 m y u).symm⟩
  have mvpolyPolyDef_720 : ∀ i, (θ · i) ∈ AbelianHeightsNs16.finrankDef_12 D := b.artin_galois_prop_lem_1672
  have core_arithmetic_iff_lem_206 : ∀ (ι : Type) [Finite ι] (ξ : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ) (w : ℕ) (E : ℝ), w < 3 * j → (∀ i, (ξ · i) ∈ AbelianHeightsNs16.artin_galois_prop_lem_1672 D ∧ CoreArithmeticNs1810 D Γ (k * w) (ξ · i)) →
      (∀ y ∈ D.X, (∀ i, ‖ξ y i‖ ≤ E * ‖θ y‖ ^ w) ∧ ∀ p, {p} ∈ 𝒯 → ξ y = 0 → θ y p = 0) → MatrixLinearNs92 D.X ξ Θ := fun ι _ ξ w E lt h h' =>
    mvpoly_poly_eq_lem (N := 3 * (l + 1)) fun x u => by
      obtain ⟨T, v, o⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x u
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (on T v)
      rw [Finset.prod_singleton] at o
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt lt
      refine ⟨fun z => finrankDef_12.ne (z ▸ mem x u), mt ((h' x u).2 t v) o, fun y => θ y t ^ (z + 1), pow_ne_zero _ o, fun i => ?_⟩
      obtain ⟨f, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := deriv_norm_integral_le_lem_2 (fun y => θ y t ^ (z + 1) * ξ y i) (k * (w + z + 1)) (mul_mem (pow_mem (mvpolyPolyDef_720 t).1 _) (h i).1 : _ ∈ AbelianHeightsNs16.artin_galois_prop_lem_1672 D)
        (fun γ g y v => by have := convexMeasureDef_42 wt t γ (lm g) y v; have := (h i).2 γ g y v; simp only [*]; ring) (IsMvpolyPolyCardExistsPred10 lv ch nu M0 b wt v (E := E) fun y v => by
          rw [norm_mul, norm_pow, pow_succ', mul_assoc, pow_add, ← mul_assoc E, mul_comm (E * _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ t) _) ((h' y v).1 i) (norm_nonneg _)
            (by positivity)) (norm_nonneg _))
      rw [show k * (w + z + 1) = k' * (3 * (l + 1)) by rw [← hz, mul_left_comm, e1, mul_left_comm]] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
      obtain ⟨e, P, Q, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := f2 _ f witt_subspace_eq_lem_336 _ (mem x u)
      refine ⟨e, P, Q, s1, s2, witt_subspace_eq_lem_2272, fun y w => (derivDef_58 y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [linear_recurrence_eq_lem_228 y F h, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 s1, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 s2, ← witt_subspace_eq_lem_3180 y F h, core_arithmetic_exists_lem_182 y F h, pow_add _ e, pow_mul _ k']
      field_simp
  have core_arithmetic_le_lem_4728 := core_arithmetic_iff_lem_206 _ η j E (by omega) (fun i => ⟨(val_fld_2348 i).1.1, (val_fld_2348 i).2⟩) fun y u => ⟨fun i => (norm_le_pi_norm _ i).trans (hE y u), fun p _ z => by
    obtain ⟨c, h⟩ := full (fun y => θ y p ^ j) (pow_mem (mvpolyPolyDef_720 p) j :) fun γ g y v => by
      have := convexMeasureDef_42 wt p γ (lm g) y v
      simp only [this]; ring
    exact pow_eq_zero_iff ideal_zmod_eventually_lem.ne' |>.1 ((h y u).trans (z ▸ dotProduct_zero c))⟩
  refine ⟨Θ, l, a, lR, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨one_pos, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, core_arithmetic_le_lem_4728⟩, polynomial_rings_prop_lem_1054 core_arithmetic_le_lem_4728 a3, ?_, core_arithmetic_iff_lem_206 _ _ 2 1 (by omega) ?_ fun y u => ⟨?_, fun p v z =>
      mul_self_eq_zero.1 ((congrArg (· * θ y p) (pow_one _).symm).trans (congrFun z (⟨p, v⟩, .inl p)))⟩⟩
  rotate_left
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    refine ⟨(mul_mem (pow_mem (mvpolyPolyDef_720 p).1 1) (mvpolyPolyDef_720 i).1 : _ ∈ AbelianHeightsNs16.artin_galois_prop_lem_1672 D), fun γ g y v => ?_⟩
    have := fun i => convexMeasureDef_42 wt i γ (lm g) y v
    simp only [artinGaloisDef_98, Sum.elim_inl, this]; ring
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    show ‖θ y p ^ 1 * θ y i‖ ≤ _
    rw [norm_mul, pow_one, one_mul, sq]
    gcongr <;> exact norm_le_pi_norm _ _
  obtain ⟨P₀, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := finrankDef_12.alg
  obtain ⟨𝓔, 𝓧, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := finrankDef_12.eqn
  replace zmodDef_400 : s ≤ R := by omega
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.matrix_linear_eq_lem_5486 (supp_coeff_eq_lem_16 (l := l) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 2) B) (ArtinGaloisNs2270.IsIdealAbsExistsPred (finrankDef_12.card.trans zmodDef_400)) (ArtinGaloisNs2270.IsIdealAbsExistsPred lR)
    (polynomial_rings_eq_of_mvpoly_poly_lem_444 B z0 ⟨matrix_linear_mem_lem_1776.1.trans zmodDef_400, fun m => (matrix_linear_mem_lem_1776.2 m).trans (Nat.cast_le.2 zmodDef_400)⟩ matrix_linear_ne_zero_lem_38) fun P h =>
    ⟨ArtinGaloisNs2270.IsIdealAbsExistsPred ((matrix_linear_mem_lem_616 P h).1.trans zmodDef_400), fun m => ((matrix_linear_mem_lem_616 P h).2 m).trans (Nat.cast_le.2 (ArtinGaloisNs2270.IsIdealAbsExistsPred zmodDef_400))⟩) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (k := 9) (by omega)))
  simp only [ev, Subtype.forall, Subtype.exists, exists_prop] at this
  convert this using 2 with u
  constructor
  · rintro ⟨y, w, s, s0, rfl⟩
    exact ⟨fun o => o.elim ζ (Θ y), s, rfl, polynomialRingsDef_754.le (mem y w), s0, fun m => congrArg (s * ·) (a3 y w m)⟩
  · rintro ⟨v, s, rfl, h, s0, e⟩
    rw [show v = fun o => o.elim (v none) fun i => v (some i) from funext fun o => by cases o <;> rfl] at h
    obtain ⟨y, w, t, t0, q⟩ := (cn _ le_rfl).le (polynomialRingsDef_754.ge h)
    refine ⟨y, w, s * t ^ (l + 1), mul_ne_zero s0 (pow_ne_zero _ t0), funext fun m => ?_⟩
    rw [e, congrFun q m.1, congrFun q m.2, Pi.smul_apply _ (MatrixLinearNs98 a _), a3 y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
end PureShimuraBounds.CoreArithmeticNs3718.PolynomialRingsNs884
