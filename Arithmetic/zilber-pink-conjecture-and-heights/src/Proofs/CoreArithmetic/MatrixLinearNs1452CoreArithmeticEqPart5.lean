import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLe206
import Proofs.ArtinGalois.ArtinGaloisNs1064LinearRecurrenceNat
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open ArtinGaloisNs1064 (IsAbsIffPred30 ConvexMeasureNs1968)
variable {ν μ : Fin l → ℤ} {Λ : ArtinGaloisFramesNs l} {g g' : CoreArithmeticNs1920 n R} {A : Subring R} {ϖ : Rˣ}

theorem core_arithmetic_eq_lem_15172 (ν) (ϖ : Rˣ) : H.tensorPower (-ν) ϖ * H.tensorPower ν ϖ = 1 := mul_eq_one_comm.1 (MatrixLinearNs2.combinatorics_graph_eq_lem_540 ν ϖ)
theorem abs_iff_lem_44 : IsAbsIffPred30 H Λ A ϖ ν g ↔ g ∈ G H Λ A ∧ ∃ y ∈ G H Λ A, g * H.tensorPower ν ϖ = H.tensorPower ν ϖ * y := and_congr_right fun _ =>
  ⟨fun h => ⟨_, h, by rw [← mul_assoc, ← mul_assoc, MatrixLinearNs2.combinatorics_graph_eq_lem_540, one_mul]⟩, fun ⟨y, a, b⟩ => by rwa [mul_assoc, b, ← mul_assoc, core_arithmetic_eq_lem_15172, one_mul]⟩
variable (H Λ A ϖ ν) in
def MatrixLinearNs2890 : Submonoid (CoreArithmeticNs1920 n R) where
  carrier := {g | IsAbsIffPred30 H Λ A ϖ ν g}
  one_mem' := abs_iff_lem_44.2 ⟨one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := fun a b => let ⟨a1, _, a2, a3⟩ := abs_iff_lem_44.1 a; let ⟨mvpoly_poly_eq_lem_1986, _, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := abs_iff_lem_44.1 b
    abs_iff_lem_44.2 ⟨mul_mem a1 mvpoly_poly_eq_lem_1986, _, mul_mem a2 polynomial_rings_eq_lem_4406, by rw [mul_assoc, polynomial_rings_eq_lem_3516, ← mul_assoc, a3, mul_assoc]⟩
theorem core_arithmetic_mem_lem_1300 {i} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) (hb : (ϖ ^ (-(H.wt i ⬝ᵥ ν)) : Rˣ) * a ∈ A) :
    x H i a ∈ MatrixLinearNs2890 H ν Λ A ϖ := ⟨matrix_linear_le_lem_2054 hi h ha, by rw [matrix_linear_eq_zero_lem_672, mul_assoc, core_arithmetic_eq_lem_15172, mul_one, dotProduct_neg]; exact matrix_linear_le_lem_2054 hi h hb⟩
theorem core_arithmetic_le_lem_4542 : G H (polynomial_rings_eq_lem_776 Λ ν) A ≤ MatrixLinearNs2890 H ν Λ A ϖ := fun _ h =>
  abs_iff_lem_44.2 ⟨matrix_linear_le_lem_906 inf_le_left h, _, matrix_linear_le_lem_906 inf_le_left h, MatrixLinearNs2.matrix_exists_lem_138 h (fun _ a => a.2) ϖ⟩
theorem core_arithmetic_exists_lem_374 (h : ϖ.1 ∈ A) {ρ} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ -ν) : CoreArithmeticNs3786 H Λ A ρ ≤ MatrixLinearNs2890 H ν Λ A ϖ :=
  core_arithmetic_le_lem_1444 fun i a b _ c => core_arithmetic_mem_lem_1300 a b.1 c (mul_mem (MatrixLinearNs2.core_arithmetic_iff_lem_958 h (dotProduct_neg (H.wt i) ν ▸ r i b.2)) c)
theorem ArtinGaloisNs636.core_arithmetic_exists_lem_810 (γ : ArtinGaloisNs636 H R) (h : g ∈ MatrixLinearNs2890 H ν Λ A ϖ) : ∃ g' ∈ MatrixLinearNs2890 H ν Λ A ϖ, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨a1, y, a2, a3⟩ := abs_iff_lem_44.1 h
  obtain ⟨g', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := γ.matrix_linear_exists_lem_162 a1
  obtain ⟨y', c1, c2, -⟩ := γ.matrix_linear_exists_lem_162 a2
  exact ⟨g', abs_iff_lem_44.2 ⟨mvpoly_poly_eq_lem_1986, y', c1, by rw [← mul_one (g' * _), ← c2, mul_assoc, ← mul_assoc _ y, ← a3, mul_assoc, ← mul_assoc, polynomial_rings_eq_lem_3516, one_mul]⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩
theorem MatrixLinearNs2206.core_arithmetic_le_lem_4974 [IsLocalRing A] (γ : MatrixLinearNs2206 H A) (δ : CoreArithmeticNs654 H A) (h : ϖ.1 ∈ A) (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A)
    (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : ConvexMeasureNs1968 H Λ A ϖ μ g) :
    ∃ μ', CoreArithmeticNs3204 H Λ μ μ' ∧ ∃ k ∈ MatrixLinearNs2890 H ν Λ A ϖ, ∃ k' ∈ G H Λ A, g = k * H.tensorPower μ' ϖ * k' := by
  obtain ⟨_, linear_recurrence_eq_lem_476, k', linear_recurrence_eq_lem_500, rfl⟩ := hg
  obtain ⟨k, linear_recurrence_eq_lem_486, rfl⟩ := MatrixLinearNs2.matrix_exists_lem_8 γ.two linear_recurrence_eq_lem_476
  obtain ⟨ρ, r1, r2, -⟩ := γ.submodule_eq_lem_354.refine (-ν)
  obtain ⟨η, e1, e2, -⟩ := γ.submodule_eq_lem_354.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, witt_subspace_eq_lem_2272⟩, y, core_arithmetic_le_lem_1694, v, v1, y2, rfl⟩ := γ.matrix_exists_lem_220 δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) linear_recurrence_eq_lem_486
  obtain ⟨μ', hμ⟩ := MatrixLinearNs2.det_sum_exists_lem w μ
  obtain ⟨-, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := abs_iff_lem_44.1 (mul_mem (Submonoid.mem_comap.1 (γ.card_eq_lem_12 δ (IsLocalRing.residue A) (M := (MatrixLinearNs2890 H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (matrix_eq_lem_446 A.subtype γ.two i c ▸ core_arithmetic_mem_lem_1300 a b c.2 (by
      have := mul_mem (MatrixLinearNs2.core_arithmetic_iff_lem_958 h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => core_arithmetic_le_lem_4542 (MatrixLinearNs2.matrix_linear_mem_lem_1398 γ.two (matrix_linear_ne_zero_lem_222 a))) core_arithmetic_le_lem_1694 y2)) (core_arithmetic_exists_lem_374 h e2 (MatrixLinearNs2.matrix_mem_lem_128 γ.two v1)))
  refine ⟨μ', ⟨_, witt_subspace_eq_lem_2272, hμ⟩, _, core_arithmetic_exists_lem_374 h r2 (MatrixLinearNs2.matrix_mem_lem_128 γ.two u1), _, mul_mem (mul_mem (MatrixLinearNs2.matrix_linear_mem_lem_1398 γ.two s1) matrix_linear_mem_lem_1776) linear_recurrence_eq_lem_500, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), matrix_linear_ne_zero_lem_38, ← mul_assoc, mul_assoc _ _ (H.tensorPower μ ϖ),
    (matrix_eq_lem_162 A.subtype s2).tensorPower hμ]
  simp only [mul_assoc]

theorem ConvexMeasureSitesNs2.le {c c' : ℕ} (h : ConvexMeasureSitesNs2 c' A) (e : c ≤ c') : ConvexMeasureSitesNs2 c A := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial e
  exact ⟨b * d, mul_mem h1 (natCast_mem A d), by rw [← h2, hd]; push_cast; ring⟩
theorem core_arithmetic_eq_lem_2608 (matrix_linear_le_lem_378 : IsArtinGaloisLtPred84) : ArtinGaloisNs1064.IsDiffDerivInjEventuallyPred := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.submoduleZmodDef_2
  obtain ⟨c', -, h2⟩ := matrix_linear_le_lem_378 n l H σ
  refine ⟨c + c', by omega, fun Λ F _ O ϖ val_iff_lem_160 ok μ ν b m abelianHeightsDef_260 complexAnalyticDef_38 => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.tensor_liouville_prop_lem_2
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, ConvexMeasureNs1968 H Λ O.toSubring ϖ ν (H.tensorPower ν' ϖ) → CoreArithmeticNs3204 H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, ConvexMeasureNs1968 H Λ O.toSubring ϖ ν g → ∃ η, CoreArithmeticNs3204 H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        ConvexMeasureNs1968 H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, linear_recurrence_eq_lem_486, k', linear_recurrence_eq_lem_500, rfl⟩
      obtain ⟨η, a, d⟩ := σ.matrix_linear_prop_of_mvpoly_poly_lem_2 Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.core_arithmetic_exists_lem_1286 a
      obtain ⟨s', witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, -⟩ := γ'.matrix_linear_exists_lem_162 s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, MatrixLinearNs2.val_le_lem_114 q z⟩, _, mul_mem linear_recurrence_eq_lem_486 s1, _,
        mul_mem witt_subspace_eq_lem_2272 linear_recurrence_eq_lem_500, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, witt_subspace_eq_lem_3180, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.tensorPower ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ val_iff_lem_160 (ok.le le_add_self) _ (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := val_iff_lem_160
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.core_arithmetic_le_lem_4974 (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, polynomial_rings_le_lem_1128⟩ := nb (-ν) _ complexAnalyticDef_38
  have linear_recurrence_eq_lem_476 : H.tensorPower ν ϖ * k * H.tensorPower (-ν) ϖ ∈ MatrixLinearNs2890 H ν Λ O.toSubring ϖ :=
    abs_iff_lem_44.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, core_arithmetic_eq_lem_15172, mul_one]⟩
  obtain ⟨r, r1, r2, matrix_linear_le_lem_238⟩ := γ'.core_arithmetic_exists_lem_810 linear_recurrence_eq_lem_476
  have polynomial_rings_le_lem_1056 : r * b * H.tensorPower ν ϖ = H.tensorPower (ν + μ') ϖ * y := by
    rw [← core_arithmetic_eq_lem_15122, ← one_mul (_ * y), ← matrix_linear_le_lem_238, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.tensorPower (-ν) ϖ), ← mul_assoc (H.tensorPower (-ν) ϖ),
      core_arithmetic_eq_lem_15172, one_mul, mul_assoc _ k, ← mul_assoc k, ← polynomial_rings_le_lem_1128, ← mul_assoc (H.tensorPower ν ϖ), ← mul_assoc (H.tensorPower ν ϖ), MatrixLinearNs2.combinatorics_graph_eq_lem_540, one_mul]
  obtain ⟨μ'', mvpoly_poly_eq_lem_1986, t, polynomial_rings_eq_lem_4406, z, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, linear_recurrence_eq_lem_486, k', linear_recurrence_eq_lem_500, rfl⟩ := abelianHeightsDef_260
    exact ⟨_, mul_mem r1.1 linear_recurrence_eq_lem_486, k', linear_recurrence_eq_lem_500, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ MatrixLinearNs2890 H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.tensorPower η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.tensorPower ν ϖ = H.tensorPower (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.core_arithmetic_exists_lem_810 p
    obtain ⟨-, y', core_arithmetic_le_lem_1694, y2⟩ := abs_iff_lem_44.1 t1
    refine ⟨_, mul_mem core_arithmetic_le_lem_1694 a3, ?_⟩
    rw [sub_eq_neg_add, ← core_arithmetic_eq_lem_15122, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← polynomial_rings_le_lem_1056, e]
    simp only [← mul_assoc t', ← mul_assoc (H.tensorPower (-η) ϖ), t2, core_arithmetic_eq_lem_15172, one_mul]
  obtain ⟨y', core_arithmetic_le_lem_1694, y2⟩ := q polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690
  obtain ⟨y'', h_val_hyp_172, IsWittSubspaceLtPred50, -⟩ := γ'.matrix_linear_exists_lem_162 core_arithmetic_le_lem_1694
  obtain ⟨s, s1, s2⟩ := γ.core_arithmetic_exists_lem_1286 (σ.core_arithmetic_prop_lem_2010 (Λ := Λ) (ν := ν + μ') (σ.core_arithmetic_eq_lem_20692 (p := (· ≤ 1)) a1.symm m1) (σ.core_arithmetic_eq_lem_20692 (p := (· ≤ 1)) mvpoly_poly_eq_lem_1986.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, polynomial_rings_eq_lem_3516, y'', h_val_hyp_172, by rw [y2, mul_assoc, IsWittSubspaceLtPred50, mul_one]⟩))
  obtain ⟨s', witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, -⟩ := γ'.matrix_linear_exists_lem_162 (matrix_linear_le_lem_906 inf_le_left s1)
  have core_arithmetic_le_lem_4402 : r * b = t * s * H.tensorPower μ' ϖ * (s' * z) := by rw [polynomial_rings_exists_lem_690, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, witt_subspace_eq_lem_3180, one_mul]
  have val_fld_2500 := mul_mem polynomial_rings_eq_lem_4406 (core_arithmetic_le_lem_4542 s1)
  exact ⟨μ', _, _, _, γ.core_arithmetic_exists_lem_1286 a1, linear_recurrence_eq_lem_476, val_fld_2500, abs_iff_lem_44.2 ⟨mul_mem witt_subspace_eq_lem_2272 polynomial_rings_eq_lem_3516, by simpa only [add_sub_cancel_right] using q val_fld_2500 core_arithmetic_le_lem_4402⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← core_arithmetic_le_lem_4402, ← mul_assoc, r2, one_mul]⟩

open Polynomial in
theorem core_arithmetic_eq_lem_11056 (combinatorics_graph_eq_lem_3268 : IsMatrixLinearExistsPred376) : ArtinGaloisNs1064.IsPolyNatDegExistsPred := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.submoduleZmodDef_2
  obtain ⟨c', -, h2⟩ := combinatorics_graph_eq_lem_3268 n l H σ
  refine ⟨c + 2 * c', by omega, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have wittSubspaceDef_836 : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : CoreArithmeticNs1920 n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ MatrixLinearNs2890 H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, core_arithmetic_le_lem_4542 (matrix_linear_ne_zero_lem_222 ?_)⟩
    exact (polynomial_rings_le_lem_1844 fun ν u a b => Submonoid.mem_comap.2 (convex_measure_eq_of_matrix_lem_154 C ν u ▸ matrix_linear_ne_zero_lem_494 ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, matrix_eq_lem_446 _ t2, polynomial_rings_eq_lem_4406]; simp [mul_assoc], by rw [map_mul, matrix_eq_lem_446 _ t2, polynomial_rings_eq_lem_3516]; simp [matrix_linear_ne_zero_lem_14],
      mul_mem (core_arithmetic_mem_lem_1300 p1 p2 (mul_mem (cm _ core_arithmetic_ne_zero_lem_70) wittSubspaceDef_836) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ matrix_linear_le_lem_512) wittSubspaceDef_836)) polynomial_rings_exists_lem_690⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : CoreArithmeticNs1920 n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, deriv_coeff_nat_deg_eq_lem_10, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := mvpoly_poly_eq_lem_1986 a j
    rw [List.length_cons]; omega

end PureShimura.MatrixLinearNs1452
