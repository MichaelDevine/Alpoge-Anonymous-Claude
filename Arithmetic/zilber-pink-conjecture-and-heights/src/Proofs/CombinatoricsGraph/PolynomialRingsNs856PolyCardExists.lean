import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs856Mem

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs856
open MatrixLinearNs2372.CurveReduction PureShimura.N PureShimuraBounds.PolynomialRingsNs768
open CoreArithmeticNs1418 (E core_arithmetic_le_lem_4468 abs_le_lem_1444 core_arithmetic_le_lem_5820 ContainsSpecialLinear)
attribute [local irreducible] CoreArithmeticNs1418.E
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n X Y : ℕ}

def IsPolyCardExistsPred (x : Fin n → K) (Φ : Finset K) (Y : ℕ) : Prop := ∃ (Ψ B : Finset K) (N A : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧
  (0 < A ∧ N ≤ Y ∧ A ≤ Y ∧ Ψ.card ≤ Y) ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ CoreArithmeticNs3798 x ψ Y) ∧ (∀ b ∈ B, CoreArithmeticNs3798 x b Y) ∧
    ∀ a, ∃ t, CombinatoricsGraphNs618 x Ψ B N a t ∧ ∀ i, CoreArithmeticNs3798 t (A * x i) Y
section
open Polynomial
theorem card_exists_lem_10 {x : Fin n → K} {φ : K} (h : CoreArithmeticNs3798 x φ X) : ∃ s : Finset K, s.card ≤ X ∧ (∀ r ∈ s, CoreArithmeticNs3798 x r X) ∧
    ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L), (∀ i, ι (j (x i)) = j (x i)) → ∃ r ∈ s, j r = ι (j φ) := by
  classical
  obtain ⟨P, mvpolyPolyDef_182, e⟩ := h
  have p0 := (mvpolyPolyDef_182.1.map (mvpolyPolyDef_146 x)).ne_zero
  obtain ⟨s, s1, s2⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem mvpolyPolyDef_182 x
  refine ⟨s, s1, fun r hr => ⟨P, mvpolyPolyDef_182, (s2 r).1 hr⟩, fun L _ j ι hι => ?_⟩
  have z : ((P.map (mvpolyPolyDef_146 x)).map j).IsRoot (ι (j φ)) := by
    have := congrArg ((ι : L →+* L).comp j) e
    rwa [hom_eval₂, map_zero, show ((ι : L →+* L).comp j).comp (mvpolyPolyDef_146 x) = j.comp (mvpolyPolyDef_146 x) from RingHom.ext
      (artin_galois_mem_of_mvpoly_poly_lem_90 (((ι : L →+* L).comp j).eqLocus j) hι), ← eval_map, ← Polynomial.map_map] at this
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot p0 z
  exact ⟨r, (s2 r).2 ((eval_map _ _).symm.trans ((isRoot_map_iff j.injective).1 (hr ▸ z))), hr⟩

theorem card_exists_of_mvpoly_poly_lem_2 {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) {F : MvPolynomial (Fin (n + 1)) ℤ} (artinGaloisDef_144 : F ≠ 0) (hX : ContainsSpecialLinear X)
    (prop_fld_2348 : n + 1 ≤ X) (hF : PolynomialRingsNs220.PolynomialRingsNs8 F X) : ∃ (x' : Fin n → K) (P : Finset K) (y : K) (N : ℕ) (S : Multiset K) (μ : ℕ) (ν : ℤ) (k : ℕ), 0 < N ∧
      (N ≤ E 5 X ∧ P.card ≤ E 5 X ∧ ∀ i, CoreArithmeticNs3798 (fun o : Option (Fin n) => o.elim y x') (μ * x i) (E 5 X)) ∧
      (∀ i, CoreArithmeticNs3798 x (x' i) (E 5 X)) ∧ CoreArithmeticNs3798 x y (E 5 X) ∧ y ∈ P ∧ (∀ p ∈ P, p ≠ 0 ∧ CoreArithmeticNs3798 x' (p - y) (E 5 X)) ∧
      (∀ A : Subring K, (∀ i, x' i ∈ A) → y ∈ A → (N : K)⁻¹ ∈ A → ∀ i, x i ∈ A) ∧ (∀ p ∈ S, p ∈ P) ∧ μ ∣ N ∧ ν ∣ N ∧
      (μ : ℤ) ^ k * mvpolyPolyDef_146 x F = ν * S.prod := by
  classical
  obtain ⟨c, ν, Q, h_lt_hyp_206, hc, hd, dX, hl, hQ, ev⟩ := PolynomialRingsNs220.wittSubspaceDef_454 ArtinGaloisNs678.submoduleAbsDef_2 CoreArithmeticNs186.wittSubspaceDef_454 artinGaloisDef_144 hF
  replace ev := ev K (fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0)
  simp only [sub_add_cancel] at ev
  have c0 : (c 0 : K) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  replace hQ : ∀ k, PolynomialRingsNs220.PolynomialRingsNs8 (Q.coeff k) (E 1 X) := fun k => PolynomialRingsNs220.polynomial_rings_eq_lem_1320 (hQ k) (abelian_heights_eq_lem_14 hX)
  have h1 := hX.E 1
  have h2 := h1.E 1
  have h3 := h2.E 1
  have l1 := core_arithmetic_le_lem_4468 1 X
  have sqrtNormIntegralDef := core_arithmetic_le_lem_4468 1 (E 1 X)
  have core_arithmetic_le_lem_1308 := core_arithmetic_le_lem_4468 1 (E 1 (E 1 X))
  have core_arithmetic_le_lem_6338 : E 1 (E 1 (E 1 (E 1 (E 1 X)))) ≤ E 5 X := by simp only [abs_le_lem_1444]; rfl
  have core_arithmetic_le_lem_2090 : E 1 (E 1 (E 1 X)) ≤ E 5 X := ((core_arithmetic_le_lem_4468 1 _).trans (core_arithmetic_le_lem_4468 1 _)).trans core_arithmetic_le_lem_6338
  have mvpoly_poly_coeff_le_lem_128 : ∀ i, c i ≤ E 1 (E 1 X) := fun i => (le_trans (hc i).2 (abelian_heights_eq_lem_14 hX)).trans sqrtNormIntegralDef
  have h_le_hyp_15266 : ν.natAbs ≤ E 1 (E 1 X) := le_trans (PolynomialRingsNs220.polynomial_rings_le_of_mvpoly_poly_lem_194 (hl ▸ hQ _)) (abelian_heights_eq_lem_14 h1)
  have c1 := mvpoly_poly_coeff_le_lem_128 0
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, ∀ i, x' i = c 0 * x i.succ - c i.succ * x 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, CoreArithmeticNs3798 x' (c 0 * (x i - c i * (x 0 / c 0))) (E 1 (E 1 X)) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mul_div_cancel₀ _ c0, sub_self, mul_zero]
      exact polynomial_rings_le_lem_1154 h2
    · rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ c0, ← hx']
      exact polynomial_rings_eq_lem_2122 h2 i
  have lc : mvpolyPolyDef_146 (fun i => x i - c i * (x 0 / c 0)) Q.leadingCoeff = ν := by rw [leadingCoeff, hd, hl, eq_intCast, map_intCast]
  have hr : ∀ ρ ∈ (Q.map (mvpolyPolyDef_146 fun i => x i - c i * (x 0 / c 0))).roots,
      CoreArithmeticNs3798 x' (c 0 ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred (E 1 (E 1 X)) * (ν * ρ)) (E 1 (E 1 (E 1 X))) := fun ρ h => polynomial_rings_le_lem_176 _ _ K x' _ _ _ _ h2 (by rw [Fintype.card_fin]; omega)
    (hc 0).1 c1 hw (lc ▸ lead h1 (by omega) hQ ((eval_map _ ρ).symm.trans (isRoot_of_mem_roots h)))
  have matrixLinearDef_836 := (card_roots' (Q.map (mvpolyPolyDef_146 fun i => x i - c i * (x 0 / c 0)))).trans (natDegree_map_le.trans (hd.le.trans dX))
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map_of_leadingCoeff_ne_zero _
    (lc ▸ Int.cast_ne_zero.2 h_lt_hyp_206), lc] at ev
  generalize (Q.map (mvpolyPolyDef_146 fun i => x i - c i * (x 0 / c 0))).roots = Z at hr ev matrixLinearDef_836
  obtain ⟨M, core_arithmetic_le_lem_5014⟩ : ∃ M, M = c 0 ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred (E 1 (E 1 X)) * (ν * ν).natAbs := ⟨_, rfl⟩
  have M0 : 0 < M := core_arithmetic_le_lem_5014 ▸ mul_pos (pow_pos (hc 0).1 _) (Int.natAbs_pos.2 (mul_ne_zero h_lt_hyp_206 h_lt_hyp_206))
  have MX : M * c 0 * ν.natAbs ≤ E 1 (E 1 (E 1 X)) := by rw [core_arithmetic_le_lem_5014, Int.natAbs_mul]; exact abelian_heights_eq_lem_14 h2
  have MatrixLinearNs328 : M ≤ E 1 (E 1 (E 1 X)) := by rw [core_arithmetic_le_lem_5014, Int.natAbs_mul]; exact abelian_heights_eq_lem_14 h2
  have hM : (M : K) = c 0 ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred (E 1 (E 1 X)) * (ν * ν) := by
    rw [core_arithmetic_le_lem_5014, Nat.cast_mul, Nat.cast_pow, ← Int.cast_natCast (Int.natAbs _), Int.natAbs_of_nonneg (mul_self_nonneg ν), Int.cast_mul]
  have ln : ∀ {τ : Type} [Fintype τ] {T : τ → K} {a b z : K} (u v : ℤ), CoreArithmeticNs3798 T a (E 1 (E 1 (E 1 X))) → CoreArithmeticNs3798 T b (E 1 (E 1 (E 1 X))) →
      u.natAbs ≤ E 1 (E 1 (E 1 X)) → v.natAbs ≤ E 1 (E 1 (E 1 X)) → z = u * a - v * b → CoreArithmeticNs3798 T z (E 5 X) :=
    fun u v a b c d e => e ▸ (a.matrix_linear_prop_of_mvpoly_poly_lem_16 h3 b u v c d).mono core_arithmetic_le_lem_6338
  have m0 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have MatrixLinearNs996 : 0 < M * c 0 * ν.natAbs := mul_pos (mul_pos M0 (hc 0).1) (Int.natAbs_pos.2 h_lt_hyp_206)
  refine ⟨x', insert (M * x 0) (Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ)).toFinset, M * x 0, _,
    Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ), M * c 0, ν, Z.card, MatrixLinearNs996, ⟨MX.trans core_arithmetic_le_lem_2090, (Finset.card_insert_le _ _).trans
      ((Nat.succ_le_succ ((Multiset.toFinset_card_le _).trans ((Multiset.card_map _ _).trans_le matrixLinearDef_836))).trans
        (le_trans (abelian_heights_eq_lem_14 (a := X + 1) hX) (by omega))), Fin.cases (ln (c 0) 0 (polynomial_rings_eq_lem_2122 h3 none) (polynomial_rings_le_lem_1154 h3) (c1.trans core_arithmetic_le_lem_1308) (Nat.zero_le _)
          (by simp only [Option.elim]; push_cast; ring)) fun i => ln M (-c i.succ) (polynomial_rings_eq_lem_2122 h3 (some i)) (polynomial_rings_eq_lem_2122 h3 none) MatrixLinearNs328
            ((Int.natAbs_neg _).trans_le ((mvpoly_poly_coeff_le_lem_128 _).trans core_arithmetic_le_lem_1308)) (by simp only [Option.elim, hx']; push_cast; ring)⟩,
    fun i => ln (c 0) (c i.succ) (polynomial_rings_eq_lem_2122 h3 _) (polynomial_rings_eq_lem_2122 h3 _) (c1.trans core_arithmetic_le_lem_1308) ((mvpoly_poly_coeff_le_lem_128 _).trans core_arithmetic_le_lem_1308) (by rw [hx']; simp; rfl),
    ln M 0 (polynomial_rings_eq_lem_2122 h3 0) (polynomial_rings_le_lem_1154 h3) MatrixLinearNs328 (Nat.zero_le _) (by simp),
    Finset.mem_insert_self _ _, fun p hp => ?_, fun A a b d => ?_, fun p h => Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 h),
    dvd_mul_right _ _, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)), ?_⟩
  · obtain rfl | hp := Finset.mem_insert.1 hp
    · exact ⟨mul_ne_zero m0 (hx.ne_zero 0), by rw [sub_self]; exact polynomial_rings_le_lem_1154 (hX.E 5)⟩
    obtain ⟨ρ, h, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hp)
    refine ⟨mul_ne_zero (mul_ne_zero m0 c0) fun e => (mvpoly_poly_val_eq_lem hx).matrix_linear_ne_zero_of_matrix_lem_2 artinGaloisDef_144 (ev.symm.trans (mul_eq_zero_of_right _
      (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ρ, h, e⟩)))), ?_⟩
    refine ln 0 (c 0 * ν) (hr ρ h) (hr ρ h) (Nat.zero_le _) (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact abelian_heights_eq_lem_14 h2) ?_
    rw [hM]
    push_cast
    field_simp
    ring
  · have x0 : x 0 ∈ A := inv_mul_cancel_left₀ m0 (x 0) ▸ mul_mem (polynomial_rings_mem_lem_386 d MatrixLinearNs996 ((dvd_mul_right _ _).mul_right _)) b
    refine Fin.cases x0 fun i => inv_mul_cancel_left₀ c0 (x i.succ) ▸ mul_mem (polynomial_rings_mem_lem_386 d MatrixLinearNs996 ((dvd_mul_left _ _).mul_right _)) ?_
    exact sub_add_cancel (c 0 * x i.succ) (c i.succ * x 0) ▸ add_mem (hx' i ▸ a i) (mul_mem (natCast_mem _ _) x0)
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, artin_galois_iff_of_mvpoly_poly_lem_54, ← ev]
    push_cast
    ring

end

theorem combinatorics_graph_prop_of_card_lem_28 {x : Fin n → K} {Φ : Finset K} (hX : ContainsSpecialLinear X) (l : E 1 (E 1 (E 1 X)) ≤ Y)
    (H : ∀ F, F ≠ 0 → PolynomialRingsNs220.PolynomialRingsNs8 F (E 1 (E 1 X)) → IsPolyCardExistsPred x {mvpolyPolyDef_146 x F} Y) (h_step_hyp_57142 : Φ.card ≤ X) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ CoreArithmeticNs3798 x φ X) : IsPolyCardExistsPred x Φ (E 1 Y) := by
  classical
  choose! s s0 s1 s2 using fun φ (h : φ ∈ Φ) => card_exists_lem_10 (hΦ φ h).2
  obtain ⟨F, artinGaloisDef_144, PolynomialRingsNs1186, hF'⟩ := discr_finrank_dvd_lem (T := x) (hX.E 1) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ X fun φ m => Finset.card_image_le.trans (s0 φ m)) _).trans (abelian_heights_eq_lem_14 hX)))
    fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2.up 1
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact (s1 φ m r h').core_arithmetic_prop_lem_12 hX (hΦ φ m).2
  have hF := fun d h => (hF' d h).matrixLinearDef_44
  obtain ⟨Ψ, B, N, A₁, sub, MatrixLinearNs996, ⟨PolynomialRingsNs498, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩, hΨ, hB, H⟩ := H F artinGaloisDef_144 PolynomialRingsNs1186
  have h_le_hyp_7826 : X ≤ Y := (((core_arithmetic_le_lem_4468 1 X).trans (core_arithmetic_le_lem_4468 1 _)).trans (core_arithmetic_le_lem_4468 1 _)).trans l
  have abelianHeightsDef_244 := h_step_hyp_57142.trans h_le_hyp_7826
  have mF := sub (Finset.mem_singleton_self _)
  have h_eq_hyp_8490 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ CoreArithmeticNs3798 x ψ (E 1 Y) := fun ψ h => ((Finset.mem_union.1 h).elim (hΨ ψ) fun h =>
    (hΦ ψ h).imp_right (·.mono h_le_hyp_7826)).imp_right (·.up 1)
  have h2' : ∀ b ∈ B ∪ Finset.image (mvpolyPolyDef_146 x F / ·) _, CoreArithmeticNs3798 x b (E 1 Y) := fun b h => CoreArithmeticNs3798.up
    ((Finset.mem_union.1 h).elim (hB b) fun h => (Finset.forall_mem_image (p := fun b => CoreArithmeticNs3798 x b Y)).2 (fun d m => (hF' d m).mono l) b h) 1
  have h1 := fun ψ h => (h_eq_hyp_8490 ψ h).imp_right CoreArithmeticNs3798.matrixLinearDef_44
  have h2 := fun b h => (h2' b h).matrixLinearDef_44
  refine ⟨_, _, N, A₁, Finset.subset_union_right, MatrixLinearNs996, ⟨PolynomialRingsNs498, matrix_linear_mem_lem_1776.trans (core_arithmetic_le_lem_4468 1 Y), matrix_linear_ne_zero_lem_38.trans (core_arithmetic_le_lem_4468 1 Y),
    (Finset.card_union_le _ _).trans (abelian_heights_eq_lem_14 (hX.mono h_le_hyp_7826))⟩, h_eq_hyp_8490, h2', fun a => (H a).imp fun t absDef_436 => ⟨?_, fun i => (absDef_436.2 i).up 1⟩⟩
  replace absDef_436 := absDef_436.1
  have sp : ConvexMeasureNs1308 x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (mvpolyPolyDef_146 x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, coreArithmeticDef_2492, e⟩ := absDef_436.prod_mem_of_submodule_lem_12 L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ coreArithmeticDef_2492, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (absDef_436.mem i), absDef_436.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := absDef_436.ord L j 𝒪 z A (c.mono MatrixLinearNs996 dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x, j b ∈ O := fun O o b hb => artin_galois_iff_lem_48.1 hb (O.comap j) (absDef_436.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.matrix_linear_mem_lem_1776 O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.WittSubspaceWeightNs10 O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o matrix_linear_mem_lem_1776 g polynomial_rings_eq_lem_4404 fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (combinatorics_graph_lt_lem_574 (val_le_lem_4 (az O o b (h2 b hb))) (polynomial_rings_eq_lem_4404 _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, matrix_linear_mem_lem_1776, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.matrix_linear_mem_lem_1776 O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (mvpolyPolyDef_146 x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (val_le_lem_4 (az O o _ (hF φ (Finset.mem_union_left _ m'))))

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_34 (hX : ContainsSpecialLinear X) (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (artinGaloisDef_144 : F ≠ 0) (hF : PolynomialRingsNs220.PolynomialRingsNs8 F X) : IsPolyCardExistsPred x {mvpolyPolyDef_146 x F} (E 1 X) := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 artinGaloisDef_144
  have s : CoreArithmeticNs3798 x (mvpolyPolyDef_146 x (.C c)) (E 1 X) := (poly_nat_deg_eq_lem_34 hX hF).up 1
  rw [eq_intCast, map_intCast] at s ⊢
  refine ⟨_, ∅, _, 1, subset_rfl, Int.natAbs_pos.2 c0, ⟨one_pos, le_trans (PolynomialRingsNs220.polynomial_rings_le_of_mvpoly_poly_lem_194 hF) (abelian_heights_eq_lem_14 hX), abelian_heights_eq_lem_14 hX,
    (Finset.card_singleton _).trans_le (abelian_heights_eq_lem_14 hX)⟩, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    s⟩, by simp, fun a => ⟨x, ⟨(·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.core_arithmetic_eq_lem_20322 ψ h 0 fun O o => ?_⟩, (·.elim0)⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact poly_eq_zero_lem_8 (k.WittSubspaceWeightNs10 O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_156 (hX : ContainsSpecialLinear X) (prop_fld_2348 : n + 1 ≤ X) (l : E 1 (E 5 X) ≤ Y) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    Φ.card ≤ E 1 (E 5 X) → (∀ φ ∈ Φ, φ ≠ 0 ∧ CoreArithmeticNs3798 x φ (E 1 (E 5 X))) → IsPolyCardExistsPred x Φ Y) {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x)
    (F : MvPolynomial (Fin (n + 1)) ℤ) (artinGaloisDef_144 : F ≠ 0) (hF : PolynomialRingsNs220.PolynomialRingsNs8 F X) : IsPolyCardExistsPred x {mvpolyPolyDef_146 x F} (E 1 (E 1 (E 1 (E 1 Y)))) := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, MatrixLinearNs996, ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩, h_le_hyp_4932, a2, a3, hP', hA, hS, d0, d2, e⟩ := card_exists_of_mvpoly_poly_lem_2 hx artinGaloisDef_144 hX prop_fld_2348 hF
  have d1 := Int.natCast_dvd_natCast.2 d0
  have hP := fun p h => (hP' p h).imp_right CoreArithmeticNs3798.matrixLinearDef_44
  have convexMeasureDef_642 := core_arithmetic_le_lem_4468 5 X
  have h5 := hX.E 5
  generalize E 5 X = Z at *
  have ZY := (core_arithmetic_le_lem_4468 1 Z).trans l
  have hY := h5.mono ZY
  have l1 := core_arithmetic_le_lem_4468 1 Y
  have sqrtNormIntegralDef := core_arithmetic_le_lem_4468 1 (E 1 Y)
  have core_arithmetic_le_lem_1308 := core_arithmetic_le_lem_4468 1 (E 1 (E 1 Y))
  have core_arithmetic_le_lem_2090 := core_arithmetic_le_lem_4468 1 (E 1 (E 1 (E 1 Y)))
  have az : ∀ b, CoreArithmeticNs3798 x' b Y → CoreArithmeticNs3798 x b (E 1 Y) := fun b h => h.mvpoly_poly_eq_lem_4 hY (by rw [Fintype.card_fin]; omega) fun i => (h_le_hyp_4932 i).mono ZY
  have core_arithmetic_le_lem_4728 : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := polynomial_rings_eq_lem_1696 y x'
    obtain ⟨b, c⟩ := (h (· ∈ mvpolyPolyDef_588 T)).1 (artin_galois_mem_lem_198 T)
    exact (polynomial_rings_eq_lem_5920 hx (hA (mvpolyPolyDef_588 T) c b (by simpa using mvpoly_poly_mem_lem_24 T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', A₁, sub, h_ne_zero_hyp_38, ⟨PolynomialRingsNs498, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) core_arithmetic_le_lem_4728
    (Finset.card_erase_le.trans ((Finset.card_image₂_le _ _ _).trans (abelian_heights_eq_lem_14 h5)))
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact (hP' p m).2.core_arithmetic_prop_lem_12 h5 (hP' q m').2⟩
  have polynomial_rings_prop_lem_664 : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, h_step_hyp_46124, cs⟩ : ∃ Ω : Finset K, Ω.card ≤ P.card + Ψ.card + 1 ∧ ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (mvpolyPolyDef_146 x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (mvpolyPolyDef_146 x F) (P ∪ Ψ), (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _)), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have PolynomialRingsNs1822 := mul_pos MatrixLinearNs996 h_ne_zero_hyp_38
  have μ1 : μ ≤ E 1 (E 1 (E 1 Y)) := (Nat.le_of_dvd MatrixLinearNs996 d0).trans (by omega)
  have u0 := mul_pos (pow_pos PolynomialRingsNs498 (PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred Y)) PolynomialRingsNs498
  have u1 : A₁ ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred Y * A₁ ≤ E 1 Y := abelian_heights_eq_lem_14 hY
  have core_arithmetic_eq_lem_20322 := u1.trans (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308)
  have wittMvpolyPolyDef_84 : N * N' ≤ E 1 Y := abelian_heights_eq_lem_14 hY
  have u4 : P.card + Ψ.card + 1 ≤ E 1 Y := abelian_heights_eq_lem_14 hY
  have h3 := ((hY.E 1).E 1).E 1
  refine ⟨Ω, B, _, (A₁ ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred Y * A₁) ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred (E 1 (E 1 (E 1 Y))) * μ, Finset.singleton_subset_iff.2 s0, PolynomialRingsNs1822,
    ⟨mul_pos (pow_pos u0 _) (Nat.pos_of_dvd_of_pos d0 MatrixLinearNs996), by omega, abelian_heights_eq_lem_14 h3, by omega⟩, (cs _).2 ⟨⟨(mvpoly_poly_val_eq_lem hx).matrix_linear_ne_zero_of_matrix_lem_2 artinGaloisDef_144,
      (poly_nat_deg_eq_lem_34 hX hF).mono (by omega)⟩, fun p m => (hP' p m).imp_right fun h => by
        simpa using ((az _ (h.mono ZY)).matrix_linear_prop_of_mvpoly_poly_lem_16 (hY.E 1) (a2.mono (by omega)) 1 (-1) (abelian_heights_eq_lem_14 hY) (abelian_heights_eq_lem_14 hY)).mono core_arithmetic_le_lem_2090,
      fun ψ m => (hΨ ψ m).imp_right fun h => (az ψ h).mono (by omega)⟩, fun b h => (az b (hB b h)).mono (by omega), fun a => ?_⟩
  obtain ⟨t, absDef_436, matrix_linear_le_lem_2338⟩ := H a
  obtain ⟨p, mp, IsMatrixLinearLePred76⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := polynomial_rings_eq_lem_1696 p t
  have sz : ∀ i, CoreArithmeticNs3798 T (((A₁ ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred Y * A₁) ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred (E 1 (E 1 (E 1 Y))) * μ : ℕ) * x i) (E 1 (E 1 (E 1 (E 1 Y)))) := fun i => by
    replace matrix_linear_le_lem_2338 := fun i => (matrix_linear_le_lem_2338 i).core_arithmetic_eq_lem_22754 (T' := T) Fin.succ (congrFun T1)
    have q := polynomial_rings_le_lem_176 _ _ K T x' _ Y A₁ hY (by rw [Fintype.card_fin]; omega) PolynomialRingsNs498 matrix_linear_ne_zero_lem_38 matrix_linear_le_lem_2338 ((hP' p mp).2.mono ZY)
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc]
    refine polynomial_rings_le_lem_176 _ _ K T _ _ _ _ h3 (by rw [Fintype.card_option, Fintype.card_fin]; omega) u0 core_arithmetic_eq_lem_20322 (Option.forall.2 ⟨?_, fun i => ?_⟩)
      ((convexMeasureDef_106 i).mono (by omega))
    · convert ((hT (CoreArithmeticNs3798 T · (E 1 Y))).1 (polynomial_rings_eq_lem_2122 (hY.E 1))).1.matrix_linear_prop_of_mvpoly_poly_lem_16 (hY.E 1) q (A₁ ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred Y * A₁ : ℕ) A₁ u1 (matrix_linear_ne_zero_lem_38.trans l1) using 1
      simp only [Option.elim]; push_cast; ring
    · convert ((matrix_linear_le_lem_2338 i).up 1).matrix_linear_prop_of_mvpoly_poly_lem_16 (hY.E 1) q (A₁ ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred Y : ℕ) 0 ((Nat.le_mul_of_pos_right _ PolynomialRingsNs498).trans u1) (Nat.zero_le _) using 1
      simp only [Option.elim]; push_cast; ring
  refine ⟨T, ⟨(hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (absDef_436.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩, sz⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := absDef_436.int O o' (polynomial_rings_mem_lem_386 h PolynomialRingsNs1822 (dvd_mul_left _ _))
    exact hA O.toSubring this ((abelian_heights_eq_lem_18 (S := O.toSubring) (artin_galois_iff_lem_48.1 (hP p mp).2 O this)).1 o)
      (polynomial_rings_mem_lem_386 (A := O) h PolynomialRingsNs1822 (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (absDef_436.prod_mem_of_submodule_lem_12 L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have linear_recurrence_eq_lem_228 : ∀ q ∈ P, ι (j q) = j q := fun q m => (polynomial_rings_prop_lem_664 q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (abelian_heights_eq_lem_18 (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have linear_recurrence_eq_lem_836 := hA (((ι : L →+* L).comp j).eqLocus j) f2 (linear_recurrence_eq_lem_228 y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨artin_galois_mem_of_mvpoly_poly_lem_90 _ linear_recurrence_eq_lem_836 F, linear_recurrence_eq_lem_228, f1⟩, linear_recurrence_eq_lem_836⟩
  have M := absDef_436.ord L j 𝒪 z A (c.mono PolynomialRingsNs1822 (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have h_mem_hyp_2892 : ∀ q ∈ P, CombinatoricsGraphNs4 j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.matrix_linear_mem_lem_1776 O o) (IsMatrixLinearLePred76 q m))
    obtain e | d := polynomial_rings_prop_lem_664 q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.matrix_linear_mem_lem_1776 O o)
      (c.wittMvpolyPolyDef_84 q (s1 q m) p (s1 p mp) (s2 _ d) (IsMatrixLinearLePred76 q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => CombinatoricsGraphNs4 j 𝒪 z (a ψ) ψ).2 ⟨c.core_arithmetic_eq_lem_20322 _ s0 (S.map a).sum fun O o => ?_, h_mem_hyp_2892, M⟩
  have h := polynomial_rings_mem_lem_386 (c.WittSubspaceWeightNs10 O o) PolynomialRingsNs1822 (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, poly_eq_zero_lem_8 h MatrixLinearNs996 d1, poly_eq_zero_lem_8 h MatrixLinearNs996 d2, one_pow, one_mul] at this
  exact this.trans (prod_mem_lem_20 S (fun q m => h_mem_hyp_2892 q (hS q m)) O o)

theorem card_ne_zero_lem_6 (n : ℕ) : ∀ (X : ℕ), ContainsSpecialLinear X → n ≤ X → ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → Φ.card ≤ X →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ CoreArithmeticNs3798 x φ X) → IsPolyCardExistsPred x Φ (E (13 * n + 4) X) := by
  induction n with
  | zero => exact fun X hX _ x _ _ c h => by simpa only [abs_le_lem_1444] using combinatorics_graph_prop_of_card_lem_28 hX le_rfl (combinatorics_graph_eq_of_mvpoly_poly_lem_34 ((hX.E 1).E 1) x) c h
  | succ n ih =>
    intro X hX l x Φ i c h
    have h2 := (hX.E 1).E 1
    have sqrtNormIntegralDef := l.trans ((core_arithmetic_le_lem_4468 1 X).trans (core_arithmetic_le_lem_4468 1 _))
    have := combinatorics_graph_prop_of_card_lem_28 hX (by simp only [abs_le_lem_1444]; exact core_arithmetic_le_lem_5820 (by omega) X) (combinatorics_graph_prop_of_mvpoly_poly_lem_156 h2 sqrtNormIntegralDef (core_arithmetic_le_lem_4468 _ _) (ih _ ((h2.E 5).E 1)
      ((Nat.le_of_succ_le sqrtNormIntegralDef).trans ((core_arithmetic_le_lem_4468 5 _).trans (core_arithmetic_le_lem_4468 1 _)))) i) c h
    simp only [abs_le_lem_1444] at this
    convert this using 2
    omega

theorem _root_.PureShimuraBounds.PolynomialRingsNs768.mono : PureShimuraBounds.PolynomialRingsNs768.IsCardExistsPred54 := by
  intro n K _ _ _ x Φ X Y hX prop_fld_2348 l hx h_step_hyp_57142 hΦ
  classical
  obtain ⟨Ψ, B, N, A₁, sub, MatrixLinearNs996, ⟨PolynomialRingsNs498, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩, hΨ, hB, H⟩ := card_ne_zero_lem_6 n X hX prop_fld_2348 x Φ hx h_step_hyp_57142 hΦ
  have IsConvexMeasureExistsPred82 := ContainsSpecialLinear.E hX (13 * n + 4)
  have h_step_hyp_61738 := prop_fld_2348.trans (core_arithmetic_le_lem_4468 (13 * n + 4) X)
  replace l : E 1 (E 1 (E 1 (E (13 * n + 4) X))) ≤ Y := le_trans (by simp only [abs_le_lem_1444]; exact core_arithmetic_le_lem_5820 (by omega) X) l
  generalize E (13 * n + 4) X = Z at *
  have sqrtNormIntegralDef := (core_arithmetic_le_lem_4468 1 _).trans l
  have l1 := (core_arithmetic_le_lem_4468 1 _).trans sqrtNormIntegralDef
  have convexMeasureDef_642 := (core_arithmetic_le_lem_4468 1 _).trans l1
  obtain ⟨M, core_arithmetic_le_lem_5014⟩ : ∃ M, M = A₁ ^ PolynomialRingsNs220.IsMvpolyPolyCoeffNeZeroPred Z := ⟨_, rfl⟩
  have combinatoricsGraphDef_78 : 0 < N * M := core_arithmetic_le_lem_5014 ▸ mul_pos MatrixLinearNs996 (pow_pos PolynomialRingsNs498 _)
  refine ⟨Ψ, _, (E 1 (E 1 Z)).factorial, sub, combinatoricsGraphDef_78, Nat.factorial_pos _, core_arithmetic_le_lem_5014 ▸ le_trans (abelian_heights_eq_lem_14 IsConvexMeasureExistsPred82) l1, le_trans (abelian_heights_eq_lem_14 ((IsConvexMeasureExistsPred82.E 1).E 1)) l,
    matrix_linear_mem_lem_616.trans convexMeasureDef_642, fun ψ m => (hΨ ψ m).imp_right (·.mono convexMeasureDef_642), fun a => (H a).imp fun t ⟨absDef_436, matrix_linear_le_lem_2338⟩ => ?_⟩
  have artin_galois_le_lem_2152 : ∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 x, b ∈ mvpolyPolyDef_588 t := fun b h => artin_galois_mem_lem_256.2 fun O o r => artin_galois_iff_lem_48.1 h O (absDef_436.int O o (by simpa using r (N : ℚ)⁻¹))
  have sz : ∀ b ∈ Ψ ∪ B, CoreArithmeticNs3798 t ((N * M : ℕ) * b) (E 1 (E 1 Z)) := fun b h => by
    rw [Nat.cast_mul, mul_assoc, core_arithmetic_le_lem_5014, Nat.cast_pow]
    exact ((witt_subspace_eq_lem_3558 IsConvexMeasureExistsPred82 matrix_linear_mem_lem_1776).up 1).mul (IsConvexMeasureExistsPred82.E 1) (polynomial_rings_le_lem_176 _ _ K t x b Z A₁ IsConvexMeasureExistsPred82 ((Fintype.card_fin n).trans_le h_step_hyp_61738) PolynomialRingsNs498 matrix_linear_ne_zero_lem_38 matrix_linear_le_lem_2338
      ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b)))
  have az := fun b h => (sz b h).matrixLinearDef_44
  have h_eq_hyp_718 := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨⟨polynomial_rings_eq_lem_5920 hx fun i => artin_galois_le_lem_2152 _ (artin_galois_mem_lem_346 x i), absDef_436.mem, h_eq_hyp_718, fun L _ _ _ j => ?_⟩, fun ψ m => (sz ψ (Finset.mem_union_left _ m)).mono sqrtNormIntegralDef⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (E 1 (E 1 Z)).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    obtain ⟨s, s0, -, hs⟩ := card_exists_lem_10 (sz ψ (Finset.mem_union_left _ m))
    have := convex_measure_exists_lem_240 (s.image j) (fun i => Finset.mem_image.2 (hs L j (ι ^ i) fun k => card_abs_le_lem_32 (h k) i)) (Finset.card_image_le.trans s0)
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 combinatoricsGraphDef_78.ne') this
  refine ⟨fun ι h => ⟨he ι h, (absDef_436.prod_mem_of_submodule_lem_12 L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E' hT PolynomialRingsNs1206 hf hq q0 witt_subspace_eq_lem_336 hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact absDef_436.ord L j _ _ A ((artinGaloisDef_132 polynomial_rings_prop_of_mvpoly_poly_lem_814 polynomial_rings_eq_lem_4744 hT (Nat.factorial_pos _) PolynomialRingsNs1206 h_eq_hyp_718 he hf hq q0 witt_subspace_eq_lem_336 hN ha).mono combinatoricsGraphDef_78 (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

end PureShimura.H.PolynomialRingsNs856
