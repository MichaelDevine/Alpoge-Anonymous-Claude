import Proofs.MatrixLinear.MatrixLinearNs2224MatrixEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.MatrixLinearNs2224
open Matrix Finset PureShimura.TensorLiouvilleNs180 PureShimura.L PureShimura.BinaryPolynomial.A Filter Topology
variable {D : PolynomialRingsNs280} {U V : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem matrix_linear_exists_lem_1106 (h : U ≤ V) : D.cen V ≤ D.cen U := matrix_eq_lem_2616 (h.trans (matrix_eq_lem_2616 le_rfl))
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (h : D.ArtinGaloisNs1668 U y) {e} (n : ∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) : ∃ a ∈ U, e - a ∈ D.cen U := by
  obtain ⟨N, MatrixLinearNs996, deriv_norm_integral_le_lem_2⟩ := (core_arithmetic_le_lem_6338 D U y h).1
  obtain ⟨d, A, -, d0, q, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_586 e e
  obtain ⟨b, m, o⟩ := deriv_norm_integral_le_lem_2 A
  have k := U.smul_mem (N * d : ℚ)⁻¹ m
  refine ⟨_, k, matrix_linear_iff_lem_1120.2 fun u p => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 h (mulVec_sub _ e _ ▸ sub_mem (n u p) (h.2.1 u p _ k)) fun u' p' => ?_⟩
  rw [matrix_eq_lem_1636, ← inv_smul_smul₀ (a := (N * d : ℚ)) (by positivity) e, ← smul_sub, mul_smul, ← q, smul_dotProduct, o _ (h.2.1 u p u' p'),
    smul_zero, neg_zero]
theorem sum_eq_of_mvpoly_poly_lem (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (abs_subset_lem : F.IsAbsMemPred16) (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (Y : y ∈ D.X) : ∃ U x, D.CoreArithmeticNs236 U y ∧ x ∈ D.submoduleAbsDef U y ∧ D.CombinatoricsGraphNs366 x ∧
    D.submoduleDef_14 x ≤ D.submoduleDef_14 y ∧ U ≤ D.submoduleDef_14 y ∧ D.submoduleDef_14 y ≤ U ⊔ D.submoduleDef_14 x ∧ D.submoduleDef_14 y ≤ submoduleDef_176 y ⊔ U ∧ ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.cen (D.cen (D.submoduleDef_14 y)) → (∀ s ∈ D.cen (D.submoduleDef_14 y) ⊓ D.cen (D.cen (D.submoduleDef_14 y)), e ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ s = 0) → e ∈ U := by
  have A := matrix_linear_eq_lem_13516 Y
  obtain ⟨U, le, t, w⟩ := (val_fld_3346 D _ y).1 (abelian_heights_eq_lem_404 A)
  obtain ⟨x, m, c⟩ := Set.Nonempty.of_closure ⟨y, (abs_subset_lem D).2.2 _ y A⟩
  have lx : D.submoduleDef_14 x ≤ D.submoduleDef_14 y := sInf_le ⟨A.2.1, sub_add_cancel x y ▸ add_mem m.2 A.2.2⟩
  rw [← w] at m
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := (prod_mem_of_submodule_lem_12 D).2 y Y
  have o : ∀ a ∈ U, ∀ c ∈ D.cen U, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ c = 0 := fun a p c q => Rat.cast_eq_zero.1
    ((WittSubspaceNs26.matrix_linear_mem_lem_958 a c).symm.trans (witt_subspace_eq_lem_2272 U ((val_fld_3346 D U y).2 t).2.1 _ (submodule_iff_lem_144 p) _ (submodule_iff_lem_144 q)))
  have norm_sum_eq_lem_28 : ∀ a ∈ D.submoduleDef_14 y, ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := fun a p => by
    have k : ∀ {a}, a ∈ ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := by simp
    exact k.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ matrixLinearDef_666 U}) ⟨fun a p b q => k.2 fun u r => by
      rw [matrix_linear_eq_lem_128, matrix_eq_lem_1910 a]
      exact add_mem (k.1 q _ (k.1 p u r)) (neg_mem (k.1 p _ (k.1 q u r))), matrix_linear_iff_lem_1258.2 fun φ => k.2 fun u r => by
        rw [matrix_eq_lem_1910, ← submodule_mem_lem_92]; exact neg_mem (matrix_linear_iff_lem_1258.1 (t.1.2.2 u r) φ)⟩ p)
  have matrix_linear_le_of_matrix_lem_2 : ∀ a ∈ U ⊔ D.submoduleDef_14 x, ∀ b ∈ U ⊔ D.submoduleDef_14 x, ad D.L ℚ a *ᵥ b ∈ U := fun a p b q => by
    obtain ⟨u, z, a, p', rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, q', b, r, rfl⟩ := Submodule.mem_sup.1 q
    rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add (ad D.L ℚ a), matrix_linear_iff_lem_1120.1 (polynomial_rings_exists_lem_736 c.2 r) a p', add_zero, matrix_eq_lem_1910 a]
    exact add_mem (norm_sum_eq_lem_28 _ (sup_le le lx q) u z) (neg_mem (norm_sum_eq_lem_28 _ (lx p') v q'))
  have l1 : D.submoduleDef_14 y ≤ U ⊔ D.submoduleDef_14 x := sInf_le ⟨fun a p b q => Submodule.mem_sup_left (matrix_linear_le_of_matrix_lem_2 a p b q), by
    rw [matrix_linear_eq_lem_5590]
    simpa using Submodule.add_mem_sup (neg_mem m.2) (matrix_linear_eq_lem_13516 c.1).2.2⟩
  have sqrtNormIntegralDef : D.submoduleDef_14 y ≤ submoduleDef_176 y ⊔ U := fun a p => by
    obtain ⟨u, q, r⟩ := polynomial_rings_dvd_of_mvpoly_poly_lem core_arithmetic_le_lem_6338 t.1 (norm_sum_eq_lem_28 a p)
    have k := sub_mem p (le q)
    refine sub_add_cancel a u ▸ Submodule.add_mem_sup ⟨k, matrix_linear_iff_lem_1120.2 fun b s => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 t.1 (matrix_linear_le_of_matrix_lem_2 b (l1 s) _ (l1 k)) fun v z => ?_⟩ q
    rw [matrix_eq_lem_1636, matrix_linear_eq_lem_2948, matrix_eq_lem_1910, o _ (neg_mem (norm_sum_eq_lem_28 b s v z)) _ r, neg_zero]
  refine ⟨U, x, t, m, c, lx, le, l1, sqrtNormIntegralDef, fun e n k z => ?_⟩
  obtain ⟨u, q, r⟩ := polynomial_rings_dvd_of_mvpoly_poly_lem core_arithmetic_le_lem_6338 t.1 n
  have linear_recurrence_eq_lem_486 := sub_mem k (matrix_eq_lem_2616 le_rfl (le q))
  have linear_recurrence_eq_lem_500 : e - u ∈ D.cen (D.submoduleDef_14 y) := matrix_eq_lem_2616 (sqrtNormIntegralDef.trans (sup_le (inf_le_right.trans (matrix_eq_lem_2616 inf_le_left)) (matrix_eq_lem_2616 inf_le_right))) ⟨linear_recurrence_eq_lem_486, r⟩
  have := s2 _ ((s1 _).1 linear_recurrence_eq_lem_500) ((WittSubspaceNs26.matrix_linear_mem_lem_958 _ _).trans (by rw [sub_dotProduct, z _ ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_486⟩, o u q _ r]; simp)).ge
  exact sub_eq_zero.1 (_root_.funext fun i => Rat.cast_eq_zero.1 (congrFun this i) : e - u = 0) ▸ q
variable {l : ℕ} [Fact l.Prime] (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (P : CoreArithmeticNs226 l) (t1 : IsMatrixLinearEqPred1402) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) {S : WittSubspaceNs1120} {σ : LinearRecurrenceNs94} {g g' : CoreArithmeticNs1920 D.n ℚ_[l]} {X X' : IsPolynomialRingsEqPred490 D.n ℚ_[l]}
include matrixLinearDef_900 t1 core_arithmetic_eq_lem_19620
theorem mvpolyPolySuppDef_90 (r : CoreArithmeticNs3620 (S.C D) y σ g X) (t : D.CoreArithmeticNs236 U y) (φ : ℂ →ₗ[ℚ] ℚ) : (∀ u ∈ U, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) ∈ U) ∧
    φ ∘ P.j ∘ X ∈ D.cen (D.cen (D.submoduleDef_14 y)) := by
  have d := matrix_linear_le_lem_12 matrixLinearDef_900 P r.2
  have e : ∀ u, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) = _ := fun u => (matrix_eq_lem_1910 _ _).trans (congrArg _ (matrix_eq_lem_2626 (φ ∘ₗ P.j.toRatAlgHom.toLinearMap) X u).symm)
  obtain ⟨u, m, s⟩ := r.1
  exact ⟨fun a p => e a ▸ neg_mem (matrix_linear_mem_of_submodule_lem_112.1 (d.int d (B := 1) (fun a p => ⟨s.matrix_linear_le_lem_378 (core_arithmetic_eq_lem_19620 D _ σ y u U m t) a p, by simp⟩)
    (Submodule.subset_span ⟨a, p, rfl⟩)).1 _), matrix_linear_iff_lem_1120.2 fun a p => by rw [e, d.matrix_linear_eq_zero_of_det_lem (r.1.polynomial_rings_exists_lem t1 a p), core_arithmetic_eq_lem_3960, neg_zero]⟩
theorem mvpoly_poly_tot_deg_le_lem_20 (pl : IsValIffPred16) (val_lt_lem_128 : IsFinrankExistsPred106) (lv : F.CanonicalHeights) (c2 : F.ArtinGaloisNs674) (matrix_linear_eq_lem_12938 : F.MatrixLinearNs1582) (m0 : MatrixLinearNs806.MatrixLinearNs14) (r : CoreArithmeticNs3620 (S.C D) y σ g X) (r' : CoreArithmeticNs3620 (S.C D) x σ g' X')
    (t : D.CoreArithmeticNs236 U y) (m : x ∈ D.submoduleAbsDef U y) {s} (s1 : s ∈ D.cen U) (s2 : s ∈ D.cen (D.submoduleDef_14 y)) (witt_subspace_eq_lem_2272 : s ∈ D.cen (D.submoduleDef_14 x)) {π} (p : MatrixLinearNs342 π)
    (c : ∀ Z, Commute Z (ad D.L ℂ (polynomial_rings_eq_lem_1228 ℂ s)) → Commute π Z) : (ad D.L ℂ (P.j ∘ X) * π).trace = (ad D.L ℂ (P.j ∘ X') * π).trace := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (pl l).2 P (.refl ℂ)
  obtain ⟨F, _, e, he⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), ∀ a, ‖e a‖ = v.ν a :=
    ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, fun _ => rfl⟩
  have linearRecurrenceDef_38 := (AddMonoidHomClass.isometry_of_norm (e.comp P.j) fun a => (he _).trans (core_arithmetic_eq_lem_15176 a)).continuous
  have n1 : ‖(l : F)‖ < 1 := by rw [← map_natCast e, he]; exact val_le_of_mvpoly_poly_lem v
  have := charZero_of_injective_ringHom e.injective
  have cm : ∀ G : CoreArithmeticNs1920 D.n ℚ_[l], MatrixLinearNs2814 D.L G → G *ᵥ polynomial_rings_eq_lem_1228 _ s = polynomial_rings_eq_lem_1228 _ s → π * G.map P.j = G.map P.j * π := fun G h f => c _ (by
    have := congrArg (·.map P.j) (h (polynomial_rings_eq_lem_1228 _ s))
    simp only [f, Matrix.map_mul, val_eq_lem_8, artinGaloisDef_1574] at this
    exact this)
  have cF : ∀ G : CoreArithmeticNs1920 D.n ℚ_[l], π * G.map P.j = G.map P.j * π → π.map e * G.map (e.comp P.j) = G.map (e.comp P.j) * π.map e := fun G h =>
    (Matrix.map_mul.symm.trans (congrArg (·.map e) h)).trans Matrix.map_mul
  have i : π.map e * π.map e = π.map e := by rw [← Matrix.map_mul, p.1]
  have d1 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, matrixLinearDef_1552 l γ.1 *ᵥ polynomial_rings_eq_lem_1228 _ s = polynomial_rings_eq_lem_1228 _ s → (core_arithmetic_prop_lem_2 (π.map e) ((matrixLinearDef_1552 l γ.1).map (e.comp P.j))).det = 1 := fun γ h f => by
    obtain ⟨a, b⟩ := ((lv D 3).1 γ).1 h
    have z : (matrixLinearDef_1552 l γ.1).map P.j = γ.1.map Int.cast := Matrix.ext fun _ _ => map_intCast P.j _
    rw [← map_one e, ← matrix_det_eq_lem_276 b (det_ne_zero_lem_14 D.mem) (det_ne_zero_lem_166 a) p.1 (z ▸ cm _ (matrix_linear_eq_lem_11240 a) f) p.2, abelian_heights_le_lem_766, ← z]; rfl
  have f := r.1.polynomial_rings_exists_lem t1 s s2
  have f' := r'.1.polynomial_rings_exists_lem t1 s witt_subspace_eq_lem_2272
  have a := cF _ (cm _ r.1.artinGaloisDef_8 f)
  have a' := cF _ (cm _ r'.1.artinGaloisDef_8 f')
  obtain ⟨u, k, T⟩ := r.1
  obtain ⟨u', k', T'⟩ := r'.1
  obtain ⟨U', -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, polynomial_rings_eq_lem_3516⟩ := (val_lt_lem_128 S D σ y y u k).2.2 U t
  have polynomial_rings_exists_lem_690 := (matrix_linear_eq_lem_12938 D _ σ y y u U _ k ((matrix_linear_eq_lem_12938 D _ σ y y u U U k (core_arithmetic_eq_lem_19620 D _ σ y u U k t)).2.1 U' mvpoly_poly_eq_lem_1986)).1
  obtain rfl : U = U' := (Submodule.eq_of_le_of_finrank_le inf_le_left polynomial_rings_exists_lem_690).symm.trans (Submodule.eq_of_le_of_finrank_le inf_le_right (polynomial_rings_eq_lem_4406.trans_le polynomial_rings_exists_lem_690))
  obtain ⟨x', -, v, convexMeasureDef_372, core_arithmetic_le_lem_4402⟩ := polynomial_rings_eq_lem_3516 x m
  choose! γ g1 g2 coreArithmeticDef_2204 using core_arithmetic_le_lem_4402
  obtain ⟨β, val_fld_2500, -, val_fld_2352⟩ := (m0 D (MatrixLinearNs806.matrixLinearDef_1564 (S.C D)) σ x x u' k').2.1 1 (one_mem _) x' v (by rwa [WittSubspaceNs26.core_arithmetic_eq_lem_248])
  obtain ⟨w, kw, IsSumEqZeroPred24⟩ := (S.C D).inv _ _ _ _ k
  obtain ⟨h, CombinatoricsGraphNs618⟩ := matrix_linear_eq_lem_13324 (l := l) ((S.C D).wf _ _ _ _ kw).2.2.2.1
  have hg : h * g = 1 := tendsto_nhds_unique ((CombinatoricsGraphNs618.mul T).polynomial_rings_eq_lem_78 (u' := fun _ => 1) IsSumEqZeroPred24)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have h_step_hyp_37616 : MatrixLinearNs2504 (fun N => (γ N).1) (matrixLinearDef_1552 l β.1 * g' * h) := ((MatrixLinearNs2504.mul (u := fun _ => β.1) tendsto_const_nhds T').mul CombinatoricsGraphNs618).polynomial_rings_eq_lem_78 fun N MatrixLinearNs996 =>
    MatrixLinearNs806.ArtinGaloisNs1886.matrix_zmod_iff_lem_18.2 (by
      have := MatrixLinearNs806.ArtinGaloisNs1886.matrix_zmod_iff_lem_18.1 (IsSumEqZeroPred24 N MatrixLinearNs996)
      rw [map_mul, map_one, mul_eq_one_comm] at this
      rw [map_mul, ← MatrixLinearNs806.ArtinGaloisNs1886.matrix_zmod_iff_lem_18.1 (val_fld_2352 N MatrixLinearNs996), Units.val_one, mul_one, MatrixLinearNs806.ArtinGaloisNs1886.matrix_zmod_iff_lem_18.1 (coreArithmeticDef_2204 N MatrixLinearNs996), map_mul, mul_assoc, this, mul_one])
  have fγ : ∀ k, matrixLinearDef_1552 l (γ (l ^ k)).1 *ᵥ polynomial_rings_eq_lem_1228 _ s = polynomial_rings_eq_lem_1228 _ s := fun k => by
    conv_rhs => rw [← (c2 D U y _ (g1 _ (abs_exists_lem_148 (l := l) k)) t (g2 _ (abs_exists_lem_148 (l := l) k))).2 s s1, ← matrix_eq_lem_126]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have sum_exists_lem_330 := tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h_step_hyp_37616) (tendsto_const_nhds.congr fun k => (fγ k).symm)
  have polynomialRingsDef_188 := tendsto_nhds_unique ((((continuous_const.add (((continuous_id.matrix_map linearRecurrenceDef_38).sub continuous_const).matrix_mul
    continuous_const)).matrix_det).tendsto _).comp h_step_hyp_37616) (tendsto_const_nhds.congr fun k => (d1 _ (g1 _ (abs_exists_lem_148 (l := l) k)) (fγ k)).symm)
  have q : matrixLinearDef_1552 l β.1 * g' * h * g = matrixLinearDef_1552 l β.1 * g' := by rw [mul_assoc, hg, mul_one]
  have := congrArg (fun G : CoreArithmeticNs1920 D.n ℚ_[l] => (core_arithmetic_prop_lem_2 (π.map e) (G.map (e.comp P.j))).det) q
  rw [Matrix.map_mul, artin_galois_eq_lem_6848 i a, det_mul, show (core_arithmetic_prop_lem_2 (π.map e) ((matrixLinearDef_1552 l β.1 * g' * h).map (e.comp P.j))).det = 1 from polynomialRingsDef_188,
    Matrix.map_mul, artin_galois_eq_lem_6848 i a', det_mul, d1 β val_fld_2500 (by
    rw [← f', mulVec_mulVec, ← q, ← mulVec_mulVec, f, f']; exact sum_exists_lem_330), one_mul, one_mul] at this
  have L := det_prop_of_tendsto_lem n1 ((matrix_linear_le_lem_12 matrixLinearDef_900 P r.2).map linearRecurrenceDef_38) i a
  rw [this] at L
  refine e.injective ?_
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← val_eq_lem_8, ← val_eq_lem_8, Matrix.map_mul, Matrix.map_mul]
  exact tendsto_nhds_unique L (det_prop_of_tendsto_lem n1 ((matrix_linear_le_lem_12 matrixLinearDef_900 P r'.2).map linearRecurrenceDef_38) i a')
theorem abelian_heights_lt_lem_46 (pl : IsValIffPred16) (val_lt_lem_128 : IsFinrankExistsPred106) (lv : F.CanonicalHeights) (val_fld_3346 : F.PolynomialRingsNs1912) (c2 : F.ArtinGaloisNs674) (matrix_linear_eq_lem_12938 : F.MatrixLinearNs1582) (m0 : MatrixLinearNs806.MatrixLinearNs14) (sep : IsPolyCoeffNatDegNeZeroPred8) (artinGaloisDef_260 : IsDetSeparableNormNeZeroPred2)
    (a : CoreArithmeticNs3620 (S.C D) y σ g X) (a' : CoreArithmeticNs3620 (S.C D) x σ g' X') (t : D.CoreArithmeticNs236 U y) (m : x ∈ D.submoduleAbsDef U y) (lx : D.submoduleDef_14 x ≤ D.submoduleDef_14 y) (le : U ≤ D.submoduleDef_14 y)
    (IsMatrixLinearLePred76 : CoreArithmeticNs1734.LinearRecurrenceNs158 D V x) (lt : D.cen (D.submoduleDef_14 y) ⊓ D.cen (D.cen (D.submoduleDef_14 y)) ≤ V) (supp_coeff_eq_lem_16 : ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.cen (D.cen (D.submoduleDef_14 y)) → (∀ s ∈ D.cen (D.submoduleDef_14 y) ⊓ D.cen (D.cen (D.submoduleDef_14 y)), e ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ s = 0) → e ∈ U) :
    P.j ∘ X - P.j ∘ X' ∈ core_arithmetic_le_lem U := convex_measure_iff_lem_52.2 fun φ => by
  obtain ⟨R, f, ω, r, f1, f2, linear_recurrence_eq_lem_228⟩ := matrixDef_10 sep artinGaloisDef_260 IsMatrixLinearLePred76
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := mvpolyPolySuppDef_90 matrixLinearDef_900 P t1 core_arithmetic_eq_lem_19620 a t φ
  obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := mvpolyPolySuppDef_90 matrixLinearDef_900 P t1 core_arithmetic_eq_lem_19620 a' (((val_fld_3346 D U y).2 t).1 x m) φ
  have e : φ ∘ (P.j ∘ X - P.j ∘ X') = φ ∘ P.j ∘ X - φ ∘ P.j ∘ X' := _root_.funext fun _ => map_sub φ _ _
  refine supp_coeff_eq_lem_16 _ (fun u p => by rw [e, mulVec_sub]; exact sub_mem (mvpoly_poly_eq_lem_1986 u p) (polynomial_rings_eq_lem_3516 u p)) (e ▸ sub_mem polynomial_rings_eq_lem_4406 (matrix_linear_exists_lem_1106 (matrix_linear_exists_lem_1106 lx) polynomial_rings_exists_lem_690)) fun s p => ?_
  have q := submodule_le_lem_188 (lt p)
  have z : (P.j ∘ X - P.j ∘ X') ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ polynomial_rings_eq_lem_1228 ℂ s = 0 := by
    rw [matrix_linear_eq_lem_12614, ← mul_one (ad D.L ℂ (polynomial_rings_eq_lem_1228 ℂ s)), ← f1, ← sum_fiberwise_of_maps_to (g := (ω · (polynomial_rings_eq_lem_1228 ℂ s))) fun b => mem_image_of_mem _,
      mul_sum, mul_sum, trace_sum]
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := linear_recurrence_eq_lem_228 _ (filter_subset (ω · (polynomial_rings_eq_lem_1228 ℂ s) = v) R)
    rw [mul_sum, sum_congr rfl fun b n => ((f2 b (mem_filter.1 n).1).2.2.2 _ q).1.trans (congrArg (· • f b) (mem_filter.1 n).2), ← smul_sum,
      mul_smul_comm, trace_smul, matrix_linear_eq_lem_7996, sub_mul, trace_sub, mvpoly_poly_tot_deg_le_lem_20 matrixLinearDef_900 P t1 core_arithmetic_eq_lem_19620 pl val_lt_lem_128 lv c2 matrix_linear_eq_lem_12938 m0 a a' t m (matrix_linear_exists_lem_1106 le p.1) p.1
        (matrix_linear_exists_lem_1106 lx p.1) core_arithmetic_le_lem_4728 fun Z n => core_arithmetic_le_lem_2850 Z fun b u c w o => ⟨_, q, fun e => o (mem_filter.2 ⟨w, e ▸ (mem_filter.1 u).2⟩), n⟩,
      sub_self, smul_zero]
  rw [show matrix_linear_mem_lem_2370 D.L ℂ = injDef_100 ℂ (matrix_linear_mem_lem_2370 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, matrix_eq_lem_126, dotProduct_comm] at z
  rw [← map_zero φ, ← z, dotProduct_comm]
  simp [dotProduct, ← Rat.smul_def]
omit t1 core_arithmetic_eq_lem_19620 matrixLinearDef_900
theorem matrix_linear_prop_lem_1694 (pl : IsValIffPred16) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (abs_subset_lem : F.IsAbsMemPred16) (c2 : F.ArtinGaloisNs674) (matrix_linear_eq_lem_12938 : F.MatrixLinearNs1582) (m0 : MatrixLinearNs806.MatrixLinearNs14) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736)
    (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (sep : IsPolyCoeffNatDegNeZeroPred8) (artinGaloisDef_260 : IsDetSeparableNormNeZeroPred2) (fin : IsMvpolyPolyMatrixEventuallyPred) (tac_step_4 : TensorLiouvilleNs180.IsAbelianHeightsLtPred4) (ln : IsPolynomialRingsEqPred850) (S : WittSubspaceNs1120) : IsMatrixLinearEqPred54 S := by
  intro matrixLinearDef_900 val_lt_lem_128 _ t1 core_arithmetic_eq_lem_19620 en rc D y k l _ P h
  classical
  refine ⟨?_, matrix_linear_eq_lem_11732 matrixLinearDef_900 P, fun k' a _ => abs_eq_lem_1274 matrixLinearDef_900 P a⟩
  obtain ⟨U, x, t, m, c, lx, le, l1, sqrtNormIntegralDef, supp_coeff_eq_lem_16⟩ := sum_eq_of_mvpoly_poly_lem core_arithmetic_le_lem_6338 val_fld_3346 abs_subset_lem prod_mem_of_submodule_lem_12 h.1
  obtain ⟨k', h', -⟩ := (tac_step_4 D (S.C D)).2 x c
  obtain ⟨H1, H2⟩ := core_arithmetic_eq_lem_6820 matrixLinearDef_900 t1 matrix_linear_lt_lem_352 fin tac_step_4 prod_mem_of_submodule_lem_12 en ln rc D x k' l P h' c
  obtain ⟨𝔱, IsMatrixLinearLePred76, lt⟩ := artin_galois_exists_lem_1018 c.1 (U := D.submoduleDef_14 x ⊔ D.cen (D.submoduleDef_14 y) ⊓ D.cen (D.cen (D.submoduleDef_14 y))) (matrix_linear_iff_lem_238.2 le_sup_left (matrix_linear_eq_lem_13516 c.1).2.2)
    (matrix_linear_le_lem_1764 (polynomial_rings_exists_lem_736 c.2) (inf_le_right.trans (matrix_linear_exists_lem_1106 inf_le_left)) (lx.trans (matrix_eq_lem_2616 inf_le_left)))
  obtain ⟨R, f, ω, r, f1, f2, linear_recurrence_eq_lem_228⟩ := matrixDef_10 sep artinGaloisDef_260 IsMatrixLinearLePred76
  have polynomial_rings_prop_lem_664 : ∀ {σ g X g' X'}, CoreArithmeticNs3620 (S.C D) y σ g X → CoreArithmeticNs3620 (S.C D) x σ g' X' → P.j ∘ X - P.j ∘ X' ∈ core_arithmetic_le_lem U := fun a a' =>
    abelian_heights_lt_lem_46 matrixLinearDef_900 P t1 core_arithmetic_eq_lem_19620 pl val_lt_lem_128 lv val_fld_3346 c2 matrix_linear_eq_lem_12938 m0 sep artinGaloisDef_260 a a' t m lx le IsMatrixLinearLePred76 (le_sup_right.trans lt) supp_coeff_eq_lem_16
  have CoreArithmeticNs3954 : tensorLiouvilleDef_12 (S.C D) k y P ≤ core_arithmetic_le_lem (D.submoduleDef_14 y) := both matrixLinearDef_900 P matrix_linear_lt_lem_352 fin h h' fun σ g X g' X' a a' q =>
    sub_add_cancel (P.j ∘ X) (P.j ∘ X') ▸ add_mem (linear_recurrence_iff_lem_90 le (polynomial_rings_prop_lem_664 a a')) (linear_recurrence_iff_lem_90 lx (H1 q))
  refine ⟨CoreArithmeticNs3954, fun s n w η hw hz => ?_⟩
  have hasDerivDef_8 : core_arithmetic_le_lem (submoduleDef_176 y) ≤ core_arithmetic_le_lem 𝔱 := linear_recurrence_iff_lem_90 ((le_inf inf_le_right (inf_le_left.trans (matrix_eq_lem_2616 le_rfl))).trans (le_sup_right.trans lt))
  have coreArithmeticDef_1672 : core_arithmetic_le_lem (D.submoduleDef_14 x) ≤ core_arithmetic_le_lem 𝔱 := linear_recurrence_iff_lem_90 (le_sup_left.trans lt)
  obtain ⟨T, matrix_linear_ne_zero_lem_350⟩ : ∃ T : Fin s → Finset ℂ, ∀ {i c}, c ∈ T i ↔ c ∈ R ∧ ∀ z ∈ core_arithmetic_le_lem (submoduleDef_176 y), ω c z = η i z := ⟨_, Finset.mem_filter⟩
  have p0 : ∀ i, ((∑ c ∈ T i, r c : ℕ) : ℂ) ≠ 0 := fun i => by
    obtain ⟨b, p, q⟩ := exists_ne_zero_of_sum_ne_zero (s := R) (f := (f · *ᵥ w i)) (by rw [← sum_mulVec, f1, one_mulVec]; exact (hw i).1)
    exact Nat.cast_ne_zero.2 (sum_pos (fun c u => (f2 c (matrix_linear_ne_zero_lem_350.1 u).1).2.1) ⟨b, matrix_linear_ne_zero_lem_350.2 ⟨p, fun z u => smul_left_injective ℂ q (by
      dsimp only
      rw [← smul_mulVec, ← ((f2 b p).2.2.2 z (hasDerivDef_8 u)).2, ← mulVec_mulVec, show ad D.L ℂ z *ᵥ _ = _ from (hw i).2 z u, mulVec_smul])⟩⟩).ne'
  obtain ⟨Λ, ev⟩ : ∃ Λ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ℂ, ∀ t, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * (ad D.L ℂ t * ∑ c ∈ T i, f c).trace :=
    ⟨∑ i, (_ : ℂ) • traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (∑ c ∈ T i, f c) ∘ₗ matrixDef_478 D.L ℂ, fun t => LinearMap.sum_apply _ _ _⟩
  have e1 : ∀ t ∈ core_arithmetic_le_lem 𝔱, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * ∑ c ∈ T i, r c * ω c t := fun t p => (ev t).trans (sum_congr rfl fun i _ => by
    rw [mul_sum (T i) f, trace_sum]
    exact congrArg _ (sum_congr rfl fun c u => by
      rw [((f2 c (matrix_linear_ne_zero_lem_350.1 u).1).2.2.2 t p).1, trace_smul, (f2 c (matrix_linear_ne_zero_lem_350.1 u).1).2.2.1, smul_eq_mul, mul_comm]))
  have e2 : ∀ z ∈ core_arithmetic_le_lem (submoduleDef_176 y), Λ z = ∑ i, n i * η i z := fun z p => (e1 z (hasDerivDef_8 p)).trans (sum_congr rfl fun i _ => by
    rw [sum_congr rfl fun c u => congrArg ((r c : ℂ) * ·) ((matrix_linear_ne_zero_lem_350.1 u).2 z p), ← sum_mul, ← Nat.cast_sum, ← mul_assoc, div_mul_cancel₀ _ (p0 i)])
  have core_arithmetic_le_lem_1128 : U ≤ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) := ((val_fld_3346 D U y).2 t).2.1.ge.trans (Submodule.span_mono fun _ ⟨a, p, b, q, e⟩ => ⟨a, le p, b, le q, e⟩)
  have matrix_linear_eq_lem_9940 : core_arithmetic_le_lem U ≤ LinearMap.ker Λ := submodule_le_lem_38 fun a p => Submodule.span_le (p := (Submodule.restrictScalars ℚ (LinearMap.ker Λ)).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _)).2 (by
    rintro _ ⟨a, -, b, q, rfl⟩
    refine (ev (polynomial_rings_eq_lem_1228 ℂ _)).trans (sum_eq_zero fun i _ => ?_)
    rw [← matrix_eq_lem_126, injDef_100, val_eq_lem_8, matrix_linear_eq_lem_4996, sub_mul, trace_sub, mul_assoc _ (ad D.L ℂ (polynomial_rings_eq_lem_1228 ℂ b)), ← ((linear_recurrence_eq_lem_228 _ fun _ u => (matrix_linear_ne_zero_lem_350.1 u).1).2 _ fun c u c' u' o => ?_).eq,
      ← mul_assoc, trace_mul_comm, ← mul_assoc, sub_self, mul_zero]
    obtain ⟨z, v, e⟩ : ∃ z ∈ core_arithmetic_le_lem (submoduleDef_176 y), ω c' z ≠ η i z := by_contra fun e => o (matrix_linear_ne_zero_lem_350.2 ⟨u', fun z v => by_contra fun n => e ⟨z, v, n⟩⟩)
    exact ⟨z, hasDerivDef_8 v, fun e' => e (e' ▸ (matrix_linear_ne_zero_lem_350.1 u).2 z v), artin_galois_eq_lem_418 (matrix_linear_eq_zero_lem_676 inf_le_right (submodule_le_lem_188 q) v)⟩) (core_arithmetic_le_lem_1128 p)
  choose v core_arithmetic_eq_lem_15176 using fun c : R => not_forall.1 (mt Matrix.ext_iff_mulVec.2 (f2 c c.2).1)
  have matrix_linear_eq_lem_662 : ∀ t ∈ core_arithmetic_le_lem (D.submoduleDef_14 x), (∑ j : Σ i, T i, (((n j.1 / (∑ c ∈ T j.1, r c : ℕ)) * r j.2 : ℚ) : ℂ) • ω j.2) t = Λ t := fun t p => by
    rw [e1 t (coreArithmeticDef_1672 p), LinearMap.sum_apply, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_coe_sort (T i)]
    exact sum_congr rfl fun c _ => by simp [mul_assoc]
  have := H2 (Σ i, T i) _ (fun j => f j.2 *ᵥ v ⟨j.2, (matrix_linear_ne_zero_lem_350.1 j.2.2).1⟩) (fun j => ω j.2) (fun j _ => ⟨fun z =>
      core_arithmetic_eq_lem_15176 ⟨j.2, _⟩ (z.trans (zero_mulVec _).symm), fun z p => by
      rw [mulVec_mulVec, ((f2 _ (matrix_linear_ne_zero_lem_350.1 j.2.2).1).2.2.2 z (coreArithmeticDef_1672 p)).1, smul_mulVec]⟩)
    (fun a p => (matrix_linear_eq_lem_662 a (H1 p)).trans (both matrixLinearDef_900 P matrix_linear_lt_lem_352 fin h' h (W := LinearMap.ker Λ) (fun σ g' X' g X a' a q => by
      obtain ⟨z, p1, u, p2, e⟩ := Submodule.mem_sup.1 (witt_subspace_eq_lem_3280 (linear_recurrence_iff_lem_90 sqrtNormIntegralDef (CoreArithmeticNs3954 q)))
      refine sub_sub_cancel (P.j ∘ X) (P.j ∘ X') ▸ sub_mem (e ▸ add_mem ((e2 z p1).trans (hz z ⟨p1, ?_⟩)) (matrix_linear_eq_lem_9940 p2)) (matrix_linear_eq_lem_9940 (polynomial_rings_prop_lem_664 a a'))
      exact eq_sub_of_add_eq e ▸ sub_mem (Submodule.mem_sup_left q) (Submodule.mem_sup_right (linear_recurrence_iff_lem_90 core_arithmetic_le_lem_1128 p2))) p))
  exact fun z p => (e2 z p).symm.trans (sup_le matrix_linear_eq_lem_9940 (fun t q => (matrix_linear_eq_lem_662 t q).symm.trans (this q)) (witt_subspace_eq_lem_3280 (linear_recurrence_iff_lem_90 (inf_le_left.trans l1) p)))
theorem matrix_linear_prop_lem_1268 (pl : IsValIffPred16) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (abs_subset_lem : F.IsAbsMemPred16) (c2 : F.ArtinGaloisNs674) (matrix_linear_eq_lem_12938 : F.MatrixLinearNs1582) (linear_recurrence_eq_lem_228 : MatrixLinearNs806.PolynomialRingsNs2176) (m0 : MatrixLinearNs806.MatrixLinearNs14) (k : MatrixLinearNs806.K)
    (matrix_linear_le_lem_368 : MatrixLinearNs806.IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : MatrixLinearNs806.IsMatrixLinearExistsPred392) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (sep : IsPolyCoeffNatDegNeZeroPred8) (artinGaloisDef_260 : IsDetSeparableNormNeZeroPred2) (fin : IsMvpolyPolyMatrixEventuallyPred) (tac_step_4 : TensorLiouvilleNs180.IsAbelianHeightsLtPred4) (S : WittSubspaceNs1120) :
    IsMatrixLinearEqPred54 S := matrix_linear_prop_lem_1694 pl lv core_arithmetic_le_lem_6338 val_fld_3346 abs_subset_lem c2 matrix_linear_eq_lem_12938 m0 matrix_linear_lt_lem_352 prod_mem_of_submodule_lem_12 sep artinGaloisDef_260 fin tac_step_4 (artin_galois_eq_lem_8370 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 complex_analytic_eq_lem_166 pc) S

end PureShimura.BinaryPolynomial.MatrixLinearNs2224
