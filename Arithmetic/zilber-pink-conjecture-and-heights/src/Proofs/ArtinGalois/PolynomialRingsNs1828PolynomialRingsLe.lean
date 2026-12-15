import Proofs.MatrixLinear.PolynomialRingsNs1828CoreArithmeticNe
import Proofs.CoreArithmetic.PolynomialRingsNs526CoreArithmeticNs1994
import Proofs.ArtinGalois.PolynomialRingsNs2190SubmodulePrimeAbs

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.PolynomialRingsNs1828
open Set Function PureShimura.MatrixLinearNs2048.P PureShimura.PolynomialRingsNs2190 NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂)
open ArtinGaloisNs1350 (AlgebraicNumbers CombinatoricsGraphNs618 ArtinGaloisNs300 Is)
open PolynomialRingsNs526 (ArtinGaloisNs530)

theorem polynomial_rings_le_lem_1056 (vb : convexMeasureDef_164) (pt : IsPolynomialRingsExistsPred100) : PolynomialRingsNs526.PolynomialRingsNs1828 := fun T D o C₀ m h_step_hyp_14376 C ε is li N K₁ MatrixLinearNs996 fd => by
  classical
  have va := core_arithmetic_eq_lem_16654
  obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, u0, hk, polynomial_rings_iff_lem_290⟩ : ∃ (s : CoreArithmeticNs3762.WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l), ∃ ν 𝒬 E₀, ∃ (r : ℕ)
      (a : Fin r → CoreArithmeticNs228 o m H 𝒬 E₀), PolynomialRingsNs1658 s H ν 𝒬 ∧ (∀ j, (a j).u ≠ 0) ∧ (∀ i j, ArtinGaloisNs3002 (a i) (a j)) ∧ ∀ c ∈ m.χ,
        ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.polynomial_rings_exists_lem m.Γ) ∧ m.prod_eq_lem_2 c ^ k = ∑ j, b j * (a j).u := by
    obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, -, hk, polynomial_rings_iff_lem_290⟩ := vb T D o C₀ m h_step_hyp_14376
    let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
    refine ⟨s, l, H, ν, 𝒬, E₀, _, fun j => a (e j), sh, fun j => (e j).2, fun i j => hk _ _, fun c p => ?_⟩
    obtain ⟨k, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := polynomial_rings_iff_lem_290 c p
    exact ⟨k, fun j => b (e j), fun j => mvpoly_poly_eq_lem_1986 _, polynomial_rings_eq_lem_4406.trans (Fintype.sum_of_injective (fun j => (e j).1)
      (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _ (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩))
        fun _ => rfl).symm⟩
  choose δ hδ using fun i => polynomialRingsDef_188 (m.matrix_linear_mem_lem_1776 i)
  obtain ⟨c1, c2⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 is li
  have matrix_linear_le_lem_562 := fun j => (m.full _).1 (polynomial_rings_mem_lem_228 (a j).toSchemesCurvesNs4)
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) AlgebraicNumbers), Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (core_arithmetic_mem_lem_318 (a j).toSchemesCurvesNs4).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, core_arithmetic_eq_lem_20322⟩ := d1
    obtain ⟨k', u', wittMvpolyPolyDef_84, u4⟩ := CoreArithmeticNs1746.sum_prod_mem_of_mvpoly_poly_lem fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p, e⟩ := mvpoly_poly_coeff_exists_lem_2 ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (CombinatoricsGraphNs618.zmod_eq_lem_358 (m.matrix_linear_mem_lem_1776 _)
      fun t x => by simp [fun i => linear_recurrence_iff_lem_20.1 (m.matrix_linear_mem_lem_1776 i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (matrix_linear_le_lem_562 j)
      ⟨k + k', _, mul_mem u1 wittMvpolyPolyDef_84, by rw [pow_add, core_arithmetic_eq_lem_20322, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p, by simpa using e⟩
  choose A hA k d Q hQ coreArithmeticDef_482 using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) AlgebraicNumbers), q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := polynomial_rings_iff_lem_290 c p
      exact (mvpoly_poly_exists_of_sum_lem ε matrix_linear_le_lem_562 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (prod_mem fun _ _ => matrixMatrixDef_208 _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨0, 0, (absurd · h)⟩
  choose M b hb using V
  obtain ⟨K, le, artinGaloisDef_710, j, d₀, d0, hj, hE⟩ := sum_exists_of_lin_indep_lem K₁ (E := insert ⟨_, mem_algebraicClosure_iff.2 (C.base 3 three_pos dvd_rfl).2⟩
    (⋃ i, (a i).cs ∪ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs))) (Set.toFinite _)
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have polynomial_rings_eq_lem_3886 := fun i N MatrixLinearNs996 (v : d₀ ∣ N) => ring1 (a i).toSchemesCurvesNs4 (hδ _) κ hγ MatrixLinearNs996
    (fun q p => (hE q (.inr (mem_iUnion.2 ⟨i, .inl p⟩))).2 N v) rfl
  have ch := fun i => (((va T).2.2 m _).2 (a i).toMatrixLinearNs1998).1
  have convex_measure_prop_lem_1812 := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((polynomial_rings_eq_lem_3886 i d₀ d0 dvd_rfl).2.1 ((convex_measure_prop_lem_1812 i e).1 ▸ ((a i).P.t e).2)) ((polynomial_rings_eq_lem_3886 i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => artin_galois_exists_of_inj_lem (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap AlgebraicNumbers T.F), linear_recurrence_eq_zero_lem_6]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap AlgebraicNumbers T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => artin_galois_exists_of_inj_lem (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (artin_galois_exists_lem_1022 K)
    _ _ _ (hx i) (fun e c => linear_recurrence_eq_zero_lem_6 (algebraMap AlgebraicNumbers T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  choose d₃ d3 matrix_linear_eq_lem_9940 using fun i => (a i).ok.2.2
  obtain ⟨h_step_hyp_28846, core_arithmetic_le_lem_3474, matrix_linear_eq_lem_662⟩ := polynomial_rings_eq_zero_of_inj_lem_4 K
  have det_le_lem_16 : ∀ (S : Type) [CommRing S], (matrix_linear_mem_lem_2370 s.L S).det = ((matrix_linear_mem_lem_2370 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (matrix_linear_mem_lem_2370 s.L ℤ)).symm
  obtain ⟨N₀, n0, v0, v1, v2, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4⟩ : ∃ N₀, 0 < N₀ ∧ N ∣ N₀ ∧ d₀ ∣ N₀ ∧ 2 ∣ N₀ ∧ (matrix_linear_mem_lem_2370 s.L ℤ).det.natAbs ∣ N₀ ∧ h_step_hyp_28846 ∣ N₀ ∧
      ∀ i, d₁ i ∣ N₀ ∧ d₂ i ∣ N₀ ∧ d₃ i ∣ N₀ := by
    have := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((det_le_lem_16 ℚ).symm.trans_ne (sh.submodule_eq_lem_354.1 ▸ sh.submodule_eq_lem_354.2.1.matrix_linear_mem_lem_2370)))
    refine ⟨_, (N + d₀ + 2 + (matrix_linear_mem_lem_2370 s.L ℤ).det.natAbs + h_step_hyp_28846 + ∑ i, (d₁ i + d₂ i + d₃ i)).factorial_pos, Nat.dvd_factorial MatrixLinearNs996 (by omega),
      Nat.dvd_factorial d0 (by omega), Nat.dvd_factorial two_pos (by omega), Nat.dvd_factorial this (by omega),
      Nat.dvd_factorial core_arithmetic_le_lem_3474 (by omega), fun i => ?_⟩
    have : d₁ i + d₂ i + d₃ i ≤ _ := Finset.single_le_sum (f := fun i => d₁ i + d₂ i + d₃ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    exact ⟨Nat.dvd_factorial (d1 i) (by omega), Nat.dvd_factorial (d2 i) (by omega), Nat.dvd_factorial (d3 i) (by omega)⟩
  have mvpoly_poly_le_of_submodule_lem : ∀ (P : MvPolynomial (Fin (C.r 3)) AlgebraicNumbers) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set AlgebraicNumbers) →
      ∃ P', MvPolynomial.map κ P' = .C (N₀ : AlgebraicNumbers) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact (hE _ (.inr (mem_iUnion.2 ⟨i, .inr (h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q)))⟩))).2 _ v1
  choose Q' hQ' using fun i => mvpoly_poly_le_of_submodule_lem (Q i) i subset_union_left
  choose b' hb' using fun q i => mvpoly_poly_le_of_submodule_lem (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set AlgebraicNumbers)) q).trans subset_union_right)
  choose L ev hL core_arithmetic_iff_lem_206 using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.matrix_linear_iff_lem_150 _).2 ⟨1, _, _, CombinatoricsGraphNs618.artin_galois_eq_lem_2514 (g := g⁻¹) (m.matrix_linear_mem_lem_1776 (ε.symm l)), T.val_fld_3136.2, rfl⟩
  choose c hc1 norm_le_lem_26 using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => polynomial_rings_eq_lem_3886 i N₀ n0 v1
  let h_step_hyp_18916 : T.G → T.F ≃ₐ[AlgebraicNumbers] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap AlgebraicNumbers T.F q) = _ from linear_recurrence_exists_lem_36 q, matrix_linear_eq_lem_8470]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, surj_eq_lem_18 va (hπ g)⟩
  let W : ArtinGaloisNs530 D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => h_step_hyp_18916 (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap AlgebraicNumbers T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => MatrixLinearNs1282 (convexMeasureDef_860 (a i).toSchemesCurvesNs4 (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => tensor_liouville_le_lem_2 _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have polynomial_rings_eq_lem_4404 := leftInverse_invFun o.inj.1
  have IsMvpolyPolyLtPred22 : ∀ x f z, W.PolynomialRingsNs1928 (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (polynomial_rings_ne_zero_lem_376 o x)).1.symm
    exact (and_iff_right (polynomial_rings_ne_zero_lem_376 o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ val_eq_of_prime_spectrum_ideal_lem t⁻¹ h, val_eq_of_prime_spectrum_ideal_lem t⟩))
  have matrix_linear_mem_lem_1776 : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, polynomial_rings_eq_lem_4404]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [matrix_linear_mem_lem_1776, matrix_linear_mem_lem_1776, div_div_div_cancel_right₀ (core_arithmetic_ne_zero_lem_582 T.val_fld_3136.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.matrix_linear_mem_lem_1776 _), pow_one]))
  have core_arithmetic_eq_lem_15206 : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have abs_lt_lem_228 : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₀ * (a i).u ^ (k i + 1) := fun i => by
    rw [← coreArithmeticDef_482]; simp [W, hQ', mul_left_comm]
  have mvpoly_poly_weighted_homog_le_lem_2 : ∀ i, W.h (W.i i) i 1 = N₀ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (core_arithmetic_eq_lem_15206 _ _).trans (by
    rw [abs_lt_lem_228, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => matrix_linear_ne_zero_lem_798 _ (hδ _) (u0 i) fun f p =>
    ⟨_, (IsMvpolyPolyLtPred22 x f _).1 ⟨polynomial_rings_ne_zero_lem_376 o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((IsMvpolyPolyLtPred22 x f _).2 (tensor_liouville_eq_zero_lem_4
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((IsMvpolyPolyLtPred22 x _ _).2 (convex_measure_prop_lem_432 ⊥ x q)).2.1⟩
  have core_arithmetic_eq_lem_4396 : ∀ i x (e : W.S i →+* ℂ), W.ArtinGaloisNs1088 (o.pr x) e → (a i).ArtinGaloisNs1958 x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => linear_recurrence_eq_lem_438 (tensor_liouville_eq_zero_lem_4 (p.2 f)) ((IsMvpolyPolyLtPred22 x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => inj_exists_lem_38 (convexMeasureDef_860 (a i).toSchemesCurvesNs4 (δ ((a i).I 0)) (κ ∘ γ)) n0
  have witt_subspace_eq_lem_336 : ∀ i, (W.P i).ConvexMeasureSitesNs2 := fun i => artin_galois_eq_lem_1570 (a i).ok.1 (fun e f => Subtype.ext ((convex_measure_prop_lem_1812 i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have core_arithmetic_exists_lem_182 : ∀ i, CoreArithmeticNs1252 s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((det_le_lem_16 _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have matrix_linear_ne_zero_lem_334 : ∀ i, PolynomialRingsNs526.MatrixLinearNs2828 (W.P i).t := fun i => e1 i N₀ n0 (primeSpectrumIdealPrimeDef_4 i).1 _ _
    (fun z => (map_intCast (W.S i).subtype z).trans (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (convex_measure_prop_lem_1812 i e).1
  have core_arithmetic_exists_lem_1208 : PolynomialRingsNs526.CoreArithmeticNs1994 o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, linear_recurrence_exists_lem_36, IsMvpolyPolyLtPred22,
    fun g f => (congrArg (fun g => T.φ (π g f)) (polynomial_rings_eq_lem_4404 g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (polynomial_rings_eq_lem_4404 g)).trans (by rw [hζ, div_mul_cancel₀ _ (core_arithmetic_ne_zero_lem_582 T.val_fld_3136.1)])⟩
  have polynomial_rings_eq_lem_2634 : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have core_arithmetic_eq_lem_8902 : PolynomialRingsNs1196.IsCoreArithmeticEqPred2142 s H (-ν) :=
    ⟨sh.submodule_eq_lem_354.1, sh.submodule_eq_lem_354.2.1, fun i => by rw [sh.submodule_eq_lem_354.2.2, dotProduct_neg]; ring⟩
  refine ⟨s, l, H, -ν, N₀, K, W, .refl _, core_arithmetic_eq_lem_8902, v0, le, core_arithmetic_exists_lem_1208, fun p hp q => matrix_linear_eq_lem_662 p hp fun z => q (z.trans matrix_linear_le_lem_1238), fun _ =>
    ⟨⟨artinGaloisDef_710, (hE _ (.inl rfl)).1, n0, fun f q e => congrArg (algebraMap AlgebraicNumbers T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, polynomial_rings_eq_lem_2634 i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨matrix_linear_ne_zero_lem_334 i, witt_subspace_eq_lem_336 i, core_arithmetic_exists_lem_182 i, fun _ _ => rfl, fun κ' h => e2 i N₀ n0 (primeSpectrumIdealPrimeDef_4 i).2.1 κ' _ h fun e => (convex_measure_prop_lem_1812 i e).1⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h matrix_linear_iff_lem_906 polynomial_rings_lt_lem_158 => ?_, fun i i' d α h => ?_⟩⟩
  · rw [mvpoly_poly_weighted_homog_le_lem_2, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp]
    exact (R i).2.2.2.2 _ (u0 i)
  · rw [mvpoly_poly_weighted_homog_le_lem_2]
    exact mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (core_arithmetic_ne_zero_lem_582 (u0 i)) (pow_ne_zero _ (core_arithmetic_ne_zero_lem_582 ((core_arithmetic_mem_lem_318 (a i).toSchemesCurvesNs4).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    simp only [core_arithmetic_eq_lem_15206, map_mul, abs_lt_lem_228, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := matrix_linear_eq_lem_9940 i p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 (z.trans (primeSpectrumIdealPrimeDef_4 i).2.2)))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, mvpoly_poly_iff_lem_88.2 (p2 ▸ core_arithmetic_exists_lem_2 h2 ψ), core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228, -⟩ := (a i).fr x _ (core_arithmetic_eq_lem_4396 i x e h)
    refine ⟨f1.imp fun _ => mvpoly_poly_iff_lem_88.2, fun g q => (f2 g (mvpoly_poly_iff_lem_88.1 q).1).imp_right (· (mvpoly_poly_iff_lem_88.1 q)), fun β q => ?_⟩
    have t : ∀ (β : matrixLinearDef_768 D.n) y, CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (D := D) (D' := D) (CoreArithmeticNs3762.matrixMatrixDef_106 β.1) y = arithmeticAction β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.Hom D (CoreArithmeticNs3762.matrixMatrixDef_106 β.1) := fun β q => ⟨PureShimura.L.matrix_linear_eq_lem_11240 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (PureShimura.L.matrix_linear_eq_lem_8980 β).2, (PureShimura.L.matrix_linear_eq_lem_8980 β).1, by simp⟩
    have := linear_recurrence_eq_lem_228 g ((h_step_hyp_14376.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).abs_ne_zero_of_mvpoly_poly_lem_22 x w (core_arithmetic_eq_lem_4396 i x _ h).1 matrix_linear_iff_lem_906 polynomial_rings_lt_lem_158
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.ArtinGaloisNs1088 (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨polynomial_rings_ne_zero_lem_376 o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      linear_recurrence_eq_lem_438 ((core_arithmetic_eq_lem_4396 i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (matrix_linear_iff_lem_906.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (core_arithmetic_ne_zero_lem_70 u v).congr_deriv
      (congrArg (fun M : CoreArithmeticNs1920 s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          linear_recurrence_eq_lem_438 ((IsMvpolyPolyLtPred22 _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (convex_measure_prop_lem_432 ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = h_step_hyp_18916 g from congrArg h_step_hyp_18916 (polynomial_rings_eq_lem_4404 g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (polynomial_rings_eq_lem_4404 g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (h_step_hyp_18916 g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).convexMeasureDef_370, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (h_step_hyp_18916 g).symm ((a i).d e (h_step_hyp_18916 g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (h_step_hyp_18916 g).symm ((a i).d e (h_step_hyp_18916 g z))) (convex_measure_prop_lem_1812 i' t).1) ((h_step_hyp_18916 g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (norm_le_lem_26 i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (IsMvpolyPolyLtPred22 _ _ _).2 (h.1 u v), h.2⟩

end PureShimura.MatrixLinearNs2048.PolynomialRingsNs1828
