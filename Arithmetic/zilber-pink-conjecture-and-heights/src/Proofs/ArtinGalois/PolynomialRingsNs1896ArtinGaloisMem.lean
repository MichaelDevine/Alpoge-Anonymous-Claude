import Proofs.PolynomialRings.PolynomialRingsNs1896MatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.PolynomialRingsNs1896
open Matrix PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.TensorLiouvilleNs16.T
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is MatrixLinearNs2814)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ε : m.κ ≃ Fin (C.r 3)} {W : ArtinGaloisNs530 D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} (A : W.SchemesCurvesNs726 H N)
section
include A
theorem artin_galois_mem_lem_598 (n : W.ζ 1 i = 0) (h : b ∈ W.artinGaloisDef_822 (W.Z V.toSubring i)) : b ∈ PolynomialRingsNs526.IsAbelianHeightsLePred24 W.F V.toSubring := by
  have : IsAlgClosed AlgebraicNumbers := IsAlgClosure.isAlgClosed ℚ
  replace h := schemes_curves_le_lem_360 (schemes_curves_le_lem_160 le_rfl fun l => by rw [ArtinGaloisNs530.f, n, div_zero]; exact zero_mem _) h
  obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgebraicNumbers) (K := integralClosure AlgebraicNumbers W.F)).2 ⟨b, isIntegral_trans
    (A := integralClosure AlgebraicNumbers W.F) b (matrix_linear_prop_lem_234 (S' := (integralClosure AlgebraicNumbers W.F).toSubring) (abelian_heights_le_lem_778 fun c _ => Subalgebra.algebraMap_mem _ c) h)⟩
  obtain rfl : algebraMap _ _ c = b := congrArg Subtype.val e
  obtain ⟨y, k, -⟩ := A.den ∅
  exact PolynomialRingsNs526.matrix_linear_mem_lem_932 ((A.polynomial_rings_iff_lem_382 k c).int (S := PolynomialRingsNs526.IsAbelianHeightsLePred24 _ _) (fun _ ⟨c', a, e⟩ => ⟨_, a, e ▸ A.polynomial_rings_iff_lem_382 k c'⟩) h)
theorem artin_galois_ne_zero_lem_420 (n : W.ζ 1 i ≠ 0) (k : y ∈ D.X) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 :=
  let ⟨l, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y k)
  (div_ne_zero_iff.1 ((A.schemes_curves_le_lem_308 k z i).matrix_linear_ne_zero_of_matrix_lem_2 (div_ne_zero n ((A.reg y k l).1 z).1) (by rw [ArtinGaloisNs530.f, inv_div]; exact h l))).1
variable (t : CoreArithmeticNs1994 o m ε W ψ) (convex_measure_eq_lem_2560 : IsAbsIffPred12)
include t convex_measure_eq_lem_2560
theorem artin_galois_mem_lem_908 {d} (h : ∀ g, ArtinGaloisNs3002 D D d (o.mat g) → m.MatrixLinearNs62 V m g) (α) (k : ArtinGaloisNs3002 D D d α) (i r : Fin (C.r 3)) :
    W.ζ α r / W.ζ 1 i ∈ W.artinGaloisDef_822 (W.Z V.toSubring i) := by
  by_cases n : W.ζ 1 i = 0
  · rw [n, div_zero]; exact zero_mem _
  obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, k⟩
  exact (convex_measure_eq_lem_2560 D C s K T o m ε W ψ l H N t V i n _).2.1.2 ⟨1, _, ((h g k).1 _).1 (by rw [artin_galois_eq_lem_12]; exact m.artin_galois_le_lem_568 bot_le (m.core_arithmetic_mem_lem_880 _ _)),
    artin_galois_eq_lem_2514 (m.matrix_linear_mem_lem_1776 (ε.symm r)), by rw [pow_one]; exact mvpoly_poly_ne_zero_lem_320 t n g r⟩
theorem norm_integral_eq_of_measurable_lem (tac_step_4 : SchemesCurvesNs.ArtinGaloisNs636 m V p) (i : Fin (C.r 3)) : W.B V.toSubring 3 i ≤ W.Z V.toSubring i := fun b h => by
  by_cases n : W.ζ 1 i = 0
  · exact le_sup_left (a := PolynomialRingsNs526.IsAbelianHeightsLePred24 _ _) (artin_galois_mem_lem_598 A n h.2)
  have d := convex_measure_eq_lem_2560 D C s K T o m ε W ψ l H N t V i n b
  obtain ⟨j, f, a, e⟩ := (d.2.2 3 m.Γ val_le_lem_48 t.is.1.core_arithmetic_eq_of_matrix_lem_476).1 h
  obtain ⟨-, _, _, _, -, g⟩ := tac_step_4
  exact d.1.2 ⟨j, f, g.core_arithmetic_eq_lem_90 (m.val_exists_lem_148.1 a).1 (m.val_exists_lem_148.1 a).2, e⟩
theorem polynomial_rings_eq_lem_5384 (matrixDef_726 : SchemesCurvesNs.cardSumZmodDef) (tac_step_4 : SchemesCurvesNs.ArtinGaloisNs636 m V p) {σ u Φ Ψ} (lv : ConvexMeasureNs412 M) (L : ConvexMeasureNs1604.ConvexMeasureCellNs8 (D' := D) o 1 M B) (q : m.ConvexMeasureSitesNs B) (matrix_linear_mem_lem_616 : σ (C.ζ 3) = C.ζ 3)
    (mk : C.SchemesCurvesNs244 σ y y' u) (cg : MatrixLinearNs774 (3 * M) (u (3 * M)) 1) (matrix_linear_prop_lem_62 : T.CoreArithmeticNs3736 σ Φ) (mv : ∀ x x' w, C.SchemesCurvesNs244 σ (ConvexMeasureNs1604.IsConvexMeasureExistsPred2 o 1 x) (ConvexMeasureNs1604.IsConvexMeasureExistsPred2 o 1 x') w →
      MatrixLinearNs774 (3 * M) (w (3 * M)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.CombinatoricsGraphNs820 σ Φ B x x')
    (st : ∀ f ∈ m.B V B, Φ f ∈ m.B V B ∧ ∀ w, m.PolynomialRingsNs106 V w → w.valuation (T.ι (Φ f - f)) < 1) (pt : m.ArtinGaloisNs1088 V x) (act : W.ConvexMeasureNs1594 σ u Ψ)
    (hb : b ∈ W.B V.toSubring M i) : ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B V.toSubring M i := by
  by_cases n : W.ζ 1 i = 0
  · obtain ⟨c, a, rfl⟩ := artin_galois_mem_lem_598 A n hb.2
    have hf := m.artin_galois_le_lem_568 q.le (m.matrix_linear_mem_lem_932 a)
    obtain ⟨k, g, hg, e, -⟩ := artin_galois_exists_of_val_lem_4 matrixDef_726 tac_step_4 (sub_mem (st _ hf).1 hf) (st _ hf).2
    refine ⟨k, A.schemes_curves_exists_lem_230 lv.2 (le_sup_left (a := PolynomialRingsNs526.IsAbelianHeightsLePred24 _ _) ⟨(cont_measurable_norm_eq_lem σ c - c) ^ k / p, ?_, by
      rw [act.cs c (cont_measurable_norm_eq_lem σ c) rfl, map_div₀, map_pow, map_sub, map_natCast]⟩)⟩
    replace e := congrArg (T.ev x) e
    rw [map_mul, map_natCast, map_pow, map_sub, matrix_linear_prop_lem_62.1, AlgHom.commutes] at e
    change algebraMap AlgebraicNumbers ℂ _ ∈ V
    rw [map_div₀, map_pow, map_sub, map_natCast, show algebraMap AlgebraicNumbers ℂ (cont_measurable_norm_eq_lem σ c) = σ c from rfl, ← e,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 tac_step_4.1.ne_zero)]
    exact m.matrix_linear_mem_lem_264 (T.ev x : T.R →+* ℂ) V (m.artin_galois_mem_lem_456 pt.1) (m.val_exists_lem_148.1 hg).2
  have supp_coeff_eq_lem_16 := fun b => (convex_measure_eq_lem_2560 D C s K T o m ε W ψ l H N t V i n b).2.2 M B lv L
  obtain ⟨j, f, hf, d, e⟩ := (supp_coeff_eq_lem_16 b).1 hb
  have d' := matrix_linear_prop_lem_62.2.1 j f d
  obtain ⟨b', e'⟩ := polynomial_rings_exists_lem_726 ψ ((polynomial_rings_iff_lem_164 t).1 n) d'
  have matrixLinearDef_832 : ConvexMeasureNs412 (3 * M) := ⟨Nat.mul_pos three_pos lv.1, dvd_mul_right _ _⟩
  obtain ⟨b', rfl⟩ := Ψ.surjective b'
  have val_lt_lem_128 := (act.lv _ matrixLinearDef_832 b').2 ((act.lv _ matrixLinearDef_832 b').1.1 (schemes_curves_le_lem_42 (dvd_mul_left _ _) ((supp_coeff_eq_lem_16 _).2 ⟨j, _, (st f hf).1, d', e'⟩).1))
  obtain rfl : b = b' := by
    classical
    refine A.ext' (Finset.univ.image (W.f i)) fun y z z' h a a' => σ.injective ?_
    have k := artin_galois_ne_zero_lem_420 A n a.1 fun l => (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).elim fun _ r => r.1.convex_measure_mem_lem_12
    obtain ⟨y', w, mk', mvpolyPolyDef_574⟩ := core_arithmetic_exists_lem_286 mk matrixLinearDef_832.1 matrixLinearDef_832.2 a.1
    obtain ⟨-, r, c, c0, hc⟩ := (C.ex 3 σ three_pos dvd_rfl matrix_linear_mem_lem_616).2 _ _ _ mk' (C.wf _ _ _ _ mk').2.2.1
    obtain ⟨x₁, rfl⟩ := o.im.1.ge a.1
    obtain ⟨x₂, rfl⟩ := o.im.1.ge r
    obtain ⟨c₁, n₁, h₁⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 t x₁
    obtain ⟨c₂, n₂, h₂⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 t x₂
    have hz : ∀ k, T.ev (Units.mk0 _ (div_ne_zero ((map_ne_zero σ).2 n₁) (mul_ne_zero n₂ c0)) • x₂) (m.z k) = σ (T.ev x₁ (m.z k)) :=
      fun k => by rw [schemes_curves_eq_lem_1672, h₁, h₂, hc, map_mul, Units.val_mk0, Pi.smul_apply, smul_eq_mul]; field_simp
    replace k := (polynomial_rings_iff_lem_328 t x₁).2 k
    have := polynomial_rings_prop_lem_284 t d' e' ((hz _).trans_ne ((map_ne_zero σ).2 k))
    rw [mv x₁ _ w (by rwa [witt_subspace_prop_lem_668, witt_subspace_prop_lem_668, polynomial_rings_exists_lem_664]) (core_arithmetic_dvd_lem_168 mvpolyPolyDef_574 cg) hz f (m.val_exists_lem_148.1 hf).1, hz, polynomial_rings_exists_lem_664, ← map_pow, ← map_div₀,
      (polynomial_rings_prop_lem_284 t d e k).matrix_linear_eq_of_mvpoly_poly_lem_8 a] at this
    exact this.matrix_linear_eq_of_mvpoly_poly_lem_8 (val_lt_lem_128 _ _ _ _ mk' mvpolyPolyDef_574 a')
  obtain ⟨k, g, hg, r, dg⟩ := artin_galois_exists_of_val_lem_4 matrixDef_726 tac_step_4 (sub_mem (st _ hf).1 hf) (st _ hf).2
  refine ⟨k, (supp_coeff_eq_lem_16 _).2 ⟨_, g, hg, dg j fun c x => by simp only [map_sub, d c x, d' c x, mul_sub], ?_⟩⟩
  simp only [map_div₀, map_pow, map_sub, map_natCast]
  rw [pow_mul, div_mul_eq_mul_div, ← mul_pow, sub_mul, e', e, ← map_sub, ← map_pow, ← r, map_mul, map_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 tac_step_4.1.ne_zero)]
end

theorem artin_galois_prop_of_ideal_lem_22 (core_arithmetic_exists_lem_408 : ConvexMeasureNs1604.IsMatrixLinearEqPred664) (core_arithmetic_prop_of_prime_lem_8 : ConvexMeasureNs1604.IsIdealExistsPred12) (star : ConvexMeasureNs1604.PolynomialRingsStruct424) (matrix_linear_le_of_matrix_lem_2 : ConvexMeasureNs1604.IsPolynomialRingsIffPred54) (matrixLinearDef_580 : ConvexMeasureNs1604.IsMatrixLinearLtPred26) (matrixDef_726 : SchemesCurvesNs.cardSumZmodDef) (matrix_linear_eq_lem_6756 : MatrixLinearNs832.IsCoprimeMemPred6) (matrix_linear_eq_zero_lem_1428 : MatrixLinearNs832.CombinatoricsGraphNs560)
    (matrix_linear_iff_lem_120 : MatrixLinearNs832.matrixMatrixDef_282) (off : IsTotDegExistsPred8) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (a1 : CombinatoricsGraphNs6) (a2 : MatrixLinearNs2) (a3 : MatrixLinearNs2338) (polynomial_rings_le_lem_1056 : PolynomialRingsNs1828) (artin_galois_eq_lem_2278 : MatrixLinearNs14.IsValSumExistsPred) (S : WittSubspaceNs1120) (all : IsPrimeExistsPred136 S) : coreArithmeticDef_2528 S := by
  intro D 𝔱 T o m x matrix_linear_mem_of_mvpoly_poly_lem_134 is rat ε li N K₁ n0 fd
  obtain ⟨N₁, n1, tac_step_4⟩ := core_arithmetic_exists_lem_408 T m o.can.1
  obtain ⟨N₂, polynomial_rings_not_lem_24, abs_ne_zero_lem_140⟩ := matrix_linear_eq_lem_6756 D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨N₃, convexMeasureDef_106, al⟩ := all D D
  obtain ⟨N₄, polynomial_rings_le_lem_1608, up⟩ := artinGaloisDef_1594 m x
  obtain ⟨K₂, h_step_hyp_15274, a2⟩ := a2 D _ T o m is
  obtain ⟨K₃, h_step_hyp_5812, linear_recurrence_eq_zero_of_submodule_matrix_lem_4⟩ := matrix_linear_eq_zero_lem_1428 D (S.C D) _ 3 (matrix_linear_iff_lem_120 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 three_pos dvd_rfl
  obtain ⟨ζ, az, matrixLinearDef_580⟩ := matrixLinearDef_580 T D D o 1 _ m ⟨1, complex_analytic_ne_zero_lem_18⟩ is
  obtain ⟨val_fld_1698, h_step_hyp_49322, polynomialRingsDef_754, core_arithmetic_le_lem_306⟩ : ∃ val_fld_1698 : CoreArithmeticNs2402, FiniteDimensional ℚ val_fld_1698 ∧ ζ ∈ val_fld_1698 ∧ m.WittSubspaceNs42 val_fld_1698 x :=
    ⟨.adjoin ℚ (insert ζ (.range fun k => T.ev x (m.z k))), IntermediateField.finiteDimensional_adjoin (by
      rintro _ (rfl | ⟨k, rfl⟩); exacts [az.isIntegral, mem_algebraicClosure_iff'.1 (rat k)]),
      IntermediateField.subset_adjoin _ _ (.inl rfl), fun k => IntermediateField.subset_adjoin _ _ (.inr ⟨k, rfl⟩)⟩
  obtain ⟨s, l, H, μ, N₀, K, W, ψ, sh, val_iff_lem_160, le, t, un, polynomial_rings_le_lem_1056⟩ := polynomial_rings_le_lem_1056 T D o _ m is _ ε is li
    (N * (3 * Nat.card (GL (Fin D.n) (ZMod 3)) * (N₁ * N₂) * (N₃ * N₄))) (K₁ ⊔ K₂ ⊔ (K₃ ⊔ val_fld_1698))
    (by have := Nat.card_pos (α := GL (Fin D.n) (ZMod 3)); positivity) inferInstance
  simp only [sup_le_iff] at le
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278⟩ := polynomial_rings_le_lem_1056 id
  obtain ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10, prop_fld_1818, matrix_linear_eq_zero_lem_256, abs_exists_lem_148⟩ := a1 D _ s K T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s K ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s K T o m ε W ψ l H N₀ t f1 f2
  have A : W.SchemesCurvesNs726 H N₀ := ⟨f1, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10, prop_fld_1818, matrix_linear_eq_zero_lem_256, h1, h3, f2, linear_recurrence_eq_lem_228, h2, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278⟩
  clear f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 linear_recurrence_eq_lem_360 linear_recurrence_iff_lem_14 matrix_linear_eq_zero_lem_944 core_arithmetic_eq_lem_2278 g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 artin_galois_eq_lem_4184 matrix_linear_eq_lem_266 matrix_linear_eq_lem_11610 finrank_eq_lem_10 prop_fld_1818 matrix_linear_eq_zero_lem_256 h1 h2 h3 polynomial_rings_le_lem_1056
  have b := matrix_linear_le_of_matrix_lem_2 T D D o 1 _ m ⟨1, complex_analytic_ne_zero_lem_18⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ¬ p ∣ N₁ ∧ ¬ p ∣ N₂) ∧ ¬ p ∣ N₃ ∧ ¬ p ∣ N₄ :=
    fun p hp n => by
      have := mt (fun h : p ∣ _ => (h.mul_left N).trans val_iff_lem_160) n
      rwa [hp.dvd_mul, hp.dvd_mul, hp.dvd_mul (m := N₁), hp.dvd_mul (m := N₃), not_or, not_or, not_or, not_or] at this
  have core_arithmetic_le_lem_1308 : ∀ d, 0 < d → ConvexMeasureNs412 (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, μ, N₀, K, W, sh, (dvd_mul_right _ _).trans val_iff_lem_160, le.1.1, A, fun p hp n v d hd => ?_, abs_exists_lem_148, fun p hp n v r m₀ δ matrixLinearDef_1624 => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := nd p hp n
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (core_arithmetic_le_lem_1308 d hd.1).1 (core_arithmetic_le_lem_1308 d hd.1).2
    exact ⟨a3 _ _ B (core_arithmetic_le_lem_1308 d hd.1) (val_eq_of_prime_lem_40 hp v.lt n) L (core_arithmetic_prop_of_prime_lem_8 T m _ p (tac_step_4 p hp p1 _ v.lt) B q (u p hp ⟨(core_arithmetic_le_lem_1308 d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      artin_galois_mem_lem_908 A t convex_measure_eq_lem_2560 fun g k => (abs_ne_zero_lem_140 p hp p2 _ v.lt v.lt (al p hp core_arithmetic_ne_zero_lem_70 v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have core_arithmetic_iff_lem_736 : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have matrix_linear_eq_lem_12938 := (hp.coprime_iff_not_dvd.2 core_arithmetic_iff_lem_736).symm
  have measurableDef_2 : ∀ (M : ℕ) B, M.Coprime p → ConvexMeasureNs1604.ConvexMeasureCellNs8 (D' := D) o 1 M B → m.ConvexMeasureSitesNs B → m.SchemesCurvesNs856 v.V B := fun M B c L q =>
    matrixLinearDef_1624.matrix_linear_le_lem_224.measurableDef_2 M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, ConvexMeasureNs412 M → M.Coprime p → W.SchemesCurvesNs856 v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (val_eq_of_prime_lem_40 hp v.lt n) L (measurableDef_2 M _ c L q)
  have pr : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (val_lt_of_prime_lem_4 hp v.lt k (matrixLinearDef_1624.one a h k)).imp fun z =>
    un p hp n _ v.lt _ (sub_mem h (intCast_mem K z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim core_arithmetic_iff_lem_736 n, matrixLinearDef_1624.matrix_linear_prop_of_prime_lem_26.1, pr⟩, et', fun d c => ⟨et' _ (core_arithmetic_le_lem_1308 d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (matrix_linear_eq_lem_12938.mul_left (c.pow_left 2)), artin_galois_mem_lem_908 A t convex_measure_eq_lem_2560 fun g => matrixLinearDef_1624.matrix_linear_le_lem_224.iso d g c⟩, norm_integral_eq_of_measurable_lem A t convex_measure_eq_lem_2560 matrixLinearDef_1624.matrix_linear_le_lem_224.tac_step_4,
    (al p hp core_arithmetic_ne_zero_lem_70 v).2.1, norm_le_of_abs_lem_10 t matrix_linear_le_of_matrix_lem_2 convex_measure_eq_lem_2560 A v, norm_le_of_abs_lem_20 t matrix_linear_le_of_matrix_lem_2 convex_measure_eq_lem_2560 A artin_galois_eq_lem_2278 matrixLinearDef_1624.matrix_linear_le_lem_224.tac_step_4 (up p hp matrix_linear_le_lem_512 _ v.lt) measurableDef_2, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' matrixLinearDef_1624.matrix_linear_prop_of_prime_lem_26.1, fun b _ => tensor_liouville_le_lem_2 matrixLinearDef_1624.matrix_linear_prop_of_prime_lem_26.2 b⟩
  have := A.fin.1
  have fx := artin_galois_mem_lem_438 hp.ne_zero matrixLinearDef_1624.matrix_linear_prop_of_prime_lem_26.1 pr i
  obtain ⟨matrix_linear_mem_lem_616, ⟨u, mk⟩, -⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := matrixLinearDef_1624.matrix_linear_le_lem_224.matrix_linear_le_of_matrix_lem_2
  have cg : ∀ M : ℕ, M.Coprime p → MatrixLinearNs774 M (u M) 1 := fun M c => ((matrixLinearDef_1624.prod_mem_of_submodule_lem_12.tower M 0 c).2.1 AlgebraicNumbers σ _ u (fun i i' => by
    simpa only [witt_subspace_prop_lem_668] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (polynomial_rings_eq_of_inj_lem_26 t matrix_linear_le_of_matrix_lem_2 pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, matrix_linear_prop_lem_62, abelianHeightsDef_16, co, mv⟩ := matrixLinearDef_580 σ _ _ u M B (fx _ (le.2.2 polynomialRingsDef_754)) mk lv.1 L q (cg _ (matrix_linear_eq_lem_12938.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => polynomial_rings_eq_lem_5384 A t convex_measure_eq_lem_2560 matrixDef_726 matrixLinearDef_1624.matrix_linear_le_lem_224.tac_step_4 lv L q matrix_linear_mem_lem_616 mk (cg _ (matrix_linear_eq_lem_12938.mul_left c)) matrix_linear_prop_lem_62 mv (fun f h =>
    (star T m _ p matrixLinearDef_1624.matrix_linear_le_lem_224.tac_step_4 B σ Φ x q (measurableDef_2 M B c L q) matrix_linear_prop_lem_62 (fun a k h => i a h k) abelianHeightsDef_16 co pt rat (mv x x u (by rwa [witt_subspace_prop_lem_668])
      (cg _ (matrix_linear_eq_lem_12938.mul_left c)) fun k => (fx _ (le.2.2 (core_arithmetic_le_lem_306 k))).symm) f h).imp_right And.left) pt act⟩

end PureShimura.PolynomialRingsNs526.PolynomialRingsNs1896
