import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExists
import Proofs.MatrixLinear.CombinatoricsGraphNs30MatrixLinearEq
import Proofs.MatrixLinear.CoreArithmeticNs2522SchemesCurvesExists
import Proofs.SchemesCurves.CoreArithmeticNs2522Tor
import Proofs.MatrixLinear.CoreArithmeticNs2522CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522InjEqPred4

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CoreArithmeticNs1168.K CategoryTheory AlgebraicGeometry Matrix

variable {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} {ι : Type} {F : SchemesCurvesNs684 A e g}
  {X : CombinatoricsGraphNs30 g k (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))}

private theorem SchemesCurvesNs684.AbelianHeightsNs8.schemes_curves_eq_lem_3604 (cover : F.AbelianHeightsNs8 X) {σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)} {s : CoreArithmeticNs92 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : CoreArithmeticNs1034 A, n • P = 0 → s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, ArtinGaloisNs1088.map A e rfl P = y :=
    SchemesCurvesNs36.artin_galois_eq_lem_10586 (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (SchemesCurvesNs36.schemes_curves_eq_lem_2082 PolynomialRingsNs410.sumDef_10) rfl n₀ hy
  refine ArtinGaloisNs1088.ext ?_
  conv_rhs => rw [← h P (SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) e rfl
    ((map_nsmul (ArtinGaloisNs1088.map A e rfl) n P).trans (hy.trans (map_zero (ArtinGaloisNs1088.map A e rfl)).symm)))]
  rw [cover.2]
  change specMap (σ.1 : ℂ →+* ℂ) ≫ specMap e ≫ P.artinGaloisDef_16 = specMap e ≫ specMap (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.artinGaloisDef_16
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (specMap · ≫ P.artinGaloisDef_16) (RingHom.ext hs)

private theorem SchemesCurvesNs684.AbelianHeightsNs8.surj_exists_lem_12 [Fintype ι] (cover : F.AbelianHeightsNs8 X) {ψ : ι → V (Fin g) → ℂ}
    (s : X.SchemesCurvesNs554 ψ) : ∃ (B : SchemesCurvesNs602 K) (c : WittSubspaceNs1084 B.X ι) (u : V (Fin g) →+ ArtinGaloisNs1088 B (e.comp (algebraMap K AlgebraicNumbers))),
      Isomorphic A B ∧ Function.Surjective u ∧ ∀ a, c.SchemesCurvesNs414 (u a).artinGaloisDef_16 (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.matrix_linear_exists_lem_94
  have core_arithmetic_prop_lem_1492 (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ := artin_galois_mem_lem_1382 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.matrix_linear_eq_lem_2868
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).core_arithmetic_eq_lem_7988 n₀ (fun y => cover.schemes_curves_eq_lem_3604 (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) core_arithmetic_prop_lem_1492
  obtain ⟨B, c, u, hu⟩ := tor.witt_subspace_exists_lem_108 K fun σ hσ =>
    h.schemes_curves_exists_lem_314 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((matrix_linear_eq_lem_10028 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.val_fld_6328.1, F'.val_fld_6328.2, F'.val_fld_6328.3, F'.val_fld_6328.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (convex_measure_exists_lem_240 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.mvpolyPolyIdealDef_66, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom, core_arithmetic_eq_lem_21912.schemes_curves_prop_lem_950 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := SchemesCurvesNs286.T.prime_spectrum_ideal_prop_lem e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.galois_mem_lem_4 (g := γ) hσ (hQ'.trans ha') _).2 (h.artin_galois_eq_lem_36 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (ArtinGaloisNs1088.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change specMap (σ : ℂ →+* ℂ) ≫ specMap e ≫ Q.artinGaloisDef_16 = specMap e ≫ specMap (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ Q.artinGaloisDef_16
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (specMap · ≫ Q.artinGaloisDef_16) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).smul.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem schemes_curves_eq_lem_2510 : IsSubmodulePrimeExistsPred2 := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := matrix_linear_exists_lem_208 A e
  obtain ⟨Y, law⟩ := X.convex_measure_exists_lem_198
  have fix {σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)} {s : CoreArithmeticNs92 K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : CoreArithmeticNs1034 A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) : Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.prop_fld_1796 σ a a).2 (cover.schemes_curves_eq_lem_3604 hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← core_arithmetic_lt_lem_812, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ => (SchemesCurvesNs36.PolynomialRingsNs606.core_arithmetic_mem_lem_1274 (SchemesCurvesNs36.PolynomialRingsNs606.core_arithmetic_finite_lem_4 PolynomialRingsNs410.sumDef_10 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := SchemesCurvesNs286.T.artin_galois_eq_lem_5200 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : CoreArithmeticNs92 K := ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1
        ((SchemesCurvesNs36.CoreArithmeticNs40.val_iff_lem_74 ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form matrix_linear_eq_zero_of_matrix_sum_lem fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, combinatorics_graph_eq_lem_462, co⟩ := SchemesCurvesNs684.AbelianHeightsNs8.surj_exists_lem_12 (F := F) (X := X.tensorLiouvilleDef_6 t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [matrix_linear_eq_lem_5394, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.matrix_linear_eq_of_submodule_lem_32 t₀ form matrix_linear_eq_zero_of_matrix_sum_lem fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, combinatorics_graph_eq_lem_462.comp fun a => ⟨_, core_arithmetic_exists_lem_126 t₀ a⟩, fun a => ?_⟩
  change c.SchemesCurvesNs414 (u (t • a)).artinGaloisDef_16 _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), core_arithmetic_exists_lem_126 s₀] using co (t • a)

end CoreArithmeticNs2522
