import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixEq1502
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart22
import Proofs.SchemesCurves.TPrimeSpectrumIdeal
import Proofs.PolynomialRings.CoreArithmeticNs896PolynomialRings266

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CoreArithmeticNs1168.K CategoryTheory AlgebraicGeometry

variable {K : AlgClosureLoc10} [NumberField K] {A A' : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : CombinatoricsGraphNs30 g k C Γ}
  {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem CombinatoricsGraphNs30.IsModel.tor (h : X.IsModel ψ f Λ)
    (core_arithmetic_prop_lem_1492 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) : PolynomialRingsNs410.WittSubspaceNs24 e Λ f := by
  obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => matrix_linear_exists_lem_1038 e
    (core_arithmetic_prop_lem_1492 i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem CombinatoricsGraphNs30.IsModel.artin_galois_eq_lem_36 (h : X.IsModel ψ f Λ) (s : X.SchemesCurvesNs554 ψ) {σ : Γ} {n : ℕ} (n₀ : n ≠ 0) {a a' : V (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : PolynomialRingsNs410.IsSchemesCurvesExistsPred122 f σ.1 (convex_measure_exists_lem_240 X.Ω a) (convex_measure_exists_lem_240 X.Ω a') := by
  obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (convex_measure_exists_lem_240 X.Ω (n • b')) (convex_measure_exists_lem_240 X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul, sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.matrix_linear_eq_lem_2868 σ i n b b' n₀ (by rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem CombinatoricsGraphNs30.IsModel.schemes_curves_exists_lem_314 (h : X.IsModel ψ f Λ) (s : X.SchemesCurvesNs554 ψ) (tor : PolynomialRingsNs410.WittSubspaceNs24 e Λ f) (σ : Γ) :
    ∃ φ, PolynomialRingsNs410.IsSchemesCurvesPropPred98 (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨γ, hγ⟩ := CoreArithmeticNs1168.artin_galois_eq_lem_3958 e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧ X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine CoreArithmeticNs1650.CoreArithmeticNs896.polynomial_rings_prop_lem_266 tor (fun x => (hγ x).symm) (fun z n n₀ m => ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.artin_galois_eq_lem_36 s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.artin_galois_eq_lem_36 s n₀ ha ha', h.artin_galois_eq_lem_36 s n₀ hb hb', h.artin_galois_eq_lem_36 s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem abelian_heights_exists_lem_34 [Fintype ι] (frames : IsSchemesCurvesExistsPred94) (linear : SchemesCurvesNs18) {F : SchemesCurvesNs684 A e g}
    {X : CombinatoricsGraphNs30 g k _ _} (cover : F.AbelianHeightsNs8 X) {ψ : ι → V (Fin g) → ℂ} {f Λ} (s : X.SchemesCurvesNs554 ψ) (h : X.IsModel ψ f Λ)
    (core_arithmetic_prop_lem_1492 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : SchemesCurvesNs602 K) (c : WittSubspaceNs1084 A'.X ι), Isomorphic A A' ∧
      (∀ y : ι → AlgebraicNumbers, (e ∘ y = fun i => ψ i 0) → c.SchemesCurvesNs414 (0 : CoreArithmeticNs1034 A').artinGaloisDef_16 y) ∧
      ∀ y : ι → AlgebraicNumbers, (∃ P : CoreArithmeticNs1034 A', c.SchemesCurvesNs414 P.artinGaloisDef_16 y) ↔ y ≠ 0 ∧ ∃ z, ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) core_arithmetic_prop_lem_1492
  obtain ⟨B, c, u, hu⟩ := tor.witt_subspace_exists_lem_108 K fun σ hσ =>
    h.schemes_curves_exists_lem_314 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.val_fld_6328.1, F'.val_fld_6328.2, F'.val_fld_6328.3, F'.val_fld_6328.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (convex_measure_exists_lem_240 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → AlgebraicNumbers) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : SchemesCurvesNs36.CoreArithmeticNs1034 B, c.ArtinGaloisNs1958 Q.artinGaloisDef_16 y ∧ SchemesCurvesNs36.ArtinGaloisNs1088.map B e rfl Q = u z := fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.core_arithmetic_prop_lem_28 c (algebraMap K AlgebraicNumbers) e (P := (u z).hom) ((hu.co z).smul.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, SchemesCurvesNs36.ArtinGaloisNs1088.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.mvpolyPolyIdealDef_66, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    linear.schemes_curves_prop_lem_950 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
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
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 := PolynomialRingsNs410.inj_prop_lem_2 B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (SchemesCurvesNs36.ArtinGaloisNs1088.map B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).smul.1 (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end CoreArithmeticNs2522
