import Proofs.CoreArithmetic.PolynomialRingsNs410Sum10
import Proofs.CoreArithmetic.ArtinGaloisNs790CoreArithmeticEq
import Proofs.ArtinGalois.JArtinGaloisMem
import Proofs.CoreArithmetic.JCoreArithmeticNe
import Proofs.SchemesCurves.SchemesCurvesNs36AbsExistsMatrix
import Proofs.SchemesCurves.CoreArithmeticNs2796ArtinGalois1672

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K F M M' : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e}
  {j' : V (Fin g') →+ CoreArithmeticNs2664 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {π' : PolynomialRingsStruct384 (Fin g') →+ SchemesCurvesNs36.CoreArithmeticNs1034 B}

theorem schemes_curves_exists_lem_18 [NumberField K] (A : SchemesCurvesNs602 K) (hε : ∀ t, e (ε t) = ex t) (h : SchemesCurvesNs36.dim A = g) :
    ∃ (M : AlgClosureLoc10) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), CoreArithmeticNs1276 A X π := by
  obtain ⟨Ω, j, t⟩ := artin_galois_not_lem_34 A e h
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := SchemesCurvesNs36.ArtinGaloisNs1088.map A (i := algebraMap K AlgebraicNumbers) e rfl
  have inj : Function.Injective io := SchemesCurvesNs36.inj_prop_lem_106 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : CoreArithmeticNs2664 A e} (q : n • y = 0) : ∃ P, io P = y :=
    SchemesCurvesNs36.artin_galois_eq_lem_10586 (SchemesCurvesNs36.schemes_curves_eq_lem_2082 sumDef_10) rfl z q
  have tor : ∀ {n} {a : PolynomialRingsStruct384 (Fin g)}, n • a ∈ MatrixLinearNs2444 _ → (m * n) • j (linear_recurrence_eq_of_computable_lem a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (schemes_curves_iff_lem_218.2 ha)
  choose π₀ hπ using fun a : PolynomialRingsStruct384 (Fin g) => show ∃ y, io y = j (IsSchemesCurvesIffPred24 g a) by
    obtain ⟨n, n0, hn⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A := AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (linear_recurrence_eq_of_computable_lem a) := hπ
  have fx (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ (CoreArithmeticNs2664 A e) :=
    { toFun σ := (val_lt_lem_128 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
        change SchemesCurvesNs36.specMap (RingHom.id ℂ) ≫ P.artinGaloisDef_16 = _
        simp [SchemesCurvesNs36.specMap])
      map_mul' σ τ := LinearMap.ext fun P => SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
        change SchemesCurvesNs36.specMap ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.artinGaloisDef_16 =
          SchemesCurvesNs36.specMap (σ.1 : ℂ →+* ℂ) ≫ SchemesCurvesNs36.specMap (τ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16
        simp [SchemesCurvesNs36.specMap]) }
  have convexMeasureDef_662 (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) (ν : CoreArithmeticNs92 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
    change SchemesCurvesNs36.specMap (σ.1 : ℂ →+* ℂ) ≫ SchemesCurvesNs36.specMap e ≫ _ =
      SchemesCurvesNs36.specMap e ≫ SchemesCurvesNs36.specMap (ν.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, SchemesCurvesNs36.SchemesCurvesNs34.schemes_curves_eq_lem_1962, SchemesCurvesNs36.SchemesCurvesNs34.schemes_curves_eq_lem_1962]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, finrankDef_12, lc, hΦ⟩ := J.PolynomialRingsNs2238.artin_galois_eq_lem_88 (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.combinatorics_graph_eq_lem_462 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := SchemesCurvesNs36.abs_exists_of_matrix_lem_2 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := artin_galois_eq_lem_5200 e (fx σ)
      rw [convexMeasureDef_662 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.IsCombinatoricsGraphNePred (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((finrankDef_12.ex r).trans (hε r).symm)
  have galois_mem_lem_4 (γ : CoreArithmeticNs92 M) (σ : CoreArithmeticNs92 K) (q : σ.1 = γ.1) (a a' : PolynomialRingsStruct384 (Fin g)) (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_7044 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, convexMeasureDef_662 _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := core_arithmetic_eq_lem_17312 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.core_arithmetic_prop_lem_1202 finrankDef_12 c0 lc ⟨max m' (max m 2), ?_⟩, finrankDef_12⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, galois_mem_lem_4, j, t, hπ⟩
  · rintro γ ⟨l, _, ι, l1, sqrtNormIntegralDef⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine galois_mem_lem_4 γ (tensor_liouville_le_lem_2 le γ) rfl a a (SchemesCurvesNs36.ArtinGaloisNs1088.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ sqrtNormIntegralDef (π a).hom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg SchemesCurvesNs36.ArtinGaloisNs1088.hom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact schemes_curves_iff_lem_238.1 (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, MatrixLinearNs996, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.combinatorics_graph_eq_lem_462 (io y)
    obtain ⟨a, rfl⟩ := schemes_curves_exists_lem_32 MatrixLinearNs996.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
