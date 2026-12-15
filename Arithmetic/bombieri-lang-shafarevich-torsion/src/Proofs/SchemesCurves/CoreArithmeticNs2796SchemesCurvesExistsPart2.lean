import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.CoreArithmetic.PolynomialRingsNs410Sum10
import Proofs.CoreArithmetic.ArtinGaloisNs790CoreArithmeticEq
import Proofs.ArtinGalois.JArtinGaloisMem
import Proofs.CoreArithmetic.JCoreArithmeticNe
import Proofs.SchemesCurves.SchemesCurvesNs36AbsExistsMatrix
import Proofs.SchemesCurves.CoreArithmeticNs2796ArtinGalois1672

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M L : AlgClosureLoc10} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem schemes_curves_exists_of_matrix_lem_2 {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e} (t : SchemesCurvesNs116 A Ω j)
    (hε : ∀ t, e (ε t) = ex t) : ∃ (M : AlgClosureLoc10) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _),
      CoreArithmeticNs1276 A X π ∧ X.Ω = Ω ∧ ∀ a, ArtinGaloisNs1088.map A e rfl (π a) = j (linear_recurrence_eq_of_computable_lem a) := by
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
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.core_arithmetic_prop_lem_1202 finrankDef_12 c0 lc ⟨max m' (max m 2), ?_⟩, finrankDef_12⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, galois_mem_lem_4, j, t, hπ⟩, rfl, hπ⟩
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

theorem schemes_curves_eq_of_matrix_lem_46 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j => (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, CoreArithmeticNs1168.K.convex_measure_exists_lem_240]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem schemes_curves_prop_of_matrix_lem_2 {σ : K →+* ℂ} {U} {t : Fin g → _} {u : _ →+ ArtinGaloisNs1088 A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : SchemesCurvesNs36.dim A = g) (x : SchemesCurvesStruct78 (U := U) t u) (s : MatrixLinearNs1282 Ω) (MatrixLinearNs996 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : AlgClosureLoc10) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), CoreArithmeticNs1276 A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K AlgebraicNumbers) = σ ∧ ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => polynomial_rings_mem_lem_468 e (x := ex t)
    (let _ := e.toAlgebra; (PolynomialRingsNs1402.matrix_linear_eq_lem_9814 t).tower_top AlgebraicNumbers)
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  let j : V (Fin g) →+ CoreArithmeticNs2664 A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ convex_measure_exists_lem_240 Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ CoreArithmeticNs1946 g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := abs_iff_lem_32.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← schemes_curves_eq_of_matrix_lem_46]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := schemes_curves_exists_of_matrix_lem_2 (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← schemes_curves_eq_of_matrix_lem_46, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, MatrixLinearNs996, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => SchemesCurvesNs36.inj_prop_lem_106 A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (schemes_curves_iff_lem_238.2 z)]

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
