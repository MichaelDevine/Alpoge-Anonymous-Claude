import Proofs.PolynomialRings.PolynomialRingsNs1708MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs1708PolynomialRingsLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.C.PolynomialRingsNs1708
open Matrix MvPolynomial PureShimura PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 PureShimuraBounds.K.P
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 AlgebraicNumbers)
open CoreArithmeticNs3762 (WittSubspaceNs8 coeff_deg_sum_mem_lem)
open M (polynomial_rings_eq_lem_4492 MatrixLinearNs14 IsMatrixLinearEqPred1538 IsMultiplicativeSpectrumPoint GeneralPosition IsPolynomialRingsExistsPred142 IsMatrixLinearExistsPred330)
variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (r1 : IsMatrixLinearEqPred1538 F) {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {R n : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
include g in
theorem artin_galois_le_lem_954 (k : ℕ) (l : k ≤ 9 := by omega) (x : ℕ) : A k x ≤ F x := core_arithmetic_le_lem_2526 g (n := 1) l x
theorem polynomial_rings_eq_lem_3570 (h : GeneralPosition ξ) {a : MatrixLinearNs1998 m n} (e : ∃ x, a.ArtinGaloisNs846 x) : a.ArtinGaloisNs846 ξ := fun z => e.elim fun x u => u (by
  rw [h (z.trans (map_zero _).symm), map_zero])
variable (ms : M.ArtinGaloisNs2070 m R) (p : CoreArithmeticNs4008 ξ ε) {a : MatrixLinearNs1998 m n}
include r1 p
theorem polynomial_rings_prop_lem_1962 (i : a.ArtinGaloisNs846 ξ) {f : T.F} {Φ : T.R} {e k : ℕ} (l : e ≤ F R) (q : T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ)
    (l' : 20 ≤ k := by omega) : (ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 k) (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ Φ) → ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 (k + 1)) (polynomial_rings_eq_lem_4492 m ξ) (ε f)) ∧
      (ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 k) (polynomial_rings_eq_lem_4492 m ξ) (ε f) → ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 (k + 1)) (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ Φ)) := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) e 1 := ⟨l⟩
  have u : ∀ {x}, IsMultiplicativeSpectrumPoint m R x → ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 k) (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ x) := fun h =>
    polynomial_rings_eq_lem_1490 (i := 1) (matrix_linear_eq_lem_7370 (polynomial_rings_eq_lem_1348 ms.1 h ξ) (artin_galois_le_lem_954 g 1 (by omega) R))
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) (diff_deriv_eq_lem ℂ (m.κ → ℂ)) 1 := ⟨absDef _ _ _⟩
  have o := matrix_linear_eventually_lem_124 p q
  have i' : T.ev ξ (m.z (a.I 0) * m.J a.I) ≠ 0 := i
  rw [map_mul] at o i'
  exact val_iff_lem_160 (s := coreArithmeticDef_1832 g ms.1.1) r1 o i' (u (matrix_linear_exists_lem_980 ms.1 (a.I 0))) (u (ms.2 a.I)) l'
theorem polynomial_rings_prop_lem_1700 (kl : IsSumEqPred50) (matrix_linear_exists_lem_470 : IsMvpolyPolyTotDegExistsPred8 F) {D : PolynomialRingsNs280} {K : MatrixLinearNs826.CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {ψ : T.F →+* μ.M} {c : MatrixLinearNs2048.MatrixLinearNs44 μ n} (i : a.ArtinGaloisNs846 ξ) {N : ℕ} (l : N ≤ R)
    (γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = matrixMatrixDef_4 c w b w' b' ∧ ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 30) (polynomial_rings_eq_lem_4492 m ξ) (ε f))
    {L : Subring T.F} {P : MatrixLinearNs1610 L N n} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ok : P.ConvexMeasureSitesNs2) (hs : a.ConvexMeasureNs74 P)
    (re : Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i))) (bs : ∀ i, (w i).length ≤ 2 ∧ P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i) = Pi.single i 1) :
    (∀ u e i, u.length ≤ 3 → ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 32) (polynomial_rings_eq_lem_4492 m ξ) (ε (P.mvpoly_poly_ideal_eq_zero_lem_10 u e i))) ∧
      (∀ i j k, ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 32) (polynomial_rings_eq_lem_4492 m ξ) (ε (P.Γ i j k))) ∧ ∀ j i k, ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 37) (polynomial_rings_eq_lem_4492 m ξ) (ε (P.c j i k)) := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) (diff_deriv_eq_lem ℂ (m.κ → ℂ)) 1 := ⟨absDef _ _ _⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) N 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) n 0 := ⟨a.hn.trans_le ms.1.2.2.2.1⟩
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_1832 g ms.1.1
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := kl D K μ n c N L P _ _ re
  have core_arithmetic_le_lem_1308 := fun i => (bs i).1.trans (Nat.le_succ 2)
  choose γ h1 h2 using fun u e (h : List.length u ≤ 3) j => γ u e (w j) (b j) h (core_arithmetic_le_lem_1308 j)
  have y : (of fun i j => γ (w i) (b i) (core_arithmetic_le_lem_1308 i) j) * (of fun i j => ((P.c i * P.c j).trace : T.F)) = 1 :=
    Matrix.map_injective ψ.injective (by
      show Matrix.map _ ψ = Matrix.map _ ψ
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero ψ) (map_one ψ), ← linear_recurrence_eq_lem_486]
      exact congrArg (· * _) (Matrix.ext fun i j => (h1 _ _ _ _).trans (core_arithmetic_eq_lem_4392 c w w b b i j).symm))
  have y' := congrArg (Matrix.map · ε) y
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero ε) (map_one ε)] at y'
  have hj : ∀ u e i, u.length ≤ 3 → ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 32) (polynomial_rings_eq_lem_4492 m ξ) (ε (P.mvpoly_poly_ideal_eq_zero_lem_10 u e i)) := fun u e i h =>
    IsSubmoduleMatrixMatrixIffPred (s := coreArithmeticDef_1832 g ms.1.1) r1 (artin_galois_le_lem_954 g 2) (r := fun i => ε (P.mvpoly_poly_ideal_eq_zero_lem_10 u e i)) (v := fun j => ε (γ u e h j)) (funext fun j => by
      have : ∑ i, (P.mvpoly_poly_ideal_eq_zero_lem_10 u e i : T.F) * γ (w i) (b i) (core_arithmetic_le_lem_1308 i) j = γ u e h j := ψ.injective (by
        rw [h1, matrixMatrixDef_4, ← matrix_linear_eq_lem_6964 re, ← dotProduct_mulVec]
        simp only [map_sum, map_mul, h1]
        rfl)
      rw [← this]
      simp only [map_sum, map_mul]
      rfl) y' (fun i j => h2 _ _ _ _) (fun j => h2 _ _ _ _) i
  refine ⟨hj, matrix_linear_exists_lem_284 (s := coreArithmeticDef_1832 g ms.1.1) r1 ok (ε.comp L.subtype) bs (fun k j x h => ?_) hj fun b j k =>
    (ψ.injective.comp Subtype.val_injective) (linear_recurrence_eq_lem_500 b j k)⟩
  rw [Sc.computable_eq_lem_30, RingHom.comp_apply, Subring.subtype_apply, (hs j).2]
  exact matrix_linear_exists_lem_470 T m _ (polynomial_rings_le_lem_500 ms.1 ((coreArithmeticDef_1832 g ms.1.1).up (i := 0))) ξ ε p n a j x i h
omit p
include g
theorem mvpoly_poly_lin_indep_iff_lem_2 (fr : IsMatrixLinearExistsPred404) (gb : IsSchemesCurvesExistsPred132) (kl : IsSumEqPred50) (no : IsPolynomialRingsExistsPred142 F) (en : IsMatrixLinearExistsPred330 F) (matrix_linear_exists_lem_470 : IsMvpolyPolyTotDegExistsPred8 F) (core_arithmetic_ne_zero_lem_632 : IsDetExistsPred12 F) (mvpolyPolyDef_950 : IsSchemesCurvesEqPred46 F) : IsSchemesCurvesEqPred18 (IsCombinatoricsGraphLePred60 F) :=
    fun T D o C m is R s E₀ K μ ψ a c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 ex hc hr l H ν 𝒬 sh w b hw Q hQ e => by
  have ms := matrix_linear_le_lem_2338.2.1
  obtain ⟨f, ⟨e', he, Φ, fx, -, dg, q⟩, hf⟩ := core_arithmetic_ne_zero_lem_632.2 T D o C m is R s E₀ K μ ψ a c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 ex hc hr l H ν 𝒬 sh w b hw Q hQ e
  refine ⟨f, ⟨e', he.trans ((coreArithmeticDef_1832 g ms.1.1).up (i := 1) (j := 99)), Φ, fx, ?_, dg, q⟩, hf⟩
  obtain ⟨ξ, mvpolyPolySuppDef_90⟩ := (no T m R ms.1).2.1
  obtain ⟨ε, p⟩ := mvpolyPolySumDef mvpolyPolySuppDef_90
  have i := polynomial_rings_eq_lem_3570 mvpolyPolySuppDef_90 ex
  have r := hr ξ i
  have up := fun k => polynomial_rings_le_lem_500 ms.1 ((coreArithmeticDef_1832 g ms.1.1).up (i := 0) (j := k))
  have γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = matrixMatrixDef_4 c w b w' b' ∧ ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 g ms.1.1).convex_measure_le_lem_54 30) (polynomial_rings_eq_lem_4492 m ξ) (ε f) :=
    fun w b w' b' h h' => by
      obtain ⟨f, h, e, he, Φ, -, sp, -, q⟩ := mvpolyPolyDef_950 T D o C m is R s E₀ K μ ψ a c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 ex hc hr w b w' b' h h'
      exact ⟨f, h, (polynomial_rings_prop_lem_1962 g r1 ms p i he q).1 (polynomial_rings_eq_lem_1490 (i := 2) (matrix_linear_eq_lem_7370 (polynomial_rings_eq_lem_1348 (up 1) sp ξ) (artin_galois_le_lem_954 g 1 (by omega) _)))⟩
  obtain ⟨P, w₀, b₀, ok, hs, re, -, bs⟩ := gb T D o m K μ ψ _ a c ξ (linearRecurrenceDef_30 T m.Γ ξ) abs_exists_lem_148 hc hr i (fun _ => Iff.rfl) s E₀ matrixMatrixDef_114
  have cs := (polynomial_rings_prop_lem_1700 g r1 ms p kl matrix_linear_exists_lem_470 i sh.sz.1.1 γ ok hs re fun i => ⟨(bs i).1, (bs i).2.1⟩).2.2
  have polynomial_rings_eq_lem_1228 := fun f => (abs_exists_lem_148.val ξ f _).1 (p.2 f)
  obtain ⟨-, ⟨g₀, k, mk, gi, mvpoly_poly_eq_zero_of_prime_val_lem⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh.toPolynomialRingsNs1658 matrixMatrixDef_114 K μ c _ P _ _ _ (ε.comp (Subring.subtype _)) ok re r fun f => polynomial_rings_eq_lem_1228 f
  obtain ⟨⟨c₀, core_arithmetic_iff_lem_206⟩, ⟨𝒟, core_arithmetic_le_lem_2850⟩, -⟩ := sh.inv
  replace core_arithmetic_iff_lem_206 := fun g => (core_arithmetic_iff_lem_206 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c₀.factorial_ne_zero)⟩ g).1
  have ev : ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), MatrixLinearNs1360 μ (o.pr ξ) (of fun i => c.row (w i) (b i))
    ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ))) := fun w b i j => ⟨coeff_le_lem_120 r _ _ _, rfl⟩
  have mvpolyPolyDef_862 : MatrixLinearNs1360 μ (o.pr ξ) (matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ := by
    rw [show matrix_linear_mem_lem_2370 D.L μ.M = (matrix_linear_mem_lem_2370 D.L ℂ).map (algebraMap ℂ μ.M) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℂ μ.M) _).symm, sum_iff_lem_76]
    exact .const r.1 _
  have measurableDef_2 : MatrixLinearNs1360 μ (o.pr ξ) (of fun i => c.row (w i) (b i))ᵀ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ)))ᵀ := fun i j => ev w b j i
  have e1 := mvpoly_poly_surj_eq_lem_4 r.1 (((MatrixLinearNs1360.const r.1 E₀).mul r.1 mvpolyPolyDef_862).mul r.1 measurableDef_2) Q e
  have e2 := ((ev w₀ b₀).mul r.1 mvpolyPolyDef_862).mul r.1 measurableDef_2
  rw [← hf, (polynomial_rings_eq_lem_1228 f).2, ← matrix_linear_eq_lem_1518, ← ((core_arithmetic_iff_lem_206 k).1 mk).2 Q hQ, ← matrix_linear_eq_lem_10842, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mvpoly_poly_eq_zero_of_prime_val_lem, Matrix.mul_assoc g₀,
    Matrix.mul_assoc g₀] at e1
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) (diff_deriv_eq_lem ℂ (m.κ → ℂ)) 1 := ⟨absDef _ _ _⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) s.N 0 := ⟨sh.sz.1.1⟩
  have : PolynomialRingsNs1906 (coreArithmeticDef_1832 g ms.1.1) s.L 0 := ⟨sh.sz.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) e' 1 := ⟨he⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) T.k 0 := ⟨ms.1.2.2.2.2.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g ms.1.1) T.n 0 := ⟨ms.1.2.2.2.1⟩
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_1832 g ms.1.1
  have z := val (s := coreArithmeticDef_1832 g ms.1.1) (a := polynomial_rings_eq_lem_4492 m ξ) r1 (artin_galois_le_lem_954 g 2) (sh.sz.2.2.2.2 Q hQ) (IsCoreArithmeticEqPred2 ms.1.1) 𝒟 (fun h u => by
    obtain ⟨δ, d, k, mk, t⟩ := core_arithmetic_le_lem_2850 h (sh.submodule_eq_lem_354.1 ▸ u)
    exact ⟨δ, d, k, ((core_arithmetic_iff_lem_206 k).1 mk).2 Q hQ, t⟩) gi.1 gi.2.1 (fun j i k => polynomial_rings_eq_lem_1490 (cs j i k)) (fun i j => by
      obtain ⟨f, h, t⟩ := γ (w₀ i) (b₀ i) (w j) (b j) ((bs i).1.trans (Nat.le_succ 2)) ((hw j).trans (Nat.le_succ 2))
      exact (((polynomial_rings_eq_lem_1228 f).2.symm.trans (congrArg _ (h.trans (core_arithmetic_eq_lem_4392 c w₀ w b₀ b i j).symm))).trans (e2 i j).2) ▸ polynomial_rings_eq_lem_1490 t) e
  rw [← e1] at z
  have matrix_linear_mem_lem_1776 := (en T m _ (up 63) Φ).1 ξ mvpolyPolySuppDef_90 ((polynomial_rings_prop_lem_1962 g r1 ms p i he q).2 z)
  have matrix_linear_ne_zero_lem_38 := ((en T m _ (up 64) Φ).2 (by rw [Sc.computable_eq_lem_30]; exact matrix_linear_mem_lem_1776)).2.2.1 _ (absDef _ _ _) dg fx
  exact polynomial_rings_eq_lem_2570 matrix_linear_ne_zero_lem_38 (((coreArithmeticDef_1832 g ms.1.1).computable_eq_lem_30 64).ge.trans ((coreArithmeticDef_1832 g ms.1.1).up (j := 99)))
end PureShimuraBounds.C.PolynomialRingsNs1708
