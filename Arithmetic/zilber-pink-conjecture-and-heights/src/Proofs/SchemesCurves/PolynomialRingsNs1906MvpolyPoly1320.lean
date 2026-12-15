import Proofs.MatrixLinear.PolynomialRingsNs1906PolynomialRingsNs1196
import Proofs.CombinatoricsGraph.PolynomialRingsNs1906MatrixLinearEq
import Proofs.PolynomialRings.MatrixLinearNs2644NormIff

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.C.PolynomialRingsNs1906
open Matrix MvPolynomial PureShimura PureShimura.MatrixLinearNs2048 K K.P PolynomialRingsNs274
open CoreArithmeticNs3762 (WittSubspaceNs8)
open Ideal.Quotient (mk)
attribute [local irreducible] tensorPower
variable {c : Sc} {s : WittSubspaceNs8} {σ τ B U U' : Type} [Fintype σ] [Fintype τ] [CommRing B] [CommRing U] [CommRing U'] {R m : ℕ} {ρ : σ → B}
  {P : MatrixLinearNs1610 B s.N s.m} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {υ : τ → U} {φ : B →+* U} {J : Fin s.N → Fin s.N × Fin s.N}
  {S : Finset (CoreArithmeticNs1920 s.N ℚ)}

variable (P φ) in
def mvpolyPolyDef_1320 (y : IsArtinGaloisLtPred22 s → U) (z : Fin s.N → U) (Q : MvPolynomial (Fin s.N) ℤ) : U := eval z (artin_galois_le_lem_2234 (Int.castRingHom U) (artinGaloisDef_1108 y) Q - map φ (P.τ Q))
theorem mvpoly_poly_supp_mem_lem_68 (ψ : U →+* U') (y z Q) : ψ (mvpolyPolyDef_1320 P φ y z Q) = mvpolyPolyDef_1320 P (ψ.comp φ) (ψ ∘ y) (ψ ∘ z) Q := by
  rw [mvpolyPolyDef_1320, map_eval, map_sub, mvpoly_poly_eq_lem_2352, MvPolynomial.map_map]; rfl
theorem supp_coeff_sum_mem_lem_40 (y z Q) : mvpolyPolyDef_1320 P φ y z Q = aeval (artinGaloisDef_1108 y *ᵥ z) Q - ∑ e ∈ (P.τ Q).support, φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i := by
  rw [mvpolyPolyDef_1320, map_sub, eval_map, eval₂_eq' φ, artin_galois_le_lem_2234, eval₂_comp_left, aeval_def]
  congr 2
  · exact RingHom.ext_int _ _
  · ext i; simp [mulVec, dotProduct]
theorem prime_val_lt_lem_6 (y : IsArtinGaloisLtPred22 s → U) (i j) : artinGaloisDef_1108 y i j = y (some (i, j)) := rfl
theorem schemes_curves_eq_of_prime_val_lem {V : ValuationSubring ℂ} {p : ℕ} (hp : p.Prime) (v : V.valuation p < 1) {M : ℤ} (h : ¬(p : ℤ) ∣ M) : IsUnit (M : V) := by
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h).map (Int.castRingHom V)
  exact isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u =>
    v.ne (by simpa using (V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right u)))
section
variable [r : CoreArithmeticNs1070 c R 0] (matrix_linear_le_lem_2338 : ConvexMeasurePermNs s.L R)
include r matrix_linear_le_lem_2338
theorem polynomialRingsDef_12 : CoreArithmeticNs1070 c s.N 0 := ⟨matrix_linear_le_lem_2338.1.trans r.le⟩
theorem matrix_linear_le_lem_2276 (i j k) : CoreArithmeticNs1070 c (s.L.c i j k).natAbs 0 := ⟨(Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (matrix_linear_le_lem_2338.2 i j k))).trans r.le⟩
variable [CoreArithmeticNs1070 c (Fintype.card τ) 8] [CoreArithmeticNs1070 c m 0]
theorem det_prop_lem_12 {g : CoreArithmeticNs1920 s.N U} (h : ∀ i j, ConvexMeasureSitesNs c υ (g i j) 9) :
    (∀ i j, ConvexMeasureSitesNs c υ (PolynomialRingsNs1196 J g i j) 15) ∧ ConvexMeasureSitesNs c υ (PureShimura.matrix_linear_mem_lem_2370 s.L U).det 20 ∧ ConvexMeasureSitesNs c υ (detDef_14 m J g) 25 := by
  have := polynomialRingsDef_12 (c := c) matrix_linear_le_lem_2338
  have := matrix_linear_le_lem_2276 (c := c) matrix_linear_le_lem_2338
  have a (i j : Fin s.N) : ConvexMeasureSitesNs c υ (PolynomialRingsNs1196 J g i j) 15 := by rw [PolynomialRingsNs1196, of_apply]; exact .convexMeasureDef_16 15
  have b (i j : Fin s.N) : ConvexMeasureSitesNs c υ (PureShimura.matrix_linear_mem_lem_2370 s.L U i j) 15 := by
    rw [show PureShimura.matrix_linear_mem_lem_2370 s.L U i j = ∑ p : Fin s.N × Fin s.N, (s.L.c i p.1 p.2 : U) * s.L.c j p.2 p.1 by
      simp [PureShimura.matrix_linear_mem_lem_2370, trace, mul_apply, Fintype.sum_prod_type]]
    exact .convexMeasureDef_16 15
  exact ⟨a, .convexMeasureDef_16 20, by rw [detDef_14]; exact .convexMeasureDef_16 25⟩
variable (pd : IsMvpolyPolyCoeffLePred24 R ρ P 𝒬) (hρ : ∀ i, ConvexMeasureSitesNs c υ (φ (ρ i)) 8) {n z : Fin s.N → U} {y : IsArtinGaloisLtPred22 s → U} (hy : ∀ j, ConvexMeasureSitesNs c υ (y j) 8)
include pd hρ
omit matrix_linear_le_lem_2338 in
theorem schemes_curves_eq_lem_1906 {a : B} (h : MatrixLinearNs2678 R ρ a) : ConvexMeasureSitesNs c ρ a 8 ∧ ConvexMeasureSitesNs c υ (φ a) 9 := by
  obtain ⟨f, p, rfl⟩ := h
  have := ConvexMeasureSitesNs.matrix_linear_le_lem_4 (c := c) (υ := ρ) (j := 8) (n := ⟨pd.1.1.trans (absDef c R 8)⟩) p
  exact ⟨this, this.ev φ hρ⟩
include hy
theorem schemes_curves_eq_lem_2008 (hn : ∀ b, ConvexMeasureSitesNs c υ (n b) 9) (i) : ConvexMeasureSitesNs c υ (mvpoly_poly_exists_lem_76 P m J φ n y i) 30 := by
  have := polynomialRingsDef_12 (c := c) matrix_linear_le_lem_2338
  have := matrix_linear_le_lem_2276 (c := c) matrix_linear_le_lem_2338
  have := (det_prop_lem_12 (m := m) (J := J) (g := artinGaloisDef_1108 y) matrix_linear_le_lem_2338 fun i j => (hy _).up).2.2
  have (i : Fin s.N) := (schemes_curves_eq_lem_1906 pd hρ (pd.2.2.1 i).1).2
  have (i j k : Fin s.N) := (schemes_curves_eq_lem_1906 pd hρ ((pd.2.2.1 i).2 j k)).2
  rcases i with _ | b | ⟨_ | i, p⟩
  · rw [mvpoly_poly_exists_lem_76]; exact .convexMeasureDef_16 30
  · rw [mvpoly_poly_exists_lem_76]; exact .convexMeasureDef_16 30
  all_goals
    simp only [mvpoly_poly_exists_lem_76, Matrix.sub_apply, mul_apply, artinGaloisDef_1108, of_apply, MatrixLinearNs1610.ad, cont_eq_lem_14, PureShimura.ad, convexMeasureDef_422, diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, Function.comp]
    exact .convexMeasureDef_16 30
theorem schemes_curves_eq_lem_998 (hz : ∀ b, ConvexMeasureSitesNs c υ (z b) 8) {Q} (q : Q ∈ 𝒬) (h : MatrixLinearNs466 R Q) : ConvexMeasureSitesNs c υ (mvpolyPolyDef_1320 P φ y z Q) 30 := by
  have := polynomialRingsDef_12 (c := c) matrix_linear_le_lem_2338
  have : ConvexMeasureSitesNs c υ (aeval (artinGaloisDef_1108 y *ᵥ z) Q) 13 := ConvexMeasureSitesNs.ev (.id U) (n := ⟨absDef c _ 12⟩) (.matrix_linear_le_lem_4 (n := ⟨absDef c _ 12⟩) h) fun t => by
    simp only [RingHom.id_apply, mulVec, dotProduct, artinGaloisDef_1108, of_apply]; exact .convexMeasureDef_16 12
  have d := (pd.2.2.2 Q q).1.trans r.le
  have : CoreArithmeticNs1070 c (P.τ Q).support.card 1 := ⟨(card_supp_le_of_tot_deg_lem_6 (absDef c _ 0) d).trans (c.matrix_linear_le_lem_32 0 1)⟩
  have := ConvexMeasureSitesNs.core_arithmetic_prop_lem_8 (c := c) (υ := υ) (t := (P.τ Q).support) (f := fun e => φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i) fun e u => by
    have := (schemes_curves_eq_lem_1906 pd hρ ((pd.2.2.2 Q q).2 e)).2
    have (i : Fin s.N) : CoreArithmeticNs1070 c (e i) 0 := ⟨(monomial_le_degreeOf i u).trans ((degreeOf_le_totalDegree _ i).trans d)⟩
    exact .convexMeasureDef_16 20
  rw [supp_coeff_sum_mem_lem_40]
  exact .convexMeasureDef_16 30
theorem artin_galois_exists_lem_190 (h : mvpoly_poly_exists_lem_76 P m J φ n y = 0) {d : Derivation ℤ U U} (z : ∀ b, d (n b) = 0) {b a} (hd : ∀ j, d (φ (P.t j)) = if b = j then 1 else 0)
    (cn : ArtinGaloisNs2926 P φ (artinGaloisDef_1108 y) d a) : (∀ i, ConvexMeasureSitesNs c υ (d (φ (ρ i))) 9) ∧ (∀ i, ConvexMeasureSitesNs c υ (a i) 30) ∧ ∀ j, ConvexMeasureSitesNs c υ (d (y j)) 50 := by
  have := polynomialRingsDef_12 (c := c) matrix_linear_le_lem_2338
  have := matrix_linear_le_lem_2276 (c := c) matrix_linear_le_lem_2338
  have hg (i j : Fin s.N) : ConvexMeasureSitesNs c υ (artinGaloisDef_1108 y i j) 9 := (hy _).up
  obtain ⟨_, _, -⟩ := det_prop_lem_12 (m := m) (J := J) matrix_linear_le_lem_2338 hg
  have (i : Fin s.N) := (schemes_curves_eq_lem_1906 pd hρ (pd.2.2.1 i).1).2
  have (i j : Fin s.N) := (schemes_curves_eq_lem_1906 pd hρ (((pd.2.1 b).2.2 i).2 j)).2
  have e1 : P.convex_measure_le_lem_46 φ d = (P.Γ b).map φ := by simp [MatrixLinearNs1610.convex_measure_le_lem_46, hd]
  have d1 (i : σ) : ConvexMeasureSitesNs c υ (d (φ (ρ i))) 9 := by
    rw [show d (φ (ρ i)) = φ (P.d b (ρ i)) by simp [cn.1 (ρ i), hd]]
    exact (schemes_curves_eq_lem_1906 pd hρ ((pd.2.1 b).2.1 i)).2
  have (i : Fin s.N) := ConvexMeasureSitesNs.deriv_sum_eq_of_coeff_lem φ (n := ⟨absDef c _ 9⟩) (schemes_curves_eq_lem_1906 pd hρ (pd.2.2.1 i).1).1.up (fun t => (hρ t).up) d d1
  have u : y none * detDef_14 m J (artinGaloisDef_1108 y) = 1 := sub_eq_zero.1 (congrFun h none)
  have d2 (i : Fin s.N) : ConvexMeasureSitesNs c υ (a i) 30 := by
    have e : a = (y none * (m * (2 * (PureShimura.matrix_linear_mem_lem_2370 s.L U).det) * (artinGaloisDef_1108 y).det)) • (PolynomialRingsNs1196 J (artinGaloisDef_1108 y)).adjugate *ᵥ PolynomialRingsNs1196 J (artinGaloisDef_1108 y) *ᵥ a := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul, mul_assoc, mul_assoc _ (artinGaloisDef_1108 y).det, ← detDef_14, u, one_smul]
    rw [e, matrix_linear_eq_lem_9948 (sumDef_8 h) z cn, e1]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_apply, Matrix.map_apply, Pi.sub_apply, Function.comp, prime_val_lt_lem_6]
    exact .convexMeasureDef_16 30
  have d3 (p : Fin s.N × Fin s.N) : ConvexMeasureSitesNs c υ (d (y (some p))) 40 := by
    rw [show d (y (some p)) = (PureShimura.ad s.L U a * artinGaloisDef_1108 y) p.1 p.2 - (artinGaloisDef_1108 y * P.convex_measure_le_lem_46 φ d) p.1 p.2 from
      congrFun₂ (eq_sub_of_add_eq cn.2) p.1 p.2, e1, matrix_sum_eq_lem_124]
    simp only [mul_apply, Matrix.map_apply]
    exact .convexMeasureDef_16 40
  refine ⟨d1, d2, Option.forall.2 ⟨?_, fun p => (d3 p).up⟩⟩
  have : CoreArithmeticNs1070 c (Fintype.card (Fin s.N × Fin s.N)) 8 := ⟨absDef c _ 8⟩
  have : ConvexMeasureSitesNs c υ (d (detDef_14 m J (artinGaloisDef_1108 y))) 44 := ConvexMeasureSitesNs.deriv_sum_eq_of_coeff_lem (x := fun p => y (some p)) (.id U) (n := ⟨absDef c _ 40⟩)
    (det_prop_lem_12 (g := artinGaloisDef_1108 y) matrix_linear_le_lem_2338 fun i j => (ConvexMeasureSitesNs.polynomialRingsDef_42 (υ := fun p => y (some p)) (i, j)).up).2.2.up (fun t => (hy _).up) d d3
  rw [d.leibniz_of_mul_eq_one u, smul_eq_mul]
  exact .convexMeasureDef_16 50
end
theorem schemes_curves_prop_lem_842 {N : ℕ} (g : ContainsSpecialLinear N) (l : R ≤ N) (matrix_linear_le_lem_2338 : ConvexMeasurePermNs s.L R) (pd : IsMvpolyPolyCoeffLePred24 R ρ P 𝒬) (ε : τ ≃ σ ⊕ IsArtinGaloisLtPred22 s) {n : Fin s.N → ℕ} (hn : ∀ b, n b ≤ N) :
    CoreArithmeticNs2170 (A 50 N) (Sum.elim (matrixLinearDef_988 P N J (.id B) (Nat.cast ∘ n) ∘ ρ) (polynomial_rings_eq_lem_4506 P N J (.id B) (Nat.cast ∘ n)) ∘ ε) := by
  classical
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 g) R 0 := ⟨l⟩
  have := polynomialRingsDef_12 (c := coreArithmeticDef_2880 g) matrix_linear_le_lem_2338
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 g) (Fintype.card σ) 0 := ⟨pd.1.1.trans l⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 g) (Fintype.card τ) 8 := ⟨(Fintype.card_congr ε).trans_le (absDef _ _ 8)⟩
  have (b : Fin s.N) : CoreArithmeticNs1070 (coreArithmeticDef_2880 g) (n b) 0 := ⟨hn b⟩
  have v (t) : ConvexMeasureSitesNs (coreArithmeticDef_2880 g) (Sum.elim (C ∘ ρ) X ∘ ε : _ → MvPolynomial (IsArtinGaloisLtPred22 s) B) (Sum.elim (C ∘ ρ) X t) 8 := ε.apply_symm_apply t ▸ .polynomialRingsDef_42 _
  choose f f1 f2 using fun i => (schemes_curves_eq_lem_2008 (m := N) (J := J) (φ := C.comp (.id B)) (n := C ∘ Nat.cast ∘ n) (y := X) matrix_linear_le_lem_2338 pd
    (fun i => v (.inl i)) (fun j => v (.inr j)) (fun b => by simp only [Function.comp, map_natCast]; exact .convexMeasureDef_16 9) i).toC
  refine ⟨absDef (coreArithmeticDef_2880 g) _ 50, eq_top_iff.2 fun a _ => ?_, ?_⟩
  · rw [ε.surjective.range_comp]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction a using MvPolynomial.induction_on with
    | C a =>
      change matrixLinearDef_988 P N J (.id B) (Nat.cast ∘ n) a ∈ _
      refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (pd.1.2.1.ge (Subring.mem_top a)))
      exact Set.range_subset_iff.2 fun i => Subring.subset_closure ⟨.inl i, rfl⟩
    | add p q u w => exact add_mem (u trivial) (w trivial)
    | mul_X p j u => exact mul_mem (u trivial) (Subring.subset_closure ⟨.inr j, rfl⟩)
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have supp_coeff_eq_lem_16 : IsArtinGaloisEqPred1512 (A 50 N) fun ξ : τ → ℂ => Z (ξ ∘ ε.symm ∘ .inl) ∧ ∀ i, eval ξ (f i) = 0 := by
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 g) (IsConvexMeasureExistsPred82 ▸ pd.1.2.2 : IsArtinGaloisEqPred1512 R Z)).comp
    have := fun i => CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := coreArithmeticDef_2880 g) (f1 i)
    exact matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 g) 50
  subst IsConvexMeasureExistsPred82
  convert supp_coeff_eq_lem_16 using 2 with ξ
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x.comp (matrixLinearDef_988 ..), funext fun i => by simp⟩, fun i => Eq.trans ?_ ((f2 i (x.comp (mk _))).symm.trans
      ((congrArg x (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))).trans (map_zero x)))⟩
    exact congrArg (eval · (f i)) (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)
  · rintro ⟨⟨x, e⟩, h⟩
    have w : Sum.elim (x ∘ ρ) (ξ ∘ ε.symm ∘ .inr) ∘ ε = ξ := funext fun t => by
      rw [← e, ← Sum.comp_elim, ← Sum.comp_elim, Sum.elim_inl_inr]; simp
    generalize ξ ∘ ε.symm ∘ .inr = y at w
    have a : (eval₂Hom x y).comp C = x := RingHom.ext (eval₂Hom_C x y)
    have b : eval₂Hom x y ∘ X = y := funext (eval₂Hom_X' x y)
    obtain ⟨θ, rfl, rfl⟩ := convex_measure_eq_lem (P := P) (m := N) (J := J) (φ := .id B) (n := Nat.cast ∘ n) (y := y) x (funext fun i => by
      have := (sum_prod_eq_zero_lem _ i).symm.trans (f2 i (eval₂Hom x y))
      rwa [← RingHom.comp_assoc, ← Function.comp_assoc, ← Function.comp_assoc _ _ ε, Sum.comp_elim, ← Function.comp_assoc _ _ ρ,
        ← RingHom.coe_comp, a, b, w, h] at this)
    exact ⟨θ, w.symm.trans (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)⟩
variable (g : ContainsSpecialLinear R) (matrix_linear_le_lem_2338 : ConvexMeasurePermNs s.L R) (hQ : ∀ Q ∈ 𝒬, MatrixLinearNs466 R Q)
include g matrix_linear_le_lem_2338 hQ
theorem nz (h : ∀ δ ∈ S, ∀ i j, PolynomialRingsNs410 R (δ i j)) {p : ℕ} (l : A 4 R < p) (k : Type) [Field k] [CharP k p] : ArtinGaloisMemNs 𝒬 S k := fun δ d Q q e u => by
  have := polynomialRingsDef_12 (c := coreArithmeticDef_2880 g) matrix_linear_le_lem_2338
  have a : PolynomialRingsNs8 ((coreArithmeticDef_2880 g).convex_measure_le_lem_54 2) (map (Int.castRingHom ℚ) Q) := polynomial_rings_eq_lem_1320 ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hQ Q q).1,
    fun m => by rw [coeff_map]; exact polynomial_rings_le_of_abs_lem_8 ((hQ Q q).2 m) (IsCoreArithmeticEqPred2 g)⟩ (absDef _ R 2)
  have b := PolynomialRingsNs1080.mvpoly_poly_le_lem_288 (polynomial_rings_eq_lem_1320 (polynomial_rings_prop_of_mvpoly_poly_lem_34 (f := δ.map C *ᵥ X) (absDef _ _ 2) (absDef _ _ 2) (IsCoreArithmeticEqPred2 ((coreArithmeticDef_2880 g).abs_lt_lem_418 2)) (fun t => polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 (absDef _ _ 1)
    fun j _ => polynomial_rings_eq_lem_1320 (polynomial_rings_eq_lem_1784 (absDef (coreArithmeticDef_2880 g) _ 0) (mvpoly_poly_le_lem_318 (h δ d t j)) (mvpoly_poly_eq_lem_2430 (IsCoreArithmeticEqPred2 g) j) (IsCoreArithmeticEqPred2 g)) ((coreArithmeticDef_2880 g).matrix_linear_le_lem_32 0 8)) ((coreArithmeticDef_2880 g).matrix_linear_le_lem_32 1 4)) a)
    ((coreArithmeticDef_2880 g).matrix_linear_le_lem_32 2 28)) (polynomial_rings_eq_lem_1320 a (coreArithmeticDef_2880 g).up) (IsCoreArithmeticEqPred2 ((coreArithmeticDef_2880 g).abs_lt_lem_418 3))
  rw [show bind₁ _ _ = _ from (mvpoly_poly_eq_lem_1464 δ Q).symm] at b
  have := ((CoreArithmeticNs186.norm_le_lem_130 _ _ (coeff_ne_zero_lem_18 (Rat.castHom ℂ) ((polynomial_rings_eq_lem_1320 b ((coreArithmeticDef_2880 g).matrix_linear_le_lem_32 3 8)).2 e))).2.2.2.2.2.2 _ rfl).2
  exact Rat.num_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((CharP.intCast_eq_zero_iff k p _).1 u) (this.trans_lt (Int.ofNat_lt.2 l)))
variable (pd : IsMvpolyPolyCoeffLePred24 R ρ P 𝒬)
include pd
theorem schemes_curves_iff_lem_176 : ∃ Φ : (Fin s.N → Fin s.N × Fin s.N) → ((σ → ℂ) × (Fin s.N → ℂ)) × (IsArtinGaloisLtPred22 s → ℂ) → Prop, (∀ J, IsArtinGaloisEqPred1512 (A 50 R) (Φ J)) ∧
    ∀ J ε n y, CoreArithmeticOneNs P J 𝒬 ε n y ↔ Φ J ((ε ∘ ρ, n), y) := by
  classical
  have := polynomialRingsDef_12 (c := coreArithmeticDef_2880 g) matrix_linear_le_lem_2338
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 g) (Fintype.card (σ ⊕ Fin s.N ⊕ IsArtinGaloisLtPred22 s ⊕ Fin s.N)) 8 := ⟨absDef _ _ 8⟩
  have v := ConvexMeasureSitesNs.polynomialRingsDef_42 (c := coreArithmeticDef_2880 g) (υ := (Sum.elim (C ∘ ρ) X : _ → MvPolynomial (Fin s.N ⊕ IsArtinGaloisLtPred22 s ⊕ Fin s.N) B))
  choose f f1 f2 using fun J i => (schemes_curves_eq_lem_2008 (m := 1) (J := J) (φ := C) (n := X ∘ .inl) (y := X ∘ .inr ∘ .inl) matrix_linear_le_lem_2338 pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => (v (.inr _)).up) i).toC
  choose e e1 e2 using fun Q : 𝒬 => (schemes_curves_eq_lem_998 (φ := C) (z := X ∘ .inr ∘ .inr) (y := X ∘ .inr ∘ .inl) matrix_linear_le_lem_2338 pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => v (.inr _)) Q.2 (hQ _ Q.2)).toC
  refine ⟨fun J p => ∀ z, (∀ i, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (f J i) = 0) ∧
    ∀ Q, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (e Q) = 0, fun J => ?_, fun J ε n y => ?_⟩
  · have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_2880 g
    have := fun i => CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := coreArithmeticDef_2880 g) (f1 J i)
    have := fun Q => CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := coreArithmeticDef_2880 g) (e1 Q)
    exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 g) 50
  have a (w : Fin s.N ⊕ IsArtinGaloisLtPred22 s ⊕ Fin s.N → ℂ) : (eval₂Hom ε w).comp C = ε ∧ eval₂Hom ε w ∘ X = w ∧
      Sum.elim (ε ∘ ρ) w = eval₂Hom ε w ∘ Sum.elim (C ∘ ρ) X :=
    ⟨RingHom.ext (eval₂Hom_C ε w), funext (eval₂Hom_X' ε w), funext fun t => by cases t <;> simp⟩
  simp only [(a _).2.2, ← f2, ← e2, sum_prod_eq_zero_lem, mvpoly_poly_supp_mem_lem_68, ← Function.comp_assoc, (a _).1, (a _).2.1]
  exact ⟨fun h z => ⟨congrFun h.1, fun Q => (congrArg (eval z) (sub_eq_zero.2 (h.2.2 Q Q.2))).trans (map_zero _)⟩,
    fun h => ⟨funext (h 0).1, (sumDef_8 (funext (h 0).1)).1, fun Q q => sub_eq_zero.1 (MvPolynomial.funext fun z =>
      ((h z).2 ⟨Q, q⟩).trans (map_zero _).symm)⟩⟩
variable (polyIdealPrimeDef : CardStruct106) [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B] (hy : PolynomialRingsNs2228 P 𝒬 S)
include polyIdealPrimeDef hy
theorem schemes_curves_exists_lem_58 : Ab (A 91 R) fun _ V => ∀ x : B →+* V, ∃ J, ∃ n : Fin s.N → ℕ, (∀ t, n t ≤ A 64 R) ∧ ∃ y, (∀ j, y j ∈ V) ∧
    CoreArithmeticOneNs P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨Φ, f1, f2⟩ := schemes_curves_iff_lem_176 g matrix_linear_le_lem_2338 hQ pd
  have := polynomialRingsDef_12 (c := coreArithmeticDef_2880 g) matrix_linear_le_lem_2338
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have f1 J := CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 g) (R := (coreArithmeticDef_2880 g).convex_measure_le_lem_54 50) (f1 J)
  obtain ⟨M, M0, h⟩ := SchemesCurvesNs32 hy (G := {n | ∀ t, n t ≤ A 64 R}) fun ε => by
    obtain ⟨J, b, matrix_linear_eq_lem_4104, h⟩ := convexMeasureDef_24 hy ε
    have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_2880 g
    have := (f1 J).comp
    simp only [f2] at h ⊢
    exact ⟨J, measurableDef_6 polyIdealPrimeDef ((coreArithmeticDef_2880 g).abs_lt_lem_418 60) (absDef _ _ 60) (absDef _ _ 60) (S := fun p => ∃ y, Φ J (p, y)) (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 g) 60) matrix_linear_eq_lem_4104 h⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have val_iff_lem_160 : IsArtinGaloisEqPred1122 (A 90 R) fun V (_ : Unit) => ∀ ξ, Z ξ → (∀ i, ξ i ∈ V) → ∃ J, ∃ n : Fin s.N → Fin ((coreArithmeticDef_2880 g).convex_measure_le_lem_54 64 + 1), ∃ y, (∀ j, y j ∈ V) ∧
      Φ J ((ξ, fun t => (n t).1), y) := by
    have := CoreArithmeticNs186.val_ne_lem_12.coreArithmeticDef_2880 g
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 g) (IsConvexMeasureExistsPred82 ▸ pd.1.2.2 : IsArtinGaloisEqPred1512 R Z)).IsNormLePred22.comp
    have := fun J => (f1 J).IsNormLePred22.comp
    exact val_iff_lem_160 (coreArithmeticDef_2880 g) 90
  subst IsConvexMeasureExistsPred82
  intro p hp l V v x
  obtain ⟨J, n, y, u, w⟩ := CoreArithmeticNs186.matrix_linear_ne_zero_lem_16 _ _ ((coreArithmeticDef_2880 g).abs_lt_lem_418 90) val_iff_lem_160 (fun b => by
    obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes (b + M.natAbs + 1)
    have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
    obtain ⟨V, v⟩ := Z.MatrixLinearNs2644.norm_iff_lem (Int.castRingHom ℂ).injective_int (Ideal.span {(p : ℤ)})
    have v : V.valuation p < 1 := by simpa using (v p).2.2 (Ideal.mem_span_singleton_self _)
    refine ⟨p, hp, by omega, V, v, ?_⟩
    rintro _ ⟨x, rfl⟩ u
    obtain ⟨J, n, hn, y, u, w⟩ := h V (x.codRestrict V fun a => (Subring.closure_le (t := V.toSubring.comap x)).2
      (Set.range_subset_iff.2 u) (pd.1.2.1.ge trivial)) (schemes_curves_eq_of_prime_val_lem hp v fun d => by
        have := Nat.le_of_dvd (Int.natAbs_pos.2 M0) (Int.natCast_dvd.1 d); omega)
    exact ⟨J, fun t => ⟨n t, Nat.lt_succ_of_le (hn t)⟩, y, u, (f2 ..).1 w⟩) p hp (((coreArithmeticDef_2880 g).up (j := 91)).trans_lt l) V v _ ⟨V.subtype.comp x, rfl⟩ fun i => (x _).2
  exact ⟨J, fun t => n t, fun t => Nat.le_of_lt_succ (n t).2, y, u, (f2 ..).2 w⟩
theorem matrix_linear_prop_of_matrix_lem (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (complexAnalyticDef_58 : PolynomialRingsNs526.MatrixLinearNs2828 (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t)) {N p : ℕ} (MatrixLinearNs996 : 0 < N)
    (d : (A 91 R).factorial ∣ N) (hp : p.Prime) (u : ¬p ∣ N) (𝔪 : Ideal B) [𝔪.IsPrime] (h : (p : B) ∈ 𝔪) :
    ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : CoreArithmeticNs1920 s.N U) (n : ℕ) (υ : Fin n → U) (q : Ideal U), CoreArithmeticNs1252 s U ∧
      IsUnit (N : U) ∧ ι.Etale ∧ MatrixLinearNs62 P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ CoreArithmeticNs2170 (A 70 N) υ ∧ (∀ i, MatrixLinearNs2678 (A 70 N) υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → ArtinGaloisNs2926 P ι g d a → (∀ i, MatrixLinearNs2678 (A 70 N) υ (d (υ i))) ∧ ∀ i, MatrixLinearNs2678 (A 70 N) υ (a i) := by
  obtain ⟨t, ht⟩ := (artinGaloisDef_260 MatrixLinearNs2372.F.AlgebraicNumbers ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 s.m
  obtain ⟨ε, i⟩ := IsCoreArithmeticEqPred10 complexAnalyticDef_58 R.factorial_ne_zero (ht.restrictScalars (RingHom.injective_int _))
  obtain ⟨V, v⟩ := Z.MatrixLinearNs2644.norm_iff_lem i 𝔪
  have vp : V.valuation p < 1 := map_natCast ε p ▸ (v p).2.2 h
  have l := (Nat.self_le_factorial _).trans (Nat.le_of_dvd MatrixLinearNs996 d)
  have l' := (matrix_linear_le_lem_576 91 R).trans l
  have g' : ContainsSpecialLinear N := g.trans l'
  obtain ⟨J, n, hn, y, core_arithmetic_le_lem_1694, y2⟩ := schemes_curves_exists_lem_58 g matrix_linear_le_lem_2338 hQ pd polyIdealPrimeDef hy p hp (lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)) V vp
    (ε.codRestrict V fun a => (v a).1)
  obtain ⟨e, η, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := comp (m := N) hy complexAnalyticDef_58 ((Nat.factorial_dvd_factorial (matrix_linear_le_lem_576 91 R)).trans d) _
    (Int.cast_natCast (R := V) N ▸ schemes_curves_eq_of_prime_val_lem hp vp (mt Int.natCast_dvd_natCast.1 u)) core_arithmetic_le_lem_1694 y2
  let κ := (Fintype.equivFin (σ ⊕ IsArtinGaloisLtPred22 s)).symm
  have core_arithmetic_eq_zero_lem_70 := combinatorics_graph_prop_lem_1254 polyIdealPrimeDef ((coreArithmeticDef_2880 g').abs_lt_lem_418 50) (schemes_curves_prop_lem_842 (J := J) g' l' matrix_linear_le_lem_2338 pd κ fun b => (hn b).trans (((coreArithmeticDef_2880 g).up (j := 91)).trans l)) e1
  have q := det_eq_zero_lem_2 (matrix_linear_eq_zero_lem_1130 P N J (.id B) (Nat.cast ∘ n)) (algebraMap _ (Localization.Away e))
  have w := det_eq_zero_lem_8 (sumDef_8 q).2.2
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 g') R 0 := ⟨l'⟩
  have := polynomialRingsDef_12 (c := coreArithmeticDef_2880 g') matrix_linear_le_lem_2338
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 g') (Fintype.card σ) 0 := ⟨pd.1.1.trans l'⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 g') (Fintype.card (Fin (Fintype.card (σ ⊕ IsArtinGaloisLtPred22 s)))) 8 := ⟨absDef _ _ 8⟩
  have a (t) : ConvexMeasureSitesNs (coreArithmeticDef_2880 g') (algebraMap _ (Localization.Away e) ∘ Sum.elim (matrixLinearDef_988 P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (polynomial_rings_eq_lem_4506 P N J (.id B) (Nat.cast ∘ n)) ∘ κ) (algebraMap _ _ (Sum.elim (matrixLinearDef_988 P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (polynomial_rings_eq_lem_4506 P N J (.id B) (Nat.cast ∘ n)) t)) 8 := κ.apply_symm_apply t ▸ .polynomialRingsDef_42 _
  refine ⟨_, _, e2, _, _, _, _, (IsLocalRing.maximalIdeal V).comap η, w.2.1, w.1, PolynomialRingsNs526.R.schemes_curves_eq_lem_3942 (schemes_curves_prop_of_mvpoly_poly_lem _ _ _ _ hy.ok)
    (RingHom.etale_algebraMap.2 (.of_isLocalizationAway e)), matrix_linear_eq_lem_662, inferInstance, ?_, core_arithmetic_eq_zero_lem_70, fun i => ((a (.inl i)).up (j := 69)).linearRecurrenceDef,
    fun b d z o cn => ?_⟩
  · rw [Ideal.comap_comap, matrix_linear_eq_lem_9940]
    exact Ideal.ext fun b => (V.valuation_lt_one_iff _).trans (v b).2
  obtain ⟨d1, d2, d3⟩ := artin_galois_exists_lem_190 matrix_linear_le_lem_2338 pd (fun i => a (.inl i)) (fun j => a (.inr j)) q (fun b => by simp) o cn
  refine ⟨fun i => ConvexMeasureSitesNs.linearRecurrenceDef (c := coreArithmeticDef_2880 g') (j := 69) ?_, fun i => ((d2 i).up (j := 69)).linearRecurrenceDef⟩
  obtain ⟨i | j, rfl⟩ := κ.symm.surjective i <;> simp only [Function.comp_apply (g := κ), Function.comp_apply (x := κ.symm _), κ.apply_symm_apply]
  exacts [(d1 i).up, (d3 j).up]
omit g matrix_linear_le_lem_2338 hQ pd hy in
theorem diff_on_diff_eq_lem_22 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) {F : ℕ → ℕ} (matrixLinearDef_1292 : PolynomialRingsNs712 F) : IsSchemesCurvesExistsPred36 (IsCombinatoricsGraphLePred60 F) := fun R σ B _ _ _ _ ρ g core_arithmetic_eq_zero_lem_70 s l H μ 𝒬 P sh ok pd ex complexAnalyticDef_58 N MatrixLinearNs996 d => by
  classical
  have : Algebra.FiniteType ℤ B := ⟨⟨Finset.univ.image ρ, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Algebra.adjoin_int, core_arithmetic_eq_zero_lem_70.2.1]; rfl⟩⟩
  obtain ⟨S, s1, s2⟩ := sh.out
  have hy : PolynomialRingsNs2228 P 𝒬 S := ⟨ok, Ne.isUnit fun o => sh.submodule_eq_lem_354.2.1.matrix_linear_mem_lem_2370 ((map_eq_zero (Rat.castHom ℂ)).1
    ((coreArithmeticDef_502 _ _).trans (sh.submodule_eq_lem_354.1 ▸ o))), ex,
    fun ε g gi => mvpoly_poly_exists_lem_298 P H 𝒬 sh.submodule_eq_lem_354.1 sh.inv S s2 ε g gi (ex ε)⟩
  have d := (Nat.factorial_dvd_factorial (core_arithmetic_le_lem_2526 matrixLinearDef_1292 (j := 91) (n := 99) (by omega) R)).trans d
  have c := @matrix_linear_prop_of_matrix_lem _ _ _ _ _ _ _ _ _ _ g sh.sz.1 sh.sz.2.2.2.2 pd polyIdealPrimeDef _ _ _ hy artinGaloisDef_260 complexAnalyticDef_58 N
  refine ⟨fun p e hp u he k _ _ _ x hx => ?_, fun 𝔪 h u => ?_⟩
  · have := RingHom.ker_isPrime x
    obtain ⟨U, _, _, ι, G, -, -, q, un, -, measurableDef_2, i, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := c MatrixLinearNs996 d hp u (RingHom.ker x)
      ((map_natCast x p).trans (CharP.cast_eq_zero k p))
    obtain ⟨y, rfl, -⟩ := PolynomialRingsNs526.R.matrix_linear_nonempty_lem_12 measurableDef_2 x witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
    have l : A 91 R < p := lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)
    exact matrix_linear_prop_of_prime_lem_14 hy hp he hx (matrix_linear_prop_of_mvpoly_poly_lem_518 i y) ⟨map_ofNat y 2 ▸ un.1.map y, coreArithmeticDef_502 s.L y ▸ un.2.map y⟩
      (nz g sh.sz.1 sh.sz.2.2.2.2 s1 (((coreArithmeticDef_2880 g).up (i := 4) (j := 91)).trans_lt l) k)
      (sh.submodule_eq_lem_354.1 ▸ sh.lang p e k hp ((matrix_linear_le_lem_576 91 R).trans_lt l) he)
  let := Ideal.Quotient.field 𝔪
  obtain ⟨p, _⟩ := CharP.exists (B ⧸ 𝔪)
  obtain hp | rfl := CharP.char_is_prime_or_zero (B ⧸ 𝔪) p
  · have o : (p : B) ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ p).trans (CharP.cast_eq_zero _ p))
    obtain ⟨U, _, _, ι, G, n, υ, q, -, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554⟩ := c MatrixLinearNs996 d hp
      (fun v => u (𝔪.mem_of_dvd (Nat.cast_dvd_cast v) o)) 𝔪 o
    have l := core_arithmetic_le_lem_2526 matrixLinearDef_1292 (j := 70) (n := 99) (by omega) N
    have z {a : U} (h : MatrixLinearNs2678 (A 70 N) υ a) : MatrixLinearNs2678 (IsCombinatoricsGraphLePred60 F N) υ a := h.imp fun _ h =>
      ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Int.ofNat_le.2 l)⟩, h.2⟩
    exact ⟨U, _, ‹_›, ι, G, n, υ, q, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, ⟨polynomial_rings_exists_lem_148.1.trans l, polynomial_rings_exists_lem_148.2.1, matrix_linear_eq_lem_5486 polynomial_rings_exists_lem_148.2.2 l⟩, fun i => z (a7 i),
      fun b d a o cn => (core_arithmetic_le_lem_6554 b d a o cn).imp (fun h i => z (h i)) fun h i => z (h i)⟩
  · have := CharP.charP_to_charZero (B ⧸ 𝔪)
    have : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P h => by
      rcases eq_or_ne P ⊥ with rfl | o
      · refine eq_bot_iff.2 fun x u => ?_
        have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 u x)
        exact show x = 0 by nlinarith [this.resolve_right (by nlinarith)]
      · have := h.isMaximal o
        exact Ideal.jacobson_eq_self_of_isMaximal
    have := finite_of_finite_type_of_isJacobsonRing ℤ (B ⧸ 𝔪)
    exact absurd (isField_of_isIntegral_of_isField (algebraMap ℤ (B ⧸ 𝔪)).injective_int (Field.toIsField _)) Int.not_isField

end PureShimuraBounds.C.PolynomialRingsNs1906
