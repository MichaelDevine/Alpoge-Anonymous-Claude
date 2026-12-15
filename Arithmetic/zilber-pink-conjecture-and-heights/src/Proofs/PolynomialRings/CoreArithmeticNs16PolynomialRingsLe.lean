import Proofs.ArtinGalois.ArtinGaloisNs2080CoreArithmeticNs2466
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs228DetMatrixSum
import Proofs.ComplexAnalytic.ComplexAnalyticNs158PolynomialRingsNs2168
import Proofs.PolynomialRings.MatrixLinearNs1156MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.CoreArithmeticNs16
open Matrix MvPolynomial PureShimura PureShimura.PolynomialRingsNs280 PureShimura.H ArtinGaloisNs2270
open PureShimura.ArtinGaloisNs2080 hiding PolynomialRingsNs410
open PureShimuraBounds.H (Le)
open MatrixLinearNs2372.CurveReduction (IsCoeffNatDegMvpolyLePred mvpolyPolyDef_146)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)

def IsPolynomialRingsLePred176 (b : ℕ) (f : ℕ → ℕ) : Prop := ∀ q, f q ≤ (q + 2) ^ b
section
variable {R j k : ℕ} {f g : ℕ → ℕ}
theorem polynomial_rings_eq_lem_1878 {a : ℕ} (h : a ≤ A j R) : IsPolynomialRingsLePred176 (A j R) fun _ => a := fun q =>
  h.trans (Nat.lt_pow_self (by omega)).le
theorem polynomial_rings_eq_lem_6266 (B : ContainsSpecialLinear R) : IsPolynomialRingsLePred176 (A j R) fun q => q := fun q =>
  (Nat.le_add_right q 2).trans (Nat.le_self_pow (by have := ArtinGaloisNs2270.IsAbelianHeightsLePred24 (j := j) B (show 1 ≤ 65536 by norm_num); omega) _)
theorem polynomial_rings_eq_lem_534 (h : IsPolynomialRingsLePred176 (A j R) f) (e : j ≤ k) : IsPolynomialRingsLePred176 (A k R) f := fun q =>
  (h q).trans (Nat.pow_le_pow_right (by omega) (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 e))
theorem polynomial_rings_le_lem_416 (B : ContainsSpecialLinear R) (h : IsPolynomialRingsLePred176 (A j R) f) (h' : IsPolynomialRingsLePred176 (A j R) g) : IsPolynomialRingsLePred176 (A (j + 1) R) fun q => f q * g q := fun q =>
  (Nat.mul_le_mul (h q) (h' q)).trans ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (ArtinGaloisNs2270.ad B le_rfl le_rfl)))
theorem polynomial_rings_eq_lem_948 (B : ContainsSpecialLinear R) (h : IsPolynomialRingsLePred176 (A j R) f) (m : ℕ) (hm : m ≤ A j R) : IsPolynomialRingsLePred176 (A (j + 1) R) fun q => f q ^ m := fun q =>
  (Nat.pow_le_pow_left (h q) m).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B le_rfl hm)))
theorem polynomial_rings_le_lem_924 (B : ContainsSpecialLinear R) (h : IsPolynomialRingsLePred176 (A j R) f) (h' : IsPolynomialRingsLePred176 (A j R) g) : IsPolynomialRingsLePred176 (A (j + 1) R) fun q => f q + g q := fun q =>
  (Nat.add_le_add (h q) (h' q)).trans ((by rw [pow_succ', ← two_mul]; exact Nat.mul_le_mul_right _ (by omega) :
    (q + 2) ^ A j R + (q + 2) ^ A j R ≤ (q + 2) ^ (A j R + 1)).trans
      (Nat.pow_le_pow_right (by omega) (ArtinGaloisNs2270.ad B le_rfl (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by norm_num)))))
end

theorem polynomial_rings_le_lem_1800 {z : ℂ} {R R' : ℕ} (l : R ≤ R') (h : PureShimuraBounds.PolynomialRingsNs410 R z) : PureShimuraBounds.PolynomialRingsNs410 R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem mvpoly_poly_eq_lem_2358 {α : Type} [MatrixLinearNs44 ℂ α] {R R' : ℕ} {S : α → Prop} (l : R ≤ R') (h : IsArtinGaloisEqPred1512 R S) : IsArtinGaloisEqPred1512 R' S :=
  fun w a w' a' e => h w a w' a' fun P Q p q =>
    e P Q ⟨p.1.trans l, fun m => polynomial_rings_le_lem_1800 l (p.2 m)⟩ ⟨q.1.trans l, fun m => polynomial_rings_le_lem_1800 l (q.2 m)⟩

section
variable {κ S A : Type} [Fintype κ] [CommRing S] [CommRing A] (Φ Ψ : MvPolynomial κ S →+* A) {e : A}
  (hC : Φ.comp C = Ψ.comp C) (hX : ∀ i, Φ (.X i) = e * Ψ (.X i))
include hC hX
theorem poly_eq_of_mvpoly_lem_82 {P : MvPolynomial κ S} {n : ℕ} (h : P.IsHomogeneous n) : Φ P = e ^ n * Ψ P := by
  rw [map_mvPolynomial_eq_eval₂ Φ, map_mvPolynomial_eq_eval₂ Ψ, eval₂_eq', eval₂_eq', Finset.mul_sum, hC]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ i, d i = n by simpa using this]
  ring
theorem nat_deg_eq_of_mvpoly_poly_lem_2 {j : ℕ} {p : Polynomial (MvPolynomial κ S)} (h : IsMvpolyPolyExistsPred160 j p) (y : A) :
    p.eval₂ Φ (e ^ j * y) = e ^ (j * p.natDegree) * p.eval₂ Ψ y := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [poly_eq_of_mvpoly_lem_82 Φ Ψ hC hX (h i), l, Nat.add_sub_cancel_left]
  ring
end

theorem polynomial_rings_prop_lem_1342 (ch : PureShimura.N.PolynomialRingsMapsNs) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (matrixLinearDef_510 : PureShimura.F.IsLinIndepCardExistsPred) (h_step_hyp_5834 : PureShimura.CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (cn : PureShimura.CombinatoricsGraphNs1064.IsDiffAbsExistsPred)
    (cos : PureShimura.ArtinGaloisNs2080.MeasurableSubmoduleStruct4) (sym : PureShimura.ArtinGaloisNs2080.IsMvpolyPolyAbsExistsPred12) (mvpoly_poly_le_lem_86 : PureShimura.ArtinGaloisNs2080.ConvexMeasureNs2218) (matrixDetDef_42 : PureShimuraBounds.ArtinGaloisNs2080.IsDetIffPred4) (rel : PureShimuraBounds.ArtinGaloisNs2080.MvpolyPolyStruct108) (mvpoly_poly_eq_lem_92 : PureShimuraBounds.ArtinGaloisNs2080.IsMvpolyPolyDetExistsPred8)
    (poly_deriv_ne_zero_lem_10 : PureShimuraBounds.ArtinGaloisNs2080.MatrixLinearNs1450) : PureShimuraBounds.ArtinGaloisNs2080.IsCardExistsPred134 := fun D C c k wt R ζ z y α matrix_eq_zero_lem_168 supp_coeff_eq_lem_16 => by
  classical
  have B : ContainsSpecialLinear R := matrix_eq_zero_lem_168.sd.1.1
  have hn : D.n ≤ A 0 R := matrix_eq_zero_lem_168.sd.1.2.1.1
  have hr : c.N + k + C.r 3 ≤ R := matrix_eq_zero_lem_168.sd.2.2.2
  obtain ⟨Ω, _, _, submoduleAbsDef_18, τ, e, K, c₀, t, dom, loc, e0, ⟨matrix_le_lem_204, hc₀⟩, MatrixLinearSizeNs, tt, ⟨I, hI⟩, sz⟩ := matrixDetDef_42 D C c k wt R ζ z y α matrix_eq_zero_lem_168
  replace mvpoly_poly_le_lem_86 := fun q g (h : complexAnalyticDef_62 D q g) => mvpoly_poly_le_lem_86 D C c k wt g h.1.1
  have h1 : c.N + 1 ≤ A 1 R := ArtinGaloisNs2270.ad (j := 0) B (show c.N ≤ R by omega) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by norm_num))
  have hk : k ≤ A 1 R := ArtinGaloisNs2270.IsIdealAbsExistsPred (show k ≤ R by omega)
  have hr1 : C.r 3 ≤ A 1 R := ArtinGaloisNs2270.IsIdealAbsExistsPred (show C.r 3 ≤ R by omega)
  have h_lt_hyp_1456 : (c.N + 1) * k + 1 ≤ A 3 R := ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B h1 hk) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by norm_num))
  have hIR : Fintype.card (MatrixLinearNs1568 C c) ≤ A 3 R := by
    simp only [MatrixLinearNs1568, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.tensorPower B hr1 h1) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B h1 hr1)
  obtain ⟨j, hj⟩ : ∃ j, (c.N + 1) * k + 1 = j := ⟨_, rfl⟩
  rw [hj] at h_lt_hyp_1456
  simp only [hj] at sz mvpoly_poly_le_lem_86 ⊢
  generalize matrix_det_ne_zero_of_lin_indep_lem_4 C c k = β at sz mvpoly_poly_le_lem_86 ⊢
  have polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 3 (k * 1) (mvpolyPolyDef_720 C i) := fun i => (wt.2 1 _).2 ⟨.X i, isHomogeneous_X _ i, fun x _ => (eval_X (f := C.θ 3 x) i).symm⟩
  let ev : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs3660 D →+* ℂ := fun x => (Pi.evalRingHom (fun _ => ℂ) x).comp (CoreArithmeticNs3660 D).val.toRingHom
  have absMeasurableDef : ∀ {κ : Type} (u : κ → Fin (C.r 3)) x, (ev x).comp (aeval (t ∘ u) : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom =
      eval fun o => C.θ 3 x (u o) := fun u x => ringHom_ext (fun a => (congrArg (ev x) (aeval_C _ a)).trans (eval_C a).symm)
    fun o => (congrArg (ev x) (aeval_X _ o)).trans ((congrFun (tt _) x).trans (eval_X (f := fun o => C.θ 3 x (u o)) o).symm)
  have hC : ∀ {κ : Type} (u : κ → Fin (C.r 3)), ((aeval fun o => e * τ (t (u o))).toRingHom.comp MvPolynomial.C : ℂ →+* Ω) =
      (τ.toRingHom.comp (aeval (t ∘ u)).toRingHom).comp MvPolynomial.C := fun u => RingHom.ext fun a => by simp
  have hX : ∀ {κ : Type} (u : κ → Fin (C.r 3)) i, (aeval (R := ℂ) fun o => e * τ (t (u o))).toRingHom (.X i) =
      e * (τ.toRingHom.comp (aeval (R := ℂ) (t ∘ u)).toRingHom) (.X i) := fun u i => by simp
  have cone : ArtinGaloisNs2926 (IsArtinGaloisExistsPred436 D (C.θ 3)) := fun p ⟨x, m, s, s0, hp⟩ s' h_step_hyp_6144 =>
    ⟨x, m, s' * s, mul_ne_zero h_step_hyp_6144 s0, by rw [hp, smul_smul]⟩
  obtain ⟨c₁, hc₁, ord⟩ := mvpoly_poly_eq_lem_92 Ω _ submoduleAbsDef_18 dom loc _ (fun i => e * τ (t i)) I (A 21 R) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)
      (ArtinGaloisNs2270.IsIdealAbsExistsPred (by simp only [Fintype.card_fin]; omega)) hI fun a => by
    obtain ⟨P, p0, v⟩ := MatrixLinearNs806.ComplexAnalyticNs158.rel h_step_hyp_5834 matrixLinearDef_510 three_pos dvd_rfl (CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.polynomial_rings_eq_lem_2998 ch core_arithmetic_le_lem_6338 c)
      (G := fun o => mvpolyPolyDef_720 C (o.elim a I)) fun o => polynomial_rings_iff_lem_218 _
    obtain ⟨e', matrix_linear_eq_zero_lem_1192, Q, q0, h, w⟩ := rel (Fin (C.r 3)) (Option (Fin (c.N + 1))) (IsArtinGaloisExistsPred436 D (C.θ 3)) (Option.elim · a I) (A 1 R)
      (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (le_trans (by simp only [Fintype.card_fin, Fintype.card_option]; omega)
        (ArtinGaloisNs2270.ad (j := 0) B (le_refl R) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (show 2 ≤ 65536 by norm_num))))
      (mvpoly_poly_eq_lem_2358 (ArtinGaloisNs2270.IsIdealAbsExistsPred (j := 1) le_rfl) supp_coeff_eq_lem_16) cone ⟨P, p0, by rintro _ ⟨x, m, s, -, rfl⟩; exact v x m s⟩
    exact ⟨e', matrix_linear_eq_zero_lem_1192.trans_eq ArtinGaloisNs2270.core_arithmetic_le_lem_2860, Q, q0, h, (poly_eq_of_mvpoly_lem_82 _ _ (hC (Option.elim · a I)) (hX _) h).trans (mul_eq_zero_of_right _ ((MatrixLinearSizeNs _).2 fun x m =>
      (DFunLike.congr_fun (absMeasurableDef (Option.elim · a I) x) Q).trans (w _ ⟨x, m, 1, one_ne_zero, (one_smul ℂ _).symm⟩)))⟩
  obtain ⟨c₂, hc₂, poly_deriv_ne_zero_lem_10⟩ := poly_deriv_ne_zero_lem_10 (A 250 R) K (C.r 3) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) matrix_le_lem_204 (ArtinGaloisNs2270.IsIdealAbsExistsPred (by omega))
  have h_lt_hyp_970 : c₁ ≤ A 51 R := hc₁.trans_eq ArtinGaloisNs2270.core_arithmetic_le_lem_2860
  have h_le_hyp_6228 : c₂ ≤ A 280 R := hc₂.trans_eq ArtinGaloisNs2270.core_arithmetic_le_lem_2860
  have linear_recurrence_eq_lem_320 : IsPolynomialRingsLePred176 (A 282 R) fun q => 3 * q ^ 3 :=
    polynomial_rings_le_lem_416 B (polynomial_rings_eq_lem_1878 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by norm_num))) (polynomial_rings_eq_lem_948 B (polynomial_rings_eq_lem_6266 B) 3 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by norm_num)))
  have g1 : IsPolynomialRingsLePred176 (A 284 R) fun q => (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (MatrixLinearNs1568 C c) :=
    polynomial_rings_le_lem_416 B (polynomial_rings_eq_lem_948 B linear_recurrence_eq_lem_320 _ (ArtinGaloisNs2270.up (ArtinGaloisNs2270.tensorPower B hn (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by norm_num))))) (polynomial_rings_eq_lem_1878 (ArtinGaloisNs2270.up hIR))
  have g2 : IsPolynomialRingsLePred176 (A 288 R) fun q => c₁ * (j * (c₂ * ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (MatrixLinearNs1568 C c))) *
      ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (MatrixLinearNs1568 C c))) :=
    polynomial_rings_le_lem_416 B (polynomial_rings_eq_lem_1878 (ArtinGaloisNs2270.up h_lt_hyp_970)) (polynomial_rings_le_lem_416 B (polynomial_rings_le_lem_416 B (polynomial_rings_eq_lem_1878 (ArtinGaloisNs2270.up h_lt_hyp_1456)) (polynomial_rings_le_lem_416 B (polynomial_rings_eq_lem_1878 (ArtinGaloisNs2270.up h_le_hyp_6228)) g1))
      (polynomial_rings_eq_lem_534 g1 (by norm_num)))
  have coreArithmeticDef_2204 := polynomial_rings_eq_lem_948 (j := 295) B (polynomial_rings_le_lem_924 (j := 294) B (polynomial_rings_le_lem_924 (j := 293) B (polynomial_rings_le_lem_924 (j := 292) B
    (polynomial_rings_le_lem_924 (j := 291) B (polynomial_rings_eq_lem_534 g2 (by norm_num)) (polynomial_rings_eq_lem_948 (j := 290) B (polynomial_rings_le_lem_924 (j := 289) B
      (polynomial_rings_le_lem_924 (j := 288) B g2 (polynomial_rings_eq_lem_6266 B)) (polynomial_rings_eq_lem_1878 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by norm_num)) : IsPolynomialRingsLePred176 (A 289 R) fun _ => 2)) c₀ (ArtinGaloisNs2270.up hc₀)))
    (polynomial_rings_eq_lem_1878 (ArtinGaloisNs2270.up h_lt_hyp_1456) : IsPolynomialRingsLePred176 (A 292 R) fun _ => j)) (polynomial_rings_eq_lem_534 g1 (by norm_num)))
    (polynomial_rings_eq_lem_1878 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by norm_num)) : IsPolynomialRingsLePred176 (A 294 R) fun _ => 2)) c₂ (ArtinGaloisNs2270.up h_le_hyp_6228)
  refine ⟨A 296 R, ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by norm_num), fun q q0 => ?_⟩
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := cos D q q0
  let b : ∀ g, complexAnalyticDef_62 D q g → MatrixLinearNs1568 C c → CoreArithmeticNs3660 D := fun g h a => ⟨z • β g a, (CoreArithmeticNs3660 D).smul_mem (mvpoly_poly_le_lem_86 q g h a).1 z⟩
  obtain ⟨S, s0, idealDef_180⟩ : ∃ S : Finset (D.X → ℂ), S.card ≤ (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (MatrixLinearNs1568 C c) ∧
      ∀ f, f ∈ S ↔ ∃ g h a, f = D.X.restrict (b g h a).1 := by
    refine ⟨(T ×ˢ Finset.univ).image fun p => D.X.restrict (z • β p.1 p.2), Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ t1)), fun f => Finset.mem_image.trans
        ⟨fun ⟨p, a, e⟩ => ⟨p.1, t2 _ (Finset.mem_product.1 a).1, p.2, e.symm⟩, ?_⟩⟩
    rintro ⟨_, h, a, rfl⟩
    obtain ⟨s, m, δ, g, rfl⟩ := (matrix_linear_le_lem_2088 _ h).1
    exact ⟨(s, a), by simpa using m, funext fun x => congrArg (z • ·) ((mvpoly_poly_le_lem_86 q s (t2 s m) a).2 δ g x x.2).1.symm⟩
  have num := coreArithmeticDef_2204 q
  beta_reduce at num
  generalize (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (MatrixLinearNs1568 C c) = d at num s0
  have sl : ∀ α h a γ g, ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ (k * j) (b α h a).1 x = (b _ ((matrix_linear_le_lem_2088 α h).2 γ g) a).1 x := fun α h a γ g x m =>
    (mul_div_assoc _ _ _).trans (congrArg (z * ·) ((mvpoly_poly_le_lem_86 q α h a).2 γ g x m).2.symm)
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := sym D 3 k j _ _ S wt fun f m =>
    let ⟨α, h, a, e⟩ := (idealDef_180 f).1 m
    ⟨_, (b α h a).2, e, fun γ g => (idealDef_180 _).2 ⟨_, (matrix_linear_le_lem_2088 α h).2 γ g, a, funext fun x => sl α h a γ g x x.2⟩⟩
  obtain ⟨n, p', n0, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := poly_deriv_ne_zero_lem_10 Ω _ submoduleAbsDef_18 ({g // complexAnalyticDef_62 D q g ∧ (matrix_linear_eq_lem_120 D g y = y ∧ PolynomialRingsNs64 (MvpolyPolyStruct378 R) q α g)} × MatrixLinearNs1568 C c) _
    (fun f => e ^ j * τ (b _ f.1.2.1 f.2)) j _ (c₁ * (j * (c₂ * d) * d)) _ p ((sz q _ q0).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a
      (m.imp_right fun ⟨f, w⟩ => ⟨⟨_, _, _, f.1.2.1.1, f.1.2.2, rfl⟩, w⟩)⟩) p1 (p2.trans_le s0) core_arithmetic_ne_zero_lem_70 fun f =>
    (nat_deg_eq_of_mvpoly_poly_lem_2 _ _ (hC id) (hX id) core_arithmetic_ne_zero_lem_70 _).trans (mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ p _ τ.toRingHom _).symm.trans
      ((MatrixLinearSizeNs _).2 fun x m => (Polynomial.hom_eval₂ p _ (ev x) _).trans ((congrArg (p.eval₂ · _) (absMeasurableDef id x)).trans
        ((matrix_linear_le_lem_512 ⟨x, m⟩ _).trans (Finset.prod_eq_zero ((idealDef_180 _).2 ⟨_, f.1.2.1, f.2, rfl⟩) (sub_self _)))))))
  refine ⟨n, p', n0, ⟨s1.1, s1.2.1.trans num, fun i => (s1.2.2 i).mono num (pow_le_pow_right₀ one_le_two num)⟩,
    witt_subspace_eq_lem_2272, fun g h fx a x₀ m₀ => by_contra fun ne => ?_⟩
  let F : CoreArithmeticNs3660 D → CoreArithmeticNs3660 D := fun f => p'.eval₂ (eval₂Hom (Int.castRingHom _) t) (n * f)
  have IsArtinGaloisLtPred82 : ∀ f x, (F f).1 x = p'.eval₂ (mvpolyPolyDef_146 (C.θ 3 x)) (n * f.1 x) := fun f x => (Polynomial.hom_eval₂ p' _ (ev x) _).trans
    (congrArg₂ p'.eval₂ (ringHom_ext' (RingHom.ext_int _ _) fun i => (congrArg (ev x) (eval₂Hom_X' _ _ i)).trans
      ((congrFun (tt i) x).trans (aeval_X _ i).symm)) (by rw [map_mul, map_natCast]; rfl))
  obtain ⟨S', witt_subspace_le_lem_560, h_step_hyp_48616⟩ : ∃ S' : Finset (D.X → ℂ), S'.card ≤ S.card ∧
      ∀ f, f ∈ S' ↔ f ≠ 0 ∧ ∃ α h a, f = D.X.restrict (F (b α h a)).1 :=
    ⟨(S.image fun f (x : D.X) => p'.eval₂ (mvpolyPolyDef_146 (C.θ 3 x)) (n * f x)).erase 0, Finset.card_erase_le.trans Finset.card_image_le,
      fun f => Finset.mem_erase.trans (and_congr_right' (Finset.mem_image.trans ⟨fun ⟨u, m, e⟩ =>
        let ⟨α, h, a, k⟩ := (idealDef_180 u).1 m; ⟨α, h, a, e.symm.trans (k ▸ funext fun x => (IsArtinGaloisLtPred82 _ _).symm)⟩,
        fun ⟨α, h, a, e⟩ => ⟨_, (idealDef_180 _).2 ⟨α, h, a, rfl⟩, (e.trans (funext fun x => IsArtinGaloisLtPred82 _ _)).symm⟩⟩))⟩
  obtain ⟨P, -, BinaryPolynomial, MatrixLinearNs1854, CoreArithmeticNs1156⟩ := sym D 3 k (j * p'.natDegree) _ _ S' wt fun f m => by
    obtain ⟨linear_recurrence_eq_lem_96, α, h, a, rfl⟩ := (h_step_hyp_48616 f).1 m
    refine ⟨_, (F _).2, rfl, fun γ g => ?_⟩
    have J : ∀ x ∈ D.X, D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) x ≠ 0 := fun x m => (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn (MatrixLinearNs806.MatrixLinearNs1156.polynomial_rings_eq_lem_90 g) m).1
    refine (h_step_hyp_48616 _).2 ⟨fun k => linear_recurrence_eq_lem_96 (funext fun x => ?_), _, (matrix_linear_le_lem_2088 α h).2 γ g, a, funext fun x => ?_⟩
    · obtain ⟨w, m, e⟩ := (MatrixLinearNs806.MatrixLinearNs1156.polynomial_rings_eq_lem_90 g).2.ge x.2
      exact (congrArg _ e.symm).trans ((div_eq_zero_iff.1 (congrFun k ⟨w, m⟩)).resolve_right (pow_ne_zero _ (J w m)))
    refine (div_eq_iff (pow_ne_zero _ (J x x.2))).2 ?_
    change _ = (F (b (α * submoduleDef_162 γ) ((matrix_linear_le_lem_2088 α h).2 γ g) a)).1 x * _
    rw [IsArtinGaloisLtPred82, IsArtinGaloisLtPred82, (div_eq_iff (pow_ne_zero _ (J x x.2))).1 (sl α h a γ g x x.2), pow_mul, pow_mul _ k,
      ← mul_assoc, mul_comm, mul_comm (p'.eval₂ _ _)]
    exact nat_deg_eq_of_mvpoly_poly_lem_2 _ _ (RingHom.ext_int _ _) (fun i => by simpa [mvpolyPolyDef_146, mvpolyPolyDef_720, CombinatoricsGraphNs1064.IsAbsPropPred2] using (polynomial_rings_iff_lem_218 i).2 γ g x x.2) witt_subspace_eq_lem_2272 _
  choose! G hG using fun f (m : f ∈ S') => show ∃ G : CoreArithmeticNs3660 D, f = D.X.restrict G.1 from let ⟨_, _, _, e⟩ := ((h_step_hyp_48616 f).1 m).2; ⟨_, e⟩
  have m := (h_step_hyp_48616 _).2 ⟨fun k => ne ((IsArtinGaloisLtPred82 _ _).symm.trans (congrFun k ⟨x₀, m₀⟩)), g, h, a, rfl⟩
  have core_arithmetic_eq_lem_17194 : ∀ f f' : CoreArithmeticNs3660 D, (∀ x ∈ D.X, f.1 x = f'.1 x) → τ f = τ f' := fun f f' h =>
    sub_eq_zero.1 ((map_sub τ _ _).symm.trans ((MatrixLinearSizeNs _).2 fun x m => sub_eq_zero.2 (h x m)))
  have E : aeval (fun i => e * τ (t i)) (P.coeff 0) = ∏ f ∈ S', e ^ (j * p'.natDegree) * -τ (G f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← BinaryPolynomial]
    refine (poly_eq_of_mvpoly_lem_82 _ _ (hC id) (hX id) (MatrixLinearNs1854 0)).trans (congrArg _ ((core_arithmetic_eq_lem_17194 _ (∏ f ∈ S', -G f) fun x m => ?_).trans (by simp)))
    refine (DFunLike.congr_fun (absMeasurableDef id x) _).trans ((Polynomial.eval₂_at_zero _).symm.trans ((CoreArithmeticNs1156 ⟨x, m⟩ 0).trans
      (.trans (Finset.prod_congr rfl fun f a => ?_) (map_prod (ev x) _ _).symm)))
    exact (zero_sub _).trans (congrArg _ (congrFun (hG f a) _))
  have fl : submoduleAbsDef_18.Flat _ (p'.eval₂ (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o)) (n * (e ^ j * τ (b g h a)))) := witt_subspace_eq_lem_3180 (⟨g, h, fx⟩, a)
  rw [mul_left_comm (n : Ω), nat_deg_eq_of_mvpoly_poly_lem_2 (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o))
      (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (e := e) (RingHom.ext_int _ _) (by simp) witt_subspace_eq_lem_2272,
    show p'.eval₂ (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (n * τ (b g h a)) = τ (F (b g h a)) from
      .symm ((Polynomial.hom_eval₂ p' _ τ.toRingHom _).trans (by rw [map_mul, map_natCast]; rfl)),
    core_arithmetic_eq_lem_17194 (F (b g h a)) (G (D.X.restrict (F (b g h a)).1)) fun x k => congrFun (hG _ m) ⟨x, k⟩] at fl
  obtain ⟨f, f1, f2⟩ := Finset.prod_eq_zero_iff.1 (E.symm.trans (ord _ _ (MatrixLinearNs1854 0) fun w l => by
    rw [E, ← Finset.mul_prod_erase _ _ m, mul_neg, neg_mul_comm]
    exact CombinatoricsGraphNs228.combinatorics_graph_eq_lem_798 fl _ w (l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ s2)
      (BinaryPolynomial.trans_le (witt_subspace_le_lem_560.trans s0)))))))
  exact ((h_step_hyp_48616 f).1 f1).1 ((hG f f1).trans (funext fun x => (MatrixLinearSizeNs _).1 (neg_eq_zero.1
    ((mul_eq_zero.1 f2).resolve_left (pow_ne_zero _ e0))) x x.2))


end PureShimuraBounds.ArtinGaloisNs2080.CoreArithmeticNs16
