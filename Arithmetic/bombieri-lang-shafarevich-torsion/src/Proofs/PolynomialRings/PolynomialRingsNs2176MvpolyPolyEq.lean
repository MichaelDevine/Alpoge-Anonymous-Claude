import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.PolynomialRingsNs2176
open MvPolynomial PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192
section
variable (K : ArtinGaloisNs206) (P : IsMvpolyPolyEqPred120) {Γ Δ : CoreArithmeticNs2664} {V J : Γ.α → Type} [∀ a, InjTypeclass (V a)] [∀ a, InjTypeclass (J a)]
  {A B : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ}

theorem mvpoly_poly_eq_lem_652 (h : CoreArithmeticNs1462 Γ A) (e : ∀ a, B a = A a) : CoreArithmeticNs1462 Γ B := (funext e : B = A) ▸ h
theorem combinatoricsGraphDef_88 {σ τ : Type} (f : σ → τ) (p : MvPolynomial σ ℂ) : rename f p = aeval (fun i => (X (f i) : MvPolynomial τ ℂ)) p :=
  DFunLike.congr_fun (algHom_ext fun i => by rw [rename_X, aeval_X] : rename f = aeval fun i => (X (f i) : MvPolynomial τ ℂ)) p
include K in
theorem core_arithmetic_ne_zero_lem_632 (h : ∀ Δ σ, ArtinGaloisNs82 Γ Δ σ → ∀ j : ∀ b, J (σ b), PolynomialRingsNs280 Δ j → CoreArithmeticNs1462 Δ fun b => G (σ b) (j b)) : CombinatoricsGraphNs812 Γ G :=
  h _ _ (polynomial_rings_eq_lem_68 K Γ J) _ (polynomial_rings_eq_lem_96 K Γ J)
include K in
theorem core_arithmetic_eq_lem_60 {σ : Δ.α → Γ.α} (m : ArtinGaloisNs82 Γ Δ σ) (h : CombinatoricsGraphNs812 Γ G) {j : ∀ b, J (σ b)} (hj : PolynomialRingsNs280 Δ j) : CoreArithmeticNs1462 Δ fun b => G (σ b) (j b) :=
  (polynomial_rings_eq_lem_3520 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : SchemesCurvesNs588 Γ V)
include P t
theorem mvpoly_poly_tot_deg_eq_lem_10 {i : ∀ a, V a} (h : PolynomialRingsNs280 Γ i) : CoreArithmeticNs1462 Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem mvpoly_poly_tot_deg_eq_lem_16 {F : Γ.α → ℂ} (h : WittSubspaceNs282 Γ F) : CoreArithmeticNs1462 Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem matrix_linear_eq_lem_8448 (h : CoreArithmeticNs1462 Γ A) (h' : CoreArithmeticNs1462 Γ B) : CoreArithmeticNs1462 Γ fun a => A a + B a := ((P.1 Γ V t).2.2.1 A B h h').1
variable [∀ a, Fintype (J a)] (t' : SchemesCurvesNs588 Γ J)
include t'
theorem sum_eq_lem_1982 (h : CombinatoricsGraphNs812 Γ G) : CoreArithmeticNs1462 Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem witt_subspace_eq_lem_1884 (h : CombinatoricsGraphNs812 Γ G) {f : ∀ a, MvPolynomial (J a) ℂ} (hf : CoreArithmeticNs1462 Γ f) : CoreArithmeticNs1462 Γ fun a => aeval (G a) (f a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.1 f hf
end

variable (K : ArtinGaloisNs206) (P : IsMvpolyPolyEqPred120) {Γ : CoreArithmeticNs2664} {s N : Γ.α → ℕ} (hs : PolynomialRingsNs1072 Γ s) (hN : PolynomialRingsNs1072 Γ N)
include K hs hN
theorem polynomial_rings_mem_lem_236 : SchemesCurvesNs588 Γ fun a => ConvexMeasureNs106 (s a) (N a) := mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K (polynomial_rings_eq_lem_2428 K hs (IsAbelianHeightsLePred24 1))) (artinGaloisDef_1050 K hN)
include P

theorem polynomial_rings_eq_lem_3310 {G : ∀ a, Fin (s a + 1) → CombinatoricsGraphNs8 (N a) ℂ} (hG : CombinatoricsGraphNs812 Γ G) : CoreArithmeticNs1462 Γ fun a => idealMatrixDetDef (G a) :=
  (P.1 Γ _ (polynomial_rings_mem_lem_236 K hs hN)).2.2.2.1 (fun a => s a + 1) (fun a u => rename (fun i => (u.2, i)) (G a u.1)) (polynomial_rings_eq_lem_2428 K hs (IsAbelianHeightsLePred24 1))
    (core_arithmetic_ne_zero_lem_632 K fun Δ σ m u hu => mvpoly_poly_eq_lem_652 (witt_subspace_eq_lem_1884 P (polynomial_rings_eq_lem_6492 K m (polynomial_rings_mem_lem_236 K hs hN)) (polynomial_rings_eq_lem_6492 K m (artinGaloisDef_1050 K hN)) (G := fun b i => X ((u b).2, i))
      (core_arithmetic_ne_zero_lem_632 K fun _ _ m' _ hi => mvpoly_poly_tot_deg_eq_lem_10 P (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') (polynomial_rings_mem_lem_236 K hs hN)) (coeffDef_30 K (coeffDef_22 K m' (polynomial_rings_eq_lem_5398 K hu).2) hi))
      (core_arithmetic_eq_lem_60 K m hG (polynomial_rings_eq_lem_5398 K hu).1)) fun _ => combinatoricsGraphDef_88 _ _)

attribute [local irreducible] derivSumMatrixDef matrixSumMatrixDef_20 artinGaloisDef_450 CoreArithmeticNs1462 WittSubspaceNs282 PolynomialRingsNs1076 PolynomialRingsNs280 SchemesCurvesNs588
variable {F : ∀ a, PolynomialRingsNs1434 (s a) (N a) ℂ} (hF : CoreArithmeticNs1462 Γ F)
include hF

theorem polynomial_rings_eq_lem_1996 {z : ∀ a, ConvexMeasureNs106 (s a) (N a) → ℂ} (hz : IsPolynomialRingsEqPred490 Γ z) : CoreArithmeticNs1462 Γ fun a => artinGaloisDef_450 (F a) (z a) := by
  refine mvpoly_poly_eq_lem_652 (witt_subspace_eq_lem_1884 P (artinGaloisDef_1050 K hN) (polynomial_rings_mem_lem_236 K hs hN) (G := fun a q => if q.1 = 0 then X q.2 else C (z a q)) (core_arithmetic_ne_zero_lem_632 K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [artinGaloisDef_450]
  have c : PolynomialRingsNs1076 Δ fun b => (q b).1 = 0 := polynomial_rings_eq_lem_78 (norm_le_lem_1184 K (polynomial_rings_eq_lem_3844 K (polynomial_rings_eq_lem_5398 K hq).1) (IsAbelianHeightsLePred24 0)) fun b => by
    rw [Nat.le_zero, Fin.ext_iff]
    rfl
  have t := polynomial_rings_eq_lem_6492 K m (artinGaloisDef_1050 K hN)
  refine mvpoly_poly_eq_lem_652 (matrix_linear_eq_lem_8448 P t (polynomial_rings_eq_lem_1164 K (mvpoly_poly_tot_deg_eq_lem_16 P t ((K.core_arithmetic_eq_lem_20320.1 Δ _ _ (lin_indep_iff_of_mvpoly_poly_lem K Δ) (absDef_12 K Δ)).2.2.2.2.2 _ c)) (mvpoly_poly_tot_deg_eq_lem_10 P t (polynomial_rings_eq_lem_5398 K hq).2))
    (mvpoly_poly_tot_deg_eq_lem_16 P t ((K.core_arithmetic_eq_lem_20320.1 Δ _ _ (absDef_12 K Δ) (polynomial_rings_eq_lem_1446 K m hz hq)).2.2.2.2.2 _ c))) fun b => ?_
  split_ifs <;> simp

variable {g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ} (hg : IsPolynomialRingsEqPred490 Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2)
include hg

theorem polynomial_rings_eq_lem_5580 : CoreArithmeticNs1462 Γ fun a => matrixSumMatrixDef_20 (g a) (F a) := by
  refine mvpoly_poly_eq_lem_652 (witt_subspace_eq_lem_1884 P (polynomial_rings_mem_lem_236 K hs hN) (polynomial_rings_mem_lem_236 K hs hN) (G := fun a q => ∑ j, C (g a q.2 j) * X (q.1, j)) (core_arithmetic_ne_zero_lem_632 K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [matrixSumMatrixDef_20]
  refine sum_eq_lem_1982 P (polynomial_rings_eq_lem_6492 K m (polynomial_rings_mem_lem_236 K hs hN)) (polynomial_rings_eq_lem_6492 K m (artinGaloisDef_1050 K hN)) (G := fun b j => C (g (σ b) (q b).2 j) * X ((q b).1, j))
    (core_arithmetic_ne_zero_lem_632 K fun Θ τ m' j hj => ?_)
  have t := polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') (polynomial_rings_mem_lem_236 K hs hN)
  have a := mvpoly_poly_tot_deg_eq_lem_16 P t (polynomial_rings_eq_lem_1446 K (computable_eq_lem_48 K m m') hg (coeffDef_30 K (coeffDef_22 K m' (polynomial_rings_eq_lem_5398 K hq).2) hj))
  have b := mvpoly_poly_tot_deg_eq_lem_10 P t (coeffDef_30 K (coeffDef_22 K m' (polynomial_rings_eq_lem_5398 K hq).1) hj)
  exact polynomial_rings_eq_lem_1164 K a b

theorem polynomial_rings_eq_lem_6370 : CoreArithmeticNs1462 Γ fun a => derivSumMatrixDef (g a) (F a) := by
  refine mvpoly_poly_eq_lem_652 (sum_eq_lem_1982 P (polynomial_rings_mem_lem_236 K hs hN) (mvpolyPolyIdealDef_200 K (polynomial_rings_mem_lem_236 K hs hN) (artinGaloisDef_1050 K hN))
    (G := fun a u => C (g a u.1.2 u.2) * (X (u.1.1, u.2) * pderiv u.1 (F a))) (core_arithmetic_ne_zero_lem_632 K fun Δ σ m u hu => ?_)) fun a => ?_
  · have t := polynomial_rings_eq_lem_6492 K m (polynomial_rings_mem_lem_236 K hs hN)
    have h1 := (polynomial_rings_eq_lem_5398 K hu).1
    have a := mvpoly_poly_tot_deg_eq_lem_16 P t (polynomial_rings_eq_lem_1446 K m hg (coeffDef_30 K (polynomial_rings_eq_lem_5398 K h1).2 (polynomial_rings_eq_lem_5398 K hu).2))
    have b := mvpoly_poly_tot_deg_eq_lem_10 P t (coeffDef_30 K (polynomial_rings_eq_lem_5398 K h1).1 (polynomial_rings_eq_lem_5398 K hu).2)
    have c := deriv_eq_lem_552 K t (polynomial_rings_eq_lem_3520 K m hF) h1
    exact polynomial_rings_eq_lem_1164 K a (polynomial_rings_eq_lem_1164 K b c)
  · simp only [derivSumMatrixDef, Fintype.sum_prod_type]

omit hg in
theorem inj : PolynomialRingsNs1076 Γ fun a => ∀ Y, derivSumMatrixDef Y (F a) = 0 → Y = 0 := by
  have t := mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K hN) (artinGaloisDef_1050 K hN)
  refine polynomial_rings_eq_lem_78 (IsIntegralExistsPred K t (Φ := fun a y => (∀ x, eval x (derivSumMatrixDef (Matrix.of fun i j => y (i, j)) (F a)) = 0) → ∀ u, y u = 0)
    fun Δ σ m y hy => IsSubmoduleAbsExistsPred2 K ?_ ?_) fun a => ⟨fun h y e u => ?_, fun h Y e => ?_⟩
  · have q := polynomial_rings_eq_lem_6370 K P (mvpoly_poly_eq_lem_1152 K m hs) (mvpoly_poly_eq_lem_1152 K m hN) (F := fun b => F (σ b)) (polynomial_rings_eq_lem_3520 K m hF) (g := fun b => Matrix.of fun i j => y b (i, j)) hy
    refine IsIntegralExistsPred K (polynomial_rings_eq_lem_6492 K m (polynomial_rings_mem_lem_236 K hs hN)) (Φ := fun b x => eval x (derivSumMatrixDef (Matrix.of fun i j => y b (i, j)) (F (σ b))) = 0)
      fun Θ τ m' x hx => ?_
    exact eq K (poly_eq_of_mvpoly_lem_20 K (polynomial_rings_eq_lem_6492 K (computable_eq_lem_48 K m m') (polynomial_rings_mem_lem_236 K hs hN)) (polynomial_rings_eq_lem_3520 K m' q) hx) (absDef_12 K Θ)
  · exact polynomial_rings_eq_lem_3548 K (polynomial_rings_eq_lem_6492 K m t) (Φ := fun b u => y b u = 0) fun Θ τ m' u hu => eq K (polynomial_rings_eq_lem_1446 K m' hy hu) (absDef_12 K Θ)
  · exact congrFun (congrFun (h _ (MvPolynomial.funext fun x => (e x).trans (map_zero _).symm)) u.1) u.2
  · exact Matrix.ext fun i j => h (fun u => Y u.1 u.2) (fun x => (congrArg (eval x) e).trans (map_zero _)) (i, j)
end ProjectiveVarieties.E.PolynomialRingsNs2176

namespace ProjectiveVarieties.E
theorem polynomial_rings_eq_lem_2354 : PolynomialRingsStruct382 → IsMvpolyPolyEqPred120 → IsMatrixEqPred6 := fun f P _ _ _ hs hN =>
  ⟨fun _ h => PolynomialRingsNs2176.polynomial_rings_eq_lem_3310 f.toArtinGaloisNs206 P hs hN h, fun _ h => ⟨fun _ g => ⟨PolynomialRingsNs2176.polynomial_rings_eq_lem_5580 f.toArtinGaloisNs206 P hs hN h g, PolynomialRingsNs2176.polynomial_rings_eq_lem_6370 f.toArtinGaloisNs206 P hs hN h g⟩,
    fun _ z => PolynomialRingsNs2176.polynomial_rings_eq_lem_1996 f.toArtinGaloisNs206 P hs hN h z, PolynomialRingsNs2176.inj f.toArtinGaloisNs206 P hs hN h⟩⟩
end ProjectiveVarieties.E
