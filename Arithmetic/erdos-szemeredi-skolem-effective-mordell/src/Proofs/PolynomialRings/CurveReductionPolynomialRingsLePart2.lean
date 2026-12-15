module
public import Proofs.CoreArithmetic.CurveReductionWittSubspaceNs8
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart9

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {ι : Type} {σ : WittSubspaceNs8} {R S : Type} [CommRing R] [CommRing S]

namespace WittSubspaceNs8

theorem polynomial_rings_le_lem_472 (σ : WittSubspaceNs8) : 8 ≤ σ.coreArithmeticDef_362 := by
  have := σ.two_le
  unfold coreArithmeticDef_362
  omega

theorem nat_deg_eq_lem_10 (x : σ.AbsVariant6 → R) (c : σ.Γ) : (mvpolyPolyDef_636 x c).Monic :=
  deg_nat_deg_eq_lem_24 _

theorem nat_deg_eq_lem_148 [Nontrivial R] (x : σ.AbsVariant6 → R) (c : σ.Γ) :
    (mvpolyPolyDef_636 x c).natDegree = σ.coreArithmeticDef_362 :=
  nat_deg_eq_lem_92 _

theorem polynomial_rings_eq_lem_4630 (x : σ.AbsVariant6 → R) (c : σ.Γ) : ArtinGaloisNs2758 σ.coreArithmeticDef_362 (mvpolyPolyDef_636 x c) :=
  core_arithmetic_eq_lem_5554 _

theorem polynomial_rings_prop_lem_674 (x : σ.AbsVariant6 → R) (c : σ.Γ) (s : σ.CoreArithmeticStepNs2) :
    ArtinGaloisNs2758 (σ.wt s * σ.coreArithmeticDef_362 ^ 2) (coreArithmeticDef_472 x c s) :=
  core_arithmetic_eq_lem_2872 _

theorem polynomial_rings_eq_lem_166 (f : R →+* S) (x : σ.AbsVariant6 → R) (c : σ.Γ) :
    mvpolyPolyDef_636 (fun l => f (x l)) c = (mvpolyPolyDef_636 x c).map (mapRingHom f) :=
  core_arithmetic_eq_lem_412 f _

theorem polynomial_rings_eq_lem_3174 (f : R →+* S) (x : σ.AbsVariant6 → R) (c : σ.Γ) (s : σ.CoreArithmeticStepNs2) :
    coreArithmeticDef_472 (fun l => f (x l)) c s = (coreArithmeticDef_472 x c s).map (mapRingHom f) :=
  core_arithmetic_eq_lem_3072 f _

theorem polynomial_rings_eq_lem_2518 (f : R →+* S) (N : σ.CoreArithmeticStepNs2 → R[X][Y]) (c : σ.Γ) (d : ℕ) (q : R[X][Y]) :
    σ.coreArithmeticDef_1896 (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) =
      (σ.coreArithmeticDef_1896 N c d q).map (mapRingHom f) :=
  core_arithmetic_eq_lem_24518 f d q _ _ _

theorem polynomial_rings_eq_lem_6674 (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y]) (c : σ.Γ) :
    σ.derivDef_90 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.derivDef_90 G N c).map (mapRingHom f) := by
  rw [derivDef_90, derivDef_90, derivative_map, polynomial_rings_eq_lem_2518]

theorem polynomial_rings_eq_lem_724 (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y]) (c : σ.Γ) :
    σ.coreArithmeticDef_2314 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.coreArithmeticDef_2314 G N c).map (mapRingHom f) :=
  core_arithmetic_eq_lem_5680 f _ _ _

theorem polynomial_rings_eq_lem_1892 (j : σ.AbsVariant6 → ι) (c : σ.Γ) : PolynomialRingsNs1922 fun _ _ x => mvpolyPolyDef_636 (fun l => x (j l)) c :=
  fun _ _ _ _ f x => polynomial_rings_eq_lem_166 f (fun l => x (j l)) c

theorem polynomial_rings_eq_lem_2902 (j : σ.AbsVariant6 → ι) (c : σ.Γ) (s : σ.CoreArithmeticStepNs2) :
    PolynomialRingsNs1922 fun _ _ x => coreArithmeticDef_472 (fun l => x (j l)) c s :=
  fun _ _ _ _ f x => polynomial_rings_eq_lem_3174 f (fun l => x (j l)) c s

theorem polynomial_rings_eq_lem_4850 {E : PolynomialRingsStruct126 ι} {N : σ.CoreArithmeticStepNs2 → PolynomialRingsStruct126 ι} (hN : ∀ s, PolynomialRingsNs1922 (N s))
    (hE : PolynomialRingsNs1922 E) (c : σ.Γ) (d : ℕ) : PolynomialRingsNs1922 fun R _ x => σ.coreArithmeticDef_1896 (fun s => N s R x) c d (E R x) :=
  PolynomialRingsNs1922.coeffNatDegSumDef_20 hE (hN _) (hN _) (hN _) d

theorem polynomial_rings_eq_lem_2310 {G : σ.Γ → PolynomialRingsStruct126 ι} {N : σ.CoreArithmeticStepNs2 → PolynomialRingsStruct126 ι} (hG : ∀ c, PolynomialRingsNs1922 (G c))
    (hN : ∀ s, PolynomialRingsNs1922 (N s)) (c : σ.Γ) :
    PolynomialRingsNs1922 fun R _ x => σ.derivDef_90 (fun c => G c R x) (fun s => N s R x) c :=
  polynomial_rings_eq_lem_4850 hN (hG c).mvpoly_poly_deriv_mem_lem c _

theorem polynomial_rings_eq_lem_6902 {G : σ.Γ → PolynomialRingsStruct126 ι} {N : σ.CoreArithmeticStepNs2 → PolynomialRingsStruct126 ι} (hG : ∀ c, PolynomialRingsNs1922 (G c))
    (hN : ∀ s, PolynomialRingsNs1922 (N s)) (c : σ.Γ) :
    PolynomialRingsNs1922 fun R _ x => σ.coreArithmeticDef_2314 (fun c => G c R x) (fun s => N s R x) c :=
  (hG _).polynomial_rings_eq_lem_1032 (hN _) (hN _)

theorem polynomial_rings_eq_lem_2958 (j : σ.AbsVariant6 → ι) : Closed2 fun _ _ x => Core fun l => x (j l) := by
  have hG : ∀ c, PolynomialRingsNs1922 fun _ _ x => mvpolyPolyDef_636 (fun l => x (j l)) c := polynomial_rings_eq_lem_1892 j
  have hN : ∀ s, PolynomialRingsNs1922 fun _ _ x => coreArithmeticDef_2572 (fun l => x (j l)) s := fun s => polynomial_rings_eq_lem_2902 j _ s
  have hm : ∀ c (R : Type) [CommRing R] (x : ι → R), (mvpolyPolyDef_636 (fun l => x (j l)) c).Monic :=
    fun c _ _ _ => nat_deg_eq_lem_10 _ c
  have mvpoly_poly_log_height_exists_lem_14 := polynomial_rings_eq_lem_2310 hG hN
  have hwr := polynomial_rings_eq_lem_6902 hG hN
  have irred := Closed2.forall' fun c => Closed2.polynomial_rings_eq_lem_80 (fun a q => j (.irred c a q)) fun a =>
    ((hG c).polynomial_rings_eq_lem_1032 (hG c).mvpoly_poly_deriv_mem_lem (PolynomialRingsNs1922.polynomial_rings_prop_lem_984 _ a)).matrix_linear_prop_of_nat_deg_lem (hG c) (hm c)
  have unit := Closed2.forall' fun c => Closed2.discr_finrank_dvd_lem (hG c)
    (((polynomial_rings_eq_lem_2902 j c (σ.s c 0)).mul (PolynomialRingsNs1922.polynomial_rings_eq_lem_4146 fun q => j (.unit c q))).core_arithmetic_prop_lem_12
      ((hG c).mvpoly_poly_deriv_mem_lem.pow (4 * σ.coreArithmeticDef_362 + 1))) (hm c)
  have nonzero := Closed2.forall' fun c => Closed2.polynomial_rings_eq_lem_80 (α := Unit) (fun _ q => j (.nonzero c q)) fun _ =>
    ((hN (σ.s c 0)).mul (mvpoly_poly_log_height_exists_lem_14 c)).matrix_linear_prop_of_nat_deg_lem (hG σ.polynomial_rings_eq_lem_6236) (hm σ.polynomial_rings_eq_lem_6236)
  have val_fld_3562 := Closed2.discr_finrank_dvd_lem (hG σ.polynomial_rings_eq_lem_6236)
    ((hN (σ.s σ.polynomial_rings_eq_lem_6236 1)).core_arithmetic_prop_lem_12 (PolynomialRingsNs1922.polynomial_rings_eq_lem_6188.mul (hN (σ.s σ.polynomial_rings_eq_lem_6236 0)))) (hm σ.polynomial_rings_eq_lem_6236)
  have zmodDef_402 := Closed2.discr_finrank_dvd_lem (hG σ.polynomial_rings_eq_lem_6236)
    ((hN (σ.s σ.polynomial_rings_eq_lem_6236 2)).core_arithmetic_prop_lem_12 (PolynomialRingsNs1922.polynomial_rings_eq_lem_544.mul (hN (σ.s σ.polynomial_rings_eq_lem_6236 0)))) (hm σ.polynomial_rings_eq_lem_6236)
  have eqn := Closed2.forall' fun c =>
    Closed2.discr_finrank_dvd_lem (hG σ.polynomial_rings_eq_lem_6236) (polynomial_rings_eq_lem_4850 hN (hG c) c σ.coreArithmeticDef_362) (hm σ.polynomial_rings_eq_lem_6236)
  have transition := Closed2.forall' fun c => Closed2.forall' fun s => Closed2.discr_finrank_dvd_lem (hG σ.polynomial_rings_eq_lem_6236)
    (((hN s).mul ((((hN (σ.s c 0)).pow (σ.coreArithmeticDef_362 + 2)).mul ((mvpoly_poly_log_height_exists_lem_14 c).pow σ.coreArithmeticDef_362)).pow (σ.wt s))).core_arithmetic_prop_lem_12
      ((polynomial_rings_eq_lem_4850 hN (polynomial_rings_eq_lem_2902 j c s) c (σ.wt s * σ.coreArithmeticDef_362 ^ 2)).mul
        (((hwr c).mul ((hG σ.polynomial_rings_eq_lem_6236).mvpoly_poly_deriv_mem_lem.pow (σ.coreArithmeticDef_362 - 1))).pow (σ.wt s))))
    (hm σ.polynomial_rings_eq_lem_6236)
  have cover := Closed2.forall' fun b => Closed2.forall' fun i => Closed2.discr_finrank_dvd_lem (hG σ.polynomial_rings_eq_lem_6236)
    (((hN (σ.s (σ.base b) i)).pow (4 * σ.coreArithmeticDef_362 + 1)).core_arithmetic_prop_lem_12 (PolynomialRingsNs1922.core_arithmetic_prop_lem_8 Finset.univ fun b' _ =>
      (polynomial_rings_eq_lem_4850 hN (PolynomialRingsNs1922.polynomial_rings_eq_lem_4146 fun q => j (.cover b i b' q)) (σ.base b')
        (3 * σ.coreArithmeticDef_362 + 1)).mul ((hN (σ.s (σ.base b') 0)).mul (mvpoly_poly_log_height_exists_lem_14 (σ.base b')))))
    (hm σ.polynomial_rings_eq_lem_6236)
  have inf := Closed2.discr_finrank_dvd_lem (hG σ.polynomial_rings_eq_lem_6236) (((hN (σ.s (σ.base 1) 0)).pow 19).core_arithmetic_prop_lem_12
    (((hN (σ.inf 0)).mul ((hN (σ.s σ.polynomial_rings_eq_lem_6236 0)).pow 9)).add
      ((hN (σ.inf 1)).mul (((hN (σ.s σ.polynomial_rings_eq_lem_6236 0)).pow 8).mul
        ((hG σ.polynomial_rings_eq_lem_6236).mvpoly_poly_deriv_mem_lem.pow (4 * σ.coreArithmeticDef_362)))))) (hm σ.polynomial_rings_eq_lem_6236)
  refine (irred.core_arithmetic_eq_lem_264 (unit.core_arithmetic_eq_lem_264 (nonzero.core_arithmetic_eq_lem_264 (val_fld_3562.core_arithmetic_eq_lem_264 (zmodDef_402.core_arithmetic_eq_lem_264 (eqn.core_arithmetic_eq_lem_264 (transition.core_arithmetic_eq_lem_264
    (cover.core_arithmetic_eq_lem_264 inf)))))))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩ => ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩,
    fun ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩ => ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32⟩⟩

theorem polynomial_rings_eq_lem_4026 {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.CoreArithmeticStepNs2) (j : σ.AbsVariant6 → ι)
    (l : α → CoreArithmeticStruct2 d → ι) : Closed2 fun _ _ x => PolynomialRingsNs88 (fun v => x (j v)) f fun a q => x (l a q) :=
  Closed2.polynomial_rings_eq_lem_80 l fun a =>
    (polynomial_rings_eq_lem_2902 j _ (f a)).matrix_linear_prop_of_nat_deg_lem (polynomial_rings_eq_lem_1892 j _) fun _ _ _ => nat_deg_eq_lem_10 _ _

theorem Core.map {x : σ.AbsVariant6 → R} (h : Core x) (f : R →+* S) : Core fun l => f (x l) :=
  (polynomial_rings_eq_lem_2958 (ι := σ.AbsVariant6) id).map f h

theorem PolynomialRingsNs88.map {α : Type} [DecidableEq α] {d : ℕ} {x : σ.AbsVariant6 → R} {e : α → σ.CoreArithmeticStepNs2}
    {L : α → CoreArithmeticStruct2 d → R} (h : PolynomialRingsNs88 x e L) (f : R →+* S) :
    PolynomialRingsNs88 (fun l => f (x l)) e fun a q => f (L a q) :=
  (polynomial_rings_eq_lem_4026 (ι := σ.AbsVariant6 ⊕ α × CoreArithmeticStruct2 d) e Sum.inl fun a q => Sum.inr (a, q)).map f
    (x := Sum.elim x fun p => L p.1 p.2) h

end WittSubspaceNs8

namespace CoreArithmeticNs2576

variable {β : CoreArithmeticNs2576 σ}

private theorem coeff_deg_sum_lt_lem (y : β.CoeffAbsVariant → R) :
    (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
  simp only [← C_mul_X_pow_eq_monomial]
  exact degree_sum_fin_lt _

theorem deg_nat_deg_eq_lem_10 (y : β.CoeffAbsVariant → R) : (coeffSumDef_10 y).Monic := by
  nontriviality R
  refine (monic_X_pow β.d).add_of_left ?_
  rw [degree_X_pow]
  exact coeff_deg_sum_lt_lem y

theorem deg_nat_deg_eq_lem_8 [Nontrivial R] (y : β.CoeffAbsVariant → R) : (coeffSumDef_10 y).natDegree = β.d := by
  rw [coeffSumDef_10, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact coeff_deg_sum_lt_lem y

theorem polynomial_rings_eq_lem_6918 (f : R →+* S) (y : β.CoeffAbsVariant → R) :
    coeffSumDef_10 (fun l => f (y l)) = (coeffSumDef_10 y).map f := by
  simp only [coeffSumDef_10, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, map_monomial]

theorem poly_eq_lem_228 (j : β.CoeffAbsVariant → ι) : PolynomialRingsNs1922 fun _ _ x => C (coeffSumDef_10 fun l => x (j l)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, polynomial_rings_eq_lem_6918]

private theorem polynomial_rings_eq_lem_3422 (j : β.CoeffAbsVariant → ι) (i : Fin β.r) :
    PolynomialRingsNs1922 fun _ _ x => C (coeffSumDef_10 (fun l => x (j l)) - C (coreArithmeticDef_1636 (fun l => x (j l)) i)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, Polynomial.map_sub, polynomial_rings_eq_lem_6918, Polynomial.map_C]
  rfl

private theorem deriv_eq_lem_132 (j : β.CoeffAbsVariant → ι) :
    PolynomialRingsNs1922 fun _ _ x => C (derivative (coeffSumDef_10 fun l => x (j l))) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, polynomial_rings_eq_lem_6918, derivative_map]

theorem polynomial_rings_eq_lem_286 (j : σ.AbsVariant6 → ι) (j' : β.CoeffAbsVariant → ι) :
    Closed2 fun _ _ x => MatrixLinearNs118 (fun l => x (j' l)) fun l => x (j l) := by
  have hG := WittSubspaceNs8.polynomial_rings_eq_lem_1892 j σ.polynomial_rings_eq_lem_6236
  have hN : ∀ s, PolynomialRingsNs1922 fun _ _ x => WittSubspaceNs8.coreArithmeticDef_2572 (fun l => x (j l)) s := fun s => WittSubspaceNs8.polynomial_rings_eq_lem_2902 j _ s
  have hm : ∀ (R : Type) [CommRing R] (x : ι → R), (WittSubspaceNs8.mvpolyPolyDef_326 fun l => x (j l)).Monic :=
    fun _ _ _ => WittSubspaceNs8.nat_deg_eq_lem_10 _ _
  have eta := Closed2.discr_finrank_dvd_lem hG (((PolynomialRingsNs1922.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun i _ => polynomial_rings_eq_lem_3422 j' i).mul
    ((hN (σ.s σ.polynomial_rings_eq_lem_6236 0)).pow β.m)).core_arithmetic_prop_lem_12
    ((hN β.eta).mul ((deriv_eq_lem_132 j').mul (hG.mvpoly_poly_deriv_mem_lem.pow σ.coreArithmeticDef_362)))) hm
  have factor := Closed2.forall' fun i => Closed2.forall' fun e => Closed2.discr_finrank_dvd_lem hG
    (((polynomial_rings_eq_lem_3422 j' i).mul (hN (β.bot i e))).core_arithmetic_prop_lem_12 ((hN (β.top i e)).mul ((hN β.eta).pow (e.val + 1)))) hm
  have artin_galois_eq_lem_1140 := Closed2.forall' fun i => Closed2.discr_finrank_dvd_lem hG (((hN (σ.s σ.polynomial_rings_eq_lem_6236 0)).pow β.M).core_arithmetic_prop_lem_12
    (((polynomial_rings_eq_lem_3422 j' i).mul (hN (β.val_fld_4172 i))).add (PolynomialRingsNs1922.core_arithmetic_prop_lem_8 Finset.univ fun e _ =>
      (hN (β.val_fld_888 i e)).mul ((hN (β.top i e)).mul (hN (β.bot i e)))))) hm
  have inverse : Closed2 fun _ _ x => ∀ a b : Fin β.r, a ≠ b →
      (coreArithmeticDef_1636 (fun l => x (j' l)) a - coreArithmeticDef_1636 (fun l => x (j' l)) b) * x (j' (.inverse a b)) = 1 := by
    refine Closed2.forall' fun a => Closed2.forall' fun b => ?_
    by_cases hab : a = b
    · exact (Closed2.mvpoly_poly_supp_eq_lem 0 0).congr fun _ _ _ => by simp [hab]
    · refine (Closed2.mvpoly_poly_supp_eq_lem ((MvPolynomial.X (j' (.value a)) - MvPolynomial.X (j' (.value b))) *
        MvPolynomial.X (j' (.inverse a b))) 1).congr fun _ _ _ => ?_
      simp [hab, coreArithmeticDef_1636]
  refine (eta.core_arithmetic_eq_lem_264 (factor.core_arithmetic_eq_lem_264 (artin_galois_eq_lem_1140.core_arithmetic_eq_lem_264 inverse))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem MatrixLinearNs118.map {x : σ.AbsVariant6 → R} {y : β.CoeffAbsVariant → R} (h : MatrixLinearNs118 y x) (f : R →+* S) :
    MatrixLinearNs118 (fun l => f (y l)) fun l => f (x l) :=
  (polynomial_rings_eq_lem_286 (ι := σ.AbsVariant6 ⊕ β.CoeffAbsVariant) Sum.inl Sum.inr).map f (x := Sum.elim x y) h

end CoreArithmeticNs2576

end Arithmetic2.CurveReduction
