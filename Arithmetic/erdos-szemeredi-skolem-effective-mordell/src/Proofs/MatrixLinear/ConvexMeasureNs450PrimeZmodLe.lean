module

public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

theorem prime_zmod_le_lem_6 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  Nat.one_lt_pow j.succ_ne_zero (Fact.out : p.Prime).one_lt
private theorem zmod_eq_lem_1094 (n : ℕ) : zmodZmodDef_58 p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [zmodZmodDef_58, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero)
theorem zmod_eq_lem_568 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a + b) = zmodZmodDef_66 a + zmodZmodDef_66 b :=
  Finsupp.ext fun i => zmod_eq_lem_190 (a i) (b i)
theorem matrix_linear_exists_of_zmod_lem_8 (s : ZMod p) (a : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 ((s.val : ZMod (p ^ (j + 1))) • a) = s • zmodZmodDef_66 a :=
  Finsupp.ext fun i => (zmod_le_lem_16 _ (a i)).trans (by rw [zmod_eq_lem_1094, ZMod.natCast_zmod_val]; rfl)
theorem zmod_eq_lem_800 (i : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p j) = Finsupp.single i 1 := by
  rw [zmodZmodDef_66, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), zmod_eq_lem_1094, Nat.cast_one]
theorem lin_indep_zmod_eq_lem_8 (g : MatrixLinearNs806 p j) : LinearIndependent (ZMod p) ![zmodZmodDef_66 (matrix_linear_exists_lem g 0), zmodZmodDef_66 (matrix_linear_exists_lem g 1)] := by
  obtain ⟨b, -, hb, -⟩ := surj_zmod_exists_lem (p := p) (n := j)
  have base : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ArtinGaloisStruct14 p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa using congrArg (· 0) e, by simpa using congrArg (· 1) e⟩
  have := base.map' (b g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, zmod_eq_lem_800]

def zmodZmodDef_6 : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty
theorem lin_indep_zmod_ne_lem (s : OnePoint (ZMod p)) : s ≠ zmodZmodDef_6 s := by
  induction s using OnePoint.rec
  exacts [OnePoint.infty_ne_coe _, OnePoint.coe_ne_infty _]
theorem lin_indep_zmod_prop_lem_2 {d d' : ArtinGaloisStruct14 p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![absZmodDef_44 p d d' s, absZmodDef_44 p d d' (zmodZmodDef_6 s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [absZmodDef_44, zmodZmodDef_6] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h
theorem matrix_linear_ne_zero_of_lin_indep_zmod_lem {d d' : ArtinGaloisStruct14 p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    absZmodDef_44 p d d' s ≠ 0 := (lin_indep_zmod_prop_lem_2 h s).ne_zero 0

structure ArtinGaloisNs1328 (g g' : MatrixLinearNs806 p j) (s : OnePoint (ZMod p)) : Prop where
  line : artinGaloisDef_1418 (matrix_linear_exists_lem g' 0) = absZmodDef_14 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) s
  prop_fld_490 : artinGaloisDef_1418 (matrix_linear_exists_lem g' 1) = absZmodDef_26 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) s
  prop_fld_2072 : zmodZmodDef_66 (matrix_linear_exists_lem g' 0) = absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) s
  prop_fld_2012 : zmodZmodDef_66 (matrix_linear_exists_lem g' 1) = absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) (zmodZmodDef_6 s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' ({0, 1} : Finset ℕ))
private theorem convex_measure_eq_lem_3234 {a b : IsSubmoduleIffPred42 p j} (h : LinearIndependent (ZMod p) ![zmodZmodDef_66 a, zmodZmodDef_66 b]) :
    ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g 0 = a ∧ matrix_linear_exists_lem g 1 = b := by
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem_2 ![a, b] (by convert h using 1; ext1 i; fin_cases i <;> rfl) Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩
theorem matrix_linear_exists_of_zmod_lem_2 (g : MatrixLinearNs806 p j) (s : OnePoint (ZMod p)) : ∃ g', ArtinGaloisNs1328 g g' s := by
  have h := lin_indep_zmod_eq_lem_8 g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', e₀, e₁⟩ := convex_measure_eq_lem_3234 (a := matrix_linear_exists_lem g 1) (b := matrix_linear_exists_lem g 0) (LinearIndependent.pair_symm_iff.1 h)
    refine ⟨g', congrArg artinGaloisDef_1418 e₀, congrArg artinGaloisDef_1418 e₁, congrArg zmodZmodDef_66 e₀, by simp [e₁, absZmodDef_44, zmodZmodDef_6], ?_⟩
    simp only [Finset.coe_pair, Set.image_pair, e₀, e₁, Set.pair_comm]
  | coe s =>
    have IsPolynomialRingsExistsPred102 : zmodZmodDef_66 (matrix_linear_exists_lem g 0 + (s.val : ZMod (p ^ (j + 1))) • matrix_linear_exists_lem g 1) = zmodZmodDef_66 (matrix_linear_exists_lem g 0) + s • zmodZmodDef_66 (matrix_linear_exists_lem g 1) := by
      rw [zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8]
    obtain ⟨g', e₀, e₁⟩ := convex_measure_eq_lem_3234 (IsPolynomialRingsExistsPred102 ▸ (LinearIndependent.pair_add_smul_left_iff s).2 h)
    refine ⟨g', ?_, congrArg artinGaloisDef_1418 e₁, (congrArg zmodZmodDef_66 e₀).trans IsPolynomialRingsExistsPred102, congrArg zmodZmodDef_66 e₁, ?_⟩
    · rw [e₀, artinGaloisDef_1418, zmod_eq_lem_1160, norm_eq_lem_112]
      rfl
    · simp only [Finset.coe_pair, Set.image_pair, e₀, e₁]
      refine Submodule.ext fun x => ?_
      simp only [Submodule.mem_span_pair]
      exact ⟨fun ⟨a, b, e⟩ => ⟨a, b + a * s.val, by rw [← e]; module⟩,
        fun ⟨a, b, e⟩ => ⟨a, b - a * s.val, by rw [← e]; module⟩⟩

omit [Fact p.Prime] in
theorem matrix_linear_ne_zero_lem_858 (i : ℕ) : artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) i) = artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 i) := matrix_linear_eq_lem_716 convexMeasureDef_470 i
theorem lin_indep_zmod_exists_lem (g : MatrixLinearNs806 p j) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) :=
  (matrix_linear_eq_lem_5946 g Fin.valEmbedding).comp (convex_measure_eq_lem_4216 (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1))))
theorem matrix_linear_eq_lem_5208 (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs1134 (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) :=
  (convex_measure_iff_lem_316.1 (matrix_linear_eq_lem_5946 g (⟨fun _ : Unit => i, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
private theorem MatrixLinearNs1134.convex_measure_eq_lem_3530 {Γ : Type} [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') : ConvexMeasureNs752 E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem convex_measure_eq_lem_6604 {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    ∃ σ : convexMeasureDef_312, convex_measure_eq_lem_1760 σ E₁ = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0) ∧ convex_measure_eq_lem_1760 σ E₂ = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1) := by
  obtain ⟨σ, e⟩ := conj' hE.1 (lin_indep_zmod_exists_lem 1).1 (MatrixLinearNs1134.convex_measure_eq_lem_3530 hE (lin_indep_zmod_exists_lem 1))
  exact ⟨σ, congrArg (Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ ·) e⟩
private theorem matrix_linear_eq_lem_7592 {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) : ∃ σ : convexMeasureDef_312, IsConvexMeasureExistsPred126 p j (convex_measure_eq_lem_1760 σ Z) := by
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82
  let Γ := (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))
  let N := Fintype.card (Γ × Fin (p ^ (j + 1) + 1))
  have hN : p ^ (j + 1) + 1 ≤ N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hq := prime_zmod_le_lem_6 p j
  have : NeZero N := ⟨by omega⟩
  let e : ZMod N ≃ Γ × Fin (p ^ (j + 1) + 1) := Fintype.equivOfCardEq (ZMod.card N)
  have u : MatrixLinearNs1134 (artinGaloisDef_50 N 0) :=
    (convex_measure_iff_lem_316.1 (convex_measure_eq_lem_5760 (q := N) (by omega) (⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
  have u' : MatrixLinearNs1134 (Prod.fst ∘ e ∘ artinGaloisDef_50 N 0) :=
    (convex_measure_iff_lem_102.1 (show MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 _ (Prod.snd ∘ e ∘ artinGaloisDef_50 N 0)) from u.comp (convex_measure_eq_lem_4216 e))).1
  obtain ⟨σ, hσ⟩ := conj' (discr_measurable_eq_lem I).1 u'.1 (MatrixLinearNs1134.convex_measure_eq_lem_3530 (discr_measurable_eq_lem I) u')
  refine ⟨σ, {val_iff_lem_8 N 0}, fun ω ω' h => hI fun n hn => ?_, fun l hl => ?_⟩
  · have c : artinGaloisDef_50 N 0 ω = artinGaloisDef_50 N 0 ω' := by rw [artinGaloisDef_50, artinGaloisDef_50, h _ (by simp)]
    have : convex_measure_eq_lem_1760 σ (IsPrimeLePred116 I) ω = convex_measure_eq_lem_1760 σ (IsPrimeLePred116 I) ω' := by simp only [hσ, Function.comp, c]
    exact congrFun this ⟨n, hn⟩
  · have := congrArg Prod.fst (Finset.mem_singleton.1 hl)
    simp only [val_iff_lem_8] at this
    omega
theorem matrix_linear_eq_of_zmod_lem_86 {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {Δ : Type} {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) : ∃ σ : convexMeasureDef_312, convex_measure_eq_lem_1760 σ E₁ = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0) ∧
      convex_measure_eq_lem_1760 σ E₂ = artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1) ∧ IsConvexMeasureExistsPred126 p j (convex_measure_eq_lem_1760 σ Z) := by
  obtain ⟨τ, I, hI, off⟩ := matrix_linear_eq_lem_7592 (p := p) (j := j) IsConvexMeasureExistsPred82.2.1
  have u := lin_indep_zmod_exists_lem (1 : MatrixLinearNs806 p j)
  have dep : DependsOn (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) 1)))
      (({val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 0), val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 1)} : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun ω ω' h => by
    simp only [matrix_linear_ne_zero_lem_858, mvpoly_poly_eq_lem_28, artinGaloisDef_50]
    rw [h _ (by simp), h _ (by simp)]
  have ind := convex_measure_prop_of_disjoint_lem_2 dep hI (by simp [off])
  obtain ⟨σ, e⟩ := conj' (hE.1.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82.2.1) (u.1.mvpoly_poly_eq_lem_28 ind.2.1) fun c => by
    have law : card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 τ Z ω = c.2) = card_abs_prod_le_lem fun ω => Z ω = c.2 := convex_measure_eq_lem_3330 τ (IsConvexMeasureExistsPred82.2.1.comp (· = c.2))
    simp only [Prod.ext_iff (y := c)]
    rw [IsConvexMeasureExistsPred82.2.2, ind.2.2, law, MatrixLinearNs1134.convex_measure_eq_lem_3530 hE u]
  have eZ : convex_measure_eq_lem_1760 σ Z = convex_measure_eq_lem_1760 τ Z := congrArg (Prod.snd ∘ ·) e
  exact ⟨σ, congrArg (Prod.fst ∘ Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ Prod.fst ∘ ·) e, I, eZ ▸ hI, off⟩
theorem zmod_eq_lem_660 (σ : convexMeasureDef_312) (x : W.M.F) : norm_integral_eq_of_measurable_lem (σ • x) = norm_integral_eq_of_measurable_lem x := by rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← dist_smul σ x, convex_measure_eq_zero_lem_972]
theorem matrix_linear_eq_of_zmod_lem_132 {q y : ConvexMeasureNs1340 W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (σ : convexMeasureDef_312) (s) : σ • convexMeasureDef_462 q y E₁ E₂ s = convexMeasureDef_462 q y (convex_measure_eq_lem_1760 σ E₁) (convex_measure_eq_lem_1760 σ E₂) s := by
  obtain ⟨u, u', -⟩ := convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 hE s).1
  rw [convexMeasureDef_462, convex_measure_eq_lem_3814, hq σ _ u, hy σ _ u']
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]
theorem matrix_linear_prop_lem_2164 {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) (g : MatrixLinearNs806 p j) : (convexMeasureDef_594 convexMeasureDef_470 g 0).MatrixLinearNs2764 W (x (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) := by
  have u := (convex_measure_iff_lem_102.1 (lin_indep_zmod_exists_lem (1 : MatrixLinearNs806 p j))).2.1
  have e : x (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) = rho _ convexMeasureDef_470 g • x (artinGaloisDef_1418 (matrix_linear_exists_lem 1 1)) := by
    rw [hx _ _ u, zmod_le_lem_22 convexMeasureDef_470 (prime_zmod_le_lem_6 p j)]
    rfl
  rw [e, WittSubspaceNs122.MatrixLinearNs2764, convexMeasureDef_594, inv_smul_smul]
  refine ((hx.polynomial_rings_exists_lem u).convex_measure_prop_lem_1182 (I := {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 1)}) fun ω ω' h => ?_).IsTensorLiouvilleLtPred
    (Finset.disjoint_singleton.2 fun e => zero_ne_one (convexMeasureDef_470.injective (congrArg Prod.snd e)))
  rw [matrix_linear_ne_zero_lem_858, artinGaloisDef_50, artinGaloisDef_50, h _ (by simp)]
theorem MatrixLinearNs1824.IsTensorLiouvilleLtPred {y : W.M.F} (hy : MatrixLinearNs1824 p j y) (i : ℕ) : (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).MatrixLinearNs2764 W y := by
  obtain ⟨I, hI, off⟩ := hy
  rw [WittSubspaceNs122.MatrixLinearNs2764, convexMeasureDef_594, map_one, inv_one, one_smul]
  exact hI.IsTensorLiouvilleLtPred (by simp [off])

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
