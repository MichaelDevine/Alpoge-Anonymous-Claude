import Proofs.CoreArithmetic.CoreArithmeticNs2274MvpolyPolyTot
noncomputable section
namespace Arithmetic2.EffectiveForm.CoreArithmeticNs2274
open CoreArithmeticNs3662

abbrev CoreArithmeticStruct98 (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) : ∀ π, Γ.X π → Type 1 :=
  fun π x => ULift.{1} (W π → Place ℂ (C π x).K)

abbrev MatrixLinearNs2564 (Γ : ComplexAnalyticNs64) (W : Γ.P → Type) : Γ.P → Type := fun π => W π × (Bool × ℕ × ℕ)

def card_abs_prod_le_lem (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    ∀ π x, CoreArithmeticStruct98 Γ C W π x → (MatrixLinearNs2564 Γ W π → ℂ) → Prop :=
  fun π x a y => ∀ w (Q : Place ℂ (C π x).K),
    Q.suppSumProdDef 1 ((C π x).linearRecurrenceDef (D π) fun m => y (w, m)) ↔ Q = ULift.down a w

theorem core_arithmetic_exists_lem_454 (fd : IsMatrixLinearEqPred118) (rep : CoreArithmeticNs42) {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732}
    {W : Γ.P → Type} {n g : Γ.P → ℕ} (hn : ∀ π x, (C π x).PolynomialRingsLemmasNs (n π))
    (hg : ∀ π x, genus ℂ (C π x).K ≤ g π) :
    ∀ π x a, ∃ y, card_abs_prod_le_lem Γ C W (fun π => mvpoly_poly_tot_deg_le_lem_236 (g π) (n π)) π x a y := by
  intro π x a
  have : ∀ w, ∃ coreArithmeticDef_2608 : Bool × ℕ × ℕ → ℂ, ∀ Q : Place ℂ (C π x).K,
      Q.suppSumProdDef 1 ((C π x).linearRecurrenceDef (mvpoly_poly_tot_deg_le_lem_236 (g π) (n π)) coreArithmeticDef_2608) ↔ Q = ULift.down a w := by
    intro w
    obtain ⟨f, hfd, hf⟩ := (fd ℂ (C π x).K).single (ULift.down a w)
    obtain ⟨coreArithmeticDef_2608, rfl⟩ := (rep (C π x) (n π) (hn π x)).2 f (mvpoly_poly_tot_deg_le_lem_236 (g π) (n π))
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right (hg π x) 1)) _)
    exact ⟨coreArithmeticDef_2608, hf⟩
  choose coreArithmeticDef_2608 hyw using this
  exact ⟨fun p => coreArithmeticDef_2608 p.1 p.2, hyw⟩

abbrev coreArithmeticDef_2078 (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, card_abs_prod_le_lem Γ C W D π x a y) : ComplexAnalyticNs64 :=
  Γ.ext (CoreArithmeticStruct98 Γ C W) (MatrixLinearNs2564 Γ W) (card_abs_prod_le_lem Γ C W D) h

abbrev CoreArithmeticNs3954 (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, card_abs_prod_le_lem Γ C W D π x a y) : ComplexAnalyticNs64 :=
  (((Γ.IsArtinGaloisLtPred2 W).polynomial_rings_eq_of_mvpoly_poly_lem_4).abelian_heights_le_lem_14 fun _ => Bool × ℕ × ℕ).ext (fun p x => CoreArithmeticStruct98 Γ C W p.1.1 x.1)
    (fun p => MatrixLinearNs2564 Γ W p.1.1) (fun p x a y => card_abs_prod_le_lem Γ C W D p.1.1 x.1 a y) fun p x a => h p.1.1 x.1 a

def coreArithmeticDef_2744 (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, card_abs_prod_le_lem Γ C W D π x a y) :
    Hom ((((coreArithmeticDef_2078 Γ C W D h).IsArtinGaloisLtPred2 W).polynomial_rings_eq_of_mvpoly_poly_lem_4).abelian_heights_le_lem_14 fun _ => Bool × ℕ × ℕ) (CoreArithmeticNs3954 Γ C W D h) :=
  ⟨fun p => p, ArtinGaloisNs2378.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

abbrev MatrixLinearNs1222 (Γ : ComplexAnalyticNs64) (W : Γ.P → Type) : ComplexAnalyticNs64 := ((Γ.IsArtinGaloisLtPred2 W).polynomial_rings_eq_of_mvpoly_poly_lem_4).abelian_heights_le_lem_14 fun _ => Bool × ℕ × ℕ

abbrev CoreArithmeticNs1616 (Γ : ComplexAnalyticNs64) (W : Γ.P → Type) : (MatrixLinearNs1222 Γ W).P → Type := fun p => MatrixLinearNs2564 Γ W p.1.1

abbrev IsCoreArithmeticExistsPred468 (Γ : ComplexAnalyticNs64) (W : Γ.P → Type) : Hom ((MatrixLinearNs1222 Γ W).abelian_heights_le_lem_14 (CoreArithmeticNs1616 Γ W)) Γ :=
  (Hom.polynomialRingsDef_836 _ _).trans ((Hom.polynomialRingsDef_836 _ _).trans ((Hom.linear_recurrence_eq_lem_8 _).trans (Hom.polynomialRingsDef_38 Γ W)))

theorem core_arithmetic_eq_lem_20680 (dl : ArtinGaloisStruct68) (IsMatrixLinearExistsPred212 : ArtinGaloisStruct208) (rel : ArtinGaloisNs24) (kl : MatrixLinearStruct66) {Γ : ComplexAnalyticNs64}
    {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {W : Γ.P → Type} {D : Γ.P → ℕ} (hc : ConvexMeasureNs1422 Γ C) (coreArithmeticDef_2268 : ArtinGaloisNs2378 D)
    (h : ∀ π x a, ∃ y, card_abs_prod_le_lem Γ C W D π x a y) :
    ArtinGaloisNs3060 (coreArithmeticDef_2078 Γ C W D h) ((Hom.IsPolynomialRingsEqPred1662 Γ _ _ _ h).sumDef_12 C) W fun π x => ULift.down x.2 := by
  have E := dl.prop_fld_1476 (Γ := MatrixLinearNs1222 Γ W)
    (Y := fun p x => CoreArithmeticStruct98 Γ C W p.1.1 x.1) (W := CoreArithmeticNs1616 Γ W)
    (r := fun p x a y => card_abs_prod_le_lem Γ C W D p.1.1 x.1 a y) (h := fun p x a => h p.1.1 x.1 a)
    (R := fun p x a => (ULift.down a p.1.2).suppSumProdDef 1 ((C p.1.1 x.1).linearRecurrenceDef p.2 x.2))
    (R' := fun p x y => Z ((C p.1.1 x.1).linearRecurrenceDef (D p.1.1) fun m => y (p.1.2, m))
      ((C p.1.1 x.1).linearRecurrenceDef p.2 x.2)) ?_ ?_
  · exact PolynomialRingsNs30.pull E (coreArithmeticDef_2744 Γ C W D h)
  · have hc0 := hc.pull (IsCoreArithmeticExistsPred468 Γ W)
    have hu := kl.el hc0 (coreArithmeticDef_2268.comp (IsCoreArithmeticExistsPred468 Γ W).core_arithmetic_prop_of_prime_lem_8)
      (polynomial_rings_eq_lem_7166 (V := fun _ => Bool × ℕ × ℕ) (dl.var (CoreArithmeticNs1616 Γ W)) fun p m => (p.1.2, m))
    have core_arithmetic_eq_lem_15176 := kl.el (D := fun p : (Σ π, W π) × ℕ => p.2) hc0 (ArtinGaloisNs2378.snd ArtinGaloisNs2378.id')
      ((dl.var (Γ := (Γ.IsArtinGaloisLtPred2 W).polynomial_rings_eq_of_mvpoly_poly_lem_4) fun _ => Bool × ℕ × ℕ).pull (Hom.polynomialRingsDef_836 (MatrixLinearNs1222 Γ W) (CoreArithmeticNs1616 Γ W)))
    exact polynomial_rings_eq_lem_3912 dl IsMatrixLinearExistsPred212 rel kl hc0 hu core_arithmetic_eq_lem_15176
  · intro p x a y hr
    exact ⟨fun h' => ⟨_, (hr _ _).2 rfl, h'⟩, fun ⟨Q, hQ, core_arithmetic_eq_lem_15176⟩ => (hr _ _).1 hQ ▸ core_arithmetic_eq_lem_15176⟩

end Arithmetic2.EffectiveForm.CoreArithmeticNs2274
