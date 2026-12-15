import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs748
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs332
open MvPolynomial CoreArithmeticNs3662
open scoped Classical

abbrev ConvexMeasureNs1988 {Γ : ComplexAnalyticNs64} (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π) : Type 1 :=
  ULift.{1} {f : W π → (C π x).K // ∀ w, ∃ y, f w = (C π x).linearRecurrenceDef (D π) y}

def IsPolynomialRingsPropPred4 {Γ : ComplexAnalyticNs64} (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : ConvexMeasureNs1988 C W D π x) (v : W π × B → ℂ) : Prop :=
  ∀ w, a.down.1 w = (C π x).linearRecurrenceDef (D π) fun m => v (w, m)

theorem polynomial_rings_exists_lem_244 {Γ : ComplexAnalyticNs64} (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : ConvexMeasureNs1988 C W D π x) : ∃ v, IsPolynomialRingsPropPred4 C W D π x a v := by
  choose y hy using a.down.2
  exact ⟨fun q => y q.1 q.2, hy⟩

abbrev polynomialRingsDef_78 (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) (D : Γ.P → ℕ) : ComplexAnalyticNs64 :=
  Γ.ext (ConvexMeasureNs1988 C W D) (fun π => W π × B) (IsPolynomialRingsPropPred4 C W D) (polynomial_rings_exists_lem_244 C W D)

abbrev IsPolynomialRingsEqPred716 (Γ : ComplexAnalyticNs64) (W : Γ.P → Type) : ComplexAnalyticNs64 := (Γ.IsArtinGaloisLtPred2 W).polynomial_rings_eq_of_mvpoly_poly_lem_4.abelian_heights_le_lem_14 fun _ => B

abbrev IsPolynomialRingsEqPred798 (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) (D : Γ.P → ℕ) : ComplexAnalyticNs64 :=
  (IsPolynomialRingsEqPred716 Γ W).ext (fun q x => ConvexMeasureNs1988 C W D q.1.1 x.1) (fun q => W q.1.1 × B)
    (fun q x a v => IsPolynomialRingsPropPred4 C W D q.1.1 x.1 a v) (fun q x a => polynomial_rings_exists_lem_244 C W D q.1.1 x.1 a)

def polynomialRingsDef_1074 (Γ : ComplexAnalyticNs64) (C : ∀ π, Γ.X π → ArtinGaloisNs1732) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    Hom (((polynomialRingsDef_78 Γ C W D).IsArtinGaloisLtPred2 W).polynomial_rings_eq_of_mvpoly_poly_lem_4.abelian_heights_le_lem_14 fun _ => B) (IsPolynomialRingsEqPred798 Γ C W D) :=
  ⟨fun q => q, ArtinGaloisNs2378.id', fun s => ⟨(s.1.1, s.2), s.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun g => .inl (.inl g)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

def IsPolynomialRingsLePred78 (Γ : ComplexAnalyticNs64) (W : Γ.P → Type) (W' : (IsPolynomialRingsEqPred716 Γ W).P → Type) : Hom ((IsPolynomialRingsEqPred716 Γ W).abelian_heights_le_lem_14 W') Γ :=
  (Hom.polynomialRingsDef_836 _ _).trans ((Hom.polynomialRingsDef_836 _ _).trans ((Hom.linear_recurrence_eq_lem_8 _).trans (Hom.polynomialRingsDef_38 Γ W)))

section
variable (hD : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) (hP : IrredMvpolyPolyStruct) (hR : CoreArithmeticNs42)
variable {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732}
include hD hT hP hR

theorem polynomial_rings_prop_lem_1508 (hC : ConvexMeasureNs1422 Γ C) {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} (core_arithmetic_eq_lem_17194 : ArtinGaloisNs2378 e) (he : ∀ π x, mvpolyPolyDef_1002 ℂ (φ π x) ≤ e π)
    (h : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) ψ, ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) ψ → PolynomialRingsNs30 Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) :
    ArtinGaloisNs1644 Γ C φ :=
  ⟨⟨e, core_arithmetic_eq_lem_17194, he⟩, PolynomialRingsNs30.congr (h _ (polynomialRingsDef_176 Γ) _ (polynomial_rings_eq_lem_2736 hD hT hP hR (hC.pull (polynomialRingsDef_176 Γ)) (ArtinGaloisNs2378.snd ArtinGaloisNs2378.id')
    (hD.var (Γ := Γ.polynomial_rings_eq_of_mvpoly_poly_lem_4) fun _ => B))) fun _ _ => eq_comm⟩

theorem polynomial_rings_eq_lem_4164 (hC : ConvexMeasureNs1422 Γ C) {W : Γ.P → Type} {D : Γ.P → ℕ} (coreArithmeticDef_2268 : ArtinGaloisNs2378 D) :
    ArtinGaloisNs2468 (polynomialRingsDef_78 Γ C W D) ((Hom.IsPolynomialRingsEqPred1662 Γ _ _ _ _).sumDef_12 C) W fun _ x => x.2.down.1 := by
  obtain ⟨n, mkPlacedTensor, hn⟩ := hC.1
  refine ⟨⟨fun p => 4 * D p.1 * n p.1, (((ArtinGaloisNs2378.const 4).mul coreArithmeticDef_2268).mul mkPlacedTensor).comp (ArtinGaloisNs2378.matrixDetDef ArtinGaloisNs2378.id'), fun p x => ?_⟩, ?_⟩
  · show mvpolyPolyDef_1002 ℂ (x.2.down.1 p.2) ≤ 4 * D p.1 * n p.1
    obtain ⟨y, hy⟩ := x.2.down.2 p.2
    rw [hy]
    exact (hR _ _ (hn p.1 x.1)).1 _ _
  have hb : PolynomialRingsNs30 ((IsPolynomialRingsEqPred716 Γ W).abelian_heights_le_lem_14 fun q => W q.1.1 × B) fun q x =>
      (C q.1.1 x.1.1).linearRecurrenceDef (D q.1.1) (fun m => x.2 (q.1.2, m)) = (C q.1.1 x.1.1).linearRecurrenceDef q.2 x.1.2 :=
    polynomial_rings_eq_lem_6034 hD hT hP (hC.pull (IsPolynomialRingsLePred78 Γ W fun q => W q.1.1 × B))
      (coreArithmeticDef_2268.comp (IsPolynomialRingsLePred78 Γ W fun q => W q.1.1 × B).core_arithmetic_prop_of_prime_lem_8) (ArtinGaloisNs2378.snd ArtinGaloisNs2378.id')
      (polynomial_rings_eq_lem_6652 (hD.var (Γ := IsPolynomialRingsEqPred716 Γ W) fun q => W q.1.1 × B) fun q m => (q.1.2, m))
      (PolynomialRingsNs1110.pull (hD.var (Γ := (Γ.IsArtinGaloisLtPred2 W).polynomial_rings_eq_of_mvpoly_poly_lem_4) fun _ => B) (Hom.polynomialRingsDef_836 (IsPolynomialRingsEqPred716 Γ W) _))
  have he : PolynomialRingsNs30 (IsPolynomialRingsEqPred798 Γ C W D) fun q x => x.2.down.1 q.1.2 = (C q.1.1 x.1.1).linearRecurrenceDef q.2 x.1.2 :=
    hD.prop_fld_1476 (Γ := IsPolynomialRingsEqPred716 Γ W) (Y := fun q x => ConvexMeasureNs1988 C W D q.1.1 x.1) (W := fun q => W q.1.1 × B)
      (r := fun q x a v => IsPolynomialRingsPropPred4 C W D q.1.1 x.1 a v) (h := fun q x a => polynomial_rings_exists_lem_244 C W D q.1.1 x.1 a)
      (R := fun q x a => a.down.1 q.1.2 = (C q.1.1 x.1).linearRecurrenceDef q.2 x.2)
      (R' := fun q x v => (C q.1.1 x.1).linearRecurrenceDef (D q.1.1) (fun m => v (q.1.2, m)) = (C q.1.1 x.1).linearRecurrenceDef q.2 x.2) hb
      fun q x a v core_arithmetic_eq_lem_15176 => by rw [core_arithmetic_eq_lem_15176 q.1.2]
  exact PolynomialRingsNs30.congr (he.pull (polynomialRingsDef_1074 Γ C W D)) fun _ _ => Iff.rfl

theorem polynomial_rings_exists_lem_270 (hC : ConvexMeasureNs1422 Γ C) {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) (core_arithmetic_eq_lem_17194 : ArtinGaloisNs2378 e)
    (hb : ∀ π x f, R π x f → ∃ f', (∀ w, mvpolyPolyDef_1002 ℂ (f' w) ≤ e π) ∧ R π x f')
    (h_step_hyp_33862 : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) f, ArtinGaloisNs2468 Γ' (ρ.sumDef_12 C) (fun π => W (ρ.par π)) f →
      PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : PolynomialRingsNs30 Γ fun π x => ∃ f, R π x f := by
  obtain ⟨n, mkPlacedTensor, hn⟩ := hC.1
  obtain ⟨D, coreArithmeticDef_2268, h_prod_le_hyp_10⟩ : ∃ D : Γ.P → ℕ, ArtinGaloisNs2378 D ∧ ∀ π k, k ≤ e π → k + (n π + 1) ^ 2 ≤ D π :=
    ⟨_, core_arithmetic_eq_lem_17194.add ((mkPlacedTensor.add (ArtinGaloisNs2378.const 1)).pow (ArtinGaloisNs2378.const 2)), fun π k hk => Nat.add_le_add_right hk _⟩
  have h1 : PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 fun π => W π × B) fun π x => ∃ a, IsPolynomialRingsPropPred4 C W D π x.1 a x.2 :=
    PolynomialRingsNs30.congr (hD.pure fun _ => True) fun π x => iff_true_intro
      ⟨⟨⟨fun w => (C π x.1).linearRecurrenceDef (D π) fun m => x.2 (w, m), fun _ => ⟨_, rfl⟩⟩⟩, fun _ => rfl⟩
  have h2 : PolynomialRingsNs30 (polynomialRingsDef_78 Γ C W D) fun π x => R π x.1 x.2.down.1 :=
    h_step_hyp_33862 (polynomialRingsDef_78 Γ C W D) (Hom.IsPolynomialRingsEqPred1662 Γ (ConvexMeasureNs1988 C W D) (fun π => W π × B) (IsPolynomialRingsPropPred4 C W D) (polynomial_rings_exists_lem_244 C W D))
      (fun _ x => x.2.down.1) (polynomial_rings_eq_lem_4164 hD hT hP hR hC coreArithmeticDef_2268)
  refine PolynomialRingsNs30.congr (hD.prop_fld_1648 (Γ := Γ) (Y := ConvexMeasureNs1988 C W D) (W := fun π => W π × B) (r := IsPolynomialRingsPropPred4 C W D)
    (h := polynomial_rings_exists_lem_244 C W D) (R := fun π x a => R π x a.down.1) h1 h2) fun π x =>
    ⟨fun ⟨f, hf⟩ => ?_, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
  obtain ⟨f', hf', hr⟩ := hb π x f hf
  exact ⟨⟨⟨f', fun w => (hR _ _ (hn π x)).2 _ _ (h_prod_le_hyp_10 π _ (hf' w))⟩⟩, hr⟩

end
end PolynomialRingsNs332
end Arithmetic2.EffectiveForm

