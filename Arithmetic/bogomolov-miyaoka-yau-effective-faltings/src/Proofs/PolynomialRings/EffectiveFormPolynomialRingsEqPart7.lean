import Proofs.MatrixLinear.EffectiveFormCoreArithmeticNs3454
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs332
open MvPolynomial CoreArithmeticNs3662
open scoped Classical

abbrev B := Bool × ℕ × ℕ

def IsPolynomialRingsEqPred224 (Γ : ComplexAnalyticNs64) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.IsArtinGaloisLtPred2 W) (Γ.IsArtinGaloisLtPred2 W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, ArtinGaloisNs2378.polynomial_rings_eq_lem_4632 ArtinGaloisNs2378.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem polynomial_rings_eq_lem_6652 {Γ : ComplexAnalyticNs64} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : PolynomialRingsNs1110 Γ W' a)
    (f : ∀ π, W π → W' π) : PolynomialRingsNs1110 Γ W fun π x w => a π x (f π w) := PolynomialRingsNs1346.pull h (IsPolynomialRingsEqPred224 Γ f)

theorem polynomial_rings_eq_lem_462 (hD : ArtinGaloisStruct68) {Γ : ComplexAnalyticNs64} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => R π x.1 x.2) : PolynomialRingsNs30 Γ fun π x => ∀ a, R π x a :=
  hD.prop_fld_1022 fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.abelian_heights_le_lem_14 W)) ha

theorem polynomial_rings_exists_lem_80 (hD : ArtinGaloisStruct68) {Γ : ComplexAnalyticNs64} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => R π x.1 x.2) : PolynomialRingsNs30 Γ fun π x => ∃ a, R π x a :=
  hD.prop_fld_2224 fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.abelian_heights_le_lem_14 W)) ha

abbrev ArtinGaloisNs26 (Γ : ComplexAnalyticNs64) (p : ∀ π, Γ.X π → MvPolynomial (Fin 2) ℂ) : Prop :=
  PolynomialRingsNs1346 (Γ.abelian_heights_le_lem_14 fun _ => Fin 2) fun π x => eval x.2 (p π x.1)

section
variable {Γ : ComplexAnalyticNs64}

theorem polynomial_rings_eq_lem_2400 (hD : ArtinGaloisStruct68) (hP : IrredMvpolyPolyStruct) {D : Γ.P → ℕ} (coreArithmeticDef_2268 : ArtinGaloisNs2378 D) {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (hy : PolynomialRingsNs1110 Γ (fun _ => ℕ × ℕ) y) : ArtinGaloisNs26 Γ fun π x => matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) (y π x) :=
  hP.core_arithmetic_eq_lem_20320 (Γ := Γ.abelian_heights_le_lem_14 fun _ => Fin 2) coreArithmeticDef_2268 (PolynomialRingsNs1110.pull hy (Hom.polynomialRingsDef_836 Γ _)) (hD.var _)

theorem polynomial_rings_eq_lem_4144 (hD : ArtinGaloisStruct68) (hP : IrredMvpolyPolyStruct) {D : Γ.P → ℕ} (coreArithmeticDef_2268 : ArtinGaloisNs2378 D) {y : ∀ π, Γ.X π → B → ℂ}
    (hy : PolynomialRingsNs1110 Γ (fun _ => B) y) (b : Bool) : ArtinGaloisNs26 Γ fun π x => matrix_linear_eq_of_mvpoly_poly_lem_274 (D π) fun m => y π x (b, m) :=
  polynomial_rings_eq_lem_2400 hD hP coreArithmeticDef_2268 (polynomial_rings_eq_lem_6652 hy fun _ m => (b, m))

theorem polynomial_rings_eq_lem_6340 (hT : ArtinGaloisStruct208) {p q} (hp : ArtinGaloisNs26 Γ p) (hq : ArtinGaloisNs26 Γ q) : ArtinGaloisNs26 Γ fun π x => p π x * q π x :=
  PolynomialRingsNs1346.congr (hT.mul hp hq) fun _ _ => map_mul _ _ _

theorem artin_galois_mem_lem_1180 (hT : ArtinGaloisStruct208) {p q} (hp : ArtinGaloisNs26 Γ p) (hq : ArtinGaloisNs26 Γ q) : ArtinGaloisNs26 Γ fun π x => p π x + q π x :=
  PolynomialRingsNs1346.congr (hT.add hp hq) fun _ _ => map_add _ _ _

theorem mvpoly_poly_eq_lem_748 (hT : ArtinGaloisStruct208) {p q} (hp : ArtinGaloisNs26 Γ p) (hq : ArtinGaloisNs26 Γ q) : ArtinGaloisNs26 Γ fun π x => p π x - q π x :=
  PolynomialRingsNs1346.congr (hT.sub hp hq) fun _ _ => map_sub _ _ _

theorem artinGaloisDef_1258 {a : ∀ π, Γ.X π → ℂ} (ha : PolynomialRingsNs1346 Γ a) : ArtinGaloisNs26 Γ fun π x => MvPolynomial.C (a π x) :=
  PolynomialRingsNs1346.congr (PolynomialRingsNs1346.pull ha (Hom.polynomialRingsDef_836 Γ _)) fun _ _ => eval_C _

theorem polynomial_rings_eq_zero_lem_430 (hD : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) (hP : IrredMvpolyPolyStruct) {C : ∀ π, Γ.X π → ArtinGaloisNs1732} (hC : ConvexMeasureNs1422 Γ C) {p}
    (hp : ArtinGaloisNs26 Γ p) : PolynomialRingsNs30 Γ fun π x => aeval (C π x).z (p π x) = 0 :=
  PolynomialRingsNs30.congr (polynomial_rings_eq_lem_462 hD (R := fun π x a => (C π x).ArtinGaloisNs2186 a → eval a (p π x) = 0) (hD.imp hC.2 (hT.eq hp hT.zero)))
    fun π x => hP.null _ _

theorem polynomial_rings_iff_lem_66 {K : Type} [Field K] (a b c d : K) : a / b = c / d ↔ (b = 0 ∧ d = 0) ∨
    (b = 0 ∧ d ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ d = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ d ≠ 0 ∧ a * d - c * b = 0) := by
  rcases eq_or_ne b 0 with hb | hb <;> rcases eq_or_ne d 0 with hd | hd
  · simp [hb, hd]
  · simp [hb, hd, eq_comm (a := (0 : K)), div_eq_zero_iff]
  · simp [hb, hd, div_eq_zero_iff]
  · simp [hb, hd, div_eq_div_iff hb hd, sub_eq_zero]

theorem polynomial_rings_eq_lem_654 (hD : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) (hP : IrredMvpolyPolyStruct) {C : ∀ π, Γ.X π → ArtinGaloisNs1732} (hC : ConvexMeasureNs1422 Γ C)
    {p q p' q'} (hp : ArtinGaloisNs26 Γ p) (hq : ArtinGaloisNs26 Γ q) (hp' : ArtinGaloisNs26 Γ p') (hq' : ArtinGaloisNs26 Γ q') :
    PolynomialRingsNs30 Γ fun π x => aeval (C π x).z (p π x) / aeval (C π x).z (q π x) =
      aeval (C π x).z (p' π x) / aeval (C π x).z (q' π x) := by
  have Z := fun {r} (hr : ArtinGaloisNs26 Γ r) => polynomial_rings_eq_zero_lem_430 hD hT hP hC hr
  refine PolynomialRingsNs30.congr (hD.or (hD.and (Z hq) (Z hq')) (hD.or (hD.and (Z hq) (hD.and (hD.not (Z hq')) (Z hp')))
    (hD.or (hD.and (hD.not (Z hq)) (hD.and (Z hq') (Z hp)))
      (hD.and (hD.not (Z hq)) (hD.and (hD.not (Z hq')) (Z (mvpoly_poly_eq_lem_748 hT (polynomial_rings_eq_lem_6340 hT hp hq') (polynomial_rings_eq_lem_6340 hT hp' hq))))))))
    fun π x => ?_
  rw [polynomial_rings_iff_lem_66]
  simp only [map_sub, map_mul, ne_eq]

theorem polynomial_rings_eq_lem_6034 (hD : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) (hP : IrredMvpolyPolyStruct) {C : ∀ π, Γ.X π → ArtinGaloisNs1732} (hC : ConvexMeasureNs1422 Γ C)
    {D D' : Γ.P → ℕ} (coreArithmeticDef_2268 : ArtinGaloisNs2378 D) (h_step_hyp_2444 : ArtinGaloisNs2378 D') {y y' : ∀ π, Γ.X π → B → ℂ} (hy : PolynomialRingsNs1110 Γ (fun _ => B) y)
    (hy' : PolynomialRingsNs1110 Γ (fun _ => B) y') : PolynomialRingsNs30 Γ fun π x => (C π x).linearRecurrenceDef (D π) (y π x) = (C π x).linearRecurrenceDef (D' π) (y' π x) :=
  polynomial_rings_eq_lem_654 hD hT hP hC (polynomial_rings_eq_lem_4144 hD hP coreArithmeticDef_2268 hy true) (polynomial_rings_eq_lem_4144 hD hP coreArithmeticDef_2268 hy false) (polynomial_rings_eq_lem_4144 hD hP h_step_hyp_2444 hy' true)
    (polynomial_rings_eq_lem_4144 hD hP h_step_hyp_2444 hy' false)

theorem polynomial_rings_eq_lem_7222 (hD : ArtinGaloisStruct68) {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {φ : ∀ π x, (C π x).K} (h : ArtinGaloisNs1644 Γ C φ) {D : Γ.P → ℕ}
    (coreArithmeticDef_2268 : ArtinGaloisNs2378 D) {y : ∀ π, Γ.X π → B → ℂ} (hy : PolynomialRingsNs1110 Γ (fun _ => B) y) :
    PolynomialRingsNs30 Γ fun π x => φ π x = (C π x).linearRecurrenceDef (D π) (y π x) :=
  hD.subst (R := fun π x v => φ π x = (C π x).linearRecurrenceDef (D π) v) (h.2.pull (((Hom.core_arithmetic_eq_lem_114 Γ).computable_eq_lem_8 coreArithmeticDef_2268).abelian_heights_le_lem_14 _)) hy

end

theorem polynomial_rings_exists_lem_788 (D : ℕ) : matrix_linear_eq_of_mvpoly_poly_lem_274 D (fun _ => 0) = 0 := by simp [matrix_linear_eq_of_mvpoly_poly_lem_274]

theorem polynomial_rings_exists_lem_734 (hR : CoreArithmeticNs42) (hP : IrredMvpolyPolyStruct) (C : ArtinGaloisNs1732) (n : ℕ) (hn : C.PolynomialRingsLemmasNs n) (f : C.K) (D : ℕ)
    (hD : mvpolyPolyDef_1002 ℂ f + (n + 1) ^ 2 ≤ D) : ∃ y, f = C.linearRecurrenceDef D y ∧ aeval C.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => y (false, m)) ≠ 0 := by
  by_cases hf : f = 0
  · refine ⟨fun q : B => if q.1 then 0 else (1 : MvPolynomial (Fin 2) ℂ).coeff
      (Finsupp.equivFunOnFinite.symm ![q.2.1, q.2.2]), ?_⟩
    have h1 : matrix_linear_eq_of_mvpoly_poly_lem_274 D (fun m => (1 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = 1 :=
      hP.combinatorics_graph_eq_lem_462 1 D fun j => by rw [← C_1, degreeOf_C]; exact Nat.zero_le _
    simp only [Bool.false_eq_true, ite_false, ite_true, ArtinGaloisNs1732.linearRecurrenceDef, h1, polynomial_rings_exists_lem_788, map_zero, map_one, zero_div, hf]
    exact ⟨trivial, one_ne_zero⟩
  · obtain ⟨y, hy⟩ := (hR C n hn).2 f D hD
    refine ⟨y, hy, fun h0 => hf ?_⟩
    rw [hy, ArtinGaloisNs1732.linearRecurrenceDef, h0, div_zero]

end PolynomialRingsNs332
end Arithmetic2.EffectiveForm

