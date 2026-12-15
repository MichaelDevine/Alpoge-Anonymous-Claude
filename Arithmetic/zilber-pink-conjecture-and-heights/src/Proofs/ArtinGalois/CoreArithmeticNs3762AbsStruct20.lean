import Proofs.ArtinGalois.CoreArithmeticNs3762CombinatoricsGraphNs772
import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3762
open Matrix PureShimura.ArtinGaloisNs1350

variable {p : ℕ} [Fact p.Prime] {v : CoreArithmeticNs226 p} {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {M : ℕ} (a : ComplexAnalyticNs64 v C s M) (b : ComplexAnalyticNs64 v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (ArtinGaloisNs2186 : (B →+* v.V) → IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def AbsStruct20 (f : Fin (C.r 3) → a.R) (r : a.R) : Prop := ∀ (F : Type) [Field F] [CharZero F] (z : a.R →+* F),
  IsAlgebraic (Subring.closure (z '' (Set.range f ∪ {c | ∀ i, a.d i c = 0}))) (z r)
def IsIdealSumExistsPred2 (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → CoreArithmeticNs1920 s.N b.R),
  ((∀ k r r', AbsStruct20 b f (w k r r')) ∧ ∀ j, AbsStruct20 b f (b.t j)) ∧
  (∀ x' ψ y β E E', ArtinGaloisNs2186 x' y β → a.ArtinGaloisNs2186 (x'.comp ι) y E → b.ArtinGaloisNs2186 ψ (mvpoly_poly_eq_lem_4 β y) E' →
    ((p : ℂ) ^ e) • (E' * coeff_deg_sum_mem_lem β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → CoreArithmeticNs3732 c ∧ IsMatrixEqPred52 s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
def IsArtinGaloisEqPred730 {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (e : Fin (C.r 3) → m.κ) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x' y β I τ (ϑ : B →+* SchemesCurvesNs.PolynomialRingsNs8 T ℂ), ArtinGaloisNs2186 x' (o.pr y) (o.mat β) → SchemesCurvesNs.IsMvpolyPolyPropPred34 m v.V y I τ →
    (∀ r, MvPowerSeries.constantCoeff (ϑ r) = x' r) → (∀ j l, ϑ (ι (f j)) * τ (m.z (e l)) = ϑ (ι (f l)) * τ (m.z (e j))) →
    ∀ j l, ϑ (g j) * τ (T.ρ β⁻¹ (m.z (e l))) = ϑ (g l) * τ (T.ρ β⁻¹ (m.z (e j)))
variable (v C s) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (𝒜 : ∀ M, Set (ComplexAnalyticNs64 v C s M))
structure ConvexMeasureNs1988 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (MatrixDetStruct4 C s K N)) (r m₀ : ℕ) (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D)
    (m : T.MatrixLinearNs1644) (e₀ : Fin (C.r 3) → m.κ) : Prop extends PolynomialRingsNs176 v C s H 𝒜 𝒢 r m₀ c 𝔱 where
  prop_fld_1916 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, SchemesCurvesNs6 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ ArtinGaloisNs2186 e g, MatrixLinearNs510 a ι ArtinGaloisNs2186 g k e i 𝓗 ∧ IsArtinGaloisEqPred730 a ι ArtinGaloisNs2186 g o m e₀ f ∧ ∀ b ∈ 𝒜 3, ∀ i' f', SchemesCurvesNs6 b i' f' → IsIdealSumExistsPred2 a b ι ArtinGaloisNs2186 g i' f'
  IsAbsExistsPred156 : ∀ a ∈ 𝒜 3, ∀ i f, SchemesCurvesNs6 a i f → ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k →
    (∃ y, CoreArithmeticNs1252 v C (h.map (Int.castRingHom _)) y) → ¬ (p : a.R) ∣ MvPolynomial.aeval f h
  exp : ∀ a ∈ 𝒜 3, ∀ i f, SchemesCurvesNs6 a i f → ∀ x y E I τ, a.ArtinGaloisNs2186 x (o.pr y) E → SchemesCurvesNs.IsMvpolyPolyPropPred34 m v.V y I τ → ∃ Θ : a.R →+* SchemesCurvesNs.PolynomialRingsNs8 T ℂ,
    (∀ r, SchemesCurvesNs.PolynomialRingsNs1006 v.V (Θ r) ∧ MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (e₀ l)) = Θ (f l) * τ (m.z (e₀ j))
variable {v C s H 𝒜} {Φ : ∀ {M} (a : ComplexAnalyticNs64 v C s M), (a.R →+* a.R) → CoreArithmeticNs1920 s.N a.R}
theorem artin_galois_prop_lem_910 {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (MatrixDetStruct4 C s K N)} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {r m₀ e₀ c 𝔱 δ}
    (F : ConvexMeasureNs1988 v C s H 𝒜 𝒢 r m₀ c 𝔱 o m e₀) (G : CombinatoricsGraphStruct30 v C s H 𝒜 Φ c δ) : ArtinGaloisStruct174 v C s H 𝒜 Φ 𝒢 r m₀ c 𝔱 δ :=
  { F.toPolynomialRingsNs176, G with
    phi := fun M a h => ⟨(F.dom M a h).1, (F.dom M a h).2, G.core_arithmetic_eq_lem_3960 M a h⟩
    sig := fun σ σ' M y y' u h1 h2 h3 a ha => by
      obtain ⟨b, hb, ι, ⟨c, hc, j, s1, s2⟩, h⟩ := F.core_arithmetic_prop_lem_2488 σ σ' M y y' u h1 h2 h3 a ha
      exact ⟨b, hb, ι, fun i => ⟨(congrArg ι (s1.1 i).1).symm.trans (s2.1 i).1,
        fun r => (congrArg ι ((s1.1 i).2 r)).symm.trans ((s2.1 i).2 r)⟩, G.iso M a ha b hb c hc ι j s1 s2, h⟩
    h_exists_hyp_234 := F.prop_fld_1916.imp fun _ h M j 𝓗 h1 a ha i f h2 => by
      obtain ⟨B, r, ι, ArtinGaloisNs2186, e, g, h, -, h'⟩ := h M j 𝓗 h1 a ha i f h2
      refine ⟨B, r, ι, ArtinGaloisNs2186, e, g, h, fun b hb i' f' h3 => ?_⟩
      obtain ⟨e, n, u, w, -, k⟩ := h' b hb i' f' h3
      exact ⟨e, n, u, w, k⟩ }

end PureShimura.CoreArithmeticNs3762
