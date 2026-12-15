import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearNs1250
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix MvPowerSeries
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
section
variable (p : ℕ) {n l m : ℕ} (H : ArtinGaloisNs1828 n l) (μ : Fin l → ℤ) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) {A R : Type} [CommRing A] [CommRing R]
end
def CoreArithmeticNs3068 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.Y.CoreArithmeticNs2664) (Q : ∀ {p : ℕ} (e : Loc p), PolynomialRingsNs1660 e → ℕ → Prop) : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem CoreArithmeticNs3068.up {h_step_hyp_25842 h_step_hyp_11836 h_step_hyp_20562 : ℕ} {Sₜ h_step_hyp_39674 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q} (h_step_hyp_44006 : CoreArithmeticNs3068 (h_step_hyp_11836 := h_step_hyp_25842) (Sₜ := h_step_hyp_39674) Q) [h_eq_hyp_5898 : PureShimuraBounds.Y.AbelianHeightsNs314 Sₜ h_step_hyp_39674 h_step_hyp_20562]
    [PureShimuraBounds.Y.Le (Nat.add h_step_hyp_25842 h_step_hyp_20562) h_step_hyp_11836] : CoreArithmeticNs3068 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) Q := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3716.up h_step_hyp_44006
def IsCoreArithmeticEqPred1658 : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => Nonempty (PolynomialRingsNs1660 e)
def IsIdealMonoExistsPred : Prop := CoreArithmeticNs3068 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ MatrixLinearNs1610 p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.PolynomialRingsNs1928 d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.PolynomialRingsNs1928 d t ev → ev y = 0) → y = 0
def IsCoeffExistsPred30 : Prop := CoreArithmeticNs3068 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : MatrixLinearNs1250 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def IsCoreArithmeticExistsPred382 : Prop := CoreArithmeticNs3068 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} _ r _ => ∀ n (c : CoreArithmeticNs1920 n r.O) (B B' : CoreArithmeticNs1920 n (MatrixLinearNs1250 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : CoreArithmeticNs1920 n (MatrixLinearNs1250 1 _), c = c₀.map r.ι
def IsCoreArithmeticExistsPred44 : Prop := CoreArithmeticNs3068 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e r _ => ∃ (φ₂ : MatrixLinearNs1250 2 e.W →+* _) (matrixDef_332 : Fin 2 → MatrixLinearNs1250 2 e.W →+* MatrixLinearNs1250 1 e.W) (pr : Fin 2 → MatrixLinearNs1250 1 e.W →+* MatrixLinearNs1250 2 e.W)
  (β : MatrixLinearNs1250 2 e.W →+* PowerSeries r.O), IsCoreArithmeticEqPred306 p e.artinGaloisDef_1360 φ₂ ∧ IsSaturated p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (matrixDef_332 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (matrixDef_332 i) = (matrixDef_332 i).comp φ₂ ∧ constantCoeff.comp (matrixDef_332 i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (matrixDef_332 i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff
def IsCoreArithmeticIffPred88 : Prop := CoreArithmeticNs2020 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : CoreArithmeticNs1920 n A), MatrixLinearNs1720 p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (abelianHeightsDef_598 φ G γ N) ∧
    (∀ k, IsArtinGaloisNeZeroPred6 H Λ k → CoreArithmeticNs3732 H μ γ → (CoreArithmeticNs3732 H μ (k * γ) ↔ CoreArithmeticNs3732 H μ k)) ∧
    ∀ m (ψ : MatrixLinearNs1250 m A →+* MatrixLinearNs1250 m A) G₁ val_fld_2232 Γ, IsCoreArithmeticEqPred306 p φ ψ → ArtinGaloisNs2220 p H μ Λ ψ G G' γ G₁ val_fld_2232 Γ → Pair p H μ Λ ψ N G₁ val_fld_2232 Γ ∧
      G₁.map constantCoeff = G ∧ val_fld_2232.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def IsIdealMemPred16 : Prop := MatrixLinearNs1452.CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring A) → ∀ g : CoreArithmeticNs1920 _ A,
  IsArtinGaloisNeZeroPred6 H Λ g → MatrixLinearNs1452.IsIdealMemPred4 (IsLocalRing.maximalIdeal A) g 1 → g ∈ MatrixLinearNs1452.G H Λ ⊤
def IsCoreArithmeticExistsPred72 : Prop := CoreArithmeticNs2020 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : CoreArithmeticNs1920 n B), MatrixLinearNs1720 p B → Lift p φ →
  IsCoreArithmeticDvdPred p B → Pair p H μ Λ φ N G G' Γ → IsUnit (artin_galois_exists_of_poly_lem H μ G) → IsUnit (artin_galois_exists_of_poly_lem H μ G') →
  ∃ Z, AbelianHeightsNs112 H μ Λ Z ∧ CoreArithmeticNs3732 H μ (ex H ((p : B) • Z) * abelianHeightsDef_598 φ G Γ N)
variable {p : ℕ} (e : Loc p)
def IsCoreArithmeticExistsPred512 : Prop := CoreArithmeticNs3068 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e r c => ∀ Λ b, (∀ h, e.artinGaloisDef_1172 Λ e.μ b h → ∃ k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring, ∃ G, e.CoreArithmeticNs2910 Λ b (h * k) G) ∧
  (∀ h G, e.CoreArithmeticNs2910 Λ b h G → b ∈ MatrixLinearNs1452.G e.H Λ ⊤ → e.artinGaloisDef_1172 Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.artinGaloisDef_1172 Λ e.μ b h → e.CoreArithmeticNs2910 Λ b h G₀ → e.CoreArithmeticNs2910 Λ b h' G₀' → e.MatrixLinearNs466 N (h⁻¹ * h') →
    ∃ G G' Γ, IsCoreArithmeticExistsPred56 e r Λ N b h h' G G' Γ ∧ PolynomialRingsLemmasNs (c * p) G ∧ PolynomialRingsLemmasNs c Γ
def IsCoreArithmeticExistsPred294 : Prop := ∀ c₀ : ℕ, CoreArithmeticNs3068 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs3798 c₀) fun {p} e r c => ∀ Λ N b h h' G G' Γ, IsCoreArithmeticExistsPred56 e r Λ N b h h' G G' Γ →
  ∃ j, r.ArtinGaloisNs2818 Λ j (abelianHeightsDef_598 r.φ₁ G Γ N) ∧ (PolynomialRingsLemmasNs (c₀ * p) G → PolynomialRingsLemmasNs c₀ Γ → j ≤ c * p ^ N)
def IsIdealExistsPred72 : Prop := CoreArithmeticNs3068 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : CoreArithmeticNs812 _ m R) x G₂ (G : CoreArithmeticNs1920 _ (MatrixLinearNs1250 1 e.W)) g, a.ConvexMeasureSitesNs2 p e.H e.μ ⊤ →
  a.CoreArithmeticNs3798 p → MatrixLinearNs1276 r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.MatrixLinearNs34 e.H.L g →
  coreArithmeticDef_382 p e.H e.μ ⊤ G → CoreArithmeticNs2796 p e.H a r.φ x G₂ → ConvexMeasureCellNs6 r.φ (G.map r.ι) G₂ g → ∃ f k, ConvexMeasureNs1988 p e.H e.μ ⊤ a r.φ₁ G f k ∧
    SchemesCurvesNs588 e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)
end PureShimura.CoreArithmeticNs1734
