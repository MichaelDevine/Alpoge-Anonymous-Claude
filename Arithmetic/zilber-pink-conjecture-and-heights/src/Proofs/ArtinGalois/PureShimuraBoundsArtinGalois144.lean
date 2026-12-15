import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.ArtinGalois.FArtinGalois1410

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura PureShimura.PolynomialRingsNs280 Matrix

def artinGaloisDef_144 : ℕ → ℕ := ack 13
structure ArtinGaloisStruct594 (F : ℕ → ℕ) : Prop extends PolynomialRingsNs712 F where
  linear_recurrence_eq_lem_96 : ∀ R, artinGaloisDef_144 R ≤ F R
def ArtinGaloisNs452 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) : Prop := ∃ h : IsMatrixLinearExistsPred516 artinGaloisDef_144, C = h.choose.C D
theorem ArtinGaloisNs452.matrix_linear_ne_zero_lem_22 {D D' : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {C' : D'.LinearRecurrenceNs6} (h : ArtinGaloisNs452 C) (h' : ArtinGaloisNs452 C') : ∃ S, ExplicitInequalities artinGaloisDef_144 S ∧ S.C D = C ∧ S.C D' = C' :=
  let ⟨m, e⟩ := h; let ⟨_, e'⟩ := h'; ⟨_, m.choose_spec, e.symm, e'.symm⟩
theorem artin_galois_exists_lem_848 (h : IsMatrixLinearExistsPred516 artinGaloisDef_144) : ∃ S, ExplicitInequalities artinGaloisDef_144 S ∧ ∀ D, ArtinGaloisNs452 (S.C D) := ⟨_, h.choose_spec, fun _ => ⟨h, rfl⟩⟩
def IsArtinGaloisLePred172 (P : ℕ → Prop) : ℕ∞ := ⨅ (R : ℕ) (_ : P R), (R : ℕ∞)
theorem artin_galois_le_lem_1142 {P : ℕ → Prop} {R : ℕ} (h : P R) : IsArtinGaloisLePred172 P ≤ R := iInf₂_le R h
theorem artin_galois_le_lem_2996 {P : ℕ → Prop} (m : ∀ a b, a ≤ b → P a → P b) {R : ℕ} (h : IsArtinGaloisLePred172 P ≤ R) : P R := by
  by_contra n
  have : ((R + 1 : ℕ) : ℕ∞) ≤ IsArtinGaloisLePred172 P := le_iInf₂ fun a p => Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun l => n (m _ _ l p)))
  exact absurd (Nat.cast_le.1 (this.trans h)) (Nat.not_succ_le_self R)

variable (F : ℕ → ℕ)
def IsSubmodulePropPred4 (P : ∀ D : PolynomialRingsNs280, D.LinearRecurrenceNs6 → ℕ → ℕ → Prop) : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M R, ArtinGaloisNs818 D R → ArtinGaloisNs452 C → ConvexMeasureSitesNs M R → P D C M R
def IsPolynomialRingsExistsPred314 : Prop := IsSubmodulePropPred4 fun D C M R => PureShimuraBounds.F.ArtinGaloisNs2300 D M (C.θ M) (F R) (deriv_dvd_lem D.n (F R))
def IsArtinGaloisExistsPred76 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, PureShimuraBounds.F.ArtinGaloisNs2300 D M (C.θ M) b (deriv_dvd_lem D.n b)
def IsPolynomialRingsExistsPred442 : Prop := IsSubmodulePropPred4 fun _ C _ R => PolynomialRingsNs2324 C (F R) ∧ PolynomialRingsNs1464 C (F R) ∧ MatrixLinearNs514 C (F R)
def IsArtinGaloisExistsPred512 : Prop := IsSubmodulePropPred4 fun D C M R => PureShimuraBounds.F.IsArtinGaloisExistsPred138 D M (C.θ M) (F R)
def IsArtinGaloisEqPred180 : Prop := ∀ F, ArtinGaloisStruct594 F → IsPolynomialRingsExistsPred442 F → IsArtinGaloisExistsPred512 (IsCombinatoricsGraphLePred60 F)
def IsArtinGaloisExistsPred554 : Prop := IsSubmodulePropPred4 fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ArtinGaloisNs80 D.L D.y₀ θ' M (F R) ζ' ∧ PureShimuraBounds.F.CombinatoricsGraphNs618 D (C.θ M) θ' ζ' a
def IsArtinGaloisExistsPred218 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, (∀ Γ s c, (WittSubspaceNs16 L J Γ s → WittSubspaceNs16 L J' Γ s) ∧
  (OptimalBound L J' Γ c → OptimalBound L J Γ c)) ∧ ∀ M R r (θ' : Fin r → MatrixLinearNs718 L J' → ℂ) ζ c k, ArtinGaloisNs80 L J' θ' M R ζ → ConvexMeasureNs48 L J' θ' M ζ c k →
    ∃ θ : Fin r → MatrixLinearNs718 L J → ℂ, ArtinGaloisNs80 L J θ M R ζ ∧ ConvexMeasureNs48 L J θ M ζ c k
structure ArtinGaloisStruct214 : Prop where
  matrixLinearDef_1292 : ArtinGaloisStruct594 F ∧ ∀ R, ContainsSpecialLinear R → F R ≤ ack 18 R
  finrankDef_12 : IsMatrixLinearExistsPred516 artinGaloisDef_144
  sumDef_200 : IsPolynomialRingsExistsPred146 F
  matrix_linear_eq_lem_14106 : IsPolynomialRingsExistsPred314 F
  artinGaloisDef_132 : IsArtinGaloisExistsPred512 F
def IsArtinGaloisEqPred972 : Prop := PureShimuraBounds.F.IsArtinGaloisLtPred6 → PureShimuraBounds.F.IsMvpolyPolyTotDegExistsPred28 → IsArtinGaloisExistsPred218 → ∀ F, ArtinGaloisStruct214 F → IsArtinGaloisExistsPred554 F → PolynomialRingsNs966 ∧ IsArtinGaloisExistsPred90
def IsArtinGaloisExistsPred402 : Prop := PureShimuraBounds.F.IsArtinGaloisLtPred6 → PureShimuraBounds.F.IsMvpolyPolyTotDegExistsPred28 → PureShimuraBounds.F.IsArtinGaloisExistsPred512 → PureShimuraBounds.F.IsArtinGaloisExistsPred554 → (∃ S, PureShimura.IsArtinGaloisEqPred1432 S) → IsArtinGaloisExistsPred76 → ExplicitConstantsForm

end PureShimuraBounds
