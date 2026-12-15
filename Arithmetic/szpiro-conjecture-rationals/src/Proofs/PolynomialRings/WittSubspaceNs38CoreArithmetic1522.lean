module
public import Proofs.CoreArithmetic.WittSubspaceNs38WittSubspaceEq
public import Proofs.ArtinGalois.ArtinGaloisNs2960NormProdLe
public import Proofs.PolynomialRings.ArtinGaloisNs2960MultivariateCombinatoricsGraph18
public import Proofs.PolynomialRings.ArtinGaloisNs2960MvpolyPolyAbs
public import Proofs.ArtinGalois.ArtinGaloisNs2960CoreArithmetic1888

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ArtinGaloisNs106

def coreArithmeticDef_1522 (b : ℕ) : ℕ := (3 * artinGaloisDef_618 b + 2) * (b + 1) ^ (b + 1) + 2 * artinGaloisDef_618 b + (b + 1) * b + 2 * b + 1

theorem Bounded2.mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded2 g P) (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem PolynomialRingsNs1488.mono {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h : PolynomialRingsNs1488 g q) (hg : g ≤ g') :
    PolynomialRingsNs1488 g' q :=
  ⟨h.1.trans hg, fun k => (h.2 k).mono hg⟩

theorem PolynomialRingsNs1628.mono {γ Φ B : Type} {s : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ B} {g g' : ℕ} (h : PolynomialRingsNs1628 g 𝓜) (hg : g ≤ g') :
    PolynomialRingsNs1628 g' 𝓜 :=
  ⟨h.1.mono hg, h.2.1.mono hg, fun f => (h.2.2.1 f).mono hg, fun f => (h.2.2.2.1 f).mono hg,
    fun β => (h.2.2.2.2 β).mono hg⟩

theorem polynomial_rings_le_lem_1370 (Φ B : Type) [Fintype Φ] [Fintype B] {s b N : ℕ} (hs : s ≤ b) (hΦ : Fintype.card Φ ≤ N)
    (hB : Fintype.card B ≤ N) : Fintype.card (ConvexMeasureStruct Φ B s b) ≤ (3 * N + 2) * (b + 1) ^ (b + 1) := by
  have hp : (b + 1) ^ (s + 1) ≤ (b + 1) ^ (b + 1) := Nat.pow_le_pow_right b.succ_pos (Nat.succ_le_succ hs)
  have hc : Fintype.card (ConvexMeasureStruct Φ B s b) = (2 + Fintype.card Φ * 2 + Fintype.card B) * (b + 1) ^ (s + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option]
    ring
  rw [hc]
  exact Nat.mul_le_mul (by omega) hp

theorem abelian_heights_eq_lem_878 : IsWittSubspaceEqPred562 coreArithmeticDef_1522 := by
  intro ackermannBound monoAbsDef hV d G h_step_hyp_642 s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs artin_galois_eq_lem_3870 hdb hX polynomial_rings_eq_of_mvpoly_poly_lem_560 matrix_eq_zero_lem_168 hat ht hw hsum
  obtain ⟨𝒢, -, supp_coeff_le_of_mvpoly_poly_lem_80, cover⟩ := polynomial_rings_eq_lem_5884 (LinearRecurrenceStruct22 d s S) S s b
  obtain ⟨𝓖, h_step_hyp_56654, c, mvpoly_poly_submodule_exists_lem_6, hc⟩ := cover X 𝓜 polynomial_rings_eq_of_mvpoly_poly_lem_560
  have finrank_le_lem_260 : s ≤ b := artin_galois_eq_lem_3870.trans hdb
  have hΦ : Fintype.card (LinearRecurrenceStruct22 d s S) ≤ artinGaloisDef_618 b := card_le_lem_394 hdb finrank_le_lem_260 S
  have hB : Fintype.card S ≤ artinGaloisDef_618 b :=
    (Fintype.card_le_of_injective (fun β' : S => (artinGaloisDef_1288 β' 0 : LinearRecurrenceStruct22 d s S))
      fun _ _ h => by simpa [artinGaloisDef_1288] using h).trans hΦ
  have hγ := polynomial_rings_le_lem_1370 (LinearRecurrenceStruct22 d s S) S finrank_le_lem_260 hΦ hB
  have h₁ : (s + 1) * b ≤ (b + 1) * b := Nat.mul_le_mul_right b (Nat.succ_le_succ finrank_le_lem_260)
  have h₂ : (b + 1) * b = b ^ 2 + b := by ring
  have h₃ : (3 * artinGaloisDef_618 b + 2) * (b + 1) ^ (b + 1) + 2 * artinGaloisDef_618 b + (b + 1) * b + 2 * b + 1 = coreArithmeticDef_1522 b := rfl
  generalize (3 * artinGaloisDef_618 b + 2) * (b + 1) ^ (b + 1) = A at hγ h₃
  have h₄ : (s + 1) * b + 1 ≤ coreArithmeticDef_1522 b := by linarith [Nat.zero_le A, Nat.zero_le (artinGaloisDef_618 b)]
  have h₅ : b ^ 2 + 1 ≤ coreArithmeticDef_1522 b := by linarith [Nat.zero_le A, Nat.zero_le (artinGaloisDef_618 b)]
  have h_le_hyp_8720 := hV _ _ _ s 𝓖 b (coreArithmeticDef_1522 b) m hs (hs.trans_le finrank_le_lem_260) (by linarith [Nat.zero_le ((b + 1) * b)])
    ((supp_coeff_le_of_mvpoly_poly_lem_80 𝓖 h_step_hyp_56654).mono h₄)
  have hN : 2 * (monoAbsDef (coreArithmeticDef_1522 b) m + monoAbsDef (coreArithmeticDef_1522 b) m * b ^ 2) ≤ 2 * wittSubspaceDef_570 coreArithmeticDef_1522 monoAbsDef b m :=
    Nat.mul_le_mul_left 2 <|
      calc monoAbsDef (coreArithmeticDef_1522 b) m + monoAbsDef (coreArithmeticDef_1522 b) m * b ^ 2 = monoAbsDef (coreArithmeticDef_1522 b) m * (b ^ 2 + 1) := by ring
        _ ≤ (monoAbsDef (coreArithmeticDef_1522 b) m + 1) * coreArithmeticDef_1522 b := Nat.mul_le_mul (Nat.le_succ _) h₅
  obtain ⟨H, H0, CoreArithmeticNs1650, MatrixLinearNs2648⟩ := ArtinGaloisNs1582.artin_galois_prop_of_galois_log_lem polynomial_rings_eq_lem_4692 mvpoly_poly_submodule_exists_lem_6 hc hX h_le_hyp_8720 hN matrix_eq_zero_lem_168 hat ht hw hsum
  exact ⟨H, H0, ⟨CoreArithmeticNs1650.1.trans (h_step_hyp_642 b), CoreArithmeticNs1650.2⟩, MatrixLinearNs2648⟩

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38
