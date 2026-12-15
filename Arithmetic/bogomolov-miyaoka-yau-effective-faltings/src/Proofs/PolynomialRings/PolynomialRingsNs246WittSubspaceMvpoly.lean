module
public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

namespace PolynomialRingsNs1552

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {ν : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial ν ℤ)} (h : g ≤ g')
    (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

theorem polynomial_rings_le_lem_666 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold coreArithmeticDef_1626
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem tensor_liouville_le_lem_8 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) {K : ℕ} (hK : K ≤ 2 * a * a + 1) (y : ℕ) : K * y ≤ G y := by
  refine le_trans ?_ (hG.2 y)
  unfold coreArithmeticDef_1626
  have hX : a + 2 ≤ a + y + 2 := by omega
  have hK' : K ≤ (a + y + 2) * (a + y + 2) * (a + y + 2) := by nlinarith
  calc K * y ≤ ((a + y + 2) * (a + y + 2) * (a + y + 2)) * (a + y + 2) := Nat.mul_le_mul hK' (by omega)
    _ = (a + y + 2) ^ 4 := by ring
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) ((by norm_num : 4 ≤ 100).trans
      (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem polynomial_rings_le_lem_1358 {a m r s : ℕ} (hs : s ≤ m) (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    m * r + m * ((m + r) ^ s * (m + r)) + 1 ≤ 2 * a * a + 1 := by
  have h1 : m + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have h2 : (m + r) ^ s * (m + r) ≤ a :=
    calc (m + r) ^ s * (m + r) = (m + r) ^ (s + 1) := (pow_succ _ _).symm
      _ ≤ (m + r + 1) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a := ha
  have h3 : m * r ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
  have h4 : m * ((m + r) ^ s * (m + r)) ≤ a * a := Nat.mul_le_mul (by omega) h2
  nlinarith

theorem polynomial_rings_prop_of_mvpoly_poly_lem_596 (witt_subspace_prop_of_mvpoly_poly_lem_138 : MvpolyPolyStruct260) {γ ι : Type} {s b B : ℕ} (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) (hW : W.Monic) (h_step_hyp_44912 : PolynomialRingsNs1488 b W)
    (hD : PolynomialRingsNs1488 b D) (hP : PolynomialRingsNs1488 b P) (hB : (b + 2) ^ 4 ≤ B)
    (Q : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'], (γ → S) → (ι → S) → (Fin s → S') → S' → Prop)
    (hQ : ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S) (u : ι → S) (t : Fin s → S')
      (ϑ : S'), Q S S' c u t ϑ ↔ (mvpolyPolyDef_1352 (algebraMap S S' ∘ c) t ϑ W = 0 →
        mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 → mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0)) :
    MvpolyPolyStruct230 (fun S _ _ c u => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), Q S S' c u t ϑ) B := by
  obtain ⟨κ, hκ, Y, hY, hiff⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 γ ι s b W D P hW h_step_hyp_44912 hD hP
  let f : γ ⊕ ι → γ ⊕ ι ⊕ Empty := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  refine ⟨Empty, κ, inferInstance, hκ, fun i => rename f (Y i), by simp,
    fun i => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hB (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hY i) f), ?_⟩
  intro S _ _ c u
  have hcomp : ∀ w : Empty → S, Sum.elim c (Sum.elim u w) ∘ f = Sum.elim c u := by
    intro w
    funext x
    rcases x with x | x <;> rfl
  constructor
  · intro h
    refine ⟨Empty.elim, fun i => ?_⟩
    rw [aeval_rename, hcomp]
    exact (hiff S c u).1 (fun S' _ _ t ϑ => (hQ S S' c u t ϑ).1 (h S' t ϑ)) i
  · rintro ⟨w, hw⟩ S' _ _ t ϑ
    refine (hQ S S' c u t ϑ).2 ?_
    refine (hiff S c u).2 (fun i => ?_) S' t ϑ
    have := hw i
    rwa [aeval_rename, hcomp] at this

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (n : ℕ)

def IsPolynomialRingsPropPred66 (b : Fin (card σ)) (i : Fin r) (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
    (u : PolynomialRingsStruct292 γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.Regular2 c' t ϑ → ∑ l, aeval (𝒮.artinGaloisDef_50 c' t ϑ) (pderiv l (ρ i)) *
    (𝒮.artinGaloisDef_50 c' t ϑ l * 𝒮.polynomialRingsDef_630 c' t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) 0) l) = 0

def IntegralAt (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (S : Type) [Field S] (S' : Type) [Field S']
    [Algebra S S'] (c : γ → S) (u : PolynomialRingsStruct292 γ σ s r n → S) (t : Fin s → S') (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  𝒮.Regular2 c' t ϑ → ∀ y, 𝒮.mvpolyPolyMvpolyDef c' t ϑ I ≠ 0 →
    let v := 𝒮.polynomialRingsDef_630 c' t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) y)
    (∀ j, v (I j) = 0) → v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.mvpolyPolyMvpolyDef c' t ϑ I' / 𝒮.mvpolyPolyMvpolyDef c' t ϑ I) (IsMvpolyPolySumLePred u b I l k) * v l ^ (k : ℕ) = 0

def ArtinGaloisNs1844 : (Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r)) →
    ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (PolynomialRingsStruct292 γ σ s r n → S) → Prop :=
  fun j S _ _ c u => match j with
    | .inl (b, i) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), IsPolynomialRingsPropPred66 𝒮 ρ n b i S S' c u t ϑ
    | .inr (b, I, l) => ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        IntegralAt 𝒮 n b I l S S' c u t ϑ

theorem polynomial_rings_iff_lem_540 (S : Type) [Field S] [CharZero S] (c : γ → S) (u : PolynomialRingsStruct292 γ σ s r n → S) :
    (∀ j, ArtinGaloisNs1844 𝒮 ρ n j S c u) ↔ IsMvpolyPolyPropPred2 𝒮 ρ c n (mvpolyPolyDef_590 u) (IsMvpolyPolySumLePred u) := by
  constructor
  · intro h S' _ _ t ϑ hreg b
    exact ⟨fun i => h (.inl (b, i)) S' t ϑ hreg, fun I y hm core_arithmetic_eq_lem_15176 l => h (.inr (b, I, l)) S' t ϑ hreg y hm core_arithmetic_eq_lem_15176⟩
  · rintro h (⟨b, i⟩ | ⟨b, I, l⟩)
    · intro S' _ _ t ϑ hreg
      exact (h S' t ϑ hreg b).1 i
    · intro S' _ _ t ϑ hreg y hm _ core_arithmetic_eq_lem_15176
      exact (h S' t ϑ hreg b).2 I y hm core_arithmetic_eq_lem_15176 l

end PolynomialRingsNs1552

open PolynomialRingsNs1552 in
theorem polynomial_rings_eq_lem_3484 : IsPolynomialRingsEqPred1496 := by
  intro h_eq_hyp_9320 witt_subspace_prop_of_mvpoly_poly_lem_138 htan hint a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hmono, h_integral_hyp_50, hconj⟩ := h_eq_hyp_9320
  have hW : PolynomialRingsNs1488 (G g) 𝒮.W :=
    witt_subspace_prop_of_mvpoly_poly_lem_18 ((Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) _).trans (polynomial_rings_le_lem_666 hG g)))
      hsize.2.1
  have hB : (G g + 2) ^ 4 ≤ G^[2] g := polynomial_rings_le_lem_666 hG (G g)
  have h_step_hyp_22144 : ∀ j, MvpolyPolyStruct230 (ArtinGaloisNs1844 𝒮 ρ n j) (G^[2] g) := by
    rintro (⟨b, i⟩ | ⟨b, I, l⟩)
    · obtain ⟨D, P, hD, hP, hiff⟩ := htan a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b i
      exact polynomial_rings_prop_of_mvpoly_poly_lem_596 witt_subspace_prop_of_mvpoly_poly_lem_138 𝒮.W D P 𝒮.monic hW hD hP hB (IsPolynomialRingsPropPred66 𝒮 ρ n b i)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
    · obtain ⟨D, P, hD, hP, hiff⟩ := hint a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize b I l
      exact polynomial_rings_prop_of_mvpoly_poly_lem_596 witt_subspace_prop_of_mvpoly_poly_lem_138 𝒮.W D P 𝒮.monic hW hD hP hB (IntegralAt 𝒮 n b I l)
        (fun S _ S' _ _ c u t ϑ => hiff S S' c u t ϑ)
  have hK : card ((Fin (card σ) × Fin r) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r))) + 1 ≤
      2 * a * a + 1 := by
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using polynomial_rings_le_lem_1358 hs ha
  exact h_integral_hyp_50 _ _ _ _ _ (polynomial_rings_iff_lem_540 𝒮 ρ n) (hmono _ _ _ _ _ (tensor_liouville_le_lem_8 hG hK (G^[2] g)) (hconj _ _ _ _ _ h_step_hyp_22144))

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
