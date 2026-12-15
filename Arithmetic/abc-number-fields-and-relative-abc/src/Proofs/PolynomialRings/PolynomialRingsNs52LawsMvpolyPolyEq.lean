import Proofs.PolynomialRings.OneLead

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.One

def IsMvpolyPolyEqZeroPred32 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded2 g h → aeval y h = 0 → aeval w h = 0

abbrev ConvexMeasureStruct (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def artinGaloisDef_450 {ι S : Type} {s s' r' : ℕ} (z : WittSubspaceNs788 ι s s' r' S) : ConvexMeasureStruct ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def mvpolyPolyDef_210 (ι : Type) (s s' r' : ℕ) : WittSubspaceNs788 ι s s' r' (MvPolynomial (ConvexMeasureStruct ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def polynomialRingsDef_552 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def polynomialRingsDef_1238 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def polynomialRingsDef_74 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def polynomialRingsDef_462 (N g W D l' : ℕ) : ℕ := 4 * (polynomialRingsDef_1238 N W D l' + polynomialRingsDef_74 N g + N * N + 4)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)

def PolynomialRingsNs906 : Prop := CombinatoricsGraphNs518 →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSize e w (q f)) → Bounded2 g P →
      Bounded2 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSize (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def PolynomialRingsNs1898 : Prop := CombinatoricsGraphNs518 →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  IsMvpolyPolyEqZeroPred32 (2 * (g + 1) * (card Ψ * e + 1)) y w → IsMvpolyPolyEqZeroPred32 g (Sum.elim y q) (Sum.elim w q')

def MatrixLinearNs724 : Prop := CombinatoricsGraphNs518 → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, Bounded2 g (M i j)) →
  (∀ i, Bounded2 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      QuotOfSize ((card ι + 1) * (g + card ι + 1)) w (y j)

def CoreArithmeticNs2590 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : ComplexAnalyticNs64 σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.wittSubspaceDef_14 (z.map f) i = f (κ.wittSubspaceDef_14 z i)) ∧ κ.ArtinGaloisStruct12 (z.map f) = f (κ.ArtinGaloisStruct12 z) ∧
    (∀ i, κ.wittSubspaceDef_20 (z.map f) i = Prod.map f (Prod.map f id) (κ.wittSubspaceDef_20 z i)) ∧
    κ.wittSubspaceDef_534 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.wittSubspaceDef_534 z D W l')

def PolynomialRingsLawsNs : Prop := CombinatoricsGraphNs518 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : ComplexAnalyticNs64 σ s s' r), s' ≤ card σ → κ.IsLinearRecurrenceEqZeroPred W →
  let z := mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r'
  let b := polynomialRingsDef_1238 (card σ + r) W D l'
  (∀ i, Bounded2 b (κ.wittSubspaceDef_14 z i)) ∧ Bounded2 b (κ.ArtinGaloisStruct12 z) ∧
    (∀ i, Bounded2 b (κ.wittSubspaceDef_20 z i).1 ∧ Bounded2 b (κ.wittSubspaceDef_20 z i).2.1) ∧
    Bounded2 b (κ.wittSubspaceDef_534 z D W l').1 ∧ Bounded2 b (κ.wittSubspaceDef_534 z D W l').2.1

def CombinatoricsGraphNs156 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : ComplexAnalyticNs64 σ s s' r | κ.IsLinearRecurrenceEqZeroPred W}.Finite ∧
    Set.ncard {κ : ComplexAnalyticNs64 σ s s' r | κ.IsLinearRecurrenceEqZeroPred W} ≤ polynomialRingsDef_552 (card σ + r) s' W

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

def polynomialRingsDef_1138 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (polynomialRingsDef_552 N s' W + 1)

def polynomialRingsDef_146 (N g W D l' : ℕ) : ℕ :=
  100 * (polynomialRingsDef_1238 N W D l' + polynomialRingsDef_74 N g + 3) * (N + 1) ^ 2 * (polynomialRingsDef_74 N g + g + 2)

def IsMvpolyPolyPropPred144 {σ : Type} {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

end

end

section

namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open Arithmetic2.V.WittSubspaceNs66 Arithmetic2.One

def coreArithmeticDef_1274 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def CoreArithmeticNs3886 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + polynomialRingsDef_1138 N s' W ≤ coreArithmeticDef_1274 a g ∧ polynomialRingsDef_146 N g W D l' ≤ coreArithmeticDef_1274 a g ∧
    2 * (polynomialRingsDef_462 N g W D l' + 1) * (polynomialRingsDef_1138 N s' W * polynomialRingsDef_146 N g W D l' + 1) ≤ coreArithmeticDef_1274 a g ∧
    polynomialRingsDef_552 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ coreArithmeticDef_1274 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        coreArithmeticDef_1274 a g ∧
    coreArithmeticDef_1274 a g ≤ coreArithmeticDef_1626 a g

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.One
open Fintype (card)

namespace PolynomialRingsLawsNs

section Laws
variable {ι : Type} (hB : CombinatoricsGraphNs518)
include hB

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem mvpoly_poly_inj_le_lem_8 (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem mvpoly_poly_prop_lem_78 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Bounded2 g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem mvpoly_poly_eq_lem_34 (g : ℕ) : Bounded2 g (1 : MvPolynomial ι ℤ) := by
  simpa using mvpoly_poly_prop_lem_78 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1092 {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, Bounded2 g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : Bounded2 (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : CombinatoricsGraphNs518)
include hB

theorem polynomial_rings_prop_lem_2030 (κ : ComplexAnalyticNs64 σ s s' r) (hL : κ.IsLinearRecurrenceEqZeroPred W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    Bounded2 (W + 2) (κ.forms (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, Bounded2 1 (Fin.append ((mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact mvpoly_poly_inj_le_lem_8 hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact mvpoly_poly_eq_lem_34 hB 1
      · exact mvpoly_poly_le_lem_90 hB 1
  have he : ∀ l, Bounded2 W ((κ.e l : ℤ) : MvPolynomial (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    mvpoly_poly_prop_lem_78 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [ComplexAnalyticNs64.forms]
  split_ifs
  · rw [sub_eq_add_neg]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_1126 hB (polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (he _) (hcol _))
        (mvpoly_poly_tot_deg_eq_lem_20 hB (polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (he _) (hcol _)))
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (hcol l) (by omega)

theorem polynomial_rings_prop_lem_510 (κ : ComplexAnalyticNs64 σ s s' r) (hL : κ.IsLinearRecurrenceEqZeroPred W) :
    (∀ i, Bounded2 ((s + r) * (W + 2 + (s + r))) (κ.wittSubspaceDef_14 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, Bounded2 ((s + r) * (W + 2 + (s + r)))
        (mvpolyPolyMvpolyDef (κ.forms (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => polynomial_rings_prop_of_mvpoly_poly_lem_1092 hB _ (polynomial_rings_prop_lem_2030 hB κ hL) _ i,
    fun i _ => polynomial_rings_prop_of_mvpoly_poly_lem_1092 hB _ (polynomial_rings_prop_lem_2030 hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem polynomial_rings_prop_lem_278 (κ : ComplexAnalyticNs64 σ s s' r) :
    Bounded2 (s' * (1 + s')) (κ.ArtinGaloisStruct12 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        mvpoly_poly_inj_le_lem_8 hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem matrix_eq_lem_2572 (κ : ComplexAnalyticNs64 σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    Bounded2 ((s' + 1) * (1 + (s' + 1))) (lead
        (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') ℤ) ((mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r').A l')
        ((mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
            (Fin.last _)) := by
  refine polynomial_rings_prop_of_mvpoly_poly_lem_1092 hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact mvpoly_poly_inj_le_lem_8 hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact mvpoly_poly_inj_le_lem_8 hB _

theorem core_arithmetic_le_lem_104 [Fintype σ] (κ : ComplexAnalyticNs64 σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.IsLinearRecurrenceEqZeroPred W) :
    let z := mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r'
    let b := polynomialRingsDef_1238 (s + r) W D l'
    (∀ i, Bounded2 b (κ.wittSubspaceDef_14 z i)) ∧ Bounded2 b (κ.ArtinGaloisStruct12 z) ∧
      (∀ i, Bounded2 b (κ.wittSubspaceDef_20 z i).1 ∧ Bounded2 b (κ.wittSubspaceDef_20 z i).2.1) ∧
      Bounded2 b (κ.wittSubspaceDef_534 z D W l').1 ∧ Bounded2 b (κ.wittSubspaceDef_534 z D W l').2.1 := by
  intro z b
  set N := s + r with h_step_hyp_57466
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have h_step_hyp_30400 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have h_eq_hyp_6764 : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have h_eq_hyp_1620 : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) h_eq_hyp_1620
  obtain ⟨h_step_hyp_48218, artin_galois_exists_of_submodule_matrix_lem⟩ := polynomial_rings_prop_lem_510 (r' := r') hB κ hL
  have matrix_linear_le_lem_796 : Bounded2 b (1 : MvPolynomial (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') ℤ) := mvpoly_poly_eq_lem_34 hB b
  have hx : ∀ l, Bounded2 b (z.x l) := fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 hB (mvpoly_poly_inj_le_lem_8 hB _) h1
  refine ⟨fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 hB (h_step_hyp_48218 i) hP, witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_lem_278 hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨matrix_linear_le_lem_796, matrix_linear_le_lem_796⟩
    · exact ⟨hx l, matrix_linear_le_lem_796⟩
    · exact ⟨matrix_linear_le_lem_796, hx l⟩
    · exact ⟨mvpoly_poly_le_lem_90 hB b, matrix_linear_le_lem_796⟩
    · refine ⟨?_, witt_subspace_prop_of_mvpoly_poly_lem_190 hB (h_step_hyp_48218 _) hP⟩
      dsimp only [ComplexAnalyticNs64.wittSubspaceDef_20]
      split_ifs
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (artin_galois_exists_of_submodule_matrix_lem _ _) hP
      · exact mvpoly_poly_le_lem_90 hB b
    · refine ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (g := W) ?_ (matrix_eq_lem_2572 hB κ a l)) h_step_hyp_30400,
        witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_lem_278 hB κ) hbase⟩
      split_ifs
      · exact mvpoly_poly_prop_lem_78 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact mvpoly_poly_eq_lem_34 hB W
    · refine ⟨?_, witt_subspace_prop_of_mvpoly_poly_lem_190 hB (h_step_hyp_48218 _) hP⟩
      dsimp only [ComplexAnalyticNs64.wittSubspaceDef_20]
      split_ifs
      · exact mvpoly_poly_le_lem_90 hB b
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (artin_galois_exists_of_submodule_matrix_lem _ _) hP
    · exact ⟨matrix_linear_le_lem_796, matrix_linear_le_lem_796⟩
    · refine ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hB (h_step_hyp_48218 _) hP,
          witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (g := N) ?_ (h_step_hyp_48218 _)) h_eq_hyp_6764⟩
      split_ifs
      · have h := mvpoly_poly_prop_lem_78 hB (ι := ConvexMeasureStruct (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact mvpoly_poly_eq_lem_34 hB N
  · have mvpoly_poly_tot_deg_le_lem_206 := ((hB (ConvexMeasureStruct (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => mvpoly_poly_inj_le_lem_8 hB _).2
    rw [Finset.card_univ, hN] at mvpoly_poly_tot_deg_le_lem_206
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_of_mvpoly_poly_lem_300 hB (polynomial_rings_prop_of_mvpoly_poly_lem_318 hB mvpoly_poly_tot_deg_le_lem_206 D)
        (polynomial_rings_prop_of_mvpoly_poly_lem_318 hB (h_step_hyp_48218 _) l')) h_eq_hyp_1620
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (polynomial_rings_prop_of_mvpoly_poly_lem_318 hB (h_step_hyp_48218 _) l') hden

end PolynomialRingsLawsNs

theorem polynomial_rings_eq_lem_6874 : PolynomialRingsLawsNs := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact PolynomialRingsLawsNs.core_arithmetic_le_lem_104 hB κ D l' (by omega) hN hL

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V.EffectiveForm Matrix
open Fintype (card)

namespace MatrixLinearNs724

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem matrix_det_eq_of_mvpoly_poly_lem_32 (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_512 {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, Bounded2 g (M i k)) (hb : ∀ i, Bounded2 g (b i)) (i k : ι) :
    Bounded2 g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem det_card_prop_of_mvpoly_poly_lem_8 (hL : CombinatoricsGraphNs518) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, Bounded2 g (M i k)) :
    Bounded2 ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem det_ne_zero_of_fin_place_matrix_lem (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, core_arithmetic_eq_lem_15176, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact core_arithmetic_eq_lem_15176 (hA v hAv)

theorem det_eq_of_matrix_lem_254 (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end MatrixLinearNs724

open MatrixLinearNs724 in
theorem MatrixLinearNs66 : MatrixLinearNs724 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, det_card_prop_of_mvpoly_poly_lem_8 hL _ (polynomial_rings_prop_of_mvpoly_poly_lem_512 M b j hM hb),
      det_card_prop_of_mvpoly_poly_lem_8 hL M hM, ?_, ?_⟩
  · rw [matrix_det_eq_of_mvpoly_poly_lem_32]
    exact det_ne_zero_of_fin_place_matrix_lem A hA
  · rw [matrix_det_eq_of_mvpoly_poly_lem_32, matrix_det_eq_of_mvpoly_poly_lem_32, Matrix.map_updateCol]
    exact det_eq_of_matrix_lem_254 A _ y hA (by rw [hmul]; ext i; exact hy i) j

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

end

end
