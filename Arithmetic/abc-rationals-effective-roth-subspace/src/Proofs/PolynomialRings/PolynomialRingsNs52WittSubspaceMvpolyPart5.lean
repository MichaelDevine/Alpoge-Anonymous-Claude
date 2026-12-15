import Proofs.PolynomialRings.PolynomialRingsNs52MatrixStruct22Part2
import Proofs.PolynomialRings.PolynomialRingsNs52LawsWittSubspaceMvpolyPart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.AbelianHeightsNs338
open Fintype (card)

namespace PolynomialRingsNs184

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (hB : CombinatoricsGraphNs518) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem mvpoly_poly_inj_le_lem_8 (hB : CombinatoricsGraphNs518) {τ : Type} (i : τ) :
    Bounded2 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem mvpoly_poly_eq_lem_34 (hB : CombinatoricsGraphNs518) {τ : Type} (g : ℕ) :
    Bounded2 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem mvpoly_poly_le_lem_90 (hB : CombinatoricsGraphNs518) {τ : Type} (g : ℕ) :
    Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem polynomial_rings_eq_lem_1812 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : WittSubspaceNs788 ι s s' r' S)
    (k : ConvexMeasureStruct ι s s' r') : artinGaloisDef_450 (z.map f) k = f (artinGaloisDef_450 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem polynomial_rings_prop_lem_1510 {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : WittSubspaceNs788 ι s s' r' S) :
    (mvpolyPolyDef_210 ι s s' r').map (aeval (R := ℤ) (artinGaloisDef_450 z)).toRingHom = z := by
  cases z
  simp [WittSubspaceNs788.map, mvpolyPolyDef_210, artinGaloisDef_450]

private theorem polynomial_rings_eq_lem_5616 (hN : CoreArithmeticNs2590) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : ComplexAnalyticNs64 σ s s' r) {R : Type} [CommRing R] (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.wittSubspaceDef_14 z i = aeval (artinGaloisDef_450 z) (κ.wittSubspaceDef_14 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.ArtinGaloisStruct12 z = aeval (artinGaloisDef_450 z) (κ.ArtinGaloisStruct12 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.wittSubspaceDef_20 z i = Prod.map (aeval (artinGaloisDef_450 z)) (Prod.map (aeval (artinGaloisDef_450 z)) id)
        (κ.wittSubspaceDef_20 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.wittSubspaceDef_534 z D W l' = Prod.map (aeval (artinGaloisDef_450 z)) (Prod.map (aeval (artinGaloisDef_450 z)) id)
        (κ.wittSubspaceDef_534 (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (artinGaloisDef_450 z)).toRingHom
      (mvpolyPolyDef_210 (σ ⊕ Fin r) s s' r')
  rw [polynomial_rings_prop_lem_1510] at h
  exact h

open scoped Classical in
def mvpolyPolyDef_834 {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : WittSubspaceNs788 ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : ConvexMeasureStruct ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, artinGaloisDef_450 name k = some (nm p) then X (.inr h.choose) else 0

private theorem polynomial_rings_prop_lem_1470 (hB : CombinatoricsGraphNs518) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : WittSubspaceNs788 ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : ConvexMeasureStruct ι s s' r') :
    Bounded2 1 (mvpolyPolyDef_834 (γ := γ) name nm k) := by
  unfold mvpolyPolyDef_834
  split_ifs
  exacts [mvpoly_poly_inj_le_lem_8 hB _, mvpoly_poly_le_lem_90 hB 1]

private theorem polynomial_rings_eq_lem_1082 {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : WittSubspaceNs788 ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (h_step_hyp_49634 : ∀ k φ, artinGaloisDef_450 name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : ConvexMeasureStruct ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (mvpolyPolyDef_834 name nm k) = artinGaloisDef_450 (name.map fun o => o.elim 0 u) k := by
  rw [polynomial_rings_eq_lem_1812]
  unfold mvpolyPolyDef_834
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : artinGaloisDef_450 name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := h_step_hyp_49634 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {PolynomialRingsNs1906 γ Ξ S : Type} [CommRing S]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {R : Type} [CommRing R] (θ : PolynomialRingsNs1906 → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : PolynomialRingsNs1906 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial PolynomialRingsNs1906 ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : CombinatoricsGraphNs518) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : PolynomialRingsNs1906 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S} (h_step_hyp_38046 : IsMvpolyPolyEqZeroPred32 G y w)
    {mvpolyPolyMvpolyDef_202 : PolynomialRingsNs1906 → ℚ}
    {primeSpectrumIdealPrimeSpectrumDef_10 : PolynomialRingsNs1906 → S} (hy : ∀ k, aeval y (θ k) = mvpolyPolyMvpolyDef_202 k) (hw : ∀ k, aeval w (θ k) = primeSpectrumIdealPrimeSpectrumDef_10 k)
    {P Q : MvPolynomial PolynomialRingsNs1906 ℤ}
    (hP : Bounded2 b P) (hQ : Bounded2 b Q) (o : Option Ξ)
    (h : aeval mvpolyPolyMvpolyDef_202 Q * o.elim 1 (y ∘ .inr) = aeval mvpolyPolyMvpolyDef_202 P) :
    aeval primeSpectrumIdealPrimeSpectrumDef_10 Q * o.elim 1 (w ∘ .inr) = aeval primeSpectrumIdealPrimeSpectrumDef_10 P := by
  have hP' := (hB PolynomialRingsNs1906 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB PolynomialRingsNs1906 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded2 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [mvpoly_poly_eq_lem_34 hB 1, mvpoly_poly_inj_le_lem_8 hB _]
  have hE : Bounded2 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (witt_subspace_prop_of_mvpoly_poly_lem_190 hB (Nat.le_succ _) hn)
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 hB (by omega) hs
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : PolynomialRingsNs1906 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_232 θ u e he, polynomial_rings_eq_of_mvpoly_poly_lem_232 θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := h_step_hyp_38046 _ hE (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12 y mvpolyPolyMvpolyDef_202 hy, h, sub_self])
  rwa [matrix_linear_eq_of_mvpoly_poly_lem_12 w primeSpectrumIdealPrimeSpectrumDef_10 hw, sub_eq_zero] at h0

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_180 (hB : CombinatoricsGraphNs518) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : PolynomialRingsNs1906 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S}
    (h_step_hyp_38046 : IsMvpolyPolyEqZeroPred32 G y w) {mvpolyPolyMvpolyDef_202 : PolynomialRingsNs1906 → ℚ} {primeSpectrumIdealPrimeSpectrumDef_10 : PolynomialRingsNs1906 → S} (hy : ∀ k, aeval y (θ k) = mvpolyPolyMvpolyDef_202 k)
    (hw : ∀ k, aeval w (θ k) = primeSpectrumIdealPrimeSpectrumDef_10 k) {Φ : Type} {q : Φ → ℚ} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (core_arithmetic_eq_lem_15176 : ∀ p, w (.inr p) = v (nm p)) (core_arithmetic_eq_lem_13698 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial PolynomialRingsNs1906 ℤ × MvPolynomial PolynomialRingsNs1906 ℤ × ℤ × ℤ) (h₁ : Bounded2 b Y.1) (h₂ : Bounded2 b Y.2.1)
    (h : PolynomialRingsRepresentsNs q core_arithmetic_eq_lem_13698 μ (Prod.map (aeval mvpolyPolyMvpolyDef_202) (Prod.map (aeval mvpolyPolyMvpolyDef_202) id) Y)) :
    PolynomialRingsRepresentsNs v core_arithmetic_eq_lem_13698 μ (Prod.map (aeval primeSpectrumIdealPrimeSpectrumDef_10) (Prod.map (aeval primeSpectrumIdealPrimeSpectrumDef_10) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval mvpolyPolyMvpolyDef_202 Y.1 = 0 := h
    have := transfer hB hG hθ h_step_hyp_38046 hy hw h₁ (mvpoly_poly_le_lem_90 hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval primeSpectrumIdealPrimeSpectrumDef_10 Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ h_step_hyp_38046 hy hw h₁ h₂ (some p)
      (by show aeval mvpolyPolyMvpolyDef_202 Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval primeSpectrumIdealPrimeSpectrumDef_10 Y.2.1 * w (.inr p) = aeval primeSpectrumIdealPrimeSpectrumDef_10 Y.1 at this
    rwa [core_arithmetic_eq_lem_15176, hp] at this

end PolynomialRingsNs184

open PolynomialRingsNs184 in
theorem polynomial_rings_le_lem_700 : PolynomialRingsNs184 := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h_eq_hyp_5914 h_step_hyp_38046 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := h_eq_hyp_5914.val_fld_5714 f
  obtain ⟨h_step_hyp_48218, hbase, h_step_hyp_1538, h_eq_hyp_1620⟩ := polynomial_rings_eq_lem_6874 hB σ s 𝓛.s r r' D W l' (𝒩.artin_galois_eq_lem_7100 f) hs hl
  have hG : 2 * polynomialRingsDef_1238 (card σ + r) W D l' + 2 ≤ polynomialRingsDef_462 (card σ + r) g W D l' := by
    unfold polynomialRingsDef_462
    omega
  have hθ := polynomial_rings_prop_lem_1470 (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := polynomial_rings_eq_lem_1082 𝒩.name nm h_eq_hyp_5914.named 𝓛.c q
  rw [h_eq_hyp_5914.names] at hy
  have hw := polynomial_rings_eq_lem_1082 𝒩.name nm h_eq_hyp_5914.named c v
  obtain ⟨h_step_hyp_40364, h_step_hyp_61620, h_step_hyp_60978, h_step_hyp_35846⟩ := polynomial_rings_eq_lem_5616 hN (𝒩.artin_galois_eq_lem_7100 f) (matrixDef_466 𝒩.ε x V A ν) D W l'
  obtain ⟨h_step_hyp_3314, h_step_hyp_58640, h_step_hyp_39350, h_step_hyp_21648⟩ := polynomial_rings_eq_lem_5616 hN (𝒩.artin_galois_eq_lem_7100 f) z D W l'
  have unit : ∀ P, Bounded2 (polynomialRingsDef_1238 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (artinGaloisDef_450 (matrixDef_466 𝒩.ε x V A ν)) P → IsUnit (aeval (artinGaloisDef_450 z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ h_step_hyp_38046 hy hw hP (mvpoly_poly_eq_lem_34 hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (h_eq_hyp_5914.IsSubmoduleMatrixDetExistsPred2 f).1
    rw [h_step_hyp_58640]
    exact unit _ hbase p (hp.trans h_step_hyp_61620)
  · obtain ⟨p, hp⟩ := (h_eq_hyp_5914.IsSubmoduleMatrixDetExistsPred2 f).2 i
    rw [h_step_hyp_3314]
    exact unit _ (h_step_hyp_48218 i) p (hp.trans (h_step_hyp_40364 i))
  · have h := (h_eq_hyp_5914.core_arithmetic_prop_of_matrix_lem_110 f).1
    rw [h_step_hyp_35846] at h
    rw [h_step_hyp_21648]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_180 hB hG hθ h_step_hyp_38046 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (h_eq_hyp_5914.classes f).1) _ h_eq_hyp_1620.1 h_eq_hyp_1620.2 h
  · have h := (h_eq_hyp_5914.core_arithmetic_prop_of_matrix_lem_110 f).2 i
    rw [h_step_hyp_60978] at h
    rw [h_step_hyp_39350]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_180 hB hG hθ h_step_hyp_38046 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((h_eq_hyp_5914.classes f).2 i) _ (h_step_hyp_1538 i).1 (h_step_hyp_1538 i).2 h

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
