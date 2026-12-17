module
public import Proofs.NumberField.NumberFieldPlaceMvpoly45
public import Proofs.NumberField.NumberFieldPlaceMvpoly30

@[expose] public section

noncomputable section
namespace AuxNs3019.aux_sym_2892
open NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

section Defs
variable {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def auxDef_11051 (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval (Sum.elim z x) (ρ i) = 0) ∧
    (Matrix.of fun i j => aeval (Sum.elim z x) (pderiv (.inr (.inr j)) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval (Sum.elim z x) (pderiv (.inr l) (ρ i)) = 0

def AuxNs235 (N : ℕ) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) : Prop :=
  ∀ H : MvPolynomial σ F, H ≠ 0 → H.totalDegree ≤ N → ∃ p ∈ T, eval (p.1 ∘ .inl) H ≠ 0

open Classical in
def numberFieldDef_32 [NumberField F] (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) : Prop :=
  ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
    (∀ w, matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
      ∑ w : InfinitePlace F, w.mult * Real.log (w (matrixDetDef_2 x v (a w))) +
        ∑ᶠ w : FinitePlace F, (Real.log (w (matrixDetDef_2 x v (b w))) -
          if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b w s)) ≠ 1 then AuxNs6103.aux_sym_4393 w else 0) ≤ E
end Defs

def cardDef_46 (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (Z σ ν : Type) [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ), Fintype.card (Z ⊕ σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      ∀ (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), (∀ p ∈ T, auxDef_11051 ρ z p.1 p.2) → AuxNs235 (N g) T →
        ∃ p ∈ T, numberFieldDef_32 z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|))

def auxDef_1089 (G : ℕ → ℕ) : Prop := cardDef_46 G (fun _ _ => True) fun g d L => G (g + d) * (1 + L)

def auxDef_8823 (G : ℕ → ℕ) : Prop := cardDef_46 G (fun g d => d ≤ g) fun g _ L => L / (g + 1) + G g

def AuxNs6205 : Prop := ∀ (g : ℕ) (Z F : Type) [Fintype Z] [DecidableEq Z] [Field F] [CharZero F] (U : Finset Z)
  (H : Z → MvPolynomial Z ℤ) (z : Z → F), (∀ j, aux_sym_388 g (H j)) → mvpolyFinsetAevalDef_14 U H z → aux_sym_6190 g (fun j : U => z j) →
    ∃ j ∈ U, ∃ H' : Z → MvPolynomial Z ℤ, (∀ i, aux_sym_388 (2 ^ g * g) (H' i)) ∧ mvpolyFinsetAevalDef_14 (U.erase j) H' z

def cardDef_2 : Prop := ∀ (e r : ℕ) (U σ ν F : Type) [Fintype U] [Fintype σ] [Field F] (z : U → F)
  (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), ¬ aux_sym_6190 e z →
    AuxNs235 (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ)) T →
      ∃ p : Fin r → (σ ⊕ ν → F) × (σ → σ ⊕ ν → F), (∀ i, p i ∈ T) ∧
        ¬ aux_sym_6190 e (Sum.elim z fun q : Fin r × σ => (p q.1).1 (.inl q.2))

def mvpolyFinsetProdDef_7 : Prop := ∀ (g r : ℕ) (Z σ ν F : Type) [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field F] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (U : Finset Z) (H : Z → MvPolynomial Z ℤ)
  (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F), (∀ i, aux_sym_388 g (ρ i)) → (∀ j, aux_sym_388 g (H j)) →
    mvpolyFinsetAevalDef_14 U H z → (∀ i, auxDef_11051 ρ z (x i) (v i)) →
      ∃ (R : {j // j ∉ U} ⊕ Fin r × ν → MvPolynomial ((U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) ℤ)
        (V : U ⊕ Fin r × σ → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F), (∀ i, aux_sym_388 g (R i)) ∧
        let X : (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F :=
          Sum.elim (Sum.elim (fun j => z j) fun q => x q.1 (.inl q.2)) (Sum.elim (fun j => z j) fun q => x q.1 (.inr q.2))
        AuxNs332 R X V ∧ ∀ I : Fin r → σ → σ ⊕ ν, matrixDetDef_2 X V (Sum.elim (fun j => .inl (.inl j)) fun q =>
          (I q.1 q.2).elim (fun s => .inl (.inr (q.1, s))) fun n => .inr (.inr (q.1, n))) =
            (∏ j : U, (z j)⁻¹) * ∏ i, matrixDetDef_2 (x i) (v i) (I i)

def AuxNs4667 : Prop := auxDef_9374 → AuxNs6205 → cardDef_2 → mvpolyFinsetProdDef_7 → ∀ G G' : ℕ → ℕ, AuxNs156 1 G G' →
  ((numberFieldSumDef_15 G fun g d => G (g + d)) → auxDef_1089 G') ∧ (numberFieldPlaceMvpolyDef_14 G G → auxDef_8823 G')

end AuxNs3019.aux_sym_2892
