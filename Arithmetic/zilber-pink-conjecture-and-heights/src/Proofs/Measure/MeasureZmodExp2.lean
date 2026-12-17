import Proofs.Measure.MeasureZmodExp
import Proofs.Measure.MeasureZmodPrime136

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E
open aux_sym_4249 aux_sym_4249.AuxNs1028

def auxDef_11694 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → auxDef_263) (z : σ → ℝ) (π : ℝ),
  AuxNs6477 Z z π → ∀ e : τ ↪ σ, AuxNs6477 (Z ∘ e) (z ∘ e) π

def auxDef_3383 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → auxDef_263) (z : σ → ℝ) (π : ℝ),
  AuxNs6477 Z z π → ∀ α, AuxNs302 (Z α) (z α) π

def auxDef_7288 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → auxDef_263) (z : σ → ℝ) (π : ℝ),
  AuxNs6477 Z z π → ∀ g : aux_sym_4202, AuxNs6477 (auxDef_1178 g Z) z π

def auxDef_291 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_263) (z : σ → ℝ) (π π' : ℝ),
  AuxNs6477 Z z π → (∀ α, Loc (Z' α)) → aux_sym_10349 Z Z' π' → AuxNs6477 Z' z (π + π')

def auxDef_14071 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → auxDef_263) (π : ℝ), aux_sym_10349 Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, aux_sym_10349 (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def expDef_66 : Prop := ∀ (X : auxDef_263) (x π : ℝ), AuxNs302 X x π → aux_sym_297 (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def expDef_17 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (z : σ → ℝ) (π : ℝ), AuxNs6477 Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    AuxNs6477 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))

def finsetDef_286 : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset aux_sym_247) (w : τ → ℝ),
  ∃ (V : τ → auxDef_263) (I' : Finset aux_sym_247), Disjoint I I' ∧ AuxNs1531 V w I'

def expFinsetSumDef_3 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → auxDef_263) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → auxDef_263) (w N : τ → ℝ) (I I' : Finset aux_sym_247),
  AuxNs1531 V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set aux_sym_247)) → (∀ α, DependsOn (Z α) (I : Set aux_sym_247)) →
  AuxNs6477 Z z π → (∀ β, 0 ≤ N β) → aux_sym_297 (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  AuxNs6477 (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))

def finsetDef_225 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z Z' : σ → auxDef_263) (V V' : τ → auxDef_263) (w : τ → ℝ)
  (I I' K K' : Finset aux_sym_247),
  AuxNs1531 V w I' → AuxNs1531 V' w K' → Disjoint I I' → Disjoint K K' → (∀ α, DependsOn (Z α) (I : Set aux_sym_247)) →
  (∀ α, DependsOn (Z' α) (K : Set aux_sym_247)) → aux_decl_3 Z = aux_decl_3 Z' → aux_decl_3 (Sum.elim Z V) = aux_decl_3 (Sum.elim Z' V')

def finsetDef_353 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_263) (I : Finset aux_sym_247) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set aux_sym_247)) → (∀ α, DependsOn (Z' α) (I : Set aux_sym_247)) → aux_sym_5955 (aux_decl_3 Z) (aux_decl_3 Z') ≤ π →
  ∃ g : aux_sym_4202, Renaming g.1 I ∧ aux_sym_10349 (auxDef_1178 g Z) Z' π

def auxDef_6988 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_263) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → aux_sym_5955 (aux_decl_3 Z) (aux_decl_3 Z') ≤ π → ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) Z' π

def auxDef_11133 : Prop := ∀ (X : auxDef_263) (x π : ℝ), AuxNs302 X x π → 0 ≤ x →
  ∃ g : aux_sym_4202, aux_sym_297 (fun ω => aux_decl_574 g (aux_sym_1256.aux_decl_140 x 0) ω ≠ X ω) ≤ π

def expSumDef_2 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → auxDef_263) (z : σ → ℝ) (π : ℝ), AuxNs6477 Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → AuxNs451 Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def auxDef_9197 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → auxDef_263) (π : ℝ),
  (∀ α, Loc (Z α)) → AuxNs451 Z (fun _ => q) π → ∃ E, zmodDef_125 q Z E π

def zmodFinsetDef_23 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → auxDef_263) (I K : Finset aux_sym_247) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set aux_sym_247)) → AuxNs451 Z (fun _ => q) π →
  ∃ (E : σ → aux_sym_1797 → ZMod q) (I' : Finset aux_sym_247), Disjoint K I' ∧ (∀ α, DependsOn (E α) ((I : Set aux_sym_247) ∪ I')) ∧ zmodDef_125 q Z E π

def zmodDef_196 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → auxDef_263) (E : σ → aux_sym_1797 → ZMod q)
  (p π : ℝ), zmodDef_125 q Z E p → aux_sym_10349 Z Z' π → zmodDef_125 q Z' E (p + π)

def zmodDef_23 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → auxDef_263) (E : σ → aux_sym_1797 → ZMod q) (p : ℝ),
  zmodDef_125 q Z E p → (∀ α, Loc (Z α)) → ∀ g : aux_sym_4202, zmodDef_125 q (auxDef_1178 g Z) (fun α => aux_decl_574 g (E α)) p

def zmodDef_167 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → auxDef_263) (E : σ → aux_sym_1797 → ZMod q) (p : ℝ) (Y : τ → auxDef_263) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  zmodDef_125 q Z E p → Function.Surjective Φ → (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  zmodDef_125 q Y (fun β ω => Φ (fun α => E α ω) β) p

def zmodDef_13 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → auxDef_263) (E : σ → aux_sym_1797 → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), zmodDef_125 q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  zmodDef_125 q (aux_sym_6009 Z α γ β χ) (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def zmodDef_70 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → auxDef_263) (E' : σ → aux_sym_1797 → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → zmodDef_125 q (aux_sym_6009 Z α γ β χ) E' p →
  ∃ E, zmodDef_125 q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def zmodLogDef : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → auxDef_263) (E E' : σ → aux_sym_1797 → ZMod q)
  (p p' : ℝ), zmodDef_125 q Z E p → zmodDef_125 q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  aux_sym_1256.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

def auxDef_9610 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_263) (π : ℝ), aux_sym_10349 Z Z' π → aux_sym_10349 Z' Z π

def auxDef_7736 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → auxDef_263) (π π' : ℝ), aux_sym_10349 Z Z' π → aux_sym_10349 Z' Z'' π' → aux_sym_10349 Z Z'' (π + π')

def zmodDef_97 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → auxDef_263) (E : σ → aux_sym_1797 → ZMod q) (p p' : ℝ),
  zmodDef_125 q Z E p → p ≤ p' → zmodDef_125 q Z E p'

def zmodDef_189 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → auxDef_263) (E : σ → aux_sym_1797 → ZMod q) (p : ℝ), zmodDef_125 q Z E p → ∀ e : τ ↪ σ, zmodDef_125 q (Z ∘ e) (E ∘ e) p

def auxDef_1571 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_263) (π : ℝ) (g : aux_sym_4202),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → aux_sym_10349 Z Z' π → aux_sym_10349 (auxDef_1178 g Z) (auxDef_1178 g Z') π

def auxDef_10093 : Prop := ∀ {σ : Type} (g g' : aux_sym_4202) (Z : σ → auxDef_263), auxDef_1178 (g * g') Z = auxDef_1178 g (auxDef_1178 g' Z)

def auxDef_14147 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → auxDef_263) (z : σ → ℝ) (π π' : ℝ), AuxNs6477 Z z π → π ≤ π' → AuxNs6477 Z z π'

def expDef_18 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (z : σ → ℝ) (π : ℝ), AuxNs6477 Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, AuxNs6477 (aux_sym_6009 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

def auxDef_9678 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_263) (z : σ → ℝ) (π π' : ℝ),
  AuxNs6477 Z z π → AuxNs6477 Z' z π' → ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) Z' (π + π')

def auxDef_14202 : Prop :=
  auxDef_11694 ∧ auxDef_3383 ∧ auxDef_7288 ∧ auxDef_291 ∧ auxDef_14071 ∧ expDef_66 ∧ expDef_17 ∧ finsetDef_286 ∧ expFinsetSumDef_3 ∧ auxDef_1571 ∧ auxDef_10093 ∧
  finsetDef_353 ∧ auxDef_6988 ∧ auxDef_11133 ∧ expSumDef_2 ∧ auxDef_9197 ∧ zmodFinsetDef_23 ∧ zmodDef_196 ∧ zmodDef_23 ∧ zmodDef_167 ∧ zmodDef_13 ∧
  zmodDef_70 ∧ zmodLogDef ∧ auxDef_9610 ∧ auxDef_7736 ∧ zmodDef_97 ∧ zmodDef_189 ∧ auxDef_14147 ∧ expDef_18 ∧ auxDef_9678

end aux_sym_5167.E
