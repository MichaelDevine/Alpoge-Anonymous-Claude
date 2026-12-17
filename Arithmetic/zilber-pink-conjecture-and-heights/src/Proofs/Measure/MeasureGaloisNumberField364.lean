module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.General.AuxLemmas1433
public import Proofs.Measure.MeasureMatrixDetDefs6
public import Proofs.Measure.MeasurePolyDet3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

open Classical in
def auxDef_1775 (P : Nat.Primes) : 𝓞 L → aux_sym_7243 P :=
  if hP : P ∈ w.aux_sym_5458 then w.ι P hP else fun _ => 0

end AuxNs1686

structure AuxNs966 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) (Hn : ℕ)
    (t₀ lam σ : ℝ) where
  k : ℕ
  aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  det_eq : ∀ v, (aux_sym_9587 v).det = 1
  aux_sym_6434 : Pairwise fun v v' : Fin k => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 ≠ aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0
  aux_sym_7599 : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ Hn
  fld_2061 : (k : ℝ) * t₀ = lam
  aux_sym_8746 : Fin k → aux_sym_1917 aux_sym_247
  fld_1515 : Fin k → aux_sym_1917 aux_sym_247
  plus : ∀ v, (aux_sym_8746 v).AuxNs392 ∧ (fld_1515 v).AuxNs392
  aux_sym_9458 : ∀ v, aux_sym_2804 (w.W.F (aux_sym_8746 v)) ≤ σ ∧ aux_sym_2804 (w.W.F (fld_1515 v)) ≤ σ
  read : ∀ v, aux_sym_9587 v 0 1 ≠ 0

namespace AuxNs966
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {Hn : ℕ} {t₀ lam σ : ℝ}
  (D : AuxNs966 w Hn t₀ lam σ)

open Classical in
def aux_sym_118 (P : Nat.Primes) (v : Fin D.k) : OnePoint (aux_sym_7243 P) :=
  if w.auxDef_1775 P (D.aux_sym_9587 v 0 0) = 0 then OnePoint.infty
  else ((-(w.auxDef_1775 P (D.aux_sym_9587 v 0 1)) / w.auxDef_1775 P (D.aux_sym_9587 v 0 0) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))

def aux_sym_8606 (P : Nat.Primes) : Prop :=
  Function.Injective (D.aux_sym_118 P) ∧ ∀ v, D.aux_sym_118 P v ≠ ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))

open Classical in
def aux_sym_8408 (P : Nat.Primes) (W : AuxStruct53 (aux_sym_7243 P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • aux_sym_10283 (P : ℕ) (Finset.univ.image (D.aux_sym_118 P))
    (fun x => if h : ∃ v, D.aux_sym_118 P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.aux_sym_8746 h.choose)) ⊞₂ W.F (D.fld_1515 h.choose)) else 0)
    ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))

end AuxNs966

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

open Classical in
def finsetDef_399 (ω : AuxNs26) (S : ℝ) (n : ℕ) (V : Fin 2 → aux_sym_1797 → 𝓞 L) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, AuxNs5949 i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → AuxNs966 w Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).aux_sym_8606 P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V ∧
        (∑ θ, if (D θ).aux_sym_8606 P then
            dist ((D θ).aux_sym_8408 P (w.A.res P) (w.aux_sym_345.aux_decl_413 P n ![om, om] E))
              (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 γ e om, aux_sym_9833.auxDef_2225 e om] E)
          else 0) / Fintype.card Θ ≤ o

def nnrealDef_144 (ω : AuxNs26) (S G : ℝ) (n : ℕ) (V : Fin 2 → aux_sym_1797 → 𝓞 L) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), AuxNs5949 n a → AuxNs5949 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.AuxNs3528 ω S n (fun _ => ![a, c]) V B e →
      w.AuxNs3528 ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V
        (B + S ^ 30) (e + 2 / S)

def nnrealDef_229 (ω : AuxNs26) (S G : ℝ) (n : ℕ) (V : Fin 2 → aux_sym_1797 → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), AuxNs5949 n a → AuxNs5949 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.AuxNs3528 ω S n (fun _ => ![a, c]) V B e →
      w.AuxNs346 ω S n (fun _ _ => a) β (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def zmodDef_130 (ω : AuxNs26) (S : ℝ) (n : ℕ) (V : Fin 2 → aux_sym_1797 → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  (∀ i, Loc (V i)) ∧ (∃ U : aux_sym_1797 → aux_sym_8728 w.D q, AuxNs2909 U ∧ V 0 = w.algHomDef_175 β U) ∧
    (∃ g : auxDef_4947, aux_decl_574 g (V 0) = (fun o => V 0 o + V 1 o) ∧ aux_decl_574 g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ∃ E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V ∧
      Indep (E 1) (aux_sym_352 (V 0) (E 0))

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
