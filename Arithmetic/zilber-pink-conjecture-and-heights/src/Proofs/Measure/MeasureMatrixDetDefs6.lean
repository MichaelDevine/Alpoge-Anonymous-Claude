module
public import Proofs.Measure.MeasureZmodDist67
public import Proofs.General.AuxLemmas1433
public import Proofs.Measure.MeasurePolyDet3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

structure AuxNs966 (A : aux_sym_279) (Hn : ℕ) (t₀ lam σ : ℝ) where
  k : ℕ
  aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  det_eq : ∀ v, (aux_sym_9587 v).det = 1
  aux_sym_6434 : Pairwise fun v v' : Fin k => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 ≠ aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0
  sup_le : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ Hn
  fld_2061 : (k : ℝ) * t₀ = lam
  aux_sym_8746 : Fin k → aux_sym_1917 aux_sym_247
  fld_1515 : Fin k → aux_sym_1917 aux_sym_247
  plus : ∀ v, (aux_sym_8746 v).AuxNs392 ∧ (fld_1515 v).AuxNs392
  aux_sym_9458 : ∀ v, aux_sym_2804 (A.F (aux_sym_8746 v)) ≤ σ ∧ aux_sym_2804 (A.F (fld_1515 v)) ≤ σ
  read : ∀ v, aux_sym_9587 v 0 1 ≠ 0

namespace AuxNs966
variable {A : aux_sym_279} {Hn : ℕ} {t₀ lam σ : ℝ} (D : AuxNs966 A Hn t₀ lam σ)

open Classical in
def aux_sym_118 (P : Nat.Primes) (v : Fin D.k) : OnePoint (aux_sym_7243 P) :=
  if ((D.aux_sym_9587 v 0 0 : ℤ) : aux_sym_7243 P) = 0 then OnePoint.infty
  else ((-((D.aux_sym_9587 v 0 1 : ℤ) : aux_sym_7243 P) / ((D.aux_sym_9587 v 0 0 : ℤ) : aux_sym_7243 P) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))

def aux_sym_8606 (P : Nat.Primes) : Prop :=
  Function.Injective (D.aux_sym_118 P) ∧ ∀ v, D.aux_sym_118 P v ≠ ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))

open Classical in
def aux_sym_8408 (P : Nat.Primes) (W : AuxStruct53 (aux_sym_7243 P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • aux_sym_10283 (P : ℕ) (Finset.univ.image (D.aux_sym_118 P))
    (fun x => if h : ∃ v, D.aux_sym_118 P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.aux_sym_8746 h.choose)) ⊞₂ W.F (D.fld_1515 h.choose)) else 0)
    ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))

end AuxNs966

def auxDef_4841 (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (AuxNs5789.auxDef_4841 (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def auxDef_2225 (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (AuxNs5789.auxDef_2225 e (fun j => (om j μ : ℝ)) i).toNNReal

def aux_sym_153 (γ : ℝ → ℝ) (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => (AuxNs5789.aux_sym_153 (γ μ) e (fun j => (om j μ : ℝ)) i).toNNReal

def aux_sym_338 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => (AuxNs5789.aux_sym_338 (γ μ) e N i).toNNReal

open Classical in
def finsetDef_399 (w : AuxNs1686) (ω : AuxNs26) (S : ℝ) (n : ℕ) (V : Fin 2 → aux_sym_1797 → ℤ) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, AuxNs5949 i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → AuxNs966 w.A Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).aux_sym_8606 P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 (aux_sym_358 S) E V ∧
        (∑ θ, if (D θ).aux_sym_8606 P then
            dist ((D θ).aux_sym_8408 P (w.A.res P) (w.aux_decl_413 P n ![om, om] E)) (w.aux_decl_413 P n ![auxDef_4841 γ e om, auxDef_2225 e om] E)
          else 0) / Fintype.card Θ ≤ o

def nnrealDef_144 (w : AuxNs1686) (ω : AuxNs26) (S G : ℝ) (n : ℕ) (V : Fin 2 → aux_sym_1797 → ℤ) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), AuxNs5949 n a → AuxNs5949 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.AuxNs3528 ω S n (fun _ => ![a, c]) V B e →
      w.AuxNs3528 ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V (B + S ^ 30)
        (e + 2 / S)

def nnrealDef_229 (w : AuxNs1686) (ω : AuxNs26) (S G : ℝ) (n : ℕ) (V : Fin 2 → aux_sym_1797 → ℤ) (q : ℕ) [NeZero q] : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), AuxNs5949 n a → AuxNs5949 n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.AuxNs3528 ω S n (fun _ => ![a, c]) V B e →
      w.AuxNs346 ω S n (fun _ _ => a) (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def zmodDef_130 (ω : AuxNs26) (S : ℝ) (n : ℕ) (V : Fin 2 → aux_sym_1797 → ℤ) (q : ℕ) [NeZero q] (aux_sym_4240 : ℕ) : Prop :=
  (∃ U : aux_sym_1797 → ZMod q, AuxNs2909 U ∧ V 0 = aux_sym_1850 U) ∧
    (∃ g : auxDef_4947, aux_decl_574 g (V 0) = (fun o => V 0 o + (aux_sym_4240 : ℤ) * V 1 o) ∧ aux_decl_574 g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ¬ (P : ℕ) ∣ aux_sym_4240 ∧
      ∃ E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 (aux_sym_358 S) E V ∧ Indep (E 1) (aux_sym_352 (V 0) (E 0))

end aux_sym_9833
