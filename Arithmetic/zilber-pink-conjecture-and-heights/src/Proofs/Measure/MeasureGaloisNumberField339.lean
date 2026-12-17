module
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Measure.MeasureIntegralGalois16
public import Proofs.General.AuxLemmas1417
public import Proofs.Measure.MeasureGaloisNumberField304

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_9944 (g : aux_sym_6503) (T : ℝ) : ℝ := (g.β * T) ^ 3

abbrev aux_sym_1974 (p : aux_sym_360 L) : ℕ := (p.1.P : ℕ)

def ringHomDef_152 (p : aux_sym_360 L) : ℕ := aux_sym_504 L p.1.P (RingHom.ker p.1.ι)

abbrev finsetDef_376 (κ : Type) (Ps : Finset (aux_sym_360 L)) (n : ℕ) : Type := κ ⊕ (Ps × κ × Fin (2 * n + 1))

def finsetDef_61 {κ : Type} {Ps : Finset (aux_sym_360 L)} (g : aux_sym_6503) (T : ℝ) (n : ℕ) (q : κ → ℕ) : finsetDef_376 κ Ps n → ℕ :=
  Sum.elim q fun x => auxDef_6767 (aux_sym_1974 x.1.1) (auxDef_9944 g T) n (q x.2.1) (x.2.2.1 + 1)

open Classical in
def algHomNnrealFinsetDef_2 {κ : Type} {Ps : Finset (aux_sym_360 L)} (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) :
    finsetDef_376 κ Ps n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  | (Sum.inl α, τ') => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831
  | (Sum.inr x, τ') => if σ = 1 then 0 else
      (aux_sym_1233 g σ n (iA x.2.1) (aux_sym_6470 x.2.1) (aux_sym_8334 g (iA x.2.1) (aux_sym_1974 x.1.1)) (S x.2.1) (x.2.2.1 + 1) τ').aux_sym_3831

def finsetDef_309 {κ : Type} {Ps : Finset (aux_sym_360 L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) : finsetDef_376 κ Ps n :=
  if j = 0 then Sum.inl α else Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def logDef_70 (g : aux_sym_6503) (T : ℝ) : aux_sym_6503 :=
  { g with K := g.K + ⌈Real.log T / g.η⌉₊ }

def auxDef_13731 (w : AuxNs1686 L) (sc sc₂ : AuxStruct286) (g : aux_sym_6503) (c₂ cF : ℕ) : Prop :=
  (sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc₂.T = sc.T ^ 30) ∧ sc₂.e = (sc₂.T ^ c₂)⁻¹ ∧
    (sc₂.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc₂.τ ∧ sc₂.τ ≤ (sc₂.T ^ (4 * c₂ + 44))⁻¹) ∧
    sc₂.T ^ 10 * sc.G ≤ sc₂.G ∧ (g.β * sc₂.T) ^ cF ≤ sc₂.G ∧ w.AuxNs3444 c₂ sc₂ (logDef_70 g sc.T)

structure AuxNs4173 (w : AuxNs1686 L) (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L))
    (s : κ → aux_sym_360 L → ℝ) : Prop where
  aux_sym_7415 : w.AuxNs3444 c sc g
  eta : sc.T⁻¹ ≤ g.η
  card : (Fintype.card κ : ℝ) ≤ sc.T
  tiles : ∀ α, iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K
  phi : ∀ α i, (S α).φ i = 1
  depth : ∀ α i, (S α).f i ≤ sc.n
  below : ∀ α i, iA α ≤ i → (S α).f i = 0
  side : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α
  theta : ∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T
  aux_sym_4795 : AuxNs2909 (fun o α => (X α o, V α o))
  aux_sym_5528 : ∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
    w.aux_sym_9065 < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
    ∀ α, 16 * Real.exp ((aux_sym_6470 α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)
  weights : ∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T

open Classical in
structure AlgHomFinsetStruct3 (w : AuxNs1686 L) (c : ℕ) (sc sc₂ : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α))
    (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) where
  aux_sym_2771 : Type
  [h_step_42207 : Fintype aux_sym_2771]
  [h_step_27796 : DecidableEq aux_sym_2771]
  Z : aux_sym_1797 → aux_sym_2771
  aux_sym_4795 : AuxNs2909 (fun o => ((fun α => (X α o, V α o)), Z o))
  aux_sym_4990 : w.W.M.F
  aux_sym_3123 : AuxNs3846 aux_sym_4990
  fix : aux_sym_34 Z aux_sym_4990
  aux_sym_9458 : aux_sym_2804 aux_sym_4990 ≤ sc.T ^ 4
  approx : w.aux_sym_49 aux_sym_4990 (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹
  [h_step_30265 : ∀ γ : finsetDef_376 κ Ps sc.n, NeZero (finsetDef_61 (Ps := Ps) g sc.T sc.n q γ)]
  aux_sym_1614 : ∀ γ : finsetDef_376 κ Ps sc.n, aux_sym_1797 → aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g sc.T sc.n q γ)
  fld_1334 : ∀ α, aux_sym_1614 (Sum.inl α) = X α
  fld_1972 : ∀ x, ∃ f : aux_sym_2771 → aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inr x)), ∀ o, aux_sym_1614 (Sum.inr x) o = f (Z o)
  fld_2415 : AuxNs2909 (fun o => ((fun γ => aux_sym_1614 γ o), (fun α => V α o)))
  Λ : w.AuxStruct302 sc₂ (finsetDef_376 κ Ps sc.n) (finsetDef_61 (Ps := Ps) g sc.T sc.n q) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S) (sc₂.T ^ 5)⁻¹
  aux_sym_10726 : Λ.aux_sym_283 aux_sym_1614 = w.algHomNnrealFinsetDef J X ⊞₂ aux_sym_4990
  aux_sym_1223 : ∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0

end aux_sym_9833.Field.AuxNs305.AuxNs6869
