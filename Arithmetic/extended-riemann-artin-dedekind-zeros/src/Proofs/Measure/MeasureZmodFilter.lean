module

public import Proofs.Measure.MeasureEventuallyFilterEq6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option warn.classDefReducibility false
noncomputable section
namespace aux_sym_4249.aux_sym_1256

abbrev aux_sym_1797 := auxDef_77 aux_sym_247
abbrev auxDef_4947 := aux_sym_4202 aux_sym_247
def aux_sym_7730 : Measure aux_sym_1797 :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (AuxClass.size m))).toMeasure
instance : IsProbabilityMeasure aux_sym_7730 := by unfold aux_sym_7730; infer_instance
def aux_sym_297 (A : aux_sym_1797 → Prop) : ℝ := aux_sym_7730.real {ω | A ω}
open Classical in
def finsetDef_295 (I : Finset aux_sym_247) (A : aux_sym_1797 → Prop) : ℝ :=
  aux_sym_10343.aux_sym_297 fun x : (n : I) → Fin (AuxClass.size (n : aux_sym_247)) => A (aux_sym_383 I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : aux_sym_1797 → Γ) : Prop := ∃ I : Finset aux_sym_247, DependsOn Z (I : Set aux_sym_247)
abbrev aux_sym_352 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : aux_sym_1797 → Γ × Δ := fun ω => (Z ω, Z' ω)
abbrev aux_decl_574 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_sym_1797 → Γ := Z ∘ g.1.symm
def aux_sym_9859 (I : Finset aux_sym_247) : aux_sym_1797 → ((n : I) → Fin (AuxClass.size (n : aux_sym_247))) := fun ω n => ω n
def AuxNs2909 [Fintype Γ] (E : aux_sym_1797 → Γ) : Prop := Loc E ∧ ∀ c, aux_sym_297 (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, aux_sym_297 (fun ω => Z ω = c ∧ Z' ω = z) = aux_sym_297 (fun ω => Z ω = c) * aux_sym_297 (fun ω => Z' ω = z)
def AuxNs2970 {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, aux_sym_1797 → Γ α) : Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, aux_sym_297 (fun ω => ∀ α, Z α ω = c α) = ∏ α, aux_sym_297 (fun ω => Z α ω = c α)
def AuxNs6388 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) (E : aux_sym_1797 → Θ) : Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, aux_sym_297 (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e) * aux_sym_297 (fun ω => E ω = e) =
    aux_sym_297 (fun ω => Z ω = c ∧ E ω = e) * aux_sym_297 (fun ω => Z' ω = z ∧ E ω = e)
def AuxNs2429 (Z Z' : aux_sym_1797 → Γ) : Prop := ∀ c, aux_sym_297 (fun ω => Z ω = c) = aux_sym_297 (fun ω => Z' ω = c)
def auxDef_10189 (Z' : aux_sym_1797 → Δ) (Z : aux_sym_1797 → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : aux_sym_1797 → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (aux_sym_297 fun ω => Z ω = c)
def AuxNs234 [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

def auxDef_1269 (τ : ℕ → Equiv.Perm ℕ) (n : aux_sym_247) : aux_sym_247 := (n.1, τ n.1 n.2)
def auxDef_4104 (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm aux_sym_1797 where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
def AuxNs4454 (g : auxDef_4947) (I I' : Finset aux_sym_247) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = auxDef_4104 τ ∧ (∀ n, auxDef_1269 τ (auxDef_1269 τ n) = n) ∧ I.image (auxDef_1269 τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → auxDef_1269 τ n = n

structure aux_sym_788 where
  g : auxDef_4947
  I : Finset aux_sym_247
namespace aux_sym_788
def aux_sym_353 (B : aux_sym_788) : aux_sym_384 aux_sym_247 := aux_sym_384.move B.g.1 (aux_sym_3124 B.I)
def aux_sym_5928 (B : aux_sym_788) : aux_sym_384 aux_sym_247 := aux_sym_384.move B.g.1 (aux_sym_90 B.I)
def Is {Γ : Type} (B : aux_sym_788) (Z : aux_sym_1797 → Γ) : Prop := Setoid.ker Z = B.aux_sym_353
def auxDef_12924 {Γ : Type} (B : aux_sym_788) (Z : aux_sym_1797 → Γ) : Prop := B.aux_sym_353 ≤ Setoid.ker Z
def auxDef_7216 {Γ : Type} (B : aux_sym_788) (Z : aux_sym_1797 → Γ) : Prop := Loc Z ∧ B.aux_sym_5928 ≤ Setoid.ker Z
def move (g : auxDef_4947) (B : aux_sym_788) : aux_sym_788 := ⟨g * B.g, B.I⟩
def aux_decl_51 (I : Finset aux_sym_247) : aux_sym_788 := ⟨1, I⟩
def AuxStruct11 (B B₁ B₂ : aux_sym_788) : Prop :=
  ∃ (g : auxDef_4947) (I₁ I₂ : Finset aux_sym_247), Disjoint I₁ I₂ ∧ B₁.aux_sym_353 = (aux_sym_788.mk g I₁).aux_sym_353 ∧ B₁.aux_sym_5928 = (aux_sym_788.mk g I₁).aux_sym_5928 ∧
    B₂.aux_sym_353 = (aux_sym_788.mk g I₂).aux_sym_353 ∧ B₂.aux_sym_5928 = (aux_sym_788.mk g I₂).aux_sym_5928 ∧
    B.aux_sym_353 = (aux_sym_788.mk g (I₁ ∪ I₂)).aux_sym_353 ∧ B.aux_sym_5928 = (aux_sym_788.mk g (I₁ ∪ I₂)).aux_sym_5928
end aux_sym_788

def aux_sym_225 (q l : ℕ) : aux_sym_247 := (q - 2, l)
def aux_sym_271 (q l : ℕ) : aux_sym_1797 → ZMod q := fun ω => ((ω (aux_sym_225 q l) : ℕ) : ZMod q)

end aux_sym_4249.aux_sym_1256
