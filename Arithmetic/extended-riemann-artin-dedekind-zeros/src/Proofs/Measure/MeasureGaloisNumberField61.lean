module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs
public import Proofs.Galois.GaloisNumberFieldAlgHom17
public import Proofs.Integration.IntegralPrimeExpLe

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}

namespace aux_sym_2318

variable (AuxStruct101)

def a₀ : ℝ := AuxStruct101.h * AuxStruct101.x

def aux_sym_7528 (b : Fin AuxStruct101.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := aux_sym_8317 L AuxStruct101.η AuxStruct101.aux_sym_7739 AuxStruct101.start AuxStruct101.ψ b

def aux_sym_3042 : ℕ := ⌈AuxStruct101.x * Real.log AuxStruct101.x ^ 2⌉₊

def aux_sym_2363 : ℝ := 2 * AuxStruct101.x ^ 2 * AuxStruct101.a₀

def aux_sym_2818 (p : aux_sym_360 L) : ℝ := AuxStruct101.aux_sym_3042 * AuxStruct101.a₀ / (p.1.P : ℕ)

end aux_sym_2318

def AuxNs3964.auxDef_13387 (E : AuxNs3964 L) (m : ℕ) (s : ℝ) (v : AuxNs3964.AuxNs4072 L) : Prop :=
  (∀ τ j d, v τ j d ≤ 1) ∧ (∀ τ j d, m ≤ d → v τ j d = 0) ∧ (∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) ∧
    aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 v) ∧
    ∃ f : AuxNs3964.AuxNs2220 L, (∀ τ j, f τ j ≤ m) ∧ (∀ τ k μ, E.aux_sym_8338 v τ k μ ≤ E.aux_sym_205 f τ k μ) ∧
      ∀ V, E.algHomFinsetSumDef_4 f V ≤ m / 2


namespace AuxNs3715

variable (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)

def auxDef_5804 : ℝ := Real.log R.q₀

def aux_decl_444 : ℕ := auxDef_2439 R.aux_sym_3124 R.auxDef_5804

abbrev AuxStruct203 : Type := Fin AuxStruct101.N ⊕ (Fin AuxStruct101.I × Fin R.aux_decl_444)

def auxDef_8728 : R.AuxStruct203 → Fin AuxStruct101.I
  | .inl ν => AuxStruct101.aux_sym_7739 ν
  | .inr bi => bi.1

def S : R.AuxStruct203 → (L ≃ₐ[ℚ] L) → ℝ → ℝ
  | .inl ν => fun τ u => aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u
  | .inr bi => aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2

def algHomDef_146 (b : Fin AuxStruct101.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := AuxStruct101.aux_sym_7528 b + aux_sym_287 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 b)

def auxDef_9476 (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) : AuxStruct101.w.W.M.F :=
  haveI := AuxStruct101.fld_337
  aux_sym_4518 Finset.univ fun k => R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S k)) AuxStruct101.q (X k)

def q' : ℕ := Q ^ R.r' * R.q₀ ^ AuxStruct101.sc.n

def auxDef_7638 (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q') :
    R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q :=
  fun k => AuxStruct101.w.auxDef_6287 1 (X k) fun o => -AuxStruct101.w.algHomDef_175 1 (aux_sym_7894 (R.auxDef_8728 k)) o

def aux_sym_4146 (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q') : AuxStruct101.w.W.M.F :=
  aux_sym_9505 AuxStruct101.w.W fun o => fun k => R.auxDef_7638 X aux_sym_7894 k o

def logCardDef_2 : ℝ := Fintype.card R.AuxStruct203 * Fintype.card AuxStruct101.w.D * Real.log AuxStruct101.q

def aux_sym_4354 (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q') : AuxStruct101.w.W.M.F :=
  aux_sym_9505 AuxStruct101.w.W fun o => ((fun b => zmodDef_268 (AuxStruct101.w.aux_decl_33 1) (Q ^ R.r') (AuxStruct101.w.algHomDef_175 1 (aux_sym_7894 b) o)), fun k => R.auxDef_7638 X aux_sym_7894 k o)

end AuxNs3715

namespace AuxNs3715

variable (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)

instance h_step_46020 : NeZero R.q' := ⟨by
  unfold q'; exact mul_ne_zero (pow_ne_zero _ R.prime_fld.ne_zero) (pow_ne_zero _ R.prime_fld_3.ne_zero)⟩


def aux_sym_910 : Finset (aux_sym_360 L) := R.supp.filter fun p => K₀ < (p.1.P : ℕ)

def finsetDef_428 : Finset (aux_sym_360 L) := R.supp.filter fun p => (p.1.P : ℕ) = Q



def auxDef_2135 (p : aux_sym_360 L) (hp : p ∈ R.supp) (v : Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L) (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q)
    (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q') : AuxStruct101.w.W.M.F :=
  aux_sym_4518 Finset.univ (fun b => (R.aux_decl_367 p hp).A • R.ℛ.aux_sym_3555 ((R.aux_decl_367 p hp).aux_sym_8338 (v b)) R.q' (aux_sym_7894 b)) ⊞₂
    (AuxStruct101.aux_sym_2818 p).toNNReal • R.aux_sym_4146 X aux_sym_7894

def aux_sym_4493 (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q') : AuxStruct101.w.W.M.F :=
  AuxStruct101.aux_sym_2363.toNNReal • R.aux_sym_4354 X aux_sym_7894

def finsetSumDef_23 (p : aux_sym_360 L) (hp : p ∈ R.supp) (b : Fin AuxStruct101.I) : AuxNs3964.AuxNs2220 L := fun τ j =>
  ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b), (R.aux_decl_367 p hp).flat AuxStruct101.a₀ (R.S k) τ j

def auxDef_12946 (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q') : Prop :=
  haveI := AuxStruct101.fld_337
  AuxNs2909 fun o => ((fun k => X k o), fun b => aux_sym_7894 b o)

end AuxNs3715

namespace AuxNs3715

variable (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)

def aux_sym_4293 : Finset R.supp := R.supp.attach.filter fun p => K₀ < (p.1.1.P : ℕ)

def finsetDef_14 : Finset R.supp := R.supp.attach.filter fun p => (p.1.1.P : ℕ) = Q

abbrev L' (p : R.supp) : AuxNs3964 L := R.aux_decl_367 p.1 p.2

end AuxNs3715

end aux_sym_10207
