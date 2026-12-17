module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def auxDef_14028 (R : ℕ) (i : Fin 3) : auxDef_7383 R := Sum.inl (Fin.castSucc (Fin.castSucc i))

def mvpolyAlgHomPrimeDef_2 (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Option (Fin 3) => n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_7383 R => n) :=
  aeval fun v => Option.elim v.1.1 ((mvpolyPrimeAevalDef_18 p n R F (Sum.inl 0)).coeff v.1.2)
    fun i => X (⟨(auxDef_14028 R i, v.1.2), v.2⟩ : aux_sym_384 (fun _ : auxDef_7383 R => n))

def optionDef_80 (d : ℕ) : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then (d : ℝ) else 1

def optionDef_119 : Option (Fin 3) → ℝ := fun l => if l = none then 1 else 0

def optionDef_31 : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then 1 else 0

def mvpolyPrimeOptionDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (E : ℝ),
    F.IsHomogeneous d → A ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 E →
    A ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittMvpolyPrimeDef_30 p n F) t →
    ∃ Q ∈ submoduleDef_85 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) (optionDef_80 d) E ⊓ submoduleDef_52 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_31 t,
      mvpolyAlgHomPrimeDef_2 p n R F Q = algHomPrimeDef_12 p n R A

def mvpolyPrimeOptionDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Option (Fin 3) => n)) (E : ℝ),
    1 ≤ d → F.IsHomogeneous d → E ≤ k →
    Q ∈ submoduleDef_85 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) (optionDef_80 d) E ⊓ submoduleDef_52 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_119 1 →
    mvpolyAlgHomPrimeDef_2 p n R F Q ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) * submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k

def mvpolyPrimeOptionDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Option (Fin 3) => n))
    (E lam s M : ℝ) (τ : auxDef_7383 R → ℝ), 1 ≤ d → F.IsHomogeneous d → 0 ≤ lam → M ≤ d * (1 + s) →
    τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    Q ∈ submoduleDef_85 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) (optionDef_80 d) E ⊓ submoduleDef_52 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_31 t ⊓ submoduleDef_41 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_119 1 →
    mvpolyAlgHomPrimeDef_2 p n R F Q ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 E ⊓
        submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) τ (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        submoduleDef_52 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (auxDef_5544 R) ((t : ℝ) - 1)

end aux_sym_5167.AuxNs191
