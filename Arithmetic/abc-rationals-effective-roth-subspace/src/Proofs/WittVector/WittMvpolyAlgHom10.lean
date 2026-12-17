import Proofs.WittVector.WittMvpolyIdeal13

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def auxDef_4983 : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0

def auxDef_12283 (p n : ℕ) (e : ℝ) : Set (aux_sym_87 (auxDef_9200 n)) := {a | aux_sym_377 p 1 a = e}

def auxDef_8923 (p n : ℕ) (e ν : ℝ) : Set (aux_sym_87 (auxDef_9200 n)) := {a | aux_sym_377 p 1 a = e ∧ aux_sym_377 p auxDef_4983 a < ν}

def wittAlgHomPrimeDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (aux_sym_1256.aux_sym_7932 p)),
      (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n),
        Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)), Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 γ →
        σ Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 γ) ∧
      ∀ (t : ℝ) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)),
        Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 0) t →
        σ Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) t

def primeDef_118 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * finsetSumDef_6 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (auxDef_8923 p n e ν).ncard < (auxDef_12283 p n e).ncard

end aux_sym_4781.AuxNs6450
