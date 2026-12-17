import Proofs.NumberField.NumberFieldMvpolyFinrank6
import Proofs.WittVector.WittMvpolyRingHom16

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

abbrev AuxNs4792 (r : ℕ) : Type := auxDef_13814 r

namespace AuxNs4792
variable {r : ℕ}
abbrev aux_sym_1845 : AuxNs4792 r := .inl 0
abbrev aux_decl_84 : AuxNs4792 r := .inl 1
abbrev beta : AuxNs4792 r := .inl 2
abbrev aux_sym_216 : AuxNs4792 r := .inl 3
abbrev zeta : AuxNs4792 r := .inl 4
abbrev auxDef_80 : AuxNs4792 r := .inl 5
abbrev aux_sym_5108 : AuxNs4792 r := .inl 6
abbrev lead : AuxNs4792 r := .inl 7
abbrev aux_sym_1180 : AuxNs4792 r := .inl 8
abbrev aux_sym_2686 : AuxNs4792 r := .inl 9
abbrev aux_decl_365 (j : Fin (r ^ 2 + 1)) : AuxNs4792 r := .inr j
end AuxNs4792

abbrev auxDef_994 (r m : ℕ) : AuxNs4792 r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def auxDef_7047 (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) : aux_sym_3628 p (Fin 5) (AuxStruct4 K (auxDef_994 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (aux_sym_3790 p (auxDef_994 r m) K) (ρ j)

def submoduleDef_98 (k : ℕ) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) : Submodule K (AuxStruct4 K (auxDef_994 r m)) :=
  aux_sym_8787 p K (m + 1) k (auxDef_7047 p K r m ρ)

def auxDef_8307 (y : AuxNs4792 r) : AuxStruct4 K (auxDef_994 r m) := aux_sym_2528 p (auxDef_994 r m) K (X y)

def auxDef_6697 : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)) :=
  ![aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845, aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84]

def wittMvpolyProdDef_2 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K) :=
  mvpolyDef_215 r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def wittMvpolyRingHomDef_2 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (AuxStruct4 K (auxDef_994 r m)) :=
  eval₂ (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (auxDef_6697 p K r m) G

def wittFinsetProdDef {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (AuxStruct4 K (auxDef_994 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 - WittVector.map C (θ w) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845)

end

def auxDef_3049 (q r : ℕ) (τ : AuxNs4792 r → ℝ) : ℝ :=
  max (τ AuxNs4792.aux_sym_1845) (max (τ AuxNs4792.aux_decl_84) ((r * τ AuxNs4792.beta + τ AuxNs4792.aux_sym_216) / q))

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
