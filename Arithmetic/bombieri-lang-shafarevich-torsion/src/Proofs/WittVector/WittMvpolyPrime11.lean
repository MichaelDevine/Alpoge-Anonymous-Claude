import Proofs.MvPolynomial.MvpolyPrimeCoprime
import Proofs.WittVector.WittMvpolySubmodule26

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_10288 aux_sym_2376 aux_sym_6459 auxDef_260 algHomDef_25 submoduleDef_14 AuxNs5244 mvpolyPrimeDef_26)

def wittPrimeDef_14 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n)), F ∈ submoduleDef_14 p (aux_sym_1256.aux_sym_7932 p) n k τ N →
  ∀ (x : auxDef_1121 ι Unit s → AuxNs265 p) (c : aux_sym_1256.aux_sym_7932 p),
    ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => WittVector.teichmuller p (c ^ aux_sym_6459 n k τ l) * x l) F = c ^ N * ev (aux_sym_1256.aux_sym_7932 p) _ x F

def primeCoeffDef : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n)) (x : auxDef_1121 ι Unit s → AuxNs265 p), (x aux_sym_6521).coeff 0 = 1 →
    ev (aux_sym_1256.aux_sym_7932 p) _ x (auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ E F) = ev (aux_sym_1256.aux_sym_7932 p) _ x F

def primeCoeffDef_10 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)) (x : auxDef_1121 ι Unit s → AuxNs265 p) (v : AuxNs265 p), 0 < n →
    (x aux_sym_6521).coeff 0 = 1 → v * x aux_sym_6521 = 1 →
    ev (aux_sym_1256.aux_sym_7932 p) _ x (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P) =
      ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => v ^ aux_sym_10288 n k τ l * x (Sum.inl l)) P

def primeDef_26 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)),
  algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 n k τ) E →
  ∀ (m : AuxNs265 p) (z' : auxDef_1121 ι Unit s → AuxNs265 p), m * z' aux_sym_6521 = 1 →
    ev (aux_sym_1256.aux_sym_7932 p) _ z' (auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ E (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P)) = 0 →
    ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => m ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) P = 0

def AuxNs5878 : Prop := AuxNs5244 → mvpolyPrimeDef_26 → wittPrimeDef_14 → primeCoeffDef → primeCoeffDef_10 → primeDef_26

end aux_sym_5167.aux_sym_10058.AuxNs5223
