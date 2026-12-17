import Proofs.NumberField.NumberFieldZmodDistDefs2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)

def aux_sym_5225 (F : Type) [Field F] [NumberField F] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def aux_decl_476 {A : AuxStruct6} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z)
    (s : A.AuxStruct4) (Q : ℕ) : A.M.F :=
  C.E.aux_sym_347 ((s : A.F), (Q : A.F))

structure ZmodDistLogStruct3 (A : AuxStruct6) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.AuxStruct209 k R H N z) (s : A.AuxStruct4) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.AuxNs1526 (aux_decl_476 C s Q) ∧ aux_sym_10033.AuxNs2652 (aux_decl_476 C s Q) (k * R)
  aux_sym_5421 : ∀ {k R H N z} (C : A.AuxStruct209 k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.AuxStruct4) (y : A.M.F),
      A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.AuxStruct4) ^ m) → 2 * house (s : A.F) ≤
        ((q : ℕ) : ℝ) ^ m →
    A.logDef_120 q ((A.aux_sym_68 q).aux_sym_344 y) (aux_decl_476 C s (q ^ m)) ≤ ∑ v, A.logDef_120 q ((A.aux_sym_68 q).aux_sym_344 y) (z v) +
      m * Real.log (q : ℕ) * (aux_sym_2804 (aux_decl_476 C s (q ^ m)).aux_sym_2728 *
          (∑ v, aux_sym_2804 (z v).aux_sym_2728 - aux_sym_2804 (aux_decl_476 C s (q ^ m)).aux_sym_2728)) +
      (k + 1) * logDef_7 c k R H + (k * R : ℝ) ^ 2 * aux_sym_5225 A.F
  red : ∀ {k R H N z} (C : A.AuxStruct209 k R H N z), ∃ (f : A.aux_sym_7730 → ℝ) (g : Nat.Primes → ℝ), A.AuxNs1162 f g ∧
    aux_sym_2669 g (2 * (k * R) * (∑ v, A.D (z v) + aux_sym_10964 c k R H)) ∧
        ∀ (P : A.aux_sym_7730) (s : A.AuxStruct4) (Q : ℕ) (σ : AuxNs265 P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : AuxNs265 P.1) → Q * σ = P.2 s →
          (∀ v, IsUnit (σ - (N v : AuxNs265 P.1))) →
      dist (A.auxDef_6224 P (aux_decl_476 C s Q))
        (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (z v)) (auxDef_5373 σ)) ^ 2 ≤
                 4 * (k * R) * f P

def numberFieldDef_224 : Prop := ∀ (A₀ : aux_sym_279) (d₀ : AuxNs273 A₀) (F : Type) [Field F] [NumberField F],
    matrixDef_145 A₀ →
  ∃ (B : AuxNs4244 A₀ F) (dg : NumberFieldMatrixLogStruct d₀ B), ZmodDistLogStruct3 ⟨F, A₀, d₀, B, dg⟩ 2000

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
