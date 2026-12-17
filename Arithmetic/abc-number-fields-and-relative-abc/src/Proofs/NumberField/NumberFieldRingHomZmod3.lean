import Proofs.NumberField.NumberFieldMatrixLog10

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

def AuxNs5047 : Prop :=
  ∀ (A : AuxStruct6) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z) (π : A.aux_sym_7730),
    2 * H < (π.1 : ℕ) → (∃ E' : aux_sym_10033.AuxStruct29 (A.A₀.res π.1).M k, C.E.AuxNs3959 π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))

def AuxNs4341 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (P : Nat.Primes) (s : Finset (A.AuxStruct4 →+* AuxNs265 P))
    (E' : (A.AuxStruct4 →+* AuxNs265 P) → aux_sym_10033.AuxStruct29 (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.AuxNs3959 ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) ≤ aux_sym_3844.aux_sym_6360 ((E' τ).aux_decl_973 e)) ∧
    ∑ τ ∈ s, (aux_sym_3844.aux_sym_6360 ((E' τ).aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) ≤
      A.dim * (A.B.matrixEnnrealNnrealDef_2 P (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R e))
        ((⊤ : A.M.Sub (Fin e)).aux_sym_6126 (AuxNs6798.lam E.z E.R))).toReal

def AuxNs2286 : Prop :=
  ∀ (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (π : A.aux_sym_7730) (E' : aux_sym_10033.AuxStruct29 (A.A₀.res π.1).M k) (s : A.AuxStruct4), E.AuxNs3959 π E' →
    E'.aux_sym_10349 (Pair.aux_sym_81 π s, 1) →
    dist (A.auxDef_6224 π (E.aux_sym_347 ((s : A.F), 1))) (E'.aux_sym_347 (Pair.aux_sym_81 π s, 1)) ^ 2 ≤
      4 * E.aux_sym_5734 * ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 ((E'.aux_decl_973 (j + 1))) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (j + 1)))

def AuxNs4662 : Prop :=
  ∀ (A : AuxStruct6) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z) (π : A.aux_sym_7730)
    (E' : aux_sym_10033.AuxStruct29 (A.A₀.res π.1).M k) (s : A.AuxStruct4), C.E.AuxNs3959 π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.aux_sym_10349 (Pair.aux_sym_81 π s, 1) →
    aux_decl_254 π.1 (fun v => algHomZmodDef_7 (N v : ZMod π.1)) (fun v => A.auxDef_6224 π (z v)) (auxDef_5373 (π.2 s)) =
      E'.aux_sym_347 (Pair.aux_sym_81 π s, 1)

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
