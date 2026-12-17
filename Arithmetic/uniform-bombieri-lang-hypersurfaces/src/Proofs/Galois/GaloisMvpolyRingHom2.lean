import Proofs.MvPolynomial.MvpolyLaurentRingHom2

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.Cone

def symm {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) (n : ℕ) (k : Fin n) : R :=
  (Finset.univ.val.map a).esymm (k + 1) ^ (n.factorial / (k + 1))

def auxDef_214 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [Nonempty ι] (a : ι → L) (n : ℕ), Fintype.card ι ≤ n →
  (∀ O : ValuationSubring L, (∀ i, ∃ k, O.valuation (a i) ^ n.factorial ≤ O.valuation (symm a n k)) ∧
    ∀ k, ∃ i, O.valuation (symm a n k) ≤ O.valuation (a i) ^ n.factorial) ∧
  ∀ (K : Type) [Field K] [Algebra K L] [IsGalois K L], (∀ σ : L ≃ₐ[K] L, ∃ e : ι ≃ ι, σ ∘ a = a ∘ e) →
    ∀ k, symm a n k ∈ (algebraMap K L).range

namespace System
variable (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)

def auxDef_6842 (i : ι) (p : Fin Q.N) : R := if p ∈ Q.aux_sym_8326 then z i p ^ (Q.W / (Q.wt p).toNat) else 0
def aux_sym_308 (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) : R :=
  p.1.elim 1 (z i) * p.2.elim 1 fun l => aeval (z i) (Q.δ (S i) l)
def aux_sym_373 (t : ι → Fin Q.N) : R := ∏ i, Q.auxDef_6842 z i (t i)
def den (t : ι × (ι → Fin Q.N)) : R := ∏ i ∈ Finset.univ.erase t.1, Q.auxDef_6842 z i (t.2 i)
def aux_sym_8494 (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) : R := ∏ i, Q.aux_sym_308 S z i (t i)
def aux_decl_173 (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) : R :=
  aeval (z t.1.1) (Q.δ (S t.1.1) t.1.2) * ∏ i ∈ Finset.univ.erase t.1.1, Q.aux_sym_308 S z i (t.2 i)

end System

def auxDef_166 : Prop := ∀ (Q : System) (L ι : Type) [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
  (S : ι → Fin Q.r) (z : ι → Fin Q.N → L) (x : Fin Q.N → L), Q.AuxNs263 → Q.aux_decl_954 x →
  Q.aux_sym_4531 x = Set.range (fun i => (S i, z i)) → (∃ t, Q.aux_sym_373 z t ≠ 0) ∧ (∃ t, Q.den z t ≠ 0) ∧ (∃ t, Q.aux_decl_173 S z t ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ t, ∃ t', O.valuation (Q.aux_decl_173 S z t) ≤ O.valuation (Q.aux_sym_8494 S z t')) ∧
      (∀ a, Q.AuxNs1162 x O a ↔ ∀ t', ∃ t, O.valuation (a ^ Q.W * Q.den z t') ≤ O.valuation (Q.aux_sym_373 z t)) ∧
      (Q.aux_sym_8606 x O ↔ ∃ t', ∀ t, O.valuation (Q.aux_sym_8494 S z t) ≤ O.valuation (Q.aux_decl_173 S z t'))

def ringHomSubalgebraFinsetDef : Prop := ∀ (Q : System) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin Q.N → K), Q.AuxNs263 →
  Q.aux_decl_954 x → (Q.aux_sym_4531 x).Finite ∧ ∃ T : Finset K, ∀ R : Subalgebra ℚ K, (T : Set K) ⊆ R → ∃ (x' : Fin Q.N → R)
    (z : Q.aux_sym_4531 x → Fin Q.N → R), (∀ p, (x' p : K) = x p) ∧ (∀ i p, (z i p : K) = i.1.2 p) ∧
      ∀ (L : Type) [Field L] (ρ : R →+* L), Q.aux_decl_954 (ρ ∘ x') ∧ Q.aux_sym_4531 (ρ ∘ x') = Set.range fun i => (i.1.1, ρ ∘ z i)

def ringHomAlgHomSubalgebraDef : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [Algebra.IsAlgebraic K L] (T₀ : Finset K) (T : Finset L), ∃ (R₀ : Subalgebra ℚ K) (R : Subalgebra ℚ L) (j : R₀ →+* R),
    R₀.FG ∧ (T₀ : Set K) ⊆ R₀ ∧ (T : Set L) ⊆ R ∧ (∀ a, (j a : L) = algebraMap K L a) ∧
      ∀ (M : Type) [Field M] [IsAlgClosed M] (ρ₀ : R₀ →+* M), ∃ ρ : R →+* M, ρ.comp j = ρ₀

def ringHomComapDef_2 : Prop := ∀ (Q : System) (L M : Type) [Field L] [Field M] (ρ : L →+* M) (x : Fin Q.N → L),
  (Q.aux_decl_954 (ρ ∘ x) ↔ Q.aux_decl_954 x) ∧ (∀ z ∈ Q.aux_sym_4531 x, (z.1, ρ ∘ z.2) ∈ Q.aux_sym_4531 (ρ ∘ x)) ∧
  (Q.AuxNs55 x → Q.AuxNs55 (ρ ∘ x) ∧ (Q.aux_sym_4531 (ρ ∘ x)).encard = (Q.aux_sym_4531 x).encard ∧ ∀ O : ValuationSubring M,
    (∀ a, Q.AuxNs1162 (ρ ∘ x) O (ρ a) ↔ Q.AuxNs1162 x (O.comap ρ) a) ∧ (Q.aux_sym_8606 (ρ ∘ x) O ↔ Q.aux_sym_8606 x (O.comap ρ)))

def auxDef_13714 : Prop := AuxNs3968.AuxNs3282 → ringHomSubalgebraFinsetDef
def auxDef_5915 : Prop := auxDef_214 → auxDef_166 → ringHomSubalgebraFinsetDef → ringHomAlgHomSubalgebraDef → ringHomComapDef_2 → AuxNs3968.algHomSubalgebraDef_2

end aux_sym_5167.aux_sym_7962.Cone
