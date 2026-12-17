module
public import Proofs.MvPolynomial.MvpolySubalgebraFinset

@[expose] public section

namespace aux_sym_5167.V.aux_sym_388

open aux_sym_4157 MvPolynomial

def mvpolySubalgebraAevalDef : Prop :=
  ∀ (P : Pair) (A : Subalgebra ℚ P.K), A.FG →
    ∃ g : MvPolynomial (Fin (P.M + 1)) ℚ, aeval P.x g ≠ 0 ∧ A ≤ P.aux_decl_45 g

def mvpolyAevalDef_70 : Prop :=
  ∀ (P : Pair) (g h : MvPolynomial (Fin (P.M + 1)) ℚ), aeval P.x (g * h) ≠ 0 → P.aux_decl_45 g ≤ P.aux_decl_45 (g * h)

def mvpolyAlgHomDef_6 : Prop :=
  ∀ (P : Pair) (g : MvPolynomial (Fin (P.M + 1)) ℚ) (F : Type) [Field F] [CharZero F] (φ ψ : P.aux_decl_45 g →ₐ[ℚ] F),
    (∀ i, φ ⟨P.x i, P.mem_of_mvpoly_lem_30 g i⟩ = ψ ⟨P.x i, P.mem_of_mvpoly_lem_30 g i⟩) → φ = ψ

def auxDef_13192 : Prop :=
  ∀ (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) (U V : P.AuxNs5284 f), U.A ≤ V.A →
    ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.numberFieldFinrankAlgHomDef_32 m k U d ε err → P.numberFieldFinrankAlgHomDef_32 m k V d ε err

def intermediateFieldDef_58 : Prop :=
  ∀ (P : Pair) (r : Fin P.n → P.K), AlgebraicIndependent ℚ r →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range r)) P.K

def intermediateFieldMvpolyAevalDef_10 : Prop :=
  ∀ (P : Pair) {N : ℕ} (f : Fin (N + 1) → P.K), f 0 ≠ 0 →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i : Fin N => f i.succ / f 0)) P.K →
    ∃ (g : MvPolynomial (Fin (P.M + 1)) ℚ) (D : ℕ) (a : Fin (P.M + 1) → Fin (D + 1) → MvPolynomial (Fin N) ℚ),
      aeval P.x g ≠ 0 ∧ (∀ i, f i ∈ P.aux_decl_45 g) ∧ (f 0)⁻¹ ∈ P.aux_decl_45 g ∧
      (∀ i e, (a i e).totalDegree ≤ D) ∧
      (∀ i, (aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)))⁻¹ ∈ P.aux_decl_45 g) ∧
      (∀ i, aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)) ≠ 0) ∧
      ∀ i, ∑ e : Fin (D + 1), aeval (fun j : Fin N => f j.succ / f 0) (a i e) * P.x i ^ (e : ℕ) = 0

end aux_sym_5167.V.aux_sym_388
