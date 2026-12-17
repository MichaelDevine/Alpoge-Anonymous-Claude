module
public import Proofs.General.AlgHomOption
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly106
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEqZero6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open MvPolynomial Module aux_sym_5167.V.aux_sym_7037

variable (S : AuxNs1802) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem aux_mem_lem_107 (aux_sym_6436 : Fin N × Fin (S.r + 1)) : y aux_sym_6436 ∈ gen (aux_sym_104 θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inr aux_sym_6436), rfl⟩

theorem aux_mem_lem_2130 (ia : Fin p × Fin S.ω.g) : algebraMap S.E C (lam ia) ∈ gen (aux_sym_104 θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inl ia), rfl⟩

theorem aux_sym_5914 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (t : S.k) :
    algebraMap S.k C t ∈ gen (aux_sym_104 θ lam y) := by
  have h_step_45799 : algebraMap S.k C θ ∈ gen (aux_sym_104 θ lam y) := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have ht : t ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have aux_sym_5060 : (IntermediateField.adjoin ℚ {θ}).map (IsScalarTower.toAlgHom ℚ S.k C) ≤ gen (aux_sym_104 θ lam y) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 h_step_45799)
  exact aux_sym_5060 ⟨t, ht, rfl⟩

def aux_sym_296 (j : Fin N) (l : Fin (S.r + 1)) : gen (aux_sym_104 θ lam y) := ⟨y (j, l), aux_mem_lem_107 S θ lam y (j, l)⟩

def algHomAevalSumDef (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : C :=
  (n j : C)⁻¹ * ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m)) (S.ω.c a (o j) l)

theorem mem_of_intermediate_field_lem_21 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : algHomAevalSumDef S lam y n o j i l ∈ gen (aux_sym_104 θ lam y) := by
  refine mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun a _ => mul_mem (aux_mem_lem_2130 S θ lam y _) ?_)
  exact AuxNs4535.aux_sym_8037 (gen (aux_sym_104 θ lam y)).toSubalgebra (aux_sym_5914 S θ lam y hθ)
    (fun m => aux_mem_lem_107 S θ lam y (j, m)) _

def coeff (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N)
    (i : Fin p) (l : Fin (S.r + 1)) : gen (aux_sym_104 θ lam y) :=
  ⟨algHomAevalSumDef S lam y n o j i l, mem_of_intermediate_field_lem_21 S θ lam y hθ n o j i l⟩

def aux_sym_14 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j₀ : Fin N) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (J : Fin d → Fin p) : gen (aux_sym_104 θ lam y) :=
  (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * aux_sym_1508 t (aux_sym_296 S θ lam y j₀ l)).det

end AuxNs3019.AuxNs3294.AuxNs6077
