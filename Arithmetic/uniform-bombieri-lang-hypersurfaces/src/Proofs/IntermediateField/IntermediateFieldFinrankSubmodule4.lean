module
public import Proofs.Scheme.SchemeSheafNumberField2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs2915
open aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs4790 aux_sym_5167.V Module

variable {k : Type} [Field k] {V : AuxNs4790 k}

variable (A : V.AuxNs84)

theorem aux_lem_4811 (m : ℕ) : A.AuxNs6166 m 0 := fun x => by
  rw [zero_mul]
  exact (aux_sym_5398 x).zero_mem

theorem aux_lem_32507 {m : ℕ} {f g : V.K} (hf : A.AuxNs6166 m f) (hg : A.AuxNs6166 m g) : A.AuxNs6166 m (f + g) := fun x => by
  rw [add_mul]
  exact (aux_sym_5398 x).add_mem (hf x) (hg x)

theorem aux_lem_31436 {m : ℕ} (c : k) {f : V.K} (hf : A.AuxNs6166 m f) : A.AuxNs6166 m (c • f) := fun x => by
  rw [Algebra.smul_def, mul_assoc]
  exact (aux_sym_5398 x).mul_mem (alg_hom_lem_211 x c) (hf x)

theorem aux_lem_19442 {m m' : ℕ} {f g : V.K} (hf : A.AuxNs6166 m f) (hg : A.AuxNs6166 m' g) :
    A.AuxNs6166 (m + m') (f * g) := fun x => by
  rw [pow_add, mul_mul_mul_comm]
  exact (aux_sym_5398 x).mul_mem (hf x) (hg x)

def aux_decl_58 (m : ℕ) : Submodule k V.K where
  carrier := {f | A.AuxNs6166 m f}
  add_mem' := aux_lem_32507 A
  zero_mem' := aux_lem_4811 A m
  smul_mem' c _ hf := aux_lem_31436 A c hf

theorem submodule_eq_lem_36 (m : ℕ) : Submodule.span k {f | A.AuxNs6166 m f} = aux_decl_58 A m :=
  Submodule.span_eq (aux_decl_58 A m)

theorem aux_ne_zero_lem_487 (hA : A.AuxNs6264) : ∃ m, 0 < m ∧ ∃ f, f ≠ 0 ∧ A.AuxNs6166 m f := by
  obtain ⟨c, hc, h_step_25427⟩ := hA
  obtain ⟨m, hm, hm1⟩ := (h_step_25427.and_eventually (Filter.eventually_ge_atTop 1)).exists
  have aux_sym_5406 : (1 : ℝ) ≤ (m : ℝ) ^ V.dim := one_le_pow₀ (by exact_mod_cast hm1)
  have hpos : (0 : ℝ) < finrank k (Submodule.span k {f | A.AuxNs6166 m f}) :=
    lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le one_pos aux_sym_5406)) hm
  rw [submodule_eq_lem_36] at hpos
  have aux_sym_8036 : aux_decl_58 A m ≠ ⊥ := fun h => by
    rw [h, finrank_bot, Nat.cast_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, aux_sym_706⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
  exact ⟨m, hm1, f, aux_sym_706, hf⟩

def intermediateFieldDef_55 : IntermediateField k V.K :=
  IntermediateField.adjoin k {f | ∃ m, 0 < m ∧ ∃ s s', A.AuxNs6166 m s ∧ A.AuxNs6166 m s' ∧ s' ≠ 0 ∧ f = s / s'}

theorem aux_mem_lem_154 {m : ℕ} (hm : 0 < m) {s s' : V.K} (hs : A.AuxNs6166 m s) (hs' : A.AuxNs6166 m s')
    (h0 : s' ≠ 0) : s / s' ∈ intermediateFieldDef_55 A :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, s, s', hs, hs', h0, rfl⟩

end aux_sym_5167.AuxNs416.AuxNs2915
