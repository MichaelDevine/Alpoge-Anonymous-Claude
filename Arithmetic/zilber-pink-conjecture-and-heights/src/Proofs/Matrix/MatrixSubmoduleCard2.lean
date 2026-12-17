module

public import Proofs.Measure.MeasureMatrixSubmoduleIff2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6161
open AuxStruct26
universe u
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {𝒰 : Set (M.Sub Unit)}

def AuxNs285 (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R)
    (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ aux_sym_47 M.W k x = 0 ∧ aux_sym_47 M.W p x = y

private theorem aux_iff_lem_161 {α β : Type} {f : α → M.W} {g : β → M.W} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

theorem AuxNs285.gen {U} (hU : U ∈ 𝒰) : AuxNs285 𝒰 U :=
  ⟨Unit, Empty, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => by
    simp; exact ⟨fun h _ => h, (· ())⟩⟩

theorem AuxNs285.aux_decl_417 : AuxNs285 𝒰 (⊥ : M.Sub ι) :=
  ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, 0, 0, (·.elim), fun y => by
    simp [eq_comm]⟩

theorem AuxNs285.map (t : Matrix κ ι R) {A : M.Sub ι} (h : AuxNs285 𝒰 A) : AuxNs285 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  exact ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => by
    simp [hA, aux_sym_10662, and_assoc]⟩

theorem AuxNs285.aux_sym_254 (t : Matrix κ ι R) {B : M.Sub κ} (h : AuxNs285 𝒰 B) : AuxNs285 𝒰 (B.aux_sym_254 t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨n ⊕ ι, m ⊕ κ, inferInstance, inferInstance, Sum.elim U fun _ => ⊤,
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols p (-t)), aux_sym_10991 R Sum.inr,
    Sum.forall.2 ⟨hU, fun _ => .inr rfl⟩, fun y => ?_⟩
  simp only [Sub.iff_of_matrix_lem, hB, aux_sym_7577, aux_sym_573, aux_sym_2933, aux_sym_7709, add_zero,
    add_neg_eq_zero, aux_eq_lem_8387, aux_iff_lem_161, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Sub.aux_eq_lem_252, Submodule.mem_top, implies_true, and_true]
  constructor
  · rintro ⟨x, hx, hk, hp⟩
    exact ⟨Sum.elim x y, hx, ⟨hk, hp⟩, Sum.elim_comp_inr _ _⟩
  · rintro ⟨w, hw, ⟨hk, hp⟩, rfl⟩
    exact ⟨_, hw, hk, hp⟩

theorem AuxNs285.aux_decl_213 {A B : M.Sub ι} (h : AuxNs285 𝒰 A) (h' : AuxNs285 𝒰 B) : AuxNs285 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'), Matrix.fromCols p p',
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.aux_eq_lem_241, Submodule.mem_sup, hA, hB, aux_sym_7577, aux_sym_573, aux_sym_2933, add_zero,
    zero_add, aux_iff_lem_161, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, hw, hk, rfl⟩, _, ⟨_, hw', hk', rfl⟩, rfl⟩

theorem AuxNs285.aux_decl_208 {A B : M.Sub ι} (h : AuxNs285 𝒰 A) (h' : AuxNs285 𝒰 B) : AuxNs285 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'))
      (Matrix.fromCols p (-p')), Matrix.fromCols p 0, Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.aux_eq_lem_33, Submodule.mem_inf, hA, hB, aux_sym_7577, aux_sym_573, aux_sym_2933, aux_sym_7709,
    add_zero, zero_add, add_neg_eq_zero, aux_iff_lem_161, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', hp⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, hp.symm⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, hw, hk, rfl⟩, _, hw', hk', hp.symm⟩

theorem aux_lem_29830 {A : M.Sub ι} (h : AuxNs457 𝒰 ι A) : AuxNs285 𝒰 A := by
  induction h with
  | gen hU => exact AuxNs285.gen hU
  | bot => exact AuxNs285.aux_decl_417
  | inf _ _ ha hb => exact ha.aux_decl_208 hb
  | sup _ _ ha hb => exact ha.aux_decl_213 hb
  | map t _ ha => exact ha.map t
  | comap t _ hb => exact hb.aux_sym_254 t

theorem AuxNs285.fin {A : M.Sub ι} (h : AuxNs285 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.aux_decl_151 U ⊓ Sub.aux_sym_254 k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let e := Fintype.equivFin n
  let e' := Fintype.equivFin m
  let g : n → Unit × Fin (Fintype.card n) := fun j => ((), e j)
  refine ⟨_, _, U ∘ e.symm, aux_sym_10991 R e'.symm * k * aux_sym_10991 R g, p * aux_sym_10991 R g, fun j => hU _, ?_⟩
  ext y
  rw [hA, Sub.aux_sym_206]
  simp only [Sub.aux_eq_lem_33, Submodule.mem_inf, Sub.aux_sym_46, Sub.iff_of_matrix_lem, Sub.aux_eq_lem_65,
    Submodule.mem_bot, aux_sym_10662, aux_eq_lem_8387]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨fun q => x (e.symm q.2), ⟨fun j => hx _, by simp [g, Function.comp_def, hk]; rfl⟩,
      by simp [g, Function.comp_def]⟩
  · rintro ⟨z, ⟨hz, hk⟩, rfl⟩
    refine ⟨z ∘ g, fun j => by simpa [g] using hz (e j), funext fun j => ?_, rfl⟩
    simpa using congrFun hk (e' j)

end aux_sym_4249.AuxNs6161
