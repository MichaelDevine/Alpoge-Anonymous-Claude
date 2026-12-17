module

public import Proofs.Measure.MeasureMatrixSubmoduleIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6161
open AuxStruct26
universe u
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] {𝒰 : Set (M.Sub Unit)}

def AuxNs285 (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R) (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ aux_sym_47 M.W k x = 0 ∧ aux_sym_47 M.W p x = y

private theorem aux_iff_lem_161 {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem AuxNs285.gen {U} (hU : U ∈ 𝒰) : AuxNs285 𝒰 U := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => ?_⟩
  simp only [aux_sym_2933, aux_sym_324]
  exact ⟨fun hy => ⟨y, fun _ => hy, trivial, rfl⟩, fun ⟨x, hx, _, e⟩ => e ▸ hx ()⟩

theorem AuxNs285.aux_decl_417 : AuxNs285 𝒰 (⊥ : M.Sub ι) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => ⊤, 0, 0, fun _ => .inr rfl, fun y => ?_⟩
  simp only [aux_sym_2933]
  exact ⟨fun hy => ⟨0, fun _ => trivial, trivial, hy.symm⟩, fun ⟨_, _, _, e⟩ => e.symm⟩

theorem AuxNs285.map (t : Matrix κ ι R) {A : M.Sub ι} (h : AuxNs285 𝒰 A) : AuxNs285 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  refine ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => ?_⟩
  simp only [Sub.aux_sym_206, hA, aux_sym_10662]
  exact ⟨fun ⟨_, ⟨x, hx, hk, e⟩, e'⟩ => ⟨x, hx, hk, e ▸ e'⟩, fun ⟨x, hx, hk, e⟩ => ⟨_, ⟨x, hx, hk, rfl⟩, e⟩⟩

theorem AuxNs285.aux_sym_254 (t : Matrix κ ι R) {B : M.Sub κ} (h : AuxNs285 𝒰 B) : AuxNs285 𝒰 (B.aux_sym_254 t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨ι ⊕ n, m ⊕ κ, inferInstance, inferInstance, Sum.elim (fun _ => ⊤) U, Matrix.fromBlocks 0 k (-t) p,
    aux_sym_10991 R Sum.inl, Sum.forall.2 ⟨fun _ => .inr rfl, hU⟩, fun y => ?_⟩
  simp only [Sub.iff_of_matrix_lem, hB, aux_sym_5362, aux_sym_2933, zero_add, aux_sym_7709, aux_eq_lem_8387, aux_iff_lem_161,
    neg_add_eq_zero]
  exact ⟨fun ⟨x, hx, hk, e⟩ => ⟨Sum.elim y x, Sum.forall.2 ⟨fun _ => trivial, hx⟩, ⟨hk, e.symm⟩, rfl⟩,
    fun ⟨x, hx, ⟨hk, e⟩, e'⟩ => ⟨_, fun j => hx (.inr j), hk, e' ▸ e.symm⟩⟩

theorem AuxNs285.aux_decl_213 {A B : M.Sub ι} (h : AuxNs285 𝒰 A) (h' : AuxNs285 𝒰 B) : AuxNs285 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U', Matrix.fromBlocks k 0 0 k',
    Matrix.fromCols p p', Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.aux_eq_lem_241, Submodule.mem_sup, hA, hB, aux_sym_5362, aux_sym_573, aux_sym_2933, zero_add, add_zero,
    aux_iff_lem_161]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩

theorem AuxNs285.aux_decl_208 {A B : M.Sub ι} (h : AuxNs285 𝒰 A) (h' : AuxNs285 𝒰 B) : AuxNs285 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromBlocks k 0 0 k') (Matrix.fromCols (-p) p'), Matrix.fromCols p 0,
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.aux_eq_lem_33, Submodule.mem_inf, hA, hB, aux_sym_7577, aux_sym_5362, aux_sym_573, aux_sym_2933, aux_sym_7709,
    zero_add, add_zero, aux_iff_lem_161, neg_add_eq_zero]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩

theorem aux_lem_29830 {A : M.Sub ι} (h : AuxNs457 𝒰 ι A) : AuxNs285 𝒰 A := by
  induction h with
  | gen hU => exact .gen hU
  | bot => exact .aux_decl_417
  | inf _ _ a b => exact a.aux_decl_208 b
  | sup _ _ a b => exact a.aux_decl_213 b
  | map t _ a => exact a.map t
  | comap t _ a => exact a.aux_sym_254 t

theorem AuxNs285.fin {A : M.Sub ι} (h : AuxNs285 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.aux_decl_151 U ⊓ Sub.aux_sym_254 k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let a := (Fintype.equivFin n).symm
  let b := (Fintype.equivFin m).symm
  let e : Unit × Fin (Fintype.card n) ≃ n := (Equiv.uniqueProd _ _).trans a
  refine ⟨_, _, U ∘ a, k.submatrix b e, p.submatrix id e, fun j => hU _, Sub.ext fun y => ?_⟩
  have kernel : ∀ z : m → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
    ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
  simp only [hA, Sub.aux_sym_206, Sub.aux_eq_lem_33, Submodule.mem_inf, Sub.aux_sym_46, Sub.iff_of_matrix_lem, aux_sym_831, Sub.aux_eq_lem_65,
    Submodule.mem_bot, kernel, Function.comp_id]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    have back : (x ∘ e) ∘ e.symm = x := funext fun j => congrArg x (e.apply_symm_apply j)
    exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
  · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
    refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
    exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)

end aux_sym_4249.AuxNs6161
