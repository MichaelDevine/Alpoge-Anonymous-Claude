module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExt

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs2622
open CoreArithmeticNs170
universe u
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] {𝒰 : Set (M.Sub Unit)}

def PolynomialRingsNs74 (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R) (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ arithmeticAction M.W k x = 0 ∧ arithmeticAction M.W p x = y

private theorem core_arithmetic_iff_lem_94 {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem PolynomialRingsNs74.gen {U} (hU : U ∈ 𝒰) : PolynomialRingsNs74 𝒰 U := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => ?_⟩
  simp only [matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248]
  exact ⟨fun hy => ⟨y, fun _ => hy, trivial, rfl⟩, fun ⟨x, hx, _, e⟩ => e ▸ hx ()⟩

theorem PolynomialRingsNs74.IsWittSubspaceLePred2 : PolynomialRingsNs74 𝒰 (⊥ : M.Sub ι) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => ⊤, 0, 0, fun _ => .inr rfl, fun y => ?_⟩
  simp only [matrix_eq_zero_lem_84]
  exact ⟨fun hy => ⟨0, fun _ => trivial, trivial, hy.symm⟩, fun ⟨_, _, _, e⟩ => e.symm⟩

theorem PolynomialRingsNs74.map (t : Matrix κ ι R) {A : M.Sub ι} (h : PolynomialRingsNs74 𝒰 A) : PolynomialRingsNs74 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  refine ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => ?_⟩
  simp only [Sub.polynomial_rings_iff_lem_6, hA, core_arithmetic_eq_lem_24950]
  exact ⟨fun ⟨_, ⟨x, hx, hk, e⟩, e'⟩ => ⟨x, hx, hk, e ▸ e'⟩, fun ⟨x, hx, hk, e⟩ => ⟨_, ⟨x, hx, hk, rfl⟩, e⟩⟩

theorem PolynomialRingsNs74.tensorLiouvilleDef_10 (t : Matrix κ ι R) {B : M.Sub κ} (h : PolynomialRingsNs74 𝒰 B) : PolynomialRingsNs74 𝒰 (B.tensorLiouvilleDef_10 t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨ι ⊕ n, m ⊕ κ, inferInstance, inferInstance, Sum.elim (fun _ => ⊤) U, Matrix.fromBlocks 0 k (-t) p,
    IsCoreArithmeticExistsPred526 R Sum.inl, Sum.forall.2 ⟨fun _ => .inr rfl, hU⟩, fun y => ?_⟩
  simp only [Sub.matrix_linear_iff_of_matrix_lem, hB, matrix_eq_lem_1444, matrix_eq_zero_lem_84, zero_add, polynomial_rings_eq_lem_5172, matrix_linear_eq_lem_7196, core_arithmetic_iff_lem_94,
    neg_add_eq_zero]
  exact ⟨fun ⟨x, hx, hk, e⟩ => ⟨Sum.elim y x, Sum.forall.2 ⟨fun _ => trivial, hx⟩, ⟨hk, e.symm⟩, rfl⟩,
    fun ⟨x, hx, ⟨hk, e⟩, e'⟩ => ⟨_, fun j => hx (.inr j), hk, e' ▸ e.symm⟩⟩

theorem PolynomialRingsNs74.abs_eq_lem_14 {A B : M.Sub ι} (h : PolynomialRingsNs74 𝒰 A) (h' : PolynomialRingsNs74 𝒰 B) : PolynomialRingsNs74 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U', Matrix.fromBlocks k 0 0 k',
    Matrix.fromCols p p', Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.matrix_linear_eq_lem_200, Submodule.mem_sup, hA, hB, matrix_eq_lem_1444, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add, add_zero,
    core_arithmetic_iff_lem_94]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩

theorem PolynomialRingsNs74.convex_measure_prop_lem_8 {A B : M.Sub ι} (h : PolynomialRingsNs74 𝒰 A) (h' : PolynomialRingsNs74 𝒰 B) : PolynomialRingsNs74 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromBlocks k 0 0 k') (Matrix.fromCols (-p) p'), Matrix.fromCols p 0,
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, hA, hB, matrix_eq_lem_2080, matrix_eq_lem_1444, matrix_eq_lem_122, matrix_eq_zero_lem_84, polynomial_rings_eq_lem_5172,
    zero_add, add_zero, core_arithmetic_iff_lem_94, neg_add_eq_zero]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩

theorem matrix_abs_exists_lem_24 {A : M.Sub ι} (h : ConvexMeasureNs104 𝒰 ι A) : PolynomialRingsNs74 𝒰 A := by
  induction h with
  | gen hU => exact .gen hU
  | bot => exact .IsWittSubspaceLePred2
  | inf _ _ a b => exact a.convex_measure_prop_lem_8 b
  | sup _ _ a b => exact a.abs_eq_lem_14 b
  | map t _ a => exact a.map t
  | comap t _ a => exact a.tensorLiouvilleDef_10 t

theorem PolynomialRingsNs74.fin {A : M.Sub ι} (h : PolynomialRingsNs74 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.coreArithmeticDef_34 U ⊓ Sub.tensorLiouvilleDef_10 k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let a := (Fintype.equivFin n).symm
  let b := (Fintype.equivFin m).symm
  let e : Unit × Fin (Fintype.card n) ≃ n := (Equiv.uniqueProd _ _).trans a
  refine ⟨_, _, U ∘ a, k.submatrix b e, p.submatrix id e, fun j => hU _, Sub.ext fun y => ?_⟩
  have kernel : ∀ z : m → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
    ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
  simp only [hA, Sub.polynomial_rings_iff_lem_6, Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Sub.matrix_linear_iff_lem_6, Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_eq_of_matrix_lem_92, Sub.matrix_eq_lem_10,
    Submodule.mem_bot, kernel, Function.comp_id]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    have back : (x ∘ e) ∘ e.symm = x := funext fun j => congrArg x (e.apply_symm_apply j)
    exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
  · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
    refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
    exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)

end PlacedTensorLiouville.MatrixLinearNs2622
