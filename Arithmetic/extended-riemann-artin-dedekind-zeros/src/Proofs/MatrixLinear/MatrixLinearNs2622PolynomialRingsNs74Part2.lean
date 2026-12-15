module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs2622
open CoreArithmeticNs170
universe u
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {𝒰 : Set (M.Sub Unit)}

def PolynomialRingsNs74 (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R)
    (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ arithmeticAction M.W k x = 0 ∧ arithmeticAction M.W p x = y

private theorem core_arithmetic_iff_lem_94 {α β : Type} {f : α → M.W} {g : β → M.W} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

theorem PolynomialRingsNs74.gen {U} (hU : U ∈ 𝒰) : PolynomialRingsNs74 𝒰 U :=
  ⟨Unit, Empty, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => by
    simp; exact ⟨fun h _ => h, (· ())⟩⟩

theorem PolynomialRingsNs74.IsWittSubspaceLePred2 : PolynomialRingsNs74 𝒰 (⊥ : M.Sub ι) :=
  ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, 0, 0, (·.elim), fun y => by
    simp [eq_comm]⟩

theorem PolynomialRingsNs74.map (t : Matrix κ ι R) {A : M.Sub ι} (h : PolynomialRingsNs74 𝒰 A) : PolynomialRingsNs74 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  exact ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => by
    simp [hA, core_arithmetic_eq_lem_24950, and_assoc]⟩

theorem PolynomialRingsNs74.tensorLiouvilleDef_10 (t : Matrix κ ι R) {B : M.Sub κ} (h : PolynomialRingsNs74 𝒰 B) : PolynomialRingsNs74 𝒰 (B.tensorLiouvilleDef_10 t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨n ⊕ ι, m ⊕ κ, inferInstance, inferInstance, Sum.elim U fun _ => ⊤,
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols p (-t)), IsCoreArithmeticExistsPred526 R Sum.inr,
    Sum.forall.2 ⟨hU, fun _ => .inr rfl⟩, fun y => ?_⟩
  simp only [Sub.matrix_linear_iff_of_matrix_lem, hB, matrix_eq_lem_2080, matrix_eq_lem_122, matrix_eq_zero_lem_84, polynomial_rings_eq_lem_5172, add_zero,
    add_neg_eq_zero, matrix_linear_eq_lem_7196, core_arithmetic_iff_lem_94, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Sub.matrix_linear_eq_lem_212, Submodule.mem_top, implies_true, and_true]
  constructor
  · rintro ⟨x, hx, hk, hp⟩
    exact ⟨Sum.elim x y, hx, ⟨hk, hp⟩, Sum.elim_comp_inr _ _⟩
  · rintro ⟨w, hw, ⟨hk, hp⟩, rfl⟩
    exact ⟨_, hw, hk, hp⟩

theorem PolynomialRingsNs74.abs_eq_lem_14 {A B : M.Sub ι} (h : PolynomialRingsNs74 𝒰 A) (h' : PolynomialRingsNs74 𝒰 B) : PolynomialRingsNs74 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'), Matrix.fromCols p p',
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.matrix_linear_eq_lem_200, Submodule.mem_sup, hA, hB, matrix_eq_lem_2080, matrix_eq_lem_122, matrix_eq_zero_lem_84, add_zero,
    zero_add, core_arithmetic_iff_lem_94, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, hw, hk, rfl⟩, _, ⟨_, hw', hk', rfl⟩, rfl⟩

theorem PolynomialRingsNs74.convex_measure_prop_lem_8 {A B : M.Sub ι} (h : PolynomialRingsNs74 𝒰 A) (h' : PolynomialRingsNs74 𝒰 B) : PolynomialRingsNs74 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'))
      (Matrix.fromCols p (-p')), Matrix.fromCols p 0, Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, hA, hB, matrix_eq_lem_2080, matrix_eq_lem_122, matrix_eq_zero_lem_84, polynomial_rings_eq_lem_5172,
    add_zero, zero_add, add_neg_eq_zero, core_arithmetic_iff_lem_94, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', hp⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, hp.symm⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, hw, hk, rfl⟩, _, hw', hk', hp.symm⟩

theorem matrix_abs_exists_lem_24 {A : M.Sub ι} (h : ConvexMeasureNs104 𝒰 ι A) : PolynomialRingsNs74 𝒰 A := by
  induction h with
  | gen hU => exact PolynomialRingsNs74.gen hU
  | bot => exact PolynomialRingsNs74.IsWittSubspaceLePred2
  | inf _ _ ha hb => exact ha.convex_measure_prop_lem_8 hb
  | sup _ _ ha hb => exact ha.abs_eq_lem_14 hb
  | map t _ ha => exact ha.map t
  | comap t _ hb => exact hb.tensorLiouvilleDef_10 t

theorem PolynomialRingsNs74.fin {A : M.Sub ι} (h : PolynomialRingsNs74 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.coreArithmeticDef_34 U ⊓ Sub.tensorLiouvilleDef_10 k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let e := Fintype.equivFin n
  let e' := Fintype.equivFin m
  let g : n → Unit × Fin (Fintype.card n) := fun j => ((), e j)
  refine ⟨_, _, U ∘ e.symm, IsCoreArithmeticExistsPred526 R e'.symm * k * IsCoreArithmeticExistsPred526 R g, p * IsCoreArithmeticExistsPred526 R g, fun j => hU _, ?_⟩
  ext y
  rw [hA, Sub.polynomial_rings_iff_lem_6]
  simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, Sub.matrix_linear_iff_lem_6, Sub.matrix_linear_iff_of_matrix_lem, Sub.matrix_eq_lem_10,
    Submodule.mem_bot, core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_7196]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨fun q => x (e.symm q.2), ⟨fun j => hx _, by simp [g, Function.comp_def, hk]; rfl⟩,
      by simp [g, Function.comp_def]⟩
  · rintro ⟨z, ⟨hz, hk⟩, rfl⟩
    refine ⟨z ∘ g, fun j => by simpa [g] using hz (e j), funext fun j => ?_, rfl⟩
    simpa using congrFun hk (e' j)

end PlacedTensorLiouville.MatrixLinearNs2622
