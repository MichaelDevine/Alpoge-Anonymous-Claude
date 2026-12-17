module
public import Proofs.MvPolynomial.MvpolyLinearMapIdeal
public import Mathlib.RingTheory.Localization.BaseChange

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def submonoidDef_10 (y : ι → K) (c : ι) : Submonoid (aux_sym_7565 B y c) :=
  Submonoid.closure (Set.range fun a => (⟨y a / y c, aux_mem_lem_2352 y a c⟩ : aux_sym_7565 B y c))

private theorem aux_mem_lem_2714 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) {z : K}
    (hz : z ∈ aux_sym_2624 B y) : ∃ s ∈ submonoidDef_10 (B := B) y c, (s : K) * z ∈ aux_sym_7565 B y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine ⟨⟨y b / y c, aux_mem_lem_2352 y b c⟩, Submonoid.subset_closure ⟨b, rfl⟩, ?_⟩
    convert aux_mem_lem_2352 (B := B) y a c using 1
    field_simp [hy b, hy c]
  | algebraMap b =>
    exact ⟨1, one_mem _, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    convert add_mem (mul_mem s'.2 h) (mul_mem s.2 h') using 1
    push_cast
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    convert mul_mem h h' using 1
    push_cast
    ring

private theorem aux_lem_25428 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) :
    let := (algHomDef_263 B y c).toAlgebra
    IsLocalization (submonoidDef_10 (B := B) y c) (aux_sym_2624 B y) := by
  let := (algHomDef_263 B y c).toAlgebra
  refine ⟨⟨fun s => ?_, fun z => ?_, fun {u v} h => ?_⟩⟩
  · have hle : submonoidDef_10 (B := B) y c ≤
        (IsUnit.submonoid (aux_sym_2624 B y)).comap (algebraMap (aux_sym_7565 B y c) (aux_sym_2624 B y)) := by
      refine Submonoid.closure_le.2 ?_
      rintro _ ⟨a, rfl⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨y c / y a, aux_mem_lem_344 B y c a⟩, Subtype.ext ?_⟩
      change y a / y c * (y c / y a) = 1
      field_simp [hy a, hy c]
    exact hle s.2
  · obtain ⟨s, hs, h⟩ := aux_mem_lem_2714 hy c z.2
    refine ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
    change (z : K) * s = s * z
    ring
  · exact ⟨1, by rw [Subalgebra.inclusion_injective _ h]⟩

theorem aux_lem_25798 : auxDef_13272 := by
  intro B K ι T _ _ _ _ _ y hy hr c
  let := (algHomDef_263 B y c).toAlgebra
  have : IsScalarTower B (aux_sym_7565 B y c) (aux_sym_2624 B y) :=
    .of_algebraMap_eq fun b => ((algHomDef_263 B y c).commutes b).symm
  have := aux_lem_25428 (B := B) hy c
  let : Algebra (T ⊗[B] aux_sym_7565 B y c) (T ⊗[B] aux_sym_2624 B y) :=
    (Algebra.TensorProduct.map (AlgHom.id T T) (algHomDef_263 B y c)).toAlgebra
  have : IsScalarTower T (T ⊗[B] aux_sym_7565 B y c) (T ⊗[B] aux_sym_2624 B y) :=
    .of_algebraMap_eq fun t => by simp [RingHom.algebraMap_toAlgebra]
  have := IsLocalization.tensorProduct_tensorProduct_right B T (submonoidDef_10 (B := B) y c)
    (aux_sym_2624 B y) (by ext; simp [RingHom.algebraMap_toAlgebra])
  refine IsLocalization.injective (T ⊗[B] aux_sym_2624 B y) (M := (submonoidDef_10 y c).map
    (Algebra.TensorProduct.includeRight (R := B) (A := T))) ?_
  refine Submonoid.map_le_iff_le_comap.2 (Submonoid.closure_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  exact hr a c

end aux_sym_5167.aux_sym_6953.AuxNs1443
