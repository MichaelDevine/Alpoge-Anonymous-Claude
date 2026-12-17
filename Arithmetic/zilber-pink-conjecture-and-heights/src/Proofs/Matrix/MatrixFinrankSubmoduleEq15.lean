import Proofs.MvPolynomial.MvpolyMatrixSubfield5
import Proofs.Matrix.MatrixSubmoduleLinearMapEq39

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix aux_sym_2832.AuxNs5361 aux_sym_2832.LT.AuxNs4376 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r : ℕ}

theorem aux_eq_lem_844 (A A' : AuxNs196 (g₁ + r₁) ℚ) (B B' : AuxNs196 (g + r) ℚ) : ⁅aux_sym_5776 A B, aux_sym_5776 A' B'⁆ = aux_sym_5776 ⁅A, A'⁆ ⁅B, B'⁆ := by
  rw [Ring.lie_def, aux_eq_lem_10236, aux_eq_lem_10236, aux_eq_lem_1984]; rfl
theorem eq_of_linear_map_complex_lem_26 (h4 : auxDef_11251) {s : aux_sym_3628 (g₁ + r₁)} {T : aux_sym_3628 (g + r)} (h : aux_sym_2836 s T ∈ aux_sym_10858 _ _)
    (P : AuxNs196 (g₁ + r₁) ℚ → AuxNs196 (g + r) ℚ → Prop) (p0 : P 0 0)
    (pa : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B') ∧ P ⁅A, A'⁆ ⁅B, B'⁆)
    (aux_sym_6886 : ∀ (c : ℚ) A B, P A B → P (c • A) (c • B)) (aux_sym_6909 : ∀ f : ℂ →ₗ[ℚ] ℚ, P ((aux_sym_8744 s).map f) ((aux_sym_8744 T).map f)) :
    ∀ Z ∈ aux_decl_364 (aux_sym_2836 s T), ∃ A B, P A B ∧ Z = aux_sym_5776 A B := by
  let 𝔥 : Lie ((g₁ + g) + (r₁ + r)) :=
    { carrier := {Z | ∃ A B, P A B ∧ Z = aux_sym_5776 A B}
      zero_mem' := ⟨0, 0, p0, aux_eq_zero_lem_1452.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).1, aux_eq_lem_11550 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, B, a, rfl⟩
        exact ⟨_, _, aux_sym_6886 c _ _ a, aux_eq_lem_7029 ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).2, aux_eq_lem_844 ..⟩ }
  have k : aux_decl_364 (aux_sym_2836 s T) ≤ 𝔥 := sInf_le (aux_lem_3956.2 fun f => ⟨_, _, aux_sym_6909 f, by
    rw [aux_eq_lem_13227 h4 s T h, aux_eq_lem_6203 _ f.map_zero]⟩)
  exact fun Z aux_sym_5944 => k aux_sym_5944

theorem eq_of_complex_lem_86 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) (A : AuxNs196 (g₁ + r₁) ℂ) (B : AuxNs196 (g + r) ℂ) :
    ev (aux_sym_2836 s T) (aux_sym_5776 A B) = aux_sym_2836 (ev s A) (ev T B) := by
  have h : -aux_sym_2836 s T = aux_sym_2836 (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [aux_eq_lem_9270, add_neg_cancel, add_neg_cancel, aux_eq_lem_5032, fromBlocks_zero]; rfl)
  simp only [aux_sym_4299, h, eq_of_complex_lem_53, aux_eq_lem_8910, aux_eq_lem_9270]
theorem eq_of_submodule_lem_46 {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (π : X →ₗ[ℂ] V) (ι : W →ₗ[ℂ] X) (hι : Function.Injective ι)
    (K : Submodule ℂ W) (h : U ⊓ LinearMap.ker π = K.map ι) : finrank ℂ U = finrank ℂ (U.map π) + finrank ℂ K := by
  rw [← LinearMap.finrank_range_add_finrank_ker (π.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective ι hι K).finrank_eq, ← h, ← Submodule.finrank_map_subtype_eq U,
    Submodule.map_comap_subtype]
def aux_sym_151 (g₁ r₁ g r : ℕ) : aux_sym_3628 (g₁ + r₁) × aux_sym_3628 (g + r) →ₗ[ℂ] aux_sym_3628 ((g₁ + g) + (r₁ + r)) where
  toFun p := aux_sym_2836 p.1 p.2
  map_add' p q := (aux_eq_lem_9270 ..).symm
  map_smul' c p := by
    show reindex _ _ _ = reindex _ _ (c • fromBlocks p.1 0 0 p.2)
    rw [fromBlocks_smul, smul_zero, smul_zero]; rfl
def aux_decl_233 (g₁ r₁ g r : ℕ) : aux_sym_3628 ((g₁ + g) + (r₁ + r)) →ₗ[ℂ] aux_sym_3628 (g₁ + r₁) where
  toFun X := X.submatrix (fun i => aux_sym_6586 g₁ r₁ g r (.inl i)) fun i => aux_sym_6586 g₁ r₁ g r (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem aux_eq_lem_12583 (a : aux_sym_3628 (g₁ + r₁)) (b : aux_sym_3628 (g + r)) : aux_decl_233 g₁ r₁ g r (aux_sym_2836 a b) = a := by
  ext i j
  show aux_sym_2836 a b (aux_sym_6586 g₁ r₁ g r (.inl i)) (aux_sym_6586 g₁ r₁ g r (.inl j)) = a i j
  simp [aux_sym_2836]

theorem aux_sym_9769 (l : aux_sym_3875) : auxDef_9064 := by
  intro g₁ r₁ g r s hs T hT
  have h := (aux_iff_lem_1123 s T).2 ⟨hs, hT⟩
  have ad := ((l.fld_1691 _ _).2.2 _ h).1
  obtain ⟨𝔨, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_lem_29062 l.aux_sym_8447 _ s T ad
  refine ⟨𝔨, aux_sym_5336, aux_sym_5555, ?_⟩
  have a := eq_of_linear_map_complex_lem_26 l.aux_sym_8447 h (fun A _ => A ∈ aux_decl_364 s) (zero_mem _)
    (fun _ _ _ _ a b => ⟨add_mem a b, LieSubalgebra.lie_mem _ a b⟩) (fun c _ _ a => LieSubalgebra.smul_mem _ c a)
    (aux_lem_3956.1 ((l.fld_1691 _ _).2.2 _ hs).1.2.2)
  have e : ∀ A B, ev (aux_sym_2836 s T) (toC (aux_sym_5776 A B)) = aux_sym_2836 (ev s (toC A)) (ev T (toC B)) :=
    fun A B => aux_eq_lem_5555 A B ▸ eq_of_complex_lem_86 s T _ _
  let 𝔥 : Lie (g₁ + r₁) :=
    { carrier := {A | ∃ B, aux_sym_5776 A B ∈ aux_decl_364 (aux_sym_2836 s T)}
      zero_mem' := ⟨0, by rw [aux_eq_zero_lem_1452]; exact zero_mem _⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← aux_eq_lem_11550]; exact add_mem a b⟩
      smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, by rw [← aux_eq_lem_7029]; exact LieSubalgebra.smul_mem _ c a⟩
      lie_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← aux_eq_lem_844]; exact LieSubalgebra.lie_mem _ a b⟩ }
  have b : aux_decl_364 s ≤ 𝔥 := sInf_le (aux_lem_3956.2 fun f => ⟨(aux_sym_8744 T).map f, by
    rw [← aux_eq_lem_6203 _ f.map_zero, ← aux_eq_lem_13227 l.aux_sym_8447 s T h]; exact aux_lem_3956.1 ad.2.2 f⟩)
  have c : (aux_sym_5617 (aux_decl_364 (aux_sym_2836 s T)) (aux_sym_2836 s T)).map (aux_decl_233 g₁ r₁ g r) = aux_sym_5617 (aux_decl_364 s) s := by
    rw [aux_sym_5617, Submodule.map_span, aux_sym_5617]
    refine congrArg _ (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨Z, aux_sym_5944, rfl⟩, rfl⟩
      obtain ⟨A, B, a1, rfl⟩ := a Z aux_sym_5944
      exact ⟨A, a1, ((congrArg _ (e A B)).trans (aux_eq_lem_12583 _ _)).symm⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨B, hB⟩ := b hA
      exact ⟨_, ⟨_, hB, rfl⟩, (congrArg _ (e A B)).trans (aux_eq_lem_12583 _ _)⟩
  have d : aux_sym_5617 (aux_decl_364 (aux_sym_2836 s T)) (aux_sym_2836 s T) ≤ LinearMap.range (aux_sym_151 g₁ r₁ g r) := Submodule.span_le.2 (by
    rintro _ ⟨Z, aux_sym_5944, rfl⟩
    obtain ⟨A, B, -, rfl⟩ := a Z aux_sym_5944
    exact ⟨(_, _), (e A B).symm⟩)
  have := eq_of_submodule_lem_46 (aux_sym_5617 (aux_decl_364 (aux_sym_2836 s T)) (aux_sym_2836 s T)) (aux_decl_233 g₁ r₁ g r) (aux_sym_151 g₁ r₁ g r ∘ₗ LinearMap.inr ℂ _ _)
    (fun x y h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) (aux_sym_5617 𝔨 T) (le_antisymm (fun X ⟨x1, aux_sym_9368⟩ => by
      obtain ⟨⟨u, v⟩, rfl⟩ := d x1
      obtain rfl : u = 0 := (aux_eq_lem_12583 u v).symm.trans aux_sym_9368
      exact ⟨v, (aux_sym_3657 v).2 x1, rfl⟩) (by
      rintro _ ⟨v, aux_sym_6589, rfl⟩
      exact ⟨(aux_sym_3657 v).1 aux_sym_6589, aux_eq_lem_12583 0 v⟩))
  rw [c] at this
  exact this

end aux_sym_2832.aux_sym_604
