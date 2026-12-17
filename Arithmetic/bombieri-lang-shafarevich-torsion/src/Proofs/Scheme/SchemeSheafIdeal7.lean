import Proofs.Scheme.SchemeSheafSubmodule
import Proofs.General.AuxLemmas641

noncomputable section

open CategoryTheory AlgebraicGeometry aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs4539

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : AuxNs400 k K}

def auxDef_3634 (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) (G : AuxNs6542 Y)
    (j : Fin (G.aux_decl_200.M + 1)) : Spec (CommRingCat.of (G.aux_decl_200.aux_sym_7565 j)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (G.aux_le_lem_1633 j)).toRingHom) ≫ ι (G.auxDef_620 j)

theorem aux_ne_zero_lem_480 (G : AuxNs6542 Y) (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) : G.a i l ≠ 0 := fun h =>
  G.aux_sym_10138 i l (by rw [h]; rfl)

theorem comap_of_scheme_sheaf_lem_110 {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) (G : AuxNs6542 Y)
    (hG : ∀ b, idealDef_17 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.aux_decl_200.M + 1)) : AuxNs6572.AuxNs5008 (J.comap (auxDef_3634 ι G j)) := by
  refine scheme_comap_of_sheaf_lem_8 J (ι (G.auxDef_620 j)) (G.a (G.auxDef_620 j)) (hG _) _
    (G.auxDef_705 j) ?_ ?_
  · intro h
    apply G.aux_sym_10138 (G.auxDef_620 j) (G.auxDef_705 j)
    have := congrArg Subtype.val h
    simpa using this
  · intro m
    refine ⟨⟨G.g m / G.g (G.auxDef_705 j), G.aux_mem_lem_941 j m⟩, Subtype.ext ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
      MulMemClass.coe_mul]
    rw [mul_comm]
    exact (G.aux_lem_206 _ _ _).symm

def auxDef_10133 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : AuxNs6572.AuxNs5124 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) (G : AuxNs6542 Y)
    (hG : ∀ b, idealDef_17 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.aux_decl_200.M + 1)) : Spec (CommRingCat.of (G.aux_decl_200.aux_sym_7565 j)) ⟶ X' :=
  (hπ.2 _ (auxDef_3634 ι G j) (comap_of_scheme_sheaf_lem_110 ι G hG j)).exists.choose

theorem eq_of_scheme_sheaf_lem_233 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : AuxNs6572.AuxNs5124 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) (G : AuxNs6542 Y)
    (hG : ∀ b, idealDef_17 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.aux_decl_200.M + 1)) : auxDef_10133 hπ ι G hG j ≫ π = auxDef_3634 ι G j :=
  (hπ.2 _ (auxDef_3634 ι G j) (comap_of_scheme_sheaf_lem_110 ι G hG j)).exists.choose_spec

theorem scheme_of_sheaf_ideal_lem_2 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : AuxNs6572.AuxNs5124 π J) (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (G : AuxNs6542 Y)
    (hG : ∀ b, idealDef_17 J (ι b) = Ideal.span (Set.range (G.a b))) (j : Fin (G.aux_decl_200.M + 1)) :
    IsOpenImmersion (auxDef_10133 hπ ι G hG j) := by
  have := hopen (G.auxDef_620 j)
  exact scheme_of_sheaf_ideal_lem_3 hπ (G.aux_le_lem_1633 j) (hG _) (fun m => G.g m / G.g (G.auxDef_705 j))
    (G.aux_mem_lem_941 j) (G.auxDef_705 j) (fun m => G.aux_lem_206 _ _ _) (G.aux_mem_lem_67 j)
    (aux_ne_zero_lem_480 G _ _) (eq_of_scheme_sheaf_lem_233 hπ ι G hG j)

theorem comap_of_scheme_sheaf_lem_57 {J : X.IdealSheafData}
    (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ ι b = η)
    (G : AuxNs6542 Y) (hG : ∀ b, idealDef_17 J (ι b) = Ideal.span (Set.range (G.a b))) :
    AuxNs6572.AuxNs5008 (J.comap η) := by
  rw [← hη 0]
  refine scheme_comap_of_sheaf_lem_8 J (ι 0) (G.a 0) (hG 0) _ 0 (G.aux_sym_10138 0 0) ?_
  intro m
  exact (isUnit_iff_ne_zero.mpr (G.aux_sym_10138 0 0)).dvd

theorem scheme_of_sheaf_ideal_lem {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : AuxNs6572.AuxNs5124 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ ι b = η)
    (G : AuxNs6542 Y) (hG : ∀ b, idealDef_17 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j : Fin (G.aux_decl_200.M + 1)) :
    Spec.map (CommRingCat.ofHom (G.aux_decl_200.aux_sym_7565 j).val.toRingHom) ≫ auxDef_10133 hπ ι G hG j =
      Spec.map (CommRingCat.ofHom (G.aux_decl_200.aux_sym_7565 0).val.toRingHom) ≫
        auxDef_10133 hπ ι G hG 0 := by
  have key : ∀ j, (Spec.map (CommRingCat.ofHom (G.aux_decl_200.aux_sym_7565 j).val.toRingHom) ≫
      auxDef_10133 hπ ι G hG j) ≫ π = η := by
    intro j
    rw [Category.assoc, eq_of_scheme_sheaf_lem_233, auxDef_3634, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact hη (G.auxDef_620 j)
  exact aux_eq_lem_847 hπ (comap_of_scheme_sheaf_lem_57 ι η hη G hG) (key j) (key 0)

theorem scheme_alg_hom_of_sheaf_lem {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : AuxNs6572.AuxNs5124 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) (G : AuxNs6542 Y)
    (hG : ∀ b, idealDef_17 J (ι b) = Ideal.span (Set.range (G.a b)))
    {f : X ⟶ Spec (CommRingCat.of k)}
    (hf : ∀ b, ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.aux_sym_7565 b))))
    (j : Fin (G.aux_decl_200.M + 1)) :
    auxDef_10133 hπ ι G hG j ≫ π ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k (G.aux_decl_200.aux_sym_7565 j))) := by
  rw [← Category.assoc, eq_of_scheme_sheaf_lem_233, auxDef_3634, Category.assoc, hf, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rfl

theorem eq_of_scheme_sheaf_lem_147 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : AuxNs6572.AuxNs5124 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (G : AuxNs6542 Y) (hG : ∀ b, idealDef_17 J (ι b) = Ideal.span (Set.range (G.a b)))
    (hcov : ∀ x : X, ∃ b q, (ι b).base q = x) (x' : X') :
    ∃ j q, (auxDef_10133 hπ ι G hG j).base q = x' := by
  have : ∀ b, IsOpenImmersion (ι b) := hopen
  obtain ⟨i, q, hq⟩ := hcov (π.base x')
  have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
  obtain ⟨l, W, h_step_42474, hW, hxW, hC, -⟩ := ne_zero_of_scheme_sheaf_lem hπ (hG i) hx
  have tr : ∀ (i' : Fin (Y.M + 1)) (l' : Fin (G.R + 1)) (j : Fin (G.aux_decl_200.M + 1))
      (_ : G.auxDef_620 j = i') (_ : G.auxDef_705 j = l') (hW' : W ≤ π ⁻¹ᵁ (ι i' ''ᵁ ⊤)),
      schemeDef_35 π (ι i') (G.a i') l' W hW' → ∃ q, (auxDef_10133 hπ ι G hG j).base q = x' := by
    intro i' l' j hj1 hj2 hW' hC'
    subst hj1 hj2
    exact ⟨_, (eq_of_scheme_sheaf_lem_346 hπ (G.aux_le_lem_1633 j) (hG _) _ (G.aux_mem_lem_941 j) _
      (fun m => G.aux_lem_206 _ _ _) (G.aux_mem_lem_67 j) (aux_ne_zero_lem_480 G _ _)
      (eq_of_scheme_sheaf_lem_233 hπ ι G hG j) h_step_42474 hW' hC' hxW).choose_spec⟩
  exact ⟨_, tr i l (G.index (i, l)) (by simp) (by simp) hW hC⟩

end aux_sym_5167.AuxNs5459.AuxNs4539
