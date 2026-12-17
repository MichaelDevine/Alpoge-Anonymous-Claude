import Proofs.Scheme.SchemeSheafIdeal7
import Proofs.Scheme.SchemeSheafIdealLe2

noncomputable section

open CategoryTheory AlgebraicGeometry aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs4539

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : AuxNs400 k K}

theorem scheme_subalgebra_lem {A C B : Subalgebra k K} (hAC : A ≤ C) (hCB : C ≤ B) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCB).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAC).toRingHom) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hAC.trans hCB)).toRingHom) := by
  rw [← Spec.map_comp]
  rfl

theorem iff_of_scheme_sheaf_lem_30 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : AuxNs6572.AuxNs5124 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ ι b = η)
    (h_step_18509 : ∀ b c (q : PrimeSpectrum (Y.aux_sym_7565 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.aux_sym_7565 b) ∉ q.asIdeal)
    (G : AuxNs6542 Y) (hG : ∀ b, idealDef_17 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j j' : Fin (G.aux_decl_200.M + 1)) (q : PrimeSpectrum (G.aux_decl_200.aux_sym_7565 j)) :
    (∃ q', (auxDef_10133 hπ ι G hG j').base q' = (auxDef_10133 hπ ι G hG j).base q) ↔
      (⟨G.aux_decl_200.x j' / G.aux_decl_200.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.aux_decl_200.aux_sym_7565 j) ∉
        q.asIdeal := by
  have aux_sym_9449 : G.aux_decl_200.x j' / G.aux_decl_200.x j ≠ 0 := div_ne_zero (G.aux_decl_200.x_ne j') (G.aux_decl_200.x_ne j)
  constructor
  · rintro ⟨q', hq'⟩
    have := scheme_of_sheaf_ideal_lem_2 hπ ι hopen G hG j'
    let O := (auxDef_10133 hπ ι G hG j) ⁻¹ᵁ (auxDef_10133 hπ ι G hG j').opensRange
    have h_step_54392 : q ∈ O := ⟨q', hq'⟩
    obtain ⟨_, ⟨s, rfl⟩, hqs, h_step_16278⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (u := (O : Set (Spec (CommRingCat.of (G.aux_decl_200.aux_sym_7565 j))))) h_step_54392 O.2
    have hs : s ∉ q.asIdeal := hqs
    have hs0 : (s : K) ≠ 0 := fun h0 =>
      hs (by rw [show s = 0 from Subtype.ext h0]; exact q.asIdeal.zero_mem)
    let B : Subalgebra k K := G.aux_decl_200.aux_sym_7565 j ⊔ Algebra.adjoin k {(s : K)⁻¹}
    have h_step_27973 : G.aux_decl_200.aux_sym_7565 j ≤ B := le_sup_left
    have h_step_32981 : (s : K)⁻¹ ∈ B := le_sup_right (a := G.aux_decl_200.aux_sym_7565 j) (Algebra.subset_adjoin rfl)
    have hunit : ∀ P : PrimeSpectrum B, Subalgebra.inclusion h_step_27973 s ∉ P.asIdeal := by
      intro P hP
      apply P.isPrime.ne_top
      refine Ideal.eq_top_of_isUnit_mem _ hP
        (isUnit_iff_exists_inv.mpr ⟨⟨_, h_step_32981⟩, Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
      exact mul_inv_cancel₀ hs0
    let h := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_27973).toRingHom) ≫
      auxDef_10133 hπ ι G hG j
    have hh : Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫ h =
        Spec.map (CommRingCat.ofHom (G.aux_decl_200.aux_sym_7565 0).val.toRingHom) ≫
          auxDef_10133 hπ ι G hG 0 := by
      rw [← Category.assoc, ← Spec.map_comp]
      exact scheme_of_sheaf_ideal_lem hπ ι η hη G hG j
    have hr : ∀ Q, ∃ q'', (auxDef_10133 hπ ι G hG j').base q'' = h.base Q := by
      intro Q
      have hP : PrimeSpectrum.comap (Subalgebra.inclusion h_step_27973).toRingHom Q ∈
          (O : Set (Spec (CommRingCat.of (G.aux_decl_200.aux_sym_7565 j)))) := h_step_16278 (hunit Q)
      obtain ⟨q'', hq''⟩ := hP
      exact ⟨q'', hq''⟩
    obtain ⟨hAB, -⟩ := aux_lem_26829 (A := G.aux_decl_200.aux_sym_7565 j') (B := B)
      (auxDef_10133 hπ ι G hG j') _ (scheme_of_sheaf_ideal_lem hπ ι η hη G hG j') h hh hr
    have h_step_7440 : (G.aux_decl_200.x j' / G.aux_decl_200.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact hAB (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := subalgebra_comap_eq_lem h_step_27973 s h_step_32981 (mem_of_subalgebra_lem _ s) q hs
    intro ht
    have h_step_19783 : Subalgebra.inclusion h_step_27973
        (⟨G.aux_decl_200.x j' / G.aux_decl_200.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.aux_decl_200.aux_sym_7565 j) ∈
          Q.asIdeal := by
      have hmem : (⟨G.aux_decl_200.x j' / G.aux_decl_200.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ :
          G.aux_decl_200.aux_sym_7565 j) ∈ Q.asIdeal.comap (Subalgebra.inclusion h_step_27973).toRingHom := hQ ▸ ht
      exact hmem
    apply Q.isPrime.ne_top
    refine Ideal.eq_top_of_isUnit_mem _ h_step_19783
      (isUnit_iff_exists_inv.mpr ⟨⟨_, h_step_7440⟩, Subtype.ext ?_⟩)
    simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ aux_sym_9449
  · intro ht
    have := hopen (G.auxDef_620 j)
    let B : Subalgebra k K := G.aux_decl_200.aux_sym_7565 j ⊔ G.aux_decl_200.aux_sym_7565 j'
    have h_step_27973 : G.aux_decl_200.aux_sym_7565 j ≤ B := le_sup_left
    have h_step_43484 : G.aux_decl_200.aux_sym_7565 j' ≤ B := le_sup_right
    have h_step_7440 : (G.aux_decl_200.x j' / G.aux_decl_200.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact h_step_43484 (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := subalgebra_comap_eq_lem h_step_27973
      ⟨G.aux_decl_200.x j' / G.aux_decl_200.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ h_step_7440
      (aux_mem_lem_2131 G.aux_decl_200 j j') q ht
    have h_step_16162 : Y.aux_sym_7565 (G.auxDef_620 j) ≤ B := (G.aux_le_lem_1633 j).trans h_step_27973
    have h_step_10548 : Y.aux_sym_7565 (G.auxDef_620 j') ≤ B := (G.aux_le_lem_1633 j').trans h_step_43484
    have h_step_49671 : Y.aux_sym_7565 (G.auxDef_620 j) ⊔ Y.aux_sym_7565 (G.auxDef_620 j') ≤ B := sup_le h_step_16162 h_step_10548
    have h_step_47782 : AuxNs6572.AuxNs5008 (J.comap
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_16162).toRingHom) ≫
          ι (G.auxDef_620 j))) := by
      refine scheme_comap_of_sheaf_lem_8 J (ι (G.auxDef_620 j)) (G.a (G.auxDef_620 j)) (hG _) _
        (G.auxDef_705 j) ?_ ?_
      · intro h0
        apply G.aux_sym_10138 (G.auxDef_620 j) (G.auxDef_705 j)
        have := congrArg Subtype.val h0
        simpa using this
      · intro m
        refine ⟨⟨G.g m / G.g (G.auxDef_705 j), h_step_27973 (G.aux_mem_lem_941 j m)⟩, Subtype.ext ?_⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
          MulMemClass.coe_mul]
        rw [mul_comm]
        exact (G.aux_lem_206 _ _ _).symm
    have e₁ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_27973).toRingHom) ≫
        auxDef_10133 hπ ι G hG j) ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_16162).toRingHom) ≫
            ι (G.auxDef_620 j) := by
      rw [Category.assoc, eq_of_scheme_sheaf_lem_233, auxDef_3634, ← Category.assoc,
        scheme_subalgebra_lem]
    have e₂ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_43484).toRingHom) ≫
        auxDef_10133 hπ ι G hG j') ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_16162).toRingHom) ≫
            ι (G.auxDef_620 j) := by
      rw [Category.assoc, eq_of_scheme_sheaf_lem_233, auxDef_3634, ← Category.assoc,
        scheme_subalgebra_lem,
        ← scheme_subalgebra_lem (le_sup_right : Y.aux_sym_7565 (G.auxDef_620 j') ≤
          Y.aux_sym_7565 (G.auxDef_620 j) ⊔ Y.aux_sym_7565 (G.auxDef_620 j')) h_step_49671, Category.assoc,
        ← scheme_subalgebra_le_lem ι hopen η hη h_step_18509, ← Category.assoc, scheme_subalgebra_lem]
    have h_step_12015 := aux_eq_lem_847 hπ h_step_47782 e₁ e₂
    refine ⟨(Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_43484).toRingHom)).base Q, ?_⟩
    have hq : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_27973).toRingHom)).base Q = q :=
      PrimeSpectrum.ext hQ
    rw [← hq]
    exact (congrArg (fun f => f.base Q) h_step_12015).symm

end aux_sym_5167.AuxNs5459.AuxNs4539
