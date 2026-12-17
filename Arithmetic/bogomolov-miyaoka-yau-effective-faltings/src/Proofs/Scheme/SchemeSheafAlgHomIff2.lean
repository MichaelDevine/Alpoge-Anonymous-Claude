import Proofs.General.AuxLemmas303
import Proofs.Scheme.SchemeSheafIdeal8
import Proofs.Ideal.IdealFinsetEq

noncomputable section

open CategoryTheory AlgebraicGeometry aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459.AuxNs4539

namespace aux_sym_5167.AuxNs5459

theorem scheme_alg_hom_iff_of_sheaf_lem (h_step_41943 : idealDef_52) {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : AuxNs400 k K) {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (π : X' ⟶ X) (J : X.IdealSheafData)
    (hR : ∃ ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X,
      (∀ b, IsOpenImmersion (ι b) ∧
        ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.aux_sym_7565 b))) ∧
        Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ ι b = η) ∧
      (∀ x : X, ∃ b q, (ι b).base q = x) ∧
      ∀ b c (q : PrimeSpectrum (Y.aux_sym_7565 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
        (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.aux_sym_7565 b) ∉ q.asIdeal)
    (hπ : AuxNs6572.AuxNs5124 π J) (aux_sym_8036 : Nonempty X') :
    ∃ (Y' : AuxNs400 k K) (η' : Spec (CommRingCat.of K) ⟶ X'),
      (∃ ι' : ∀ b, Spec (CommRingCat.of (Y'.aux_sym_7565 b)) ⟶ X',
        (∀ b, IsOpenImmersion (ι' b) ∧
          ι' b ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y'.aux_sym_7565 b))) ∧
          Spec.map (CommRingCat.ofHom (Y'.aux_sym_7565 b).val.toRingHom) ≫ ι' b = η') ∧
        (∀ x : X', ∃ b q, (ι' b).base q = x) ∧
        ∀ b c (q : PrimeSpectrum (Y'.aux_sym_7565 b)), (∃ q', (ι' c).base q' = (ι' b).base q) ↔
          (⟨Y'.x c / Y'.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y'.aux_sym_7565 b) ∉ q.asIdeal) ∧
      η' ≫ π = η ∧ ∀ b', ∃ b, Y.aux_sym_7565 b ≤ Y'.aux_sym_7565 b' := by
  obtain ⟨ι, hι, hcov, h_step_18509⟩ := hR
  have hopen : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ ι b = η :=
    fun b => (hι b).2.2
  obtain ⟨R, e, g, a, hga⟩ :=
    h_step_41943 k K Y (fun b => idealDef_17 J (ι b)) (eq_of_scheme_sheaf_lem_360 ι hopen η hη h_step_18509 J)
  have hne' : ∃ l, g l ≠ 0 := by
    obtain ⟨x'⟩ := aux_sym_8036
    obtain ⟨i, q, hq⟩ := hcov (π.base x')
    have := hopen i
    have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
    obtain ⟨l, -, -, -, -, -, hl⟩ := ne_zero_of_scheme_sheaf_lem hπ (hga i).2 hx
    refine ⟨l, fun h => hl (Subtype.ext ?_)⟩
    rw [(hga i).1 l, h, zero_div]
    rfl
  obtain ⟨G, hG⟩ := aux_lem_5915 (fun b => idealDef_17 J (ι b)) g a (fun b => (hga b).1)
    (fun b => (hga b).2) hne'
  refine ⟨G.aux_decl_200,
    Spec.map (CommRingCat.ofHom (G.aux_decl_200.aux_sym_7565 0).val.toRingHom) ≫ auxDef_10133 hπ ι G hG 0,
    ⟨auxDef_10133 hπ ι G hG, fun j => ⟨scheme_of_sheaf_ideal_lem_2 hπ ι hopen G hG j,
      scheme_alg_hom_of_sheaf_lem hπ ι G hG (fun b => (hι b).2.1) j,
      scheme_of_sheaf_ideal_lem hπ ι η hη G hG j⟩,
    eq_of_scheme_sheaf_lem_147 hπ ι hopen G hG hcov, iff_of_scheme_sheaf_lem_30 hπ ι hopen η hη h_step_18509 G hG⟩,
    ?_, fun j => ⟨G.auxDef_620 j, G.aux_le_lem_1633 j⟩⟩
  rw [Category.assoc, eq_of_scheme_sheaf_lem_233, auxDef_3634, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact hη (G.auxDef_620 0)

theorem aux_lem_27040 : auxDef_1213 := by
  intro h_step_41943 k K _ _ _ Y X X' f π J hR hπ aux_sym_8036
  obtain ⟨ι, η, hR'⟩ := hR
  obtain ⟨Y', η', ⟨ι', hR''⟩, -, -⟩ := scheme_alg_hom_iff_of_sheaf_lem h_step_41943 Y f η π J ⟨ι, hR'⟩ hπ aux_sym_8036
  exact ⟨Y', ι', η', hR''⟩

end aux_sym_5167.AuxNs5459
