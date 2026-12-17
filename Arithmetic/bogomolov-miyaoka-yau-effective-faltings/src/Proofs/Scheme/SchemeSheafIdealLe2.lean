import Proofs.Scheme.SchemeSheafIdeal3
import Proofs.IntermediateField.IntermediateFieldSubmoduleIdeal2

noncomputable section

open CategoryTheory AlgebraicGeometry aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs4539

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}}

theorem scheme_subalgebra_le_lem {Y : AuxNs400 k K} (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ ι b = η)
    (h_step_18509 : ∀ b c (q : PrimeSpectrum (Y.aux_sym_7565 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.aux_sym_7565 b) ∉ q.asIdeal)
    (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.aux_sym_7565 b ≤ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c)).toRingHom) ≫ ι b =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_right : Y.aux_sym_7565 c ≤ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c)).toRingHom) ≫ ι c := by
  have := hopen c
  have hs : Y.x b / Y.x c ∈ Y.aux_sym_7565 c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hh : Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c).val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.aux_sym_7565 b ≤ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c)).toRingHom) ≫ ι b = η := by
    rw [← Category.assoc, ← Spec.map_comp, ← hη b]
    rfl
  have hr : ∀ Q, ∃ q, (ι c).base q = (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
      (le_sup_left : Y.aux_sym_7565 b ≤ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c)).toRingHom) ≫ ι b).base Q := by
    intro Q
    have hu : (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.aux_sym_7565 b) ∉
        (PrimeSpectrum.comap (Subalgebra.inclusion
          (le_sup_left : Y.aux_sym_7565 b ≤ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c)).toRingHom Q).asIdeal := by
      intro hmem
      have h_step_25680 : Subalgebra.inclusion (le_sup_left : Y.aux_sym_7565 b ≤ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ ∈ Q.asIdeal := hmem
      have aux_sym_3753 : Subalgebra.inclusion (le_sup_left : Y.aux_sym_7565 b ≤ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ *
          (⟨Y.x b / Y.x c, (le_sup_right : Y.aux_sym_7565 c ≤ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c) hs⟩ :
            ↥(Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c)) = 1 := by
        apply Subtype.ext
        have := Y.x_ne b
        have := Y.x_ne c
        simp only [Subalgebra.coe_inclusion, Subalgebra.coe_mul, Subalgebra.coe_one]
        field_simp
      exact Q.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h_step_25680 (isUnit_iff_exists_inv.mpr ⟨_, aux_sym_3753⟩))
    obtain ⟨q', hq'⟩ := (h_step_18509 b c _).mpr hu
    exact ⟨q', hq'⟩
  obtain ⟨hAB, h_step_12015⟩ := aux_lem_26829 (A := Y.aux_sym_7565 c) (B := Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c) (ι c) η (hη c)
    _ hh hr
  exact h_step_12015

theorem eq_of_scheme_sheaf_lem_360 {Y : AuxNs400 k K} (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ ι b = η)
    (h_step_18509 : ∀ b c (q : PrimeSpectrum (Y.aux_sym_7565 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.aux_sym_7565 b) ∉ q.asIdeal)
    (J : X.IdealSheafData) (b c : Fin (Y.M + 1)) (a : Y.aux_sym_7565 b) (ha : a ∈ idealDef_17 J (ι b)) :
    ∃ (e : ℕ) (a' : Y.aux_sym_7565 c), a' ∈ idealDef_17 J (ι c) ∧ (a' : K) = a * (Y.x b / Y.x c) ^ e := by
  have h := congrArg (fun φ => idealDef_17 J φ) (scheme_subalgebra_le_lem ι hopen η hη h_step_18509 b c)
  simp only [scheme_eq_of_sheaf_ring_hom_lem] at h
  have hz : Subalgebra.inclusion (le_sup_left : Y.aux_sym_7565 b ≤ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c) a ∈
      (idealDef_17 J (ι c)).map (Subalgebra.inclusion
        (le_sup_right : Y.aux_sym_7565 c ≤ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c)).toRingHom := by
    rw [← h]
    exact Ideal.mem_map_of_mem _ ha
  have hs : Y.x b / Y.x c ∈ Y.aux_sym_7565 c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hB : ∀ y ∈ Y.aux_sym_7565 b ⊔ Y.aux_sym_7565 c, ∃ n : ℕ,
      ((⟨Y.x b / Y.x c, hs⟩ : Y.aux_sym_7565 c) : K) ^ n * y ∈ Y.aux_sym_7565 c := by
    intro y hy
    rw [sup_comm] at hy
    exact aux_mem_lem_2131 Y c b y hy
  obtain ⟨n, a', ha', he⟩ := of_ideal_lem_74 le_sup_right ⟨_, hs⟩ hB
    (idealDef_17 J (ι c)) hz
  refine ⟨n, a', ha', ?_⟩
  rw [← he]
  simp only [Subalgebra.coe_inclusion]
  ring

end aux_sym_5167.AuxNs5459.AuxNs4539
