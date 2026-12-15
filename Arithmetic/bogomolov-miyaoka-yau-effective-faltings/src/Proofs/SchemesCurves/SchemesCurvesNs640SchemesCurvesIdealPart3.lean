import Proofs.SchemesCurves.SchemesCurvesNs640IdealIdeal8
import Proofs.ArtinGalois.SchemesCurvesNs640ArtinGalois688Part2

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs640

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}}

theorem schemes_curves_prop_of_ideal_prime_lem_10 {Y : ArtinGaloisNs80 k K} (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι b = η)
    (h_mem_hyp_1504 : ∀ b c (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.artin_galois_eq_lem_7100 b) ∉ q.asIdeal)
    (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.artin_galois_eq_lem_7100 b ≤ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c)).toRingHom) ≫ ι b =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_right : Y.artin_galois_eq_lem_7100 c ≤ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c)).toRingHom) ≫ ι c := by
  have := hopen c
  have hs : Y.x b / Y.x c ∈ Y.artin_galois_eq_lem_7100 c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hh : Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c).val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.artin_galois_eq_lem_7100 b ≤ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c)).toRingHom) ≫ ι b = η := by
    rw [← Category.assoc, ← Spec.map_comp, ← hη b]
    rfl
  have hr : ∀ Q, ∃ q, (ι c).base q = (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
      (le_sup_left : Y.artin_galois_eq_lem_7100 b ≤ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c)).toRingHom) ≫ ι b).base Q := by
    intro Q
    have hu : (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.artin_galois_eq_lem_7100 b) ∉
        (PrimeSpectrum.comap (Subalgebra.inclusion
          (le_sup_left : Y.artin_galois_eq_lem_7100 b ≤ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c)).toRingHom Q).asIdeal := by
      intro hmem
      have h_mem_hyp_2002 : Subalgebra.inclusion (le_sup_left : Y.artin_galois_eq_lem_7100 b ≤ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ ∈ Q.asIdeal := hmem
      have matrix_linear_le_lem_796 : Subalgebra.inclusion (le_sup_left : Y.artin_galois_eq_lem_7100 b ≤ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ *
          (⟨Y.x b / Y.x c, (le_sup_right : Y.artin_galois_eq_lem_7100 c ≤ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c) hs⟩ :
            ↥(Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c)) = 1 := by
        apply Subtype.ext
        have := Y.x_ne b
        have := Y.x_ne c
        simp only [Subalgebra.coe_inclusion, Subalgebra.coe_mul, Subalgebra.coe_one]
        field_simp
      exact Q.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h_mem_hyp_2002 (isUnit_iff_exists_inv.mpr ⟨_, matrix_linear_le_lem_796⟩))
    obtain ⟨q', hq'⟩ := (h_mem_hyp_1504 b c _).mpr hu
    exact ⟨q', hq'⟩
  obtain ⟨hAB, h_zmod_eq_hyp_14⟩ := schemes_curves_le_of_scheme_lem_102 (A := Y.artin_galois_eq_lem_7100 c) (B := Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c) (ι c) η (hη c)
    _ hh hr
  exact h_zmod_eq_hyp_14

theorem schemes_curves_prop_of_ideal_prime_lem_22 {Y : ArtinGaloisNs80 k K} (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι b = η)
    (h_mem_hyp_1504 : ∀ b c (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.artin_galois_eq_lem_7100 b) ∉ q.asIdeal)
    (J : X.IdealSheafData) (b c : Fin (Y.M + 1)) (a : Y.artin_galois_eq_lem_7100 b) (ha : a ∈ idealIdealDef_8 J (ι b)) :
    ∃ (e : ℕ) (a' : Y.artin_galois_eq_lem_7100 c), a' ∈ idealIdealDef_8 J (ι c) ∧ (a' : K) = a * (Y.x b / Y.x c) ^ e := by
  have h := congrArg (fun φ => idealIdealDef_8 J φ) (schemes_curves_prop_of_ideal_prime_lem_10 ι hopen η hη h_mem_hyp_1504 b c)
  simp only [schemes_curves_eq_of_ideal_lem_530] at h
  have hz : Subalgebra.inclusion (le_sup_left : Y.artin_galois_eq_lem_7100 b ≤ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c) a ∈
      (idealIdealDef_8 J (ι c)).map (Subalgebra.inclusion
        (le_sup_right : Y.artin_galois_eq_lem_7100 c ≤ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c)).toRingHom := by
    rw [← h]
    exact Ideal.mem_map_of_mem _ ha
  have hs : Y.x b / Y.x c ∈ Y.artin_galois_eq_lem_7100 c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hB : ∀ y ∈ Y.artin_galois_eq_lem_7100 b ⊔ Y.artin_galois_eq_lem_7100 c, ∃ n : ℕ,
      ((⟨Y.x b / Y.x c, hs⟩ : Y.artin_galois_eq_lem_7100 c) : K) ^ n * y ∈ Y.artin_galois_eq_lem_7100 c := by
    intro y hy
    rw [sup_comm] at hy
    exact artin_galois_mem_lem_1084 Y c b y hy
  obtain ⟨n, a', ha', he⟩ := artin_galois_exists_of_ideal_lem_8 le_sup_right ⟨_, hs⟩ hB
    (idealIdealDef_8 J (ι c)) hz
  refine ⟨n, a', ha', ?_⟩
  rw [← he]
  simp only [Subalgebra.coe_inclusion]
  ring

end Arithmetic2.Hyperbolic.SchemesCurvesNs640
