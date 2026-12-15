import Proofs.ArtinGalois.SemiabelianArtinGaloisNs8

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open Function

namespace SchemesCurvesNs250

def SchemesCurvesStruct118 {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) :
    K →ₐ[E] DualNumber K where
  toFun x := TrivSqZeroExt.inl x + TrivSqZeroExt.inr (d x)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' c := by
    ext
    · simp [TrivSqZeroExt.algebraMap_eq_inl']
    · simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem schemes_curves_eq_lem_398 {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) (x : K) :
    (SchemesCurvesStruct118 d x).snd = d x := by
  simp [SchemesCurvesStruct118]

theorem schemes_curves_eq_lem_2570 {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) (x : K) :
    (SchemesCurvesStruct118 d x).fst = x := by
  simp [SchemesCurvesStruct118]

end SchemesCurvesNs250

theorem schemes_curves_eq_lem_3836 : SchemesCurvesNs250 := by
  intro E K _ _ _ hft h
  have hsub : Subsingleton Ω[K⁄E] := by
    have hz : ∀ ω : Ω[K⁄E], ω = 0 := by
      intro ω
      rw [← Module.forall_dual_apply_eq_zero_iff K ω]
      intro φ
      have hφ : φ = 0 := by
        apply Derivation.liftKaehlerDifferential_unique
        ext x
        have := h (SchemesCurvesNs250.SchemesCurvesStruct118 (φ.compDer (KaehlerDifferential.D E K)))
          (SchemesCurvesNs250.schemes_curves_eq_lem_2570 _) x
        rw [SchemesCurvesNs250.schemes_curves_eq_lem_398] at this
        simpa using this
      simp [hφ]
    exact ⟨fun a b => by rw [hz a, hz b]⟩
  have : Algebra.FormallyUnramified E K := ⟨hsub⟩
  have : Algebra.IsSeparable E K := Algebra.FormallyUnramified.isSeparable (K := E) (L := K)
  infer_instance

end Arithmetic2.AbelianHeights.Semiabelian
