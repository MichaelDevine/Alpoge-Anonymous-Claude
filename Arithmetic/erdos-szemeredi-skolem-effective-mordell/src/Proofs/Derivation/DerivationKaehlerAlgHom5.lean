import Proofs.Galois.GaloisIntermediateFieldSubmodule2

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open Function

namespace AuxNs1761

def aux_sym_4787 {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) :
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

theorem eq_of_derivation_lem_78 {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) (x : K) :
    (aux_sym_4787 d x).snd = d x := by
  simp [aux_sym_4787]

theorem eq_of_derivation_lem_465 {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) (x : K) :
    (aux_sym_4787 d x).fst = x := by
  simp [aux_sym_4787]

end AuxNs1761

theorem aux_lem_31294 : AuxNs1761 := by
  intro E K _ _ _ hft h
  have hsub : Subsingleton Ω[K⁄E] := by
    have hz : ∀ ω : Ω[K⁄E], ω = 0 := by
      intro ω
      rw [← Module.forall_dual_apply_eq_zero_iff K ω]
      intro φ
      have hφ : φ = 0 := by
        apply Derivation.liftKaehlerDifferential_unique
        ext x
        have := h (AuxNs1761.aux_sym_4787 (φ.compDer (KaehlerDifferential.D E K)))
          (AuxNs1761.eq_of_derivation_lem_465 _) x
        rw [AuxNs1761.eq_of_derivation_lem_78] at this
        simpa using this
      simp [hφ]
    exact ⟨fun a b => by rw [hz a, hz b]⟩
  have : Algebra.FormallyUnramified E K := ⟨hsub⟩
  have : Algebra.IsSeparable E K := Algebra.FormallyUnramified.isSeparable (K := E) (L := K)
  infer_instance

end aux_sym_5167.aux_sym_6953.aux_sym_8254
