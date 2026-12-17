import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
import Proofs.NumberField.NumberFieldPadicIdeal
import Proofs.Scheme.SchemeNumberFieldMatrixEq

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108 CategoryTheory AlgebraicGeometry
open scoped Polynomial AlgebraicGeometry

namespace AuxNs2997

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {m g k : ℕ} {c : AuxNs6103 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))} {Z : AuxNs6204 c u k}

theorem aux_eq_lem_14683 {X : AuxNs3983 g k (SchemeGaloisNs.aux_sym_34 (e '' K))} (hX : Z.AuxNs3158 X) {σ : SchemeGaloisNs.aux_sym_34 (e '' K)}
    {s : AuxNs181 K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : AuxStruct92 A, n • P = 0 → s • P = P)
    (y : aux_sym_9092 (Fin g) ⧸ X.lattice) (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have tor : n • Z.cover (aux_sym_152 b) = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← aux_eq_lem_14763, ← (hX.periods _)]
    exact AuxNs3983.aux_iff_lem_123.2 ⟨_, (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy), rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, aux_sym_3628.map A e rfl P = Z.cover (aux_sym_152 b) :=
    AuxNs372.eq_of_ring_hom_alg_hom_lem_50 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (AuxNs372.aux_lem_16877 aux_sym_1701.aux_sym_199) rfl n₀ tor
  have fixed : s • P = P := h P (AuxNs372.injective_of_ring_hom_lem_3 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) e rfl
    ((map_nsmul (aux_sym_3628.map A e rfl) n P).trans ((congrArg (n • ·) hP).trans (tor.trans (map_zero (aux_sym_3628.map A e rfl)).symm))))
  refine (hX.action σ b b).2 ?_
  change (Z.cover (aux_sym_152 b)).aux_decl_92 = schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover (aux_sym_152 b)).aux_decl_92
  rw [← hP]
  conv_lhs => rw [← fixed]
  change schemeRingHomDef_27 e ≫ schemeRingHomDef_27 (s.1 : aux_sym_4014 →+* aux_sym_4014) ≫ P.aux_decl_92 = schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_27 e ≫ P.aux_decl_92
  symm
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (schemeRingHomDef_27 · ≫ P.aux_decl_92) (RingHom.ext hs)

end AuxNs2997

theorem aux_sym_4707 : AuxNs2997 := by
  intro K _ A e m c U t u hu k Z X hX
  refine ⟨fun n n₀ => (AuxNs372.aux_sym_2639.finset_eq_lem_165 (AuxNs372.aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E γ σ good frob hs n y hn hy => ?_⟩
  · obtain ⟨s, hs⟩ := aux_sym_2950.T.eq_of_ring_hom_complex_lem_51 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact AuxNs2997.aux_eq_lem_14683 hX hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · have n₀ : n ≠ 0 := by
      rintro rfl
      exact hn (dvd_zero _)
    exact AuxNs2997.aux_eq_lem_14683 hX hs n₀ (fun P hP => good γ ⟨E, frob⟩ n P (fun d => hn ((aux_iff_lem_249 E n).1 d)) hP) y hy

end AuxNs4304.AuxNs108
