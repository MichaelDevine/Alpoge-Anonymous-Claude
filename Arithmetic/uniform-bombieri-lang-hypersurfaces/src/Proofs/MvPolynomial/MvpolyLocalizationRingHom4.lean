import Proofs.General.AuxLemmas303
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly47
import Proofs.MvPolynomial.MvpolyTraceLinIndep

open aux_sym_5167.V.aux_sym_956 MvPolynomial aux_sym_5167.AuxNs5459.AuxNs2899

namespace aux_sym_5167.AuxNs5459

theorem aux_lem_27848 : auxDef_374 := by
  intro h_step_7549 k K _ _ _ _ n Y ξ hn hξ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let : Algebra (MvPolynomial (Fin (m + 1)) k) K := (aeval ξ).toRingHom.toAlgebra
  have hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p := fun _ => rfl
  have hinj := mvpoly_alg_hom_injective_of_aeval_lem hξ.1 hφ
  let : Algebra (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin (m + 1)) k)
      (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinj p).symm
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    of_mvpoly_alg_hom_lem_20 hξ hφ Y
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have : CharZero (FractionRing (MvPolynomial (Fin (m + 1)) k)) :=
    (RingHom.charZero_iff (algebraMap (FractionRing (MvPolynomial (Fin (m + 1)) k)) K).injective).2
      inferInstance
  have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin (m + 1)) k)) K := inferInstance
  obtain ⟨h, aux_sym_8602, hhx⟩ := mvpoly_alg_hom_ne_zero_of_aeval_lem hξ hφ Y
  refine ⟨fun E => ?_, ?_⟩
  · have aux_sym_5952 : ∀ b, ∃ J, AuxNs2899.AuxNs4074 k ξ J
        (algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E * Y.x b ^ E) := fun b =>
      exists_of_mvpoly_alg_hom_lem_3 h_step_7549 hξ.1 hφ (by rw [← mul_pow]; exact (hhx b).pow E)
    choose J aux_sym_5952 using aux_sym_5952
    exact ⟨Finset.univ.sup J, algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E,
      pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 aux_sym_8602),
      fun b => (aux_sym_5952 b).mono (Finset.le_sup (Finset.mem_univ b))⟩
  · obtain ⟨ι, _, bv, Δ, hΔ, h_step_41791, h_step_35907⟩ := aux_lem_11435 (A := MvPolynomial (Fin (m + 1)) k)
      (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) (K := K)
    have hC : ∀ a, ∃ J, AuxNs2899.AuxNs4074 k ξ J (bv a) := fun a =>
      exists_of_mvpoly_alg_hom_lem_3 h_step_7549 hξ.1 hφ (h_step_41791 a)
    choose C0 aux_sym_9176 using hC
    refine ⟨Fintype.card ι * (Finset.univ.sup C0 + 1) ^ m, fun E j i r s h0 aux_sym_8385 hs => ?_⟩
    have key := card_le_of_mvpoly_trace_lem (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) h_step_7549 hξ.1 hφ
      bv Δ hΔ h_step_35907 (C0 := Finset.univ.sup C0)
      (fun a => (aux_sym_9176 a).mono (Finset.le_sup (Finset.mem_univ a))) Y h aux_sym_8602 hhx s h0 aux_sym_8385 hs
    refine key.trans ?_
    set S := Finset.univ.sup C0
    have h1 : j + i + S + 1 ≤ (S + 1) * (j + i + 1) := by nlinarith
    have h2 : (j + i + S + 1) ^ m ≤ (S + 1) ^ m * (j + i + 1) ^ m := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h1 m
    rw [Nat.add_sub_cancel]
    calc Fintype.card ι * (i * (j + i + S + 1) ^ m)
        ≤ Fintype.card ι * (i * ((S + 1) ^ m * (j + i + 1) ^ m)) := by gcongr
      _ = Fintype.card ι * (S + 1) ^ m * i * (j + i + 1) ^ m := by ring

end aux_sym_5167.AuxNs5459
