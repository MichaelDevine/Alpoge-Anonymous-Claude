import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace MatrixLinearNs678

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem submodule_eq_of_lin_indep_sum_lem {X : ArtinGaloisNs80 L K} {b : Fin (X.M + 1)} {n : ℕ} {z : Fin n → K}
    (hgen : ∀ w ∈ X.artin_galois_eq_lem_7100 b, KaehlerDifferential.D L K w ∈
      Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))) :
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
  set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation L K, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, s, ha, hs, -, rfl⟩ := polynomial_rings_exists_of_ideal_prime_lem_8 X b w
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv]
  exact N.add_mem (N.smul_mem _ (N.smul_mem _ (hgen s hs))) (N.smul_mem _ (hgen a ha))

end MatrixLinearNs678

theorem MatrixLinearNs678 : IsMatrixLinearEqPred1808 := by
  intro hdiff hgen L K _ _ _ _ X n b q z matrix_linear_mem_lem_1702 hmax h_mem_hyp_2074
  obtain ⟨τ, hτ⟩ := matrix_linear_mem_lem_1702
  obtain ⟨h_step_hyp_12308, h_step_hyp_32778⟩ := (hdiff L K n).1 τ hτ.1
  have hli : LinearIndependent K (fun i => KaehlerDifferential.D L K (τ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h := congrArg (h_step_hyp_12308 a).liftKaehlerDifferential hc
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, h_step_hyp_32778] using h
  obtain ⟨h_step_hyp_18312⟩ : Nonempty (Module.Basis (Fin n) K Ω[K⁄L]) :=
    ⟨Module.Basis.mk hli ((hdiff L K n).2.1 τ hτ).1.ge⟩
  have hc : ∀ w ∈ X.artin_galois_eq_lem_7100 b, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRing b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i) :=
    fun w hw => hgen L K X n b q z hmax h_mem_hyp_2074 w (ideal_prime_mem_lem_18 q hw)
  have htop := MatrixLinearNs678.submodule_eq_of_lin_indep_sum_lem (b := b) (z := z) fun w hw => by
    obtain ⟨c, -, h⟩ := hc w hw
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_lin_indep_hyp_74 : LinearIndependent K (fun i => KaehlerDifferential.D L K (z i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
      (Module.finrank_eq_card_basis h_step_hyp_18312).symm
  obtain ⟨combinatoricsGraphDef_40, hbz⟩ : ∃ combinatoricsGraphDef_40 : Module.Basis (Fin n) K Ω[K⁄L],
      ∀ i, combinatoricsGraphDef_40 i = KaehlerDifferential.D L K (z i) :=
    ⟨Module.Basis.mk h_lin_indep_hyp_74 htop.ge, fun i => Module.Basis.mk_apply h_lin_indep_hyp_74 htop.ge i⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Derivation L K K,
      ∀ a w, D a w = combinatoricsGraphDef_40.coord a (KaehlerDifferential.D L K w) :=
    ⟨fun a => (combinatoricsGraphDef_40.coord a).compDer (KaehlerDifferential.D L K), fun _ _ => rfl⟩
  have hDz : ∀ a i, D a (z i) = if a = i then 1 else 0 := by
    intro a i
    rw [hD, ← hbz, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have h_step_hyp_40776 : ∀ w ∈ X.artin_galois_eq_lem_7100 b, ∀ i, D i w ∈ X.localRing b q := by
    intro w hw i
    obtain ⟨c, abs_eq_lem_1044, h⟩ := hc w hw
    rw [hD, h, map_sum]
    simp_rw [map_smul, ← hD, hDz]
    simpa using abs_eq_lem_1044 i
  refine ⟨D, ⟨hDz, fun w => ?_⟩, ?_⟩
  · refine (combinatoricsGraphDef_40.sum_repr (KaehlerDifferential.D L K w)).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [hbz, hD, Module.Basis.coord_apply]
  · rintro p hpq i w ⟨s, hs, h_step_hyp_14074⟩
    have hs0 := zmod_exists_lem_38 hs
    have key : D i w = (s : K)⁻¹ * (D i ((s : K) * w) - w * D i (s : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    have hw : w ∈ core_arithmetic_eq_lem_236 p := ⟨s, hs, h_step_hyp_14074⟩
    rw [key]
    exact val_iff_lem_444.1 ((core_arithmetic_eq_lem_236 p).mul_mem (artin_galois_mem_of_ideal_prime_lem_4 hs) ((core_arithmetic_eq_lem_236 p).sub_mem
      (prime_subset_lem_6 hpq (h_step_hyp_40776 _ h_step_hyp_14074 i))
      ((core_arithmetic_eq_lem_236 p).mul_mem hw (prime_subset_lem_6 hpq (h_step_hyp_40776 _ s.2 i)))))

end Arithmetic2.ArtinGaloisNs2112
