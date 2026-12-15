module
public import Proofs.MatrixLinear.MatrixLinearNs2080IdealMemMvpoly
public import Proofs.ArtinGalois.MatrixLinearNs2080CombinationSumMem2000
public import Proofs.ArtinGalois.MatrixLinearNs2080MvpolyPolyExists

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open ArtinGaloisLinearNs MatrixLinearNs2080

theorem matrix_linear_eq_lem_13924 : MatrixLinearNs2080 := by
  intro hCK h_step_hyp_15638 h_eq_hyp_3928 k _ _ r ι ρ hρ ω G hSp h_step_hyp_9172 hΛ E K _ _ _ _ _ _ _ o ξ h hξ F hF hd
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, h_step_hyp_22746⟩ := hCK k r ι ρ hρ ω hSp h_step_hyp_9172 E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have matrix_linear_eq_zero_lem_1192 : ∀ t, (∃ D, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ∧ artinGaloisDef_1012 ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, val_fld_4140⟩ := submodule_sum_iff_lem_4 (K := K) e
  have h_norm_lt_hyp_92 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ∧ artinGaloisDef_1012 ω o ξ D = t :=
    fun t ht => (matrix_linear_eq_zero_lem_1192 t).2 ((val_fld_4140 t).1 ht)
  by_cases core_arithmetic_eq_lem_7230 : ∀ D' : Derivation E C C, D' = 0
  · have h_step_hyp_14332 : ∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := matrix_linear_eq_lem_11204 (C := C)
        (MatrixLinearNs1930.matrix_linear_prop_lem_2136 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [core_arithmetic_eq_lem_7230 D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← matrix_linear_eq_zero_lem_1192 t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, h_step_hyp_14332 D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at core_arithmetic_eq_lem_7230
    obtain ⟨D', hD'⟩ := core_arithmetic_eq_lem_7230
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, h_step_hyp_22746 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← core_arithmetic_eq_lem_15176]
      exact hf v
    have h_submodule_eq_hyp_12 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_2 a o ξ v = 0 := by
      intro v i
      have h_card_hyp_180 : MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (val_fld_4140 _).2 ((matrix_linear_eq_zero_lem_1192 _).1 ⟨_, h_card_hyp_180, rfl⟩) i
    obtain ⟨n, o', y, hn, hy, hrel⟩ := h_step_hyp_15638 k r ι ρ hρ ω G h_step_hyp_9172 E C K o ξ h hξ hmax p lam h_submodule_eq_hyp_12
    obtain ⟨F', hF', hd'⟩ := artin_galois_finite_lem_84 ξ hξ y F hF hd
    refine (h_eq_hyp_3928 k r ι ρ hρ ω hΛ E C o' y hy p lam ⟨D', hD'⟩
      (fun _ hw => artin_galois_eq_zero_lem_100 (w' := fun D i => ∑ a, lam i a • ω.value_2 a o' y D) hN' h_norm_lt_hyp_92 hn hrel hSp h hξ hw)
      (fun _ hs => artin_galois_eq_zero_lem_578 (w' := fun D i => ∑ a, lam i a • ω.value_2 a o' y D) hN' h_norm_lt_hyp_92 hn hrel hSp
        h_step_hyp_9172 h hξ hs) F' hF' hd').elim

end Corollaries.LogCotangent
