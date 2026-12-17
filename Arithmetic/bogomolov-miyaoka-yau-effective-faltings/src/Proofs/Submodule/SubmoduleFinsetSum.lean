import Proofs.Derivation.DerivationMatrixDet33
import Proofs.Valuation.ValuationRingHomAlgHomEq

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

theorem aux_lem_15013 : auxDef_8035 := by
  intro aux_sym_7413 aux_sym_8367 aux_sym_1168 aux_sym_8801 aux_sym_3428 aux_sym_6129 aux_sym_8370 aux_sym_638 L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := aux_sym_1168 L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := aux_sym_3428 L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := aux_sym_8801 L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := aux_sym_8367 L _ S _ M.sp D _ N hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.aux_sym_889, fun n hn2 r q hq hon => ?_⟩
  have ex : ∀ x, ∃ e : ℕ → F, x ∈ D → AuxNs157 X n x (aux_sym_5619 M x) e ∧ (∀ j i, M.aux_sym_4658 X n i (e j) ≤ 1) ∧
      finsuppDef_40 S n (M.sp x) (auxDef_12100 M) fun j => M.aux_sym_8801 X n (e j) := fun x => by
    by_cases hx : x ∈ D
    · obtain ⟨e, he⟩ := aux_sym_6129 L Ω F t ht hg X b S M hM hB n hn2 x (hD.2.1 x hx)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose e he using ex
  obtain ⟨τ, hτ⟩ := (aux_sym_7413 Ω F X n).2 d a D _ N e r q ha.lift ha.aux_sym_889 (fun x hx => (he x hx).1) hq
  obtain ⟨l, hl, hs⟩ := aux_sym_638 L Ω F t ht hg X b S M hM d a D N ha hf n (by omega) e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩) hτ
  have h2 := hσ n (by omega) _ r _ l (aux_sym_8370 L Ω F t ht hg X b S M hM hB n hn2 r q hq hon)
    (fun x hx => (he x hx).2.2) hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.aux_decl_114, ρ β = 2 * ∑ β ∈ S.aux_decl_114, aux_sym_10202 S (derivationDef_133 M a) (auxDef_12100 M) β := by
    have : ∑ β ∈ S.aux_decl_114, aux_sym_10202 S (derivationDef_133 M a) (auxDef_12100 M) (S.aux_sym_2786 β) = ∑ β ∈ S.aux_decl_114, aux_sym_10202 S (derivationDef_133 M a) (auxDef_12100 M) β := by
      have mem : ∀ β ∈ S.aux_decl_114, S.aux_sym_2786 β ∈ S.aux_decl_114 := fun β hβ => by
        simp only [AuxNs5357.aux_decl_114, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.aux_sym_5386] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.aux_sym_2786 S.aux_sym_2786 mem mem (fun β _ => S.aux_sym_5386 β) (fun β _ => S.aux_sym_5386 β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

end aux_sym_5167.AuxNs6291.AuxNs253
