import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom7
import Proofs.IntermediateField.IntermediateFieldPolySubmoduleIff3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankNe
set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs3107.Y
open IntermediateField Set Module AuxNs2186.AuxNs6517.W AuxNs2186.AuxNs3107.V
open Fintype (card)
theorem aux_sym_752 (hT : aux_sym_9017.auxDef_5391) (hC : aux_sym_9017.auxDef_10406) (hS : aux_sym_9017.auxDef_6731) (hD : aux_sym_9017.AuxNs5791) (aux_sym_6750 : AuxNs2186.mvpolyAevalDef_80) : AuxNs2186.Y.auxDef_8236 := by
  refine ⟨_, fun s => aux_sym_2926 rfl, ?_⟩
  intro s k Ω R _ _ _ _ _ _ _ _ F L κ μ _ _ _ _ _ _ _ _ _ _ j q t y ω w e z cl al ge fr ht aux_sym_7413 ⟨n, hz, hs, aux_sym_10320, top, φ₀, aux_sym_5027, h0⟩ h_step_53767 hw hP gt nb
  classical
  have := aux_sym_9017.aux_sym_7755 k Ω
  obtain ⟨h1, h2⟩ := aux_iff_lem_501.1 h0
  have h2 : H k z s (φ₀ * aux_sym_10320) := h2 0
  have fg : aux_sym_9017.AuxNs15 k R := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite ((finite_range z).insert aux_sym_10320))
  have aux_sym_7502 : AlgebraicIndependent k (j ∘ z) := hz.1.map' (f := j.restrictScalars k) j.injective
  have rj : ∀ r : adjoin k (range (j ∘ z)), ∃ x, j x = r := fun r => (adjoin_le_iff (T := (j.restrictScalars k).fieldRange)).2 (by rintro _ ⟨i, rfl⟩; exact ⟨z i, rfl⟩) r.2
  have D : ∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), IsIntegral (adjoin k (range (j ∘ z))) a ∧
      (minpoly (adjoin k (range (j ∘ z))) a).natDegree ≤ s ∧ ∃ φ ≠ (0 : R), H k (j ∘ z) s (j φ) ∧ H k (j ∘ z) s (j φ * a) := fun a m => by
    obtain ⟨P, P0, d, v⟩ := hP a m
    obtain ⟨r, aux_sym_6612, p1, p2, aux_sym_838⟩ := lead aux_sym_7502 P0 d v
    obtain ⟨x, e⟩ := rj r
    rw [← e] at p1 p2
    exact ⟨(isAlgebraic_adjoin_iff.2 (not_not.1 fun h => P0 ((aux_sym_7502.option_iff_transcendental a).2 h (v.trans (map_zero _).symm)))).isIntegral, aux_sym_838, x,
      fun z => aux_sym_6612 (Subtype.ext (e.symm.trans (by rw [z, map_zero]; rfl))), p1, p2⟩
  obtain ⟨h_step_7130, dω, φ₁, h_step_7997, a1, a2⟩ := D _ (mem_insert _ _)
  obtain ⟨-, hl, he⟩ := hT.1 Ω F L R j (fg.top Ω) ge fr
  obtain ⟨c, A, _, α, aux_sym_10368, hc, aux_sym_624, aux_sym_6786, aux_sym_2268⟩ := aux_lem_30536 j (fun s => he F L j s fr) ω w hw (Polynomial.map_monic_ne_zero (f := algebraMap _ L) (minpoly.monic h_step_7130))
    (Polynomial.natDegree_map_le.trans dω) (fun α a => by
      have := congrArg α.toRingHom (minpoly.aeval (adjoin k (range (j ∘ z))) (algebraMap F L ω))
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, show α.toRingHom.comp (algebraMap (adjoin k (range (j ∘ z))) L) = algebraMap _ L from RingHom.ext fun r => by
        obtain ⟨x, e⟩ := rj r
        exact (congrArg α e).symm.trans ((a x).trans e)] at this
      exact (Polynomial.eval_map _ _).trans this) nb
  have aux_sym_3303 : GT.auxDef_13048 Ω (adjoin Ω (range c)) := by
    have := aux_sym_9017.aux_sym_7755 Ω F
    have h3 : GT.auxDef_13048 F (⨆ a, adjoin F ((α a).toRingHom '' adjoin F (range w)) :) := hC F L _ _ fun a => by
      obtain ⟨σ, hσ⟩ := aux_sym_624 a
      obtain ⟨β, h4, h5⟩ := aux_sym_9017.AuxNs3543.ring_hom_eq_of_intermediate_field_lem (α a).toRingHom (adjoin F (range w))
      exact aux_sym_9017.AuxNs3543.aux_decl_96 hS σ β (fun c => Subtype.ext ((h4 _).trans (hσ c))) gt h5
    rw [aux_sym_6786] at h3
    obtain ⟨j', h4⟩ := aux_sym_9017.AuxNs3543.alg_hom_eq_of_intermediate_field_lin_indep_lem j hl (adjoin Ω (range c))
    exact hD Ω F _ _ j' (aux_sym_9017.AuxNs3543.intermediate_field_lem_33 _ (fg_adjoin_of_finite (finite_range c))) h4 h3
  have aux_sym_9054 : ∀ c x, H k (j ∘ z) c (j x) → H k z c x := fun c x => (aux_sym_5060 (j.restrictScalars k)).1
  obtain ⟨φ, p0, p1, p2⟩ := aux_sym_1126 (k := k) (z := z) (c := s * s + s + 1) (x := Sum.elim (Sum.elim (algebraMap Ω R ∘ e) c) fun o : Option _ => o.elim aux_sym_10320 z) (by
    rintro ((i | ⟨i, m⟩) | _ | i)
    · obtain ⟨-, -, φ, p, aux_sym_8407, aux_sym_6691⟩ := D _ (.inr (.inr ⟨i, rfl⟩))
      exact ⟨φ, p, (aux_sym_9054 _ _ aux_sym_8407).mono (by omega), (aux_sym_9054 s _ (by rw [map_mul]; exact (j.commutes (e i)).symm ▸ aux_sym_6691)).mono (by omega)⟩
    · obtain ⟨-, -, φ, p, aux_sym_8407, aux_sym_6691⟩ := D _ (.inr (.inl ⟨i, rfl⟩))
      have l : s * m + s ≤ s * s + s + 1 := by have := Nat.mul_le_mul_left s m.2.le; omega
      refine ⟨φ₁ ^ (m : ℕ) * φ, mul_ne_zero (pow_ne_zero _ h_step_7997) p, ((aux_sym_5406 (aux_sym_9054 _ _ a1) m).mul (aux_sym_9054 _ _ aux_sym_8407)).mono l, (aux_sym_9054 _ _ ?_).mono l⟩
      change H k _ _ (j (_ * c (i, m)))
      rw [map_mul, hc, Finset.mul_sum]
      refine (aux_sym_7103 k (j ∘ z) _).sum_mem fun a _ => ?_
      have := (aux_sym_5060 ((α a).restrictScalars k)).2 ((aux_sym_5406 a2 m).mul aux_sym_6691)
      rw [show (α a).restrictScalars k ∘ j ∘ z = j ∘ z from funext fun i => aux_sym_10368 a (z i), mul_pow, mul_mul_mul_comm, ← map_pow, ← map_mul j, map_mul] at this
      rw [← aux_sym_10368 a]
      exact this
    · exact ⟨φ₀, aux_sym_5027, h1.mono (by omega), h2.mono (by omega)⟩
    · exact ⟨1, one_ne_zero, fun O _ => (map_one _).trans_le (one_le_pow₀ (aux_sym_9017.aux_le_lem_338 z O)), (one_mul (z i)).symm ▸ (aux_sym_10234 i).mono (by omega)⟩)
  have cl : card ((μ ⊕ μ × Fin s) ⊕ Option (Fin q ⊕ κ)) * (s * s + s + 1) ≤ (s + s * s + (s + 1)) * (s * s + s + 1) := Nat.mul_le_mul_right _ (by
    have := Nat.mul_le_mul_right s h_step_53767
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; omega)
  have p2 := fun i => (p2 i).mono cl
  obtain ⟨d, u, θ, aux_sym_10248, hu, m, aux_sym_4382⟩ := aux_sym_1281 (K := adjoin Ω (range c)) ht aux_sym_7413 (g := fun i => ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (aux_sym_9017.AuxNs3543.eq_of_intermediate_field_lem_45 _ _ (by rw [← range_comp]; rfl))
  let v := (adjoin Ω (range c)).val.restrictScalars k
  have ex : (fun o : Option (Fin q ⊕ Fin d) => o.elim (θ : R) (Sum.elim (algebraMap Ω R ∘ t) fun i => (u i : R))) =
      v ∘ fun o => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u) := funext fun o => by rcases o with _ | _ | _ <;> rfl
  have tb := aux_sym_9017.alg_hom_lem_93 ht hu
  have aux_sym_10135 : q + d ≤ s := by
    have := (tb.1.map' (f := v) v.injective).cardinalMk_le_trdeg
    rw [← hz.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans n
  have := hz.isAlgebraic_field
  have := (eq_of_intermediate_field_lem_27 (adjoin k (range z)) ((finite_range z).insert aux_sym_10320) top).2
  have t0 : adjoin (adjoin k (range z)) {aux_sym_10320} = ⊤ := restrictScalars_injective k (by rw [adjoin_adjoin_left, union_singleton, top, restrictScalars_top])
  obtain ⟨r, χ, aux_sym_6612, aux_sym_5656, h5, -⟩ := aux_sym_56 h1 aux_sym_5027
  have hb : H k z (s * s + s) (algebraMap _ R r * aux_sym_10320) := by rw [aux_sym_5656, mul_assoc]; exact (h5.mono (Nat.mul_le_mul_left s hs)).mul h2
  obtain ⟨P, P0, aux_sym_2935, aux_sym_2418⟩ := aux_sym_8888 aux_sym_6750 hz hs (gen aux_sym_6612 t0) hb n (x := fun o : Option _ => o.elim aux_sym_10320 z) (by rw [Option.range_eq]; exact top)
    (l := v ∘ fun o : Option (Fin q ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u)) (by simpa using aux_sym_10135)
    (fun h => (tb.1.option_iff_transcendental θ).1 (h.of_comp v) (tb.isAlgebraic.1 θ)) p0 (p1.mono cl) (by
      rintro (_ | i | i)
      · exact (Submodule.span_le (p := (aux_sym_7103 k z _).comap ((LinearMap.mulLeft k φ).comp v.toLinearMap))).2 (by
          rintro _ ⟨i | i, rfl⟩
          exacts [p2 (.inl (.inl i)), p2 (.inl (.inr i))]) m
      · exact p2 (.inr (some (.inl i)))
      · obtain ⟨l, e⟩ := aux_sym_10248 i
        exact (congrArg (fun x : adjoin Ω (range c) => H k z _ (φ * x)) e).mp (p2 (.inl (.inr l)))) fun o => p2 (.inr o)
  refine ⟨adjoin Ω (range c), d, u, θ, P, Nat.pos_of_ne_zero ?_, aux_sym_3303, hu, ?_, P0, ex ▸ aux_sym_2418, Nat.add_le_add aux_sym_10135 aux_sym_2935⟩
  · rintro rfl
    exact aux_sym_2268 fun i => ((hu.isEmpty_iff_isAlgebraic.1 inferInstance).1 ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩).algebraMap
  · rw [ex, range_comp, ← adjoin_map, aux_sym_4382]
    exact Set.ext fun x => ⟨fun ⟨y, _, e⟩ => e ▸ y.2, fun m => ⟨⟨x, m⟩, trivial, rfl⟩⟩
end AuxNs2186.AuxNs3107.Y
