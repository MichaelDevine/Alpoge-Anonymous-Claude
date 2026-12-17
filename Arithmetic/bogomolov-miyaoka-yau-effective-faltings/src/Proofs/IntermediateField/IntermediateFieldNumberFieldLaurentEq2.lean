import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq9
import Proofs.General.RingHomEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation25

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204
open HahnSeries (single)

theorem eq_of_laurent_lem_3 {R : Type} [CommRing R] (d : ℕ) (y : R⸨X⸩) :
    single (-1 : ℤ) (1 : R) ^ d * (single (1 : ℤ) (1 : R) ^ d * y) = y := by
  rw [← mul_assoc, ← mul_pow, HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one,
    one_pow, one_mul]

theorem eq_of_ring_hom_lem_395 {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S) (n : ℤ) (a : R) :
    laurentRingHomDef_3 τ (single n a) = single n (τ a) := HahnSeries.map_single τ.toAddMonoidHom.toZeroHom

theorem aux_lem_3506 : auxDef_2861 := by
  intro c cl pl aux_sym_5923 on pa F K _ _ _ _ g D j hj
  obtain ⟨s, u, h_step_2664, h_step_1129, hs1, -, hu1, hR⟩ := pa F K g D j hj
  have aux_sym_8976 : ∀ n < 1, (j s).coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hs1 ▸ hn)
  have hμ : (j s).coeff 1 ≠ 0 := hs1 ▸ HahnSeries.coeff_order_eq_zero.not.2 fun h => by simp [h] at hs1
  obtain ⟨Ψ, ⟨hΨ, h_step_11151⟩, -⟩ := c.aux_sym_10313.aux_sym_2214 F (Units.mk0 _ hμ) (j s) rfl aux_sym_8976
  have hΦ := (((c.aux_sym_10313.aux_sym_7914 F).2 _).2 Ψ hΨ).1
  have hΦs : Ψ.symm (j s) = single 1 1 := by rw [← h_step_11151, Ψ.symm_apply_apply]
  generalize Ψ.symm = Φ at hΦ hΦs
  have hconst : ∀ a : F, Φ (j (algebraMap F K a)) = single 0 a := fun a => by
    rw [j.commutes, Φ.commutes, laurent_alg_hom_eq_lem_28]
  have aux_sym_1515 : ∀ f ∈ D.ring D.φ.1, (Φ (j f)).coeff 0 = (j f).coeff 0 := fun f hf => coeff_eq_of_laurent_alg_hom_lem_10 hΦ (hR f hf).1
  have hunit : IsUnit (⟨_, (hR u h_step_1129).2.1⟩ : D.O) := (D.aux_iff_lem_14 _).2 hu1
  obtain ⟨e, he⟩ := hunit.exists_left_inv
  obtain ⟨E, hE⟩ := aux_lem_1574 ((Φ : F⸨X⸩ →+* F⸨X⸩).comp (j : K →+* F⸨X⸩)) D.O (D.ring D.φ.1) hΦs h_step_1129
    ⟨e, e.2, (congrArg (e.1 * ·) (aux_sym_1515 u h_step_1129)).trans (congrArg Subtype.val he)⟩
    (fun f hf => ⟨(eq_of_laurent_alg_hom_lem_26 hΦ _).symm ▸ (hR f hf).1, (aux_sym_1515 f hf).symm ▸ (hR f hf).2.1⟩)
    (fun a ha => ⟨_, (D.alg_hom_mem_lem_18 _).2 ⟨a, ha⟩, hconst a⟩)
    (fun f hf h => (hR f hf).2.2 ((aux_sym_1515 f hf).symm.trans h))
  replace hE : ∀ f, laurentRingHomDef_3 D.O.subtype (E f) = Φ (j f) := hE
  have aux_sym_8282 : ∀ f n, ((E f).coeff n : F) = (Φ (j f)).coeff n := fun f n => congrArg (·.coeff n) (hE f)
  have hinj : Function.Injective (laurentRingHomDef_3 D.O.subtype) := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (congrArg (·.coeff n) h))
  have h_step_47734 : E ⟨s, h_step_2664⟩ = single 1 1 := hinj (by rw [hE, eq_of_ring_hom_lem_395]; exact hΦs)
  have h_step_7328 : ∀ a : D.O, E ⟨_, (D.alg_hom_mem_lem_18 _).2 a⟩ = single 0 a := fun a =>
    hinj (by rw [hE, eq_of_ring_hom_lem_395]; exact hconst a)
  have h_step_26621 : ∀ f, 0 ≤ (laurentRingHomDef_3 D.τ (E f)).order := fun f => by
    by_contra h
    have h0 : (E f).coeff (laurentRingHomDef_3 D.τ (E f)).order = 0 := Subtype.ext <| (aux_sym_8282 f _).trans <|
      HahnSeries.coeff_eq_zero_of_lt_order ((not_le.1 h).trans_le ((eq_of_laurent_alg_hom_lem_26 hΦ _).symm ▸ (hR f f.2).1))
    have h1 : (laurentRingHomDef_3 D.τ (E f)).coeff (laurentRingHomDef_3 D.τ (E f)).order = 0 := (congrArg D.τ h0).trans (map_zero _)
    simp [HahnSeries.coeff_order_eq_zero.1 h1] at h
  have hs' : laurentRingHomDef_3 D.τ (E ⟨s, h_step_2664⟩) = single 1 1 := by rw [h_step_47734, eq_of_ring_hom_lem_395, map_one]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.O
  obtain ⟨hD, h_step_43002⟩ := D.aux_ne_zero_lem_507 cl aux_sym_5923 on
  obtain ⟨j₀, aux_sym_1391⟩ := aux_lem_544 D.aux_sym_27 h_step_43002 ((laurentRingHomDef_3 D.τ).comp E) (fun f hf => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (D.ideal_ring_hom_eq_lem_9 aux_sym_5923 hπ ▸ RingHom.mem_ker.2 hf)
      have hτ : D.τ π = 0 := not_not.1 fun h => hπ.not_isUnit ((iff_of_local_ring_ring_hom_lem D.aux_surjective_lem_57 π).1 h)
      rw [RingHom.comp_apply, map_mul, map_mul, h_step_7328, eq_of_ring_hom_lem_395, hτ, map_zero, zero_mul])
    ⟨s, h_step_2664⟩ (by rw [RingHom.comp_apply, hs']; simp) fun r h => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hs'] at h
      have h1 := congrArg HahnSeries.order h
      rw [HahnSeries.order_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_one] at h1
      linarith [h_step_26621 r]
  replace aux_sym_1391 : ∀ f, j₀ (D.aux_sym_27 f) = laurentRingHomDef_3 D.τ (E f) := aux_sym_1391
  let j' : D.L →ₐ[D.κ] D.κ⸨X⸩ := ⟨j₀, fun a => by
    obtain ⟨a, rfl⟩ := D.aux_surjective_lem_57 a
    rw [laurent_alg_hom_eq_lem_28, ← eq_of_ring_hom_lem_395, ← h_step_7328, ← aux_sym_1391, D.alg_hom_eq_lem_396]
    rfl⟩
  have hj' : ∀ f, j' (D.aux_sym_27 f) = laurentRingHomDef_3 D.τ (E f) := aux_sym_1391
  have hs'' : (j' (D.aux_sym_27 ⟨s, h_step_2664⟩)).order = 1 := by rw [hj', hs', HahnSeries.order_single one_ne_zero]
  refine ⟨_, Φ, D.τ, j', hΦ, D.aux_surjective_lem_57, ⟨_, hs''⟩, fun f hf => ⟨?_, ?_⟩⟩
  · refine D.of_laurent_alg_hom_lem_17 cl pl aux_sym_5923 on j hj j' ⟨s, h_step_2664⟩ ⟨u, h_step_1129⟩
      (fun f => hj' f ▸ ⟨h_step_26621 f, (E f).coeff 0, ((aux_sym_8282 f 0).trans (aux_sym_1515 f f.2)).symm, rfl⟩) (hs'' ▸ one_pos) ?_
      (fun f hf => (hR f hf).2.2) f hf
    have h0 : (E ⟨u, h_step_1129⟩).coeff 0 = ⟨_, (hR u h_step_1129).2.1⟩ := Subtype.ext ((aux_sym_8282 _ 0).trans (aux_sym_1515 u h_step_1129))
    rw [hj']
    exact (iff_of_local_ring_ring_hom_lem D.aux_surjective_lem_57 _).2 (h0 ▸ hunit)
  · obtain ⟨d, hd⟩ := D.aux_sym_7359 pl aux_sym_5923 j hj.1 (Or.inl rfl) h_step_2664 (fun _ => aux_sym_8976 0 one_pos) f.2 hf
    have h_step_23599 : D.aux_sym_27 ⟨_, hd⟩ = D.aux_sym_27 ⟨s, h_step_2664⟩ ^ d * D.ρ f := by
      rw [AuxNs353.aux_sym_27, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul]
      rfl
    refine ⟨single (-1) 1 ^ d * E ⟨_, hd⟩, ?_, ?_⟩
    · rw [← eq_of_laurent_ring_hom_lem_22, map_mul, map_pow, eq_of_ring_hom_lem_395, map_one, hE, map_mul, map_mul, map_pow, map_pow, hΦs,
        eq_of_laurent_lem_3]
    · rw [← eq_of_laurent_ring_hom_lem_22, map_mul, map_pow, eq_of_ring_hom_lem_395, map_one, ← hj', h_step_23599, map_mul, map_pow, hj', hs',
        eq_of_laurent_lem_3]

end aux_sym_5167.aux_sym_7962.Field
