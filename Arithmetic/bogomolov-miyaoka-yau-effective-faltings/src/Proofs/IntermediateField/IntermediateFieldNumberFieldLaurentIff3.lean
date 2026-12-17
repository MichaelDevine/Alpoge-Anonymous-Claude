import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentEq3
import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentIff

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem AuxNs353.coeff_iff_of_laurent_alg_hom_lem (D : AuxNs353 F K g) (j : K →ₐ[F] F⸨X⸩) :
    ∃ P : ValuationSubring K, ∀ y, y ∈ P ↔ 0 ≤ (j y).order ∧ (j y).coeff 0 ∈ D.O := by
  let S := (D.O.comap (laurentRingHomAlgHomDef_3 j)).map (aux_sym_1532 j).subtype
  have h (y : K) : y ∈ S ↔ 0 ≤ (j y).order ∧ (j y).coeff 0 ∈ D.O :=
    ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨iff_of_laurent_alg_hom_lem_3.1 x.2, hx⟩, fun h => ⟨⟨y, iff_of_laurent_alg_hom_lem_3.2 h.1⟩, h.2, rfl⟩⟩
  have pos (y : K) (hy : 0 < (j y).order) : y ∈ S :=
    (h y).2 ⟨hy.le, ((coeff_iff_of_laurent_lem_9 hy.le).1 hy).2 ▸ zero_mem _⟩
  refine ⟨⟨S, fun y => ?_⟩, h⟩
  have hi := aux_eq_lem_3735 j y
  rcases lt_trichotomy 0 (j y).order with h0 | h0 | h0
  · exact .inl (pos y h0)
  · rcases eq_or_ne y 0 with rfl | hy
    · exact .inl S.zero_mem
    have e : (j y).coeff 0 * (j y⁻¹).coeff 0 = 1 := (map_mul (laurentRingHomAlgHomDef_3 j) ⟨y, iff_of_laurent_alg_hom_lem_3.2 h0.le⟩
      ⟨y⁻¹, iff_of_laurent_alg_hom_lem_3.2 (by omega)⟩).symm.trans
        ((congrArg _ (Subtype.ext (mul_inv_cancel₀ hy))).trans (map_one _))
    refine (D.V.mem_or_inv_mem (algebraMap F K ((j y).coeff 0))).imp (fun hV => (h _).2 ⟨h0.le, (D.aux_sym_5914 _).1 hV⟩)
      fun hV => (h _).2 ⟨by omega, (D.aux_sym_5914 _).1 ?_⟩
    rwa [eq_inv_of_mul_eq_one_right e, map_inv₀]
  · exact .inr (pos _ (by omega))

theorem aux_lem_28320 : AuxNs2851 := by
  intro cl aux_sym_5923 on F K _ _ _ _ g D j ⟨⟨t, ht⟩, h1, h2⟩
  obtain ⟨P, hP⟩ := D.coeff_iff_of_laurent_alg_hom_lem j
  have hc := alg_hom_coeff_eq_of_laurent_lem_2 j
  have hR (f : K) (hf : f ∈ D.ring D.φ.1) := (hP f).1 (D.aux_lem_21301 P ((hP _).2 ⟨h1, h2⟩)
    (fun a => (hP _).2 ⟨iff_of_laurent_alg_hom_lem_3.1 (hc a).1, (hc a).2.symm ▸ a.2⟩) hf)
  let ch : D.ring D.φ.1 →+* D.O := ((laurentRingHomAlgHomDef_3 j).comp ((D.ring D.φ.1).subtype.codRestrict (aux_sym_1532 j)
    fun f => iff_of_laurent_alg_hom_lem_3.2 (hR f f.2).1)).codRestrict D.O fun f => (hR f f.2).2
  have hch (a : D.O) : ch ⟨_, (D.alg_hom_mem_lem_18 _).2 a⟩ = a := Subtype.ext (hc a).2
  have hq (f : D.ring D.φ.1) : f ∈ RingHom.ker ch ↔ (j f).coeff 0 = 0 := Subtype.ext_iff
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.O
  have hm : RingHom.ker ch ⊔ Ideal.span {⟨_, (D.alg_hom_mem_lem_18 _).2 π⟩} = (IsLocalRing.maximalIdeal D.O).comap ch := by
    rw [hπ.maximalIdeal_eq, sup_comm, RingHom.ker_eq_comap_bot, ← Ideal.comap_map_of_surjective ch fun a => ⟨_, hch a⟩,
      Ideal.map_span, Set.image_singleton, hch]
  have := D.aux_lem_19278 aux_sym_5923
  have := (D.aux_ne_zero_lem_507 cl aux_sym_5923 on).1
  have := RingHom.ker_isPrime ch
  obtain ⟨s, hs, hs0, u, hu, hd⟩ := aux_lem_41 D.aux_sym_27 (RingHom.ker ch) _ (D.ideal_ring_hom_eq_lem_9 aux_sym_5923 hπ)
    (fun h => hπ.ne_zero ((hch π).symm.trans h)) (hm ▸ Ideal.comap_isPrime _ _)
    ⟨⟨_, (D.alg_hom_mem_lem_18 _).1⟩ - ⟨_, (D.alg_hom_mem_lem_18 _).2 (ch ⟨_, (D.alg_hom_mem_lem_18 _).1⟩)⟩,
      by rw [RingHom.mem_ker, map_sub, hch, sub_self], fun h => D.regular.1 (by
        rw [map_sub, sub_eq_zero] at h
        exact (show D.ρ D.φ = _ from h) ▸ D.alg_hom_mem_lem_28 _ ⟨_, rfl⟩)⟩
  rw [hm, ← neg_mem_iff, neg_sub, Ideal.mem_comap, map_sub, map_one] at hu
  have hw : D.w ((j u).coeff 0) = 1 := (D.aux_iff_lem_14 _).1 (IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ hu)
  have hu0 : (j u).coeff 0 ≠ 0 := fun h => by simp [h] at hw
  have hs1 : s.1 ≠ 0 := fun h => hs0 (by rw [show s = 0 from Subtype.ext h, map_zero])
  have aux_sym_2075 (f : K) (hf : f ∈ D.ring D.φ.1) (h : (j f).coeff 0 = 0) : u * f / s ∈ D.ring D.φ.1 := by
    obtain ⟨r, hr⟩ := hd ⟨f, hf⟩ ((hq _).2 h)
    rw [show u * f = s * r.1 from congrArg Subtype.val hr, mul_div_cancel_left₀ _ hs1]
    exact r.2
  have hpos := (coeff_iff_of_laurent_lem_9 (hR s s.2).1).2 ⟨(map_ne_zero j).2 hs1, (hq s).1 hs⟩
  have unit (f : K) (hf : f ∈ D.ring D.φ.1) (h : (j f).coeff 0 ≠ 0) : f ≠ 0 ∧ (j f).order = 0 :=
    ⟨fun e => h (by simp [e]), (hR f hf).1.eq_of_not_lt' fun e => h ((coeff_iff_of_laurent_lem_9 e.le).1 e).2⟩
  refine ⟨s, u, s.2, u.2, ?_, (D.V.valuation_le_one (D.aux_sym_362 s)).antisymm
    (not_lt.1 fun h => hs0 ((D.aux_iff_lem_664 _).2 h)), hw, fun f hf => ⟨(hR f hf).1, (hR f hf).2, aux_sym_2075 f hf⟩⟩
  obtain ⟨a, ha, b, hb, aux_sym_989, rfl⟩ := coeff_ne_zero_of_laurent_alg_hom_lem_2 j _ (fun f hf => (hR f hf).1) (D.aux_lem_33464 cl aux_sym_5923) hpos
    u.2 hu0 aux_sym_2075 (y := t) (by omega)
  have ha0 : a ≠ 0 := fun e => by simp [e] at ht
  rw [div_eq_mul_inv, aux_eq_lem_16077 j ha0 (inv_ne_zero (unit b hb aux_sym_989).1), aux_eq_lem_3735, (unit b hb aux_sym_989).2] at ht
  have h := (hR _ (aux_sym_2075 a ha ((coeff_iff_of_laurent_lem_9 (hR a ha).1).1 (by omega)).2)).1
  rw [div_eq_mul_inv, aux_eq_lem_16077 j (mul_ne_zero (unit u u.2 hu0).1 ha0) (inv_ne_zero hs1), aux_eq_lem_3735,
    aux_eq_lem_16077 j (unit u u.2 hu0).1 ha0, (unit u u.2 hu0).2] at h
  omega

end aux_sym_5167.aux_sym_7962.Field
