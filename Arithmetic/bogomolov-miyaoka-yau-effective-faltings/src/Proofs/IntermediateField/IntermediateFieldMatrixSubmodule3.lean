import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.Valuation.ValuationMatrixDet8
import Proofs.Valuation.ValuationMatrixSubmoduleLe
import Proofs.Valuation.ValuationSubmoduleAlgHom2
import Proofs.IntermediateField.IntermediateFieldValuationMatrix19

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

open AuxNs5317 in
theorem aux_sym_2355 : auxDef_3031 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE j hj b b' n N d d' y hm ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (o.k.form.fld_695 Ω F E.X j hj.x).1
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  have hT : ∀ (a : F) w, auxDef_889 j ρ (a • w) = (j.σ : F →+* F) a • auxDef_889 j ρ w := fun a w => by ext <;> simp [auxDef_889]
  have hu : ∀ e, auxDef_889 j ρ (up F e) = up F (j.τ ∘ e) := fun e => by simpa using aux_eq_lem_3768 (j := j) 1 e
  obtain ⟨μ', aux_sym_2726, aux_sym_838, -⟩ := o.fld_2749 L Ω F t hb hg ρ r E η ξ hE j hj b b' n d μ 𝒱 _ hm h3
  have fl : ∀ e : Finset (AuxNs5020 Ω F ρ), AuxNs5708 d e → AuxNs5708 (d.image (AuxNs5020.aux_sym_192 j)) (e.image (AuxNs5020.aux_sym_192 j)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have := aux_mem_lem_23 (j.σ : F →+* F) (fun _ h => h) _ hT (U := aux_sym_5846 (aux_sym_7356 (e.image (AuxNs5020.aux_sym_192 j))) V)
      (fun s hs => Submodule.subset_span (by rw [eq_of_finset_lem_385]; exact ⟨s, hs, rfl⟩))
      (he (V.comap (j.σ : F →+* F)) (fun a => by
        rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
        exact hV _) i hi (j.τ.symm ∘ v))
    rwa [aux_eq_lem_3768, show j.τ ∘ j.τ.symm ∘ v = v from funext fun _ => by simp] at this
  refine ⟨⟨aux_lem_6229 hj hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_, ?_⟩, z, μ', aux_sym_2726, of_finset_lem_394 hj hm h2, aux_sym_838⟩
  · obtain ⟨u, x, z, m, _, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, rfl⟩, hl⟩ := hF.aux_sym_3124 _ (ring_hom_comap_of_valuation_lem h hV)
    refine ⟨1 * j.σ u, j.σ x, j.σ z, j.σ m, j.τ ∘ (c • p₀), auxDef_889 j ρ l, by simpa using hu0, by simpa using hx,
      by rw [one_mul, ← ring_hom_comap_eq_lem_5, hvu, ring_hom_comap_eq_of_finset_lem], ?_, (iff_of_valuation_nnreal_lem_4 h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [← Finset.mem_coe, eq_of_finset_lem_357]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, ?_⟩
    · have := congrArg (ringHomComapDef_5 j.σ V) heq
      rwa [eq_of_ring_hom_comap_lem, eq_of_ring_hom_comap_lem, eq_of_ring_hom_comap_lem_2, eq_of_ring_hom_comap_lem_2, ring_hom_comap_eq_lem_5, ← aux_eq_lem_5002 hj, ← ring_hom_comap_eq_lem_4 hj, ← aux_eq_lem_12904, map_mul,
        ← one_mul (j.σ u)] at this
    · rw [← hu]
      refine hl.map (j.σ : F →+* F) (fun _ h => h) _ hT (fun _ => rfl) (aux_eq_lem_5907 hj) 1 ?_ ?_
        (fun g hg => by rw [aux_lem_15438, ← eq_of_finset_lem_385]; exact Submodule.subset_span hg) (by rw [aux_lem_15438, eq_of_finset_lem_385])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, (iff_of_valuation_nnreal_lem_4 h d _).2 he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [auxDef_4935, AuxNs5020.aux_sym_192, Prod.map] using aux_eq_lem_12707 hj hD 1 i.φ⟩
  · obtain ⟨c, hc⟩ := hF.fld_1326
    refine ⟨c, ?_⟩
    rw [aux_eq_lem_76 h]
    rintro _ ⟨v, aux_sym_6589, rfl⟩
    have := hc v aux_sym_6589
    rwa [h, map_mul, map_sub, hj.base, hj.const, ← eq_of_ring_hom_lem_416 j.τ _ _ hj.κ] at this

theorem aux_lem_187 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d : Finset (AuxNs5020 Ω F ρ)} (h : aux_sym_7570 E n d) (V : ValuationSubring F) : ∃ i ∈ d, aux_sym_6786 d V = V.valuation i.s :=
  Finset.exists_mem_eq_sup d (h.base.1.imp fun _ h => h.1) _

theorem AuxNs5708.le {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d d' : Finset (AuxNs5020 Ω F ρ)} (hf : AuxNs5708 d d') (h : aux_sym_7570 E n d) {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) {s : F} (hs : V.valuation s ≤ aux_sym_6786 d V) (e : Fin ρ → Ω) :
    s • up F e ∈ aux_sym_5846 (aux_sym_7356 d') V := by
  obtain ⟨i, hi, e1⟩ := aux_lem_187 h V
  by_cases h0 : i.s = 0
  · rw [e1, h0, map_zero, le_zero_iff, map_eq_zero] at hs
    simp [hs]
  · exact mem_of_submodule_lem_78 h0 ((aux_lem_474 V h0).1 (e1 ▸ hs)) (hf V hV i hi e)

open AuxNs18.AuxNs407 in
theorem aux_sym_9708 : auxDef_2817 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' e e' y ⟨hF, z, μ, 𝒱, h2, h3⟩ hs hs' hd hd'
  have fl : ∀ f f' : Finset (AuxNs5020 Ω F ρ), f ⊆ f' → AuxNs5708 d f → AuxNs5708 e f' := fun f f' hf h V hV i hi v =>
    Submodule.span_mono (aux_lem_22901 hf) (h.le hF.adm hV
      (aux_eq_lem_8609 hs hd (fun a _ => hV a) ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi) v)
  refine ⟨⟨aux_lem_2103 hs hd E n hF.adm, ⟨fl _ _ hs hF.fill.1, fl _ _ hs' hF.fill.2⟩, fun V hV => ?_,
    aux_eq_lem_76 hs hd ▸ hF.fld_1326⟩, z, μ, 𝒱, aux_lem_20613 hs hd E h2, aux_lem_254 hs hd E n o.k.aux_sym_5632 t h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := hF.aux_sym_3124 _ hV
  refine ⟨1 * u, x, z, m, p, l, by simpa using hu0, hx, by rw [one_mul, hvu, aux_eq_lem_8609 hs hd hV],
    by rw [one_mul, aux_eq_lem_13125 hs hd hV, heq], aux_eq_lem_76 hs hd ▸ hp, ⟨c, p₀, subset_of_finset_lem_9 hs hp₀, e1⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 1
      (fun _ h => aux_eq_lem_76 hs hd ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨i, hs hi, h⟩) (fun g hg => ?_) ?_⟩
  · simpa [aux_lem_15438, ← submodule_eq_lem_41 hs hd hV] using Submodule.subset_span hg
  · simp only [aux_lem_15438, AddMonoidHom.id_apply, Set.image_id']
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_mono (aux_lem_22901 hs'))
    obtain ⟨i, hi, rfl⟩ := eq_of_finset_lem_207 hg
    exact hd' i hi V hV

open AuxNs18.AuxStruct286 in
theorem aux_sym_5964 : auxDef_3791 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' y c hc ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hc' : algebraMap Ω F c ≠ 0 := by simpa using hc
  have fl : ∀ e : Finset (AuxNs5020 Ω F ρ), AuxNs5708 d e → AuxNs5708 (d.image (AuxNs5020.aux_sym_10448 c)) (e.image (AuxNs5020.aux_sym_10448 c)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    rw [aux_sym_5846, alg_hom_finset_lem_3, submodule_iff_lem_15 hc', show (i.aux_sym_10448 c).s = _ from Algebra.smul_def c i.s, mul_smul,
      inv_smul_smul₀ hc']
    exact he V hV i hi v
  refine ⟨⟨aux_lem_5828 hc hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    (eq_of_valuation_nnreal_lem_14 (d := d) b.1 hc).symm ▸ hF.fld_1326⟩, z, μ, 𝒱, aux_lem_29699 hc h2, of_finset_lem_186 o.k.aux_sym_5632.aux_sym_7194 o.k.aux_sym_5632.fld_124 hc h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.aux_sym_3124 _ hV
  refine ⟨algebraMap Ω F c * u, x, z, m, p, l, mul_ne_zero hc' hu0, hx, by rw [map_mul, hvu, alg_hom_eq_lem_394], ?_,
    (eq_of_valuation_nnreal_lem_14 (d := d) b.1 hc).symm ▸ hp, ⟨c₀ / c, c • p₀, by rw [← Finset.mem_coe, finset_lem_51]; exact ⟨p₀, hp₀, rfl⟩,
      by rw [smul_smul, div_mul_cancel₀ _ hc, e1]⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _
      (fun _ h => (eq_of_valuation_nnreal_lem_14 (d := d) b.1 hc).symm ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
      (fun g hg => ?_) (by simp [aux_sym_251, alg_hom_finset_lem_3])⟩
  · rw [alg_hom_eq_lem_226, mul_pow, mul_assoc, heq, mul_left_comm x, map_mul _ _ (x * u), mul_pow, mul_assoc]
  · rw [alg_hom_finset_lem_3] at hg
    exact Submodule.subset_span (by simpa using hg)

open AuxNs18.AuxNs393 in
theorem aux_sym_4835 : auxDef_10129 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE m hm n N b d d' y ⟨hF, z, μ, 𝒱, h2, h3⟩
  let T : aux_sym_5458 F ρ →ₗ[F] aux_sym_5458 F ρ := (m.map (algebraMap Ω F)).vecMulLinear.prodMap LinearMap.id
  have hg' : ∀ e : Finset (AuxNs5020 Ω F ρ), (aux_sym_7356 (e.image (AuxNs5020.aux_sym_78 m)) : Set (aux_sym_5458 F ρ)) = T '' aux_sym_7356 e := fun e => by
    rw [alg_hom_eq_of_matrix_finset_lem, Finset.coe_image]
    rfl
  have hu : ∀ e, T (up F e) = up F (e ᵥ* m) := fun e => by
    ext <;> simp [T, up, Matrix.vecMul, dotProduct]
  have fl : ∀ e : Finset (AuxNs5020 Ω F ρ), AuxNs5708 d e → AuxNs5708 (d.image (AuxNs5020.aux_sym_78 m)) (e.image (AuxNs5020.aux_sym_78 m)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    obtain ⟨v, rfl⟩ := (aux_sym_3349 m hm).surjective v
    have := aux_mem_lem_1601 T (U := aux_sym_5846 (aux_sym_7356 (e.image (AuxNs5020.aux_sym_78 m))) V)
      (fun s hs => Submodule.subset_span (by rw [hg']; exact ⟨s, hs, rfl⟩)) (he V hV i hi v)
    rwa [map_smul, hu] at this
  refine ⟨⟨of_matrix_det_lem_49 E m hm n d hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    alg_hom_le_of_valuation_matrix_lem t E m hm _ d hF.fld_1326⟩, z, μ, 𝒱, of_valuation_matrix_lem E m hm _ d z y h2, of_valuation_matrix_lem_2 t E m n _ d μ 𝒱 _ h3⟩
  obtain ⟨u, x, z, m', p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.aux_sym_3124 _ hV
  refine ⟨1 * u, x, z, m', p ᵥ* m, T l, by simpa using hu0, hx, by rw [one_mul, hvu, eq_of_matrix_finset_lem_3],
    by rw [one_mul, eq_of_matrix_finset_lem_8]; exact heq, by rw [eq_of_valuation_matrix_lem _ m hm]; exact ⟨p, hp, rfl⟩,
    ⟨c₀, p₀ ᵥ* m, by rw [eq_of_matrix_finset_lem_5]; exact Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.smul_vecMul]⟩, ?_⟩
  rw [← hu]
  refine hl.map (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul (fun _ => rfl) (alg_hom_eq_of_matrix_lem_19 E.κ m) 1 ?_
    (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
    (fun g hg => by rw [aux_lem_15438]; exact Submodule.subset_span (hg' d ▸ hg)) (by rw [aux_lem_15438, hg']; rfl)
  rintro _ ⟨e, he, rfl⟩
  exact ⟨_, by rw [eq_of_valuation_matrix_lem _ m hm]; exact ⟨e, he, rfl⟩, (hu e).symm⟩

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
