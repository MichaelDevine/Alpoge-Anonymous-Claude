import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291
open scoped NNReal Classical

namespace AuxNs6753

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem alg_hom_eq_lem_255 (j : AuxNs1877 Ω F F) (a : Ω) : j.σ.symm (algebraMap Ω F a) = algebraMap Ω F (j.τ.symm a) :=
  j.symm.comm a

theorem aux_eq_lem_255 (σ : F ≃+* F) (V : ValuationSubring F) :
    (V.comap σ.symm.toRingHom).comap σ.toRingHom = V := by
  ext a
  simp [ValuationSubring.mem_comap]

theorem comap_eq_of_ring_hom_lem_8 (V : ValuationSubring F) (f : F →+* F) (x : F) :
    ∃ w, max 1 ((V.comap f).valuation x) = (V.comap f).valuation w ∧
      max 1 (V.valuation (f x)) = V.valuation (f w) := by
  by_cases h : V.valuation (f x) ≤ V.valuation (f 1)
  · have h' := (comap_iff_of_ring_hom_lem_28 V f x 1).2 h
    simp only [map_one] at h h'
    exact ⟨1, by rw [max_eq_left h', map_one], by rw [max_eq_left h, map_one, map_one]⟩
  · have h' : ¬ (V.comap f).valuation x ≤ (V.comap f).valuation 1 := fun h' => h ((comap_iff_of_ring_hom_lem_28 V f x 1).1 h')
    simp only [map_one] at h h'
    exact ⟨x, max_eq_right (not_le.1 h').le, max_eq_right (not_le.1 h).le⟩

theorem comap_eq_of_ring_hom_finset_lem (W : ValuationSubring F) (f : F →+* F) {ι : Type} (s : Finset ι) (g : ι → F) (q : F)
    (h : W.valuation (f q) = s.sup fun i => W.valuation (f (g i))) :
    (W.comap f).valuation q = s.sup fun i => (W.comap f).valuation (g i) := by
  obtain ⟨a, -, h0, h1⟩ := comap_eq_zero_of_ring_hom_finset_lem W f s g
  rw [h0, comap_iff_of_ring_hom_lem_31, ← h1, h]

variable [AuxNs699 Ω F] (hC : AuxNs2638) (j : AuxNs1877 Ω F F)

include hC in
theorem aux_iff_lem_290 (P : aux_sym_9762 Ω F) (m : ℤ) (f : F) : (P.aux_sym_166 j).aux_decl_218 m (j.σ f) ↔ P.aux_decl_218 m f := by
  have h := (hC.fld_2163 Ω F F j P f).1
  rw [aux_sym_9762.aux_decl_218, aux_sym_9762.aux_decl_218, h, EmbeddingLike.map_eq_zero_iff]

include hC in
theorem aux_eq_lem_12263 (X : Frame Ω F) (hx : j.σ X.x = X.x) (f : F) : X.D (j.σ f) = j.σ (X.D f) := by
  let D' : Derivation Ω F F :=
    { toFun := fun g => j.σ (X.D (j.σ.symm g))
      map_add' := fun g g' => by simp
      map_smul' := fun c g => by
        simp only [Algebra.smul_def, map_mul, alg_hom_eq_lem_255, Derivation.leibniz, X.D.map_algebraMap, RingHom.id_apply]
        simp [j.comm]
      map_one_eq_zero' := by simp
      leibniz' := fun g g' => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
          RingEquiv.apply_symm_apply] }
  have hx' : j.σ.symm X.x = X.x := j.σ.symm_apply_eq.2 hx.symm
  have h1 : D' X.x = 1 := by
    change j.σ (X.D (j.σ.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  have h := hC.fld_949 Ω F X.D D' X.x X.hD
  rw [h1, one_smul] at h
  have := congrArg (fun δ : Derivation Ω F F => δ (j.σ f)) h
  change j.σ (X.D (j.σ.symm (j.σ f))) = X.D (j.σ f) at this
  rw [RingEquiv.symm_apply_apply] at this
  exact this.symm

include hC in
theorem aux_eq_lem_16566 (X : Frame Ω F) (hx : j.σ X.x = X.x) (P : aux_sym_9762 Ω F) : X.K (P.aux_sym_166 j) = X.K P := by
  have hz := P.aux_eq_lem_12895 hC.fld_1474
  have hz' : (P.aux_sym_166 j).aux_sym_61 (j.σ P.aux_sym_350) = 1 := by rw [(hC.fld_2163 Ω F F j P _).1, hz]
  rw [hC.fld_1197 Ω F X P _ hz, hC.fld_1197 Ω F X _ _ hz', aux_eq_lem_12263 hC j X hx, (hC.fld_2163 Ω F F j P _).1]

include hC in
theorem aux_iff_lem_444 (X : Frame Ω F) (hx : j.σ X.x = X.x) (m : ℤ) (q : F) : j.σ q ∈ X.R m 0 ↔ q ∈ X.R m 0 := by
  simp only [Frame.R, add_zero]
  rw [hC.aux_sym_3971 Ω F, hC.aux_sym_3971 Ω F]
  constructor
  · intro h P
    have := h (P.aux_sym_166 j)
    rwa [Finsupp.smul_apply, aux_eq_lem_16566 hC j X hx, ← Finsupp.smul_apply, aux_iff_lem_290 hC j] at this
  · intro h P'
    obtain ⟨P, rfl⟩ := (aux_sym_9762.aux_bijective_lem_27 j).2 P'
    rw [Finsupp.smul_apply, aux_eq_lem_16566 hC j X hx, ← Finsupp.smul_apply, aux_iff_lem_290 hC j]
    exact h P

include hC in
theorem aux_eq_lem_2932 (X : Frame Ω F) (hx : j.σ X.x = X.x) (μ : aux_sym_9762 Ω F → ℝ) (m : ℤ) {q : F} (hq : q ≠ 0) :
    sum_aux_3 X (fun y => μ (y.aux_sym_166 j.symm)) m (j.σ q) = sum_aux_3 X μ m q := by
  have hinj := (aux_sym_9762.aux_bijective_lem_27 j).1
  have hq' : j.σ q ≠ 0 := by simpa using hq
  have key : aux_decl_448 Ω (j.σ q) + m • X.K = Finsupp.mapDomain (aux_sym_9762.aux_sym_166 j) (aux_decl_448 Ω q + m • X.K) := by
    ext P'
    obtain ⟨P, rfl⟩ := (aux_sym_9762.aux_bijective_lem_27 j).2 P'
    rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, aux_eq_lem_16566 hC j X hx, aux_sym_171 hC.fld_2726 hq', aux_sym_171 hC.fld_2726 hq,
      (hC.fld_2163 Ω F F j P q).1]
  unfold sum_aux_3
  rw [key, Finsupp.sum_mapDomain_index_inj hinj]
  simp only [aux_sym_9762.aux_eq_lem_8697]

end AuxNs6753

open AuxNs6753 in
theorem aux_sym_8640 : auxDef_8864 := by
  intro kt L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d μ 𝒱 z h_step_27897 hc
  have hC := kt.aux_sym_5632
  have hx : j.σ E.X.x = E.X.x := hj.x
  have hl : ∀ W : ValuationSubring F, E.l.sup W.valuation = E.l.sup fun q => W.valuation (j.σ q) :=
    fun W => Finset.sup_congr rfl fun q hq => by rw [hj.l q hq]
  have back : ∀ {ι : Type} (s : Finset ι) (g : ι → F) (q : F) (V : ValuationSubring F),
      (V.comap j.σ.symm.toRingHom).valuation (j.σ q) =
        (s.sup fun i => (V.comap j.σ.symm.toRingHom).valuation (j.σ (g i))) →
      V.valuation q = s.sup fun i => V.valuation (g i) := by
    intro ι s g q V h
    have := comap_eq_of_ring_hom_finset_lem (V.comap j.σ.symm.toRingHom) j.σ.toRingHom s g q h
    rwa [aux_eq_lem_255] at this
  refine ⟨fun y => μ (y.aux_sym_166 j.symm), 𝒱.image fun V => V.comap j.σ.symm.toRingHom,
    ⟨?_, ?_, ?_, ?_, ?_⟩, fun m q hq => aux_eq_lem_2932 hC j E.X hx μ m hq⟩
  ·
    intro V hV a ha
    obtain ⟨V₀, h_step_47763, rfl⟩ := Finset.mem_image.1 hV
    rw [ValuationSubring.mem_comap]
    change j.σ.symm (algebraMap Ω F a) ∈ V₀
    rw [alg_hom_eq_lem_255]
    apply hc.aux_sym_8590 V₀ h_step_47763
    rw [h_step_27897, RingEquiv.apply_symm_apply]
    exact ha
  ·
    intro y V hV
    have hy : (y.aux_sym_166 j.symm).aux_sym_166 j = y := aux_sym_9762.aux_eq_lem_7345 j y
    have h_step_47763 : ∀ f, f ∈ V.comap j.σ.toRingHom ↔ (y.aux_sym_166 j.symm).aux_decl_218 0 f ∧
        b'.1 ((y.aux_sym_166 j.symm).val f) ≤ 1 := by
      intro f
      have h1 := aux_iff_lem_290 hC j (y.aux_sym_166 j.symm) 0 f
      have h2 := (hC.fld_2163 Ω F F j (y.aux_sym_166 j.symm) f).2
      rw [hy] at h1 h2
      rw [ValuationSubring.mem_comap]
      change j.σ f ∈ V ↔ _
      rw [hV, h1, h2, h_step_27897]
    obtain ⟨c, hc0, hlg, hle⟩ := hc.depth _ _ h_step_47763
    refine ⟨j.τ c, (map_ne_zero j.τ).2 hc0, ?_, ?_⟩
    · rw [← h_step_27897]
      exact hlg
    · obtain ⟨as, -, hs0, hs1⟩ := comap_eq_zero_of_ring_hom_finset_lem V j.σ.toRingHom d fun i => i.s
      obtain ⟨aux_sym_4870, -, hg0, hg1⟩ := comap_eq_zero_of_ring_hom_finset_lem V j.σ.toRingHom d fun i => i.g.2
      obtain ⟨al, -, h_step_17229, aux_sym_2961⟩ := comap_eq_zero_of_ring_hom_finset_lem V j.σ.toRingHom E.l id
      obtain ⟨w, hw0, hw1⟩ := comap_eq_of_ring_hom_lem_8 V j.σ.toRingHom (algebraMap Ω F t)
      have ht : algebraMap Ω F t = j.σ (algebraMap Ω F t) := by rw [j.comm, hj.base]
      have key : (V.comap j.σ.toRingHom).valuation ((algebraMap Ω F c * as) ^ 3 * al) ≤
          (V.comap j.σ.toRingHom).valuation (aux_sym_4870 ^ 3 * w ^ E.k) := by
        simp only [map_mul, map_pow]
        rw [← hs0, ← hg0, ← hw0, ← h_step_17229]
        exact hle
      have aux_sym_4918 := (comap_iff_of_ring_hom_lem_28 V j.σ.toRingHom _ _).1 key
      simp only [map_mul, map_pow] at aux_sym_4918
      change (V.valuation (algebraMap Ω F (j.τ c)) * aux_sym_6786 (d.image (AuxNs5020.aux_sym_192 j)) V) ^ 3 * E.l.sup V.valuation ≤
        aux_sym_178 (d.image (AuxNs5020.aux_sym_192 j)) V ^ 3 * (max 1 (V.valuation (algebraMap Ω F t))) ^ E.k
      rw [aux_sym_6786, aux_sym_178, Finset.sup_image, Finset.sup_image, hl V, ← j.comm]
      conv_rhs => rw [ht]
      exact (le_of_eq_of_le (by rw [← hs1, ← aux_sym_2961]; rfl) aux_sym_4918).trans (le_of_eq (by rw [← hg1, ← hw1]; rfl))
  ·
    intro q hq aux_sym_2439 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have aux_sym_8036 : j.σ.symm q ≠ 0 := by simpa using aux_sym_2439
    rw [← hq', aux_eq_lem_2932 hC j E.X hx μ _ aux_sym_8036]
    refine hc.top _ ((aux_iff_lem_444 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) aux_sym_8036 fun V h_step_47763 => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ h_step_47763), aux_sym_178, Finset.sup_image]
    rfl
  ·
    intro q hq aux_sym_2439 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have aux_sym_8036 : j.σ.symm q ≠ 0 := by simpa using aux_sym_2439
    rw [← hq', aux_eq_lem_2932 hC j E.X hx μ _ aux_sym_8036]
    refine hc.twist _ ((aux_iff_lem_444 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) aux_sym_8036 fun V h_step_47763 => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ h_step_47763), aux_sym_6786, Finset.sup_image]
    rfl
  ·
    intro q hq aux_sym_2439 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have aux_sym_8036 : j.σ.symm q ≠ 0 := by simpa using aux_sym_2439
    rw [← hq', aux_eq_lem_2932 hC j E.X hx μ _ aux_sym_8036]
    refine hc.can _ ((aux_iff_lem_444 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) aux_sym_8036 fun V h_step_47763 => ?_
    have := back E.l id (j.σ.symm q) V (by rw [hq', hV _ (Finset.mem_image_of_mem _ h_step_47763), hl]; rfl)
    exact this

end aux_sym_5167.AuxNs6225.AuxNs18
