import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662
open scoped NNReal Classical

namespace CoreArithmeticNs3938

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem core_arithmetic_eq_lem_16300 (j : CoreArithmeticValuesNs2 Ω F F) (a : Ω) : j.σ.symm (algebraMap Ω F a) = algebraMap Ω F (j.τ.symm a) :=
  j.symm.comm a

theorem submodule_matrix_abs_lt_lem (σ : F ≃+* F) (V : ValuationSubring F) :
    (V.comap σ.symm.toRingHom).comap σ.toRingHom = V := by
  ext a
  simp [ValuationSubring.mem_comap]

theorem val_exists_lem_196 (V : ValuationSubring F) (f : F →+* F) (x : F) :
    ∃ w, max 1 ((V.comap f).valuation x) = (V.comap f).valuation w ∧
      max 1 (V.valuation (f x)) = V.valuation (f w) := by
  by_cases h : V.valuation (f x) ≤ V.valuation (f 1)
  · have h' := (val_iff_lem_416 V f x 1).2 h
    simp only [map_one] at h h'
    exact ⟨1, by rw [max_eq_left h', map_one], by rw [max_eq_left h, map_one, map_one]⟩
  · have h' : ¬ (V.comap f).valuation x ≤ (V.comap f).valuation 1 := fun h' => h ((val_iff_lem_416 V f x 1).1 h')
    simp only [map_one] at h h'
    exact ⟨x, max_eq_right (not_le.1 h').le, max_eq_right (not_le.1 h).le⟩

theorem val_eq_lem_396 (W : ValuationSubring F) (f : F →+* F) {ι : Type} (s : Finset ι) (g : ι → F) (q : F)
    (h : W.valuation (f q) = s.sup fun i => W.valuation (f (g i))) :
    (W.comap f).valuation q = s.sup fun i => (W.comap f).valuation (g i) := by
  obtain ⟨a, -, h0, h1⟩ := val_exists_lem_154 W f s g
  rw [h0, val_iff_lem_466, ← h1, h]

variable [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (j : CoreArithmeticValuesNs2 Ω F F)

include hC in
theorem core_arithmetic_iff_lem_170 (P : Place Ω F) (m : ℤ) (f : F) : (P.convex_measure_le_lem_14 j).suppSumProdDef m (j.σ f) ↔ P.suppSumProdDef m f := by
  have h := (hC.val_fld_4910 Ω F F j P f).1
  rw [Place.suppSumProdDef, Place.suppSumProdDef, h, EmbeddingLike.map_eq_zero_iff]

include hC in
theorem core_arithmetic_eq_lem_18946 (X : Frame Ω F) (hx : j.σ X.x = X.x) (f : F) : X.D (j.σ f) = j.σ (X.D f) := by
  let D' : Derivation Ω F F :=
    { toFun := fun g => j.σ (X.D (j.σ.symm g))
      map_add' := fun g g' => by simp
      map_smul' := fun c g => by
        simp only [Algebra.smul_def, map_mul, core_arithmetic_eq_lem_16300, Derivation.leibniz, X.D.map_algebraMap, RingHom.id_apply]
        simp [j.comm]
      map_one_eq_zero' := by simp
      leibniz' := fun g g' => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
          RingEquiv.apply_symm_apply] }
  have hx' : j.σ.symm X.x = X.x := j.σ.symm_apply_eq.2 hx.symm
  have h1 : D' X.x = 1 := by
    change j.σ (X.D (j.σ.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  have h := hC.val_fld_2134 Ω F X.D D' X.x X.hD
  rw [h1, one_smul] at h
  have := congrArg (fun δ : Derivation Ω F F => δ (j.σ f)) h
  change j.σ (X.D (j.σ.symm (j.σ f))) = X.D (j.σ f) at this
  rw [RingEquiv.symm_apply_apply] at this
  exact this.symm

include hC in
theorem core_arithmetic_eq_lem_25672 (X : Frame Ω F) (hx : j.σ X.x = X.x) (P : Place Ω F) : X.K (P.convex_measure_le_lem_14 j) = X.K P := by
  have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have hz' : (P.convex_measure_le_lem_14 j).nat_deg_exists_lem (j.σ P.polynomial_rings_exists_lem_18) = 1 := by rw [(hC.val_fld_4910 Ω F F j P _).1, hz]
  rw [hC.val_fld_2682 Ω F X P _ hz, hC.val_fld_2682 Ω F X _ _ hz', core_arithmetic_eq_lem_18946 hC j X hx, (hC.val_fld_4910 Ω F F j P _).1]

include hC in
theorem artin_galois_iff_lem_136 (X : Frame Ω F) (hx : j.σ X.x = X.x) (m : ℤ) (q : F) : j.σ q ∈ X.R m 0 ↔ q ∈ X.R m 0 := by
  simp only [Frame.R, add_zero]
  rw [hC.val_fld_2362 Ω F, hC.val_fld_2362 Ω F]
  constructor
  · intro h P
    have := h (P.convex_measure_le_lem_14 j)
    rwa [Finsupp.smul_apply, core_arithmetic_eq_lem_25672 hC j X hx, ← Finsupp.smul_apply, core_arithmetic_iff_lem_170 hC j] at this
  · intro h P'
    obtain ⟨P, rfl⟩ := (Place.bij_eq_lem_30 j).2 P'
    rw [Finsupp.smul_apply, core_arithmetic_eq_lem_25672 hC j X hx, ← Finsupp.smul_apply, core_arithmetic_iff_lem_170 hC j]
    exact h P

include hC in
theorem core_arithmetic_eq_lem_4320 (X : Frame Ω F) (hx : j.σ X.x = X.x) (μ : Place Ω F → ℝ) (m : ℤ) {q : F} (hq : q ≠ 0) :
    matrixLinearDef_392 X (fun y => μ (y.convex_measure_le_lem_14 j.symm)) m (j.σ q) = matrixLinearDef_392 X μ m q := by
  have hinj := (Place.bij_eq_lem_30 j).1
  have hq' : j.σ q ≠ 0 := by simpa using hq
  have key : core_arithmetic_eq_lem_300 Ω (j.σ q) + m • X.K = Finsupp.mapDomain (Place.convex_measure_le_lem_14 j) (core_arithmetic_eq_lem_300 Ω q + m • X.K) := by
    ext P'
    obtain ⟨P, rfl⟩ := (Place.bij_eq_lem_30 j).2 P'
    rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, core_arithmetic_eq_lem_25672 hC j X hx, supp_eq_lem hC.val_fld_6160 hq', supp_eq_lem hC.val_fld_6160 hq,
      (hC.val_fld_4910 Ω F F j P q).1]
  unfold matrixLinearDef_392
  rw [key, Finsupp.sum_mapDomain_index_inj hinj]
  simp only [Place.core_arithmetic_eq_lem_13534]

end CoreArithmeticNs3938

open CoreArithmeticNs3938 in
theorem core_arithmetic_eq_lem_20084 : IsArtinGaloisEqPred1360 := by
  intro kt L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d μ 𝒱 z h_cont_hyp_126 hc
  have hC := kt.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hx : j.σ E.X.x = E.X.x := hj.x
  have hl : ∀ W : ValuationSubring F, E.l.sup W.valuation = E.l.sup fun q => W.valuation (j.σ q) :=
    fun W => Finset.sup_congr rfl fun q hq => by rw [hj.l q hq]
  have back : ∀ {ι : Type} (s : Finset ι) (g : ι → F) (q : F) (V : ValuationSubring F),
      (V.comap j.σ.symm.toRingHom).valuation (j.σ q) =
        (s.sup fun i => (V.comap j.σ.symm.toRingHom).valuation (j.σ (g i))) →
      V.valuation q = s.sup fun i => V.valuation (g i) := by
    intro ι s g q V h
    have := val_eq_lem_396 (V.comap j.σ.symm.toRingHom) j.σ.toRingHom s g q h
    rwa [submodule_matrix_abs_lt_lem] at this
  refine ⟨fun y => μ (y.convex_measure_le_lem_14 j.symm), 𝒱.image fun V => V.comap j.σ.symm.toRingHom,
    ⟨?_, ?_, ?_, ?_, ?_⟩, fun m q hq => core_arithmetic_eq_lem_4320 hC j E.X hx μ m hq⟩
  ·
    intro V hV a ha
    obtain ⟨V₀, h_step_hyp_53970, rfl⟩ := Finset.mem_image.1 hV
    rw [ValuationSubring.mem_comap]
    change j.σ.symm (algebraMap Ω F a) ∈ V₀
    rw [core_arithmetic_eq_lem_16300]
    apply hc.conjecture_proved_entry V₀ h_step_hyp_53970
    rw [h_cont_hyp_126, RingEquiv.apply_symm_apply]
    exact ha
  ·
    intro y V hV
    have hy : (y.convex_measure_le_lem_14 j.symm).convex_measure_le_lem_14 j = y := Place.bij_eq_lem_28 j y
    have h_step_hyp_53970 : ∀ f, f ∈ V.comap j.σ.toRingHom ↔ (y.convex_measure_le_lem_14 j.symm).suppSumProdDef 0 f ∧
        b'.1 ((y.convex_measure_le_lem_14 j.symm).val f) ≤ 1 := by
      intro f
      have h1 := core_arithmetic_iff_lem_170 hC j (y.convex_measure_le_lem_14 j.symm) 0 f
      have h2 := (hC.val_fld_4910 Ω F F j (y.convex_measure_le_lem_14 j.symm) f).2
      rw [hy] at h1 h2
      rw [ValuationSubring.mem_comap]
      change j.σ f ∈ V ↔ _
      rw [hV, h1, h2, h_cont_hyp_126]
    obtain ⟨c, hc0, hlg, hle⟩ := hc.depth _ _ h_step_hyp_53970
    refine ⟨j.τ c, (map_ne_zero j.τ).2 hc0, ?_, ?_⟩
    · rw [← h_cont_hyp_126]
      exact hlg
    · obtain ⟨as, -, hs0, hs1⟩ := val_exists_lem_154 V j.σ.toRingHom d fun i => i.s
      obtain ⟨complex_analytic_eq_lem_432, -, hg0, hg1⟩ := val_exists_lem_154 V j.σ.toRingHom d fun i => i.g.2
      obtain ⟨al, -, h_ne_zero_hyp_608, val_fld_1682⟩ := val_exists_lem_154 V j.σ.toRingHom E.l id
      obtain ⟨w, hw0, hw1⟩ := val_exists_lem_196 V j.σ.toRingHom (algebraMap Ω F t)
      have ht : algebraMap Ω F t = j.σ (algebraMap Ω F t) := by rw [j.comm, hj.base]
      have key : (V.comap j.σ.toRingHom).valuation ((algebraMap Ω F c * as) ^ 3 * al) ≤
          (V.comap j.σ.toRingHom).valuation (complex_analytic_eq_lem_432 ^ 3 * w ^ E.k) := by
        simp only [map_mul, map_pow]
        rw [← hs0, ← hg0, ← hw0, ← h_ne_zero_hyp_608]
        exact hle
      have artin_galois_eq_lem_4406 := (val_iff_lem_416 V j.σ.toRingHom _ _).1 key
      simp only [map_mul, map_pow] at artin_galois_eq_lem_4406
      change (V.valuation (algebraMap Ω F (j.τ c)) * mvpoly_poly_ideal_mem_lem_34 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) V) ^ 3 * E.l.sup V.valuation ≤
        sumDef_8 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) V ^ 3 * (max 1 (V.valuation (algebraMap Ω F t))) ^ E.k
      rw [mvpoly_poly_ideal_mem_lem_34, sumDef_8, Finset.sup_image, Finset.sup_image, hl V, ← j.comm]
      conv_rhs => rw [ht]
      exact (le_of_eq_of_le (by rw [← hs1, ← val_fld_1682]; rfl) artin_galois_eq_lem_4406).trans (le_of_eq (by rw [← hg1, ← hw1]; rfl))
  ·
    intro q hq polynomial_rings_eq_lem_1442 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have coeff_ne_zero_of_val_lem : j.σ.symm q ≠ 0 := by simpa using polynomial_rings_eq_lem_1442
    rw [← hq', core_arithmetic_eq_lem_4320 hC j E.X hx μ _ coeff_ne_zero_of_val_lem]
    refine hc.top _ ((artin_galois_iff_lem_136 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) coeff_ne_zero_of_val_lem fun V h_step_hyp_53970 => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ h_step_hyp_53970), sumDef_8, Finset.sup_image]
    rfl
  ·
    intro q hq polynomial_rings_eq_lem_1442 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have coeff_ne_zero_of_val_lem : j.σ.symm q ≠ 0 := by simpa using polynomial_rings_eq_lem_1442
    rw [← hq', core_arithmetic_eq_lem_4320 hC j E.X hx μ _ coeff_ne_zero_of_val_lem]
    refine hc.twist _ ((artin_galois_iff_lem_136 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) coeff_ne_zero_of_val_lem fun V h_step_hyp_53970 => back d _ _ V ?_
    rw [hq', hV _ (Finset.mem_image_of_mem _ h_step_hyp_53970), mvpoly_poly_ideal_mem_lem_34, Finset.sup_image]
    rfl
  ·
    intro q hq polynomial_rings_eq_lem_1442 hV
    have hq' : j.σ (j.σ.symm q) = q := RingEquiv.apply_symm_apply _ _
    have coeff_ne_zero_of_val_lem : j.σ.symm q ≠ 0 := by simpa using polynomial_rings_eq_lem_1442
    rw [← hq', core_arithmetic_eq_lem_4320 hC j E.X hx μ _ coeff_ne_zero_of_val_lem]
    refine hc.can _ ((artin_galois_iff_lem_136 hC j E.X hx _ _).1 (by rw [hq']; exact hq)) coeff_ne_zero_of_val_lem fun V h_step_hyp_53970 => ?_
    have := back E.l id (j.σ.symm q) V (by rw [hq', hV _ (Finset.mem_image_of_mem _ h_step_hyp_53970), hl]; rfl)
    exact this

end Arithmetic2.Parshin.ArtinGaloisNs2
