import Proofs.PowerSeries.PowerSeriesFinsetCoeff
import Proofs.Derivation.DerivationLinearMapRingHom2
import Proofs.IntermediateField.IntermediateFieldPowerSeriesSubmodule
import Proofs.IntermediateField.IntermediateFieldPolyPowerSeries

namespace aux_sym_5167.AuxNs6291.AuxNs4657

namespace AuxNs2386

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem power_series_alg_hom_mem_of_ring_hom_lem (φ : F →+* PowerSeries F) (g : PowerSeries Ω) :
    PowerSeries.map (algebraMap Ω F) g ∈ aux_sym_1281 Ω φ :=
  Subring.subset_closure (Or.inl ⟨g, rfl⟩)

theorem mem_of_power_series_ring_hom_lem_2 (φ : F →+* PowerSeries F) (f : F) : φ f ∈ aux_sym_1281 Ω φ :=
  Subring.subset_closure (Or.inr ⟨f, rfl⟩)

end AuxNs2386

open PowerSeries AuxNs2386

theorem aux_sym_808 : AuxNs1654 := by
  intro hL h_step_40647 Ω F _ _ _ _ h_step_25907 hg d aux_sym_8385 ⟨a, ha, aux_sym_10493⟩ μ hμ
  have : CharZero Ω := h_step_25907.fld_2218
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨x, hxt, -⟩ := h_step_25907.aux_sym_1031
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hxt (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.aux_sym_4124 Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  obtain ⟨aux_sym_9950, h_step_24047⟩ := h_step_40647 Ω d
  obtain ⟨aux_sym_10123, h_step_38690⟩ := h_step_40647 F a
  let aux_sym_2105 : F →+ F := AddMonoidHom.mk' (fun f => a f) (map_add a)
  let T : F →+ F := AddMonoidHom.mk' (fun q => a q + 3 * q * X.D (a X.x)) fun f g => by
    simp only [map_add]; ring
  have hT : ∀ f g, T (f * g) = aux_sym_2105 f * g + f * T g := fun f g => by
    simp only [T, aux_sym_2105, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul]; ring
  have h_step_52279 : ∀ f, aux_sym_10123 f = powerSeriesDef aux_sym_2105 f := fun f => by
    ext n; rw [h_step_38690, coeff_eq_lem_42]; rfl
  have h_step_25556 : ∀ (n : ℕ) (c : Ω), a^[n] (algebraMap Ω F c) = algebraMap Ω F (d^[n] c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ha, ih]
  have hd : ∀ c, aux_sym_10123 (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (aux_sym_9950 c) := fun c => by
    ext n; rw [h_step_38690, coeff_map, h_step_24047, h_step_25556, map_rat_smul]
  have hC : ∀ z : ℂ, aux_sym_9950 (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z) := fun z => by
    ext n; rw [h_step_24047, coeff_C]
    rcases n with _ | n
    · simp
    · rw [Function.iterate_succ_apply, aux_sym_8385, Function.iterate_fixed (map_zero d)]; simp
  let V := X.R 3 0
  have : FiniteDimensional Ω V := hL.fld_1753 Ω F _
  let aux_sym_3121 : F → PowerSeries F := powerSeriesDef T
  have h_step_24441 : ∀ (n : ℕ), ∀ q ∈ V, T^[n] q ∈ V := by
    intro n
    induction n with
    | zero => intro q hq; exact hq
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      exact ih _ (aux_mem_lem_15 hL X ha aux_sym_10493 hq)
  have h_step_50774 : ∀ q ∈ V, ∀ n, coeff n (aux_sym_3121 q) ∈ V := fun q hq n => by
    rw [coeff_eq_lem_42, Rat.smul_def, ← map_ratCast (algebraMap Ω F), ← Algebra.smul_def]
    exact V.smul_mem _ (h_step_24441 n q hq)
  have h_step_47073 : ∀ q, q ≠ 0 → aux_sym_3121 q ≠ 0 := fun q hq h => by
    have := aux_eq_lem_15510 T q
    rw [show powerSeriesDef T q = 0 from h, map_zero] at this
    exact hq this.symm
  have h_step_28292 : ∀ f q, aux_sym_3121 (f * q) = aux_sym_10123 f * aux_sym_3121 q := fun f q => by
    rw [h_step_52279]; exact aux_eq_lem_3982 aux_sym_2105 T hT f q
  let b := Module.finBasis Ω V
  have h_step_817 : ∀ q ∈ V, aux_sym_3121 q ∈ aux_sym_1281 Ω (PowerSeries.C (R := F)) := fun q hq => by
    rw [← power_series_alg_hom_eq_of_coeff_lem b (aux_sym_3121 q) (h_step_50774 q hq)]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (power_series_alg_hom_mem_of_ring_hom_lem _ _) (mem_of_power_series_ring_hom_lem_2 _ _)
  have hgen := hL.fld_1789 Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  have h1 : ∀ f, ∃ u ∈ aux_sym_1281 Ω (PowerSeries.C (R := F)), ∃ v ∈ aux_sym_1281 Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ aux_sym_10123 f * v = u := by
    let S := auxDef_4397 Ω aux_sym_10123 (aux_sym_1281 Ω (PowerSeries.C (R := F))) fun c => hd c ▸ power_series_alg_hom_mem_of_ring_hom_lem _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', aux_sym_2439, rfl⟩
      refine ⟨aux_sym_3121 q, h_step_817 q hq, aux_sym_3121 q', h_step_817 q' hq', h_step_47073 q' aux_sym_2439, ?_⟩
      rw [← h_step_28292, div_mul_cancel₀ q aux_sym_2439]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  let M : Matrix _ _ (PowerSeries Ω) := fun k l => aux_decl_325 b (aux_sym_3121 (b k)) l
  have hM : ∀ k, aux_sym_3121 (b k) = ∑ l, PowerSeries.map (algebraMap Ω F) (M k l) * C (b l : F) :=
    fun k => (power_series_alg_hom_eq_of_coeff_lem b _ (h_step_50774 _ (b k).2)).symm
  have aux_sym_7333 : M.map constantCoeff = 1 := by
    ext k l
    rw [Matrix.map_apply, eq_of_power_series_lem_23 b _ (b k) (aux_eq_lem_15510 T _),
      Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have aux_sym_6395 : IsUnit M.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, aux_sym_7333,
      Matrix.det_one]
    exact isUnit_one
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M aux_sym_6395
  have h_step_8670 : ∀ l, C (b l : F) =
      ∑ k, PowerSeries.map (algebraMap Ω F) (M⁻¹ l k) * aux_sym_3121 (b k) := fun l => by
    simp_rw [hM, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hNM, Matrix.one_apply]
    simp
  have hβ : ∀ q ∈ V, ∃ β : _ → PowerSeries Ω,
      C q = ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * aux_sym_3121 (b k) := fun q hq => by
    refine ⟨fun k => ∑ l, PowerSeries.C (b.repr ⟨q, hq⟩ l) * M⁻¹ l k, ?_⟩
    have hq' := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
    rw [Submodule.coe_sum] at hq'
    change _ = q at hq'
    conv_lhs => rw [← hq']
    simp_rw [map_sum, Submodule.coe_smul, Algebra.smul_def, map_mul, ← map_C, h_step_8670,
      Finset.mul_sum, ← mul_assoc, ← map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ∀ f, ∃ u ∈ aux_sym_1281 Ω aux_sym_10123, ∃ v ∈ aux_sym_1281 Ω aux_sym_10123, v ≠ 0 ∧ PowerSeries.C f * v = u := by
    let S := auxDef_4397 Ω (PowerSeries.C (R := F)) (aux_sym_1281 Ω aux_sym_10123) fun c => by
      rw [← map_C]; exact power_series_alg_hom_mem_of_ring_hom_lem _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', aux_sym_2439, rfl⟩
      obtain ⟨β, h_step_6006⟩ := hβ q hq
      obtain ⟨β', h_step_888⟩ := hβ q' hq'
      have hb : ∀ k, aux_sym_3121 (b k) = aux_sym_10123 ((b k : F) / q') * aux_sym_3121 q' := fun k => by
        rw [← h_step_28292, div_mul_cancel₀ _ aux_sym_2439]
      set u := ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * aux_sym_10123 ((b k : F) / q')
      set v := ∑ k, PowerSeries.map (algebraMap Ω F) (β' k) * aux_sym_10123 ((b k : F) / q')
      have hu : C q = u * aux_sym_3121 q' := by
        rw [h_step_6006, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have aux_sym_6589 : C q' = v * aux_sym_3121 q' := by
        rw [h_step_888, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have hmem : ∀ β : _ → PowerSeries Ω,
          ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * aux_sym_10123 ((b k : F) / q') ∈ aux_sym_1281 Ω aux_sym_10123 :=
        fun β => Subring.sum_mem _ fun k _ =>
          Subring.mul_mem _ (power_series_alg_hom_mem_of_ring_hom_lem _ _) (mem_of_power_series_ring_hom_lem_2 _ _)
      refine ⟨u, hmem β, v, hmem β', ?_, ?_⟩
      · intro h0
        have h := congrArg constantCoeff aux_sym_6589
        rw [h0, zero_mul, constantCoeff_C, map_zero] at h
        exact aux_sym_2439 h
      · refine mul_right_cancel₀ (h_step_47073 q' aux_sym_2439) ?_
        rw [← hu, mul_assoc, ← aux_sym_6589, ← map_mul, div_mul_cancel₀ q aux_sym_2439]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  have key := power_series_eq_of_ring_hom_alg_hom_lem aux_sym_9950 aux_sym_10123 hd hC x hxt h1 h2 μ hμ
  have h := congrArg (coeff 1) key
  rw [h_step_24047, coeff_C] at h
  simpa using h

end aux_sym_5167.AuxNs6291.AuxNs4657
