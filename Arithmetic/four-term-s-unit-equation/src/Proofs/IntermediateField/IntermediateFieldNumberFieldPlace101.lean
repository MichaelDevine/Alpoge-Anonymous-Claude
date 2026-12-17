import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100

noncomputable section

namespace aux_sym_5167.aux_sym_6426.Field

open Classical MvPolynomial aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426.AuxNs3439 IntermediateField NumberField Height Module
open IsDedekindDomain AuxNs1900

namespace AuxNs5512

def auxDef_190 {K : Type} [Field K] [NumberField K] (s : Fin 4 → K) (v : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  ∃ i j, (∀ k, v.valuation K (s k) ≤ v.valuation K (s j)) ∧ v.valuation K (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation K (s i / s j)

theorem aux_ne_lem_176 {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun v aux_sym_6589 => ?_
  rcases lt_or_gt_of_ne (show v.valuation K x ≠ 1 from aux_sym_6589) with h | h
  · right
    show 1 < v.valuation K x⁻¹
    rw [(v.valuation K).one_lt_val_iff (inv_ne_zero hx), inv_inv]
    exact h
  · left
    exact h

theorem of_number_field_lem_63 {K : Type} [Field K] [NumberField K] (s : Fin 4 → K) (hs : ∀ k, s k ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | auxDef_190 s v}.Finite := by
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    aux_ne_lem_176 (s i / s j) (div_ne_zero (hs i) (hs j))).subset fun v aux_sym_6589 => ?_
  obtain ⟨i, j, -, h, -⟩ := aux_sym_6589
  exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h.ne⟩⟩

variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]

instance aux_lem_27628 (w : HeightOneSpectrum (𝓞 M)) :
    w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal :=
  ⟨rfl⟩

theorem of_alg_hom_lem_96 (s : Fin 4 → F) (w : HeightOneSpectrum (𝓞 M))
    (h : auxDef_190 (fun k => algebraMap F M (s k)) w) : auxDef_190 s (w.under (𝓞 F)) := by
  obtain ⟨i, j, h1, h2, h3⟩ := h
  set v := w.under (𝓞 F)
  have he : (v.asIdeal.ramificationIdx' w.asIdeal) ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have aux_sym_6589 : ∀ x : F, w.valuation M (algebraMap F M x) =
      v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := fun x =>
    (HeightOneSpectrum.valuation_liesOver M v w x).symm
  rw [← map_div₀, aux_sym_6589] at h2 h3
  have h2' : v.valuation F (s i / s j) < 1 :=
    (pow_lt_pow_iff_left₀ zero_le zero_le he).1 (by rwa [one_pow])
  refine ⟨i, j, fun k => ?_, h2', ?_⟩
  · have := h1 k
    rw [aux_sym_6589, aux_sym_6589] at this
    exact (pow_le_pow_iff_left₀ zero_le zero_le he).1 this
  · exact h3.trans_le (pow_le_of_le_one zero_le h2'.le he)

theorem aux_lem_11434 (v : HeightOneSpectrum (𝓞 F)) (A : Finset (HeightOneSpectrum (𝓞 M))) :
    ∑ w ∈ A with w.under (𝓞 F) = v, Real.log (Ideal.absNorm w.asIdeal) ≤
      finrank F M * Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have aux_sym_5417 : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _
  have h_step_12338 : ∀ w ∈ A.filter (fun w => w.under (𝓞 F) = v),
      Real.log (Ideal.absNorm w.asIdeal) =
        (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
    intro w hw
    have hwv : w.under (𝓞 F) = v := (Finset.mem_filter.1 hw).2
    subst hwv
    rw [← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal, Nat.cast_pow,
      Real.log_pow]
  rw [Finset.sum_congr rfl h_step_12338, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ aux_sym_5417
  have key := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 M)
  have hrank : finrank (𝓞 F) (𝓞 M) = finrank F M :=
    (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 M) M).symm
  rw [← hrank, ← key, Nat.cast_sum]
  let g : HeightOneSpectrum (𝓞 M) → Ideal (𝓞 M) := fun w => w.asIdeal
  calc ∑ w ∈ A.filter (fun w => w.under (𝓞 F) = v), (w.asIdeal.inertiaDeg (𝓞 F) : ℝ)
      = ∑ P ∈ (A.filter (fun w => w.under (𝓞 F) = v)).image g, (P.inertiaDeg (𝓞 F) : ℝ) := by
        rw [Finset.sum_image fun a _ b _ h => HeightOneSpectrum.ext h]
    _ ≤ ∑ P ∈ Finset.univ.map (Function.Embedding.subtype (· ∈ v.asIdeal.primesOver (𝓞 M))),
          (P.inertiaDeg (𝓞 F) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hP
          have hwv : w.under (𝓞 F) = v := (Finset.mem_filter.1 hw).2
          subst hwv
          exact Finset.mem_map.2 ⟨⟨w.asIdeal, w.isPrime, inferInstance⟩, Finset.mem_univ _, rfl⟩
        · intros
          positivity
    _ = ∑ q : v.asIdeal.primesOver (𝓞 M), (q.1.inertiaDeg (𝓞 F) : ℝ) := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ q : v.asIdeal.primesOver (𝓞 M),
          ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have := q.2.1
        have he := Ideal.ramificationIdx_pos q.1 (𝓞 F)
        push_cast
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast he)

theorem aux_le_lem_100 (s : Fin 4 → F) (hs : ∀ k, s k ≠ 0) :
    aux_decl_297 (auxDef_190 fun k => algebraMap F M (s k)) ≤ finrank F M * aux_decl_297 (auxDef_190 s) := by
  classical
  have hF := of_number_field_lem_63 s hs
  have hM := of_number_field_lem_63 (fun k => algebraMap F M (s k)) fun k => by
    simpa using hs k
  change ∑ᶠ (w) (_ : w ∈ {w | auxDef_190 (fun k => algebraMap F M (s k)) w}), _ ≤
    _ * ∑ᶠ (v) (_ : v ∈ {v | auxDef_190 s v}), _
  rw [finsum_mem_eq_finite_toFinset_sum _ hM, finsum_mem_eq_finite_toFinset_sum _ hF,
    Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 F))
      (t := hF.toFinset) fun w hw => by
        simpa using of_alg_hom_lem_96 s w (by simpa using hw)]
  exact Finset.sum_le_sum fun v _ => aux_lem_11434 v _

end AuxNs5512

open AuxNs5512 in
theorem AuxNs5512 : numberFieldFinrankRingHomDef_38 := by
  intro F M _ _ _ _ i s hs
  let : Algebra F M := i.toAlgebra
  have h := aux_le_lem_100 (M := M) s hs
  change aux_decl_297 (auxDef_190 fun k => algebraMap F M (s k)) / finrank ℚ M ≤ aux_decl_297 (auxDef_190 s) / finrank ℚ F
  have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have h_step_35481 : (0 : ℝ) < finrank F M := Nat.cast_pos.2 Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ F M, Nat.cast_mul, div_le_div_iff₀ (mul_pos hF h_step_35481) hF]
  nlinarith [mul_le_mul_of_nonneg_right h hF.le]

end aux_sym_5167.aux_sym_6426.Field
