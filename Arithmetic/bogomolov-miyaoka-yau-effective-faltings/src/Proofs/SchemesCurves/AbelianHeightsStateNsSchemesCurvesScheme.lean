import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



section h_step_hyp_35104
open AlgebraicGeometry CategoryTheory Topology

lemma schemes_curves_prop_of_scheme_lem_884 {X : Scheme.{0}} [IsIntegral X] {z : X} {f g : X.functionField}
    (hf : IsUnitAt z f) (hg : IsUnitAt z g) : IsUnitAt z (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, Subring.mul_mem _ hf.2.1 hg.2.1, by
    rw [mul_inv]; exact Subring.mul_mem _ hf.2.2 hg.2.2⟩

lemma schemes_curves_prop_of_scheme_lem_312 {X : Scheme.{0}} [IsIntegral X] {z : X} {f : X.functionField}
    (hf : IsUnitAt z f) (n : ℕ) : IsUnitAt z (f ^ n) :=
  ⟨pow_ne_zero _ hf.1, Subring.pow_mem _ hf.2.1 _, by
    rw [← inv_pow]; exact Subring.pow_mem _ hf.2.2 _⟩

lemma schemes_curves_eq_lem_634 {K : Type*} [Field K] {M m : ℕ} (hm : 0 < m) (hd : m ∣ M)
    (s c : K) :
    s ^ (M / m) / c ^ M = (s / c ^ m) ^ (M / m) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm, div_pow, pow_mul]

lemma schemes_curves_eq_lem_3424 {K : Type*} [Field K] (s a b : K) (m : ℕ) (ha : a / b ≠ 0) :
    s / b ^ m = s / a ^ m * (a / b) ^ m := by
  have h_mem_hyp_4048 : a ≠ 0 := (div_ne_zero_iff.mp ha).1
  rw [div_pow, div_mul_div_comm, mul_comm (a ^ m) _, mul_div_mul_right _ _ (pow_ne_zero _ h_mem_hyp_4048)]

theorem schemes_curves_exists_lem_92 (hU : IsAbsSchemeIffPred) : ArtinGaloisNs2364 := by
  intro X T _ _ π c O hc hg hO
  choose m hm V s hV hreg hunit using hg
  have h_step_hyp_45892 : ∀ y, ∃ V' : T.Opens, V' ∈ T.affineOpens ∧ π y ∈ V' ∧ V' ≤ V y :=
    fun y =>
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens (hV y)
  choose V' h_step_hyp_5288 h_step_hyp_11504 h_step_hyp_21966 using h_step_hyp_45892
  have hnb : ∀ y, ∃ W : X.Opens, y ∈ W ∧ W ≤ O y ∧ W ≤ π ⁻¹ᵁ V' y ∧
      ∀ z ∈ W, IsUnitAt z (s y / c z ^ m y) := by
    intro y
    obtain ⟨N, h_step_hyp_54662, h_step_hyp_12358, h_le_hyp_5110⟩ := mem_nhds_iff.mp (hc y)
    have hUo : IsOpen {z : X | IsUnitAt z (s y / c y ^ m y)} :=
      ((hU X).1 (s y / c y ^ m y)).2.1
    refine ⟨⟨((O y : Set X) ∩ π ⁻¹' (V' y : Set T)) ∩
        (N ∩ {z | IsUnitAt z (s y / c y ^ m y)}),
      ((O y).isOpen.inter ((V' y).isOpen.preimage π.continuous)).inter (h_step_hyp_12358.inter hUo)⟩,
      ⟨⟨hO y, h_step_hyp_11504 y⟩, h_le_hyp_5110, hunit y⟩, fun z hz => hz.1.1, fun z hz => hz.1.2, ?_⟩
    intro z hz
    have h1 : IsUnitAt z (c y / c z) := h_step_hyp_54662 hz.2.1
    rw [schemes_curves_eq_lem_3424 (s y) (c y) (c z) (m y) h1.1]
    exact schemes_curves_prop_of_scheme_lem_884 hz.2.2 (schemes_curves_prop_of_scheme_lem_312 h1 _)
  choose W h_step_hyp_4652 h_det_mem_hyp_6 hWV h_le_hyp_8298 using hnb
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => (W y : Set X))
    (fun y => (W y).isOpen.mem_nhds (h_step_hyp_4652 y))
  have hdvd : ∀ y ∈ t, m y ∣ ∏ x ∈ t, m x := fun y hy => Finset.dvd_prod_of_mem m hy
  refine ⟨∏ x ∈ t, m x, Finset.prod_pos (fun y _ => hm y), t.card,
    fun i => W (t.equivFin.symm i), fun i => V' (t.equivFin.symm i),
    fun i => s (t.equivFin.symm i) ^ ((∏ x ∈ t, m x) / m (t.equivFin.symm i)), ?_, ?_⟩
  · refine eq_top_iff.mpr fun z _ => ?_
    have hz : z ∈ ⋃ x ∈ t, (W x : Set X) := by rw [ht]; trivial
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simpa using hzx
  · intro i
    have hi := hdvd _ (t.equivFin.symm i).2
    refine ⟨⟨_, h_det_mem_hyp_6 _⟩, hWV _, h_step_hyp_5288 _, fun z hz => ?_, fun z hz => ?_⟩
    · rw [schemes_curves_eq_lem_634 (hm _) hi]
      exact Subring.pow_mem _ (hreg _ z (h_step_hyp_21966 _ hz)) _
    · rw [schemes_curves_eq_lem_634 (hm _) hi]
      exact schemes_curves_prop_of_scheme_lem_312 (h_le_hyp_8298 _ z hz) _

end h_step_hyp_35104

theorem artin_galois_eq_lem_3976 : IsCoreArithmeticEqPred1444 := by
  intro _ hU
  exact schemes_curves_exists_lem_92 hU

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
