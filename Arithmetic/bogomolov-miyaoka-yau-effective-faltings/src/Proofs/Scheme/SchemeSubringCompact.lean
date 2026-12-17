import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



section h_step_30952
open AlgebraicGeometry CategoryTheory Topology

lemma of_scheme_lem_526 {X : Scheme.{0}} [IsIntegral X] {z : X} {f g : X.functionField}
    (hf : AuxNs5534 z f) (hg : AuxNs5534 z g) : AuxNs5534 z (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, Subring.mul_mem _ hf.2.1 hg.2.1, by
    rw [mul_inv]; exact Subring.mul_mem _ hf.2.2 hg.2.2⟩

lemma of_scheme_lem_184 {X : Scheme.{0}} [IsIntegral X] {z : X} {f : X.functionField}
    (hf : AuxNs5534 z f) (n : ℕ) : AuxNs5534 z (f ^ n) :=
  ⟨pow_ne_zero _ hf.1, Subring.pow_mem _ hf.2.1 _, by
    rw [← inv_pow]; exact Subring.pow_mem _ hf.2.2 _⟩

lemma aux_eq_lem_2772 {K : Type*} [Field K] {M m : ℕ} (hm : 0 < m) (hd : m ∣ M)
    (s c : K) :
    s ^ (M / m) / c ^ M = (s / c ^ m) ^ (M / m) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm, div_pow, pow_mul]

lemma aux_eq_lem_14123 {K : Type*} [Field K] (s a b : K) (m : ℕ) (ha : a / b ≠ 0) :
    s / b ^ m = s / a ^ m * (a / b) ^ m := by
  have h_step_52055 : a ≠ 0 := (div_ne_zero_iff.mp ha).1
  rw [div_pow, div_mul_div_comm, mul_comm (a ^ m) _, mul_div_mul_right _ _ (pow_ne_zero _ h_step_52055)]

theorem aux_lem_9508 (hU : schemeDef_69) : AuxNs5196 := by
  intro X T _ _ π c O hc hg hO
  choose m hm V s hV hreg hunit using hg
  have h_step_40528 : ∀ y, ∃ V' : T.Opens, V' ∈ T.affineOpens ∧ π y ∈ V' ∧ V' ≤ V y :=
    fun y =>
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens (hV y)
  choose V' h_step_4644 h_step_10105 h_step_19424 using h_step_40528
  have hnb : ∀ y, ∃ W : X.Opens, y ∈ W ∧ W ≤ O y ∧ W ≤ π ⁻¹ᵁ V' y ∧
      ∀ z ∈ W, AuxNs5534 z (s y / c z ^ m y) := by
    intro y
    obtain ⟨N, h_step_48412, h_step_10895, h_step_18367⟩ := mem_nhds_iff.mp (hc y)
    have hUo : IsOpen {z : X | AuxNs5534 z (s y / c y ^ m y)} :=
      ((hU X).1 (s y / c y ^ m y)).2.1
    refine ⟨⟨((O y : Set X) ∩ π ⁻¹' (V' y : Set T)) ∩
        (N ∩ {z | AuxNs5534 z (s y / c y ^ m y)}),
      ((O y).isOpen.inter ((V' y).isOpen.preimage π.continuous)).inter (h_step_10895.inter hUo)⟩,
      ⟨⟨hO y, h_step_10105 y⟩, h_step_18367, hunit y⟩, fun z hz => hz.1.1, fun z hz => hz.1.2, ?_⟩
    intro z hz
    have h1 : AuxNs5534 z (c y / c z) := h_step_48412 hz.2.1
    rw [aux_eq_lem_14123 (s y) (c y) (c z) (m y) h1.1]
    exact of_scheme_lem_526 hz.2.2 (of_scheme_lem_184 h1 _)
  choose W h_step_4077 h_step_11963 hWV h_step_29740 using hnb
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => (W y : Set X))
    (fun y => (W y).isOpen.mem_nhds (h_step_4077 y))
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
    refine ⟨⟨_, h_step_11963 _⟩, hWV _, h_step_4644 _, fun z hz => ?_, fun z hz => ?_⟩
    · rw [aux_eq_lem_2772 (hm _) hi]
      exact Subring.pow_mem _ (hreg _ z (h_step_19424 _ hz)) _
    · rw [aux_eq_lem_2772 (hm _) hi]
      exact of_scheme_lem_184 (h_step_29740 _ z hz) _

end h_step_30952

theorem aux_lem_12814 : auxDef_6819 := by
  intro _ hU
  exact aux_lem_9508 hU

end aux_sym_5167.AuxNs2369.AuxNs409
