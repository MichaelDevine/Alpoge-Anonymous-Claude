import Proofs.Measure.MeasureMvpolyLinIndep
import Proofs.Calculus.ComplexDerivEventually8
import Proofs.Topology.NhdsFilterContinuous
import Proofs.Polynomial.PolyComplexFilter3

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3344.AuxNs1215.ComplexDerivNs9 AuxNs3344.AuxNs1215.NhdsFilterNs AuxNs3344.AuxNs1215.PolyComplexNs2

private theorem aux_sym_2191.nhds_mem_lem_6 (hS : mvpolyComplexDerivDef_4) {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X n)
    (hU : U.mvpolyEvalDef_9) (h_step_54887 : IsOpen U.Ω) {x : X} (hx : x ∈ U.Ω) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x := by
  obtain ⟨hpc, -, h_step_45126, aux_sym_398, -⟩ := hS n X U hU
  have hΔ : MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1 x hx
  have hopen : IsOpen {ζ : AuxNs5459.AuxStruct22 n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨r, hr, aux_sym_9763⟩ := Metric.isOpen_iff.mp hopen (U.p x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := h_step_45126 (Metric.ball (U.p x) r) Metric.isOpen_ball (convex_ball _ r) fun ζ hζ => aux_sym_9763 hζ
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (Metric.mem_ball_self hr)).surjOn (show x ∈ U.aux_sym_124 (U.p x) from ⟨hx, rfl⟩)
  replace hi : σ i (U.p x) = x := hi
  have h_step_34771 : ContinuousAt (σ i) (U.p x) :=
    (hσ i).2.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hN' : σ i ⁻¹' N ∈ 𝓝 (U.p x) := h_step_34771.preimage_mem_nhds (by rwa [hi])
  obtain ⟨s, hs, hsN⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hN' (Metric.ball_mem_nhds (U.p x) hr))
  have hsr : Metric.ball (U.p x) s ⊆ Metric.ball (U.p x) r := fun ζ hζ => (hsN hζ).2
  have h_step_34880 : U.auxDef_2664 (Metric.ball (U.p x) s) (σ i) :=
    ⟨Metric.isOpen_ball, (hσ i).2.1.mono hsr, fun ζ hζ => (hσ i).2.2 ζ (hsr hζ)⟩
  refine ⟨σ i '' Metric.ball (U.p x) s, ?_, (convex_ball _ s).isPreconnected.image _ h_step_34880.2.1, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact (hsN hζ).1
  · have h1 := aux_sym_398 _ _ h_step_34880 (U.p x) (Metric.mem_ball_self hs)
    rw [hi, nhdsWithin_eq_nhds.mpr (h_step_54887.mem_nhds hx)] at h1
    have h2 : ∀ᶠ x' in 𝓝 x, U.p x' ∈ Metric.ball (U.p x) s :=
      (hpc.continuousAt (h_step_54887.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ hs)
    filter_upwards [h1, h2] with x' h_step_48525 h2'
    exact ⟨U.p x', h2', h_step_48525⟩

theorem aux_lem_8991 : auxDef_318 := by
  intro hL hC n d m X _ U y hU h_step_54887 hy hm
  obtain ⟨aux_sym_2720, hconn⟩ := hU
  set E := cardDef_13 (d + 2) m hm with h_step_41183
  obtain ⟨-, -, -, -, hE, -⟩ := hC n d X U y aux_sym_2720 hy
  obtain ⟨h_step_7328, h_step_48404⟩ := hE E
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨z₀, hz₀⟩ : ((E.proj y) ⁻¹' {x₀}).Nonempty := by
    rw [← Set.encard_pos, h_step_48404.2 x₀ hx₀]
    exact_mod_cast E.deg_pos
  have h_step_55299 : E.proj y z₀ ∈ U.Ω := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz₀
    rw [hz₀]; exact hx₀
  obtain ⟨e, he, hcov, hcard⟩ := lt_of_nhds_lem (E.proj y) U.Ω E.deg h_step_54887 hconn
    (fun x hx N hN => aux_sym_2191.nhds_mem_lem_6 hL.aux_sym_8886 U aux_sym_2720 h_step_54887 hx hN) h_step_48404.1 h_step_48404.2 z₀
    h_step_55299
  set C := connectedComponentIn (E.proj y ⁻¹' U.Ω) z₀ with h_step_29206
  set π : C → X := E.proj y ∘ Subtype.val with h_step_19126
  have h_step_38609 : Continuous π := h_step_7328.comp continuous_subtype_val
  have h_step_8171 : U.AuxNs151 π e := ⟨hcov, hcard⟩
  have hsub : ∀ w : C, π w ∈ U.Ω := fun w => (connectedComponentIn_subset (E.proj y ⁻¹' U.Ω) z₀ w.2 : _)
  have hyi : ∀ i, U.aux_sym_8435 fun x => y x i := fun i => (hy.2.2 i).1
  refine ⟨C, inferInstance, π, e, he, h_step_8171, h_step_38609, ⟨(hL.cover n X C U π e aux_sym_2720 h_step_8171).1, ?_⟩, ?_, ?_⟩
  · have : (U.pull π).Ω = Set.univ := Set.eq_univ_of_forall hsub
    rw [this]
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp
      (isConnected_connectedComponentIn_iff.mpr h_step_55299)
    exact isConnected_univ
  · refine ⟨E, fun w => w.1.1.2, by fun_prop, fun w => w.1.2.symm, fun w w' hw => ?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Prod.fst hw) (congrArg Prod.snd hw)))
  · intro i j hij
    have aux_sym_5102 : ∀ w : C, (w.1.1.2 : AuxNs141 (d + 2) m).1.2 ⟨(i, j), hij⟩ ^ m = y (π w) i - y (π w) j := by
      intro w
      have h1 := (w.1.1.2 : AuxNs141 (d + 2) m).2 ⟨(i, j), hij⟩
      have h2 : y w.1.1.1 = E.q w.1.1.2 := w.1.2
      rw [h1]
      exact congrArg₂ (· - ·) (congrFun h2 i).symm (congrFun h2 j).symm
    have hrc : Continuous fun w : C => (w.1.1.2 : AuxNs141 (d + 2) m).1.2 ⟨(i, j), hij⟩ :=
      (continuous_apply _).comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp ((continuous_subtype_val : Continuous (Subtype.val : E.Over y → X × E.E)).comp
          continuous_subtype_val))))
    have aux_sym_8036 : ∀ x, y x i - y x j ≠ 0 := fun x h => hij ((hy.2.1 x).1 (sub_eq_zero.mp h))
    refine ⟨fun w => (w.1.1.2 : AuxNs141 (d + 2) m).1.2 ⟨(i, j), hij⟩, ⟨?_, ?_⟩, fun w _ => aux_sym_5102 w⟩
    · intro O σ hσ
      have hs : U.auxDef_2664 O (π ∘ σ) := ⟨hσ.1, h_step_38609.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact complex_deriv_of_continuous_lem_5 hm hσ.1 (hrc.comp_continuousOn hσ.2.1)
        ((hyi i O _ hs).sub (hyi j O _ hs)) (fun ξ _ => aux_sym_5102 (σ ξ)) (fun ξ _ => aux_sym_8036 _)
    · obtain ⟨aux_sym_8159, h_step_35653, heq, -⟩ := hL.aux_sym_11016 n X U aux_sym_2720
      have hneg : U.AuxNs3221 fun _ => -1 := by simpa using aux_sym_8159 (MvPolynomial.C (-1))
      have hg : U.AuxNs3221 fun x => y x i - y x j :=
        heq _ _ (h_step_35653 _ _ (hy.2.2 i) (h_step_35653 _ _ hneg (hy.2.2 j)).2).1 (fun x _ => by
          simp only [Pi.add_apply, Pi.mul_apply]; ring)
      obtain ⟨b, K', hK'⟩ := (aux_sym_8159 U.Δ).2
      obtain ⟨a, K, hK⟩ := hg.2
      refine ⟨a, max 1 K' ^ a + K, fun w hw => ?_⟩
      have hw' : π w ∈ U.Ω := hw
      change ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ ^ a * ‖_‖ ≤ _ * (1 + aux_sym_1914 (U.p (π w))) ^ (a * (U.Δ.totalDegree + 1))
      set t := ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ with ht
      set P := 1 + aux_sym_1914 (U.p (π w)) with hP
      set D := U.Δ.totalDegree
      have hP1 : 1 ≤ P := by
        have : 0 ≤ aux_sym_1914 (U.p (π w)) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have h_step_8187 : 1 ≤ P ^ (D + 1) := one_le_pow₀ hP1
      have aux_sym_9449 : 0 ≤ t := norm_nonneg _
      have aux_sym_8993 : t ^ b * t ≤ K' * P ^ (b * (D + 1)) := hK' _ hw'
      have h_step_19783 : t ≤ max 1 K' * P ^ (D + 1) := by
        rcases le_or_gt t (P ^ (D + 1)) with h | h
        · exact h.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        · have hQb : P ^ (b * (D + 1)) ≤ t ^ b := by
            rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h.le b
          have h_step_34003 : 0 < t ^ b := pow_pos (lt_of_le_of_lt (by positivity) h) b
          have h_step_21553 : 0 ≤ K' := by
            by_contra h_step_25078
            replace h_step_25078 := not_le.mp h_step_25078
            have : K' * P ^ (b * (D + 1)) < 0 := mul_neg_of_neg_of_pos h_step_25078 (by positivity)
            nlinarith [mul_nonneg h_step_34003.le aux_sym_9449]
          have : t ≤ K' := by
            by_contra hlt
            replace hlt := not_le.mp hlt
            have := mul_lt_mul_of_pos_left hlt h_step_34003
            nlinarith [mul_le_mul_of_nonneg_left hQb h_step_21553]
          exact this.trans ((le_max_right 1 K').trans (le_mul_of_one_le_right (by positivity) h_step_8187))
      have hr : ‖(w.1.1.2 : AuxNs141 (d + 2) m).1.2 ⟨(i, j), hij⟩‖ ≤ 1 + ‖y (π w) i - y (π w) j‖ := by
        rcases le_or_gt ‖(w.1.1.2 : AuxNs141 (d + 2) m).1.2 ⟨(i, j), hij⟩‖ 1 with h | h
        · linarith [norm_nonneg (y (π w) i - y (π w) j)]
        · have := le_self_pow₀ h.le hm.ne'
          rw [← norm_pow, aux_sym_5102 w] at this
          linarith
      have h_step_41195 : t ^ a * ‖y (π w) i - y (π w) j‖ ≤ K * P ^ (a * (D + 1)) := hK _ hw'
      have aux_sym_7163 : t ^ a ≤ max 1 K' ^ a * P ^ (a * (D + 1)) := by
        rw [mul_comm a, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ aux_sym_9449 h_step_19783 a
      calc t ^ a * ‖(w.1.1.2 : AuxNs141 (d + 2) m).1.2 ⟨(i, j), hij⟩‖
          ≤ t ^ a * (1 + ‖y (π w) i - y (π w) j‖) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = t ^ a + t ^ a * ‖y (π w) i - y (π w) j‖ := by ring
        _ ≤ max 1 K' ^ a * P ^ (a * (D + 1)) + K * P ^ (a * (D + 1)) := add_le_add aux_sym_7163 h_step_41195
        _ = (max 1 K' ^ a + K) * P ^ (a * (D + 1)) := by ring

end aux_sym_5167.aux_sym_7962.aux_sym_116
