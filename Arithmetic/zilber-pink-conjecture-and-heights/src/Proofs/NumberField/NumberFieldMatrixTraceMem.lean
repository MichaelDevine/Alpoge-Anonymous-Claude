import Proofs.NumberField.NumberFieldMatrixTrace7
import Proofs.General.AuxLemmas34

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_7951 Std aux_decl_845)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_mem_lem_753 (𝔩 : Lie g) {a b} (ha : a ∈ 𝔩) (hb : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem ha hb
theorem aux_iff_lem_794 (𝔩 : Lie g) (a) : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 := 𝔩.mem_normalizer_iff a

theorem aux_iff_lem_698 (m1 : auxDef_11792) (aux_sym_8362 : finrankComplexIInfDef) (A : AuxNs196 (g + r) ℚ) : A ∈ LieSubalgebra.lieSpan ℚ _ {A : AuxNs196 (g + r) ℚ | auxDef_2505 A} ↔
    ∃ c a v S, aux_sym_2941 a ∧ S.IsSymm ∧ A = aux_sym_241 c a v S := by
  obtain ⟨𝔭, h, -⟩ := (aux_sym_8362 g r).2.1
  rw [show {A : AuxNs196 (g + r) ℚ | auxDef_2505 A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]
  exact ⟨fun ⟨a, c, h⟩ => ⟨-c, ((m1 g r).2.1 ℚ A _).1 ⟨a, by simpa using h⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩

theorem aux_iff_lem_1634 (f : Frame) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (a : AuxNs196 g ℚ) : a ∈ aux_decl_845 (-aux_sym_822 τ) ↔ ∀ m ∈ aux_sym_9078.aux_decl_364 τ, m * a = a * m := by
  obtain ⟨am, le⟩ := (f.aux_sym_2854 g).2.2.2.2 τ hτ
  obtain ⟨𝔷, aux_sym_7014, aux_sym_619⟩ := (f.aux_sym_2854 g).2.2.2.1 {a}
  simp only [Set.mem_singleton_iff, forall_eq] at aux_sym_7014 aux_sym_619
  simp only [aux_decl_845, Set.mem_setOf, neg_mul, mul_neg, neg_inj, ← aux_sym_7014]
  exact ⟨fun h => le 𝔷 ((aux_sym_619 _).2 h), fun h => (aux_sym_619 _).1 (Submodule.span_mono (Set.image_mono h) am.2.2)⟩

theorem aux_lem_6213 (f : Frame) {τ : aux_sym_3628 g} {𝔩} (h : AuxNs85 𝔩 τ) (a : AuxNs196 g ℚ) :
    (∀ m ∈ aux_sym_9078.aux_decl_364 τ, a * m - m * a ∈ aux_sym_9078.aux_decl_364 τ) ↔ ∃ b ∈ 𝔩, a - b ∈ aux_decl_845 (-aux_sym_822 τ) := by
  have hτ := h.1.1.1
  obtain ⟨am, le⟩ := (f.aux_sym_2854 g).2.2.2.2 τ hτ
  have en := aux_iff_lem_1634 f hτ
  refine ⟨fun H => ?_, fun ⟨b, hb, e⟩ m hm => ?_⟩
  · have no := ((f.aux_sym_7102 g τ).2.1 _ am).1
    obtain ⟨N, aux_sym_3759, D⟩ := (f.aux_sym_3885 g _ τ no).2.2.1
    obtain ⟨e, z, e0, hz⟩ := aux_sym_2859.aux_lem_18546 a
    obtain ⟨B, hB, o⟩ := D z
    have hc := (aux_sym_9078.aux_decl_364 τ).smul_mem ((N : ℚ) * e)⁻¹ hB
    replace o : ∀ Y ∈ aux_sym_9078.aux_decl_364 τ, ((a - ((N : ℚ) * e)⁻¹ • aux_sym_345 B) * Y).trace = 0 := fun Y hY => by
      have := congrArg (((N : ℚ) * e)⁻¹ • ·) (o Y hY)
      rwa [show aux_sym_345 z = _ from hz.symm, smul_smul, smul_zero, ← trace_smul, ← Matrix.smul_mul, smul_sub,
        inv_smul_smul₀ (by positivity)] at this
    generalize ((N : ℚ) * e)⁻¹ • aux_sym_345 B = c at hc o
    obtain ⟨b, hb, e⟩ := (T.aux_sym_421 f.aux_sym_9303 f.aux_sym_7299 f.aux_sym_2854 f.aux_sym_3885 f.aux_sym_9456 f.aux_sym_6765 f.aux_sym_7102 g τ hτ).2.2.2.1 𝔩 h c hc
    refine ⟨b, hb, (en _).2 fun m hm => ?_⟩
    have e1 := (en (c - b)).1 ((neg_mul _ _).trans ((congrArg _ e).trans (mul_neg _ _).symm)) m hm
    have e2 := aux_sym_5360 f.aux_sym_3885 no ((a - c) * m - m * (a - c)) (by
      rw [show (a - c) * m - m * (a - c) = a * m - m * a - (c * m - m * c) by noncomm_ring]
      exact sub_mem (H m hm) (aux_mem_lem_753 _ hc hm)) fun y hy => (T.trace_eq_lem_36 _ _ _).trans (o _ (aux_mem_lem_753 _ hm hy))
    clear * - e1 e2
    linear_combination (norm := noncomm_ring) e1 - e2
  · convert aux_mem_lem_753 _ (h.2.1 hb) hm using 1
    linear_combination (norm := noncomm_ring) -(en _).1 e m hm

theorem aux_sym_1047 (x : Ext) : aux_sym_5865 := by
  obtain ⟨f, -, -, ⟨m1, -, -, -, aux_sym_8362, -⟩, -⟩ := x
  intro g r τ 𝔩 U L hl aux_sym_9805 A
  have mem := ((m1 g r).2.2.2 true _ _ _ aux_sym_9805).1
  have aux_sym_1028 := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  rw [LieSubalgebra.mem_inf, aux_iff_lem_698 m1 aux_sym_8362, aux_iff_lem_794]
  refine ⟨fun ⟨H, c, a, v, S, sp, _, e⟩ => ?_, fun ⟨c, a, v, aux_sym_6589, S, hS, e, sp, no, st⟩ =>
    ⟨fun B hB => ?_, c, a, v, S, sp, aux_sym_9805.2.1 S hS, e⟩⟩
  · replace H : ∀ c' : ℚ, ∀ m ∈ aux_sym_9078.aux_decl_364 τ, ∀ w ∈ U, a * m - m * a ∈ aux_sym_9078.aux_decl_364 τ ∧ a * w - m * v + c' • v - c • w ∈ U ∧
        aux_sym_6869 v w + (2 * c') • S - (2 * c) • 0 ∈ L := fun c' m hm w hw => by
      have := H _ ((mem _).2 ⟨c', by simp, m, hm, w, hw, 0, zero_mem _, rfl⟩)
      rw [e, aux_sym_1028 _ _ _ _ _ _ _ _ sp (aux_sym_9805.1 m hm)] at this
      obtain ⟨_, -, _, h1, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨h1, h2, h3⟩
    obtain ⟨-, h1, h2⟩ := H 1 0 (zero_mem _) 0 (zero_mem _)
    refine ⟨c, a, v, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [aux_sym_6869] using h2), e, sp,
      (aux_lem_6213 f hl a).1 fun m hm => (H 0 m hm 0 (zero_mem _)).1, fun w hw => ?_⟩
    simpa using add_mem (H 0 0 (zero_mem _) w hw).2.1 (U.smul_mem c hw)
  · obtain ⟨c', -, m, hm, w, hw, S', hS', rfl⟩ := (mem B).1 hB
    rw [e, aux_sym_1028 _ _ _ _ _ _ _ _ sp (aux_sym_9805.1 m hm)]
    exact (mem _).2 ⟨0, by simp, _, (aux_lem_6213 f hl a).2 no m hm, _, sub_mem (add_mem (sub_mem (st w hw)
      (aux_sym_9805.2.2.1 m hm v aux_sym_6589)) (U.smul_mem _ aux_sym_6589)) (U.smul_mem _ hw), _, sub_mem (add_mem (aux_sym_9805.2.2.2 v aux_sym_6589 w hw)
        (L.smul_mem _ hS)) (L.smul_mem _ hS'), rfl⟩

end aux_sym_2832.aux_sym_2594
