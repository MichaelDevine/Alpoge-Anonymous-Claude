import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Matrix.MatrixComplexDerivLe6

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

theorem aux_sym_1772.eq_of_complex_norm_lem_5 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V) (L : detComplexNormDef) (a : ℂ)
    (X Y : E n →L[ℝ] E n) : G.aux_sym_1211 (a • X + Y) = a • G.aux_sym_1211 X + G.aux_sym_1211 Y := by
  unfold AuxNs3443.aux_sym_1211
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : aux_sym_9322 j ∘L aux_sym_19 (a • X + Y) = a • (aux_sym_9322 j ∘L aux_sym_19 X) + aux_sym_9322 j ∘L aux_sym_19 Y := by
    rw [((L n).2.2 a X Y).1]
    exact aux_sym_1772.aux_sym_3763 j a _ _
  rw [this, map_add, map_smul, add_mul, smul_mul_assoc]

theorem aux_sym_1772.of_complex_lem_672 (h : AuxStruct12) {n : ℕ} (Z : AuxNs6851 n) {μ μ' : Z.M → E n →L[ℝ] E n} (h1 : auxDef_9328 μ) (h2 : auxDef_9328 μ') (a : ℂ) :
    auxDef_9328 (a • μ + μ') := fun x => by
  obtain ⟨c, W, hW⟩ := h1 x
  obtain ⟨c', W', hW'⟩ := h2 x
  obtain ⟨U, l⟩ : ∃ U, aux_sym_57 μ' c U x := ⟨_, (h.AuxNs3873 n Z c' c x hW'.1 hW.1 hW'.2.1 hW.2.1).1 μ' W' hW'⟩
  refine ⟨c, a • W + U, hW.1, hW.2.1, ?_⟩
  filter_upwards [hW.2.2, l.2.2, c.open_target.mem_nhds (c.map_source hW.2.1)] with y p q t
  have e1 : auxDef_3530 (a • μ + μ') c y = a • auxDef_3530 μ c y + auxDef_3530 μ' c y :=
    aux_sym_1772.aux_decl_588 ((h.aux_sym_4746 n).1 _ (((h.D1 n Z).1 c hW.1).2 y t).2).2.1 a (μ (c.symm y)) (μ' (c.symm y)) (toP c y)
  refine ⟨(aux_sym_1772.aux_sym_113 p.1 q.1 a).1, ?_⟩
  rw [e1, (aux_sym_1772.aux_sym_113 p.1 q.1 a).2, ((h.aux_sym_4746 n).2.2 a (auxDef_3530 μ c y) _).1, ((h.aux_sym_4746 n).2.2 a (fderiv ℝ W y) _).1, p.2, q.2]

theorem aux_lem_25594 : AuxStruct228 → complexNormDef := fun h n V _ _ _ G Z K r b hb μ μ' h1 h2 => by
  have act : ∀ ν : Z.M → E n →L[ℝ] E n, auxDef_9328 ν → ∀ s x, K.ι (K.aux_sym_1211 ν s) x = G.aux_sym_1211 (ν x) (K.ι s x) :=
    fun ν k => (h.K1 n V G Z K ν k).1
  have lin : ∀ ν ν' : Z.M → E n →L[ℝ] E n, auxDef_9328 ν → auxDef_9328 ν' → ∀ a : ℂ, K.aux_sym_1211 (a • ν + ν') = a • K.aux_sym_1211 ν + K.aux_sym_1211 ν' :=
    fun ν ν' aux_sym_5336 aux_sym_5555 a => (h.AuxNs4719 n V G Z K).2.1 _ _ fun s x => by
      have e : G.aux_sym_1211 (a • ν x + ν' x) (K.ι s x) = a • G.aux_sym_1211 (ν x) (K.ι s x) + G.aux_sym_1211 (ν' x) (K.ι s x) :=
        congrArg (fun T : V →L[ℂ] V => T (K.ι s x)) (aux_sym_1772.eq_of_complex_norm_lem_5 G h.aux_sym_4746 a (ν x) (ν' x))
      show K.ι (a • K.aux_sym_1211 ν s + K.aux_sym_1211 ν' s) x = G.aux_sym_1211 (a • ν x + ν' x) (K.ι s x)
      rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, act ν aux_sym_5336, act ν' aux_sym_5555]
  obtain ⟨-, -, -, -, -, -, -, -, aux_sym_1136, h_step_54903, -⟩ := h.AuxNs3085 K.S K.P ((h.aux_sym_3143 n V G Z).2 K).1 r b hb
  refine ⟨fun a => ⟨aux_sym_1772.of_complex_lem_672 h.toAuxStruct12 Z h1 h2 a, lin μ μ' h1 h2 a⟩, fun aux_sym_3044 => ?_, fun c c0 hc => ?_⟩
  · rw [aux_sym_1772.aux_sym_3635] at aux_sym_3044
    have := (h_step_54903 K.P.aux_sym_2528 (by simp)).2.1 _ ((h.K1 n V G Z K _ (aux_sym_1772.of_complex_lem_672 h.toAuxStruct12 Z h2 h1 (-1))).2.2.2.2.2 aux_sym_3044)
    rw [lin μ' μ h2 h1, map_add, map_smul, neg_one_smul, neg_add_eq_zero] at this
    exact this.symm
  · have n0 : (0 : ℝ) ≤ n * c := mul_nonneg (Nat.cast_nonneg n) c0
    have aux_sym_2375 : ‖K.aux_sym_1211 μ‖ ≤ n * c := ContinuousLinearMap.opNorm_le_bound _ n0 fun s =>
      (h.aux_sym_1637 n V G Z K).2.1 s _ _ n0 fun x => by
        obtain ⟨d0, de, -⟩ := (h.aux_sym_4746 n).2.1 _ (Z.pos x)
        unfold aux_sym_2804
        rw [act μ h1]
        exact aux_sym_1772.aux_sym_196 d0 de n0 (h.aux_sym_2197 n V G (Z.g x) (μ x) c (Z.pos x) (hc x) (K.ι s x))
    have e := ((h.M0 r).2 (auxDef_10385 b (K.aux_sym_1211 μ)) 1).2.2.2.1
    rw [Matrix.mul_one] at e
    rw [e]
    refine (Finset.sum_le_sum (g := fun _ => ((n : ℝ) * c) ^ 2) fun j _ => (aux_sym_1136 _ _).trans ?_).trans (by simp)
    have e1 : aux_sym_1914 (fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j) = 1 := aux_sym_1772.aux_sym_139 j
    rw [e1, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) aux_sym_2375 2

end aux_sym_7646.aux_sym_8701
