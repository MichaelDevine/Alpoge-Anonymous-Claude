import Proofs.Measure.MeasureIntegralMatrix11
import Proofs.Polynomial.PolyMatrixAlgHomEq2

set_option autoImplicit false

open Filter Topology Complex MeasureTheory UniformSpace
open scoped ComplexOrder

namespace aux_sym_7646.aux_sym_8701

theorem aux_sym_1764.aux_sym_6364 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : AuxNs3443 n V)
    (aux_sym_10106 : auxDef_13463) {X : AuxNs6851 n} (x : X.M) (c : ℝ) (v : V) (l : List (X.M → E n →L[ℝ] E n))
    (h : ∀ ν ∈ l, ∀ w, auxDef_9734 (X.g x) (aux_sym_19 (ν x) w) ≤ c ^ 2 * auxDef_9734 (X.g x) w) :
    (G.q (G.aux_sym_6364 l x v) (G.σ (X.g x) (G.aux_sym_6364 l x v))).re ≤ ((n * c) ^ 2) ^ l.length * (G.q v (G.σ (X.g x) v)).re := by
  induction l with
  | nil =>
    have e : G.aux_sym_6364 [] x v = v := rfl
    rw [e, List.length_nil, pow_zero, one_mul]
  | cons ν l ih =>
    have e : G.aux_sym_6364 (ν :: l) x v = G.aux_sym_1211 (ν x) (G.aux_sym_6364 l x v) := rfl
    rw [e, List.length_cons, pow_succ' (((n : ℝ) * c) ^ 2), mul_assoc (((n : ℝ) * c) ^ 2)]
    exact (aux_sym_10106 n V G _ _ c (X.pos x) (h ν (List.mem_cons.2 (Or.inl rfl))) _).trans
      (mul_le_mul_of_nonneg_left (ih fun ν' m => h ν' (List.mem_cons_of_mem _ m)) (sq_nonneg _))

theorem aux_lem_840 : AuxStruct228 → detComplexDerivDef_8 → detComplexDerivDef_9 → detComplexListDef → integralDetComplexDef := by
  intro H l1 aux_sym_1247 aux_sym_2187 n V _ _ _ G
  obtain ⟨C, hC⟩ := (l1 n V G).1
  refine ⟨max C 0, fun Z X K ψ F ho hle r b fr l c hl => ?_⟩
  obtain ⟨s, hs, -, aux_sym_8282⟩ := aux_sym_2187 n V G Z K X ψ F ho r b fr l fun q hq => (hl q hq).1
  obtain ⟨-, aux_sym_8385, hcont, -⟩ := aux_sym_1247 n V G Z X ψ F ho
  have aux_sym_8905 := ((H.aux_sym_3143 n V G Z).2 K).1
  have h1 := ((H.AuxNs3085 K.S K.P aux_sym_8905 r b fr).2.2.2.2.2.2.2.1 (s : Completion K.S)).1
  rw [Completion.norm_coe, ((H.aux_sym_1637 n V G Z K).1 s).2, aux_sym_8282] at h1
  rw [← integral_const_mul]
  haveI := K.aux_sym_10069.1
  refine h1.trans (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
    ((hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _) (.of_forall fun z => ?_))
  have hp := X.pos (ψ z)
  obtain ⟨d1, d2, -⟩ := (H.aux_sym_4746 n).2.1 _ hp
  obtain ⟨u, hu⟩ : ∃ u, u = G.aux_sym_6364 (l.map Prod.snd) (ψ z) (F z • G.top) := ⟨_, rfl⟩
  have e : K.ι s z = G.Γ (aux_decl_361 ψ z) u := by
    rw [hs, hu, map_smul, map_smul]
    rfl
  have t : (G.q (F z • G.top) (G.σ (X.g (ψ z)) (F z • G.top))).re = ‖F z‖ ^ 2 := by
    have aux_sym_626 : G.q G.top G.top = 1 := G.aux_sym_2998
    rw [map_smul (G.σ _), aux_sym_6404.eq_of_complex_lem_652 G H.A1 H.aux_sym_2249 hp, map_smul (G.q (F z • G.top)), map_smulₛₗ G.q,
      ContinuousLinearMap.smul_apply, aux_sym_626, smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_conj, ofReal_re,
      Complex.normSq_eq_norm_sq]
  have k := aux_sym_1764.aux_sym_6364 G H.aux_sym_2197 (ψ z) c (F z • G.top) (l.map Prod.snd) fun ν m w => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
    exact (hl q hq).2 _ w
  rw [← hu, t, List.length_map] at k
  have p : 0 ≤ (G.q u (G.σ (X.g (ψ z)) u)).re := by
    by_cases h0 : u = 0
    · simp [h0]
    · exact ((H.aux_sym_6404 n V G _ hp).2.2.1 u h0).le
  have a := hC _ _ _ u (Z.pos z) hp (aux_sym_8385 z) (hle z)
  rw [d2, Complex.div_ofReal_re (G.q u _)] at a
  have m : C * ((G.q u (G.σ (X.g (ψ z)) u)).re / (X.g (ψ z)).det.re) ≤
      max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) := by
    rw [mul_assoc (max C 0), ← mul_div_assoc ((((n : ℝ) * c) ^ 2) ^ l.length)]
    exact mul_le_mul (le_max_left _ _) (div_le_div_of_nonneg_right k d1.le) (div_nonneg p d1.le) (le_max_right _ _)
  have z0 : 0 ≤ max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg (sq_nonneg _) _)) (div_nonneg (sq_nonneg _) d1.le)
  have f : aux_sym_2804 G Z (K.ι s) z ^ 2 ≤
      max C 0 * (((n : ℝ) * c) ^ 2) ^ l.length * (‖F z‖ ^ 2 / (X.g (ψ z)).det.re) := by
    rw [aux_sym_2804, e, Real.sq_sqrt']
    exact max_le (a.trans m) z0
  exact f

end aux_sym_7646.aux_sym_8701
