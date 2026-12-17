module

public import Proofs.Measure.MeasureIntegralLinIndepEq2

import Proofs.Measure.MeasurableMeasureIntegrableLt8

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs5099

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M)

section h_step_22411

variable {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') {d : auxDef_270 p} (hd : d ≠ 0)

omit [Fact p.Prime] in
theorem aux_mem_lem_1392 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) :=
  (ae_iff (p := fun μ => μ ∈ Set.Ico 1 (p : ℝ))).2 h

include hγ

omit [Fact p.Prime] in
theorem integrable_lem_95 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact AuxNs3727.integrable_of_measurable_lem_3 h hγ.1.coe_nnreal_real C fun μ hμ => by
    rw [NNReal.abs_eq]; exact_mod_cast hC ⟨μ, hμ, rfl⟩

include hγ' in
theorem aux_sym_75 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact AuxNs3727.integrable_of_measurable_lem_3 h (hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real) (C * C')
    fun μ hμ => by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)

include hd

include hγ' in
theorem aux_eq_lem_8159 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  AuxNs857.aux_eq_lem_8159 B hγ hγ' ((aux_mem_lem_1392 (AuxNs857.aux_eq_zero_lem_292 B)).mono fun μ hμ => h μ hμ) hd

theorem aux_eq_zero_lem_1164 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [aux_eq_lem_8159 B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], AuxNs857.aux_sym_3689 B hγ 0 hd,
    aux_sym_10020.nnreal_eq_zero_lem_2]

include hγ' in
theorem dist_le_lem_59 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have supp := AuxNs857.aux_eq_zero_lem_292 B
  have i₁ := aux_sym_75 hγ hγ supp
  have i₂ := aux_sym_75 hγ' hγ' supp
  have i₃ := aux_sym_75 hγ hγ' supp
  have e : (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) =
      fun μ => (γ μ : ℝ) * γ μ + (γ' μ : ℝ) * γ' μ - 2 * ((γ μ : ℝ) * γ' μ) := by funext μ; ring
  have sq : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
    rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, AuxNs857.aux_eq_lem_7142 B hγ hγ hd, AuxNs857.aux_eq_lem_7142 B hγ' hγ' hd,
      AuxNs857.aux_eq_lem_7142 B hγ hγ' hd, e, integral_sub, integral_add i₁ i₂, integral_const_mul]
    exacts [i₁.add i₂, i₃.const_mul 2]
  have le : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m ≤ ∫ _, ε ^ 2 ∂B.m := by
    refine integral_mono_ae (e ▸ (i₁.add i₂).sub (i₃.const_mul 2)) (integrable_const _) ?_
    filter_upwards [aux_mem_lem_1392 supp] with μ hμ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2
  rw [integral_const, smul_eq_mul] at le
  rw [← pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero, mul_pow,
    Real.sq_sqrt measureReal_nonneg]
  linarith

end h_step_22411

section Frame

variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')

theorem aux_mem_lem_130 (h : s ≠ t) :
    ∃ 𝒦 : Set M.F, AuxNs938 𝒦 ∧ ∀ γ, aux_sym_5666 p γ → aux_sym_378 B γ s ∈ 𝒦 ∧ aux_sym_378 B γ t ∈ 𝒦 := by
  have aux_sym_10448 : ∀ {c : ZMod p} {φ : AuxNs781 p}, c ≠ 0 → AuxNs5229 p φ → AuxNs5229 p (c • φ) := fun hc hφ =>
    ⟨smul_ne_zero hc hφ.1, hφ.2.mono fun n hn => by simp [hn]⟩
  have n₁ := aux_ne_zero_lem_268 h.symm
  have n₂ := aux_ne_zero_lem_268 h
  obtain ⟨𝒦, flat, mem, -⟩ := AuxNs857.aux_lem_3432 B ![zmodDef_275 s, zmodDef_275 t]
    ![(auxDef_13650 t (zmodDef_275 s))⁻¹ • auxDef_13650 t, (auxDef_13650 s (zmodDef_275 t))⁻¹ • auxDef_13650 s]
    (Fin.forall_fin_two.2 ⟨aux_sym_10448 (inv_ne_zero n₁) (aux_sym_4249.aux_sym_1256.of_zmod_lem_49 t),
      aux_sym_10448 (inv_ne_zero n₂) (aux_sym_4249.aux_sym_1256.of_zmod_lem_49 s)⟩)
    (by
      intro α β
      fin_cases α <;> fin_cases β <;>
        simp [eq_zero_of_zmod_lem_12, inv_mul_cancel₀ n₁, inv_mul_cancel₀ n₂])
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩

def zmod_aux (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty

theorem ne_of_zmod_lem_5 (t : OnePoint (ZMod p)) : zmod_aux t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem eq_of_nnreal_lem_29 (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) :
    V B γ = aux_sym_378 B γ (zmod_aux OnePoint.infty) ⊞₂ aux_sym_378 B γ OnePoint.infty ∧
      V' B γ = hyp B γ (zmod_aux OnePoint.infty) ⊞₂ hyp B γ OnePoint.infty :=
  AuxNs5099.aux_eq_lem_14929 B hγ (ne_of_zmod_lem_5 _)

private theorem aux_sym_3983 (B : AuxNs857 p M) {γ : ℝ → ℝ≥0}
    (hγ : aux_sym_5666 p γ) (c : ℝ≥0) (t : OnePoint (ZMod p)) : aux_sym_378 B (c • γ) t = c • aux_sym_378 B γ t :=
  AuxNs857.aux_sym_3689 B hγ c (ne_zero_of_zmod_lem_21 t)

private theorem aux_sym_4866 (B : AuxNs857 p M) {γ γ' : ℝ → ℝ≥0}
    (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (t : OnePoint (ZMod p)) :
    aux_sym_378 B (γ + γ') t = aux_sym_378 B γ t ⊞₂ aux_sym_378 B γ' t :=
  AuxNs857.aux_sym_8892 B hγ hγ' (ne_zero_of_zmod_lem_21 t)

private theorem integral_eq_of_measure_nnreal_lem (m : Measure ℝ) (γ γ' : ℝ → ℝ≥0) :
    ∫ μ, (γ μ : ℝ) * γ' μ ∂m = ∫ μ, (γ' μ : ℝ) * γ μ ∂m :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private theorem eq_zero_of_zmod_nnreal_lem_3 (B : AuxNs857 p M) {γ : ℝ → ℝ≥0}
    (hγ : aux_sym_5666 p γ) {s t : OnePoint (ZMod p)} (h : s ≠ t) : aux_sym_378 B γ s ⊞₂ hyp B γ t = 0 :=
  AuxNs857.aux_sym_2786 B hγ (of_zmod_lem_49 t) (AuxNs5099.aux_ne_zero_lem_268 h.symm)

include hγ

theorem eq_of_nnreal_lem_465 (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [(eq_of_nnreal_lem_29 B (hγ.smul c)).1, (eq_of_nnreal_lem_29 B hγ).1,
    aux_sym_3983 B hγ, aux_sym_3983 B hγ, aux_sym_7451]

include hγ'

theorem aux_lem_28830 {β β'} (hβ : aux_sym_5666 p β) (hβ' : aux_sym_5666 p β') (h : s ≠ t) :
    aux_sym_378 B γ s ⊞₂ aux_sym_378 B γ' t ⊞₂ (aux_sym_378 B β s ⊞₂ aux_sym_378 B β' t) =
      aux_sym_378 B (γ + β) s ⊞₂ aux_sym_378 B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := aux_mem_lem_130 B h
  rw [aux_sym_4866 B hγ hβ, aux_sym_4866 B hγ' hβ']
  exact flat.aux_eq_lem_10110 (mem γ hγ).1 (mem γ' hγ').2 (mem β hβ).1 (mem β' hβ').2

theorem aux_eq_lem_6787 : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  rw [(eq_of_nnreal_lem_29 B (hγ.add hγ')).1, (eq_of_nnreal_lem_29 B hγ).1,
    (eq_of_nnreal_lem_29 B hγ').1, aux_lem_28830 B hγ hγ hγ' hγ' (ne_of_zmod_lem_5 _)]

theorem integral_eq_lem_41 (t) : aux_sym_6129 (aux_sym_378 B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have h := (ne_of_zmod_lem_5 t).symm
  obtain ⟨𝒦, flat, mem⟩ := aux_mem_lem_130 B h
  rw [(AuxNs5099.aux_eq_lem_14929 B hγ' h).1, flat.add _ (mem γ' hγ').1 _ (mem γ' hγ').2 _ (mem γ hγ).1,
    AuxNs5099.integral_eq_lem_20 B hγ hγ' t t, AuxNs5099.integral_eq_lem_20 B hγ hγ' t (zmod_aux t)]
  simp only [h, ↓reduceIte, add_zero]

theorem dist_le_lem_86 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  rw [(eq_of_nnreal_lem_29 B hγ).1, (eq_of_nnreal_lem_29 B hγ').1, two_mul]
  exact (aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add (dist_le_lem_59 B hγ hγ' (ne_zero_of_zmod_lem_21 _) hε h)
    (dist_le_lem_59 B hγ hγ' (ne_zero_of_zmod_lem_21 _) hε h))

end Frame

private theorem aux_lem_31633 (B : AuxNs857 p M) {a a' : ℝ → ℝ≥0} (ha : aux_sym_5666 p a)
    (ha' : aux_sym_5666 p a') : aux_sym_5591 (V B a') (V' B a') (V B a) ∧ aux_sym_5591 (V B a') (V' B a') (V' B a) := by
  have par := fun s => AuxNs5099.aux_lem_25996 B ha' ha s
  rw [(eq_of_nnreal_lem_29 B ha).1, (eq_of_nnreal_lem_29 B ha).2]
  exact ⟨aux_sym_5591.box (AuxNs5099.aux_lem_27520 B ha') (par _).2.1 (par _).2.1,
    aux_sym_5591.box (AuxNs5099.aux_lem_27520 B ha') (par _).2.2 (par _).2.2⟩

private theorem of_zmod_nnreal_lem_81
    (B : AuxNs857 p M) {a b : ℝ → ℝ≥0} (ha : aux_sym_5666 p a) (hb : aux_sym_5666 p b) (t : OnePoint (ZMod p)) :
    aux_sym_5591 (aux_sym_378 B b t) (hyp B b (zmod_aux t)) (V B a) ∧ aux_sym_5591 (aux_sym_378 B b t) (hyp B b (zmod_aux t)) (V' B a) := by
  have h := (ne_of_zmod_lem_5 t).symm
  rw [(AuxNs5099.aux_eq_lem_14929 B ha h).1, (AuxNs5099.aux_eq_lem_14929 B ha h).2]
  refine ⟨aux_sym_5591.box (eq_zero_of_zmod_nnreal_lem_3 B hb h) ?_ ?_, aux_sym_5591.box (eq_zero_of_zmod_nnreal_lem_3 B hb h) ?_ ?_⟩ <;>
    show aux_sym_6129 _ _ + aux_sym_6129 _ _ = 0 <;>
    simp only [aux_sym_876 (hyp B a _) (aux_sym_378 B b _), AuxNs5099.integral_eq_lem_20 B ha hb,
      AuxNs5099.integral_eq_lem_23 B ha hb, AuxNs5099.integral_eq_lem_23 B hb ha,
      AuxNs5099.integral_eq_lem_10 B ha hb, integral_eq_of_measure_nnreal_lem B.m b a, h, h.symm, ↓reduceIte] <;> ring

private theorem of_zmod_nnreal_lem_68 (B : AuxNs857 p M) {σ : ℝ → OnePoint (ZMod p)} {b b' : ℝ → ℝ≥0}
    {t t' : OnePoint (ZMod p)} (hb : aux_sym_5666 p b) (h_step_55411 : ∀ μ, b μ ≠ 0 → σ μ = t) (hb' : aux_sym_5666 p b')
    (h_step_31276 : ∀ μ, b' μ ≠ 0 → σ μ = t') :
    aux_sym_5591 (aux_sym_378 B b' t') (hyp B b' (zmod_aux t')) (aux_sym_378 B b t) ∧
      aux_sym_5591 (aux_sym_378 B b' t') (hyp B b' (zmod_aux t')) (hyp B b (zmod_aux t)) := by
  by_cases e : t = t'
  · subst e
    have h := (ne_of_zmod_lem_5 t).symm
    constructor <;> show aux_sym_6129 _ _ + aux_sym_6129 _ _ = 0 <;>
      simp only [aux_sym_876 (hyp B b _) (aux_sym_378 B b' _), AuxNs5099.integral_eq_lem_20 B hb hb',
        AuxNs5099.integral_eq_lem_23 B hb hb', AuxNs5099.integral_eq_lem_23 B hb' hb,
        AuxNs5099.integral_eq_lem_10 B hb hb', integral_eq_of_measure_nnreal_lem B.m b' b, h, ↓reduceIte] <;>
      ring
  · have d : ∀ μ, b μ * b' μ = 0 := fun μ => by
      by_contra aux_sym_8036
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 aux_sym_8036
      exact e ((h_step_55411 μ h₁).symm.trans (h_step_31276 μ h₂))
    have d' : ∀ μ, b' μ * b μ = 0 := fun μ => by rw [mul_comm]; exact d μ
    constructor
    · show aux_sym_6129 _ _ + aux_sym_6129 _ _ = 0
      rw [(AuxNs5099.aux_eq_zero_lem_982 B hb hb' d t t').1,
        (AuxNs5099.aux_eq_zero_lem_982 B hb hb' d t (zmod_aux t')).2.1, add_zero]
    · show aux_sym_6129 _ _ + aux_sym_6129 _ _ = 0
      rw [aux_sym_876, (AuxNs5099.aux_eq_zero_lem_982 B hb' hb d' t' (zmod_aux t)).2.1,
        (AuxNs5099.aux_eq_zero_lem_982 B hb hb' d (zmod_aux t) (zmod_aux t')).2.2, add_zero]
def zmodDef_124 (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, aux_sym_5666 p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, aux_sym_5666 p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (aux_sym_378 B b t, hyp B b (zmod_aux t))}

theorem of_zmod_lem (σ : ℝ → OnePoint (ZMod p)) : AuxNs958 (zmodDef_124 B σ) where
  aux_sym_2786 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    · exact AuxNs5099.aux_lem_27520 B ha
    · exact eq_zero_of_zmod_nnreal_lem_3 B hb (ne_of_zmod_lem_5 t).symm
  aux_sym_10934 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, h_step_55411, rfl⟩) <;> constructor <;>
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', h_step_31276, rfl⟩)
    exacts [(aux_lem_31633 B ha ha').1, (of_zmod_nnreal_lem_81 B ha hb' t').1, (aux_lem_31633 B ha ha').2,
      (of_zmod_nnreal_lem_81 B ha hb' t').2, (AuxNs5099.aux_lem_25996 B ha' hb t).2.1,
      (of_zmod_nnreal_lem_68 B hb h_step_55411 hb' h_step_31276).1, (AuxNs5099.aux_lem_25996 B ha' hb (zmod_aux t)).2.2,
      (of_zmod_nnreal_lem_68 B hb h_step_55411 hb' h_step_31276).2]

theorem aux_lem_29139 {B : AuxNs857 p M} {y : M.F} (h : B.AuxNs3975 y) (σ) :
    AuxNs5286 (zmodDef_124 B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  · exact AuxNs5099.AuxNs11.aux_lem_25996 ha (AuxNs5099.aux_lem_18311 ha h)
  · exact AuxNs5099.AuxNs11.aux_lem_6949 hb (AuxNs5099.aux_lem_18311 hb h) (ne_of_zmod_lem_5 t)

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ aux_sym_4518 Finset.univ fun t => aux_sym_378 B (b t) t

def zmodNnrealSumDef (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)

structure AuxNs1035 (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    Prop where
  base : aux_sym_5666 p a
  aux_sym_10411 : ∀ t, aux_sym_5666 p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

private theorem eq_zero_of_nnreal_lem_6 {B : AuxNs857 p M} {y : M.F}
    (hy : B.AuxNs3975 y) {a : ℝ → ℝ≥0} (ha : aux_sym_5666 p a) : aux_sym_6129 y (V B a) = 0 := by
  obtain ⟨hF, hH, -⟩ := AuxNs857.AuxNs3975.aux_sym_8338 hy ha
  have hV : 0 ≤ aux_sym_6129 y (V B a) := by
    rw [(eq_of_nnreal_lem_29 B ha).1]
    exact aux_le_lem_7823 (hF _ (ne_zero_of_zmod_lem_21 _)).ge (hF _ (ne_zero_of_zmod_lem_21 _)).ge
  have hV' : 0 ≤ aux_sym_6129 y (V' B a) := by
    rw [(eq_of_nnreal_lem_29 B ha).2]
    exact aux_le_lem_7823 (hH _ (of_zmod_lem_49 _)).ge (hH _ (of_zmod_lem_49 _)).ge
  linarith [aux_le_lem_7342 (AuxNs5099.aux_lem_27520 B ha) y]

namespace AuxNs1035

variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0}
  (h : AuxNs1035 σ a b)
  {s t : OnePoint (ZMod p)}

include h

theorem aux_mem_lem_1412 : V B a ∈ AuxNs4442 (zmodDef_124 B σ) :=
  (of_zmod_lem B σ).aux_sym_208 (Or.inl ⟨a, h.base, rfl⟩)

theorem aux_mem_lem_1601 (t) : aux_sym_378 B (b t) t ∈ AuxNs4442 (zmodDef_124 B σ) :=
  (of_zmod_lem B σ).aux_sym_208 (Or.inr ⟨b t, t, h.aux_sym_10411 t, h.supp t, rfl⟩)

theorem aux_sym_208 : field B a b ∈ AuxNs4442 (zmodDef_124 B σ) :=
  have flat := (of_zmod_lem B σ).aux_lem_3518
  flat.box _ (aux_mem_lem_1412 B h) _ (flat.aux_mem_lem_868 fun t _ => aux_mem_lem_1601 B h t)

theorem aux_eq_lem_14424 (h' : AuxNs1035 σ a' b') :
    field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (of_zmod_lem B σ).aux_lem_3518
  have hL := aux_mem_lem_1601 B h
  have hL' := aux_mem_lem_1601 B h'
  show V B (a + a') ⊞₂ aux_sym_4518 Finset.univ (fun t => aux_sym_378 B ((b + b') t) t) =
    (V B a ⊞₂ aux_sym_4518 Finset.univ fun t => aux_sym_378 B (b t) t) ⊞₂
      (V B a' ⊞₂ aux_sym_4518 Finset.univ fun t => aux_sym_378 B (b' t) t)
  rw [aux_eq_lem_6787 B h.base h'.base, aux_eq_lem_11186 (u := fun t => aux_sym_378 B ((b + b') t) t)
    (v := fun t => aux_sym_378 B (b t) t ⊞₂ aux_sym_378 B (b' t) t) fun t _ => aux_sym_4866 B (h.aux_sym_10411 t) (h'.aux_sym_10411 t) t,
    flat.aux_sym_8544 (fun t _ => hL t) fun t _ => hL' t]
  exact flat.aux_eq_lem_10110 (aux_mem_lem_1412 B h) (aux_mem_lem_1412 B h')
    (flat.aux_mem_lem_868 fun t _ => hL t) (flat.aux_mem_lem_868 fun t _ => hL' t)

theorem aux_eq_zero_lem_234 {y : M.F} (hy : B.AuxNs3975 y) : aux_sym_6129 y (field B a b) = 0 := by
  have comm := of_zmod_lem B σ
  have flat := comm.aux_lem_3518.aux_decl_843 (comm.aux_eq_zero_lem_1619 (aux_lem_29139 hy σ)) fun _ hx => hx.1
  have hV : V B a ∈ {x | x ∈ AuxNs4442 (zmodDef_124 B σ) ∧ aux_sym_6129 y x = 0} :=
    ⟨aux_mem_lem_1412 B h, eq_zero_of_nnreal_lem_6 hy h.base⟩
  have hL : ∀ t, aux_sym_378 B (b t) t ∈ {x | x ∈ AuxNs4442 (zmodDef_124 B σ) ∧ aux_sym_6129 y x = 0} := fun t =>
    ⟨aux_mem_lem_1601 B h t, (AuxNs857.AuxNs3975.aux_sym_8338 hy (h.aux_sym_10411 t)).1 _ (ne_zero_of_zmod_lem_21 t)⟩
  exact (flat.box _ hV _ (flat.aux_mem_lem_868 fun t _ => hL t)).2

open Classical in
theorem finset_eq_lem_40 (hst : s ≠ t) : field B a b = aux_sym_378 B (a + b s) s ⊞₂ aux_sym_378 B (a + b t) t ⊞₂
    aux_sym_4518 ((Finset.univ.erase s).erase t) fun u => aux_sym_378 B (b u) u := by
  have flat := (of_zmod_lem B σ).aux_lem_3518
  have hL := aux_mem_lem_1601 B h
  show V B a ⊞₂ aux_sym_4518 Finset.univ (fun u => aux_sym_378 B (b u) u) = _
  rw [flat.finset_eq_lem_94 hst hL, ← flat.aux_lem_58 (aux_mem_lem_1412 B h) (flat.box _ (hL s) _ (hL t))
    (flat.aux_mem_lem_868 fun u _ => hL u), (AuxNs5099.aux_eq_lem_14929 B h.base hst).1,
    aux_lem_28830 B h.base h.base (h.aux_sym_10411 s) (h.aux_sym_10411 t) hst]

theorem aux_eq_lem_10364 (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = aux_sym_378 B (a + b s) s ⊞₂ aux_sym_378 B (a + b t) t := by
  classical
  rw [finset_eq_lem_40 B h hst, aux_eq_zero_lem_1626 fun u hu => ?_, aux_sym_4274]
  obtain ⟨ht, hu⟩ := Finset.mem_erase.1 hu
  exact aux_eq_zero_lem_1164 B (h.aux_sym_10411 u) (ne_zero_of_zmod_lem_21 u) (h0 u (Finset.mem_erase.1 hu).1 ht)

theorem aux_eq_lem_15880 (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ aux_sym_378 B (b s) s := by
  have flat := (of_zmod_lem B σ).aux_lem_3518
  show V B a ⊞₂ aux_sym_4518 Finset.univ (fun u => aux_sym_378 B (b u) u) = _
  rw [flat.aux_eq_lem_3505 (u := fun u => aux_sym_378 B (b u) u) (Finset.mem_univ s) (aux_mem_lem_1601 B h s)
    fun u _ hu => aux_eq_zero_lem_1164 B (h.aux_sym_10411 u) (ne_zero_of_zmod_lem_21 u) (h0 u hu)]

theorem zmod_dist_le_lem_6 {σ'} (h' : AuxNs1035 σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) :
    dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  have hL : ∑ t, dist (aux_sym_378 B (b t) t) (aux_sym_378 B (b' t) t) ≤
      ∑ _t : OnePoint (ZMod p), ε * √(B.m.real Set.univ) :=
    Finset.sum_le_sum fun t _ => dist_le_lem_59 B (h.aux_sym_10411 t) (h'.aux_sym_10411 t) (ne_zero_of_zmod_lem_21 t) hε (hb t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hL
  refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
  have := dist_le_lem_86 B h.base h'.base hε ha
  have := dist_sum_le_of_finset_lem_2 Finset.univ (fun t => aux_sym_378 B (b t) t) fun t => aux_sym_378 B (b' t) t
  nlinarith

theorem integrable_of_measure_lem {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => zmodNnrealSumDef (a μ) fun t => b t μ) m :=
  ((aux_sym_75 h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((aux_sym_75 (h.aux_sym_10411 t) h.base hm).const_mul 2).add (aux_sym_75 (h.aux_sym_10411 t) (h.aux_sym_10411 t) hm))

theorem integral_eq_lem_52 : aux_sym_2804 (field B a b) ^ 2 = ∫ μ, zmodNnrealSumDef (a μ) (fun t => b t μ) ∂B.m := by
  have flat := (of_zmod_lem B σ).aux_lem_3518
  have hV := aux_mem_lem_1412 B h
  have hL := aux_mem_lem_1601 B h
  have hS := flat.aux_mem_lem_868 fun t (_ : t ∈ Finset.univ) => hL t
  have supp := AuxNs857.aux_eq_zero_lem_292 B
  have h_step_9525 := aux_sym_75 h.base h.base supp
  have h_step_37852 := fun t => aux_sym_75 (h.aux_sym_10411 t) h.base supp
  have h_step_24494 := fun t => aux_sym_75 (h.aux_sym_10411 t) (h.aux_sym_10411 t) supp
  have aux_sym_7720 : ∀ t, Integrable (fun μ => 2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ) B.m :=
    fun t =>
    ((h_step_37852 t).const_mul 2).add (h_step_24494 t)
  have h_step_28303 : aux_sym_6129 (V B a) (V B a) = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m := by
    have hn := ne_of_zmod_lem_5 (OnePoint.infty : OnePoint (ZMod p))
    obtain ⟨𝒦, fl, mem⟩ := aux_mem_lem_130 B hn
    have h_step_43665 : V B a ∈ 𝒦 := by
      rw [(eq_of_nnreal_lem_29 B h.base).1]
      exact fl.box _ (mem a h.base).1 _ (mem a h.base).2
    nth_rw 2 [(eq_of_nnreal_lem_29 B h.base).1]
    rw [fl.add _ (mem a h.base).1 _ (mem a h.base).2 _ h_step_43665, aux_sym_876, integral_eq_lem_41 B h.base h.base,
      aux_sym_876, integral_eq_lem_41 B h.base h.base]
    ring
  have h_step_53440 : ∑ t, aux_sym_6129 (V B a) (aux_sym_378 B (b t) t) = ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m :=
    Finset.sum_congr rfl fun t _ => by rw [aux_sym_876, integral_eq_lem_41 B (h.aux_sym_10411 t) h.base]
  have h_step_7768 : ∑ t, ∑ u, aux_sym_6129 (aux_sym_378 B (b t) t) (aux_sym_378 B (b u) u) = ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [AuxNs5099.integral_eq_lem_20 B (h.aux_sym_10411 t) (h.aux_sym_10411 _)]
    rw [Finset.sum_eq_single t (fun u _ hu => by simp only [hu.symm, ↓reduceIte])
      fun h => absurd (Finset.mem_univ t) h]
    simp only [↓reduceIte]
  have rhs : ∫ μ, zmodNnrealSumDef (a μ) (fun t => b t μ) ∂B.m = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m +
      (2 * ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m + ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m) := by
    show ∫ μ, (2 * ((a μ : ℝ) * a μ) +
      ∑ t, (2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ)) ∂B.m = _
    rw [integral_add (h_step_9525.const_mul 2) (integrable_finsetSum _ fun t _ => aux_sym_7720 t),
      integral_const_mul, integral_finsetSum _ fun t _ => aux_sym_7720 t, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by
      rw [integral_add ((h_step_37852 t).const_mul 2) (h_step_24494 t), integral_const_mul]
  have h_step_15390 :
      aux_sym_6129 (aux_sym_4518 Finset.univ fun t => aux_sym_378 B (b t) t) (aux_sym_4518 Finset.univ fun t => aux_sym_378 B (b t) t) =
      ∑ t, ∑ u, aux_sym_6129 (aux_sym_378 B (b t) t) (aux_sym_378 B (b u) u) := by
    rw [flat.sum_lem_175 hS fun t _ => hL t]
    exact Finset.sum_congr rfl fun t _ => by rw [aux_sym_876, flat.sum_lem_175 (hL t) fun u _ => hL u]
  show aux_sym_2804 (V B a ⊞₂ aux_sym_4518 Finset.univ fun t => aux_sym_378 B (b t) t) ^ 2 = _
  rw [← aux_sym_2604, flat.add _ hV _ hS _ (flat.box _ hV _ hS), aux_sym_876 _ (V B a), aux_sym_876 _ (aux_sym_4518 _ _),
    flat.add _ hV _ hS _ hV, flat.add _ hV _ hS _ hS, aux_sym_876 (aux_sym_4518 _ _) (V B a),
    flat.sum_lem_175 hV fun t _ => hL t, h_step_15390, h_step_28303, h_step_53440, h_step_7768, rhs]
  ring

end AuxNs1035

end aux_sym_4249.aux_sym_1256.AuxNs5099
