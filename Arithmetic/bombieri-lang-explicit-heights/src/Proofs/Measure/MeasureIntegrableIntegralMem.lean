module

public import Proofs.Measure.MeasureIntegralLinIndepEq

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
theorem aux_mem_lem_1392 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) := h
include hγ
omit [Fact p.Prime] in
theorem integrable_lem_95 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ((aux_mem_lem_1392 h).mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
include hγ' in
theorem aux_sym_75 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := integrable_lem_95 (hγ.mul hγ') h
include hd
include hγ' in
theorem aux_eq_lem_8159 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.aux_eq_lem_8159 hγ hγ' ((aux_mem_lem_1392 B.aux_eq_zero_lem_292).mono h) hd
theorem aux_eq_zero_lem_1164 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [aux_eq_lem_8159 B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.aux_sym_3689 hγ 0 hd, aux_sym_10020.nnreal_eq_zero_lem_2]
include hγ' in
theorem dist_le_lem_59 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have i₁ := aux_sym_75 hγ hγ B.aux_eq_zero_lem_292
  have i₂ := aux_sym_75 hγ' hγ' B.aux_eq_zero_lem_292
  have i₃ := (aux_sym_75 hγ hγ' B.aux_eq_zero_lem_292).const_mul 2
  have i₄ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) B.m := i₁.add i₂
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, B.aux_eq_lem_7142 hγ hγ hd, B.aux_eq_lem_7142 hγ' hγ' hd, B.aux_eq_lem_7142 hγ hγ' hd,
    ← integral_const_mul, ← integral_add i₁ i₂, ← integral_sub i₄ i₃, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (i₄.sub i₃) (integrable_const _) ((aux_mem_lem_1392 B.aux_eq_zero_lem_292).mono fun μ hμ => ?_)
  have := sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  beta_reduce
  linarith
end h_step_22411

section Frame
variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
theorem aux_mem_lem_130 (h : s ≠ t) : ∃ 𝒦 : Set M.F, AuxNs938 𝒦 ∧ ∀ γ, aux_sym_5666 p γ → aux_sym_378 B γ s ∈ 𝒦 ∧ aux_sym_378 B γ t ∈ 𝒦 := by
  obtain ⟨φ, fin, dual⟩ := aux_lem_29244 _ (lin_indep_zmod_lem_14 h)
  obtain ⟨𝒦, flat, mem, -⟩ := B.aux_lem_3432 _ φ fin dual
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩
def zmod_aux (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty
theorem ne_of_zmod_lem_5 (t : OnePoint (ZMod p)) : zmod_aux t ≠ t := by induction t <;> simp [zmod_aux]
include hγ
theorem eq_of_nnreal_lem_465 (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [V, V, B.aux_sym_3689 hγ c (aux_ne_zero_lem_5 0), B.aux_sym_3689 hγ c (aux_ne_zero_lem_5 1), aux_sym_7451]
include hγ'
theorem aux_lem_28830 {β β'} (hβ : aux_sym_5666 p β) (hβ' : aux_sym_5666 p β') (h : s ≠ t) :
    aux_sym_378 B γ s ⊞₂ aux_sym_378 B γ' t ⊞₂ (aux_sym_378 B β s ⊞₂ aux_sym_378 B β' t) = aux_sym_378 B (γ + β) s ⊞₂ aux_sym_378 B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := aux_mem_lem_130 B h
  rw [flat.aux_eq_lem_10110 (mem _ hγ).1 (mem _ hγ').2 (mem _ hβ).1 (mem _ hβ').2,
    ← B.aux_sym_8892 hγ hβ (ne_zero_of_zmod_lem_21 s), ← B.aux_sym_8892 hγ' hβ' (ne_zero_of_zmod_lem_21 t)]
theorem aux_eq_lem_6787 : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  have h := ne_of_zmod_lem_5 (p := p) OnePoint.infty
  rw [(aux_eq_lem_14929 B (hγ.add hγ') h).1, (aux_eq_lem_14929 B hγ h).1, (aux_eq_lem_14929 B hγ' h).1, aux_lem_28830 B hγ hγ hγ' hγ' h]
theorem integral_eq_lem_41 (t) : aux_sym_6129 (aux_sym_378 B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  obtain ⟨𝒦, flat, mem⟩ := aux_mem_lem_130 B (ne_of_zmod_lem_5 t)
  rw [(aux_eq_lem_14929 B hγ' (ne_of_zmod_lem_5 t)).1, flat.add _ (mem _ hγ').1 _ (mem _ hγ').2 _ (mem _ hγ).2,
    integral_eq_lem_20 B hγ hγ', integral_eq_lem_20 B hγ hγ']
  simp [(ne_of_zmod_lem_5 t).symm]
theorem dist_le_lem_86 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  have h₀ := dist_le_lem_59 B hγ hγ' (aux_ne_zero_lem_5 0) hε h
  have h₁ := dist_le_lem_59 B hγ hγ' (aux_ne_zero_lem_5 1) hε h
  exact (dist_lem_19 _ _ _ _).trans (by linarith)
end Frame

def zmodDef_124 (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, aux_sym_5666 p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, aux_sym_5666 p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (aux_sym_378 B b t, hyp B b (zmod_aux t))}
theorem of_zmod_lem (σ : ℝ → OnePoint (ZMod p)) : AuxNs958 (zmodDef_124 B σ) where
  aux_sym_2786 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [aux_lem_27520 B ha, B.aux_sym_2786 hb (of_zmod_lem_49 _) (aux_ne_zero_lem_268 (ne_of_zmod_lem_5 t))]
  aux_sym_10934 := by
    have ne := ne_of_zmod_lem_5 (p := p) OnePoint.infty
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩)
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', -, rfl⟩)
      · rw [(aux_eq_lem_14929 B ha ne).1, (aux_eq_lem_14929 B ha ne).2]
        exact ⟨aux_sym_5591.box (aux_lem_27520 B ha') (aux_lem_25996 B ha' ha _).2.1 (aux_lem_25996 B ha' ha _).2.1,
          aux_sym_5591.box (aux_lem_27520 B ha') (aux_lem_25996 B ha' ha _).2.2 (aux_lem_25996 B ha' ha _).2.2⟩
      · have o := B.aux_sym_2786 hb' (of_zmod_lem_49 _) (aux_ne_zero_lem_268 (ne_of_zmod_lem_5 t'))
        have k := aux_lem_12258 o (aux_lem_27520 B ha) (((aux_lem_27520 B ha).aux_sym_6701 _).2 (aux_lem_25996 B ha hb' t').2.1)
          (((aux_lem_27520 B ha).aux_sym_6701 _).2 (aux_lem_25996 B ha hb' (zmod_aux t')).2.2)
        exact ⟨(o.aux_sym_6701 _).1 k.1, (o.aux_sym_6701 _).1 k.2⟩
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · exact ⟨(aux_lem_25996 B ha' hb t).2.1, (aux_lem_25996 B ha' hb _).2.2⟩
      rcases eq_or_ne t t' with rfl | h
      · simp [aux_sym_5591, integral_eq_lem_20 B hb hb', integral_eq_lem_23 B hb hb', integral_eq_lem_10 B hb hb', aux_sym_876 (hyp B b _) (aux_sym_378 B b' t),
          integral_eq_lem_23 B hb' hb, (ne_of_zmod_lem_5 t).symm, mul_comm]
      · have h0 : ∀ μ, b μ * b' μ = 0 := fun μ => by_contra fun e =>
          h ((hσ μ (left_ne_zero_of_mul e)).symm.trans (hσ' μ (right_ne_zero_of_mul e)))
        have h_step_51736 : ∀ μ, b' μ * b μ = 0 := fun μ => mul_comm (b μ) _ ▸ h0 μ
        simp [aux_sym_5591, aux_eq_zero_lem_982 B hb hb' h0, aux_sym_876 (hyp B b _) (aux_sym_378 B b' t'), aux_eq_zero_lem_982 B hb' hb h_step_51736]
theorem aux_lem_29139 {B : AuxNs857 p M} {y : M.F} (h : B.AuxNs3975 y) (σ) : AuxNs5286 (zmodDef_124 B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  exacts [(aux_lem_18311 ha h).aux_lem_25996 ha, (aux_lem_18311 hb h).aux_lem_6949 hb (ne_of_zmod_lem_5 t)]

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ aux_sym_4518 Finset.univ fun t => aux_sym_378 B (b t) t
def zmodNnrealSumDef (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ := 2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)
structure AuxNs1035 (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : Prop where
  base : aux_sym_5666 p a
  aux_sym_10411 : ∀ t, aux_sym_5666 p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

namespace AuxNs1035
variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0} (h : AuxNs1035 σ a b)
  {s t : OnePoint (ZMod p)}
include h
theorem aux_mem_lem_1412 : V B a ∈ AuxNs4442 (zmodDef_124 B σ) := (of_zmod_lem B σ).aux_sym_208 (.inl ⟨a, h.base, rfl⟩)
theorem aux_mem_lem_1601 (t) : aux_sym_378 B (b t) t ∈ AuxNs4442 (zmodDef_124 B σ) :=
  (of_zmod_lem B σ).aux_sym_208 (.inr ⟨b t, t, h.aux_sym_10411 t, h.supp t, rfl⟩)
theorem aux_sym_208 : field B a b ∈ AuxNs4442 (zmodDef_124 B σ) :=
  (of_zmod_lem B σ).aux_lem_3518.box _ (h.aux_mem_lem_1412 B) _ ((of_zmod_lem B σ).aux_lem_3518.aux_mem_lem_868 fun t _ => h.aux_mem_lem_1601 B t)
theorem aux_eq_lem_14424 (h' : AuxNs1035 σ a' b') : field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (of_zmod_lem B σ).aux_lem_3518
  rw [field, field, field, flat.aux_eq_lem_10110 (h.aux_mem_lem_1412 B) (flat.aux_mem_lem_868 fun t _ => h.aux_mem_lem_1601 B t) (h'.aux_mem_lem_1412 B)
    (flat.aux_mem_lem_868 fun t _ => h'.aux_mem_lem_1601 B t), aux_eq_lem_6787 B h.base h'.base,
    ← flat.aux_sym_8544 (fun t _ => h.aux_mem_lem_1601 B t) fun t _ => h'.aux_mem_lem_1601 B t]
  exact congrArg _ (aux_eq_lem_11186 fun t _ => B.aux_sym_8892 (h.aux_sym_10411 t) (h'.aux_sym_10411 t) (ne_zero_of_zmod_lem_21 t))
theorem aux_eq_zero_lem_234 {y : M.F} (hy : B.AuxNs3975 y) : aux_sym_6129 y (field B a b) = 0 := by
  have cone := (of_zmod_lem B σ).aux_eq_zero_lem_1619 (aux_lem_29139 hy σ)
  have aux_sym_3240 : ∀ γ, aux_sym_5666 p γ → ∀ t, aux_sym_6129 y (aux_sym_378 B γ t) = 0 := fun γ hγ t => (hy.aux_sym_8338 hγ).1 _ (ne_zero_of_zmod_lem_21 t)
  refine (cone.box _ ⟨h.aux_mem_lem_1412 B, ?_⟩ _ (cone.aux_sym_4518 fun t _ => ⟨h.aux_mem_lem_1601 B t, aux_sym_3240 _ (h.aux_sym_10411 t) t⟩)).2
  have pos := aux_lem_18311 h.base hy
  have pair := aux_eq_lem_14929 B h.base (ne_of_zmod_lem_5 OnePoint.infty)
  have h₁ : 0 ≤ aux_sym_6129 y (V B a) := pair.1 ▸ aux_le_lem_7823 (pos _).1 (pos _).1
  have h₂ : 0 ≤ aux_sym_6129 y (V' B a) := pair.2 ▸ aux_le_lem_7823 (pos _).2 (pos _).2
  linarith [(aux_lem_27520 B h.base).aux_le_lem_6218 y]
open Classical in
theorem finset_eq_lem_40 (hst : s ≠ t) : field B a b = aux_sym_378 B (a + b s) s ⊞₂ aux_sym_378 B (a + b t) t ⊞₂
    aux_sym_4518 ((Finset.univ.erase s).erase t) fun u => aux_sym_378 B (b u) u := by
  have flat := (of_zmod_lem B σ).aux_lem_3518
  rw [field, flat.finset_eq_lem_94 hst (h.aux_mem_lem_1601 B), ← flat.aux_lem_58 (h.aux_mem_lem_1412 B)
    (flat.box _ (h.aux_mem_lem_1601 B s) _ (h.aux_mem_lem_1601 B t)) (flat.aux_mem_lem_868 fun u _ => h.aux_mem_lem_1601 B u),
    (aux_eq_lem_14929 B h.base hst).1, aux_lem_28830 B h.base h.base (h.aux_sym_10411 s) (h.aux_sym_10411 t) hst]
theorem aux_eq_lem_10364 (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = aux_sym_378 B (a + b s) s ⊞₂ aux_sym_378 B (a + b t) t := by
  rw [h.finset_eq_lem_40 B hst, aux_eq_zero_lem_1626, aux_sym_4274]
  intro u hu
  simp only [Finset.mem_erase] at hu
  exact aux_eq_zero_lem_1164 B (h.aux_sym_10411 u) (ne_zero_of_zmod_lem_21 u) (h0 u hu.2.1 hu.1)
theorem aux_eq_lem_15880 (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ aux_sym_378 B (b s) s := by
  rw [field, (of_zmod_lem B σ).aux_lem_3518.aux_eq_lem_3505 (u := fun t => aux_sym_378 B (b t) t) (Finset.mem_univ s) (h.aux_mem_lem_1601 B s)
    fun u _ hu => aux_eq_zero_lem_1164 B (h.aux_sym_10411 u) (ne_zero_of_zmod_lem_21 u) (h0 u hu)]
theorem zmod_dist_le_lem_6 {σ'} (h' : AuxNs1035 σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) : dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  rw [add_mul]
  refine (dist_lem_19 _ _ _ _).trans (add_le_add (dist_le_lem_86 B h.base h'.base hε ha) ((dist_sum_le_of_finset_lem_2 _ _ _).trans ?_))
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun t _ => dist_le_lem_59 B (h.aux_sym_10411 t) (h'.aux_sym_10411 t) (ne_zero_of_zmod_lem_21 t) hε (hb t)
theorem integrable_of_measure_lem {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => zmodNnrealSumDef (a μ) fun t => b t μ) m :=
  ((aux_sym_75 h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((aux_sym_75 (h.aux_sym_10411 t) h.base hm).const_mul 2).add (aux_sym_75 (h.aux_sym_10411 t) (h.aux_sym_10411 t) hm))
theorem integral_eq_lem_52 : aux_sym_2804 (field B a b) ^ 2 = ∫ μ, zmodNnrealSumDef (a μ) (fun t => b t μ) ∂B.m := by
  classical
  have flat := (of_zmod_lem B σ).aux_lem_3518
  have mem := fun t (_ : t ∈ Finset.univ) => h.aux_mem_lem_1601 B t
  have aux_sym_1378 : aux_sym_6129 (V B a) (V B a) = 2 * ∫ μ, (a μ * a μ : ℝ) ∂B.m := by
    have pair := (aux_eq_lem_14929 B h.base (ne_of_zmod_lem_5 OnePoint.infty)).1
    have add := aux_sym_5591.aux_eq_lem_12972 (aux_lem_27520 B h.base) (aux_lem_25996 B h.base h.base (zmod_aux OnePoint.infty)).2.1
      (aux_lem_25996 B h.base h.base OnePoint.infty).2.1
    rw [← pair, aux_sym_876 _ (aux_sym_378 B a _), aux_sym_876 _ (aux_sym_378 B a _), integral_eq_lem_41 B h.base h.base,
      integral_eq_lem_41 B h.base h.base] at add
    rw [add, two_mul]
  have aux_sym_2217 : ∀ t, aux_sym_6129 (aux_sym_4518 Finset.univ fun u => aux_sym_378 B (b u) u) (aux_sym_378 B (b t) t) = ∫ μ, (b t μ * b t μ : ℝ) ∂B.m :=
    fun t => by simp [aux_sym_876 _ (aux_sym_378 B (b t) t), flat.sum_lem_175 (h.aux_mem_lem_1601 B t) mem, integral_eq_lem_20 B (h.aux_sym_10411 t) (h.aux_sym_10411 _)]
  have aux_sym_8707 : ∀ t, aux_sym_6129 (V B a) (aux_sym_378 B (b t) t) = ∫ μ, (b t μ * a μ : ℝ) ∂B.m :=
    fun t => by rw [aux_sym_876, integral_eq_lem_41 B (h.aux_sym_10411 t) h.base]
  have i₁ := (aux_sym_75 h.base h.base B.aux_eq_zero_lem_292).const_mul 2
  have i₂ := fun t => (aux_sym_75 (h.aux_sym_10411 t) h.base B.aux_eq_zero_lem_292).const_mul 2
  have i₃ := fun t => aux_sym_75 (h.aux_sym_10411 t) (h.aux_sym_10411 t) B.aux_eq_zero_lem_292
  have i₄ : ∀ t, Integrable (fun μ => (2 * (b t μ * a μ) + b t μ * b t μ : ℝ)) B.m := fun t => (i₂ t).add (i₃ t)
  rw [field, aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604, aux_sym_1378, flat.sum_lem_175 (flat.aux_mem_lem_868 mem) mem,
    flat.sum_lem_175 (h.aux_mem_lem_1412 B) mem]
  simp only [aux_sym_2217, aux_sym_8707, zmodNnrealSumDef]
  rw [integral_add i₁ (integrable_finsetSum _ fun t _ => i₄ t), integral_finsetSum _ fun t _ => i₄ t]
  simp only [integral_add (i₂ _) (i₃ _), integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end AuxNs1035

end aux_sym_4249.aux_sym_1256.AuxNs5099
