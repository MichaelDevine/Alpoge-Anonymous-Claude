module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

structure aux_sym_6503 where
  β : ℝ
  η : ℝ
  K : ℕ
  fld_2271 : 0 < β
  fld_2681 : 0 < η
  fld_1681 : η ≤ 1 / 50

namespace aux_sym_6503

def aux_sym_2084 (g : aux_sym_6503) (i : ℕ) : Set ℝ := Set.Ioc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))

end aux_sym_6503

structure AuxNs38 (g : aux_sym_6503) where
  φ : ℕ → ℝ≥0
  f : ℕ → ℕ
  fld_1363 : ∀ i, φ i ≤ 1
  φ_one : ∀ i, 2 ≤ f i → φ i = 1

namespace AuxNs38
variable {g : aux_sym_6503} (s : AuxNs38 g)

def aux_sym_3831 : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range g.K, if m < s.f i then s.φ i * (g.aux_sym_2084 i).indicator 1 μ else 0

def finsetIndicatorSumDef_5 (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.φ i : ℝ) * (g.aux_sym_2084 i).indicator 1 μ

def auxDef_6692 (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.f i : ℝ) * (g.aux_sym_2084 i).indicator 1 μ

def AuxNs1162 (hi : ℝ) : Prop := ∀ i < g.K, s.φ i ≠ 0 → s.f i ≠ 0 → g.β * Real.exp ((i + 1) * g.η) ≤ hi

end AuxNs38

structure AuxStruct286 where
  ω : AuxNs26
  n : ℕ
  T : ℝ
  e : ℝ
  τ : ℝ
  G : ℝ
  lo : ℝ
  Y : ℝ
  aux_sym_7862 : ω.AuxNs381 lo Y
  aux_sym_1418 : 1 ≤ n
  log_fld_46 : n * Real.log Y ≤ T
  aux_sym_5686 : 100 ≤ T
  aux_sym_10381 : T ≤ G
  aux_sym_1729 : 0 < e
  aux_sym_2272 : e ≤ 1 / T
  aux_sym_3445 : 0 < τ
  fld_2523 : τ ≤ (e / T) ^ 4
  fld_1990 : (G / e) ^ 20 ≤ ω.Λ

def aux_sym_4585 (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (T' : ℝ) : Prop :=
  (g.K : ℝ) ≤ T' ∧ Real.exp (g.K * g.η) ≤ T' ∧ T' ^ c ≤ g.β ∧ (g.β * T') ^ c ≤ sc.lo ∧
    (g.β * T') ^ c ≤ sc.ω.Λ ∧ sc.lo = (⌊sc.lo⌋₊ : ℝ) ∧ sc.ω.AuxNs397 ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ sc.Y ≤ 2 * sc.lo

def AuxNs1240 (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) : Prop := (sc.e ≤ (sc.T ^ c)⁻¹ ∧ g.β⁻¹ ≤ sc.τ) ∧ aux_sym_4585 c sc g sc.T

structure AuxStruct14 (g : aux_sym_6503) (L : ℕ) where
  aux_sym_8806 : ℕ → ℕ
  anti : Antitone aux_sym_8806
  flat : ∀ i < L, aux_sym_8806 i = aux_sym_8806 0
  zero : ∀ i, g.K ≤ i → aux_sym_8806 i = 0

namespace AuxStruct14
variable {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L)

def n : ℕ := t.aux_sym_8806 0

def aux_sym_8131 (i : ℕ) : ℕ := t.aux_sym_8806 i - t.aux_sym_8806 (i + L)

def finsetIndicatorSumDef (μ : ℝ) : ℝ :=
  if μ ≤ g.β then (t.aux_sym_8806 0 : ℝ) else ∑ i ∈ Finset.range g.K, (t.aux_sym_8806 i : ℝ) * (g.aux_sym_2084 i).indicator 1 μ

def nnrealFinsetIndicatorDef (iA : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range iA, if m < t.aux_sym_8131 i then (g.aux_sym_2084 i).indicator 1 μ else 0

end AuxStruct14

def aux_sym_6503.nnrealFinsetIndicatorDef_9 (g : aux_sym_6503) (i₀ i₁ : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  if m = 0 then ∑ i ∈ Finset.Ico i₀ i₁, (g.aux_sym_2084 i).indicator 1 μ else 0

namespace AuxNs1686
variable (w : AuxNs1686)

structure AuxNs3805 (sc : AuxStruct286) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.AuxStruct96 sc.ω q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  aux_sym_3831 : AuxNs5949 sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * sc.Y ^ sc.n ≤ sc.τ * q
  log_fld_15 : Real.log q ≤ sc.T

theorem AuxNs3805.aux_decl_337 {sc sc' : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ) (aux_sym_903 : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.AuxNs3805 sc' q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ aux_sym_903 ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.aux_sym_3831, J.le_one, J.supp, aux_sym_903,
    J.log_fld_15.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy.mono hG hG, hd.trans he⟩
  · have h := J.names X hX
    unfold AuxNs5963 AuxNs26.AuxNs6603 at h ⊢
    classical
    refine le_trans ?_ (h.trans he)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hP
      simp only [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
    · intro P _ _
      exact sc.ω.nonneg P

variable {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def nnrealFinsetDef {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (X : ∀ α, aux_sym_1797 → ZMod (q α)) : w.A.M.F :=
  aux_sym_4518 Finset.univ fun α => (J α).Y (X α)

def AuxNs5885 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, aux_sym_1797 → ZMod (q α), AuxNs2909 (fun ω α => X α ω) →
    w.aux_sym_49 (w.nnrealFinsetDef J X) R D (ε * Real.sqrt (Fintype.card σ))

def AuxNs6522 (sc : AuxStruct286) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → aux_sym_1797 → ℤ) (x : w.A.M.F) : Prop :=
  x.aux_sym_181 = 0 ∧ w.aux_sym_49 x sc.G sc.G sc.e ∧ sc.ω.AuxNs6603 (1 / 10) fun P =>
    ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω α => E α ω) →
      (∀ α, aux_sym_297 (fun ω => E α ω ≠ aux_sym_4713 _ (V α) ω) ≤ sc.τ) →
      dist (w.A.auxDef_6224 P x) (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E α)) ≤ sc.e

end AuxNs1686

end aux_sym_9833
