module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasureZmodDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

structure AuxNs3805 (sc : AuxStruct286) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.AuxStruct96 sc.ω β q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  aux_sym_1790 : w.AuxStruct101 sc.ω
  aux_sym_3831 : AuxNs5949 sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q
  log_fld_15 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

theorem AuxNs3805.aux_decl_337 {sc sc' : AuxStruct286} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc β q a) (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y)
    (hT : sc.T ≤ sc'.T) (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ)
    (aux_sym_903 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.AuxNs3805 sc' β q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ aux_sym_903 ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.aux_sym_3123, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.aux_sym_1790, J.aux_sym_3831, J.le_one, J.supp,
    aux_sym_903, J.log_fld_15.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans hG⟩, hd.trans he⟩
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

variable {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

def nnrealFinsetDef {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) :
    w.W.M.F :=
  aux_sym_4518 Finset.univ fun α => (J α).Y (X α)

def AuxNs5885 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α), AuxNs2909 (fun o α => X α o) →
    w.aux_sym_49 (w.nnrealFinsetDef J X) R D (ε * Real.sqrt (Fintype.card σ))

open Classical in
def algHomZmodDef_5 {ν : Type} [Fintype ν] (P : Nat.Primes) (n : ℕ) (ε : ℝ)
    (E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (V : ν → aux_sym_1797 → 𝓞 L) : Prop :=
  AuxNs2909 (fun o i => E i o) ∧ ∀ α τ', aux_sym_297 (fun o => E (α, τ') o ≠ w.aux_sym_3555 P n (τ' • V α o)) ≤ ε

open Classical in
def AuxNs6522 {ν : Type} [Fintype ν] (sc : AuxStruct286) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → aux_sym_1797 → 𝓞 L) (x : w.W.M.F) : Prop :=
  x.aux_sym_181 = 0 ∧ w.aux_sym_49 x sc.G sc.G sc.e ∧ sc.ω.AuxNs6603 (1 / 10) fun P =>
    ∀ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.algHomZmodDef_5 P sc.n sc.τ E V →
      dist (w.aux_sym_27 P x) (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i)) ≤ sc.e

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
