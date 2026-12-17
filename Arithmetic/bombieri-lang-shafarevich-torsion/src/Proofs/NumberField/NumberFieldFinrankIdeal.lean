import Proofs.General.AuxLemmas229
import Proofs.NumberField.NumberFieldLinearMapComputable
import Proofs.General.AuxLemmas301

namespace AuxNs4536

open NumberField Module AuxNs6036 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4886 CategoryTheory AlgebraicGeometry

def AuxNs6036.aux_decl_971 {K : Type} [Field K] (A : AuxNs6036 K) : aux_sym_5167.aux_sym_6953.AuxNs6036 K :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

def numberFieldLogDef_12 (c : ℕ → ℕ → ℕ) (p : ∀ (K : Type) [Field K] [NumberField K] (A : aux_sym_5167.aux_sym_6953.AuxNs6036 K),
    aux_sym_5167.aux_sym_6953.AuxNs1953 K A.auxDef_212 A.dim → ℝ → Prop) : Prop :=
  auxDef_14159 c fun {K _ A} P q C => A.aux_decl_432 ≠ 0 → IsDense (aux_sym_3863 P) →
    ∀ m : aux_sym_5167.aux_sym_6953.AuxNs1953 K A.aux_decl_971.auxDef_212 A.aux_decl_971.dim, m.AuxNs315 →
      ∃ H ≤ C * (1 + Real.log |(discr K : ℝ)|) * q, p K A.aux_decl_971 m H

theorem AuxNs6036.AuxNs6688.aux_decl_971 {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {w} (h : A.AuxNs6688 w) :
    A.aux_decl_971.algHomDef_122 w := fun γ hγ ⟨p, _, e, a, b⟩ n P hn o =>
  Additive.toMul.injective (Over.OverMorphism.ext
    ((((aux_sym_4681.1 K).2 A).2.1 w).1 h p e { γ with commutes' := hγ } n P.toMul a b hn o))

theorem aux_lem_13745 {c : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} {p} (aux_sym_8494 : idealLogFinsetDef_3 c) (h : intermediateFieldNumberFieldFinrankDef_63 C p)
    {c' : ℕ → ℕ → ℕ} (e : ∀ g d, c' g d = (g + 1 + C g 0 d) * c g d) : numberFieldLogDef_12 c' p := by
  obtain rfl : c' = _ := funext₂ e
  intro K _ A m X P q hq g₀ dense f hf
  obtain ⟨S, good, sum⟩ := aux_sym_8494 K A m X P q hq g₀ dense
  refine ⟨_, ?_, h 0 K A.aux_decl_971 S (fun w hw => (good w hw).aux_decl_971) f hf⟩
  change (A.aux_decl_432 / 2 + _ : ℝ) * _ + C A.aux_decl_432 0 _ ≤ _
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self (add_nonneg s₀ D₀) d₁
  have low := div_nonneg (add_nonneg s₀ D₀) (zero_le_one.trans d₁)
  push_cast
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize ∑ w ∈ S, Real.log _ = s at s₀ sum le
  generalize Real.log _ = D at D₀ le
  have g₁ := Nat.cast_nonneg (α := ℝ) A.aux_decl_432
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.aux_decl_432 0 (finrank ℚ K))
  have key : 1 + t ≤ (1 + D) * (c A.aux_decl_432 (finrank ℚ K) * q) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key (add_nonneg (add_nonneg g₁ zero_le_one) C₀)]

def aux_sym_9884 (g d : ℕ) : ℕ := (g + 1 + _root_.ack 28 (g + d + 5)) * _root_.ack 9 (g + d + 5)

def numberFieldRingHomAlgHomDef_21 : Prop := numberFieldLogDef_12 aux_sym_9884 fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : aux_sym_5167.aux_sym_6953.AuxNs6036 L') [Algebra A.auxDef_212 A'.auxDef_212],
    aux_sym_5167.aux_sym_6953.IsCompositumInternal (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.auxDef_212 A'.auxDef_212) →
      ∀ 𝒩 : AuxNs4412 A' (𝓞 L'), 𝒩.schemeAlgHomDef_3 ∨ IsProper 𝒩.hom →
        auxDef_3860 m (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef L' A'.auxDef_212)) H

def finrankDef_66 : Prop :=
  numberFieldLogDef_12 aux_sym_9884 fun K _ _ _ m H => m.ringHomComplexLogDef ≤ ((finrank ℚ K * H : ℝ) : EReal)

theorem AuxNs6767.aux_sym_940 (h : AuxNs6767) : numberFieldRingHomAlgHomDef_21 ∧ finrankDef_66 :=
  ⟨aux_lem_13745 h.2.2.1 aux_sym_5167.AuxNs2305.AuxNs3063.stableNeronHeightWith_ack fun _ _ => by rw [aux_sym_9884, add_zero],
    aux_lem_13745 h.2.2.1 aux_sym_5167.AuxNs2305.AuxNs3063.aux_lem_5147 fun _ _ => by rw [aux_sym_9884, add_zero]⟩

end AuxNs4536
