module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895.aux_sym_309
open NumberField Height Real Module Polynomial IntermediateField aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs4620 AuxNs3019.AuxNs6255

def auxDef_10876 (P : ℚ[X][X]) (J : ℝ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J ∧ P.evalEval z.1 z.2 = 0

def polyExpFinsetDef_2 (Q : ℚ[X][X] → Prop) (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (K : Type) [Field K] [Algebra ℚ K]
  (P : ℚ[X][X]) (x y : K) (T : Finset (ℚ × ℚ)), 0 ≤ J → AuxNs699 ℚ K → 1 ≤ aux_sym_2928 ℚ K → AuxNs6188 P x y → auxDef_682 P n →
    P.IsPrimitive → Q P → auxDef_10876 P J T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

def AuxNs6311 (G : ℕ → ℕ) : Prop := polyExpFinsetDef_2 (fun _ => True) G

def polyFinsetCardDef_10 {k : Type} [Field k] (S : k → Prop) (d n : ℕ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℚ), AuxNs6069 S d n A B ∧ AuxNs6069 S d n A' B ∧
    (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z.1 ∉ E →
      B.eval (z.1 : k) ≠ 0 ∧ (A'.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)) ^ 2 =
        ∏ a, (A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k) - e a)

def auxDef_11734 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (s : K), AuxNs699 ℚ K → ℚ⟮s⟯ = ⊤ → aux_sym_2928 ℚ K = 0

def AuxNs1011 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (n : ℕ) (J : ℝ)
  (T : Finset (ℚ × ℚ)), P.Monic → AuxNs6188 P x y → aux_sym_2928 ℚ K = 1 → auxDef_682 P n → P.evalEval x₀ y₀ = 0 →
    (derivative P).evalEval x₀ y₀ ≠ 0 → auxDef_10876 P J T →
      polyFinsetCardDef_10 (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def AuxNs641 (G : ℕ → ℕ) : Prop := ∀ (d n : ℕ) (J : ℝ) (T : Finset (ℚ × ℚ)), d ≤ n → 1 ≤ J →
  (∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J) → polyFinsetCardDef_10 (k := AlgebraicClosure ℚ) (fun _ => True) d n T →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), numberFieldFinrankDef_93 (G n) (G n * J) F ∧
      polyFinsetCardDef_10 (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def AuxNs6631 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → auxDef_682 P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0}.encard ≤ (16 * n ^ 3 : ℕ)

def AuxNs2073 (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (ℚ × ℚ)) (F : Type) [Field F]
  [NumberField F], 1 ≤ J → P.Monic → Irreducible P → auxDef_682 P n → auxDef_10876 P J T → numberFieldFinrankDef_93 n J F →
    polyFinsetCardDef_10 (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure AuxNs5867 : Prop where
  line : finrankSubmoduleAlgHomDef → auxDef_11734
  model : AuxNs1528 → AuxNs6340 → AuxNs4235 → AuxNs1659 → auxDef_11734 → AuxNs1011
  aux_sym_10753 : ∀ G G', Lift G G' → AuxNs5824 G → AuxNs641 G'
  common : AuxNs6631
  aux_sym_910 : AuxNs6631 → numberFieldFinrankLogDef_120 → ∀ G G', Lift G G' → numberFieldExpFinsetDef G → AuxNs2073 G'
  monic : AuxNs1011 → AuxNs6631 → ∀ G G', Lift G G' → numberFieldPolyFinrankDef_11 G → AuxNs641 G → AuxNs2073 G →
    polyExpFinsetDef_2 Monic G'
  aux_sym_4519 : ∀ G G', Lift G G' → polyExpFinsetDef_2 Monic G → AuxNs6311 G'

theorem AuxNs5867.aux_decl_802 (s : AuxNs5867) (aux_sym_2536 : finrankSubmoduleAlgHomDef) (branch : AuxNs1528) (aux_sym_889 : AuxNs6340)
    (aux_sym_7777 : AuxNs4235) (fraction : AuxNs1659) (meet : numberFieldFinrankLogDef_120) {G : ℕ → ℕ} (h : aux_sym_8606 G) (zero : AuxNs5824 G)
    (count : numberFieldExpFinsetDef G) (high : AuxNs5983 G numberFieldPolyFinrankDef_11) : AuxNs5983 (aux_sym_1727^[3] G) AuxNs6311 := by
  have up : ∀ i {G'}, (∀ b, aux_sym_1727^[i + 1] G b ≤ G' b) → Lift (aux_sym_1727^[i] G) G' := fun i _ hG => AuxNs156.lift (i := 0)
    ⟨h.aux_sym_9103 i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' aux_sym_1727]; exact hG b⟩
  have u₁ := up 0 (h.aux_sym_4452 1 0)
  exact fun _ hG => s.aux_sym_4519 _ _ (up 2 hG) (s.monic (s.model branch aux_sym_889 aux_sym_7777 fraction (s.line aux_sym_2536))
    s.common _ _ (up 1 (h.aux_sym_4452 2 0)) (high _ (h.aux_sym_4452 0 1)) (s.aux_sym_10753 _ _ u₁ zero)
      (s.aux_sym_910 s.common meet _ _ u₁ count))

end AuxNs3019.AuxNs3895.aux_sym_309
