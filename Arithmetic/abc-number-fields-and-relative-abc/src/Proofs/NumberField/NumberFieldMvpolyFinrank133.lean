import Proofs.General.AuxLemmas1365
import Proofs.WittVector.WittNumberFieldMatrix5
import Proofs.General.AuxLemmas1396
import Proofs.Prime.CoprimeLogCard3
import Proofs.Topology.ZmodPrimeFilter15

namespace aux_sym_5167.aux_sym_10058.AuxNs21
open E AuxNs477 AuxNs477.AuxNs306
def auxDef_5922 (n : ℕ) : ℕ := 12000 * n * (E.AuxNs6720.auxDef_154 n * 530) ^ 2
def auxDef_10138 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ auxDef_5922 n
def auxDef_3501 (n a k : ℕ) : ℕ := auxDef_10138 n (2 * k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * k ^ 4))
def auxDef_427 (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (aux_sym_6479.auxDef_11267 a a n k) + 1) * aux_sym_6479.auxDef_11267 a a n k
def auxDef_8577 (n a : ℕ) : ℕ → ℕ := auxDef_1681
    (AuxStruct14.auxDef_13421 (auxDef_427 n (auxDef_3501 n)) (3 * a))
def aux_sym_10907 (q t : ℕ) : ℕ := auxDef_9730 q (auxDef_3824 (auxDef_10092 q) q t) + 1
def auxDef_3782 (q t : ℕ) : ℕ := max (auxDef_4097 q t ^ 2 + 11) (aux_sym_10907 q t)
def auxDef_9465 (q t : ℕ) : ℕ := AuxNs781.auxDef_10060
    (auxDef_8577 (aux_sym_10907 q t) (auxDef_3782 q t)) q t
def auxDef_4887 (t : ℕ) : ℕ := auxDef_9465 3 (t + 1)
def auxDef_14140 (t : ℕ) : ℕ := auxDef_5922 (aux_sym_10907 3 (t + 1))
def auxDef_10831 (t : ℕ) : ℕ := 9 * auxDef_4887 t * (auxDef_14140 t).factorial
end aux_sym_5167.aux_sym_10058.AuxNs21

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs21
open NumberField Module
def aux_sym_217 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * ((1 + Real.log (finrank ℚ F)) ^ E + numberFieldFinrankLogDef_102 F)
def numberFieldDef_47 (ε : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  aux_sym_4157.ht x ≤ (1 + ε) * aux_sym_4157.finrankIdealLogDef_6 x + aux_sym_217 E C F
def numberFieldMvpolyAlgHomDef_2 (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ),
      G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + aux_sym_217 E C F ≤
        aux_sym_4157.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * aux_sym_4157.ht ((a : F) / b) ≤ numberFieldMvpolyFinrankDef_55 q G a b
def numberFieldCardDef_3 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ →
    ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ),
      Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → aux_sym_217 E (B k) F ≤ J → P F ι κ n s k (B k) J
def cardDef_107 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : AuxNs4834) (J : ℝ), T.AuxNs406 → auxDef_2936 T →
      (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → aux_sym_217 E (B T.k) F ≤ J → wittRingHomPrimeDef_2 F T (B T.k) J

theorem aux_sym_6226 (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ numberFieldFinrankLogDef_102 F ∧
    (∀ C C' : ℕ, C ≤ C' → aux_sym_217 E C F ≤ aux_sym_217 E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ aux_sym_217 E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + numberFieldFinrankLogDef_102 F) ≤ aux_sym_217 E C F) ∧
    ∀ C : ℕ, 0 ≤ aux_sym_217 E C F := by
  have hD : 0 ≤ numberFieldFinrankLogDef_102 F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + numberFieldFinrankLogDef_102 F) ≤
      aux_sym_217 E C F := fun C c h => by
    rw [aux_sym_217]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold aux_sym_217
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold aux_sym_217
    positivity

end aux_sym_5167.aux_sym_10058.AuxNs21
