import Proofs.Computability.ComputableFinsetSum12
import Proofs.NumberField.NumberFieldPlaceMatrix53
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

def numberFieldSubmoduleDef_6 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)), auxDef_12003 L U → submoduleDef_2 U ≤ (4 : ℝ) ^ n * n * (aux_sym_2782 L + n)

def numberFieldPlaceFinrankDef_69 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin
               R), AuxNs100 L T h_step_14247 aux_sym_5389 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_step_14247 aux_sym_5389 x ≤ auxDef_2074 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A n R d t :
          ℝ) * aux_sym_260 L T < aux_decl_372 x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), auxDef_12003 L U ∧ x ∈ U

def auxDef_9790 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_39155 : ℕ → ℕ), numberFieldPlaceFinsetDef_2 →
    numberFieldPlaceFinrankDef_75 C₃ → numberFieldPlaceFinrankDef_18 C₇ → numberFieldFinrankLogDef_18 Cₛ →
        numberFieldPlaceFinrankDef_83 h_step_39155 → numberFieldPlaceFinrankDef_96 G →
    numberFieldPlaceFinrankDef_69 (aux_decl_678 G C₃ C₇ Cₛ h_step_39155)

def auxDef_10848 (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2

theorem aux_lem_2191 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hE : numberFieldPlaceFinrankDef_69 A)
    (h_step_2868 : numberFieldSubmoduleDef_6) (hN : numberFieldSubmoduleDef_5) (h_step_20790 : numberFieldPlaceExpDef) :
    auxDef_11875 A auxDef_10848 := by
  intro n R d t hn K _ _ hd L T h_step_14247 aux_sym_5389 hF x hx hl hA
  have h7 : 0 ≤ aux_sym_2782 L := (h_step_20790.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (auxDef_10848 n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold auxDef_10848
    push_cast
    ring
  have h_step_16828 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hE n R d t hn K hd L T h_step_14247 aux_sym_5389 hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := h_step_20790.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hN n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := h_step_2868 n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (aux_sym_2782 L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + aux_sym_2782 L) := by
      nlinarith [mul_nonneg (mul_nonneg aux_sym_1930 aux_sym_1930) h7, mul_nonneg aux_sym_1930 h7]
    calc aux_decl_372 y ≤ submoduleDef_2 U := hyh
      _ ≤ 4 ^ n * n * (aux_sym_2782 L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (aux_sym_2782 L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + aux_sym_2782 L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + aux_sym_2782 L) := by ring

theorem aux_lem_3611 {aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_4249 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {h_step_39155 : ℕ → ℕ} (hH : numberFieldPlaceMatrixDef_5 aux_sym_10419) (h_step_3341 : auxDef_2406) (h_step_46538 : auxDef_9790) (h₁ :
             numberFieldPlaceFinsetDef_2)
    (h₃ : numberFieldPlaceFinrankDef_75 C₃) (h₄ : numberFieldPlaceFinrankDef_39 h_step_4249) (hCB : matrixDef_249) (h_step_39252 :
        matrixDetProdDef_8)
    (h_step_36136 : matrixDetProdDef_6) (h_step_38099 : numberFieldLinIndepFinsetDef) (h₇ : numberFieldPlaceFinrankDef_18 C₇) (h_step_2868 :
        numberFieldSubmoduleDef_6)
    (hN : numberFieldSubmoduleDef_5) (hS : numberFieldFinrankLogDef_18 Cₛ) (hP : numberFieldPlaceFinrankDef_83
        h_step_39155) (h_step_20790 : numberFieldPlaceExpDef) :
    auxDef_11875 (auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155) auxDef_10848 :=
  aux_lem_2191 (h_step_46538 _ C₃ C₇ Cₛ h_step_39155 h₁ h₃ h₇ hS hP (h_step_3341 aux_sym_10419 C₃ h_step_4249 hH h₃ h₄ hCB h_step_39252 h_step_36136 h_step_38099))
    h_step_2868 hN h_step_20790

theorem of_computable_lem_25 {aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_4249 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {h_step_39155 : ℕ → ℕ}
    (h_step_3533 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_sym_10419 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_step_23942 : Computable fun p : ℕ × ℕ × ℕ => h_step_4249 p.1 p.2.1 p.2.2)
    (h_step_6337 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_step_10889 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_step_28491 : Computable h_step_39155)
    (hH : numberFieldPlaceMatrixDef_5 aux_sym_10419) (h_step_3341 : auxDef_2406) (h_step_46538 : auxDef_9790) (h₁ : numberFieldPlaceFinsetDef_2)
    (h₃ : numberFieldPlaceFinrankDef_75 C₃) (h₄ : numberFieldPlaceFinrankDef_39 h_step_4249) (hCB : matrixDef_249) (h_step_39252 :
        matrixDetProdDef_8)
    (h_step_36136 : matrixDetProdDef_6) (h_step_38099 : numberFieldLinIndepFinsetDef) (h₇ : numberFieldPlaceFinrankDef_18 C₇) (h_step_2868 :
        numberFieldSubmoduleDef_6)
    (hN : numberFieldSubmoduleDef_5) (hS : numberFieldFinrankLogDef_18 Cₛ) (hP : numberFieldPlaceFinrankDef_83
        h_step_39155) (h_step_20790 : numberFieldPlaceExpDef) :
    computableDef_83 :=
  ⟨fun p => auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 p.1 p.2.1 p.2.2.1 p.2.2.2, auxDef_10848,
    computable_lem_490 h_step_3533 c₃ h_step_23942 h_step_6337 h_step_10889 h_step_28491 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (aux_sym_828 (aux_lem_67 (aux_sym_435 4) Computable.id) (aux_lem_67 (aux_sym_10502 Computable.id (aux_sym_435 1)) (aux_sym_435 2))).of_eq
      fun _ => rfl,
    aux_lem_3611 hH h_step_3341 h_step_46538 h₁ h₃ h₄ hCB h_step_39252 h_step_36136 h_step_38099 h₇ h_step_2868 hN hS hP h_step_20790⟩

end aux_sym_4781.AuxNs4098
