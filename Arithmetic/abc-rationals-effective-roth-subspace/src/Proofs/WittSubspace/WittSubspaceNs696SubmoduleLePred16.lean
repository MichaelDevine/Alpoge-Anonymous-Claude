import Proofs.CombinatoricsGraph.WittSubspaceNs696CalculusComputableEq16
import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFinPart4
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
open _root_.NumberField

def IsSubmoduleLePred16 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)), IsRigid L U → submoduleDef_6 U ≤ (4 : ℝ) ^ n * n * (listHeight L + n)

def IsInfPlaceFinPlaceFinrankNeZeroPred16 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin
               R), Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A n R d t :
          ℝ) * complexAnalyticDef_2 L T < affineHeight x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), IsRigid L U ∧ x ∈ U

def IsWittSubspaceEqPred1102 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_hyp_44312 : ℕ → ℕ), IsInfPlaceFinPlaceExistsPred →
    IsInfPlaceFinPlaceFinrankLePred14 C₃ → IsInfPlaceFinPlaceFinrankLePred C₇ → IsFinrankLogExistsPred2 Cₛ →
        IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312 → IsInfPlaceFinPlaceFinrankLePred16 G →
    IsInfPlaceFinPlaceFinrankNeZeroPred16 (kappa38 G C₃ C₇ Cₛ h_step_hyp_44312)

def wittSubspaceDef_816 (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2

theorem witt_subspace_prop_lem_76 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hE : IsInfPlaceFinPlaceFinrankNeZeroPred16 A)
    (h_step_hyp_3308 : IsSubmoduleLePred16) (hN : IsSubmoduleExistsPred44) (h_step_hyp_23480 : InfPlaceFinPlaceStruct10) :
    IsWittSubspaceLePred174 A wittSubspaceDef_816 := by
  intro n R d t hn K _ _ hd L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF x hx hl hA
  have h7 : 0 ≤ listHeight L := (h_step_hyp_23480.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (wittSubspaceDef_816 n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold wittSubspaceDef_816
    push_cast
    ring
  have h_le_hyp_4648 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hE n R d t hn K hd L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := h_step_hyp_23480.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hN n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := h_step_hyp_3308 n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (listHeight L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + listHeight L) := by
      nlinarith [mul_nonneg (mul_nonneg core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142) h7, mul_nonneg core_arithmetic_le_lem_1142 h7]
    calc affineHeight y ≤ submoduleDef_6 U := hyh
      _ ≤ 4 ^ n * n * (listHeight L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (listHeight L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + listHeight L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + listHeight L) := by ring

theorem witt_subspace_prop_lem_108 {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {h_step_hyp_44312 : ℕ → ℕ} (hH : IsInfPlaceFinPlaceFinrankNeZeroPred6 IsArtinGaloisEqPred2136) (h_le_hyp_930 : IsWittSubspaceEqPred276) (h_step_hyp_52572 : IsWittSubspaceEqPred1102) (h₁ :
             IsInfPlaceFinPlaceExistsPred)
    (h₃ : IsInfPlaceFinPlaceFinrankLePred14 C₃) (h₄ : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hCB : MatrixStruct78) (h_step_hyp_44440 :
        MatrixDetProdStruct10)
    (h_step_hyp_40914 : MatrixDetProdStruct6) (h_log_height_hyp_58 : LinIndepCardStruct2) (h₇ : IsInfPlaceFinPlaceFinrankLePred C₇) (h_step_hyp_3308 :
        IsSubmoduleLePred16)
    (hN : IsSubmoduleExistsPred44) (hS : IsFinrankLogExistsPred2 Cₛ) (hP : IsInfPlaceFinPlaceDiscrExistsPred4
        h_step_hyp_44312) (h_step_hyp_23480 : InfPlaceFinPlaceStruct10) :
    IsWittSubspaceLePred174 (polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312) wittSubspaceDef_816 :=
  witt_subspace_prop_lem_76 (h_step_hyp_52572 _ C₃ C₇ Cₛ h_step_hyp_44312 h₁ h₃ h₇ hS hP (h_le_hyp_930 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 hH h₃ h₄ hCB h_step_hyp_44440 h_step_hyp_40914 h_log_height_hyp_58))
    h_step_hyp_3308 hN h_step_hyp_23480

theorem witt_subspace_prop_of_computable_lem_2 {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {h_step_hyp_44312 : ℕ → ℕ}
    (h_computable_hyp_4 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsArtinGaloisEqPred2136 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_hyp_34 : Computable fun p : ℕ × ℕ × ℕ => h_step_hyp_4840 p.1 p.2.1 p.2.2)
    (h_le_hyp_1694 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_computable_hyp_12 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_hyp_48 : Computable h_step_hyp_44312)
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred6 IsArtinGaloisEqPred2136) (h_le_hyp_930 : IsWittSubspaceEqPred276) (h_step_hyp_52572 : IsWittSubspaceEqPred1102) (h₁ : IsInfPlaceFinPlaceExistsPred)
    (h₃ : IsInfPlaceFinPlaceFinrankLePred14 C₃) (h₄ : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hCB : MatrixStruct78) (h_step_hyp_44440 :
        MatrixDetProdStruct10)
    (h_step_hyp_40914 : MatrixDetProdStruct6) (h_log_height_hyp_58 : LinIndepCardStruct2) (h₇ : IsInfPlaceFinPlaceFinrankLePred C₇) (h_step_hyp_3308 :
        IsSubmoduleLePred16)
    (hN : IsSubmoduleExistsPred44) (hS : IsFinrankLogExistsPred2 Cₛ) (hP : IsInfPlaceFinPlaceDiscrExistsPred4
        h_step_hyp_44312) (h_step_hyp_23480 : InfPlaceFinPlaceStruct10) :
    IsComputableExistsPred98 :=
  ⟨fun p => polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 p.1 p.2.1 p.2.2.1 p.2.2.2, wittSubspaceDef_816,
    combinatorics_graph_prop_of_computable_lem_4 h_computable_hyp_4 c₃ h_computable_hyp_34 h_le_hyp_1694 h_computable_hyp_12 h_computable_hyp_48 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (matrix_det_eq_zero_lem_2 (computable_eq_lem (computable_eq_lem_58 4) Computable.id) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 Computable.id (computable_eq_lem_58 1)) (computable_eq_lem_58 2))).of_eq
      fun _ => rfl,
    witt_subspace_prop_lem_108 hH h_le_hyp_930 h_step_hyp_52572 h₁ h₃ h₄ hCB h_step_hyp_44440 h_step_hyp_40914 h_log_height_hyp_58 h₇ h_step_hyp_3308 hN hS hP h_step_hyp_23480⟩

end ExplicitBounds.WittSubspaceNs696
