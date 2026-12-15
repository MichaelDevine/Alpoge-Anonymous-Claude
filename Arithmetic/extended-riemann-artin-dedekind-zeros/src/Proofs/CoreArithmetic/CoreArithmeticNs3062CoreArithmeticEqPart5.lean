module

public import Proofs.CoreArithmetic.CoreArithmeticNs3062ArtinGaloisNs2550Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {l a coreArithmeticDef_352 : ℕ} {𝓜 : MatrixLinearNs2886 l} (e : ∀ k, 𝓜.ArtinGaloisNs1916 k ↪ Fin (a + 1)) (cd : 𝓜.combinatoricsGraphDef_198 → Fin coreArithmeticDef_352 → F)
variable {R X Λ C T coreArithmeticDef_770 U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype coreArithmeticDef_770] [Fintype U]
  {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}

lemma core_arithmetic_eq_lem_16806 (hst : ∀ v i, CoreArithmeticNs2546 m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ)
    (g : Option (Option T) → F) :
    CoreArithmeticNs2252 s fun κ (_ : Unit) => g (st v i κ) :=
  (CoreArithmeticNs2546.IsCoreArithmeticExistsPred526 (hst v i) (hst v) (fun _ => none) fun o _ => g o).le hs fun _ => rfl

lemma core_arithmetic_eq_lem_2678 (hst : ∀ v i, CoreArithmeticNs2546 m (2 ^ m) (st v i)) (complex_analytic_eq_lem_858 : ∀ v c, CoreArithmeticNs2546 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) → Option Λ)
    (g : ((Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) → Option (Option (Option T)) → F) :
    CoreArithmeticNs2252 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  (CoreArithmeticNs2546.IsCoreArithmeticExistsPred526 (complex_analytic_eq_lem_858 v c) (hst v) sl g).le hs fun _ => rfl

lemma core_arithmetic_eq_lem_4418 (hst : ∀ v i, CoreArithmeticNs2546 m (2 ^ m) (st v i)) (complex_analytic_eq_lem_858 : ∀ v c, CoreArithmeticNs2546 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool)
    (j : C ⊕ Λ) :
    CoreArithmeticNs2252 s fun κ (_ : Unit) => propIndicator (IsCoreArithmeticEqPred1092 (st · · κ) (op · · κ) v b j) := by
  cases b <;> rcases j with c | i
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun _ => none) fun w _ => propIndicator (w ≠ 1)
  · exact core_arithmetic_eq_lem_16806 hst hs v i fun o => propIndicator (o ≠ none)
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun _ => none) fun _ _ => propIndicator ((none : Option T) ≠ none)
  · exact core_arithmetic_eq_lem_16806 hst hs v i fun o => propIndicator (o.join ≠ none)

lemma core_arithmetic_eq_lem_7620 (hst : ∀ v i, CoreArithmeticNs2546 m (2 ^ m) (st v i)) (complex_analytic_eq_lem_858 : ∀ v c, CoreArithmeticNs2546 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (artin_galois_exists_lem_598 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : MatrixLinearNs1520 coreArithmeticDef_352 l (a + 1) J ⊕ U) :
    CoreArithmeticNs2252 s fun κ (_ : Unit) =>
      Sum.elim (coreArithmeticDef_1980 e cd (st v · κ) (op v · κ) cl j) (artin_galois_exists_lem_598 (integrable_norm_eq_of_cont_compact_lem (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with ((k | p | p) | u)
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun _ => none) fun w _ => coreArithmeticDef_2478 e cd w k
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun _ => none) fun w _ => coreArithmeticDef_880 e cd w p
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun w => injDef_26 e cd w p.1)
      fun w o => cl (if o = some none then none else injDef_26 e cd w p.1) p.2
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun _ => none) fun _ _ => artin_galois_exists_lem_598 none u
  iterate 2 exact core_arithmetic_eq_lem_16806 hst hs v i fun _ => 0
  · exact core_arithmetic_eq_lem_16806 hst hs v i fun _ => cl (some i) p.2
  · exact core_arithmetic_eq_lem_16806 hst hs v i fun o => artin_galois_exists_lem_598 o.join u

lemma core_arithmetic_le_lem_5560 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card coreArithmeticDef_770 * 2 ^ M ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (core_arithmetic_eq_lem_23628 : card S + card U ≤ q) :
    card ((Σ j, ArtinGaloisNs2550 coreArithmeticDef_770 J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (coreArithmeticDef_770 × ((coreArithmeticDef_1902 J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ coreArithmeticDef_816 J M × U)) *
        (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have h2 : 2 ≤ q := Fact.out
  have h_le_hyp_10318 : 2 ^ J < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have matrix_eq_zero_lem_168 : J + 1 ≤ q := by have : J < 2 ^ J := Nat.lt_two_pow_self; omega
  have hP : card (coreArithmeticDef_1902 J M) ≤ (J + 1) * 2 ^ M := by
    simpa using Finset.sum_le_card_nsmul univ (fun j : Fin (J + 1) => 2 ^ (M - j)) _
      fun j _ => Nat.pow_le_pow_right two_pos (Nat.sub_le M j)
  have hS : card (coreArithmeticDef_816 J M) ≤ card (coreArithmeticDef_1902 J M) * q := by
    simpa using Finset.sum_le_card_nsmul univ (fun p : coreArithmeticDef_1902 J M => 2 ^ p.1.1) q fun p _ =>
      ((Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2)).trans h_le_hyp_10318.le)
  have h_step_hyp_20602 : card coreArithmeticDef_770 * card (coreArithmeticDef_1902 J M) ≤ N * q ^ 1 := by
    nlinarith [Nat.mul_le_mul_left (card coreArithmeticDef_770) hP, Nat.mul_le_mul h3 matrix_eq_zero_lem_168]
  have : card coreArithmeticDef_770 * card (coreArithmeticDef_816 J M) ≤ N * q ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (card coreArithmeticDef_770) hS, Nat.mul_le_mul_right q h_step_hyp_20602]
  have : 16 * 2 ^ 1 ≤ q ^ 5 := (Nat.pow_le_pow_left h2 5).trans' (by norm_num)
  have e : card (Σ j, ArtinGaloisNs2550 coreArithmeticDef_770 J M j) = card coreArithmeticDef_770 * card (coreArithmeticDef_1902 J M) := by
    simp [Fintype.card_sigma, Finset.mul_sum]
  simp only [e, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unit]
  rw [Nat.mul_add (card coreArithmeticDef_770), ← mul_assoc (card coreArithmeticDef_770), ← mul_assoc (card coreArithmeticDef_770)]
  nb

lemma core_arithmetic_prop_lem_3364 (hst : ∀ v i, CoreArithmeticNs2546 m (2 ^ m) (st v i)) (complex_analytic_eq_lem_858 : ∀ v c, CoreArithmeticNs2546 m (2 ^ m) (op v c))
    (matrix_eq_zero_lem_168 : J = m + 1) (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F))
    {artin_galois_exists_lem_598 : Option T → U → F} (hd : artin_galois_exists_lem_598 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M)
    (h3 : card coreArithmeticDef_770 * 2 ^ M ≤ N) (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (core_arithmetic_eq_lem_23628 : card (MatrixLinearNs1520 coreArithmeticDef_352 l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h_dvd_hyp_98 : 10 ^ 5 ≤ q)
    (h_eq_hyp_32 : 2 * N ≤ 2 ^ σ) (h_step_hyp_48100 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    CoreArithmeticNs2252 (N * q ^ 1020) fun κ (y : coreArithmeticDef_770 × (ArtinGaloisNs144 J M γ coreArithmeticDef_352 l (a + 1) ⊕ coreArithmeticDef_816 J M × U)) =>
      y.2.elim (coreArithmeticDef_742 e cd γ (st · · κ) (op · · κ) cl y.1)
        fun z => artin_galois_exists_lem_598 (coreArithmeticDef_1426 γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have h_ne_zero_hyp_1046 : q ≤ q ^ 10 := Nat.le_self_pow (by norm_num) q
  haveI : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have h_le_hyp_10318 : 2 ^ J = 2 * 2 ^ m := by rw [matrix_eq_zero_lem_168, pow_succ, mul_comm]
  have matrix_linear_iff_lem_194 : 2 ^ m < q := by have := Nat.le_mul_of_pos_right (2 ^ J) hγ; omega
  have hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    calc _ ≤ q * (q * q * q) := Nat.mul_le_mul (by omega)
          (by nlinarith [Nat.mul_le_mul matrix_linear_iff_lem_194.le matrix_linear_iff_lem_194.le, Nat.mul_le_mul_right (q * q) h_dvd_hyp_98])
      _ = q ^ 4 := by ring
      _ ≤ q ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_eq_hyp_3328 := core_arithmetic_prop_lem_1876 (q := q ^ 10) _ _ (core_arithmetic_eq_lem_4418 hst complex_analytic_eq_lem_858 hs) (core_arithmetic_eq_lem_7620 e cd hst complex_analytic_eq_lem_858 hs cl artin_galois_exists_lem_598)
    (ArtinGaloisNs2550 coreArithmeticDef_770 J M) hγ (by simp; omega) (fun j => by simpa using (Nat.mul_le_mul_left _
                              (Nat.pow_le_pow_right two_pos (Nat.sub_le M j))).trans h3)
    h4 (h5.trans h_ne_zero_hyp_1046) (by rw [Fintype.card_sum]; omega) (h7.trans h_ne_zero_hyp_1046) (h_dvd_hyp_98.trans h_ne_zero_hyp_1046) h_eq_hyp_32 h_step_hyp_48100
  let r : coreArithmeticDef_770 × (ArtinGaloisNs144 J M γ coreArithmeticDef_352 l (a + 1) ⊕ coreArithmeticDef_816 J M × U) →
      (Σ j, ArtinGaloisNs2550 coreArithmeticDef_770 J M j) × Bool × Fin (2 ^ J * γ + 1) × (MatrixLinearNs1520 coreArithmeticDef_352 l (a + 1) J ⊕ U) := fun y =>
    y.2.elim (fun t => (⟨t.1.1, y.1, t.1.2⟩, t.2.1, t.2.2.1, .inl t.2.2.2))
      fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)
  refine (CoreArithmeticNs2252.comp h_eq_hyp_3328 (CoreArithmeticNs2252.core_arithmetic_prop_lem_58 fun y => CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 (κ := Unit) (fun _ => r y) fun w => w ())).le
    (core_arithmetic_le_lem_5560 hγ h3 h5 core_arithmetic_eq_lem_23628) fun κ => funext fun ⟨j, y⟩ => ?_
  rcases y with ⟨⟨c, p⟩, b, s, t⟩ | ⟨⟨⟨c, p⟩, s⟩, u⟩ <;>
    simp only [r, coreArithmeticDef_742, coreArithmeticDef_1426, coreArithmeticDef_984, Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_lem_194 hγ _ true] <;>
    cases coreArithmeticDef_680 γ (IsCoreArithmeticEqPred1092 (st · · κ) (op · · κ)) (ArtinGaloisNs2550 coreArithmeticDef_770 J M) ⟨c, j, p⟩ with
    | none => first | rfl | simp [hd]
    | some v =>
      simp only [Option.elim_some, Option.bind_some]
      cases core_arithmetic_eq_lem_62 (IsCoreArithmeticEqPred1092 (st · · κ) (op · · κ) v _) (s : ℕ) <;> first | rfl | simp [hd]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
