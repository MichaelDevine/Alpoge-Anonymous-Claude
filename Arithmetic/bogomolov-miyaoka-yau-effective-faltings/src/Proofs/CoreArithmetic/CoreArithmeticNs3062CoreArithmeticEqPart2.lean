module

public import Proofs.CoreArithmetic.CoreArithmeticNs3062ArtinGaloisNs2550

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
variable {R X Λ C T coreArithmeticDef_770 U : Type} [Fintype X] [Fintype Λ] [Fintype C] [Fintype coreArithmeticDef_770] [Fintype U] {J M γ m N q σ : ℕ}
variable {st : X → Λ → (R → F) → Option (Option T)} {op : X → C → (R → F) → (Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}

lemma core_arithmetic_eq_lem_16806 (hst : ∀ v i, CoreArithmeticNs2546 m (2 ^ m) (st v i)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (i : Λ) (g : Option (Option T) → F) :
    CoreArithmeticNs2252 s fun κ (_ : Unit) => g (st v i κ) :=
  ((hst v i).IsCoreArithmeticExistsPred526 (hst v) (fun _ => none) fun u _ => g u).le hs fun _ => rfl

lemma core_arithmetic_eq_lem_2678 (hst : ∀ v i, CoreArithmeticNs2546 m (2 ^ m) (st v i)) (complex_analytic_eq_lem_858 : ∀ v c, CoreArithmeticNs2546 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (c : C)
    (sl : ((Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) → Option Λ) (g : ((Λ → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) → Option (Option (Option T)) → F) :
    CoreArithmeticNs2252 s fun κ (_ : Unit) => g (op v c κ) ((sl (op v c κ)).map (st v · κ)) :=
  ((complex_analytic_eq_lem_858 v c).IsCoreArithmeticExistsPred526 (hst v) sl g).le hs fun _ => rfl

lemma core_arithmetic_eq_lem_4418 (hst : ∀ v i, CoreArithmeticNs2546 m (2 ^ m) (st v i)) (complex_analytic_eq_lem_858 : ∀ v c, CoreArithmeticNs2546 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (v : X) (b : Bool) (j : C ⊕ Λ) :
    CoreArithmeticNs2252 s fun κ (_ : Unit) => propIndicator (IsCoreArithmeticEqPred1092 (st · · κ) (op · · κ) v b j) := by
  rcases b with _ | _ <;> rcases j with c | i
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun _ => none) fun u _ => propIndicator (u ≠ 1)
  · exact core_arithmetic_eq_lem_16806 hst hs v i fun u => propIndicator (u ≠ none)
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun _ => none) fun _ _ => propIndicator ((none : Option T) ≠ none)
  · exact core_arithmetic_eq_lem_16806 hst hs v i fun u => propIndicator (u.join ≠ none)

lemma core_arithmetic_eq_lem_7620 (hst : ∀ v i, CoreArithmeticNs2546 m (2 ^ m) (st v i)) (complex_analytic_eq_lem_858 : ∀ v c, CoreArithmeticNs2546 m (2 ^ m) (op v c)) {s : ℕ}
    (hs : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ s) (cl : Option Λ ↪ (Fin J → F))
    (artin_galois_exists_lem_598 : Option T → U → F) (v : X) (j : C ⊕ Λ) (k : MatrixLinearNs1520 coreArithmeticDef_352 l (a + 1) J ⊕ U) :
    CoreArithmeticNs2252 s fun κ (_ : Unit) => Sum.elim (coreArithmeticDef_1980 e cd (st v · κ) (op v · κ) cl j) (artin_galois_exists_lem_598 (integrable_norm_eq_of_cont_compact_lem (st v · κ) j)) k := by
  rcases j with c | i <;> rcases k with (k | k | k) | k
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun _ => none) fun u _ => coreArithmeticDef_2478 e cd u k
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun _ => none) fun u _ => coreArithmeticDef_880 e cd u k
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (injDef_26 e cd · k.1) fun u o => cl (if o = some none then none else injDef_26 e cd u k.1) k.2
  · exact core_arithmetic_eq_lem_2678 hst complex_analytic_eq_lem_858 hs v c (fun _ => none) fun _ _ => artin_galois_exists_lem_598 none k
  · exact core_arithmetic_eq_lem_16806 hst hs v i fun _ => 0
  · exact core_arithmetic_eq_lem_16806 hst hs v i fun _ => 0
  · exact core_arithmetic_eq_lem_16806 hst hs v i fun _ => cl (some i) k.2
  · exact core_arithmetic_eq_lem_16806 hst hs v i fun u => artin_galois_exists_lem_598 u.join k

lemma core_arithmetic_le_lem_5560 [Fact (2 ≤ q)] {S : Type} [Fintype S] (hγ : 1 ≤ γ) (h3 : card coreArithmeticDef_770 * 2 ^ M ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q)
    (core_arithmetic_eq_lem_23628 : card S + card U ≤ q) :
    card ((Σ j, ArtinGaloisNs2550 coreArithmeticDef_770 J M j) × Bool × Fin (2 ^ J * γ + 1) × (S ⊕ U)) + (N * (q ^ 10) ^ 100 +
      card (coreArithmeticDef_770 × ((coreArithmeticDef_1902 J M × Bool × Fin (2 ^ J * γ + 1) × S) ⊕ coreArithmeticDef_816 J M × U)) * (16 * 2 ^ card Unit)) ≤
      N * q ^ 1020 := by
  have h_eq_hyp_1668 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have c0 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
  have c1 : card coreArithmeticDef_770 * card (coreArithmeticDef_1902 J M) ≤ N * q ^ 1 := by
    rw [pow_one]
    refine le_trans ?_ (Nat.mul_le_mul h3 c0)
    rw [mul_assoc, mul_comm (2 ^ M), Fintype.card_sigma]
    exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun j _ => by simpa using core_arithmetic_eq_lem_192 (by omega)).trans
      (by simp))
  have c2 : card (coreArithmeticDef_816 J M) ≤ card (coreArithmeticDef_1902 J M) * q := by
    rw [Fintype.card_sigma]
    exact sum_le_card_nsmul _ _ _ fun p _ => by simpa using (core_arithmetic_eq_lem_192 (by omega)).trans (by omega : 2 ^ J ≤ q)
  have matrix_linear_eq_lem_12938 : card coreArithmeticDef_770 * card (coreArithmeticDef_816 J M) ≤ N * q ^ (1 + 1) :=
    (Nat.mul_le_mul_left _ c2).trans (mul_assoc _ _ q ▸ core_arithmetic_le_lem_2992 c1 (core_arithmetic_le_lem_4460 le_rfl))
  have combinatoricsGraphDef_634 : card (Σ j, ArtinGaloisNs2550 coreArithmeticDef_770 J M j) ≤ N * q ^ 1 := by
    simpa [mul_sum] using c1
  have combinatoricsGraphDef_290 := le_refl (N * q ^ (10 * 100))
  have polynomial_rings_prop_lem_1164 : 32 ≤ q ^ 5 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_left Fact.out 5
  have matrix_linear_prop_lem_1382 : 2 ≤ q := Fact.out
  simp only [Fintype.card_prod _ (_ ⊕ _), Fintype.card_prod (Sigma _), Fintype.card_prod Bool, mul_add (card coreArithmeticDef_770),
    Fintype.card_sum, Fintype.card_prod (Fin _) S, ← mul_assoc (card coreArithmeticDef_770), Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, ← pow_mul, show 16 * 2 ^ 1 = 32 from rfl]
  generalize 2 ^ J * γ + 1 = Z, card coreArithmeticDef_770 * card (coreArithmeticDef_1902 J M) = A, card coreArithmeticDef_770 * card (coreArithmeticDef_816 J M) = B,
    card (Σ j, ArtinGaloisNs2550 coreArithmeticDef_770 J M j) = D at *
  nb

lemma core_arithmetic_prop_lem_3364 (hst : ∀ v i, CoreArithmeticNs2546 m (2 ^ m) (st v i)) (complex_analytic_eq_lem_858 : ∀ v c, CoreArithmeticNs2546 m (2 ^ m) (op v c)) (matrix_eq_zero_lem_168 : J = m + 1)
    (hΛ : card Λ ≤ 2 ^ m) (hC : card C ≤ 2 ^ m) (cl : Option Λ ↪ (Fin J → F)) {artin_galois_exists_lem_598 : Option T → U → F}
    (hd : artin_galois_exists_lem_598 none = 0) (hγ : 1 ≤ γ) (hM : J ≤ M) (h3 : card coreArithmeticDef_770 * 2 ^ M ≤ N) (h4 : card X ≤ N)
    (h5 : 2 ^ J * γ + 1 ≤ q) (core_arithmetic_eq_lem_23628 : card (MatrixLinearNs1520 coreArithmeticDef_352 l (a + 1) J) + card U ≤ q) (h7 : σ ≤ q) (h_dvd_hyp_98 : 10 ^ 5 ≤ q)
    (h_eq_hyp_32 : 2 * N ≤ 2 ^ σ) (h_step_hyp_48100 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    CoreArithmeticNs2252 (N * q ^ 1020) fun κ (y : coreArithmeticDef_770 × (ArtinGaloisNs144 J M γ coreArithmeticDef_352 l (a + 1) ⊕ coreArithmeticDef_816 J M × U)) =>
      y.2.elim (coreArithmeticDef_742 e cd γ (st · · κ) (op · · κ) cl y.1) fun z => artin_galois_exists_lem_598 (coreArithmeticDef_1426 γ (st · · κ) (op · · κ) y.1 z.1) z.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have h_step_hyp_44194 : 2 ^ J = 2 ^ m * 2 := by rw [matrix_eq_zero_lem_168, pow_succ]
  have h_le_hyp_12198 : q ≤ q ^ 10 := Nat.le_self_pow (by omega) _
  have : Fact (2 ≤ q ^ 10) := ⟨by omega⟩
  have h_eq_hyp_1668 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have IsConvexMeasureExistsPred82 : (card Λ + 1) * (2 * (m + 2 ^ m) + 16 * (2 ^ m) ^ 2) ≤ q ^ 10 := by
    have := Nat.lt_two_pow_self (n := m)
    generalize 2 ^ m = Z at *
    exact le_trans (by pb) (core_arithmetic_le_lem_1202 (by omega))
  have h_eq_hyp_3328 := core_arithmetic_prop_lem_1876 (J := J) (γ := γ) (N := N) (q := q ^ 10) (σ := σ) (fun κ => IsCoreArithmeticEqPred1092 (st · · κ) (op · · κ))
    (fun κ v j => Sum.elim (coreArithmeticDef_1980 e cd (st v · κ) (op v · κ) cl j) (artin_galois_exists_lem_598 (integrable_norm_eq_of_cont_compact_lem (st v · κ) j)))
    (core_arithmetic_eq_lem_4418 hst complex_analytic_eq_lem_858 IsConvexMeasureExistsPred82) (core_arithmetic_eq_lem_7620 e cd hst complex_analytic_eq_lem_858 IsConvexMeasureExistsPred82 cl artin_galois_exists_lem_598) (ArtinGaloisNs2550 coreArithmeticDef_770 J M) hγ (by simp; omega)
    (fun j => (Nat.le_mul_of_pos_right _ (by positivity)).trans ((card_sum_le_lem_36 hM j).trans_le h3)) h4
    (by omega) (by rw [Fintype.card_sum]; omega) (by omega) (by omega) h_eq_hyp_32 h_step_hyp_48100
  refine (h_eq_hyp_3328.comp (CoreArithmeticNs2252.core_arithmetic_prop_lem_58 fun y => CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 (fun _ : Unit => y.2.elim
    (fun z => (⟨z.1.1, y.1, z.1.2⟩, z.2.1, z.2.2.1, .inl z.2.2.2))
    fun z => (⟨z.1.1.1, y.1, z.1.1.2⟩, true, Fin.ofNat _ z.1.2, .inr z.2)) fun x => x ())).le
    (core_arithmetic_le_lem_5560 hγ h3 h5 core_arithmetic_eq_lem_23628) fun κ => ?_
  ext ⟨j, z | ⟨z, k⟩⟩
  · simp only [coreArithmeticDef_742, coreArithmeticDef_984, Sum.elim_inl]
    cases coreArithmeticDef_680 γ (IsCoreArithmeticEqPred1092 (st · · κ) (op · · κ)) (ArtinGaloisNs2550 coreArithmeticDef_770 J M) _
    · rfl
    · simp only [Option.elim_some]
      cases core_arithmetic_eq_lem_62 (J := C ⊕ Λ) _ _ <;> rfl
  · simp only [coreArithmeticDef_1426, coreArithmeticDef_984, Sum.elim_inr, core_arithmetic_eq_lem_194 hγ _ true]
    cases coreArithmeticDef_680 γ (IsCoreArithmeticEqPred1092 (st · · κ) (op · · κ)) (ArtinGaloisNs2550 coreArithmeticDef_770 J M) _
    · exact congrFun hd k
    · simp only [Option.elim_some, Option.bind_some]
      cases core_arithmetic_eq_lem_62 (J := C ⊕ Λ) _ _
      · exact congrFun hd k
      · rfl

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3062
