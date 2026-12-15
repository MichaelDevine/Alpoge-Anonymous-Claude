module

public import Proofs.CoreArithmetic.PlaquetteModelsElimPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace CoreArithmeticNs1194
variable {𝓛 : CoreArithmeticNs1872} {x c s α sc h_step_hyp_12976 : ℕ}

def IsArtinGaloisLtPred2 (γ : 𝓛.MatrixLinearNs556) (g : BitHypercube 𝓛.T) (k : Fin 𝓛.k₀) : F := γ g (.inl k)

def term (P : CoreArithmeticNs204 𝓛 x) (MatrixLinearNs2108 : Fin (𝓛.H + 1) → (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 ⊕ Bool × 𝓛.MatrixLinearNs1762 → F) → ConvexMeasureNs1494)
    (w : BitHypercube 𝓛.T → IsNormExistsPred56 𝓛 → F) (γ : 𝓛.MatrixLinearNs556) (u : BitHypercube 𝓛.T → coreArithmeticDef_2402 𝓛 → F) : ConvexMeasureNs1494 :=
  propIndicator (P.good (IsArtinGaloisLtPred2 γ)) * ((P.sum_exists_of_abs_lem (IsArtinGaloisLtPred2 γ)).IsCoreArithmeticEqZeroPred50 γ (coreArithmeticDef_536 w) * (P.sum_exists_of_abs_lem (IsArtinGaloisLtPred2 γ)).IsCoreArithmeticEqPred1894 0 γ (coreArithmeticDef_2720 0 w) (artin_galois_exists_lem_240 u 0)) *
    (P.sum_exists_of_abs_lem (IsArtinGaloisLtPred2 γ)).IsCoreArithmeticEqPred1894 1 γ (coreArithmeticDef_2720 1 w) (artin_galois_exists_lem_240 u (.last _)) *
    ∏ c, MatrixLinearNs2108 c fun g i => IsAbsPropPred6 (P.sum_exists_of_abs_lem (IsArtinGaloisLtPred2 γ)) w γ u g (coreArithmeticDef_2876 c i)

def coreArithmeticDef_1898 (𝓛 : CoreArithmeticNs1872) : (BitHypercube 𝓛.T → coreArithmeticDef_2402 𝓛 → F) ≃ (Fin (𝓛.H + 1 + 1) → 𝓛.MatrixLinearNs1282) where
  toFun := artin_galois_exists_lem_240
  invFun sg g k := sg k.1 g k.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma zmod_eq_lem_400 (P : CoreArithmeticNs204 𝓛 x) (MatrixLinearNs2108 : Fin (𝓛.H + 1) → (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 ⊕ Bool × 𝓛.MatrixLinearNs1762 → F) → ConvexMeasureNs1494)
    (w : BitHypercube 𝓛.T → IsNormExistsPred56 𝓛 → F) :
    ∑ b : BitHypercube 𝓛.T → ArtinGaloisNs1534 𝓛 ⊕ coreArithmeticDef_2402 𝓛 → F, term P MatrixLinearNs2108 w (fun g k => b g (.inl k)) (fun g k => b g (.inr k)) =
      P.sum_eq_lem_32 (coreArithmeticDef_536 w) (fun c z a b => MatrixLinearNs2108 c (core_arithmetic_eq_lem_224 z a b)) (coreArithmeticDef_2720 0 w) (coreArithmeticDef_2720 1 w) := by
  rw [@tensor_liouville_eq_of_sum_lem Val.witt_subspace_exists_lem_2]
  refine sum_congr rfl fun γ _ => Fintype.sum_equiv (coreArithmeticDef_1898 𝓛) _ _ fun u => ?_
  simp only [term, core_arithmetic_eq_lem_21278]
  rfl

def IsCoreArithmeticIffPred78 (𝓛 : CoreArithmeticNs1872) (x sc h_step_hyp_12976 : ℕ) : Prop :=
  @CoreArithmeticNs1730 Val.witt_subspace_exists_lem_2 _ _ _ sc h_step_hyp_12976 fun (P : CoreArithmeticNs204 𝓛 x) (y : BitHypercube 𝓛.T → Fin 𝓛.k₀ ⊕ MatrixLinearNs356 𝓛 → F) =>
    propIndicator (P.good (fun g k => y g (.inl k)) ∧ (fun g k => y g (.inr k)) = core_arithmetic_prop_lem_58 (P.sum_exists_of_abs_lem fun g k => y g (.inl k)))

lemma core_arithmetic_iff_lem_530 {p : WittSubspaceNs422 𝓛} {y : BitHypercube 𝓛.T → MatrixLinearNs356 𝓛 → F} : y = core_arithmetic_prop_lem_58 p ↔ ∀ g,
    (∀ c k, y g (.inl (c, k)) = p.matrix_linear_prop_of_val_lem_8 c g k) ∧ (∀ q t, y g (.inr (.inl (q, t))) = p.sum_eq_lem_20 (g, q) t) ∧
    ∀ r, y g (.inr (.inr r)) = propIndicator (p.IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) ≠ none) := by
  refine ⟨fun h g => by subst h; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  funext g i
  rcases i with k | k | r
  exacts [(h g).1 _ _, (h g).2.1 _ _, (h g).2.2 r]

lemma core_arithmetic_eq_lem_6808 (V : Val) : Val.witt_subspace_exists_lem_2.Le V := fun t => Empty.elim t

variable [V : Val] {MatrixLinearNs2108 : Fin (𝓛.H + 1) → (BitHypercube 𝓛.T → 𝓛.ConvexMeasureNs1758 ⊕ Bool × 𝓛.MatrixLinearNs1762 → F) → ConvexMeasureNs1494}

lemma core_arithmetic_eq_lem_23964 (hc : IsCoreArithmeticIffPred78 𝓛 x sc h_step_hyp_12976) (hn : 𝓛.AbsStruct58 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, IsTensorLiouvilleEqPred28 s α (MatrixLinearNs2108 c)) :
    CoreArithmeticNs1730 (card (MatrixLinearNs356 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860) + 2 * (c * card 𝓛.coreArithmeticDef_1170 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s))) (h_step_hyp_12976 + (𝓛.H + 1) * α)
      fun (P : CoreArithmeticNs204 𝓛 x) (y : BitHypercube 𝓛.T → IsNormExistsPred56 𝓛 ⊕ ArtinGaloisNs1534 𝓛 ⊕ coreArithmeticDef_2402 𝓛 → F) => term P MatrixLinearNs2108 (fun g k => y g (.inl k))
        (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
  obtain ⟨h_step_hyp_55516, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_eq_lem_2142 (𝓛 := 𝓛)
  obtain ⟨h_step_hyp_7204, l1, sqrtNormIntegralDef⟩ := core_arithmetic_eq_lem_22500 hn hb 0 0
  obtain ⟨h_eq_hyp_460, r1, r2⟩ := core_arithmetic_eq_lem_22500 hn hb 1 (.last _)
  have matrix_linear_prop_of_val_lem_8 := (CoreArithmeticNs1730.lift' (core_arithmetic_eq_lem_6808 V) hc).core_arithmetic_eq_lem_22754
    (κ := MatrixLinearNs2262 𝓛) (Sum.elim (fun k => .inl (.inr (.inl (.inl k)))) .inr)
  have cells := CoreArithmeticNs1730.sum_prod_mem_of_mvpoly_poly_lem fun c => ((hB c).lin_indep_exists_lem fun _ : CoreArithmeticNs204 𝓛 x => ()).core_arithmetic_eq_lem_22754 (coreArithmeticDef_2876 c)
  have core_arithmetic_eq_lem_23790 := matrix_linear_prop_of_val_lem_8.mul ((CoreArithmeticNs1730.convexMeasureDef_16 (matrixMatrixDef_14.mul (matrixMatrixDef_14.mul mvpoly_poly_eq_lem_1986 l1) r1)).mul cells)
  refine (CoreArithmeticNs1730.elim core_arithmetic_eq_lem_23790 (fun P y => core_arithmetic_prop_lem_58 (P.sum_exists_of_abs_lem fun g k => y g (.inr (.inl (.inl k))))) fun P y b => ?_).mono
    (by simp only [Fintype.card_fin]; omega) (by simp) fun _ _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hg : P.good (fun g k => y g (.inr (.inl (.inl k)))) ∧ b = core_arithmetic_prop_lem_58 (P.sum_exists_of_abs_lem fun g k => y g (.inr (.inl (.inl k))))
  · obtain ⟨hg, rfl⟩ := hg
    have e : (fun g => Sum.elim (y g) (core_arithmetic_prop_lem_58 (P.sum_exists_of_abs_lem fun g k => y g (.inr (.inl (.inl k)))) g)) =
        IsAbsPropPred6 (P.sum_exists_of_abs_lem (IsArtinGaloisLtPred2 fun g k => y g (.inr (.inl k)))) (fun g k => y g (.inl k))
          (fun g k => y g (.inr (.inl k))) fun g k => y g (.inr (.inr k)) := by
      funext g i
      rcases i with (i | i | i) | i <;> rfl
    have hg' : P.good (IsArtinGaloisLtPred2 fun g k => y g (.inr (.inl k))) := hg
    rw [core_arithmetic_eq_zero_lem_194 ⟨hg, rfl⟩, core_arithmetic_eq_zero_lem_194 rfl, term, core_arithmetic_eq_zero_lem_194 hg', e, polynomial_rings_eq_lem_4406, sqrtNormIntegralDef _ (P.ok _ hg'), r2 _ (P.ok _ hg')]
    simp only [congrFun e, one_mul]
  · rw [core_arithmetic_eq_zero_lem_742 hg, zero_mul]
    by_cases h : b = core_arithmetic_prop_lem_58 (P.sum_exists_of_abs_lem fun g k => y g (.inr (.inl (.inl k))))
    · have hg' : ¬ P.good (IsArtinGaloisLtPred2 fun g k => y g (.inr (.inl k))) := fun h' => hg ⟨h', h⟩
      rw [term, core_arithmetic_eq_zero_lem_742 hg']
      simp only [zero_mul, mul_zero]
    · rw [core_arithmetic_eq_zero_lem_742 h, zero_mul]

lemma core_arithmetic_eq_lem_6950 (𝓛 : CoreArithmeticNs1872) : IsTensorLiouvilleEqPred28 (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.coreArithmeticDef_1170 + 𝓛.matrix_linear_prop_lem_860)) 𝓛.T
    fun y : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 ⊕ IsNormExistsPred56 𝓛 → F =>
      propIndicator ((fun g k => y g (.inr k)) = fun g (k : IsNormExistsPred56 𝓛) => 𝓛.coreArithmeticDef_1086 (fun g i => y g (.inl i)) (g, k.1) k.2) := by
  refine ((CoreArithmeticNs1730.lift' (core_arithmetic_eq_lem_6808 V) (core_arithmetic_eq_lem_21194 𝓛.ε (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.matrix_linear_prop_lem_860) fun _ => True)).core_arithmetic_eq_lem_22754
    (Sum.map id fun k => (k.1, k.2.1))).mono (by simp) le_rfl fun _ y => core_arithmetic_eq_lem_7614 ⟨fun h => ?_, fun h g a q j => ?_⟩
  · funext g k
    simpa [CoreArithmeticNs1872.coreArithmeticDef_1086] using h (𝓛.ε.symm g).1 (𝓛.ε.symm g).2 k.1 ⟨k.2, trivial⟩
  · simpa [CoreArithmeticNs1872.coreArithmeticDef_1086] using congrFun₂ h (𝓛.ε (g, a)) (q, j.1)

lemma core_arithmetic_eq_lem_23490 (hc : IsCoreArithmeticIffPred78 𝓛 x sc h_step_hyp_12976) (hn : 𝓛.AbsStruct58 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (hB : ∀ c, IsTensorLiouvilleEqPred28 s α (MatrixLinearNs2108 c)) :
    CoreArithmeticNs1730 (card (IsNormExistsPred56 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.coreArithmeticDef_1170 + 𝓛.matrix_linear_prop_lem_860) + (card (ArtinGaloisNs1534 𝓛 ⊕ coreArithmeticDef_2402 𝓛) +
             (card (MatrixLinearNs356 𝓛) + (sc + (2 ^ (𝓛.l + 1) * (𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860) + 2 * (c * card 𝓛.coreArithmeticDef_1170 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) +
             (𝓛.H + 1) * s)))))) (𝓛.T + (h_step_hyp_12976 + (𝓛.H + 1) * α)) fun (P : CoreArithmeticNs204 𝓛 x) (y : BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) =>
      P.sum_eq_lem_32 (fun a => 𝓛.coreArithmeticDef_1086 y (a.1, .inr a.2)) (fun c z a b => MatrixLinearNs2108 c (core_arithmetic_eq_lem_224 z a b)) (𝓛.det_eq_lem_278 0 y) (𝓛.det_eq_lem_278 1 y) := by
  have IsCombinatoricsGraphIffPred16 : CoreArithmeticNs1730 _ _ fun (P : CoreArithmeticNs204 𝓛 x) (w : BitHypercube 𝓛.T → IsNormExistsPred56 𝓛 → F) =>
      P.sum_eq_lem_32 (coreArithmeticDef_536 w) (fun c z a b => MatrixLinearNs2108 c (core_arithmetic_eq_lem_224 z a b)) (coreArithmeticDef_2720 0 w) (coreArithmeticDef_2720 1 w) :=
    (core_arithmetic_eq_lem_23964 hc hn hb hB).core_arithmetic_prop_lem_8.mono le_rfl le_rfl fun P w => zmod_eq_lem_400 P MatrixLinearNs2108 w
  refine CoreArithmeticNs1730.elim (((core_arithmetic_eq_lem_6950 𝓛).lin_indep_exists_lem fun _ => ()).mul (IsCombinatoricsGraphIffPred16.core_arithmetic_eq_lem_22754 (κ := 𝓛.CoreArithmeticNs226 ⊕ IsNormExistsPred56 𝓛) .inr))
    (fun _ y g k => 𝓛.coreArithmeticDef_1086 y (g, k.1) k.2) fun P y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h : w = fun g k => 𝓛.coreArithmeticDef_1086 y (g, k.1) k.2
  · subst h; rfl
  · rw [core_arithmetic_eq_zero_lem_742 h, zero_mul, zero_mul]

omit V in
lemma core_arithmetic_le_lem_5560 {k₀ A W b c T x : ℕ} (h5 : 10 ^ 8 ≤ T) (core_arithmetic_eq_lem_23628 : b ≤ T) {A' : ℕ} (hA : A ≤ A')
    (h7 : (k₀ + A' + (c + 1) * (W + 1)) * T ^ 5 ≤ x) : k₀ + A + W * b + 2 * (c * W * (T + 1) ^ 4) ≤ 10 * x * T ^ 4 := by
  have hT : 1 ≤ T := by omega
  have matrix_linear_lt_lem_352 : (T + 1) ^ 4 ≤ T ^ 5 := calc
    (T + 1) ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * T ^ 4 := by ring
    _ ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 5 := by ring
  have matrix_linear_eq_lem_12402 : T ≤ T ^ 5 := Nat.le_self_pow (by omega) T
  have a1 : k₀ + A ≤ x := calc
    k₀ + A ≤ (k₀ + A' + (c + 1) * (W + 1)) * 1 := by omega
    _ ≤ _ := (Nat.mul_le_mul_left _ (hT.trans matrix_linear_eq_lem_12402)).trans h7
  have a2 : W * b ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (core_arithmetic_eq_lem_23628.trans matrix_linear_eq_lem_12402)).trans h7
  have a3 : c * W * (T + 1) ^ 4 ≤ x := (Nat.mul_le_mul (by nlinarith) matrix_linear_lt_lem_352).trans h7
  have polynomial_rings_le_lem_1128 : 10 * x * 1 ≤ 10 * x * T ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hT)
  omega

omit V in
lemma core_arithmetic_le_lem_2830 (W matrix_linear_prop_lem_860 CombinatoricsGraphNs470 ArtinGaloisNs2632 H l c : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (W + matrix_linear_prop_lem_860) * (L * 2) + 1000 * (l + 2) * (L * 2) * (W + matrix_linear_prop_lem_860) + (CombinatoricsGraphNs470 + (ArtinGaloisNs2632 + matrix_linear_prop_lem_860)) * (L * 2) + (H + 1 + 1) * (W * L) + ArtinGaloisNs2632 +
      L * 2 * (ArtinGaloisNs2632 + matrix_linear_prop_lem_860) + 2 * (c * W * L) ≤ 10 ^ 4 * L * ((c + l + H + 2) * W + (l + 2) * (CombinatoricsGraphNs470 + (ArtinGaloisNs2632 + matrix_linear_prop_lem_860))) := by
  have := Nat.mul_le_mul_left ArtinGaloisNs2632 hL
  nlinarith [Nat.zero_le (W * L), Nat.zero_le (matrix_linear_prop_lem_860 * L), Nat.zero_le (CombinatoricsGraphNs470 * L), Nat.zero_le (ArtinGaloisNs2632 * L),
    Nat.zero_le (l * W * L), Nat.zero_le (l * matrix_linear_prop_lem_860 * L), Nat.zero_le (l * CombinatoricsGraphNs470 * L), Nat.zero_le (l * ArtinGaloisNs2632 * L),
    Nat.zero_le (H * W * L), Nat.zero_le (c * W * L)]

omit V in
lemma matrix_linear_le_lem_2 (h5 : 10 ^ 8 ≤ 𝓛.T) (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CoreArithmeticNs966 + 1) + (c + 1) * (card 𝓛.coreArithmeticDef_1170 + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (IsNormExistsPred56 𝓛) + (1000 * (𝓛.l + 2) * 2 ^ (𝓛.l + 1) * (card 𝓛.coreArithmeticDef_1170 + 𝓛.matrix_linear_prop_lem_860) + (card (ArtinGaloisNs1534 𝓛 ⊕ coreArithmeticDef_2402 𝓛) +
        (card (MatrixLinearNs356 𝓛) + (10 * x * 𝓛.T ^ 4 + (2 ^ (𝓛.l + 1) * (𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860) +
        2 * (c * card 𝓛.coreArithmeticDef_1170 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) + (𝓛.H + 1) * s))))) ≤
      20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
        10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.coreArithmeticDef_1170 + (𝓛.l + 2) * card 𝓛.coreArithmeticDef_2472) := by
  have h1 := core_arithmetic_le_lem_5560 (A := (𝓛.H + 1) * card 𝓛.CoreArithmeticNs966) h5 core_arithmetic_eq_lem_23628 (Nat.mul_le_mul_left _ (Nat.le_succ _)) h7
  have h2 := core_arithmetic_le_lem_2830 (card 𝓛.coreArithmeticDef_1170) 𝓛.matrix_linear_prop_lem_860 𝓛.CombinatoricsGraphNs470 𝓛.ArtinGaloisNs2632 𝓛.H 𝓛.l c (Nat.one_le_two_pow (n := 𝓛.l))
  have c1 : card (IsNormExistsPred56 𝓛) = (card 𝓛.coreArithmeticDef_1170 + 𝓛.matrix_linear_prop_lem_860) * (2 ^ 𝓛.l * 2) := by simp [pow_succ]
  have c2 : card (ArtinGaloisNs1534 𝓛 ⊕ coreArithmeticDef_2402 𝓛) = 𝓛.k₀ + (𝓛.CombinatoricsGraphNs470 + (𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860)) * (2 ^ 𝓛.l * 2) +
      (𝓛.H + 1 + 1) * (card 𝓛.coreArithmeticDef_1170 * 2 ^ 𝓛.l) := by simp [pow_succ]
  have matrix_linear_eq_lem_12938 : card (MatrixLinearNs356 𝓛) = (𝓛.H + 1) * card 𝓛.CoreArithmeticNs966 + (card 𝓛.coreArithmeticDef_1170 * 𝓛.b + 𝓛.ArtinGaloisNs2632) := by simp
  have combinatoricsGraphDef_634 : card 𝓛.coreArithmeticDef_2472 = 𝓛.CombinatoricsGraphNs470 + (𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860) := by simp
  have e : 20 * x * 𝓛.T ^ 4 = 10 * x * 𝓛.T ^ 4 + 10 * x * 𝓛.T ^ 4 := by ring
  rw [c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, e, pow_succ 2 𝓛.l, mul_add (c * card 𝓛.coreArithmeticDef_1170)]
  omega

omit V in
lemma core_arithmetic_le_lem_4812 {A W T : ℕ} (h5 : 10 ^ 8 ≤ T) (h7 : (A + (c + 1) * (W + 1)) * T ^ 5 ≤ x) :
    T + (2 * x * T ^ 2 + α) ≤ 3 * x * T ^ 2 + α := by
  have a1 : 1 * T ≤ x := (Nat.mul_le_mul (by nlinarith [Nat.zero_le (c * W)]) (Nat.le_self_pow (by omega) T)).trans h7
  have a2 : x * 1 ≤ x * T ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
  nlinarith

end CoreArithmeticNs1194

end
end PlacedTensorLiouville.PlaquetteModels
