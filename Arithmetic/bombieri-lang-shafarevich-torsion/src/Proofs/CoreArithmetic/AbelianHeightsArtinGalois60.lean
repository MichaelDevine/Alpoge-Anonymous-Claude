module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrixPart4

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

variable {g : ℕ}

private def artinGaloisDef_60 (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ}

private def matrixDef_290 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

private def matrixDef_572 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

private def matrixDef_6 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

private lemma core_arithmetic_mem_of_matrix_lem_54 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    matrixDef_290 S hS ∈ artinGaloisDef_60 g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S, hS, rfl⟩))

private lemma core_arithmetic_mem_of_matrix_lem_38 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    matrixDef_6 U V h ∈ artinGaloisDef_60 g := by
  refine Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, ?_⟩))
  simp [matrixDef_6, inv_eq_right_inv h]

private lemma core_arithmetic_mem_of_matrix_lem_46 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    matrixDef_572 S hS ∈ artinGaloisDef_60 g := by
  have matrix_eq_zero_lem_168 : SymplecticGroup.symJ (Fin g) ℤ ∈ artinGaloisDef_60 g :=
    Subgroup.subset_closure (Or.inl rfl)
  have hneg : (-S)ᵀ = -S := by rw [transpose_neg, hS]
  have key : matrixDef_572 S hS = SymplecticGroup.symJ (Fin g) ℤ *
      matrixDef_290 (-S) hneg * (SymplecticGroup.symJ (Fin g) ℤ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp [matrixDef_572, matrixDef_290, SymplecticGroup.coe_J, J, fromBlocks_multiply]
  rw [key]
  exact mul_mem (mul_mem matrix_eq_zero_lem_168 (core_arithmetic_mem_of_matrix_lem_54 _ _)) (inv_mem matrix_eq_zero_lem_168)

private lemma core_arithmetic_eq_of_matrix_lem_60 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (matrixDef_290 S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [matrixDef_290, fromBlocks_mulVec]

private lemma core_arithmetic_eq_of_matrix_lem_812 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (matrixDef_572 S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [matrixDef_572, fromBlocks_mulVec]

private lemma matrix_linear_eq_of_matrix_lem_932 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (matrixDef_6 U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [matrixDef_6, fromBlocks_mulVec]

private def CoreArithmeticNs3726 (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

private lemma CoreArithmeticNs3726.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : CoreArithmeticNs3726 F γ) (hδ : CoreArithmeticNs3726 F δ) : CoreArithmeticNs3726 F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

private lemma core_arithmetic_eq_lem_4190 (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma core_arithmetic_eq_lem_18784 (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma core_arithmetic_eq_lem_22092 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← core_arithmetic_eq_lem_4190, h] at h2
  rw [core_arithmetic_eq_lem_4190, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private lemma core_arithmetic_eq_lem_1218 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← core_arithmetic_eq_lem_18784, h] at h2
  rw [core_arithmetic_eq_lem_18784, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private def CoreArithmeticNs148 (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

private lemma CoreArithmeticNs148.core_arithmetic_prop_lem_30 {v : Fin g ⊕ Fin g → ℤ} (core_arithmetic_eq_lem_15176 : CoreArithmeticNs148 v)
    (γ : symplecticGroup (Fin g) ℤ) : CoreArithmeticNs148 (γ.1 *ᵥ v) := by
  intro d hd
  apply core_arithmetic_eq_lem_15176 d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

private def coreArithmeticDef_2338 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_290 (single i i k) (by simp)

private def coreArithmeticDef_2166 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_572 (single i i k) (by simp)

private def coreArithmeticDef_970 (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  matrixDef_6 (1 + single i j k) (1 - single i j k) (by
    have h0 : single i j k * single i j k = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

private lemma core_arithmetic_mem_lem_800 (i : Fin g) (k : ℤ) : coreArithmeticDef_2338 i k ∈ artinGaloisDef_60 g :=
  core_arithmetic_mem_of_matrix_lem_54 _ _

private lemma core_arithmetic_ne_lem_172 (i : Fin g) (k : ℤ) : coreArithmeticDef_2166 i k ∈ artinGaloisDef_60 g :=
  core_arithmetic_mem_of_matrix_lem_46 _ _

private lemma core_arithmetic_mem_lem_200 (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    coreArithmeticDef_970 i j k hij ∈ artinGaloisDef_60 g :=
  core_arithmetic_mem_of_matrix_lem_38 _ _ _

private lemma core_arithmetic_eq_lem_7350 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (coreArithmeticDef_2338 i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (k * c i)) c := by
  rw [coreArithmeticDef_2338, core_arithmetic_eq_of_matrix_lem_60]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma core_arithmetic_eq_lem_24958 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (coreArithmeticDef_2166 i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (k * a i) + c) := by
  rw [coreArithmeticDef_2166, core_arithmetic_eq_of_matrix_lem_812]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma core_arithmetic_eq_lem_21062 (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (coreArithmeticDef_970 i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (k * a j)) (c - Pi.single j (k * c i)) := by
  rw [coreArithmeticDef_970, matrix_linear_eq_of_matrix_lem_932]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

private lemma core_arithmetic_prop_lem_1250 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    CoreArithmeticNs3726 F (coreArithmeticDef_2338 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [core_arithmetic_eq_lem_7350] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

private lemma core_arithmetic_prop_lem_2738 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    CoreArithmeticNs3726 F (coreArithmeticDef_2166 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [core_arithmetic_eq_lem_24958] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

private lemma core_arithmetic_prop_lem_964 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : CoreArithmeticNs3726 F (coreArithmeticDef_970 i j k hij) := by
  intro l hl
  have artin_galois_eq_lem_4524 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [core_arithmetic_eq_lem_21062] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, artin_galois_eq_lem_4524, hjl]

private def mvpolyPolyIdealDef (a c : Fin g → ℤ) : ℕ :=
  ∑ x, ((a x).natAbs + 2 * (c x).natAbs)

private lemma core_arithmetic_lt_lem_206 {a c a' c' : Fin g → ℤ} (i : Fin g)
    (h : ∀ x, x ≠ i → a' x = a x ∧ c' x = c x)
    (hi : (a' i).natAbs + 2 * (c' i).natAbs < (a i).natAbs + 2 * (c i).natAbs) :
    mvpolyPolyIdealDef a' c' < mvpolyPolyIdealDef a c := by
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, Finset.mem_univ _, hi⟩
  by_cases hx : x = i
  · subst hx; exact hi.le
  · rw [(h x hx).1, (h x hx).2]

private lemma core_arithmetic_lt_lem_42 (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs ≤ x.natAbs) :
    ∃ k : ℤ, (x + k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma core_arithmetic_exists_lem_1252 (F : Finset (Fin g)) : CoreArithmeticNs3726 F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

private lemma core_arithmetic_eq_lem_18102 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (n : ℕ) :
    ∀ a c : Fin g → ℤ, mvpolyPolyIdealDef a c = n → (∀ j ∉ F, a j = 0 ∧ c j = 0) →
      CoreArithmeticNs148 (Sum.elim a c) → ∃ h : symplecticGroup (Fin g) ℤ, h ∈ artinGaloisDef_60 g ∧
        CoreArithmeticNs3726 F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a c hn hs hprim
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ artinGaloisDef_60 g →
      CoreArithmeticNs3726 F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' → mvpolyPolyIdealDef a' c' < mvpolyPolyIdealDef a c →
      (∀ j ∉ F, a' j = 0 ∧ c' j = 0) →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ artinGaloisDef_60 g ∧
          CoreArithmeticNs3726 F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
    intro m a' c' hm polynomial_rings_exists_lem_126 h_cont_hyp_126 hw hs'
    obtain ⟨h, hh, h_step_hyp_9692, h_step_hyp_33808⟩ := ih _ (hn ▸ hw) a' c' rfl hs' (h_cont_hyp_126 ▸ hprim.core_arithmetic_prop_lem_30 m)
    exact ⟨h * m, mul_mem hh hm, h_step_hyp_9692.mul polynomial_rings_exists_lem_126, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, h_cont_hyp_126, h_step_hyp_33808]⟩
  have polynomial_rings_eq_lem_6720 : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have supp : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (f + Pi.single i t : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hf j hj, this]
  have h_step_hyp_4122 : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (Pi.single i t + f : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    rw [add_comm]; exact supp i t f hi hf j hj
  by_cases hA : ∃ i, a i ≠ 0 ∧ c i ≠ 0
  · obtain ⟨i, hai, hci⟩ := hA
    have h_step_hyp_61480 := polynomial_rings_eq_lem_6720 i (Or.inl hai)
    rcases le_or_gt (c i).natAbs (a i).natAbs with hle | hlt
    · obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_42 (a i) (c i) hci hle
      exact step (coreArithmeticDef_2338 i k) _ _ (core_arithmetic_mem_lem_800 i k) (core_arithmetic_prop_lem_1250 h_step_hyp_61480 k)
        (core_arithmetic_eq_lem_7350 i k a c) (core_arithmetic_lt_lem_206 i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨supp i _ a h_step_hyp_61480 (fun j hj => (hs j hj).1) j hj, (hs j hj).2⟩)
    · obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_42 (c i) (a i) hai hlt.le
      exact step (coreArithmeticDef_2166 i k) _ _ (core_arithmetic_ne_lem_172 i k) (core_arithmetic_prop_lem_2738 h_step_hyp_61480 k)
        (core_arithmetic_eq_lem_24958 i k a c) (core_arithmetic_lt_lem_206 i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨(hs j hj).1, h_step_hyp_4122 i _ c h_step_hyp_61480 (fun j hj => (hs j hj).2) j hj⟩)
  push Not at hA
  by_cases hB : ∃ i, c i ≠ 0
  · obtain ⟨i, hci⟩ := hB
    have hai : a i = 0 := by
      by_contra h; exact hci (hA i h)
    have h_step_hyp_61480 := polynomial_rings_eq_lem_6720 i (Or.inr hci)
    refine step (coreArithmeticDef_2166 i (-1) * coreArithmeticDef_2338 i 1) (a + Pi.single i (c i))
      (Pi.single i (-(c i)) + c) (mul_mem (core_arithmetic_ne_lem_172 i _) (core_arithmetic_mem_lem_800 i _))
      ((core_arithmetic_prop_lem_2738 h_step_hyp_61480 _).mul (core_arithmetic_prop_lem_1250 h_step_hyp_61480 _)) ?_
      (core_arithmetic_lt_lem_206 i (fun x hx => by simp [hx]) (by simp [hai]; omega))
      (fun j hj => ⟨supp i _ a h_step_hyp_61480 (fun j hj => (hs j hj).1) j hj,
        h_step_hyp_4122 i _ c h_step_hyp_61480 (fun j hj => (hs j hj).2) j hj⟩)
    rw [MulMemClass.coe_mul, ← mulVec_mulVec, core_arithmetic_eq_lem_7350, core_arithmetic_eq_lem_24958]
    simp [hai]
  push Not at hB
  have hc : c = 0 := funext hB
  subst hc
  by_cases hC : ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0
  · have key : ∀ i j (hij : i ≠ j), a i ≠ 0 → a j ≠ 0 →
        (a j).natAbs ≤ (a i).natAbs →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ artinGaloisDef_60 g ∧ CoreArithmeticNs3726 F h ∧
          h.1 *ᵥ Sum.elim a 0 = Sum.elim (Pi.single p 1) 0 := by
      intro i j hij hai haj hle
      obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_42 (a i) (a j) haj hle
      have h_step_hyp_61480 := polynomial_rings_eq_lem_6720 i (Or.inl hai)
      have h_step_hyp_7800 := polynomial_rings_eq_lem_6720 j (Or.inl haj)
      refine step (coreArithmeticDef_970 i j k hij) (a + Pi.single i (k * a j)) 0
        (core_arithmetic_mem_lem_200 i j k hij) (core_arithmetic_prop_lem_964 h_step_hyp_61480 h_step_hyp_7800 k hij) ?_
        (core_arithmetic_lt_lem_206 i (fun x hx => by simp [hx]) (by simp; omega))
        (fun l hl => ⟨supp i _ a h_step_hyp_61480 (fun j hj => (hs j hj).1) l hl, rfl⟩)
      rw [core_arithmetic_eq_lem_21062]; simp
    obtain ⟨i, j, hij, hai, haj⟩ := hC
    rcases le_total (a j).natAbs (a i).natAbs with hle | hle
    · exact key i j hij hai haj hle
    · exact key j i hij.symm haj hai hle
  push Not at hC
  obtain ⟨q, hq⟩ : ∃ q, a q ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := hprim 2 (fun x => by cases x <;> simp [h])
    rw [Int.isUnit_iff] at h2
    omega
  have h_eq_hyp_6618 := polynomial_rings_eq_lem_6720 q (Or.inl hq)
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single q u := ⟨a q, funext fun x => by
    by_cases hx : x = q
    · subst hx; simp
    · simp [hx, hC q x (Ne.symm hx) hq]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = q <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · by_cases hqp : q = p
    · subst hqp
      exact ⟨1, one_mem _, core_arithmetic_exists_lem_1252 F, by rw [OneMemClass.coe_one, one_mulVec]⟩
    · refine ⟨coreArithmeticDef_970 q p (-1) hqp * coreArithmeticDef_970 p q 1 (Ne.symm hqp),
        mul_mem (core_arithmetic_mem_lem_200 _ _ _ _) (core_arithmetic_mem_lem_200 _ _ _ _),
        (core_arithmetic_prop_lem_964 h_eq_hyp_6618 hp _ _).mul (core_arithmetic_prop_lem_964 hp h_eq_hyp_6618 _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, core_arithmetic_eq_lem_21062, core_arithmetic_eq_lem_21062]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega
  · by_cases hqp : q = p
    · subst hqp
      refine ⟨coreArithmeticDef_2166 q 1 * coreArithmeticDef_2338 q (-2) * coreArithmeticDef_2166 q 1,
        mul_mem (mul_mem (core_arithmetic_ne_lem_172 _ _) (core_arithmetic_mem_lem_800 _ _)) (core_arithmetic_ne_lem_172 _ _),
        ((core_arithmetic_prop_lem_2738 hp _).mul (core_arithmetic_prop_lem_1250 hp _)).mul (core_arithmetic_prop_lem_2738 hp _), ?_⟩
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        core_arithmetic_eq_lem_24958, core_arithmetic_eq_lem_7350, core_arithmetic_eq_lem_24958]
      congr 1 <;> funext x <;> simp [Pi.single_apply] <;> split_ifs <;> omega
    · refine ⟨coreArithmeticDef_970 q p 1 hqp * coreArithmeticDef_970 p q (-1) (Ne.symm hqp),
        mul_mem (core_arithmetic_mem_lem_200 _ _ _ _) (core_arithmetic_mem_lem_200 _ _ _ _),
        (core_arithmetic_prop_lem_964 h_eq_hyp_6618 hp _ _).mul (core_arithmetic_prop_lem_964 hp h_eq_hyp_6618 _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, core_arithmetic_eq_lem_21062, core_arithmetic_eq_lem_21062]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega

private lemma core_arithmetic_mem_lem_574 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ artinGaloisDef_60 g ∧ CoreArithmeticNs3726 F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with h_step_hyp_43226
  have hS : Sᵀ = S := by
    rw [h_step_hyp_43226, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set d : Fin g → ℤ := c - e with h_step_hyp_16406
  have hd : d p = 0 := by simp [h_step_hyp_16406, he, hcp]
  have h_diff_on_diff_hyp_6 : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, h_diff_on_diff_hyp_6]; abel
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [h_step_hyp_43226, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨matrixDef_6 _ _ hUV * matrixDef_290 S hS,
    mul_mem (core_arithmetic_mem_of_matrix_lem_38 _ _ _) (core_arithmetic_mem_of_matrix_lem_54 _ _), ?_, ?_, ?_⟩
  · intro j hj
    have h_le_hyp_1098 : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [h_step_hyp_16406, he, (hs j hj).2, Ne.symm h_le_hyp_1098]
    have h_step_hyp_21240 : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [h_step_hyp_43226, he, h_le_hyp_1098, Ne.symm h_le_hyp_1098, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_60, matrix_linear_eq_of_matrix_lem_932]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_60, h_step_hyp_21240,
        matrix_linear_eq_of_matrix_lem_932]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm h_le_hyp_1098, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_60, matrix_linear_eq_of_matrix_lem_932]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_60, hSc, matrix_linear_eq_of_matrix_lem_932]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, h_step_hyp_16406, hcp, Pi.single_apply]

private lemma core_arithmetic_eq_lem_9112 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [core_arithmetic_eq_lem_4190, mulVec_single_one]; rfl

private lemma core_arithmetic_eq_lem_3970 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [core_arithmetic_eq_lem_18784, mulVec_single_one]; rfl

private lemma core_arithmetic_mem_lem_222 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : CoreArithmeticNs3726 F γ) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ artinGaloisDef_60 g ∧ CoreArithmeticNs3726 F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with core_arithmetic_eq_lem_15176
  have artin_galois_eq_lem_4258 : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_9112,
      core_arithmetic_eq_lem_22092 γ j (hγ j hj).1, core_arithmetic_eq_lem_1218 γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : CoreArithmeticNs148 (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, core_arithmetic_eq_lem_15176]
    refine CoreArithmeticNs148.core_arithmetic_prop_lem_30 (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := core_arithmetic_eq_lem_18102 F p hp _ _ _ rfl artin_galois_eq_lem_4258 hprim
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← core_arithmetic_eq_lem_15176, hv₁]
  have h_deriv_hyp_24 : CoreArithmeticNs3726 F δ := hF₁.mul hγ
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have h_step_hyp_14074 : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, core_arithmetic_eq_lem_3970,
      core_arithmetic_eq_lem_22092 δ j (h_deriv_hyp_24 j hj).1, core_arithmetic_eq_lem_1218 δ j (h_deriv_hyp_24 j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, core_arithmetic_eq_lem_3970, core_arithmetic_eq_lem_22092 δ p hδ₁]
    simp [J]
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := core_arithmetic_mem_lem_574 F p hp _ _ h_step_hyp_14074 hwp
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma core_arithmetic_mem_lem_58 (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, CoreArithmeticNs3726 F γ → γ ∈ artinGaloisDef_60 g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ
    have h_coeff_hyp_50 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [core_arithmetic_eq_lem_9112, core_arithmetic_eq_lem_4190] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [core_arithmetic_eq_lem_3970, core_arithmetic_eq_lem_18784] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [h_coeff_hyp_50]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ
    obtain ⟨h, hh, h_step_hyp_9692, h₁, h₂⟩ :=
      core_arithmetic_mem_lem_222 _ p (Finset.mem_insert_self p F) γ hγ
    have hF : CoreArithmeticNs3726 F (h * γ) := by
      intro j hj
      by_cases h_le_hyp_1098 : j = p
      · subst h_le_hyp_1098; exact ⟨h₁, h₂⟩
      · exact (h_step_hyp_9692.mul hγ) j (by simp [h_le_hyp_1098, hj])
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF)

theorem core_arithmetic_eq_lem_2676 : IsMatrixDetAbsExistsPred := by
  intro g
  rw [eq_top_iff]
  intro γ _
  exact core_arithmetic_mem_lem_58 Finset.univ γ fun j hj => absurd (Finset.mem_univ j) hj

end Arithmetic2.AbelianHeights
