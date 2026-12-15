module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetZmod
public import Proofs.CoreArithmetic.CoreArithmeticNs1932CoreArithmeticIff

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix CoreArithmeticNs1932

variable {g : ℕ}

private def MatrixLinearNs106 (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  (∀ j ∉ F, a j = 0 ∧ c j = 0) ∧ CoreArithmeticNs148 (Sum.elim a c) ∧ a p % 2 = 1 ∧
    (∀ i, i ≠ p → a i % 2 = 0) ∧ ∀ i, c i % 2 = 0

private lemma MatrixLinearNs106.core_arithmetic_prop_lem_30 {F : Finset (Fin g)} {p : Fin g} {a c a' c' : Fin g → ℤ}
    (h : MatrixLinearNs106 F p a c) {m : symplecticGroup (Fin g) ℤ} (hm : m ∈ absDef_586 g)
    (polynomial_rings_exists_lem_126 : CoreArithmeticNs3726 F m) (core_arithmetic_eq_lem_15176 : m.1 *ᵥ Sum.elim a c = Sum.elim a' c') :
    MatrixLinearNs106 F p a' c' := by
  obtain ⟨hs, hprim, h1, h2, h3⟩ := h
  have hd : ∀ x, (2 : ℤ) ∣ Sum.elim a' c' x - Sum.elim a c x := fun x => by
    rw [← core_arithmetic_eq_lem_15176]; exact core_arithmetic_dvd_of_matrix_lem (core_arithmetic_prop_lem_1852 hm) _ x
  refine ⟨fun j hj => ?_, by rw [← core_arithmetic_eq_lem_15176]; exact hprim.core_arithmetic_prop_lem_30 m, ?_, fun i hi => ?_, fun i => ?_⟩
  · have e := polynomial_rings_exists_lem_126.core_arithmetic_eq_lem_48 (Sum.elim a c) hj
    rw [core_arithmetic_eq_lem_15176] at e
    simp only [Sum.elim_inl, Sum.elim_inr] at e
    exact ⟨e.1.trans (hs j hj).1, e.2.trans (hs j hj).2⟩
  · have e := hd (Sum.inl p)
    simp only [Sum.elim_inl] at e
    omega
  · have e := hd (Sum.inl i)
    simp only [Sum.elim_inl] at e
    have := h2 i hi
    omega
  · have e := hd (Sum.inr i)
    simp only [Sum.elim_inr] at e
    have := h3 i
    omega

private def CombinatoricsGraphValuesNs (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  ∃ h : symplecticGroup (Fin g) ℤ, h ∈ absDef_586 g ∧ CoreArithmeticNs3726 F h ∧
    h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0

private def wittSubspaceDef_404 (p : Fin g) (f : Fin g → ℤ) : ℕ :=
  ∑ i ∈ Finset.univ.erase p, (f i).natAbs

private lemma core_arithmetic_eq_lem_21284 {p : Fin g} {f f' : Fin g → ℤ} (h : ∀ i, i ≠ p → f' i = f i) :
    wittSubspaceDef_404 p f' = wittSubspaceDef_404 p f :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]

private lemma core_arithmetic_lt_lem_656 {p i : Fin g} {f f' : Fin g → ℤ} (hip : i ≠ p)
    (h : ∀ x, x ≠ i → x ≠ p → f' x = f x) (hi : (f' i).natAbs < (f i).natAbs) :
    wittSubspaceDef_404 p f' < wittSubspaceDef_404 p f := by
  refine Finset.sum_lt_sum (fun x hx => ?_) ⟨i, Finset.mem_erase.2 ⟨hip, Finset.mem_univ _⟩, hi⟩
  by_cases hxi : x = i
  · subst hxi; exact hi.le
  · rw [h x hxi (Finset.ne_of_mem_erase hx)]

private lemma core_arithmetic_lt_lem_834 (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs < x.natAbs) :
    ∃ k : ℤ, (x + 2 * k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma core_arithmetic_eq_lem_18102 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) :
    ∀ n₁ n₂ n₃ n₄ : ℕ, ∀ a c : Fin g → ℤ, (a p).natAbs = n₁ → wittSubspaceDef_404 p c = n₂ →
      (c p).natAbs = n₃ → wittSubspaceDef_404 p a = n₄ → MatrixLinearNs106 F p a c → CombinatoricsGraphValuesNs F p a c := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | _ n₁ ih₁ =>
  intro n₂
  induction n₂ using Nat.strong_induction_on with
  | _ n₂ ih₂ =>
  intro n₃
  induction n₃ using Nat.strong_induction_on with
  | _ n₃ h_step_hyp_50012 =>
  intro n₄
  induction n₄ using Nat.strong_induction_on with
  | _ n₄ h_step_hyp_54566 =>
  intro a c hn₁ hn₂ hn₃ hn₄ hA
  subst hn₁ hn₂ hn₃ hn₄
  obtain ⟨hs, hprim, hp1, hpa, hpc⟩ := hA
  have polynomial_rings_eq_lem_6720 : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ absDef_586 g →
      CoreArithmeticNs3726 F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' →
      (MatrixLinearNs106 F p a' c' → CombinatoricsGraphValuesNs F p a' c') → CombinatoricsGraphValuesNs F p a c := by
    intro m a' c' hm polynomial_rings_exists_lem_126 h_cont_hyp_126 hr
    obtain ⟨h, hh, h_step_hyp_9692, h_step_hyp_33808⟩ := hr (MatrixLinearNs106.core_arithmetic_prop_lem_30 ⟨hs, hprim, hp1, hpa, hpc⟩ hm polynomial_rings_exists_lem_126 h_cont_hyp_126)
    exact ⟨h * m, mul_mem hh hm, h_step_hyp_9692.mul polynomial_rings_exists_lem_126, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, h_cont_hyp_126, h_step_hyp_33808]⟩
  have hap : a p ≠ 0 := by omega
  by_cases hcp : c p = 0
  swap
  · have coeff_ne_zero_of_val_lem : (c p).natAbs ≠ (a p).natAbs := by have := hpc p; omega
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hgt
    · obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_834                       (a p) (c p) hcp hlt
      have hlt' : ((a + Pi.single p (2 * k * c p)     : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ _ _ (core_arithmetic_mem_lem_800 p k) (core_arithmetic_prop_lem_1250         hp k) (core_arithmetic_eq_lem_7350 p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl    rfl h'
    · obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_834                       (c p) (a p) hap hgt
      have hlt' : ((Pi.single p (2 * k * a p) + c     : Fin g → ℤ) p).natAbs < (c p).natAbs := by
        simpa [add_comm] using hk
      exact step _ _ _ (core_arithmetic_ne_lem_172 p k) (core_arithmetic_prop_lem_2738         hp k)
        (core_arithmetic_eq_lem_24958 p k a c)
        fun h' => h_step_hyp_50012 _ hlt' _ _ _ rfl (core_arithmetic_eq_lem_21284   fun i hi => by simp [hi]) rfl rfl h'
  by_cases hC : ∃ i, i ≠ p ∧ c i ≠ 0
  · obtain ⟨i, hip, hci⟩ := hC
    have h_step_hyp_61480 := polynomial_rings_eq_lem_6720 i (Or.inr hci)
    have coeff_ne_zero_of_val_lem : (c i).natAbs ≠ (a p).natAbs := by have := hpc i; omega
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hgt
    · obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_834 (a p) (c i) hci hlt
      have hlt' :
          ((a + Pi.single i (2 * k * c p) + Pi.single p (2 * k * c i) : Fin g → ℤ) p).natAbs <
            (a p).natAbs := by simpa [hcp, hip] using hk
      exact step _ _ _ (core_arithmetic_mem_lem_610 i p k) (core_arithmetic_prop_lem_3392 h_step_hyp_61480 hp k) (core_arithmetic_eq_lem_10530 i p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_834 (c i) (a p) hap hgt
      have hlt' : wittSubspaceDef_404 p (c + Pi.single i (2 * k * a p) + Pi.single p (2 * k * a i)) <
          wittSubspaceDef_404 p c := core_arithmetic_lt_lem_656 hip (fun x hxi hxp => by simp [hxi, hxp])
            (by simpa [hip] using hk)
      exact step _ _ _ (core_arithmetic_ne_lem_52 i p k) (core_arithmetic_prop_lem_1732 h_step_hyp_61480 hp k)
        (core_arithmetic_eq_lem_5434 i p k a c)
        fun h' => ih₂ _ hlt' _ _ _ _ rfl rfl rfl rfl h'
  push Not at hC
  have hc0 : c = 0 := funext fun i => by
    by_cases hi : i = p
    · subst hi; exact hcp
    · exact hC i hi
  subst hc0
  by_cases hA' : ∃ i, i ≠ p ∧ a i ≠ 0
  · obtain ⟨i, hip, hai⟩ := hA'
    have h_step_hyp_61480 := polynomial_rings_eq_lem_6720 i (Or.inl hai)
    have coeff_ne_zero_of_val_lem : (a i).natAbs ≠ (a p).natAbs := by have := hpa i hip; omega
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hgt
    · obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_834 (a p) (a i) hai hlt
      have hlt' : ((a + Pi.single p (2 * k * a i) : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ (a + Pi.single p (2 * k * a i)) 0 (core_arithmetic_mem_lem_200 p i k (Ne.symm hip))
        (core_arithmetic_prop_lem_964 hp h_step_hyp_61480 k _) (by rw [core_arithmetic_eq_lem_21062]; simp)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_834 (a i) (a p) hap hgt
      have hlt' : wittSubspaceDef_404 p (a + Pi.single i (2 * k * a p)) < wittSubspaceDef_404 p a :=
        core_arithmetic_lt_lem_656 hip (fun x hxi _ => by simp [hxi]) (by simpa using hk)
      exact step _ (a + Pi.single i (2 * k * a p)) 0 (core_arithmetic_mem_lem_200 i p k hip)
        (core_arithmetic_prop_lem_964 h_step_hyp_61480 hp k _) (by rw [core_arithmetic_eq_lem_21062]; simp)
        fun h' => h_step_hyp_54566 _ hlt' _ _ (by simp [Ne.symm hip]) rfl rfl rfl h'
  push Not at hA'
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single p u := ⟨a p, funext fun x => by
    by_cases hx : x = p
    · subst hx; simp
    · simp [hx, hA' x hx]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = p <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · exact ⟨1, one_mem _, core_arithmetic_exists_lem_1252 F, by rw [OneMemClass.coe_one, one_mulVec]⟩
  · refine ⟨IsCoreArithmeticLtPred68 p, core_arithmetic_lt_lem_648 p, core_arithmetic_prop_lem_2256 hp, ?_⟩
    rw [core_arithmetic_eq_lem_15656]
    congr 1
    · funext x; simp [Pi.single_apply]; split_ifs <;> omega
    · simp

private lemma core_arithmetic_mem_lem_574 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) (matrix_linear_eq_lem_2406 : ∀ i, a i % 2 = 0)
    (norm_le_lem_26 : ∀ i, i ≠ p → c i % 2 = 0) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ absDef_586 g ∧ CoreArithmeticNs3726 F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with h_step_hyp_43226
  have hS : Sᵀ = S := by
    rw [h_step_hyp_43226, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set b : Fin g → ℤ := fun i => a i / 2 with h_step_hyp_54758
  have hab : a = 2 • b := funext fun i => by
    simp only [Pi.smul_apply, h_step_hyp_54758, nsmul_eq_mul, Nat.cast_ofNat]
    have := matrix_linear_eq_lem_2406 i
    omega
  set S' : Matrix (Fin g) (Fin g) ℤ := single p p (b ⬝ᵥ c) - (vecMulVec b e + vecMulVec e b)
    with h_step_hyp_11308
  have hS' : S'ᵀ = S' := by
    rw [h_step_hyp_11308, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e b)]
  have hS2 : S = 2 • S' := by
    rw [h_step_hyp_43226, h_step_hyp_11308, hab, smul_dotProduct]
    ext x y
    simp [vecMulVec_apply, single_apply]
    split_ifs <;> ring
  set d : Fin g → ℤ := c - e with h_step_hyp_16406
  have hd : d p = 0 := by simp [h_step_hyp_16406, he, hcp]
  have h_diff_on_diff_hyp_6 : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, h_diff_on_diff_hyp_6]; abel
  have hU : CoreArithmeticNs3394 2 (1 + vecMulVec e d) := core_arithmetic_iff_of_matrix_lem_16.2 fun x y => by
    simp only [add_sub_cancel_left, vecMulVec_apply]
    apply Dvd.dvd.mul_left
    by_cases hy : y = p
    · subst hy; simp [hd]
    · have := norm_le_lem_26 y hy
      simp [h_step_hyp_16406, he, hy]
      omega
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [h_step_hyp_43226, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨matrixDef_6 _ _ hUV * matrixDef_290 S hS,
    mul_mem (core_arithmetic_mem_of_matrix_lem_38 _ _ _ hU) (core_arithmetic_mem_of_matrix_lem_54 _ S' _ hS' hS2), ?_, ?_, ?_⟩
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

private lemma CoreArithmeticNs3394.core_arithmetic_eq_zero_of_matrix_lem_4 {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : CoreArithmeticNs3394 2 M) (x y : ι) : (M x y - if x = y then 1 else 0) % 2 = 0 := by
  have := core_arithmetic_iff_of_matrix_lem_16.1 hM x y
  simp only [Matrix.sub_apply, one_apply] at this
  omega

private lemma core_arithmetic_mem_lem_222 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : CoreArithmeticNs3726 F γ) (h_step_hyp_56298 : CoreArithmeticNs3394 2 γ.1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ absDef_586 g ∧ CoreArithmeticNs3726 F h ∧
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
  have hadm : MatrixLinearNs106 F p (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    refine ⟨artin_galois_eq_lem_4258, hprim, ?_, fun i hi => ?_, fun i => ?_⟩
    · have h0 := h_step_hyp_56298.core_arithmetic_eq_zero_of_matrix_lem_4 (Sum.inl p) (Sum.inl p)
      simp only [↓reduceIte] at h0
      simp only [Function.comp_apply, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_9112]
      omega
    · have h0 := h_step_hyp_56298.core_arithmetic_eq_zero_of_matrix_lem_4 (Sum.inl i) (Sum.inl p)
      simp only [Sum.inl.injEq, hi, ↓reduceIte] at h0
      simp only [Function.comp_apply, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_9112]
      omega
    · have h0 := h_step_hyp_56298.core_arithmetic_eq_zero_of_matrix_lem_4 (Sum.inr i) (Sum.inl p)
      simp only [reduceCtorEq, ↓reduceIte] at h0
      simp only [Function.comp_apply, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_9112]
      omega
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := core_arithmetic_eq_lem_18102 F p hp _ _ _ _ _ _ rfl rfl rfl rfl hadm
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← core_arithmetic_eq_lem_15176, hv₁]
  have h_deriv_hyp_24 : CoreArithmeticNs3726 F δ := hF₁.mul hγ
  have hδ2 : CoreArithmeticNs3394 2 δ.1 := by
    rw [hδ, MulMemClass.coe_mul]
    exact core_arithmetic_prop_of_matrix_lem_60 (core_arithmetic_prop_lem_1852 hh₁) h_step_hyp_56298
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
  have hwa : ∀ i, (w ∘ Sum.inl) i % 2 = 0 := fun i => by
    have h0 := hδ2.core_arithmetic_eq_zero_of_matrix_lem_4 (Sum.inl i) (Sum.inr p)
    simp only [reduceCtorEq, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, core_arithmetic_eq_lem_3970]
    omega
  have hwc : ∀ i, i ≠ p → (w ∘ Sum.inr) i % 2 = 0 := fun i hi => by
    have h0 := hδ2.core_arithmetic_eq_zero_of_matrix_lem_4 (Sum.inr i) (Sum.inr p)
    simp only [Sum.inr.injEq, hi, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, core_arithmetic_eq_lem_3970]
    omega
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := core_arithmetic_mem_lem_574 F p hp _ _ h_step_hyp_14074 hwp hwa hwc
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma core_arithmetic_mem_lem_178 (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, CoreArithmeticNs3726 F γ → CoreArithmeticNs3394 2 γ.1 →
      γ ∈ absDef_586 g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ _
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
    intro γ hγ h_step_hyp_56298
    obtain ⟨h, hh, h_step_hyp_9692, h₁, h₂⟩ :=
      core_arithmetic_mem_lem_222 _ p (Finset.mem_insert_self p F) γ hγ h_step_hyp_56298
    have hF : CoreArithmeticNs3726 F (h * γ) := by
      intro j hj
      by_cases h_le_hyp_1098 : j = p
      · subst h_le_hyp_1098; exact ⟨h₁, h₂⟩
      · exact (h_step_hyp_9692.mul hγ) j (by simp [h_le_hyp_1098, hj])
    have hc : CoreArithmeticNs3394 2 (h * γ).1 := by
      rw [MulMemClass.coe_mul]
      exact core_arithmetic_prop_of_matrix_lem_60 (core_arithmetic_prop_lem_1852 hh) h_step_hyp_56298
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF hc)

theorem core_arithmetic_eq_lem_5802 : IsMatrixAbsMemPred := by
  intro g γ hγ h2
  exact abs_mem_lem_184 (γ := ⟨γ, hγ⟩)
    (core_arithmetic_mem_lem_178 Finset.univ ⟨γ, hγ⟩
      (fun j hj => absurd (Finset.mem_univ j) hj) h2)

end Arithmetic2.AbelianHeights
