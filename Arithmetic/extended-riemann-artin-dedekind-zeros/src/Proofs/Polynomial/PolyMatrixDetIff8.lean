module
public import Proofs.Polynomial.PolyMatrix4
import Proofs.General.IInfISupEq
import Proofs.Polynomial.PolyMatrixDetLe16
import Proofs.Polynomial.PolyMatrixSubmoduleLe3
import Proofs.Polynomial.PolyMatrixDetIff7
import Proofs.Polynomial.PolyMatrixFinset9

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675.PolyMatrixNs15

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_iff_lem_1614 (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem aux_iff_lem_1688 (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem aux_le_lem_6799 (q : ℕ) (a : ℝ) :
    (auxDef_6773 (0 : M.F) q).step a = aux_sym_3244 fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [auxDef_6773, auxDef_11050, AuxNs639.aux_sym_1662, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_8603, sub_nonpos]

theorem aux_eq_lem_10850 (q : ℕ) (a : ℝ) :
    (auxDef_6773 (0 : M.F) q).step a = (auxDef_6773 (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [aux_le_lem_6799, aux_le_lem_6799]
  simp only [aux_iff_lem_1614 a]

theorem aux_eq_lem_6155 (κ : ℝ) (b aux_sym_7579 : ℕ) (θ x : ℝ) :
    auxDef_10973 κ b aux_sym_7579 θ x = (((b : ℤ) * ⌊(x / κ + aux_sym_7579 + θ) / b⌋ : ℤ) : ℝ) := by
  unfold auxDef_10973
  push_cast
  ring

theorem i_sup_le_of_matrix_det_lem (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b aux_sym_7579 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (aux_sym_6817 c g hg hκ b aux_sym_7579 θ q).step a = ⨆ t ∈ {t | a ≤ auxDef_10973 κ b aux_sym_7579 θ t}, (c.step t).aux_sym_3864 g q := by
  simp only [aux_sym_6817, aux_sym_6440.aux_sym_9987, AuxStruct209.aux_sym_3864, AuxNs639.aux_sym_1662]

theorem eq_of_matrix_det_lem_46 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b aux_sym_7579 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (aux_sym_6817 c g hg hκ b aux_sym_7579 θ q).step a = (aux_sym_6817 c g hg hκ b aux_sym_7579 θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [i_sup_le_of_matrix_det_lem, i_sup_le_of_matrix_det_lem]
  simp only [Set.mem_setOf_eq, aux_eq_lem_6155, aux_iff_lem_1688 a]

end aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675.PolyMatrixNs15

namespace aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem eq_of_matrix_det_lem_4 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b aux_sym_7579 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step a = (aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  IInfISupNs.aux_eq_lem_5272 (PolyMatrixNs15.aux_eq_lem_10850 q) (PolyMatrixNs15.eq_of_matrix_det_lem_46 c hg hκ b aux_sym_7579 θ q) a

theorem le_of_matrix_det_lem_35 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_28844 : θ < b)
    (htop : ∀ x ≤ -κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊤) {q n : ℕ} (hn : 2 * aux_sym_7579 ≤ n) (hnq : n ≤ q) :
    polyDef_51 q aux_sym_7579 (n - 2 * aux_sym_7579) (polyMatrixISupDef g aux_sym_7579 b (fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ)))) ≤
      (aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ) := by
  have h_step_18868 : κ ≠ 0 := hκ.ne'
  have h_step_41952 : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ auxDef_10973 κ b aux_sym_7579 θ t → (c.step t).aux_sym_3864 g q ≤ (aux_sym_6817 c g hg hκ b aux_sym_7579 θ q).step x := by
    intro t x hx
    rw [PolyMatrixNs15.i_sup_le_of_matrix_det_lem]
    exact le_iSup₂_of_le t hx le_rfl
  have h_step_23172 : auxDef_10973 κ b aux_sym_7579 θ (-κ * ((aux_sym_7579 : ℝ) - b)) = b := by
    unfold auxDef_10973
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ h_step_18868]
    have h2 : ⌊(-((aux_sym_7579 : ℝ) - b) + aux_sym_7579 + θ) / b⌋ = 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_one, le_div_iff₀ h_step_41952]; linarith
      · rw [Int.cast_one, div_lt_iff₀ h_step_41952]; linarith
    rw [h2]
    push_cast
    ring
  have h_step_31413 : ∀ x : ℝ, x < 0 → (aux_sym_6817 c g hg hκ b aux_sym_7579 θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h := hxi (-κ * ((aux_sym_7579 : ℝ) - b)) x (by rw [h_step_23172]; linarith)
    rwa [htop _ le_rfl, AuxNs777.aux_eq_lem_8431 hg, aux_eq_lem_13467] at h
  have h_step_21305 : ∀ i ∈ finsetDef_414 aux_sym_7579 b, i ≤ 2 * aux_sym_7579 ∧ auxDef_10973 κ b aux_sym_7579 θ (κ * ((i : ℝ) - aux_sym_7579 - θ)) = i := by
    intro i hi
    simp only [finsetDef_414, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, aux_sym_969⟩, rfl⟩ := hi
    refine ⟨?_, ?_⟩
    · calc k * b ≤ (2 * aux_sym_7579 / b) * b := Nat.mul_le_mul_right _ aux_sym_969
        _ ≤ 2 * aux_sym_7579 := Nat.div_mul_le_self _ _
    · unfold auxDef_10973
      rw [mul_div_cancel_left₀ _ h_step_18868]
      have h3 : (((k * b : ℕ) : ℝ) - aux_sym_7579 - θ + aux_sym_7579 + θ) / b = (k : ℝ) := by
        rw [div_eq_iff h_step_41952.ne']
        push_cast
        ring
      rw [h3, Int.floor_natCast]
      push_cast
      ring
  have hU : (auxDef_6773 (0 : M.F) q).step (n : ℝ) ≤ (aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ) := by
    show _ ≤ (auxDef_6773 (0 : M.F) q ⊞₂ aux_sym_6817 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)
    rw [aux_sym_6440.aux_lem_27740]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [h_step_31413 (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ finsetDef_414 aux_sym_7579 b, ((c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))).aux_sym_3864 g i).map
      (polyMatrixCoeffDef_3 ((X : K[X]) ^ (n - i)) i q) ≤ (aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨aux_sym_3241, hri⟩ := h_step_21305 i hi
    have aux_sym_7472 : i ≤ n := aux_sym_3241.trans hn
    have aux_sym_5952 := PolyMatrixNs7.poly_le_of_matrix_det_lem (c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) hg aux_sym_7472 hnq
    have hC := PolyMatrixNs5.poly_le_lem_182 ((c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))).aux_sym_3864 g i) (n - i) q
    have h_step_50695 : (auxDef_6773 (0 : M.F) q).step (n : ℝ) ≤ (auxDef_6773 (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (auxDef_6773 (0 : M.F) q).anti (by push_cast [aux_sym_7472]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))).aux_sym_3864 g q ⊓ (auxDef_6773 (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (aux_sym_158 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ) := by
      show _ ≤ (auxDef_6773 (0 : M.F) q ⊞₂ aux_sym_6817 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)
      rw [aux_sym_6440.aux_lem_27740]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [aux_sym_7472]
      linarith
    calc _ ≤ ((auxDef_6773 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))).aux_sym_3864 g q) ⊓
          (auxDef_6773 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (aux_sym_5952.trans (le_of_eq (sup_comm _ _))) hC
      _ = (auxDef_6773 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))).aux_sym_3864 g q ⊓
          (auxDef_6773 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ h_step_50695
      _ ≤ _ := sup_le hU hJC
  unfold polyDef_51
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [AuxStruct26.Sub.iff_of_matrix_lem_2]
  unfold polyMatrixISupDef
  refine iSup₂_le fun i hi => ?_
  have aux_sym_3241 := (h_step_21305 i hi).1
  rw [← AuxStruct26.Sub.iff_of_matrix_lem_2, AuxStruct26.Sub.aux_eq_lem_195,
    AuxNs777.eq_of_poly_lem_68 _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * aux_sym_7579 + (2 * aux_sym_7579 - i) = n - i by omega]
  exact hV i hi

end aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675
