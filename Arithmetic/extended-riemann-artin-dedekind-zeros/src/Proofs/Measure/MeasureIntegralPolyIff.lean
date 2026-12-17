module

public import Proofs.Polynomial.PolyMatrixDet36
public import Proofs.Polynomial.PolyMatrixDet47
public import Proofs.Polynomial.PolyMatrixSubmoduleEq5
public import Proofs.Polynomial.PolyMatrixSubmoduleEq4
public import Proofs.General.IInfISupEq
public import Proofs.Polynomial.PolyMatrixDetLe16
public import Proofs.Polynomial.PolyMatrixSubmoduleLe3

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs942.MeasureIntegralNs31

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778.AuxNs359 aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675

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

theorem aux_eq_lem_5711 (κ : ℝ) (b aux_sym_7579 : ℕ) (θ x : ℝ) :
    auxDef_11551 κ b aux_sym_7579 θ x = (((b : ℤ) * ⌊min (max (x / κ + aux_sym_7579 + θ) 0) (2 * (aux_sym_7579 : ℝ)) / b⌋ : ℤ) : ℝ) := by
  unfold auxDef_11551
  push_cast
  ring

theorem i_sup_le_of_matrix_det_lem_2 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b aux_sym_7579 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (aux_sym_2991 c g hg hκ b aux_sym_7579 θ q).step a = ⨆ t ∈ {t | a ≤ auxDef_11551 κ b aux_sym_7579 θ t}, (c.step t).aux_sym_3864 g q := by
  simp only [aux_sym_2991, aux_sym_6440.aux_sym_9987, AuxStruct209.aux_sym_3864, AuxNs639.aux_sym_1662]

theorem eq_of_matrix_det_lem_3 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b aux_sym_7579 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (aux_sym_2991 c g hg hκ b aux_sym_7579 θ q).step a = (aux_sym_2991 c g hg hκ b aux_sym_7579 θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [i_sup_le_of_matrix_det_lem_2, i_sup_le_of_matrix_det_lem_2]
  simp only [Set.mem_setOf_eq, aux_eq_lem_5711, aux_iff_lem_1688 a]

theorem eq_of_matrix_det_lem_62 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b aux_sym_7579 : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step a = (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  IInfISupNs.aux_eq_lem_5272 (aux_eq_lem_10850 q) (eq_of_matrix_det_lem_3 c hg hκ b aux_sym_7579 θ q) a

theorem le_of_matrix_det_lem_33 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (θ : ℝ) {q n : ℕ} (hn : 2 * aux_sym_7579 ≤ n) (hnq : n ≤ q) :
    polyDef_51 q aux_sym_7579 (n - 2 * aux_sym_7579) (polyMatrixISupDef g aux_sym_7579 b (fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ)))) ≤
      (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ) := by
  have h_step_18868 : κ ≠ 0 := hκ.ne'
  have h_step_41952 : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ auxDef_11551 κ b aux_sym_7579 θ t → (c.step t).aux_sym_3864 g q ≤ (aux_sym_2991 c g hg hκ b aux_sym_7579 θ q).step x := by
    intro t x hx
    rw [i_sup_le_of_matrix_det_lem_2]
    exact le_iSup₂_of_le t hx le_rfl
  have h_step_31413 : ∀ x : ℝ, x < 0 → (aux_sym_2991 c g hg hκ b aux_sym_7579 θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h_step_24724 := (c.aux_sym_3864 g hg q).top
    simp only [AuxStruct209.aux_sym_3864, AuxNs639.aux_sym_1662] at h_step_24724
    rw [← h_step_24724]
    exact iSup_le fun t => hxi t x (hx.le.trans (aux_le_lem_4826 κ b aux_sym_7579 θ t))
  have h_step_21305 : ∀ i ∈ finsetDef_414 aux_sym_7579 b, i ≤ 2 * aux_sym_7579 ∧ auxDef_11551 κ b aux_sym_7579 θ (κ * ((i : ℝ) - aux_sym_7579 - θ)) = i := by
    intro i hi
    simp only [finsetDef_414, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, aux_sym_969⟩, rfl⟩ := hi
    have aux_sym_8713 : k * b ≤ 2 * aux_sym_7579 :=
      calc k * b ≤ (2 * aux_sym_7579 / b) * b := Nat.mul_le_mul_right _ aux_sym_969
        _ ≤ 2 * aux_sym_7579 := Nat.div_mul_le_self _ _
    refine ⟨aux_sym_8713, ?_⟩
    have hle : ((k * b : ℕ) : ℝ) ≤ 2 * (aux_sym_7579 : ℝ) := by exact_mod_cast aux_sym_8713
    unfold auxDef_11551
    rw [mul_div_cancel_left₀ _ h_step_18868]
    have h0 : ((k * b : ℕ) : ℝ) - aux_sym_7579 - θ + aux_sym_7579 + θ = ((k * b : ℕ) : ℝ) := by ring
    rw [h0, max_eq_left (Nat.cast_nonneg _), min_eq_left hle]
    have h3 : ((k * b : ℕ) : ℝ) / b = (k : ℝ) := by
      rw [div_eq_iff h_step_41952.ne']
      push_cast
      ring
    rw [h3, Int.floor_natCast]
    push_cast
    ring
  have hU : (auxDef_6773 (0 : M.F) q).step (n : ℝ) ≤ (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ) := by
    show _ ≤ (auxDef_6773 (0 : M.F) q ⊞₂ aux_sym_2991 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)
    rw [aux_sym_6440.aux_lem_27740]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [h_step_31413 (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ finsetDef_414 aux_sym_7579 b, ((c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))).aux_sym_3864 g i).map
      (polyMatrixCoeffDef_3 ((X : K[X]) ^ (n - i)) i q) ≤ (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨aux_sym_3241, hri⟩ := h_step_21305 i hi
    have aux_sym_7472 : i ≤ n := aux_sym_3241.trans hn
    have aux_sym_5952 := PolyMatrixNs7.poly_le_of_matrix_det_lem (c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) hg aux_sym_7472 hnq
    have hC := PolyMatrixNs5.poly_le_lem_182 ((c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))).aux_sym_3864 g i) (n - i) q
    have h_step_50695 : (auxDef_6773 (0 : M.F) q).step (n : ℝ) ≤ (auxDef_6773 (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (auxDef_6773 (0 : M.F) q).anti (by push_cast [aux_sym_7472]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))).aux_sym_3864 g q ⊓ (auxDef_6773 (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ) := by
      show _ ≤ (auxDef_6773 (0 : M.F) q ⊞₂ aux_sym_2991 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)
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


theorem aux_le_lem_8890 {L : Type*} [aux_sym_7861 L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ AuxStruct315.aux_decl_247 Z Y := by
  have m := AuxStruct315.aux_sym_4634 S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := AuxStruct315.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := AuxStruct315.strict.monotone inf_le_left
  unfold AuxStruct315.aux_decl_247
  linarith

theorem aux_eq_lem_5856 {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end aux_sym_10207.aux_sym_4778.AuxNs942.MeasureIntegralNs31

namespace aux_sym_10207.aux_sym_4778.AuxNs942

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 MeasureTheory aux_sym_10207.aux_sym_4778.AuxNs359 aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

open MeasureIntegralNs31 in
theorem dist_le_of_matrix_det_lem_2 (hM : M.aux_sym_127 = 1) (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_28844 : θ < b)
    {z : M.F} (hz : AuxNs2652 z aux_sym_7579) {q : ℕ} (hq : 2 * aux_sym_7579 ≤ q) :
    ((q : ℝ) - (2 * aux_sym_7579 : ℕ)) * matrixDef_188 g aux_sym_7579 b (auxDef_5093 c κ aux_sym_7579 θ) z ≤
      √(q : ℝ) * dist (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q) := by
  show ((q : ℝ) - (2 * aux_sym_7579 : ℕ)) * matrixDef_188 g aux_sym_7579 b (fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) z ≤ _
  classical
  have h_step_21305 : ∀ n : ℕ, 2 * aux_sym_7579 ≤ n → n ≤ q →
      matrixDef_188 g aux_sym_7579 b (fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) z ≤
        AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ)) ((matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := aux_le_lem_8890 (Z := (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ))
      (le_of_matrix_det_lem_33 c hg hκ hb θ hn hnq)
    rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150] at h
    have hc := aux_lem_13778 (M := M) (k := n - 2 * aux_sym_7579) (q := q) (by omega)
      (polyMatrixISupDef g aux_sym_7579 b fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) (aux_sym_640 z aux_sym_7579)
    rw [← aux_eq_lem_381 hz hn hnq] at hc
    unfold matrixDef_188
    linarith
  have hint := aux_sym_6440.integral_le_lem_29 (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step a) ((matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step a) =
        AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ)) ((matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [aux_eq_lem_10061 hz q a, eq_of_matrix_det_lem_62 c hg hκ b aux_sym_7579 θ q a, hc, Int.cast_natCast]
  have h_step_19583 : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step a) ((matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step a) =
        AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ)) ((matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step a) ((matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step a) :=
    fun a => sub_nonneg.2 (AuxStruct315.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * aux_sym_7579) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (aux_eq_lem_5856 ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * aux_sym_7579) q,
      AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ)) ((matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)) ≤
        ∫ a, AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step a) ((matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => h_step_19583 n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * aux_sym_7579) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * aux_sym_7579 : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have aux_sym_8976 : ((q : ℝ) - (2 * aux_sym_7579 : ℕ)) * matrixDef_188 g aux_sym_7579 b (fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * aux_sym_7579) q,
        AuxStruct315.aux_decl_247 ((auxDef_6773 (z.aux_sym_366 aux_sym_7579) q).step (n : ℝ)) ((matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact h_step_21305 n (by omega) hn.2
  have h_step_42243 : aux_sym_4249.aux_sym_127 (M.Sub (Fin q)) = q := by
    rw [aux_sym_3844.aux_eq_lem_7075, hM]
    simp
  calc _ ≤ _ := aux_sym_8976
    _ ≤ _ := hsum
    _ ≤ √(aux_sym_4249.aux_sym_127 (M.Sub (Fin q))) * dist (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q) := hint.2
    _ = _ := by rw [h_step_42243]

end aux_sym_10207.aux_sym_4778.AuxNs942
