import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open NumberField WittSubspaceNs70

private theorem card_abs_le_lem_68 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_abs_le_lem_68 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_le_lem_376 (m r : ℕ) : Fintype.card (CardStruct74 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardStruct74 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_abs_le_lem_68 r m

private theorem sum_eq_lem_56 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sum_le_lem_156 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem combinatorics_graph_eq_lem_538 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜) : absDef_190 w w' (.inl α) (.inl l) = w α l := rfl

private theorem combinatorics_graph_eq_zero_lem_310 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜') : absDef_190 w w' (.inl α) (.inr l) = 0 := rfl

private theorem combinatorics_graph_eq_zero_lem_302 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜) : absDef_190 w w' (.inr α) (.inl l) = 0 := rfl

private theorem combinatorics_graph_eq_lem_1324 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜') : absDef_190 w w' (.inr α) (.inr l) = w' α l := rfl

private theorem sum_eq_lem_2352 {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {ℓ H T : ℝ} (Φ : MatrixDetStruct22 s m ℓ H T) (I : IsLogHeightDiscrFinrankExistsPred14 Φ) (N : ℤ) (c : Finset (Fin r) → ℤ) :
    ∑ J, IsMatrixEqZeroPred2 Φ I J * ((N * c J : ℤ) : 𝓞 F) = N * matrixDef_302 s Φ.g I.1 c := by
  simp only [IsMatrixEqZeroPred2, matrixDef_302, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1000000 in
theorem combinatorics_graph_le_lem_986 : IsCoreArithmeticEqPred2596 := by
  intro h_step_hyp_23044 h_step_hyp_52974 A n L hL H T G c₀ hF j hj C iC h_step_hyp_43456 ω z o c D h_ne_zero_hyp_828 hz ho hD hc hS
  have h_le_hyp_166 : 100 ≤ L.U := hL.combinatorics_graph_le_lem_2790.1
  have hn : 0 < n := hL.combinatorics_graph_le_lem_2790.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have h_step_hyp_14410 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have h_ideal_le_hyp_2 : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have h_le_hyp_15222 : 4 * H ≤ L.J := hF.size.1
  have h_step_hyp_7750 : 0 ≤ G.ℓ := G.weight.1
  have h_step_hyp_19148 : G.ℓ * G.r ≤ H := G.weight.2
  have h_step_hyp_51620 : 100 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) ≤ L.U :=
    le_trans (le_of_eq (by ring)) hF.count.2
  have hc' : c ≤ 40 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) := le_trans hc (le_of_eq (by ring))
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h_le_hyp_166
  have val_fld_4958 : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have h_ne_zero_hyp_280 : 0 ≤ H := le_trans (mul_nonneg h_step_hyp_7750 (Nat.cast_nonneg _)) h_step_hyp_19148
  have hP0 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have h_poly_hyp_56 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have h_le_hyp_10786 : (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ hn
  have h_le_hyp_6938 : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by omega)
  have hQ : n * (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by
    have h1 : n * (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n * (n * (c₀ + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans (le_of_eq (by ring))
  have h_step_hyp_48100 : 10 * n * (G.r + 1) ^ n = 10 * (n * (G.r + 1) ^ n) := by ring
  have hK : Fintype.card (CardStruct74 (j + 1) G.r) ≤ (G.r + 1) ^ n :=
    (card_le_lem_376 (j + 1) G.r).trans (Nat.pow_le_pow_right (by omega) hj)
  have h_le_hyp_8202 : G.r + 1 ≤ L.U := by omega
  have h_poly_hyp_18 : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast h_le_hyp_8202
  have h_step_hyp_18952 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ val_fld_4958 (by norm_num)
  have h_step_hyp_23920 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ val_fld_4958 (by norm_num)
  have h_step_hyp_1332 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ val_fld_4958 (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hx1 : L.x ≤ L.U * L.x := by nlinarith
  have h_le_hyp_4668 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_18952 hx0; linarith
  have h_step_hyp_21594 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_23920 hx0; linarith
  have h_step_hyp_8496 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_1332 hx0; linarith
  have h_lt_hyp_1466 : 0 ≤ L.J := by linarith
  set Φ := G.flag j hj with hΦ
  set matrixLinearDef_1292 : Finset (Fin G.r) → ℝ := IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x) with h_step_hyp_41562
  have hgr : ∀ I : Finset (Fin G.r), 5 * L.x + (L.U : ℝ) ^ 15 * L.x ≤ matrixLinearDef_1292 I ∧ matrixLinearDef_1292 I ≤ L.J := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI h_step_hyp_7750) h_step_hyp_19148
    have h2 : L.x * I.card ≤ L.x * L.U :=
      mul_le_mul_of_nonneg_left (by linarith) hx0
    have h3 : 0 ≤ G.ℓ * I.card := mul_nonneg h_step_hyp_7750 (Nat.cast_nonneg _)
    have h4 : 0 ≤ L.x * I.card := mul_nonneg hx0 (Nat.cast_nonneg _)
    have he : matrixLinearDef_1292 I = L.J - G.ℓ * I.card - 4 * (L.x * I.card) := by
      simp only [h_step_hyp_41562, IsMatrixLinearIffPred80]; ring
    rw [he]
    constructor <;> nlinarith
  have h_le_hyp_5478 : 5 * L.x ≤ L.J := by
    have := (hgr ∅).1; have := (hgr ∅).2; nlinarith
  set W : IsLogHeightDiscrFinrankExistsPred14 Φ ⊕ Unit → Finset (Fin G.r) ⊕ C → A.CoreArithmeticNs16 := absDef_190 (IsMatrixEqZeroPred2 Φ) fun _ : Unit => ω
    with hW
  set submoduleDef_176 : Finset (Fin G.r) ⊕ C → ℝ := Sum.elim matrixLinearDef_1292 z with h_eq_hyp_7932
  have h_eq_hyp_6070 : ∀ l, L.x ≤ submoduleDef_176 l := by
    rintro (I | b)
    · have := (hgr I).1
      have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
      show L.x ≤ matrixLinearDef_1292 I
      linarith
    · exact hz b
  have h_card_hyp_154 : Fintype.card (Finset (Fin G.r) ⊕ C) + 2 ≤ L.N := by
    rw [Fintype.card_sum, Fintype.card_finset, Fintype.card_fin]; omega
  let M : ℕ := Finset.univ.sup (fun I : IsLogHeightDiscrFinrankExistsPred14 Φ => Φ.rank I.1) + 1
  have hM : ∀ I : IsLogHeightDiscrFinrankExistsPred14 Φ, Φ.rank I.1 < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun I : IsLogHeightDiscrFinrankExistsPred14 Φ => Φ.rank I.1) (Finset.mem_univ I))
  let rk : IsLogHeightDiscrFinrankExistsPred14 Φ ⊕ Unit → ℕ := Sum.elim (fun I => Φ.rank I.1) fun _ => M
  let ord : (IsLogHeightDiscrFinrankExistsPred14 Φ → ℕ) → IsLogHeightDiscrFinrankExistsPred14 Φ ⊕ Unit → ℕ := fun p => Sum.elim p fun _ => o
  let S₀ : ℕ := ∑ I : IsLogHeightDiscrFinrankExistsPred14 Φ, cardDef_76 Φ I
  have h_eq_hyp_2056 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : IsLogHeightDiscrFinrankExistsPred14 Φ, n := Finset.sum_le_sum fun I _ =>
          (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj)
      _ = Fintype.card (IsLogHeightDiscrFinrankExistsPred14 Φ) * n := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hK) le_rfl
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  let h_eq_hyp_4040 : (IsLogHeightDiscrFinrankExistsPred14 Φ → ℕ) → ℝ := fun p =>
    D + ∑ I, (p I : ℝ) * (matrixLinearDef_1292 I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ)
  let IsPrimeAbsPrimeEqPred : (IsLogHeightDiscrFinrankExistsPred14 Φ → ℕ) → ℕ := fun p => c + 7 * (S₀ - ∑ I, p I)
  have h_step_hyp_1956 : ∀ (a : ℕ) (p : IsLogHeightDiscrFinrankExistsPred14 Φ → ℕ), ∑ I, p I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord p β.1 ≤ S₀ + o := by
    intro a p hp
    refine (sum_le_lem_156 (fun β => a ≤ rk β) (ord p)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have h_step_hyp_30756 : ∀ p : IsLogHeightDiscrFinrankExistsPred14 Φ → ℕ, ∑ I, p I ≤ S₀ → 4 * |h_eq_hyp_4040 p| ≤ L.U * L.J := by
    intro p hp
    have val_fld_2864 : 0 ≤ ∑ I, (p I : ℝ) * (matrixLinearDef_1292 I.1.1 - 5 * L.x) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by
        have := (hgr I.1.1).1
        have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
        linarith)
    have val_fld_5822 : ∑ I, (p I : ℝ) * (matrixLinearDef_1292 I.1.1 - 5 * L.x) ≤ (S₀ : ℝ) * L.J := by
      calc ∑ I, (p I : ℝ) * (matrixLinearDef_1292 I.1.1 - 5 * L.x) ≤ ∑ I, (p I : ℝ) * L.J :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(hgr I.1.1).2]) (Nat.cast_nonneg _)
        _ = ((∑ I, p I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ (S₀ : ℝ) * L.J := by gcongr
    have val_fld_6406 : 5 * L.x * (S₀ : ℝ) ≤ L.J * S₀ := mul_le_mul_of_nonneg_right h_le_hyp_5478 (Nat.cast_nonneg _)
    have hnum : ((4 * n + 8 * S₀ : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * n + 8 * S₀ ≤ L.U)) h_lt_hyp_1466
    push_cast at hnum
    have h_eq_hyp_8248 := abs_le.1 hD
    have mvpoly_poly_ideal_exists_lem_42 : h_eq_hyp_4040 p ≤ L.U * L.J / 4 := by simp only [h_eq_hyp_4040]; nlinarith
    have hlo : -(L.U * L.J / 4) ≤ h_eq_hyp_4040 p := by simp only [h_eq_hyp_4040]; nlinarith
    have := abs_le.2 ⟨hlo, mvpoly_poly_ideal_exists_lem_42⟩
    linarith
  have h_card_lt_hyp : ∀ (a : ℕ) (p : IsLogHeightDiscrFinrankExistsPred14 Φ → ℕ), (∀ I, p I ≤ n) → ∑ I, p I ≤ S₀ →
      L.ConvexMeasureNs326 submoduleDef_176 (fun β : {β // a ≤ rk β} => ord p β.1) (h_eq_hyp_4040 p) (IsPrimeAbsPrimeEqPred p) := by
    intro a p hle hp
    refine ⟨by omega, h_eq_hyp_6070, ?_, ?_, h_step_hyp_30756 p hp, ?_⟩
    · rintro ⟨I | ⟨⟩, _⟩
      · exact hle I
      · exact ho
    · have := h_step_hyp_1956 a p hp
      omega
    · have : IsPrimeAbsPrimeEqPred p ≤ c + 7 * S₀ := by simp only [IsPrimeAbsPrimeEqPred]; omega
      omega
  have matrix_linear_le_lem_796 : logHeightFinrankDef_2 (1 : A.CoreArithmeticNs16) ≤ L.J := by
    have h : logHeightFinrankDef_2 (1 : 𝓞 A.F) = 0 := by
      unfold WittSubspaceNs70.logHeightFinrankDef_2
      have h1 : ((1 : 𝓞 A.F) : A.F) = ((1 : ℤ) : A.F) := by simp
      rw [h1, house_intCast]
      simp
    rw [h]; exact h_lt_hyp_1466
  have core_arithmetic_exists_lem_630 : ∀ (a : ℕ) (I : IsLogHeightDiscrFinrankExistsPred14 Φ) (p : IsLogHeightDiscrFinrankExistsPred14 Φ → ℕ), Φ.rank I.1 = a → p I ≠ 0 →
      (∀ I', Φ.rank I'.1 < a → p I' = 0) → (∀ I', p I' ≤ n) → ∑ I', p I' ≤ S₀ →
      L.MatrixLinearNs1664 submoduleDef_176 (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (h_eq_hyp_4040 p) (IsPrimeAbsPrimeEqPred p) →
      L.MatrixLinearNs1664 submoduleDef_176 (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update p I (p I - 1)) β.1)
        (h_eq_hyp_4040 (Function.update p I (p I - 1))) (IsPrimeAbsPrimeEqPred (Function.update p I (p I - 1))) := by
    intro a I p h_integrable_hyp_130 hI0 polynomial_rings_le_of_mvpoly_poly_lem_152 hle hsum hSp
    let α : {β // a ≤ rk β} := ⟨Sum.inl I, show a ≤ Φ.rank I.1 by omega⟩
    have h_le_hyp_11368 : (L.U : ℝ) ^ 15 * L.x ≤ matrixLinearDef_1292 I.1.1 - 5 * L.x := by linarith [(hgr I.1.1).1]
    have h_mem_hyp_2592 : matrixLinearDef_1292 I.1.1 - 5 * L.x ≤ 2 * L.J := by linarith [(hgr I.1.1).2]
    have h_step_hyp_9872 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (matrixLinearDef_1292 I.1.1 - 5 * L.x) →
        ∃ F : Finset (Fin G.r) ⊕ C → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (submoduleDef_176 l)) ∧
          ∀ β : {β // a ≤ rk β}, sum_eq_lem_32 (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then (N : A.CoreArithmeticNs16) * 1 else 0 := by
      intro N hN
      obtain ⟨IsNormLePred22, -, h_step_hyp_52084, h_step_hyp_34514, h_exp_le_hyp_16⟩ := Φ.shift I.1
      refine ⟨Sum.elim (fun J => N * IsNormLePred22 J) fun _ => 0, ?_, ?_⟩
      · rintro (J | b)
        · show |((N * IsNormLePred22 J : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (matrixLinearDef_1292 J)
          have h_eq_hyp_4628 := h_exp_le_hyp_16 J
          push_cast
          rw [abs_mul]
          by_cases matrix_eq_zero_lem_168 : J.card = I.1.1.card
          · rw [if_pos matrix_eq_zero_lem_168] at h_eq_hyp_4628
            have h1 : |(IsNormLePred22 J : ℝ)| ≤ 1 := by exact_mod_cast h_eq_hyp_4628
            have h_step_hyp_13590 : matrixLinearDef_1292 J = matrixLinearDef_1292 I.1.1 := by simp only [h_step_hyp_41562, IsMatrixLinearIffPred80, matrix_eq_zero_lem_168]
            calc |(N : ℝ)| * |(IsNormLePred22 J : ℝ)| * Real.exp (5 * L.x)
                ≤ Real.exp (matrixLinearDef_1292 I.1.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
              _ = Real.exp (matrixLinearDef_1292 J) := by
                rw [h_step_hyp_13590, mul_one, ← Real.exp_add]
                congr 1
                ring
          · rw [if_neg matrix_eq_zero_lem_168] at h_eq_hyp_4628
            have h0 : IsNormLePred22 J = 0 := abs_nonpos_iff.1 h_eq_hyp_4628
            simp only [h0, Int.cast_zero, abs_zero, mul_zero, zero_mul]
            positivity
        · show |((0 : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z b)
          simp only [Int.cast_zero, abs_zero, zero_mul]
          positivity
      · have artin_galois_le_lem_3434 : ∀ I' : IsLogHeightDiscrFinrankExistsPred14 Φ, sum_eq_lem_32 W (Sum.inl I') (Sum.elim (fun J => N * IsNormLePred22 J) fun _ => 0) =
            N * matrixDef_302 G.s Φ.g I'.1 IsNormLePred22 := by
          intro I'
          simp only [sum_eq_lem_32, Fintype.sum_sum_type, hW, combinatorics_graph_eq_lem_538, combinatorics_graph_eq_zero_lem_310,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
          exact sum_eq_lem_2352 Φ I' N IsNormLePred22
        rintro ⟨I' | ⟨⟩, hβ⟩
        · change sum_eq_lem_32 W (Sum.inl I') _ = _
          rw [artin_galois_le_lem_3434]
          by_cases h_step_hyp_47430 : I' = I
          · subst h_step_hyp_47430
            rw [if_pos rfl, h_step_hyp_52084]
          · have coeff_ne_zero_of_val_lem : α ≠ ⟨Sum.inl I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inl.injEq] at this
              exact h_step_hyp_47430 this.symm
            rw [if_neg coeff_ne_zero_of_val_lem]
            have hlt : Φ.rank I.1 < Φ.rank I'.1 := by
              have h1 : a ≤ Φ.rank I'.1 := hβ
              have h2 : Φ.rank I'.1 ≠ Φ.rank I.1 := fun h =>
                h_step_hyp_47430 (Subtype.ext (Φ.rank_inj h))
              omega
            rw [h_step_hyp_34514 I'.1 hlt, mul_zero]
        · have coeff_ne_zero_of_val_lem : α ≠ ⟨Sum.inr (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          rw [if_neg coeff_ne_zero_of_val_lem]
          change sum_eq_lem_32 W (Sum.inr ()) _ = 0
          simp only [sum_eq_lem_32, Fintype.sum_sum_type, hW, combinatorics_graph_eq_zero_lem_302, combinatorics_graph_eq_lem_1324,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
    have h_step_hyp_52434 := h_step_hyp_23044 L hL hF.base.1 submoduleDef_176 (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord p β.1) α 1 (matrixLinearDef_1292 I.1.1 - 5 * L.x) (h_eq_hyp_4040 p) (IsPrimeAbsPrimeEqPred p)
      (h_card_lt_hyp a p hle hsum) h_card_hyp_154 (by have := h_step_hyp_1956 a p hsum; omega) hI0 one_ne_zero matrix_linear_le_lem_796 h_le_hyp_11368 h_mem_hyp_2592
      h_step_hyp_9872 hSp
    have h_step_hyp_30152 : Function.update (fun β : {β // a ≤ rk β} => ord p β.1) α
        ((fun β : {β // a ≤ rk β} => ord p β.1) α - 1) =
        fun β => ord (Function.update p I (p I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with I' | ⟨⟩
      · by_cases h_step_hyp_47430 : I' = I
        · subst h_step_hyp_47430
          simp [α, ord]
        · have coeff_ne_zero_of_val_lem : (⟨Sum.inl I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inl.injEq] at this
            exact h_step_hyp_47430 this
          rw [Function.update_of_ne coeff_ne_zero_of_val_lem]
          simp [ord, Function.update_of_ne h_step_hyp_47430]
      · have coeff_ne_zero_of_val_lem : (⟨Sum.inr (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne coeff_ne_zero_of_val_lem]
        rfl
    rw [h_step_hyp_30152] at h_step_hyp_52434
    have hs1 := sum_eq_lem_56 p I (p I - 1) (fun k _ => k)
    have det_eq_lem_132 := sum_eq_lem_56 p I (p I - 1) (fun k I' => (k : ℝ) * (matrixLinearDef_1292 I'.1.1 - 5 * L.x))
    have hcast : ((p I - 1 : ℕ) : ℝ) = (p I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at det_eq_lem_132
    refine ((h_step_hyp_52974 L hL _ _ _ _ _).2 h_step_hyp_52434).1 _ _ ?_ ?_
    · simp only [h_eq_hyp_4040]
      linarith
    · simp only [IsPrimeAbsPrimeEqPred]
      omega
  let Inv : ℕ → (IsLogHeightDiscrFinrankExistsPred14 Φ → ℕ) → Prop := fun a p =>
    (∀ I', Φ.rank I'.1 < a → p I' = 0) ∧ (∀ I', p I' ≤ n) ∧ ∑ I', p I' ≤ S₀ ∧
      L.MatrixLinearNs1664 submoduleDef_176 (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (h_eq_hyp_4040 p) (IsPrimeAbsPrimeEqPred p)
  have h_step_hyp_30010 : ∀ a I p, Φ.rank I.1 = a → p I ≠ 0 → Inv a p →
      Inv a (Function.update p I (p I - 1)) := by
    rintro a I p h_integrable_hyp_130 hI0 ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, hle, hsum, hSp⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, core_arithmetic_exists_lem_630 a I p h_integrable_hyp_130 hI0 polynomial_rings_le_of_mvpoly_poly_lem_152 hle hsum hSp⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact polynomial_rings_le_of_mvpoly_poly_lem_152 I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := sum_eq_lem_56 p I (p I - 1) (fun k _ => k)
      omega
  have h_step_hyp_28920 : ∀ a I (k : ℕ) p, Φ.rank I.1 = a → p I = k → Inv a p →
      Inv a (Function.update p I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro p _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro p h_integrable_hyp_130 hk h
      have h1 := h_step_hyp_30010 a I p h_integrable_hyp_130 (by omega) h
      have h2 := ih _ h_integrable_hyp_130 (by simp [hk]) h1
      rwa [Function.update_idem] at h2
  have init : Inv 0 (cardDef_76 Φ) := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I =>
      (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj), le_rfl, ?_⟩
    have h0 := ((h_step_hyp_52974 L hL _ _ _ _ _).2 hS).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hD0 : D + sumDef_276 Φ matrixLinearDef_1292 ≤ h_eq_hyp_4040 (cardDef_76 Φ) := by
      have h1 : ∑ I : IsLogHeightDiscrFinrankExistsPred14 Φ, (cardDef_76 Φ I : ℝ) * matrixLinearDef_1292 I.1.1 =
          ∑ I : IsLogHeightDiscrFinrankExistsPred14 Φ, (cardDef_76 Φ I : ℝ) * (matrixLinearDef_1292 I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ) := by
        simp only [S₀]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [h_eq_hyp_4040, sumDef_276]
      linarith
    exact ((h_step_hyp_52974 L hL _ _ _ _ _).2 h0).1 _ _ hD0 (Nat.le_add_right _ _)
  have hout : ∀ a, a ≤ M → ∃ p, Inv a p := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨cardDef_76 Φ, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨p', hp', hzero'⟩ : ∃ p', Inv a p' ∧ ∀ I, Φ.rank I.1 = a → p' I = 0 := by
        by_cases hex : ∃ I : IsLogHeightDiscrFinrankExistsPred14 Φ, Φ.rank I.1 = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, h_step_hyp_28920 a I _ p hI rfl hp, fun I' hI' => ?_⟩
          have : I' = I := Subtype.ext (Φ.rank_inj (hI'.trans hI.symm))
          subst this
          simp
        · exact ⟨p, hp, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, hle, hsum, hSp⟩ := hp'
      refine ⟨p', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact polynomial_rings_le_of_mvpoly_poly_lem_152 I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((h_step_hyp_52974 L hL _ _ _ _ _).2 hSp).2.2.2.1 f hf ?_
        rintro ⟨I | ⟨⟩, hβ⟩ hnr
        · by_cases h : a + 1 ≤ Φ.rank I.1
          · exact absurd ⟨⟨Sum.inl I, h⟩, rfl⟩ hnr
          · have : a ≤ Φ.rank I.1 := hβ
            exact hzero' I (by omega)
        · exact absurd ⟨⟨Sum.inr (), show a + 1 ≤ M by omega⟩, rfl⟩ hnr
  obtain ⟨p, polynomial_rings_le_of_mvpoly_poly_lem_152, hle, hsum, hSp⟩ := hout M le_rfl
  have hp0 : ∀ I, p I = 0 := fun I => polynomial_rings_le_of_mvpoly_poly_lem_152 I (hM I)
  let artinGaloisDef_1418 : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inr (), le_rfl⟩
  have hfin := ((h_step_hyp_52974 L hL _ _ _ _ _).2 hSp).2.2.2.1 artinGaloisDef_1418 (fun _ _ _ => rfl) (by
    rintro ⟨I | ⟨⟩, hβ⟩ hnr
    · exact hp0 I
    · exact absurd ⟨(), rfl⟩ hnr)
  have h_eq_hyp_1620 := ((h_step_hyp_52974 L hL _ _ _ _ _).2 hfin).2.1
  have h_sum_hyp_354 : ∑ _α : Unit, o ≤ L.U := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    omega
  have h_step_hyp_20834 := ((h_step_hyp_52974 L hL _ _ _ _ _).2 h_eq_hyp_1620).2.2.2.2.1 (Sum.inr : C → Finset (Fin G.r) ⊕ C)
    (fun _ : Unit => ω) Sum.inr_injective (fun _ v => by
      simp only [Function.comp, artinGaloisDef_1418, sum_eq_lem_32, Fintype.sum_sum_type, hW, combinatorics_graph_eq_zero_lem_302,
        combinatorics_graph_eq_lem_1324, zero_mul, Finset.sum_const_zero, zero_add])
    h_eq_hyp_6070 (by omega) (fun _ => ho) h_sum_hyp_354
  refine ((h_step_hyp_52974 L hL _ _ _ _ _).2 h_step_hyp_20834).1 _ _ ?_ ?_
  · have val_fld_2704 : ((5 * S₀ : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 5 * S₀ ≤ L.U)
    push_cast at val_fld_2704
    have h1 : 5 * L.x * (S₀ : ℝ) ≤ L.U * L.x :=    by nlinarith
    simp only [h_eq_hyp_4040, hp0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  · have h1 : IsPrimeAbsPrimeEqPred p ≤ c + 7 * S₀ := by simp only [IsPrimeAbsPrimeEqPred]; omega
    omega

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
