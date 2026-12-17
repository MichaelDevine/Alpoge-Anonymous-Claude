module
public import Proofs.Derivation.DerivationMatrixDet10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

private lemma le_of_submodule_lem_25 {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b : ℝ}
    (hW : matrixSubmoduleLinIndepDef_3 W b) : 0 ≤ b := by
  obtain ⟨m, B, -, -, hB⟩ := hW
  exact le_trans (by unfold auxDef_7287; exact logHeight_nonneg _) hB

private lemma of_submodule_lem_45 {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b b' : ℝ}
    (hW : matrixSubmoduleLinIndepDef_3 W b) (hb : b ≤ b') : matrixSubmoduleLinIndepDef_3 W b' := by
  obtain ⟨m, B, h1, h2, h3⟩ := hW
  exact ⟨m, B, h1, h2, h3.trans hb⟩

private lemma submodule_lem_26 {ν : Type} [Fintype ν] {b : ℝ} (hb : 0 ≤ b) :
    matrixSubmoduleLinIndepDef_3 (⊥ : Submodule ℚ (ν → ℚ)) b := by
  refine ⟨0, 0, linearIndependent_empty_type, ?_, ?_⟩
  · simp [Set.range_eq_empty]
  · unfold auxDef_7287
    rw [logHeight_eq_zero_of_subsingleton]
    exact hb

private lemma eq_of_derivation_lem_775 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) :
    𝒢.submoduleListDef_2 v Ψ 0 = ⊥ := by
  unfold Germ.submoduleListDef_2
  simp

private lemma le_of_derivation_lem_83 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    {i j : ℕ} (hij : i ≤ j) : 𝒢.submoduleListDef_2 v Ψ i ≤ 𝒢.submoduleListDef_2 v Ψ j := by
  unfold Germ.submoduleListDef_2
  apply Submodule.span_mono
  rintro x ⟨ℓ, hℓ, rfl⟩
  exact ⟨ℓ, lt_of_lt_of_le hℓ hij, rfl⟩

private lemma mem_of_derivation_lem_55 (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) : 𝒢.z.val ∘ Ψ ∈ 𝒢.submoduleListDef_2 v Ψ 1 :=
  Submodule.subset_span ⟨[], by simp, rfl⟩

private lemma of_derivation_lem_279 (𝒢 : Germ ℚ) {ι ι' κ ν : Type} [Fintype ν] (g : ι → 𝒢.K)
    (F : ι' → 𝒢.K) (e : ι → ι') (he : ∀ k, F (e k) = g k) (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) (j : ℕ) (hg : 𝒢.matrixCardSumDef g v Ψ j) : 𝒢.matrixCardSumDef F v Ψ j := by
  intro w
  obtain ⟨m, b, Q, h1, h2, h3, h4, h5⟩ := hg w
  refine ⟨m, b, Q, h1, h2, h3, fun i l => ?_, h5⟩
  obtain ⟨k, c, hk, hw⟩ := h4 i l
  exact ⟨e k, c, by rw [he]; exact hk, by rw [he]; exact hw⟩

private lemma aux_lem_33086 {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (O : ℕ → Submodule ℚ V) (hmono : ∀ i j, i ≤ j → O i ≤ O j) (h1 : O 1 ≠ ⊥) :
    ∃ j, 1 ≤ j ∧ j ≤ Module.finrank ℚ V ∧ O j = O (j + 1) := by
  by_contra hno
  push Not at hno
  have key : ∀ t, t ≤ Module.finrank ℚ V → t + 1 ≤ Module.finrank ℚ (O (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Nat.pos_of_ne_zero fun h => h1 (Submodule.finrank_eq_zero.mp h)
    | succ t ih =>
      intro ht
      have hlt : O (t + 1) < O (t + 1 + 1) :=
        lt_of_le_of_ne (hmono _ _ (by omega)) (hno (t + 1) (by omega) ht)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have := key _ le_rfl
  have := Submodule.finrank_le (O (Module.finrank ℚ V + 1))
  omega

private lemma aux_le_lem_9384 (A : ℕ) (hA : 4 ≤ A) : 4 * A + 8 ≤ 2 ^ (A + 1) := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ A hA ih =>
    rw [pow_succ]
    linarith

private lemma lt_of_log_lem_7 (A L' X : ℕ) (J : ℝ) (hA : 4 ≤ A) (h_step_42221 : A ≤ L') (hX : 2 ≤ X)
    (aux_sym_5952 : ((2 ^ size L' : ℕ) : ℝ) * Real.log X ≤ J) : 100 * (A : ℝ) ^ 4 < J := by
  have h1 : A < 2 ^ A := Nat.lt_two_pow_self
  have h2 : 4 * A + 8 ≤ 2 ^ (A + 1) := aux_le_lem_9384 A hA
  have h3 : 2 ^ (A + 1) ≤ 2 ^ 2 ^ A := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ 2 ^ A ≤ size L' := by
    unfold size
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h_step_42221)
  have h5 : 200 * A ^ 4 ≤ 2 ^ size L' := by
    calc 200 * A ^ 4 ≤ 2 ^ 8 * (2 ^ A) ^ 4 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1.le 4)
      _ = 2 ^ (4 * A + 8) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (le_trans h2 (h3.trans h4))
  have h_step_11388 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_step_19400 : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have aux_sym_10106 : 200 * (A : ℝ) ^ 4 ≤ ((2 ^ size L' : ℕ) : ℝ) := by exact_mod_cast h5
  have h_step_51935 : (0 : ℝ) < A := by
    have : (4 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have h7 : 200 * (A : ℝ) ^ 4 * Real.log X ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right aux_sym_10106 (by linarith)) aux_sym_5952
  have h_step_21241 : 100 * (A : ℝ) ^ 4 < 200 * A ^ 4 * Real.log X := by nlinarith [pow_pos h_step_51935 4]
  linarith

private lemma aux_sym_1232 (A n h k r : ℕ) (J : ℝ) (hA : 16 ≤ A) (hn : 2 ≤ n) (hnA : n ≤ A) (hh : h ≤ A)
    (aux_sym_6142 : 0 < k) (hk : k ≤ A) (hr : r ≤ A) (aux_sym_5952 : 100 * (A : ℝ) ^ 4 < J) :
    0 ≤ Real.log n + r * Real.log 12 ∧
      (k : ℝ) * ((2 * h * k + 1) * (Real.log n + r * Real.log 12) + 2 * n) < J ∧
      3 * (n : ℝ) ^ 2 ≤ J ∧ Real.log n + r * Real.log 12 < J / k := by
  have h_step_10155 : (16 : ℝ) ≤ A := by exact_mod_cast hA
  have hnR : (n : ℝ) ≤ A := by exact_mod_cast hnA
  have h_step_33008 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h_step_10149 : (h : ℝ) ≤ A := by exact_mod_cast hh
  have h_step_53081 : (k : ℝ) ≤ A := by exact_mod_cast hk
  have hrR : (r : ℝ) ≤ A := by exact_mod_cast hr
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast aux_sym_6142
  have h_step_37854 : (0 : ℝ) ≤ A := by linarith
  have h_step_31351 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have h_step_46531 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h_step_12603 : Real.log 12 ≤ 12 := Real.log_le_self (by norm_num)
  have h_step_20992 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  generalize hS : Real.log n + r * Real.log 12 = S
  have hS0 : 0 ≤ S := hS ▸ add_nonneg h_step_46531 (mul_nonneg (Nat.cast_nonneg _) h_step_20992)
  have hSA : S ≤ 13 * A := by
    have := mul_le_mul hrR h_step_12603 h_step_20992 h_step_37854
    linarith
  have hA2 : (A : ℝ) ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have aux_sym_9466 : (0 : ℝ) ≤ A ^ 4 := by positivity
  have h_step_2030 : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) < J := by
    have e0 : (h : ℝ) * k ≤ A * A := mul_le_mul h_step_10149 h_step_53081 (Nat.cast_nonneg _) h_step_37854
    have e1 : (2 * h * k + 1 : ℝ) ≤ 2 * A * A + 1 := by linarith only [e0]
    have e2 : (2 * h * k + 1 : ℝ) * S ≤ (2 * A * A + 1) * (13 * A) :=
      mul_le_mul e1 hSA hS0 (by positivity)
    have aux_sym_7858 : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) ≤ A * ((2 * A * A + 1) * (13 * A) + 2 * A) :=
      mul_le_mul h_step_53081 (by linarith only [e2, hnR]) (by positivity) h_step_37854
    have aux_sym_755 : (A : ℝ) * ((2 * A * A + 1) * (13 * A) + 2 * A) = 26 * A ^ 4 + 15 * A ^ 2 := by ring
    linarith only [aux_sym_7858, aux_sym_755, hA2, aux_sym_9466, aux_sym_5952]
  refine ⟨hS0, h_step_2030, ?_, ?_⟩
  · have : (n : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by gcongr
    linarith only [this, hA2, aux_sym_9466, aux_sym_5952]
  · rw [lt_div_iff₀ h_step_17142]
    have aux_sym_6595 : (k : ℝ) * S ≤ k * ((2 * h * k + 1) * S + 2 * n) := by
      apply mul_le_mul_of_nonneg_left _ h_step_17142.le
      have : 0 ≤ (2 * h * k : ℝ) * S := by positivity
      linarith only [this, h_step_33008]
    linarith only [aux_sym_6595, h_step_2030]

theorem aux_lem_20472 : auxDef_9989 := by
  intro hD h_step_18731 hIB aux_sym_7773 h_step_47393 hSR 𝒢 a a' k h j₀ X L r J ι ν _ _ f v Ψ hk hka ha' aux_sym_1391 hhk h_step_21980 aux_sym_4697
    h_step_41498 hli hcomm h_step_29522 h_step_5944
  classical
  obtain ⟨hsA, h_step_42221, h_step_14704, hX2, -⟩ := id h_step_21980
  obtain ⟨h_step_54939, hDL⟩ := (h_step_18731 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ h_step_21980
  have h_step_44799 : 1 ≤ j₀ := by omega
  have aux_sym_5406 : 1 ≤ j₀ ^ r := Nat.one_le_pow _ _ h_step_44799
  have hn2 : 2 ≤ card ν := by omega
  have h_step_40982 : 1 ≤ card ν ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hnA : card ν ≤ a' := h_step_29522.1
  have h_step_17156 : 16 * (h + 1) ≤ 16 * card ν ^ 6 * (h + 1) := by
    calc 16 * (h + 1) = 16 * 1 * (h + 1) := by ring
      _ ≤ 16 * card ν ^ 6 * (h + 1) := by gcongr
  have aux_sym_1977 : h ≤ a' := by omega
  have h_step_54914 : k ≤ a' := by omega
  have h_step_22507 : 16 ≤ a' := by omega
  have hnn : card ν ≤ card ν ^ 6 := by
    calc card ν = card ν ^ 1 := (pow_one _).symm
      _ ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have aux_sym_10106 : 16 * card ν ^ 6 ≤ 16 * card ν ^ 6 * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hnlt : card ν < a' := by omega
  have h_step_16828 : 4 * card ν ^ 4 ≤ a' := by
    have : card ν ^ 4 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_step_11615 : r ≤ a' := by
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    have := aux_sym_4697.1.1
    omega
  have h_step_7159 : ∀ i ≤ 6, aux_sym_4185 a' i ≤ aux_sym_4185 a' 6 := fun i hi => by
    unfold aux_sym_4185
    exact Nat.pow_le_pow_right (by omega) hi
  have h_step_30189 : aux_sym_4185 a' 5 + aux_sym_4185 a' 2 ≤ aux_sym_4185 a' 6 := by
    unfold aux_sym_4185
    generalize hB' : 1000 * (a' + 1) = B
    have hB : 2 ≤ B := by omega
    have h_step_24191 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc B ^ 5 + B ^ 2 ≤ B ^ 5 * 2 := by omega
      _ ≤ B ^ 5 * B := Nat.mul_le_mul_left _ hB
      _ = B ^ 6 := (pow_succ B 5).symm
  have ready : ∀ c k₁, c + aux_sym_4185 a' k₁ ≤ aux_sym_4185 a' 6 → 𝒢.AuxNs1374 a' X (L + c) k₁ := fun c k₁ hc =>
    (hDL a' (L + c) (L + c) hsA (by omega) (by omega)).2.1 k₁ (by omega)
  have h_step_34892 : 100 * (a' : ℝ) ^ 4 < J :=
    lt_of_log_lem_7 a' (L + aux_sym_4185 a' 6) X J (by omega) (by omega) hX2 h_step_54939
  clear h_step_54939
  have h_step_45356 : 𝒢.AuxNs1374 a' X L 5 := by simpa using ready 0 5 (by simpa using h_step_7159 5 (by norm_num))
  have h_step_47396 : 𝒢.AuxNs1374 a' X L 4 := by simpa using ready 0 4 (by simpa using h_step_7159 4 (by norm_num))
  have h_step_50887 : 𝒢.AuxNs1374 a' X (L + aux_sym_4185 a' 5) 2 := ready _ 2 h_step_30189
  have h_step_55731 : aux_sym_4185 a' 5 ≤ aux_sym_4185 a' 6 := h_step_7159 5 (by norm_num)
  clear hDL h_step_7159 h_step_30189 ready
  have h_step_39303 : ∀ L₀ L₁ g, L₀ ≤ L₁ → 𝒢.aux_sym_8954 X L₀ g → 𝒢.aux_sym_8954 X L₁ g := fun L₀ L₁ g hL hg =>
    (h_step_18731 ℚ 𝒢 a' X L₀).1 X L₁ g (by omega) le_rfl hL hg
  have h_step_27633 : ∀ l, 𝒢.aux_sym_8954 X L (Ψ l) := fun l => (h_step_29522.2 l).1
  have h_step_55217 := (hIB 𝒢 a' X L (card ν + 1) (Fin r) ν v Ψ h_step_47396 hnA (by omega) h_step_41498 h_step_27633).1
  have : Nonempty ν := Fintype.card_pos_iff.mp (by omega)
  have h_step_20187 : 𝒢.z.val ∘ Ψ ≠ 0 := fun h0 =>
    (h_step_29522.2 (Classical.arbitrary ν)).2 (congrFun h0 (Classical.arbitrary ν))
  obtain ⟨hS0, h_step_2030, h_step_41373, h_step_8908⟩ := aux_sym_1232 a' (card ν) h k r J h_step_22507 hn2 hnA aux_sym_1977 hk h_step_54914 h_step_11615 h_step_34892
  have h_step_8519 : 0 ≤ (card ν : ℝ) * h * J + card ν ^ 2 := by
    have : 0 < J := by linarith only [h_step_41373, show (0:ℝ) < card ν ^ 2 by positivity]
    positivity
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
  have step : ∀ j ≤ card ν,
      (∀ i ≤ j, matrixSubmoduleLinIndepDef_3 (𝒢.submoduleListDef_2 v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2)) →
      ¬ 𝒢.expDef_43 a' X (L + aux_sym_4185 a' 6) J f v (J / k) →
      matrixSubmoduleLinIndepDef_3 (𝒢.submoduleListDef_2 v Ψ (j + 1)) ((card ν : ℝ) * h * J + card ν ^ 2) ∧
        𝒢.submoduleListDef_2 v Ψ (j + 1) ≠ ⊤ := by
    intro j hj hS hno
    have hch := fun i : Fin (j + 1) => aux_sym_7773 𝒢 a' X L i ((card ν : ℝ) * h * J + card ν ^ 2)
      (Fin r) ν v Ψ h_step_45356 h_step_16828 (by have := i.isLt; omega) h_step_41498 h_step_27633 (hS i (by have := i.isLt; omega))
    choose N g hgU h_step_24178 h_step_46364 using hch
    let e := Fintype.equivFin (Σ i : Fin (j + 1), Fin (N i))
    let f' : Fin (card (Σ i : Fin (j + 1), Fin (N i))) → 𝒢.K := fun m => g (e.symm m).1 (e.symm m).2
    have hcard : card (Σ i : Fin (j + 1), Fin (N i)) ≤ (j + 1) * (4 * card ν ^ 4) := by
      rw [Fintype.card_sigma]
      calc ∑ i, card (Fin (N i)) ≤ ∑ _i : Fin (j + 1), 4 * card ν ^ 4 :=
            Finset.sum_le_sum fun i _ => (hgU i).1
        _ = (j + 1) * (4 * card ν ^ 4) := by simp
    have h_step_24792 : card (Σ i : Fin (j + 1), Fin (N i)) ≤ 8 * card ν ^ 5 := by
      have aux_sym_755 : (j + 1) * (4 * card ν ^ 4) ≤ (2 * card ν) * (4 * card ν ^ 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have aux_sym_6595 : 2 * card ν * (4 * card ν ^ 4) = 8 * card ν ^ 5 := by ring
      omega
    have h_step_12403 : ∀ x, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a' 5) (Sum.elim f f' x) := by
      rintro (l | m)
      · exact h_step_39303 _ _ _ (by omega) (aux_sym_4697.1.2 l).1
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).1
    have h_step_46149 : ∀ x, 𝒢.z.val (Sum.elim f f' x) ≠ 0 := by
      rintro (l | m)
      · exact (aux_sym_4697.1.2 l).2
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).2
    have h_step_35628 : 0 ≤ J := by linarith only [h_step_41373, show (0 : ℝ) ≤ card ν ^ 2 by positivity]
    have h_step_30302 : 𝒢.AuxNs345 a' X (L + aux_sym_4185 a' 6) J (Sum.elim f f') := by
      refine ⟨⟨?_, fun x => ⟨h_step_39303 _ _ _ (by omega) (h_step_12403 x), h_step_46149 x⟩⟩, ?_⟩
      · rw [Fintype.card_sum, Fintype.card_fin]
        have := aux_sym_4697.1.1
        have : card ν ^ 5 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      · rw [Fintype.sum_sum_type]
        have h1 := aux_sym_4697.2
        have h2 : ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) *
            ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) := by
          calc ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ ∑ _m : Fin (card (Σ i : Fin (j + 1), Fin (N i))),
                ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) :=
                Finset.sum_le_sum fun m _ => h_step_24178 (e.symm m).1 (e.symm m).2
            _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc : (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) ≤ 8 * card ν ^ 5 := by
          exact_mod_cast h_step_24792
        have aux_sym_4786 : (0 : ℝ) ≤ card ν * h * J + card ν ^ 2 + 5 * card ν ^ 3 := by positivity
        have p1 := mul_le_mul_of_nonneg_right hc aux_sym_4786
        have aux_sym_838 : (16 : ℝ) * card ν ^ 6 * (3 * card ν ^ 2) ≤ 16 * card ν ^ 6 * J :=
          mul_le_mul_of_nonneg_left h_step_41373 (by positivity)
        have aux_sym_2364 : (card ν : ℝ) ^ 7 ≤ card ν ^ 8 :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ card ν by omega)) (by norm_num)
        have aux_sym_7726 : (0 : ℝ) ≤ card ν ^ 6 * h * J := by positivity
        have h_step_35583 : (a : ℝ) + 16 * card ν ^ 6 * (h + 1) ≤ a' := by exact_mod_cast ha'
        have h_step_8731 := mul_le_mul_of_nonneg_right h_step_35583 h_step_35628
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
        linarith only [h1, h2, p1, aux_sym_838, aux_sym_2364, aux_sym_7726, h_step_8731]
    have h_step_13954 : ∀ i ≤ j, 𝒢.matrixCardSumDef (Sum.elim f f') v Ψ i := by
      intro i hi
      refine of_derivation_lem_279 𝒢 (g ⟨i, by omega⟩) (Sum.elim f f')
        (fun p => Sum.inr (e ⟨⟨i, by omega⟩, p⟩)) (fun p => ?_) v Ψ i (h_step_46364 ⟨i, by omega⟩)
      simp only [f', Sum.elim_inr]
      rw [Equiv.symm_apply_apply]
    have h_step_29903 : LinearIndependent ℚ (𝒢.aux_sym_6674 v (Sum.elim f f')).row := by
      apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Sum.inl : ι → ι ⊕ _))
      exact hli
    rcases hD (ι ⊕ Fin (card (Σ i : Fin (j + 1), Fin (N i)))) (Fin r) (𝒢.z.val ∘ Sum.elim f f')
      (𝒢.aux_sym_6674 v (Sum.elim f f')) (Real.exp (J / k)) (fun x => h_step_46149 x) h_step_29903 (Real.exp_pos _)
      with h_step_2522 | hSB
    · exact (hno ⟨_, f', h_step_30302, h_step_2522⟩).elim
    have h_step_44322 : ∀ x, Sum.elim f f' x ∈ 𝒢.z.A ∧ 𝒢.z.val (Sum.elim f f' x) ≠ 0 ∧
        ∀ i, v i (Sum.elim f f' x) ∈ 𝒢.z.A := fun x =>
      ⟨(h_step_12403 x).1, h_step_46149 x, fun i => ((h_step_18731 ℚ 𝒢 a' X (L + aux_sym_4185 a' 5)).2.2.2.2.2.1 _ (v i) h_step_50887
        (h_step_12403 x) fun t => h_step_39303 _ _ _ (by omega) (h_step_41498.2 i t)).1⟩
    have h_step_14810 : ∀ ℓ : List (Fin r), ℓ.length ≤ j → ∀ l, derivationListDef_3 v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ hℓ l => (h_step_55217 ℓ (by omega) l).1
    obtain ⟨p, hp, h_step_7039⟩ := h_step_47393 𝒢 j _ (Fin r) ν (Sum.elim f f') v Ψ
      (12 ^ card (Fin r) / Real.exp (J / k)) h_step_44322 h_step_14810 h_step_13954 (by positivity) hcomm h_step_20187 hSB
    have aux_sym_1930 : (card ν : ℝ) ≠ 0 := by exact_mod_cast (show card ν ≠ 0 by omega)
    have aux_sym_5417 : Real.log (card ν * (12 ^ card (Fin r) / Real.exp (J / k))) =
        (Real.log (card ν) + r * Real.log 12) - J / k := by
      rw [Fintype.card_fin, Real.log_mul aux_sym_1930 (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_pow, Real.log_exp]
      ring
    rw [aux_sym_5417] at h_step_7039
    have hm : Module.finrank ℚ (𝒢.submoduleListDef_2 v Ψ (j + 1)) ≤ card ν :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
    have hlh : (Module.finrank ℚ (𝒢.submoduleListDef_2 v Ψ (j + 1)) : ℝ) * logHeight (𝒢.z.val ∘ Ψ) ≤
        card ν * (h * J) := by
      calc _ ≤ (Module.finrank ℚ (𝒢.submoduleListDef_2 v Ψ (j + 1)) : ℝ) * (h * J) :=
            mul_le_mul_of_nonneg_left h_step_5944 (Nat.cast_nonneg _)
        _ ≤ card ν * (h * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    have hpS : (p : ℝ) * (Real.log (card ν) + r * Real.log 12 - J / k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith only [h_step_8908])
    refine ⟨of_submodule_lem_45 h_step_7039 (by linarith only [hlh, hpS]), fun htop => ?_⟩
    have hmn : Module.finrank ℚ (𝒢.submoduleListDef_2 v Ψ (j + 1)) = card ν := by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hp' := hp j₀
    rw [hmn, Fintype.card_fin] at hp'
    have h2p : card ν * (2 * h * k + 1) ≤ 2 * p := by
      have aux_sym_8197 : card ν ≤ 2 * (card ν - j₀ ^ r) := by
        generalize j₀ ^ r = t at aux_sym_1391 ⊢
        omega
      calc card ν * (2 * h * k + 1) ≤ card ν * j₀ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hhk)
        _ ≤ 2 * (card ν - j₀ ^ r) * j₀ := Nat.mul_le_mul_right _ aux_sym_8197
        _ = 2 * ((card ν - j₀ ^ r) * j₀) := by ring
        _ ≤ 2 * p := Nat.mul_le_mul_left _ hp'
    have hnn := le_of_submodule_lem_25 h_step_7039
    rw [hmn] at hnn
    have hnpos : (0 : ℝ) < card ν := by exact_mod_cast (show 0 < card ν by omega)
    have h_step_36309 : (card ν : ℝ) * (2 * h * k + 1) ≤ 2 * p := by exact_mod_cast h2p
    generalize h_step_38171 : Real.log (card ν) + r * Real.log 12 = S at hnn h_step_8908 h_step_2030
    have hc : 0 < J / k - S := by linarith only [h_step_8908]
    have h1 : (p : ℝ) * (J / k - S) ≤ card ν * h * J + card ν ^ 2 := by
      have := mul_le_mul_of_nonneg_left h_step_5944 (Nat.cast_nonneg (card ν))
      linarith only [hnn, this]
    have h3 : (card ν : ℝ) * (2 * h * k + 1) * (J / k - S) ≤ 2 * (card ν * h * J + card ν ^ 2) := by
      have := mul_le_mul_of_nonneg_right h_step_36309 hc.le
      linarith only [this, h1]
    have h4 : (2 * h * k + 1) * (J / k - S) ≤ 2 * h * J + 2 * card ν := by
      have h_step_33036 : (card ν : ℝ) * ((2 * h * k + 1) * (J / k - S)) ≤
          card ν * (2 * h * J + 2 * card ν) := by
        linarith only [h3]
      exact le_of_mul_le_mul_left h_step_33036 hnpos
    have aux_sym_10106 := mul_le_mul_of_nonneg_left h4 h_step_17142.le
    have h_step_27728 : (k : ℝ) * (J / k) = J := by field_simp
    have h5 : (k : ℝ) * ((2 * h * k + 1) * (J / k - S)) =
        (2 * h * k + 1) * (k * (J / k)) - k * (2 * h * k + 1) * S := by
      ring
    rw [h_step_27728] at h5
    linarith only [aux_sym_10106, h5, h_step_2030]
  by_cases hSA : 𝒢.expDef_43 a' X (L + aux_sym_4185 a' 6) J f v (J / k)
  · exact Or.inl hSA
  right
  have aux_sym_10209 : ∀ j ≤ card ν, ∀ i ≤ j,
      matrixSubmoduleLinIndepDef_3 (𝒢.submoduleListDef_2 v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2) ∧ 𝒢.submoduleListDef_2 v Ψ i ≠ ⊤ := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      rw [eq_of_derivation_lem_775]
      exact ⟨submodule_lem_26 h_step_8519, bot_ne_top⟩
    | succ j ih =>
      intro hj i hi
      have IH := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
      · exact IH i (by omega)
      · obtain rfl : i = j + 1 := by omega
        exact step j (by omega) (fun i hi => (IH i hi).1) hSA
  have h1 : 𝒢.submoduleListDef_2 v Ψ 1 ≠ ⊥ := fun h0 => by
    have := mem_of_derivation_lem_55 𝒢 v Ψ
    rw [h0, Submodule.mem_bot] at this
    exact h_step_20187 this
  obtain ⟨j, hj1, hjn, h_step_48016⟩ := aux_lem_33086 (fun j => 𝒢.submoduleListDef_2 v Ψ j)
    (fun i j hij => le_of_derivation_lem_83 𝒢 v Ψ hij) h1
  rw [Module.finrank_fintype_fun_eq_card] at hjn
  obtain ⟨h_step_8969, hTop⟩ := aux_sym_10209 j hjn j le_rfl
  obtain ⟨y, hy0, hsum, hy⟩ := hSR 𝒢 a' X L j _ (Fin r) ν v Ψ h_step_45356 hnA (by omega) (by omega) h_step_41498
    h_step_27633 h_step_8969 h_step_48016 hTop
  refine ⟨y, hy0, hsum, fun l =>
    ⟨h_step_39303 _ _ _ (by omega) (hy l).1, (hy l).2.1.trans ?_, (hy l).2.2⟩⟩
  push_cast
  linarith only [h_step_41373, show (0 : ℝ) ≤ card ν ^ 2 by positivity]

end aux_sym_5167.V.AuxNs1303
