import Proofs.NumberField.NumberFieldPlaceMvpoly13
import Proofs.MvPolynomial.MvpolyMatrixDetLe22

noncomputable section
namespace aux_sym_5167.AuxNs395
open NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_5167.V.AuxNs417 AuxNs2565
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open System
open aux_sym_5167.V.AuxNs391.MvpolyMatrixNs42
open Fintype (card)

private def aux_sym_7565 {n : ℕ} : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl

private theorem aux_injective_lem_254 {n : ℕ} : Function.Injective (aux_sym_7565 (n := n)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [aux_sym_7565]

private def aux_sym_6358 {n : ℕ} {F : Type} (y : Option (Fin n) → F) : Fin n ⊕ Unit → F :=
  Sum.elim (y ∘ some) fun _ => y none

private theorem eq_of_option_lem_4 {n : ℕ} {F : Type} (y : Option (Fin n) → F) :
    aux_sym_6358 y ∘ aux_sym_7565 = y := by
  funext o
  cases o <;> rfl

private theorem eq_of_number_field_option_lem {n : ℕ} {F : Type} [Field F] [NumberField F]
    (y : Option (Fin n) → F) :
    logHeight (aux_sym_6358 y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : aux_sym_6358 y = y ∘ Sum.elim some fun _ => none := by
      funext l
      cases l <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  · conv_lhs => rw [← eq_of_option_lem_4 y]
    exact logHeight_comp_le _ _

private theorem iff_of_mvpoly_lem_2 {ι : Type} (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

private def mvpolyOptionDef_25 {n N : ℕ} (Φ : MvPolynomial (Option (Fin n)) ℤ)
    (hΦ : Φ.IsHomogeneous N) : System where
  σ := Fin n
  ν := Unit
  B := Unit
  β := fun _ => ()
  ρ := fun _ => rename aux_sym_7565 Φ
  homogeneous := fun _ =>
    ⟨fun _ => N, (iff_of_mvpoly_lem_2 _ _).mpr hΦ.rename_isHomogeneous⟩

private def auxDef_1283 {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def optionDef_82 {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem matrix_det_eq_of_option_lem {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => auxDef_1283 w s (optionDef_82 o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => auxDef_1283 w s (optionDef_82 none t)) = 1 := by
      ext s t; simp [auxDef_1283, optionDef_82, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => auxDef_1283 w s' (optionDef_82 (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [auxDef_1283, optionDef_82, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [auxDef_1283, optionDef_82, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

private theorem mvpoly_aeval_of_option_lem_3 {n N : ℕ} {F : Type} [Field F]
    {Φ : MvPolynomial (Option (Fin n)) ℤ}
    (hΦ : Φ.IsHomogeneous N) (y : Option (Fin n) → F) (hy : aeval y Φ = 0)
    (h0 : aeval y (pderiv none Φ) ≠ 0) :
    (mvpolyOptionDef_25 Φ hΦ).AuxNs327 (aux_sym_6358 y)
      (auxDef_1283 fun s => -aeval y (pderiv (some s) Φ) / aeval y (pderiv none Φ)) := by
  have aux_sym_2511 : ∀ o, aeval (aux_sym_6358 y) (pderiv (aux_sym_7565 o) (rename aux_sym_7565 Φ)) =
      aeval y (pderiv o Φ) := by
    intro o
    rw [pderiv_rename aux_injective_lem_254, aeval_rename, eq_of_option_lem_4]
  refine ⟨fun _ => ?_, ?_, fun _ _ => rfl, fun (s : Fin n) _ => ?_⟩
  · change aeval (aux_sym_6358 y) (rename aux_sym_7565 Φ) = 0
    rw [aeval_rename, eq_of_option_lem_4, hy]
  · change (Matrix.of fun (_ _ : Unit) =>
      aeval (aux_sym_6358 y) (pderiv (Sum.inr ()) (rename aux_sym_7565 Φ))).det ≠ 0
    rw [Matrix.det_unique, Matrix.of_apply]
    exact (aux_sym_2511 none).trans_ne h0
  · change ∑ l : Fin n ⊕ Unit, auxDef_1283 _ s l *
      aeval (aux_sym_6358 y) (pderiv l (rename aux_sym_7565 Φ)) = 0
    rw [Fintype.sum_sum_type]
    simp only [auxDef_1283, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    rw [show (Sum.inl s : Fin n ⊕ Unit) = aux_sym_7565 (some s) from rfl, aux_sym_2511,
      show (Sum.inr default : Fin n ⊕ Unit) = aux_sym_7565 none from rfl, aux_sym_2511]
    field_simp
    ring

private theorem option_eq_zero_of_number_field_lem {n : ℕ} {F : Type} [Field F] [NumberField F] :
    logHeight (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) = 0 := by
  have h := logHeight_pow (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) 2
  have hsq : (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) ^ 2 = 1 := by
    funext o
    cases o <;> simp
  rw [hsq, logHeight_one] at h
  push_cast at h
  linarith

private theorem aeval_eq_of_mvpoly_lem_188 {ι F : Type} [Field F] {φ : MvPolynomial ι ℤ}
    {D : ℕ} (hφ : φ.IsHomogeneous D) (t : F) (z : ι → F) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem le_of_number_field_lem_47 (aux_sym_8186 : numberFieldDef_42) (B : ℕ) (F : Type) [Field F]
    [NumberField F] : 0 ≤ auxDef_26 B F := by
  obtain ⟨h1, h2, -⟩ := (aux_sym_8186 F).2 B
  rw [h2]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem le_of_number_field_lem_127 (aux_sym_8186 : numberFieldDef_42) (A B : ℕ) (F : Type) [Field F]
    [NumberField F] : auxDef_26 A F + B ≤ auxDef_26 (A + B + 1) F := by
  obtain ⟨hA1, hA, h_step_5902⟩ := (aux_sym_8186 F).2 A
  obtain ⟨aux_sym_9197, hC, -⟩ := (aux_sym_8186 F).2 (A + B + 1)
  have hmono := h_step_5902 (A + B + 1) (by omega)
  rw [hA, hC]
  push_cast
  have h1 : (A : ℝ) * numberFieldFinrankLogDef_10 A F ≤ A * numberFieldFinrankLogDef_10 (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  have h2 : ((B : ℝ) + 1) * 1 ≤ (B + 1) * numberFieldFinrankLogDef_10 (A + B + 1) F :=
    mul_le_mul_of_nonneg_left aux_sym_9197 (by positivity)
  nlinarith

theorem aux_lem_27933 : auxDef_4948 := by
  intro aux_sym_8186 E G hG aux_sym_7738 quot g n N Φ hn hΦ hb F _ _ x hx h0
  classical
  change (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
      aux_sym_388 (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) H ∧ aeval (x ∘ some) H = 0) ∨
    logHeight (fun i => aeval x (pderiv i Φ)) ≤
      (n + 1 / 2) * logHeight x + finrank ℚ F * auxDef_26 (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) F
  set g' := 4 * (g + 1) ^ 2 with hg'
  have aux_sym_8602 := logHeight_nonneg x
  have aux_sym_9176 : (0 : ℝ) ≤ finrank ℚ F * auxDef_26 (E g' + G (g + 1) + 1) F :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_number_field_lem_47 aux_sym_8186 _ F)
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · right
    have : Subsingleton (Option (Fin 0)) :=
      ⟨by rintro (_ | ⟨⟨_, h⟩⟩) (_ | ⟨⟨_, h'⟩⟩) <;> first | rfl | omega⟩
    rw [logHeight_eq_zero_of_subsingleton]
    push_cast at aux_sym_9176 ⊢
    nlinarith
  by_cases hz : ∃ s, x (some s) = 0
  · obtain ⟨s, hs⟩ := hz
    left
    exact ⟨X s, 1, X_ne_zero s, isHomogeneous_X ℤ s, mvpoly_lem_226 (by omega) s, by simp [hs]⟩
  push Not at hz
  set s₀ : Fin n := ⟨0, hnpos⟩ with hs₀
  set t : F := (x (some s₀))⁻¹ with ht
  have aux_sym_9449 : t ≠ 0 := inv_ne_zero (hz s₀)
  set y : Option (Fin n) → F := t • x with hy
  have hyΦ : aeval y Φ = 0 := by rw [hy, aeval_eq_of_mvpoly_lem_188 hΦ, hx, mul_zero]
  have h_step_46940 : ∀ i, aeval y (pderiv i Φ) = t ^ (N - 1) * aeval x (pderiv i Φ) := fun i =>
    aeval_eq_of_mvpoly_lem_188 hΦ.pderiv t x
  have h_step_15993 : aeval y (pderiv none Φ) ≠ 0 := by
    rw [h_step_46940]
    exact mul_ne_zero (pow_ne_zero _ aux_sym_9449) h0
  have hy1 : y (some s₀) = 1 := by
    simp only [hy, Pi.smul_apply, smul_eq_mul, ht]
    exact inv_mul_cancel₀ (hz s₀)
  have hyz : ∀ s, y (some s) ≠ 0 := fun s => by
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero aux_sym_9449 (hz s)
  have h_step_31858 : logHeight (fun i => aeval x (pderiv i Φ)) =
      logHeight (fun i => aeval y (pderiv i Φ)) := by
    have : (fun i => aeval y (pderiv i Φ)) = t ^ (N - 1) • fun i => aeval x (pderiv i Φ) := by
      funext i
      rw [h_step_46940, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ aux_sym_9449)]
  have h_step_16264 : logHeight y = logHeight x := logHeight_smul_eq_logHeight x aux_sym_9449
  set c := aeval y (pderiv none Φ) with hc
  set w : Fin n → F := fun s => -aeval y (pderiv (some s) Φ) / c with hw
  set S := mvpolyOptionDef_25 Φ hΦ with hS
  set x' := aux_sym_6358 y with hx'
  let lead : S.B → S.σ := fun _ => s₀
  have hl : S.auxDef_12805 lead := fun _ => rfl
  have hyp : S.AuxNs327 x' (auxDef_1283 w) := mvpoly_aeval_of_option_lem_3 hΦ y hyΦ h_step_15993
  have hN : S.auxDef_3065 lead x' := ⟨fun s => hyz s, fun _ => hy1⟩
  have h_step_31628 : card (S.σ ⊕ S.ν) = n + 1 := by
    change card (Fin n ⊕ Unit) = n + 1
    simp
  obtain ⟨a, b, ha, hb', aux_sym_7039⟩ := aux_sym_7738 S lead hl F x' (auxDef_1283 w) hyp hN
  have aux_sym_10764 : logHeight (fun i => aeval y (pderiv i Φ)) ≤
      logHeight (S.aux_decl_650 (auxDef_1283 w)) := by
    have hgy : (fun i => aeval y (pderiv i Φ)) = c • ((fun o : Option (Fin n) =>
        o.elim (1 : F) fun _ => -1) * fun o =>
          (Matrix.of fun s t => auxDef_1283 w s (optionDef_82 o t)).det) := by
      funext o
      cases o with
      | none => simp [matrix_det_eq_of_option_lem, hc]
      | some s =>
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, matrix_det_eq_of_option_lem, Option.elim_some,
          hw]
        field_simp
    rw [hgy, logHeight_smul_eq_logHeight _ h_step_15993]
    refine (logHeight_mul_le _ _).trans ?_
    rw [option_eq_zero_of_number_field_lem, zero_add]
    exact logHeight_comp_le (fun o => (⟨optionDef_82 o, rfl⟩ :
      {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl})) (S.aux_decl_650 (auxDef_1283 w))
  have h_step_8435 : ∀ β', numberFieldDef_113 S.β x' β' = logHeight x' := fun β' =>
    logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim (α := Unit) _ _) x'
  have aux_sym_3753 : ∀ l, logHeight₁ (x' l) ≤ logHeight x' := fun l => by
    rw [logHeight₁_eq_logHeight]
    have : (![x' l, 1] : Fin 2 → F) = x' ∘ ![l, Sum.inl s₀] := by
      funext i
      fin_cases i
      · rfl
      · exact hy1.symm
    rw [this]
    exact logHeight_comp_le _ _
  have h_step_46164 : logHeight x' = logHeight x := (eq_of_number_field_option_lem y).trans h_step_16264
  set e := auxDef_8010 S lead with he
  have hg2 : 2 ≤ g' := by nlinarith
  have hcard : card (S.aux_sym_311 lead ⊕ (aux_sym_8496 S lead ⊕ S.ν)) +
      card ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3) ≤ g' := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, h_step_31628]
    nlinarith
  have hgg : g ≤ 2 ^ 2 ^ g' :=
    (show g ≤ g' by nlinarith).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))
  have hρ : ∀ i, aux_sym_388 (2 ^ 2 ^ g') (aux_sym_3602 S lead i) := by
    rintro (s | i)
    · exact mvpoly_lem_255 Nat.one_le_two_pow _
    · exact aux_sym_10023 e.injective (aux_sym_10023 aux_injective_lem_254 (aux_sym_6714 hb hgg))
  rcases quot g' (S.aux_sym_311 lead) (aux_sym_8496 S lead ⊕ S.ν) ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3)
    (aux_sym_3602 S lead) (mvpolyDef_329 e x') (mvpolyDef_324 e x') hcard hρ (aux_lem_3187 hg2 e x') F
    (x' ∘ e.symm) (fun s => auxDef_1283 w s.1 ∘ e.symm) (auxDef_14121 x')
    (auxDef_561 x' fun s => auxDef_1283 w s.1)
    (aux_lem_16354 S lead x' (auxDef_1283 w) hyp hN) (aeval_ne_zero_lem_10 e x')
    (fun s => mvpoly_aeval_lem_22 e x' _ s) with hex | hfr
  ·
    left
    obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hex
    have hE : E g' ≤ E g' + G (g + 1) + 1 := by omega
    let H' : MvPolynomial {s : Fin n // s₀ ≠ s} ℤ := H
    set P : MvPolynomial (Fin n) ℤ := rename Subtype.val H' with hP
    have h_step_35345 := of_mvpoly_lem_171 s₀ P
    refine ⟨mvpolySumDef_27 s₀ P, P.totalDegree,
      ne_zero_of_mvpoly_lem_17 s₀ (fun s hs h => hs h.symm) h_step_8519, h_step_35345, ?_, ?_⟩
    · refine ⟨h_step_35345.totalDegree_le.trans ((totalDegree_rename_le _ _).trans (h_step_53716.1.trans hE)), ?_⟩
      exact (coeff_sum_le_of_mvpoly_lem_6 s₀ P).trans
        ((coeff_sum_mem_of_mvpoly_lem_8 Subtype.val_injective H').le.trans
          (h_step_53716.2.trans (Nat.pow_le_pow_right (by norm_num) hE)))
    · have hyv : aeval (y ∘ some) (mvpolySumDef_27 s₀ P) = 0 := by
        rw [aeval_eq_of_mvpoly_lem_54 s₀ P _ hy1, hP, aeval_rename]
        have h_step_31574 : (y ∘ some) ∘ (Subtype.val : {s : Fin n // s₀ ≠ s} → Fin n) =
            (x' ∘ e.symm) ∘ Sum.inl := by
          funext s
          exact (congrArg x' (aux_eq_lem_10089 S lead s)).symm
        rw [h_step_31574]
        exact h_step_39941
      have aux_sym_9897 := aeval_eq_of_mvpoly_lem_188 h_step_35345 t (x ∘ some)
      rw [show t • (x ∘ some) = y ∘ some from rfl, hyv] at aux_sym_9897
      exact (mul_eq_zero.mp aux_sym_9897.symm).resolve_left (pow_ne_zero _ aux_sym_9449)
  · right
    let idx : S.Frame → S.aux_sym_311 lead → (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3 :=
      fun k t => (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)
    have aux_sym_6822 : aux_sym_5267 (S.matrixDetDef_8 lead x' (auxDef_1283 w)) (S.aux_sym_8902 lead x') a b ≤
        (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) + finrank ℚ F * auxDef_26 (E g') F :=
      hfr (fun v => idx (a v)) (fun v => idx (b v)) ha hb'
    have hsum : ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ (n + 1 : ℝ) * logHeight x' := by
      calc ∑ l, logHeight₁ ((x' ∘ e.symm) l) = ∑ l, logHeight₁ (x' l) :=
            Equiv.sum_comp e.symm fun l => logHeight₁ (x' l)
        _ ≤ ∑ _l : S.σ ⊕ S.ν, logHeight x' := Finset.sum_le_sum fun l _ => aux_sym_3753 l
        _ = (n + 1 : ℝ) * logHeight x' := by
            rw [Finset.sum_const, Finset.card_univ, h_step_31628, nsmul_eq_mul]
            push_cast
            ring
    have h_step_13186 : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε : (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ 1 / 2 * logHeight x' := by
      have hgn : (2 * (n + 1) : ℝ) ≤ g' + 1 := by
        exact_mod_cast (by nlinarith : 2 * (n + 1) ≤ g' + 1)
      calc (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l)
          ≤ 1 / (g' + 1) * ((n + 1 : ℝ) * logHeight x') :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n + 1) / (g' + 1) * logHeight x' := by ring
        _ ≤ 1 / 2 * logHeight x' := by
            refine mul_le_mul_of_nonneg_right ?_ h_step_13186
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have h_step_1782 : ∑ s, numberFieldDef_113 S.β x' (S.β (.inl s)) = n * logHeight x' := by
      simp only [h_step_8435, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact_mod_cast Fintype.card_fin n
    have aux_sym_4939 : (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G (g + 1) * finrank ℚ F := by
      rw [h_step_31628]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG (by omega)) (Nat.cast_nonneg _)
    have h_step_16030 : (finrank ℚ F : ℝ) * auxDef_26 (E g') F + G (g + 1) * finrank ℚ F ≤
        finrank ℚ F * auxDef_26 (E g' + G (g + 1) + 1) F := by
      have := mul_le_mul_of_nonneg_left (le_of_number_field_lem_127 aux_sym_8186 (E g') (G (g + 1)) F)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)
      nlinarith
    rw [h_step_31858]
    rw [h_step_1782, h_step_46164] at aux_sym_7039
    rw [h_step_46164] at hε
    linarith

end aux_sym_5167.AuxNs395
