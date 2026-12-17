import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixNeZero
import Proofs.IntermediateField.IntermediateFieldValuationMatrixNeZero3
import Proofs.Matrix.MatrixDetFinsetLe8
import Proofs.NumberField.NumberFieldMvpolyLog6
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open aux_sym_4157 MvPolynomial NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs890.aux_sym_7242
open aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093 (prod_eq_lem_104 aux_le_lem_110)

variable {d : ℕ}

private def aux_sym_2394 (a : Fin (d + 2)) : MvPolynomial (Fin (d + 1)) ℤ := Fin.cases 0 X a

variable (d) in
private def auxDef_20 : MvPolynomial (Fin (d + 1)) ℤ := ∏ p ∈ Finset.univ.offDiag, (aux_sym_2394 p.1 - aux_sym_2394 p.2)

private theorem finset_sum_mem_lem_90 :
    (auxDef_20 d).IsHomogeneous (∑ _ ∈ (Finset.univ : Finset (Fin (d + 2))).offDiag, 1) :=
  have h : ∀ a : Fin (d + 2), (aux_sym_2394 a).IsHomogeneous 1 :=
    Fin.cases (isHomogeneous_zero _ _ _) fun b => isHomogeneous_X _ b
  IsHomogeneous.prod _ _ _ fun p _ => (h p.1).sub (h p.2)

private theorem aeval_eq_lem_41 {F : Type} [CommRing F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) :
    aeval (y ∘ Fin.succ) (auxDef_20 d) = ∏ p ∈ Finset.univ.offDiag, (y p.1 - y p.2) := by
  have h : ∀ a, aeval (y ∘ Fin.succ) (aux_sym_2394 a) = y a := Fin.cases (by simp [aux_sym_2394, h₀]) fun b => by simp [aux_sym_2394]
  simp [auxDef_20, h]

private theorem aux_lem_30483 : aux_sym_388 ((d + 2) * (d + 2) * 2) (auxDef_20 d) := by
  have h : ∀ a : Fin (d + 2), aux_sym_388 1 (aux_sym_2394 a) :=
    Fin.cases (aux_lem_31905 _ Unit 1 1 0 0).2.1 (aux_lem_31905 _ Unit 1 1 0 0).2.2.1
  refine aux_sym_6714 ?_ ((aux_lem_31905 _ _ 2 2 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun p _ => ?_).2
  · simp [Finset.offDiag_card]
  · rw [sub_eq_add_neg]
    exact (aux_lem_31905 _ Unit 1 1 _ _).2.2.2.2.2.1 (h _) ((aux_lem_31905 _ Unit 1 1 _ 0).2.2.2.2.1 (h _))

private theorem aeval_ne_zero_lem_24 (X : AuxNs6477 d) : aeval (X.y ∘ Fin.succ) (auxDef_20 d) ≠ 0 := by
  rw [aeval_eq_lem_41 X.zero]
  exact Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 (X.injective.ne (Finset.mem_offDiag.1 hp).2.2)

private theorem of_aeval_lem_4 (X : AuxNs6477 d) (O : ValuationSubring X.K) (hO : ∀ q : ℚ, (q : X.K) ∈ O) (c : X.K)
    (hx : ∀ i : Fin (d + 1), X.y i.succ / c ∈ O)
    (h : O.valuation (aeval (fun i : Fin (d + 1) => X.y i.succ / c) (auxDef_20 d)) = 1) : X.aux_sym_8606 O := by
  have mem : ∀ a, X.y a / c ∈ O := Fin.cases (by simp [X.zero]) hx
  rw [show (fun i : Fin (d + 1) => X.y i.succ / c) = (fun a => X.y a / c) ∘ Fin.succ from rfl,
    aeval_eq_lem_41 (by simp [X.zero]), map_prod, Finset.prod_eq_one_iff_of_le_one' fun p _ =>
      (O.valuation_le_one_iff _).2 (O.toSubring.sub_mem (mem _) (mem _))] at h
  have hc : O.valuation c = 1 := by simpa [X.zero, X.one] using h (1, 0) (by simp)
  refine ⟨⟨hO, fun a => ?_⟩, fun a b hab => ?_⟩
  · have := (O.valuation_le_one_iff _).2 (mem a)
    rwa [map_div₀, hc, div_one, O.valuation_le_one_iff] at this
  · simpa [← sub_div, hc] using h (a, b) (by simpa using hab)

private theorem mem_of_number_field_place_lem {F : Type} [Field F] [NumberField F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) (h₁ : y 1 = 1)
    (w : FinitePlace F) (b : Fin (d + 1)) (e : ℕ) (h : w (aeval (y ∘ Fin.succ) (auxDef_20 d)) < w (y b.succ) ^ e) :
    w ∈ placeDef_6 y := by
  by_contra hw
  simp only [placeDef_6, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hw
  have one : ∀ i j, i ≠ j → w (y i - y j) = 1 := fun i j hij => le_antisymm
    (by simpa [h₀, h₁] using hw 1 0 i j one_ne_zero) (by simpa [h₀, h₁] using hw i j 1 0 hij)
  have hb : w (y b.succ) = 1 := by simpa [h₀] using one b.succ 0 (Fin.succ_ne_zero b)
  rw [aeval_eq_lem_41 h₀, map_prod, Finset.prod_eq_one fun p hp => one _ _ (Finset.mem_offDiag.1 hp).2.2, hb] at h
  simp at h

private theorem aux_sym_216 (count : AuxNs6103.numberFieldFinrankAevalDef_3) (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (aux_sym_8186 : AuxNs32.AuxNs263 G) (small : auxDef_10424 G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (aux_sym_4057 : aux_sym_6159.aux_sym_5681 e err)
    {g : ℕ} (X : AuxNs6477 d) (hy : X.AuxStruct302 g X.y) : ∃ m : ℕ, 0 < m ∧ ∀ (F : Type) [Field F] [NumberField F]
      (y : Fin (d + 2) → F), Function.Injective y → AuxNs3351 X.y y →
      aux_sym_6190 (e (G^[5] g) (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        primeSum_2 (placeDef_6 y) / finrank ℚ F + err (G^[5] g) m (finrank ℚ F) (Real.log |(discr F : ℝ)|) / m := by
  classical
  obtain ⟨m, j, f, hm, h_step_13601, hgm, hf, hsize, aux_sym_4336⟩ := small g d X hy
  refine ⟨m, hm, fun F _ _ y hinj hspec => ?_⟩
  set P := X.aux_sym_163 finset_sum_mem_lem_90 (aeval_ne_zero_lem_24 X) with h_step_45036
  have hd : d + 2 ≤ G^[0] g := hy.1
  have hP : ∀ i, 2 ≤ i → auxDef_4018 (G^[i] g) P X.index := fun i hi => X.aux_lem_25910 _ _
    ⟨hG.up hd (Nat.zero_le i), fun a => aux_sym_10705 (hG.aux_sym_582 i g) (hy.2 a)⟩ (aux_sym_6714
      (hG.up (hG.aux_sym_351 (hG.aux_sym_351 hd hd) (hG.up (le_trans (by omega) hd) (Nat.zero_le 1))) hi) aux_lem_30483)
  have hm₁ : m + j ≤ G^[1] g := h_step_13601
  have aux_sym_768 := fun {σ : Type} (i : σ) => (aux_lem_31905 σ Unit 1 1 0 0).2.2.1 i
  have aux_sym_4447 := fun {σ : Type} {s : ℕ} {p : MvPolynomial σ ℤ} => (aux_lem_31905 σ Unit s s p 0).2.2.2.2.2.2.2.1
  have aux_sym_1517 := fun {σ : Type} {s t : ℕ} {p q : MvPolynomial σ ℤ} => (aux_lem_31905 σ Unit s t p q).2.2.2.2.2.2.1
  let E : AuxNs1828 := ⟨X.K, Fin X.n, P.x ∘ X.index, (hP 2 le_rfl).2.1⟩
  have hquot : ∀ i, AuxNs6360 (G^[5] g) P.x (P.x i ^ j * f / P.aux_sym_10671 (P.x ∘ X.index) ^ m) := fun i => by
    have hn : X.n ≤ d + 2 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp
    have h₄ : aux_sym_9536 (G (G^[3] g)) E.y (P.x i ^ j * f / P.aux_sym_10671 (P.x ∘ X.index) ^ m) := by
      refine (aux_sym_8186.2.1 E _ (Option (Fin (d + 1)))).1 (fun o => o.elim f P.x) _ ?_
        ⟨MvPolynomial.X (some i) ^ j * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.index c))) ^ m, 1,
          ?_, ?_, by simp, ?_⟩
      · rintro (_ | b)
        · change aux_sym_9536 _ ((X.y ∘ Fin.succ) ∘ X.index) f
          rw [X.aux_eq_lem_1793]
          exact aux_sym_10705 (hG.up (i := 1) le_rfl (by norm_num)) hsize
        · exact (hP 3 (by norm_num)).2.2.1 b
      · refine aux_sym_6714 ?_ (aux_sym_1517 (aux_sym_1517 (aux_sym_4447 (aux_sym_768 _) j) (aux_sym_768 _)) (aux_sym_4447
          ((aux_lem_31905 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => aux_sym_768 _).2 m))
        refine hG.aux_sym_266 (hG.up (le_trans (by omega) hm₁) (by norm_num)) (hG.aux_sym_351 (le_trans (by omega) hm₁) ?_)
        simpa using hG.up (hn.trans hd) (Nat.zero_le 1)
      · exact aux_sym_6714 (Nat.zero_le _) (by simpa using aux_sym_4447 (aux_sym_768 none) 0)
      · simp [prod_eq_lem_104 (X.aux_decl_625 _ (aeval_ne_zero_lem_24 X)), P]
    rw [Function.iterate_succ_apply' G 4]
    rw [← Function.iterate_succ_apply' G 3] at h₄
    exact aux_sym_8186.2.2.2.2.1 E _ _ P.x _ ⟨by simpa [E] using (aux_le_lem_110 (hP 4 (by norm_num))).1,
      by simpa using (aux_le_lem_110 (hP 4 (by norm_num))).2, (hP 4 (by norm_num)).2.2.1⟩ h₄ (P.intermediate_field_fld_3.ge trivial)
  have aux_sym_2075 : ∀ i, aux_sym_6159.aevalDef_11 P m 0 (P.x i ^ j * f) := fun i O b hO hx => by
    obtain ⟨u, hu, hle⟩ := aux_sym_4336 i.succ O hO
    have aux_sym_8036 : auxDef_13294 X.D u ≠ 0 := fun h => by
      simp [AuxNs6477.Le, h, hm.ne', hf, X.aux_ne_zero_lem_22] at hle
    refine ⟨u, by rwa [X.aux_lem_19218], ?_, fun ⟨_, h⟩ => hu (of_aeval_lem_4 X O hO.1 _ hx h)⟩
    rw [X.aux_lem_19218, pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ hle zero_le
  have h₀ : y 0 = 0 := by simpa using hspec (MvPolynomial.X 0) (by simp [X.zero])
  have h₁ : y 1 = 1 := by
    have h := hspec (MvPolynomial.X 1 - 1) (by simp [X.one])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  refine (aux_sym_4057 (G^[5] g) P X.index m 0 (d + 1) _ (fun i => MvPolynomial.X i ^ j) f⁻¹
    ⟨hP 5 (by norm_num), hG.up (hG.aux_sym_266 (i := 1) (by omega) (hG.up (le_trans (by omega) hd) (by norm_num)))
      (by norm_num), hquot⟩ aux_sym_2075
    (fun i => aux_sym_6714 (hG.up (le_trans (by omega) hm₁) (by norm_num)) (aux_sym_4447 (aux_sym_768 i) j))
    (fun i => by simp [mul_comm, hf]) F (y ∘ Fin.succ)
    (fun p hp => by simpa [aeval_rename] using hspec (rename Fin.succ p) (by rwa [aeval_rename]))).imp
    (by rw [X.aux_eq_lem_1793]; exact id) fun h => ?_
  have htail : logHeight (y ∘ Fin.succ) = logHeight y := by
    rw [← logHeight_cons_zero]
    congr 1
    exact funext (Fin.cases h₀.symm fun _ => rfl)
  have aux_sym_5406 : logHeight (fun i => aeval (y ∘ Fin.succ) (MvPolynomial.X i ^ j : MvPolynomial (Fin (d + 1)) ℤ)) =
      j * logHeight y := by
    rw [← htail, ← logHeight_pow]
    congr 1
    ext i
    simp
  have hr : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_step_40890 : P.logSumDef_13 (y ∘ Fin.succ) ≤ primeSum_2 (placeDef_6 y) / finrank ℚ F := by
    rw [(count P F _).1]
    refine div_le_div_of_nonneg_right ((aux_sym_10018.1 F {w | AuxNs6103.numberFieldPlaceAevalDef_2 P (y ∘ Fin.succ) w} _).2
      (aux_sym_10018.2.1 F _ y hinj) fun w hw => ?_) hr.le
    obtain ⟨b, hb⟩ := hw 0
    exact mem_of_number_field_place_lem h₀ h₁ w b _ hb
  rw [aux_sym_5406, htail, mul_div_assoc] at h
  have ht : 0 ≤ logHeight y / finrank ℚ F := div_nonneg (logHeight_nonneg y) hr.le
  generalize logHeight y / finrank ℚ F = t at h ht
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hj : m * (1 - 1 / (g + 1) : ℝ) ≤ j := by
    have : (g : ℝ) * m ≤ (g + 1) * j := by exact_mod_cast hgm
    rw [one_sub_div hg.ne', ← mul_div_assoc, div_le_iff₀ hg]
    linarith
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ m * (1 / (g + 1)) :=
    (one_div_le_one_div_of_le hg (by exact_mod_cast Nat.succ_le_succ (hG.aux_sym_582 5 g))).trans
      (le_mul_of_one_le_left (by positivity) hm')
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), show (2 / (g + 1) : ℝ) = 2 * (1 / (g + 1)) by ring]
  have a₁ := mul_le_mul_of_nonneg_right hj ht
  have a₂ := mul_le_mul_of_nonneg_right hε ht
  have a₃ := mul_le_mul_of_nonneg_left h_step_40890 (zero_le_one.trans hm')
  push_cast at h
  nlinarith

theorem aux_lem_17014 : auxDef_5263 := by
  intro count aux_sym_10018 G₀ G G' le hL aux_sym_8186 small
  have hG := hL.1
  refine ⟨fun v g d X hy F _ _ y hinj hspec => ?_, fun v g d X hy F _ _ y hinj hspec => ?_⟩ <;>
    obtain ⟨m, hm, h⟩ := aux_sym_216 count aux_sym_10018 hG aux_sym_8186 small v X hy <;>
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  · have hb : G₀ (G^[5] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := (le _).trans (hL.le (hG.aux_le_lem_6 (hG.aux_sym_266
      (hG.aux_sym_3857 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.aux_sym_582 5 _)))) (by norm_num))
    refine (h F y hinj hspec).imp (aux_lem_7501 hb) fun h => h.trans (add_le_add le_rfl ?_)
    rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
    exact add_le_add le_rfl ((div_le_self (by positivity) hm').trans (Nat.cast_le.2 hb))
  · have hb : G₀ (G^[5] g) ≤ G' g := (le _).trans (hL.le (hG.aux_le_lem_6 le_rfl) (by norm_num))
    refine (h F y hinj hspec).imp (aux_lem_7501 hb) fun h => h.trans (add_le_add le_rfl ?_)
    have h_step_39855 := log_le_lem_384 F
    have hr : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
    refine (div_le_self (by positivity) hm').trans ?_
    exact mul_le_mul (Nat.cast_le.2 hb) (add_le_add le_rfl (pow_le_pow_right₀ hr hb)) (by positivity) (by positivity)

end aux_sym_5167.aux_sym_7962.AuxNs2938
