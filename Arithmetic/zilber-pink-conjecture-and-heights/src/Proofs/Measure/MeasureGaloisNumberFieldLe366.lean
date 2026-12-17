module
public import Proofs.Measure.MeasureGaloisNumberField354
public import Proofs.Measure.MeasureGaloisNumberField263
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasureZmodNnrealLe14
public import Proofs.Measure.MeasureGaloisNumberField315
public import Proofs.ZMod.Zmod2
public import Proofs.Measure.MeasureIntegrableGaloisEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq146

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs503.AuxNs5251
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

namespace MeasureGaloisNs159

theorem aux_le_lem_1465 {d aux_sym_9065 G e : ℝ} (hd : 1 ≤ d) (h_step_21523 : d ≤ G) (hc1 : 1 ≤ aux_sym_9065) (aux_sym_4071 : aux_sym_9065 ≤ G) (hG : 100 ≤ G)
    (he : 0 < e) (he1 : e ≤ 1) :
    d * (8 * (d * (G + 2)) * d ^ 3 * (d * G + aux_sym_9065 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) /
      e ^ 3 ≤ (G / e) ^ 20 := by
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_6653 : 0 < d := by linarith
  have hS0 : 0 < d * (G + 2) := by positivity
  have hS : d * (G + 2) ≤ 2 * G ^ 2 := by nlinarith
  have hx0 : 0 < 2 * (d * (G + 2)) / e := by positivity
  have hx1 : 1 ≤ 2 * (d * (G + 2)) / e := by
    rw [le_div_iff₀ he]; nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * (d * (G + 2)) / e) := Real.log_nonneg hx1
  have aux_sym_5417 : Real.log (2 * (d * (G + 2)) / e) ≤ 4 * G ^ 2 / e := by
    have h1 := Real.log_le_sub_one_of_pos hx0
    have h2 : 2 * (d * (G + 2)) / e ≤ 4 * G ^ 2 / e := by
      apply div_le_div_of_nonneg_right _ he.le; linarith
    linarith
  have h_step_35702 : G * G ≤ G ^ 6 := by
    calc G * G = G ^ 2 := by ring
      _ ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have aux_sym_9153 : G ^ 6 ≤ G ^ 6 / e := le_div_self (by positivity) he he1
  have hI0 : 0 ≤ d * G + aux_sym_9065 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) := by
    have : 0 ≤ aux_sym_9065 * d * (d * (G + 2)) := by positivity
    have := mul_nonneg this h_step_46413
    nlinarith
  have hI : d * G + aux_sym_9065 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤ 9 * G ^ 6 / e := by
    have h1 : aux_sym_9065 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤
        G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) := by
      apply mul_le_mul _ aux_sym_5417 h_step_46413 (by positivity)
      apply mul_le_mul _ hS hS0.le (by positivity)
      exact mul_le_mul aux_sym_4071 h_step_21523 aux_sym_6653.le (by linarith)
    have h2 : G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 8 * (G ^ 6 / e) := by ring
    have h3 : d * G ≤ G * G := mul_le_mul_of_nonneg_right h_step_21523 h_step_41509.le
    have h4 : 9 * G ^ 6 / e = 9 * (G ^ 6 / e) := by ring
    rw [h4]; linarith
  have hA : d * (8 * (d * (G + 2)) * d ^ 3 *
      (d * G + aux_sym_9065 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) ≤
      G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) := by
    apply mul_le_mul h_step_21523 _ (by positivity) h_step_41509.le
    apply mul_le_mul _ hI hI0 (by positivity)
    apply mul_le_mul _ (pow_le_pow_left₀ aux_sym_6653.le h_step_21523 3) (by positivity) (by positivity)
    linarith
  have hB : G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 = 144 * G ^ 12 / e ^ 4 := by
    field_simp; ring
  have h_step_31010 : (144 : ℝ) ≤ G ^ 8 := by
    calc (144 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have hC : 144 * G ^ 12 ≤ G ^ 20 := by
    calc 144 * G ^ 12 ≤ G ^ 8 * G ^ 12 := mul_le_mul_of_nonneg_right h_step_31010 (by positivity)
      _ = G ^ 20 := by ring
  have h_step_50953 : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  calc _ ≤ G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hA (by positivity)
    _ = 144 * G ^ 12 / e ^ 4 := hB
    _ ≤ G ^ 20 / e ^ 4 := div_le_div_of_nonneg_right hC (by positivity)
    _ ≤ G ^ 20 / e ^ 20 := div_le_div_of_nonneg_left (by positivity) (by positivity) h_step_50953
    _ = (G / e) ^ 20 := (div_pow G e 20).symm

theorem aux_lem_26925 (n : ℕ) : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem eq_zero_of_zmod_lem_15 (aux_sym_6643 : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (n : ℕ) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    (hE : AuxNs2909 E) : aux_sym_6643.aux_decl_194 P n 0 E = 0 := by
  unfold aux_sym_9833.AuxNs1686.aux_decl_194
  split_ifs with h7
  · have h := aux_sym_9833.Cone.aux_lem_17964 (aux_sym_6643.sys P h7) (aux_lem_26925 n) 0 hE
    rw [zero_smul] at h
    rw [h, Core.eq_of_nnreal_lem_250]
    exact aux_sym_10020.zero_smul' _
  · rfl

theorem eq_zero_of_finset_lem_21 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (s : Finset σ) :
    aux_sym_4518 s (fun _ => (0 : X)) = 0 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, aux_sym_4274]

theorem finset_eq_zero_lem_10 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (u : σ → X) :
    aux_sym_4518 (∅ : Finset σ) u = 0 := by
  unfold aux_sym_4518
  simp

end MeasureGaloisNs159

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

open Classical in
theorem alg_hom_zmod_le_of_nnreal_lem_3 {sc : AuxStruct286} {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ aux_sym_4525, a i = 0)
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc i.1.2 (aux_sym_4014 i.1.1) (a i.1)) (hc : w.aux_sym_9065 ≤ sc.T) (γ : ν)
    {X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 X) :
    ∃ P ∈ sc.ω.S, ∃ E : (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun o τ' => E τ' o) ∧
      |aux_sym_2804 (w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X) - aux_sym_2804 (aux_sym_4518 (Finset.univ.filter fun τ' => (γ, τ') ∈ aux_sym_4525)
        fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  have he0 := sc.aux_sym_1729
  have h_step_49552 := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_33604 : 0 ≤ 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T :=
    mul_nonneg (mul_nonneg (by positivity) he0.le) aux_sym_4786.le
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.aux_sym_7409]; norm_num)
  by_cases aux_sym_8036 : ∃ τ₀, (γ, τ₀) ∈ aux_sym_4525
  swap
  · push_neg at aux_sym_8036
    obtain ⟨aux_sym_5432, -, -, h_step_4308, -⟩ := aux_lem_31689 ((L ≃ₐ[ℚ] L) → ZMod ((P₀ : ℕ) ^ sc.n)) ∅
    refine ⟨P₀, hP₀, fun τ' o => aux_sym_5432 o τ', h_step_4308, ?_⟩
    have h1 : w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X = 0 := by
      unfold AuxNs1686.algHomNnrealFinsetDef_3
      rw [show (fun τ' => if h : (γ, τ') ∈ aux_sym_4525 then (J ⟨(γ, τ'), h⟩).Y X else 0) = fun _ => 0 from
        funext fun τ' => dif_neg (aux_sym_8036 τ')]
      exact MeasureGaloisNs159.eq_zero_of_finset_lem_21 _
    have h2 : (Finset.univ.filter fun τ' => (γ, τ') ∈ aux_sym_4525) = ∅ := by
      ext τ'; simp [aux_sym_8036 τ']
    rw [h1, h2, MeasureGaloisNs159.finset_eq_zero_lem_10]
    simpa [aux_sym_2804] using h_step_33604
  obtain ⟨τ₀, h₀⟩ := aux_sym_8036
  have hω : w.AuxStruct101 sc.ω := (J ⟨(γ, τ₀), h₀⟩).aux_sym_1790
  have h_step_15793 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, w.finrank_card_eq_lem]; exact IsGalois.card_aut_eq_finrank ℚ L
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have h_step_14050 : sc.e * sc.T ≤ 1 := by
    have := sc.aux_sym_2272; rw [le_div_iff₀ aux_sym_4786] at this; linarith
  have he1 : sc.e ≤ 1 / 100 := by nlinarith
  have h_step_13020 := sc.aux_sym_10381
  have h_step_4345 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ aux_sym_4786]; nlinarith
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ sc.e / sc.T := pow_le_of_le_one h2 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := h1
  have h_step_33477 : (2 : ℝ) ≤ sc.Y := by
    have h := (sc.aux_sym_7862 P₀ hP₀).2
    have h2 : (2 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast P₀.2.two_le
    linarith
  have h_step_29079 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_step_24901 := (J ⟨(γ, τ₀), h₀⟩).hat
  have h_step_7959 := (J ⟨(γ, τ₀), h₀⟩).log_fld_15
  have aux_sym_2439 : (0 : ℝ) ≤ (aux_sym_4014 γ : ℝ) := Nat.cast_nonneg _
  have h_step_40633 : (8 : ℝ) ≤ (aux_sym_4014 γ : ℝ) := by
    have : 10 ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by nlinarith
    nlinarith
  have h_step_11388 : 2 ≤ Real.log (aux_sym_4014 γ : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hde : (Fintype.card w.D : ℝ) * sc.e ≤ 1 / 2 := by
    have : (Fintype.card w.D : ℝ) * 2 ≤ sc.T := by nlinarith
    nlinarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun τ' => if h : (γ, τ') ∈ aux_sym_4525 then (J ⟨(γ, τ'), h⟩).Y X else 0
  have aux_sym_2101 : w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X = aux_sym_4518 Finset.univ x := rfl
  have h_step_41509 : (0 : ℝ) ≤ sc.G := by linarith
  have hx0 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i).aux_sym_181 = 0 := by
    intro i _
    by_cases h : (γ, i) ∈ aux_sym_4525
    · simp only [x, dif_pos h]; exact AuxNs1686.AuxStruct96.aux_sym_181 w (J ⟨(γ, i), h⟩).toAuxStruct96 hX
    · simp only [x, dif_neg h]; exact aux_sym_6440.aux_sym_8397
  have hxA : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), w.aux_sym_49 (x i) sc.G sc.G sc.e := by
    intro i _
    by_cases h : (γ, i) ∈ aux_sym_4525
    · simp only [x, dif_pos h]; exact (J ⟨(γ, i), h⟩).approx X hX
    · simp only [x, dif_neg h]
      exact ⟨0, MeasureIntegrableNs25.mono MeasureIntegrableNs25.aux_sym_256 h_step_41509 h_step_41509, by simp; exact he0.le⟩
  have hΛ := MeasureGaloisNs159.aux_le_lem_1465 aux_sym_1538 (hdc.trans (hc.trans h_step_13020)) (aux_sym_1538.trans hdc) (hc.trans h_step_13020)
    (h_step_49552.trans h_step_13020) he0 (by linarith)
  obtain ⟨-, hcomm⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := Fintype.card w.D)
    (by rw [Finset.card_univ, h_step_15793]) w.card_le_lem_2 x (fun _ => 1) sc.ω hω hx0 hxA (fun _ _ => le_rfl)
    (by linarith) h_step_41509 he0 (by linarith) he0 rfl (hΛ.trans sc.fld_1990)
  have hn : ∀ τ' ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ aux_sym_4525), sc.ω.AuxNs6603 sc.e fun P =>
      ∀ h : (γ, τ') ∈ aux_sym_4525, ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        w.AuxNs4512 P sc.n sc.τ E (fun o => aux_sym_1850 (w.aux_decl_33 τ') (X o)) →
          dist (w.aux_sym_27 P ((J ⟨(γ, τ'), h⟩).Y X)) (w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) E) ≤ sc.e := by
    intro τ' hτ'
    have h := (Finset.mem_filter.1 hτ').2
    exact AuxNs26.AuxNs6603.mono _ ((J ⟨(γ, τ'), h⟩).names X hX) le_rfl fun P _ hP _ E hE => hP E hE
  have h_step_33781 := sc.ω.mem_of_finset_lem_74 _ (fun _ => sc.e) _ hn
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 _ h_step_33781 hcomm
  have h_step_17849 : ((Finset.univ.filter fun τ' => (γ, τ') ∈ aux_sym_4525).card : ℝ) ≤ Fintype.card w.D := by
    rw [← h_step_15793]; exact_mod_cast Finset.card_filter_le _ _
  have h_step_29987 : ∑ h_step_14530 ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ aux_sym_4525), sc.e + sc.e < 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right h_step_17849 he0.le
    linarith
  obtain ⟨P, h_step_32314, h_step_43576, hPc⟩ := AuxNs26.AuxNs6603.exists _ aux_sym_3246 h_step_29987
  simp only [one_smul] at hPc
  have h_step_26850 : P ∈ w.aux_sym_5458 := hω (Finset.mem_coe.2 h_step_32314)
  have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_32314).2
  have h_step_29634 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _
  have h_step_9267 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ (aux_sym_4014 γ : ℝ) / 10 := by nlinarith
  have hPQ : (P : ℕ) ^ sc.n ≤ aux_sym_4014 γ := by
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (aux_sym_4014 γ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h_step_27044 : (0 : ℝ) < (aux_sym_4014 γ : ℝ) := by linarith
  have h_step_1806 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (aux_sym_4014 γ : ℝ) ≤ sc.τ := by
    rw [div_le_iff₀ h_step_27044]; push_cast
    have h1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      mul_le_mul_of_nonneg_left h_step_29634 (by linarith)
    nlinarith
  obtain ⟨h_step_41180, h_step_29080⟩ := w.alg_hom_zmod_exists_lem_4 h_step_26850 sc.n (q := fun _ : Unit => aux_sym_4014 γ) (aux_sym_4014 γ) hPQ (fun _ => le_rfl)
    (fun _ => X) (AuxNs5678.aux_lem_33143 hX)
  let E : (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n) := fun τ' => h_step_41180 ((), τ')
  have hbij : Function.Bijective fun (g : Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) (τ' : L ≃ₐ[ℚ] L) =>
      g ((), τ') :=
    ⟨fun g₁ g₂ hg => funext fun i => congrFun hg i.2, fun g => ⟨fun i => g i.2, rfl⟩⟩
  have h_step_50981 : AuxNs2909 (fun o τ' => E τ' o) := by
    have h1 := h_step_29080.1
    exact AuxNs4913.aux_lem_15097 (by convert h1) hbij
  have h_step_24262 : ∀ τ', AuxNs2909 (E τ') := by
    intro τ'
    have h1 := h_step_29080.1
    exact (aux_iff_lem_1763.1 (by convert h1)).1 ((), τ')
  have h_step_36759 : ∀ τ', w.AuxNs4512 P sc.n sc.τ (E τ') (fun o => aux_sym_1850 (w.aux_decl_33 τ') (X o)) := by
    intro τ'
    refine ⟨h_step_24262 τ', ?_⟩
    have h := h_step_29080.2 () τ'
    simp only [← w.eq_of_alg_hom_lem_149] at h
    exact h.trans h_step_1806
  have h_step_12338 : ∀ τ', dist (w.aux_sym_27 P (x τ')) (w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E τ')) ≤ sc.e := by
    intro τ'
    by_cases h : (γ, τ') ∈ aux_sym_4525
    · simp only [x, dif_pos h]
      exact h_step_43576 τ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) h (E τ') (h_step_36759 τ')
    · simp only [x, dif_neg h, w.aux_sym_2057, ha0 _ h]
      rw [MeasureGaloisNs159.eq_zero_of_zmod_lem_15 w.aux_sym_345 P sc.n (h_step_24262 τ')]
      exact (le_of_eq (dist_self _)).trans he0.le
  have hsum : dist (aux_sym_4518 Finset.univ fun τ' => w.aux_sym_27 P (x τ'))
      (aux_sym_4518 Finset.univ fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E τ')) ≤ Fintype.card w.D * sc.e := by
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
    calc _ ≤ ∑ h_step_14530 : L ≃ₐ[ℚ] L, sc.e := Finset.sum_le_sum fun τ' _ => h_step_12338 τ'
      _ = Fintype.card w.D * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_15793]
  have hst : ∀ α, AuxNs5949 sc.n (a (γ, α)) := by
    intro α
    by_cases h : (γ, α) ∈ aux_sym_4525
    · exact (J ⟨(γ, α), h⟩).aux_sym_3831
    · rw [ha0 _ h]; exact MeasureGaloisNs159.aux_lem_26925 sc.n
  have h_step_17180 : ∀ α, (∀ i ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ aux_sym_4525), id i ≠ α) → a (γ, α) = 0 := by
    intro α hα
    by_contra hne'
    refine hα α (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) rfl
    by_contra hl
    exact hne' (ha0 _ hl)
  have hcone : (aux_sym_4518 (Finset.univ.filter fun τ' => (γ, τ') ∈ aux_sym_4525)
      fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E τ')) =
      aux_sym_4518 Finset.univ fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E τ') :=
    w.aux_sym_345.finset_of_zmod_nnreal_lem_9 P sc.n (fun τ' => a (γ, τ')) hst E h_step_50981 _ id (fun i _ j _ h => h) h_step_17180
  refine ⟨P, h_step_32314, E, h_step_50981, ?_⟩
  rw [hcone, aux_sym_2101, ← (w.aux_eq_lem_16468 h_step_26850 (aux_sym_4518 Finset.univ x)).2]
  refine (AuxNs284.dist_le_lem_127 _ _).trans ?_
  refine (dist_triangle _ (aux_sym_4518 Finset.univ fun τ' => w.aux_sym_27 P (x τ')) _).trans ?_
  have hfin : 20 * (Fintype.card w.D : ℝ) * sc.e + sc.e + Fintype.card w.D * sc.e ≤
      100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
    rw [h_step_15793]
    have h1 : 0 ≤ (Fintype.card w.D : ℝ) * sc.e := by positivity
    nlinarith
  exact (add_le_add hPc hsum).trans hfin

theorem alg_hom_zmod_iff_of_nnreal_lem [DecidableEq (L ≃ₐ[ℚ] L)] {sc : AuxStruct286} {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ aux_sym_4525, a i = 0)
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc i.1.2 (aux_sym_4014 i.1.1) (a i.1)) (hc : w.aux_sym_9065 ≤ sc.T) (γ : ν)
    {X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 X) :
    ∃ P ∈ sc.ω.S, ∃ s : Finset (L ≃ₐ[ℚ] L), (∀ τ', τ' ∈ s ↔ (γ, τ') ∈ aux_sym_4525) ∧
      ∃ E : (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun o τ' => E τ' o) ∧
      |aux_sym_2804 (w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X) - aux_sym_2804 (aux_sym_4518 s fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  obtain ⟨P, hP, E, hE, hb⟩ := alg_hom_zmod_le_of_nnreal_lem_3 w aux_sym_4525 ha0 J hc γ hX
  refine ⟨P, hP, _, ?_, E, by convert hE, hb⟩
  intro τ'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end aux_sym_9833.Field.AuxNs305.AuxNs503.AuxNs5251
