module

public import Proofs.Measure.MeasureEuclideanTendsto2
public import Proofs.Convex.ConvexFilterNormLe2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {j : ℕ}

theorem log_card_le_lem_21 (Y : aux_sym_384 auxDef_9505) : aux_sym_9555 Y I j ≤ 2 ^ j * Real.log (Fintype.card (aux_decl_75 I)) := by
  have hc : (univ.image (aux_sym_8238.aux_sym_5829 (I := I) (j := j) Y)).card ≤ Fintype.card (aux_decl_75 I) ^ 2 ^ j :=
    (card_image_le.trans_eq card_univ).trans ((Fintype.card_subtype_le _).trans_eq (by simp))
  have hl := Real.log_pow (Fintype.card (aux_decl_75 I) : ℝ) (2 ^ j)
  push_cast at hl
  rw [aux_sym_9555, ← hl]
  obtain h | h := Nat.eq_zero_or_pos (univ.image (aux_sym_8238.aux_sym_5829 (I := I) (j := j) Y)).card
  · rw [h, Nat.cast_zero, Real.log_zero]; exact_mod_cast Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hc)

private theorem sum_lem_10 {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => e i * L i.castSucc),
    Fin.sum_univ_castSucc (f := fun i => e i * L i.succ)]
  simp only [h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero, Fin.succ_castSucc]

def aux_decl_305 {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : aux_sym_340 (Fin (N i)) :=
  aux_sym_6193 (Fin (N i)) (fun α => if α ≤ i then e α * aux_sym_197 j else 0)
    (-(e i * aux_sym_197 j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem log_card_le_lem_89 (hx : AuxNs2717 I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧
    (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : aux_sym_8238 I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (aux_decl_75 I))) ∧
      (aux_sym_10296 I j x).aux_sym_7606 ((aux_sym_340.aux_decl_151 (aux_decl_305 e N j)).aux_sym_254 f) ∧
      (aux_sym_340.aux_decl_189 _).aux_sym_7606 ((aux_sym_340.aux_decl_151 (aux_decl_305 0 N j)).aux_sym_254 f) := by
  obtain ⟨n, e, he, he0, hE⟩ := aux_lem_16527 fun _ => aux_sym_486 (x := x)
  have hP : x.AuxNs392 := ⟨I, hx.2⟩
  let Y : Fin (n + 2) → aux_sym_384 auxDef_9505 := Fin.snoc (x ∘ e) ⊤
  have h_step_43800 : ∀ m : Fin (n + 1), Y m.castSucc = x (e m) := fun m => by simp [Y]
  have h_step_31370 : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a => rw [h_step_43800, h_step_43800]; exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h_step_33655 : Y 0 = ⊥ := by rw [← Fin.castSucc_zero, h_step_43800, he0, hx.1.2 0 le_rfl]
  refine ⟨n + 1, e, he.monotone, fun i => he0 ▸ he.monotone (Fin.zero_le i), fun j hj => ?_⟩
  obtain ⟨N, f, hN, hf⟩ := aux_lem_30523 hj Y h_step_31370 (h_step_33655 ▸ bot_le) (by simp [Y])
  have h_step_39589 : ∀ Z : aux_sym_384 auxDef_9505, 0 ≤ aux_sym_9555 Z I j := fun _ => Real.log_natCast_nonneg _
  refine ⟨N, f, fun i => ?_, aux_lem_20382 (option_of_finset_lem I j x (aux_sym_2134 x))
    ((AuxNs5165.aux_decl_151 fun i => aux_lem_25349 _ _ _).aux_sym_254 f) ?_ ?_ ?_, aux_lem_20382 (AuxNs5165.aux_decl_189 _)
    ((AuxNs5165.aux_decl_151 fun i => aux_lem_25349 _ _ _).aux_sym_254 f) (fun _ => Or.inl rfl)
    (fun _ β β' h => f.injective (funext fun i => h ⟨i, none⟩ rfl)) ?_⟩
  · rw [hN]; linarith [h_step_39589 (Y i.succ), log_card_le_lem_21 (I := I) (j := j) (Y i.castSucc)]
  · rintro (_ | ⟨u, hu⟩)
    · exact Or.inl rfl
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    exact Or.inr ⟨⟨α.succ, some α.succ⟩, by simp [aux_sym_340.aux_sym_254, aux_sym_340.aux_decl_151, aux_decl_305, aux_sym_6193, aux_sym_10296, aux_sym_10393]⟩
  · rintro (_ | ⟨u, hu⟩) β β' h
    · exact f.injective (funext fun i => h ⟨i, none⟩ rfl)
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    show aux_sym_8238.aux_sym_5829 _ β = aux_sym_8238.aux_sym_5829 _ β'
    rw [← h_step_43800]
    refine (hf _ β β').2 fun i hi => h ⟨i, some α.succ⟩ ?_
    simp [aux_sym_340.aux_sym_254, aux_sym_340.aux_decl_151, aux_decl_305, aux_sym_6193, aux_sym_10296, aux_sym_10393, Fin.castSucc_le_castSucc_iff.1 hi]
  · have hs := sum_lem_10 e he0 (fun m => aux_sym_9555 (Y m) I j) (by simp [Y, aux_eq_zero_lem_1922])
    simp only [h_step_43800] at hs
    show -integralFinsetDef_2 x I j ≤ ∑ i, -(e i * aux_sym_197 j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [sum_of_finset_lem_2 hP e he he0 (hE ▸ aux_lem_1691 hP), ← hs, mul_sum, ← sum_neg_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [Fintype.card_fin, hN, h_step_43800]; ring)
  · simp [aux_sym_340.aux_sym_254, aux_sym_340.aux_decl_151, aux_decl_305, aux_sym_6193, aux_sym_340.aux_decl_189]

private theorem aux_le_lem_2137 {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ)
    (i α : Fin n) : (if α ≤ i then e α * aux_sym_197 j else 0) ∈ Set.Icc 0 (e i * aux_sym_197 j) := by
  have hw := (aux_sym_6118 j).le
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) hw, mul_le_mul_of_nonneg_right (he h) hw⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) hw⟩

private theorem exp_prod_le_of_log_lem (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ}
    {e e' : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (aux_sym_7719 : Monotone e')
    (h_step_51736 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ} [Nonempty (∀ i, Fin (N i))] {C : ℝ}
    (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (aux_sym_352 s (aux_sym_340.aux_decl_151 (aux_decl_305 e N j)) (aux_sym_340.aux_decl_151 (aux_decl_305 e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (prod_le_lem_61 F hs.le hG (fun i => aux_lem_25349 _ _ _) fun i => aux_lem_25349 _ _ _).trans
    (prod_le_prod₀ (fun i _ => aux_sym_10314.aux_le_lem_863 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := ⟨Classical.arbitrary (∀ i, Fin (N i)) i⟩
  have hw := (aux_sym_6118 j).le
  refine (exp_log_le_lem_39 F (mul_nonneg (h0 i) hw) (mul_nonneg (h_step_51736 i) hw) (aux_le_lem_2137 he h0 j i)
    (aux_le_lem_2137 aux_sym_7719 h_step_51736 j i) hs hG).trans ?_
  rw [Real.exp_le_exp, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ hG.le
  have hsq : (e' i * aux_sym_197 j - e i * aux_sym_197 j) ^ 2 = (e' i - e i) ^ 2 * (2 / 2 ^ j) := by
    rw [← sub_mul, mul_pow, aux_eq_lem_14219]
  have hN' : Real.log (N i) / 2 ^ j ≤ C := by rw [div_le_iff₀ (by positivity)]; linarith [hN i]
  calc _ = (e' i - e i) ^ 2 / (2 * s) * (Real.log (N i) / 2 ^ j) := by
        rw [hsq]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)

private theorem aux_le_lem_8611 (F : Flat) (hx : AuxNs2717 I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ B, ∀ j, #I ≤ j → (aux_sym_352 s (aux_sym_340.aux_decl_189 _) (aux_sym_10296 I j x)).ex F G ≤ B ∧
      (aux_sym_352 s (aux_sym_10296 I j x) (aux_sym_340.aux_decl_189 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, hfr⟩ := log_card_le_lem_89 hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (aux_decl_75 I)) / G),
    fun j hj => ?_⟩
  obtain ⟨N, f, hN, hp, hq⟩ := hfr j hj
  have : Nonempty (∀ i, Fin (N i)) := have := aux_sym_8238.aux_nonempty_lem hj; ⟨f (Classical.arbitrary _)⟩
  constructor
  · refine ((aux_lem_9262 hq hp).aux_lem_7908 F hG).trans ((aux_eq_lem_3442 F f _ _).trans_le ?_)
    exact (exp_prod_le_of_log_lem F hs hG monotone_const (fun _ => le_rfl) he h0 hN).trans_eq (by simp)
  · refine ((aux_lem_9262 hp hq).aux_lem_7908 F hG).trans ((aux_eq_lem_3442 F f _ _).trans_le ?_)
    exact (exp_prod_le_of_log_lem F hs hG he h0 monotone_const (fun _ => le_rfl) hN).trans_eq (by simp)

theorem eventually_filter_le_lem_7 (F : Flat) {x y : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (hy : AuxNs2717 I y) {s : ℝ}
    (hs : 0 < s) : ∃ B, ∀ᶠ j in atTop, (aux_sym_352 s (aux_sym_10296 I j y) (aux_sym_10296 I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := aux_le_lem_8611 F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := aux_le_lem_8611 F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := aux_lem_4034 (s / 2) (s / 2) (aux_sym_10296 I j y) (aux_sym_10296 I j x)
  rw [add_halves] at h
  refine (h.aux_lem_7908 F hs).trans ?_
  rw [aux_sym_10314.aux_eq_lem_6110, aux_eq_lem_3481]
  exact mul_le_mul (hB j hj).1 (hB' j hj).2 (aux_sym_10314.aux_le_lem_863 _ _ _)
    ((aux_sym_10314.aux_le_lem_863 _ _ _).trans (hB j hj).1)

end aux_sym_4249.AuxNs65.AuxNs5422
