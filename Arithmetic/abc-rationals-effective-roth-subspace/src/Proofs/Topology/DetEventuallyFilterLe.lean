module

public import Proofs.Measure.MeasureEuclideanTendsto
public import Proofs.Convex.ConvexFilterNormLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {j : ℕ}

theorem aux_le_lem_9950 (Y : aux_sym_384 auxDef_9505) : 0 ≤ aux_sym_9555 Y I j := Real.log_natCast_nonneg _

theorem log_card_le_lem_21 (Y : aux_sym_384 auxDef_9505) : aux_sym_9555 Y I j ≤ 2 ^ j * Real.log (Fintype.card (aux_decl_75 I)) := by
  classical
  have h : #(univ.image (aux_sym_8238.aux_sym_5829 Y : aux_sym_8238 I j → AuxNs1832 I j)) ≤ Fintype.card (aux_decl_75 I) ^ 2 ^ j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h' : Real.log ((Fintype.card (aux_decl_75 I) ^ 2 ^ j : ℕ)) = 2 ^ j * Real.log (Fintype.card (aux_decl_75 I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', aux_sym_9555]
  rcases Nat.eq_zero_or_pos #(univ.image (aux_sym_8238.aux_sym_5829 Y : aux_sym_8238 I j → AuxNs1832 I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)

private theorem sum_lem_10 {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl

def aux_decl_305 {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : aux_sym_340 (Fin (N i)) :=
  aux_sym_6193 (Fin (N i)) (fun α => if α ≤ i then e α * aux_sym_197 j else 0)
    (-(e i * aux_sym_197 j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem log_card_le_lem_89 (hx : AuxNs2717 I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : aux_sym_8238 I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (aux_decl_75 I))) ∧
      (aux_sym_10296 I j x).aux_sym_7606 ((aux_sym_340.aux_decl_151 (aux_decl_305 e N j)).aux_sym_254 f) ∧ (aux_sym_340.aux_decl_189 _).aux_sym_7606 ((aux_sym_340.aux_decl_151 (aux_decl_305 0 N j)).aux_sym_254 f) := by
  obtain ⟨n, e, he, h0, hE⟩ := aux_lem_16527 fun e (he : e ∈ aux_sym_2134 x) => aux_sym_486 he
  refine ⟨n + 1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y : Fin (n + 2) → aux_sym_384 auxDef_9505 := Fin.snoc (fun α => x (e α)) ⊤
  have h_step_43800 : ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have h_step_5914 : Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have h_step_33655 : Y 0 = ⊥ := (h_step_43800 0).trans (hx.1.2 _ h0.le)
  have hY : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact h_step_5914 ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [h_step_43800, h_step_43800]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := aux_lem_30523 hj Y hY (h_step_33655 ▸ bot_le) h_step_5914
  have det : ∀ e', AuxNs5165 ((aux_sym_340.aux_decl_151 (aux_decl_305 e' N j)).aux_sym_254 f) fun ω l => f ω l.1 := fun e' =>
    (AuxNs5165.aux_decl_151 fun i => aux_lem_25349 _ _ _).aux_sym_254 f
  have word : ∀ {e' ω ω'}, (∀ l, ((aux_sym_340.aux_decl_151 (aux_decl_305 e' N j)).aux_sym_254 f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level : ∀ u : aux_sym_2134 x, ∃ α : Fin (n + 1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2 : (u : ℝ) ∈ univ.image fun α : Fin n => e α.succ)
    ⟨_, hα⟩
  have place : ∀ (u : aux_sym_2134 x) (α i : Fin (n + 1)), e α = u → α ≤ i →
      ((aux_sym_340.aux_decl_151 (aux_decl_305 e N j)).aux_sym_254 f).d ⟨i, some α⟩ = (aux_sym_10296 I j x).d (some u) := fun u α i hα hi => by
    simp only [aux_sym_340.aux_sym_254, aux_sym_340.aux_decl_151, aux_decl_305, aux_sym_6193, aux_sym_10296, aux_sym_10393, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, aux_lem_20382 (option_of_finset_lem _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    aux_lem_20382 (AuxNs5165.aux_decl_189 _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, log_card_le_lem_21 (I := I) (j := j) (Y i.castSucc), aux_le_lem_9950 (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.aux_sym_5829 (x u) = ω'.aux_sym_5829 (x u)
      rw [← hα, ← h_step_43800]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -integralFinsetDef_2 x I j = ∑ i, -(e i * aux_sym_197 j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [sum_of_finset_lem_2 hx.1.1 e he h0 (hE.symm ▸ aux_lem_1691 hx.1.1)]
    simp only [← h_step_43800, Fintype.card_fin, hN]
    rw [← sum_lem_10 e h0 (fun i => aux_sym_9555 (Y i) I j) (by rw [h_step_5914, aux_eq_zero_lem_1922]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [aux_sym_340.aux_decl_189, aux_sym_340.aux_sym_254, aux_sym_340.aux_decl_151, aux_decl_305, aux_sym_6193]

private theorem aux_le_lem_2137 {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ) (i α : Fin n) :
    (if α ≤ i then e α * aux_sym_197 j else 0) ∈ Set.Icc 0 (e i * aux_sym_197 j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (aux_sym_6118 j).le, mul_le_mul_of_nonneg_right (he h) (aux_sym_6118 j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (aux_sym_6118 j).le⟩

private theorem exp_prod_le_of_log_lem (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ} {e e' : Fin n → ℝ}
    (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (aux_sym_7719 : Monotone e') (h_step_51736 : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C : ℝ} (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (aux_sym_352 s (aux_sym_340.aux_decl_151 (aux_decl_305 e N j)) (aux_sym_340.aux_decl_151 (aux_decl_305 e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (prod_le_lem_61 F hs.le hG (fun i => aux_lem_25349 _ _ _) fun i => aux_lem_25349 _ _ _).trans
    (prod_le_prod₀ (fun i _ => aux_sym_10314.aux_le_lem_863 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := Nonempty.map (fun f : ∀ i, Fin (N i) => f i) inferInstance
  refine (exp_log_le_lem_39 F (mul_nonneg (h0 i) (aux_sym_6118 j).le) (mul_nonneg (h_step_51736 i) (aux_sym_6118 j).le)
    (aux_le_lem_2137 he h0 j i) (aux_le_lem_2137 aux_sym_7719 h_step_51736 j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, aux_eq_lem_14219]
  field_simp
  ring

private theorem aux_le_lem_8611 (F : Flat) (hx : AuxNs2717 I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) : ∃ B, ∀ j, #I ≤ j →
    (aux_sym_352 s (aux_sym_340.aux_decl_189 _) (aux_sym_10296 I j x)).ex F G ≤ B ∧ (aux_sym_352 s (aux_sym_10296 I j x) (aux_sym_340.aux_decl_189 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := log_card_le_lem_89 hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (aux_decl_75 I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have : Nonempty (∀ i, Fin (N i)) := (aux_sym_8238.aux_nonempty_lem hj).map f
  constructor
  · refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_9262 h₂ h₁) hG).trans ?_
    rw [aux_eq_lem_3442]
    simpa using exp_prod_le_of_log_lem F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_9262 h₁ h₂) hG).trans ?_
    rw [aux_eq_lem_3442]
    simpa using exp_prod_le_of_log_lem F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN

theorem eventually_filter_le_lem_7 (F : Flat) {x y : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (hy : AuxNs2717 I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (aux_sym_352 s (aux_sym_10296 I j y) (aux_sym_10296 I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := aux_le_lem_8611 F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := aux_le_lem_8611 F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_4034 (s / 2) (s / 2) (aux_sym_10296 I j y) (aux_sym_10296 I j x)) hs
  rw [add_halves, aux_sym_10314.aux_eq_lem_6110, aux_eq_lem_3481] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (aux_sym_10314.aux_le_lem_863 _ _ _) ((aux_sym_10314.aux_le_lem_863 _ _ _).trans (hB j hj).1))

end aux_sym_4249.AuxNs65.AuxNs5422
