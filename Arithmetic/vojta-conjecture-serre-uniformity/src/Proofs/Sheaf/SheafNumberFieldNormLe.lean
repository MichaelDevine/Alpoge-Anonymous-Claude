module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.NumberField.NumberFieldNormEq
public import Proofs.NumberField.NumberFieldAlgHomNormLe
public import Proofs.Scheme.SchemeSheafSubmodule4

@[expose] public section

namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs2018
open AuxNs4790 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs2018

section Norms
variable {F : Type} [Field F] [NumberField F]

private theorem norm_sum_le_lem (hL : AuxNs1230) (w : aux_sym_9762 F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have aux_sym_5406 : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc aux_sym_5406)

private theorem prod_le_lem_14 (hL : AuxNs1230) (w : aux_sym_9762 F) {m n : ℕ} (N : Fin m → Fin n → ℕ+)
    (i : Fin m) (j : Fin n) : w.bound (N i j) ≤ w.bound (∏ i, ∏ j, N i j) :=
  (prod_le_lem_17 hL w (N i) j).trans (prod_le_lem_17 hL w (fun i => ∏ j, N i j) i)

private theorem norm_i_sup_le_of_sum_lem (hL : AuxNs1230) (w : aux_sym_9762 F) {n m : ℕ} (u : Fin n → F) (v : Fin m → F)
    (c : Fin n → Fin m → F) (B : ℕ+) (hc : ∀ i j, w.norm (c i j) ≤ w.bound B) (huv : ∀ i, u i = ∑ j, c i j * v j) :
    ⨆ i, w.norm (u i) ≤ w.bound (2 ^ m * B) * ⨆ j, w.norm (v j) := by
  have hS : 0 ≤ ⨆ j, w.norm (v j) := Real.iSup_nonneg fun j => ((hL F).1 w (v j) 0).2.2.1
  have hB : 0 ≤ w.bound B := zero_le_one.trans ((hL F).2.1 w B 1).1
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS)
  rw [huv i, ((hL F).2.1 w (2 ^ m) B).2.1, aux_lem_10955 hL, mul_assoc]
  refine norm_sum_le_lem hL w _ _ (mul_nonneg hB hS) fun j => ?_
  rw [((hL F).1 w _ _).1]
  exact mul_le_mul (hc i j) (le_ciSup (Finite.bddAbove_range fun j => w.norm (v j)) j) ((hL F).1 w _ 0).2.2.1 hB

private theorem log_le_lem_597 (hL : AuxNs1230) (w : aux_sym_9762 F) {l S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    {A B B' : ℕ+} (hA : |l + Real.log S'| ≤ Real.log (w.bound A)) (h₁ : S ≤ w.bound B * S')
    (h₂ : S' ≤ w.bound B' * S) : |l + Real.log S| ≤ Real.log (w.bound (A * B * B')) := by
  have hb : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have aux_sym_8036 : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hb N)).ne'
  rw [((hL F).2.1 w (A * B) B').2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (aux_sym_8036 A) (aux_sym_8036 B)) (aux_sym_8036 B'),
    Real.log_mul (aux_sym_8036 A) (aux_sym_8036 B)]
  have h_step_15414 := Real.log_nonneg (hb B)
  have h_step_30332 := Real.log_nonneg (hb B')
  rcases hS.eq_or_lt with rfl | hpos
  · have h0 : S' = 0 := le_antisymm (by simpa using h₂) hS'
    subst h0
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]
  · have h_step_47541 : 0 < S' := by
      refine lt_of_le_of_ne hS' fun h0 => ?_
      rw [← h0, mul_zero] at h₁
      linarith
    have l₁ : Real.log S ≤ Real.log (w.bound B) + Real.log S' := by
      rw [← Real.log_mul (aux_sym_8036 B) h_step_47541.ne']
      exact Real.log_le_log hpos h₁
    have l₂ : Real.log S' ≤ Real.log (w.bound B') + Real.log S := by
      rw [← Real.log_mul (aux_sym_8036 B') hpos.ne']
      exact Real.log_le_log h_step_47541 h₂
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]

end Norms

variable {k : Type} [Field k] {V : AuxNs4790 k}

private theorem mem_of_sheaf_lem_6 {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : sumDef_33 Y U h) {x : V.X} (hx : x ∈ U.1) (i : Fin n) : h i ∈ algHomDef_261 Y x := by
  classical
  refine (hh x hx (h i)).2 ⟨Pi.single i 1, fun j => ?_, by simp [Pi.single_apply]⟩
  rw [Pi.single_apply]
  split_ifs
  exacts [(aux_sym_5398 x).one_mem, (aux_sym_5398 x).zero_mem]

private theorem of_sheaf_lem_8 {Y : V.X.IdealSheafData} {x : V.X} {f : V.K} (hf : f ∈ algHomDef_261 Y x) :
    AuxNs1037 x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

private theorem aux_lem_25460 {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {n m : ℕ} {h : Fin n → V.K}
    {h' : Fin m → V.K} (hh : sumDef_33 Y U h) (hh' : sumDef_33 Y U' h') {x : V.X} (hx : x ∈ U.1)
    (hx' : x ∈ U'.1) : ∃ C : Fin n → Fin m → V.K, (∀ i j, AuxNs1037 x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * h' j := by
  choose C hC hsum using fun i => (hh' x hx' (h i)).1 (mem_of_sheaf_lem_6 hh hx i)
  exact ⟨C, hC, hsum⟩

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs2018

namespace aux_sym_5167.AuxNs416.AuxNs4368
open AuxNs4790 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs2018 aux_sym_5167.AuxNs416.AuxNs4368.AuxNs2018

theorem aux_lem_10340 : AuxNs2018 := by
  intro hL hB _ k _ _ V Y l U n h s t hW hh ht N
  by_cases aux_sym_8036 : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ aux_sym_8036⟩
  choose matrixDef_45 aux_sym_8270 hx aux_sym_10903 aux_sym_4382 hxU hhx htx h_step_21100 using hW
  have h_step_36023 : ∀ x, ∃ (C : Fin n → Fin (aux_sym_8270 x) → V.K) (D : Fin (aux_sym_8270 x) → Fin n → V.K), x ∈ U.1 →
      ((∀ i j, AuxNs1037 x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * hx x j) ∧
      ((∀ j i, AuxNs1037 x (D j i)) ∧ ∀ j, hx x j = ∑ i, D j i * h i) := by
    intro x
    by_cases h_step_10222 : x ∈ U.1
    · obtain ⟨C, hC⟩ := aux_lem_25460 hh (hhx x) h_step_10222 (hxU x)
      obtain ⟨D, hD⟩ := aux_lem_25460 (hhx x) hh (hxU x) h_step_10222
      exact ⟨C, D, fun _ => ⟨hC, hD⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h_step_10222⟩
  choose C D hCD using h_step_36023
  have hO : ∀ x, ∃ O : V.X.Opens, x ∈ O ∧ O ≤ (matrixDef_45 x).1 ∧ (x ∈ U.1 → ∀ y ∈ O,
      (∀ i j, AuxNs1037 y (C x i j)) ∧ ∀ j i, AuxNs1037 y (D x j i)) := by
    intro x
    by_cases h_step_10222 : x ∈ U.1
    · obtain ⟨O₁, h₁, h_step_26234⟩ := aux_mem_lem_324 (fun p : Fin n × Fin (aux_sym_8270 x) => C x p.1 p.2)
        fun p => (hCD x h_step_10222).1.1 p.1 p.2
      obtain ⟨O₂, h₂, h_step_28282⟩ := aux_mem_lem_324 (fun p : Fin (aux_sym_8270 x) × Fin n => D x p.1 p.2)
        fun p => (hCD x h_step_10222).2.1 p.1 p.2
      exact ⟨O₁ ⊓ O₂ ⊓ (matrixDef_45 x).1, ⟨⟨h₁, h₂⟩, hxU x⟩, inf_le_right,
        fun _ y hy => ⟨fun i j => h_step_26234 y hy.1.1 (i, j), fun j i => h_step_28282 y hy.1.2 (j, i)⟩⟩
    · exact ⟨(matrixDef_45 x).1, hxU x, le_rfl, fun h' => absurd h' h_step_10222⟩
  choose O h_step_30374 h_step_30176 h_step_13563 using hO
  obtain ⟨m, xa, g, c, hxa, hreg, hsum, aux_sym_5406⟩ := sum_eq_lem_712 U O aux_sym_8036 fun x _ => h_step_30374 x
  obtain ⟨M, hM⟩ := number_field_norm_le_of_sum_lem hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have aux_sym_2433 : ∀ (a : Fin m) (f : V.K), (∀ y ∈ U.1, y ∈ O (xa a) → AuxNs1037 y f) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F), P.pt ∈ U.1 →
        AuxNs1037 P.pt f → (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.aux_sym_42 (g a)) →
          w.norm (P.aux_sym_42 f) ≤ w.bound N' := by
    intro a f hf
    obtain ⟨e, he⟩ := aux_sym_5406 a f hf
    exact number_field_norm_le_lem hL hB ht (fun y hy => (hreg a y hy).1) he N M
  have h_step_29658 : ∀ x (j : Fin (aux_sym_10903 x)), ∀ y ∈ (matrixDef_45 x).1, AuxNs1037 y (aux_sym_4382 x j) := fun x j =>
    (htx x (aux_sym_4382 x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  choose NT h_step_38920 using fun a (j : Fin (aux_sym_10903 (xa a))) =>
    aux_sym_2433 a (aux_sym_4382 (xa a) j) fun y _ hy => h_step_29658 _ j y (h_step_30176 _ hy)
  choose aux_sym_1629 h_step_23429 using fun a (i : Fin n) (j : Fin (aux_sym_8270 (xa a))) =>
    aux_sym_2433 a (C (xa a) i j) fun y _ hy => (h_step_13563 _ (hxa a) y hy).1 i j
  choose aux_sym_3402 h_step_22190 using fun a (j : Fin (aux_sym_8270 (xa a))) (i : Fin n) =>
    aux_sym_2433 a (D (xa a) j i) fun y _ hy => (h_step_13563 _ (hxa a) y hy).2 j i
  choose aux_sym_2739 h_step_27826 using fun a => h_step_21100 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, aux_sym_2739 a * (2 ^ aux_sym_8270 (xa a) * ∏ i, ∏ j, aux_sym_1629 a i j) * (2 ^ n * ∏ j, ∏ i, aux_sym_3402 a j i),
    fun F _ _ _ P w h_step_36880 h_step_43370 h_step_26073 => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w h_step_36880 h_step_26073
  have hga : AuxNs5534 P.pt (g a) := by
    refine P.aux_sym_6882.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have h_step_25143 : P.pt ∈ O (xa a) := (hreg a P.pt h_step_36880).2.2 hga
  have hPx : P.pt ∈ (matrixDef_45 (xa a)).1 := h_step_30176 _ h_step_25143
  have h_step_42474 := h_step_27826 a F P w hPx h_step_43370 fun j =>
    (h_step_38920 a j F P w h_step_36880 (h_step_29658 _ j _ hPx) h_step_26073 ha).trans (prod_le_lem_17 hL w (NT a) j)
  have h_step_5293 := (h_step_13563 _ (hxa a) _ h_step_25143).1
  have h_step_42762 := (h_step_13563 _ (hxa a) _ h_step_25143).2
  have h_step_150 : ∀ i, AuxNs1037 P.pt (h i) := fun i =>
    of_sheaf_lem_8 (mem_of_sheaf_lem_6 hh h_step_36880 i)
  have h_step_3602 : ∀ j, AuxNs1037 P.pt (hx (xa a) j) := fun j =>
    of_sheaf_lem_8 (mem_of_sheaf_lem_6 (hhx _) hPx j)
  have h₁ := norm_i_sup_le_of_sum_lem hL w (fun i => P.aux_sym_42 (h i)) (fun j => P.aux_sym_42 (hx (xa a) j))
    (fun i j => P.aux_sym_42 (C (xa a) i j)) (∏ i, ∏ j, aux_sym_1629 a i j)
    (fun i j => (h_step_23429 a i j F P w h_step_36880 (h_step_5293 i j) h_step_26073 ha).trans (prod_le_lem_14 hL w (aux_sym_1629 a) i j))
    fun i => by
      rw [(hCD _ (hxa a)).1.2 i, sum_lem_261 P _ fun j => (aux_sym_5398 P.pt).mul_mem (h_step_5293 i j) (h_step_3602 j)]
      exact Finset.sum_congr rfl fun j _ => P.aux_lem_10141 (h_step_5293 i j) (h_step_3602 j)
  have h₂ := norm_i_sup_le_of_sum_lem hL w (fun j => P.aux_sym_42 (hx (xa a) j)) (fun i => P.aux_sym_42 (h i))
    (fun j i => P.aux_sym_42 (D (xa a) j i)) (∏ j, ∏ i, aux_sym_3402 a j i)
    (fun j i => (h_step_22190 a j i F P w h_step_36880 (h_step_42762 j i) h_step_26073 ha).trans (prod_le_lem_14 hL w (aux_sym_3402 a) j i))
    fun j => by
      rw [(hCD _ (hxa a)).2.2 j, sum_lem_261 P _ fun i => (aux_sym_5398 P.pt).mul_mem (h_step_42762 j i) (h_step_150 i)]
      exact Finset.sum_congr rfl fun i _ => P.aux_lem_10141 (h_step_42762 j i) (h_step_150 i)
  have aux_sym_3753 : 1 ≤ w.bound (aux_sym_2739 a * (2 ^ aux_sym_8270 (xa a) * ∏ i, ∏ j, aux_sym_1629 a i j) * (2 ^ n * ∏ j, ∏ i, aux_sym_3402 a j i)) :=
    ((hL F).2.1 w _ 1).1
  exact (log_le_lem_597 hL w (Real.iSup_nonneg fun i => ((hL F).1 w _ 0).2.2.1)
    (Real.iSup_nonneg fun j => ((hL F).1 w _ 0).2.2.1) h_step_42474 h₁ h₂).trans
    (Real.log_le_log (one_pos.trans_le aux_sym_3753) (prod_le_lem_17 hL w
      (fun a => aux_sym_2739 a * (2 ^ aux_sym_8270 (xa a) * ∏ i, ∏ j, aux_sym_1629 a i j) * (2 ^ n * ∏ j, ∏ i, aux_sym_3402 a j i)) a))

end aux_sym_5167.AuxNs416.AuxNs4368
