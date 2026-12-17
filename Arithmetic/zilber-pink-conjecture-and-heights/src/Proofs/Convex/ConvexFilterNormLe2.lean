module

public import Proofs.Matrix.MatrixTendstoEventually19
public import Proofs.Matrix.MatrixFilterExpDefs2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422
open Flat (aux_sym_9435)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem exp_log_le_lem_88 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → AuxNs119) (hG : 0 < G) {v : ℝ} (aux_sym_6589 : aux_sym_9435 y ≤ v) :
    (aux_sym_10314.aux_sym_303 M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  unfold aux_sym_10314.ex
  split_ifs
  · positivity
  · rw [aux_sym_10314.log_card_eq_lem_10 F M y]
    gcongr
    all_goals exact Real.log_natCast_nonneg _

theorem aux_eq_lem_3481 (a : aux_sym_10314) (c : AuxNs119) : (a.shift c).ex F G = a.ex F G := by
  unfold aux_sym_10314.ex
  change (if a.T = 0 then _ else _) = _
  split_ifs with h
  · rfl
  · rw [aux_sym_10314.aux_eq_lem_397 F a h c]

theorem sum_eq_lem_155 (t u : aux_sym_340 A) (z : ∀ v, (aux_sym_352 s t u).X v) :
    (aux_sym_352 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp [aux_sym_352, aux_sym_307, aux_sym_10314.up, ite_mul, sum_ite_eq]

theorem log_card_eq_lem_21 {t u : aux_sym_340 A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0)
    (z : ∀ v, (aux_sym_352 s t u).X v) :
    (aux_sym_352 s t u).aux_decl_350 z = t.aux_sym_6643 + u.aux_sym_6643 - s * Real.log (Fintype.card A) := by
  rw [aux_sym_10314.aux_decl_350, sum_eq_zero fun v _ => ?_]
  · simp only [aux_sym_352, aux_sym_307, aux_sym_10314.up]; ring
  · rcases v with l | l
    exacts [ht l _, hu l _]

open Classical in
def aux_sym_6193 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : aux_sym_340 M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  aux_sym_6643 := c

theorem aux_lem_25349 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    AuxNs5165 (aux_sym_6193 M q c) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ _ h => if_neg h, fun _ _ => rfl⟩

private theorem log_card_lem_12 {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ)
    (q' : Q' → ℝ) (c c' : ℝ) : (aux_sym_352 s (aux_sym_6193 M q c) (aux_sym_6193 M q' c')).aux_sym_7606
      ((aux_sym_10314.aux_sym_303 M (aux_sym_352 s (aux_sym_6193 M q c) (aux_sym_6193 M q' c')).y).up
        (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine aux_sym_10314.aux_sym_7606.of_prod_lem id (fun _ => rfl) (fun _ _ => 1)
    (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
  · have D := aux_lem_25349 M q c
    have D' := aux_lem_25349 M q' c'
    rw [sum_eq_lem_155]
    simp only [aux_sym_10314.up, aux_sym_10314.aux_sym_303, prod_const_one, one_mul]
    split_ifs with hz
    · set aux_sym_3848 : M := z (.inl none)
      rw [sum_eq_single aux_sym_3848, show (fun l => z (.inl l)) = fun _ => aux_sym_3848 from
          funext fun l => hz (.inl l) (.inl none),
        show (fun l => z (.inr l)) = fun _ => aux_sym_3848 from funext fun l => hz (.inr l) (.inl none),
        D.one, D'.one, one_mul]
      · exact fun ω _ h => by
          rw [D.zero ω (fun l => z (.inl l)) fun e => h (congrFun e none).symm, zero_mul]
      · simp
    · refine sum_eq_zero fun ω _ => ?_
      by_cases h1 : (fun l => z (.inl l)) = fun _ => ω
      · by_cases h2 : (fun l => z (.inr l)) = fun _ => ω
        · exact (hz (by rintro (u | u) (v | v) <;> simp only [id, congrFun h1, congrFun h2])).elim
        · rw [D'.zero ω _ h2, mul_zero]
      · rw [D.zero ω _ h1, zero_mul]
  · rw [log_card_eq_lem_21 (t := aux_sym_6193 M q c) (u := aux_sym_6193 M q' c') (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [aux_sym_10314.aux_decl_350, aux_sym_10314.up, aux_sym_10314.aux_sym_303]
    exact le_rfl

private theorem aux_sym_1181 {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : AuxNs119) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  obtain ⟨h0, h1⟩ := h
  rcases eq_or_lt_of_le (h0.trans h1) with hα | hα
  · obtain rfl : a = 0 := le_antisymm (h1.trans hα.symm.le) h0
    exact left_mem_segment ℝ _ _
  · refine ⟨1 - a / α, a / α, by rw [sub_nonneg, div_le_one hα]; exact h1,
      div_nonneg h0 hα.le, by ring, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

theorem exp_log_le_lem_39 {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q']
    {q : Q → ℝ} {q' : Q' → ℝ} {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ)
    (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s) (hG : 0 < G) :
    (aux_sym_352 s (aux_sym_6193 M q (-(γ / 2 * Real.log (Fintype.card M))))
        (aux_sym_6193 M q' (-(α / 2 * Real.log (Fintype.card M))))).ex F G ≤
      Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  have hV : aux_sym_9435 (aux_sym_352 s (aux_sym_6193 M q (-(γ / 2 * Real.log (Fintype.card M))))
      (aux_sym_6193 M q' (-(α / 2 * Real.log (Fintype.card M))))).y ≤
      s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    set P : Fin 4 → AuxNs119 := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
    have hS (i j) : segment ℝ (P i) (P j) ⊆ convexHull ℝ (Set.range P) :=
      segment_subset_convexHull ⟨i, rfl⟩ ⟨j, rfl⟩
    refine (le_of_convex_lem_2 _ P fun v => ?_).trans ?_
    · rcases v with (_ | p) | (_ | p) <;> [convert hS 2 3 (aux_sym_1181 ⟨le_rfl, hγ⟩ s) using 1;
        convert hS 2 3 (aux_sym_1181 (hq p) s) using 1;
        convert hS 0 1 (aux_sym_1181 ⟨le_rfl, hα⟩ 0) using 1;
        exact hS 0 1 (aux_sym_1181 (hq' p) 0)] <;>
        ext i <;> fin_cases i <;> simp [aux_sym_352, aux_sym_307, aux_sym_6193, aux_sym_10314.up]
    · rw [hP, aux_lem_21165 hα hγ hs.le]
      have h1 := (aux_le_lem_1960 (x := 0 - 0) hs).2
      have h2 := (aux_le_lem_1960 (x := α - γ) hs).2
      have h3 : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by
        field_simp; ring
      have h4 : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
      linarith
  refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (log_card_lem_12 q q' _ _) hG).trans ?_
  rw [aux_sym_10314.aux_eq_lem_1656]
  refine (mul_le_mul_of_nonneg_left (exp_log_le_lem_88 F M _ hG hV) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

open Classical in
def optionDef_130 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → AuxNs119) (c : ℝ) : aux_sym_340 Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  aux_sym_6643 := c

private theorem le_of_norm_lem_27 {V : Type} [Fintype V] (y : V → AuxNs119) (c : AuxNs119) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R) : aux_sym_9435 (fun v => y v + c) ≤ Real.pi * R := by
  rw [aux_eq_lem_15364]
  refine (le_of_dist_lem y (fun _ => 0) hR fun v => ?_).trans ?_
  · rw [dist_zero_right]; exact h v
  · rw [aux_eq_zero_lem_1873, zero_add]

theorem norm_le_lem_18 {M Q : Type} [Fintype M] [Fintype Q] {q : Q → AuxNs119} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (l) : ‖(optionDef_130 M q c).d l‖ ≤ R := by
  rcases l with _ | p
  · simpa [optionDef_130] using hR
  · exact hq p

theorem exp_log_le_of_norm_lem_7 {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → AuxNs119} {R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) :
    (aux_sym_352 s (optionDef_130 M q c) (optionDef_130 M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  classical
  have hd := norm_le_lem_18 (M := M) hR hq c
  have h1 : aux_sym_9435 (fun l => (optionDef_130 M q c).d l + !₂[0, s]) ≤ Real.pi * R := le_of_norm_lem_27 _ _ hR hd
  have h2 : aux_sym_9435 (optionDef_130 M q c).d ≤ Real.pi * R := by simpa using le_of_norm_lem_27 _ 0 hR hd
  have h_step_5657 : (aux_sym_352 s (optionDef_130 M q c) (optionDef_130 M q c)).aux_sym_7606
      (((aux_sym_10314.aux_sym_303 M fun l => (optionDef_130 M q c).d l + !₂[0, s]).mul (aux_sym_10314.aux_sym_303 M (optionDef_130 M q c).d)).up
        (2 * c)) := by
    refine aux_sym_10314.aux_sym_7606.of_prod_lem id (fun _ => rfl) (fun _ _ => 1)
      (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
    · rw [sum_eq_lem_155, Fintype.sum_unique]
      simp only [prod_const_one, one_mul]
      rfl
    · rw [log_card_eq_lem_21 (t := optionDef_130 M q c) (u := optionDef_130 M q c) (fun _ _ => rfl) (fun _ _ => rfl), aux_sym_10314.aux_decl_350,
        sum_eq_zero fun v _ => ?_]
      · simp [optionDef_130, aux_sym_10314.up, aux_sym_10314.mul, aux_sym_10314.aux_sym_303] <;> linarith
      · rcases v <;> rfl
  refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F h_step_5657 hG).trans ?_
  rw [aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_6110]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (exp_log_le_lem_88 F M _ hG h1) (exp_log_le_lem_88 F M _ hG h2)
    (aux_sym_10314.aux_le_lem_863 F G _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem aux_eq_lem_3442 (e : B ≃ A) (t u : aux_sym_340 A) :
    (aux_sym_352 s (t.aux_sym_254 e) (u.aux_sym_254 e)).ex F G = (aux_sym_352 s t u).ex F G := by
  rw [← aux_eq_lem_8255 F s G (t.aux_sym_254 e) (u.aux_sym_254 e), ← aux_eq_lem_8255 F s G t u]
  exact eq_of_matrix_lem_353 F e s G (fun _ => t) (fun _ => u) 1

private theorem aux_lem_14568 {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, aux_sym_340 (M i)}
    {ψ : ∀ i, M i → ∀ l, (e i).X l} (h : ∀ i, AuxNs5165 (e i) (ψ i)) :
    (aux_sym_340.aux_decl_151 e).aux_sym_7606 (((e 0).mul (aux_sym_340.aux_decl_151 fun i : Fin q => e i.succ)).aux_sym_254
      (Fin.consEquiv M).symm) := by
  refine aux_lem_20382 (AuxNs5165.aux_decl_151 h) ((AuxNs5165.mul (h 0) (AuxNs5165.aux_decl_151 fun i => h i.succ)).aux_sym_254 _) ?_ ?_
    (Fin.sum_univ_succ _).le
  · rintro ⟨i, l⟩
    right
    revert l
    exact Fin.cases (fun l => ⟨Sum.inl l, rfl⟩) (fun j l => ⟨Sum.inr ⟨j, l⟩, rfl⟩) i
  · rintro ⟨i, l⟩ β β' H
    revert l
    exact Fin.cases (fun l H => H (Sum.inl l) rfl) (fun j l H => H (Sum.inr ⟨j, l⟩) rfl) i

theorem prod_le_lem_61 (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, aux_sym_340 (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, AuxNs5165 (t i) (ψ i)) (hu : ∀ i, AuxNs5165 (u i) (ψ' i)) :
    (aux_sym_352 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u)).ex F G ≤ ∏ i, (aux_sym_352 s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    haveI : Nonempty (∀ i : Fin 0, M i) := ⟨fun i => i.elim0⟩
    have hp : ∀ {e : ∀ i, aux_sym_340 (M i)} {φ : ∀ i, M i → ∀ l, (e i).X l},
        (∀ i, AuxNs5165 (e i) (φ i)) → (aux_sym_340.aux_decl_151 e).aux_sym_7606 (aux_sym_340.aux_decl_189 _) := fun h =>
      aux_lem_20382 (AuxNs5165.aux_decl_151 h) (AuxNs5165.aux_decl_189 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [aux_sym_340.aux_decl_151, aux_sym_340.aux_decl_189])
    rw [Fin.prod_univ_zero]
    exact (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_9262 (hp ht) (hp hu)) hG).trans (aux_eq_lem_7942 F hs G).le
  | succ q ih =>
    rw [Fin.prod_univ_succ]
    refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_9262 (aux_lem_14568 ht) (aux_lem_14568 hu)) hG).trans ?_
    rw [aux_eq_lem_3442 F (Fin.consEquiv M).symm, aux_eq_lem_7883 F s G]
    exact mul_le_mul_of_nonneg_left (ih (ht := fun i => ht i.succ) (hu := fun i => hu i.succ))
      (aux_sym_10314.aux_le_lem_863 F G _)

end aux_sym_4249.AuxNs65.AuxNs5422
