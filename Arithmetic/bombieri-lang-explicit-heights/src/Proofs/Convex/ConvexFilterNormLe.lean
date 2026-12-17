module

public import Proofs.Matrix.MatrixTendstoEventuallyLe8
public import Proofs.Matrix.MatrixFilterExpDefs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422
open Flat (aux_sym_9435)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem exp_le_lem_297 (a : aux_sym_10314) : a.ex F G ≤ Real.exp (a.aux_sym_9299 F / G) := by
  unfold aux_sym_10314.ex
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem exp_log_le_lem_88 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → AuxNs119)
    (hG : 0 < G) {v : ℝ} (aux_sym_6589 : aux_sym_9435 y ≤ v) : (aux_sym_10314.aux_sym_303 M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  refine (exp_le_lem_297 F _).trans ?_
  rw [aux_sym_10314.log_card_eq_lem_10]
  have := Real.log_natCast_nonneg (Fintype.card M)
  gcongr

theorem aux_eq_lem_3481 (a : aux_sym_10314) (c : AuxNs119) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact ((ite_eq_right h).trans (by rw [aux_sym_10314.aux_eq_lem_397 F a h])).trans (ite_eq_right h).symm

theorem sum_eq_lem_155 (t u : aux_sym_340 A) (z : ∀ v, (aux_sym_352 s t u).X v) :
    (aux_sym_352 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp only [aux_sym_352, aux_sym_10314.up, aux_sym_307, ite_mul, zero_mul, one_mul]
  exact sum_congr rfl fun ω _ => by convert Fintype.sum_ite_eq ω _

theorem log_card_eq_lem_21 {t u : aux_sym_340 A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0) (z : ∀ v, (aux_sym_352 s t u).X v) :
    (aux_sym_352 s t u).aux_decl_350 z = t.aux_sym_6643 + u.aux_sym_6643 - s * Real.log (Fintype.card A) := by
  have : ∑ v, (aux_sym_352 s t u).wt v (z v) = 0 := sum_eq_zero fun v _ => by
    rcases v with l | l
    exacts [ht l _, hu l _]
  rw [aux_sym_10314.aux_decl_350, this, zero_add]
  rfl

open Classical in
def aux_sym_6193 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : aux_sym_340 M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  aux_sym_6643 := c

theorem aux_lem_25349 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    AuxNs5165 (aux_sym_6193 M q c) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right h
  wt _ _ := rfl

private theorem log_card_lem_12 {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ) (q' : Q' → ℝ)
    (c c' : ℝ) : (aux_sym_352 s (aux_sym_6193 M q c) (aux_sym_6193 M q' c')).aux_sym_7606
      ((aux_sym_10314.aux_sym_303 M (aux_sym_352 s (aux_sym_6193 M q c) (aux_sym_6193 M q' c')).y).up (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine aux_sym_10314.aux_sym_7606.of_prod_lem id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
    fun z _ => ?_
  · rw [prod_const_one, one_mul, sum_eq_lem_155]
    refine (Fintype.sum_eq_single (α := M) (z (.inl none)) fun ω hω => ?_).trans ?_
    · exact mul_eq_zero_of_left ((aux_lem_25349 M q c).zero ω _ fun H => hω (congrFun H none).symm) _
    by_cases H : (fun l => z (.inl l)) = (fun _ => z (.inl none) : Option Q → M) ∧
        (fun l => z (.inr l)) = (fun _ => z (.inl none) : Option Q' → M)
    · have all : ∀ u, (Sum.rec (fun _ => id) (fun _ => id) u : (aux_sym_352 s (aux_sym_6193 M q c) (aux_sym_6193 M q' c')).X u → M) (z u) =
          z (.inl none) := by
        rintro (l | l)
        exacts [congrFun H.1 l, congrFun H.2 l]
      exact ((congrArg₂ (· * ·) (ite_eq_left H.1) (ite_eq_left H.2)).trans (mul_one 1)).trans
        (ite_eq_left fun u v => (all u).trans (all v).symm).symm
    · refine (mul_eq_zero.2 ((not_and_or.1 H).imp ((aux_lem_25349 M q c).zero _ _) ((aux_lem_25349 M q' c').zero _ _))).trans
        (ite_eq_right fun H' => H ?_).symm
      exact ⟨funext fun l => H' (.inl l) (.inl none), funext fun l => H' (.inr l) (.inl none)⟩
  · rw [log_card_eq_lem_21 (fun _ _ => rfl) fun _ _ => rfl]
    exact le_of_eq (by simp [aux_sym_10314.aux_decl_350, aux_sym_10314.up, aux_sym_10314.aux_sym_303, aux_sym_6193])

private theorem aux_sym_1181 {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : AuxNs119) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  rcases (h.1.trans h.2).eq_or_lt with rfl | hα
  · rw [le_antisymm h.2 h.1]
    exact left_mem_segment _ _ _
  · refine ⟨1 - a / α, a / α, sub_nonneg.2 ((div_le_one hα).2 h.2), div_nonneg h.1 hα.le, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [hα.ne']
    · simp; ring

theorem exp_log_le_lem_39 {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q'] {q : Q → ℝ} {q' : Q' → ℝ}
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ) (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s)
    (hG : 0 < G) :
    (aux_sym_352 s (aux_sym_6193 M q (-(γ / 2 * Real.log (Fintype.card M)))) (aux_sym_6193 M q' (-(α / 2 * Real.log (Fintype.card M))))).ex
      F G ≤ Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (log_card_lem_12 q q' _ _) hG).trans ?_
  set P : Fin 4 → AuxNs119 := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
  have top : ∀ a ∈ Set.Icc 0 γ, (!₂[a, s] : AuxNs119) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 2) (Set.mem_range_self 3) (aux_sym_1181 ha s)
  have low : ∀ a ∈ Set.Icc 0 α, (!₂[a, 0] : AuxNs119) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1) (aux_sym_1181 ha 0)
  have hV : aux_sym_9435 P ≤ s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    rw [hP, aux_lem_21165 hα hγ hs.le]
    have h₁ := (aux_le_lem_1960 (x := 0 - 0) hs).2
    have h₂ := (aux_le_lem_1960 (x := α - γ) hs).2
    have h₃ : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by field_simp; ring
    have h₄ : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
    linarith
  rw [aux_sym_10314.aux_eq_lem_1656]
  refine (mul_le_mul_of_nonneg_left (exp_log_le_lem_88 F M _ hG ((le_of_convex_lem_2 _ P ?_).trans hV))
    (Real.exp_pos _).le).trans_eq ?_
  · rintro ((_ | p) | (_ | p))
    · convert top 0 ⟨le_rfl, hγ⟩ using 1
      exact zero_add _
    · convert top _ (hq p) using 1
      ext i
      fin_cases i <;> simp [aux_sym_352, aux_sym_307, aux_sym_10314.up, aux_sym_6193]
    · convert low 0 ⟨le_rfl, hα⟩ using 1
      ext i
      fin_cases i <;> simp [aux_sym_352, aux_sym_307, aux_sym_10314.up, aux_sym_6193]
    · exact low _ (hq' p)
  · rw [← Real.exp_add]
    congr 1
    ring

open Classical in
def optionDef_130 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → AuxNs119) (c : ℝ) : aux_sym_340 Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  aux_sym_6643 := c

private theorem le_of_norm_lem_27 {V : Type} [Fintype V] (y : V → AuxNs119) (c : AuxNs119) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, ‖y v‖ ≤ R) :
    aux_sym_9435 (fun v => y v + c) ≤ Real.pi * R := by
  have := le_of_dist_lem y (fun _ => 0) hR fun v => by simpa using h v
  rwa [aux_eq_zero_lem_1873, zero_add, ← aux_eq_lem_15364 y c] at this

theorem norm_le_lem_18 {M Q : Type} [Fintype M] [Fintype Q] {q : Q → AuxNs119} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (c : ℝ) (l) : ‖(optionDef_130 M q c).d l‖ ≤ R := by
  rcases l with _ | p
  exacts [norm_zero.trans_le hR, hq p]

theorem exp_log_le_of_norm_lem_7 {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → AuxNs119} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) : (aux_sym_352 s (optionDef_130 M q c) (optionDef_130 M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  have h : (aux_sym_352 s (optionDef_130 M q c) (optionDef_130 M q c)).aux_sym_7606
      (((aux_sym_10314.aux_sym_303 M fun l => (optionDef_130 M q c).d l + !₂[0, s]).mul
        (aux_sym_10314.aux_sym_303 M fun l => (optionDef_130 M q c).d l + 0)).up (2 * c)) := by
    refine aux_sym_10314.aux_sym_7606.of_prod_lem id ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l)
      exacts [rfl, add_zero _]
    · rw [prod_const_one, one_mul, sum_eq_lem_155, Fintype.sum_unique]
      rfl
    · rw [log_card_eq_lem_21 (fun _ _ => rfl) fun _ _ => rfl]
      refine le_of_eq ?_
      rw [aux_sym_10314.aux_decl_350, sum_eq_zero (by rintro (l | l) - <;> rfl)]
      simp [aux_sym_10314.up, aux_sym_10314.aux_sym_303, aux_sym_10314.mul, optionDef_130, two_mul]
  refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F h hG).trans ?_
  rw [aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_6110]
  have h₁ := fun c' => exp_log_le_lem_88 F M _ hG (le_of_norm_lem_27 _ c' hR (norm_le_lem_18 (M := M) hR hq c))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (aux_sym_10314.aux_le_lem_863 _ _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem aux_eq_lem_3442 (e : B ≃ A) (t u : aux_sym_340 A) :
    (aux_sym_352 s (t.aux_sym_254 e) (u.aux_sym_254 e)).ex F G = (aux_sym_352 s t u).ex F G := by
  rw [← aux_eq_lem_8255, ← aux_eq_lem_8255, eq_of_matrix_lem_353 F e s G (fun _ : Unit => t) fun _ : Unit => u]

private theorem aux_lem_14568 {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, aux_sym_340 (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}
    (h : ∀ i, AuxNs5165 (e i) (ψ i)) :
    (aux_sym_340.aux_decl_151 e).aux_sym_7606 (((e 0).mul (aux_sym_340.aux_decl_151 fun i : Fin q => e i.succ)).aux_sym_254 (Fin.consEquiv M).symm) := by
  refine aux_lem_20382 (AuxNs5165.aux_decl_151 h) (((h 0).mul (AuxNs5165.aux_decl_151 fun i : Fin q => h i.succ)).aux_sym_254 _) ?_ ?_
    (Fin.sum_univ_succ fun i => (e i).aux_sym_6643).le
  · rintro ⟨i, l⟩
    induction i using Fin.cases with
    | zero => exact .inr ⟨.inl l, rfl⟩
    | succ i => exact .inr ⟨.inr ⟨i, l⟩, rfl⟩
  · rintro ⟨i, l⟩ ω ω' H
    induction i using Fin.cases with
    | zero => exact H (.inl l) rfl
    | succ i => exact H (.inr ⟨i, l⟩) rfl

theorem prod_le_lem_61 (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, aux_sym_340 (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, AuxNs5165 (t i) (ψ i)) (hu : ∀ i, AuxNs5165 (u i) (ψ' i)) :
    (aux_sym_352 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u)).ex F G ≤ ∏ i, (aux_sym_352 s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    have h : ∀ {e : ∀ i, aux_sym_340 (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}, (∀ i, AuxNs5165 (e i) (ψ i)) →
        (aux_sym_340.aux_decl_151 e).aux_sym_7606 (aux_sym_340.aux_decl_189 _) := fun h =>
      aux_lem_20382 (AuxNs5165.aux_decl_151 h) (AuxNs5165.aux_decl_189 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [aux_sym_340.aux_decl_151, aux_sym_340.aux_decl_189])
    refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_9262 (h ht) (h hu)) hG).trans_eq ?_
    have : Nonempty (∀ i, M i) := ⟨fun i => i.elim0⟩
    rw [aux_eq_lem_7942 F hs, Fin.prod_univ_zero]
  | succ q ih =>
    refine (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_9262 (aux_lem_14568 ht) (aux_lem_14568 hu)) hG).trans ?_
    rw [aux_eq_lem_3442, aux_eq_lem_7883, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih (fun i => ht i.succ) fun i => hu i.succ) (aux_sym_10314.aux_le_lem_863 _ _ _)

end aux_sym_4249.AuxNs65.AuxNs5422
