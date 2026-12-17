module

public import Proofs.Polynomial.PolyMatrixTendstoDefs2
public import Proofs.Topology.FilterLogFinsetEq5
import Proofs.Topology.TendstoNhdsFilterLe21
import Proofs.Finset.FinsetOptionSumNeZero
import Proofs.Finset.ExpFinsetSumLe5

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)

def AuxNs563 (F F' : Flat) : Prop :=
  ∀ x : AuxNs835 AuxNs119, F'.val x = F.val { x with y := fun v => aux_sym_4445 (x.y v) }

def aux_sym_10314.finsetDef_282 (a : aux_sym_10314) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace aux_sym_10314
variable (F : Flat) {G : ℝ} {a b c : aux_sym_10314}

private theorem aux_sym_3134 {V : Type} [Fintype V] [DecidableEq V] (y : V → AuxNs119) : F.g y = aux_sym_9435 y := by
  cases isEmpty_or_nonempty V
  · rw [AuxStruct18.g, F.aux_sym_10984] <;> simp [Flat.aux_sym_9435]
  · exact F.aux_eq_lem_6618 y

theorem aux_le_lem_863 (G : ℝ) (a : aux_sym_10314) : 0 ≤ a.ex F G := by
  unfold ex; split_ifs <;> positivity

theorem exp_eq_lem_79 (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.aux_sym_9299 F / G) := by
  simp [ex, h]
theorem aux_eq_zero_lem_2009 (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := by
  simp [ex, h]

theorem exp_le_lem_351 (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.aux_sym_9299 F ≤ b.aux_sym_9299 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases ha : a.T = 0
  · rw [aux_eq_zero_lem_2009 F G ha]; exact mul_nonneg (aux_le_lem_863 F G b) (Real.exp_pos _).le
  obtain ⟨hb, hle⟩ := h ha
  rw [exp_eq_lem_79 F G ha, exp_eq_lem_79 F G hb, ← Real.exp_add, Real.exp_le_exp, ← add_div]
  gcongr

theorem aux_le_lem_5764 (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.aux_sym_9299 F ≤ b.aux_sym_9299 F) :
    a.ex F G ≤ b.ex F G := by
  simpa using exp_le_lem_351 F hG (s := 0) (by simpa using h)

theorem aux_lem_17856 (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := by
  rw [exp_eq_lem_79 F G h]; exact Real.exp_pos _
theorem aux_eq_lem_2041 (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : aux_sym_10314) :
    a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases ha : a.T = 0
  · rw [aux_eq_zero_lem_2009 F _ ha, aux_eq_zero_lem_2009 F _ ha, Real.zero_rpow (div_pos hG hG').ne']
  rw [exp_eq_lem_79 F _ ha, exp_eq_lem_79 F _ ha, ← Real.exp_mul]
  congr 1; field_simp

theorem aux_eq_lem_4006 (a : aux_sym_10314) (c : ℝ) : (a.up c).aux_sym_9299 F = a.aux_sym_9299 F + c := by
  exact (add_assoc _ _ _).symm
theorem aux_eq_lem_1656 (a : aux_sym_10314) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases ha : a.T = 0
  · rw [aux_eq_zero_lem_2009 F G ha, aux_eq_zero_lem_2009 F G (a := a.up c) ha, mul_zero]
  rw [exp_eq_lem_79 F G ha, exp_eq_lem_79 F G (a := a.up c) ha, aux_eq_lem_4006, ← Real.exp_add, add_div,
    add_comm]

theorem aux_sym_7606.aux_sym_169 (a : aux_sym_10314) : a.aux_sym_7606 a := Relation.ReflTransGen.refl
theorem aux_sym_7606.trans (h : a.aux_sym_7606 b) (h' : b.aux_sym_7606 c) : a.aux_sym_7606 c := Relation.ReflTransGen.trans h h'
theorem AuxNs57.aux_sym_4418 (h : a.AuxNs57 b) : a.aux_sym_7606 b := Relation.ReflTransGen.single h

theorem aux_sym_7606.of_prod_lem (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.aux_decl_350 z ≤ b.aux_decl_350 fun v => r v (z (h v))) : a.aux_sym_7606 b :=
  (AuxNs1794.AuxNs57.of_prod_lem h hy f r hT hw).aux_sym_4418

private theorem aux_sym_7606.both (h : a.aux_sym_7606 b) (h0 : a.T ≠ 0) : b.T ≠ 0 ∧ a.aux_sym_9299 F ≤ b.aux_sym_9299 F := by
  induction h with
  | refl => exact ⟨h0, le_rfl⟩
  | tail _ hs ih =>
    exact ⟨AuxNs1794.AuxNs57.aux_sym_356 hs ih.1, ih.2.trans (AuxNs1794.AuxNs57.aux_le_lem_319 F hs ih.1)⟩

theorem aux_sym_7606.aux_le_lem_319 (h : a.aux_sym_7606 b) (h0 : a.T ≠ 0) : a.aux_sym_9299 F ≤ b.aux_sym_9299 F := (h.both F h0).2
theorem aux_sym_7606.aux_lem_7908 (h : a.aux_sym_7606 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  aux_le_lem_5764 F hG (h.both F)
theorem AuxNs6552.aux_lem_7908 (h : a.AuxNs6552 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  aux_le_lem_5764 F hG fun h0 =>
    ⟨AuxNs1794.AuxNs6552.aux_sym_356 h h0, AuxNs1794.AuxNs6552.aux_le_lem_319 F h h0⟩

theorem aux_eq_lem_8492 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).aux_sym_9299 F = a.aux_sym_9299 F + b.aux_sym_9299 F :=
  AuxNs1794.aux_eq_lem_8492 F ha hb
theorem aux_eq_lem_6110 (a b : aux_sym_10314) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [aux_eq_zero_lem_2009 F G ha, zero_mul, aux_eq_zero_lem_2009]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [ha]; exact zero_mul _
  by_cases hb : b.T = 0
  · rw [aux_eq_zero_lem_2009 F G hb, mul_zero, aux_eq_zero_lem_2009]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [hb]; exact mul_zero _
  rw [exp_eq_lem_79 F G ha, exp_eq_lem_79 F G hb,
    exp_eq_lem_79 F G (AuxNs1794.aux_ne_zero_lem_26 ha hb), aux_eq_lem_8492 F ha hb, add_div, Real.exp_add]

theorem log_card_eq_lem_10 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → AuxNs119) : (aux_sym_303 M y).aux_sym_9299 F = aux_sym_9435 y * Real.log (Fintype.card M) := by
  classical
  have hT : (aux_sym_303 M y).T = finset_aux univ := by
    funext (z : V → M); simp only [aux_sym_303, finset_aux]
    congr 1; exact propext ⟨fun h u _ v _ => h u v, fun h u v => h u (mem_univ _) v (mem_univ _)⟩
  have h0 : (aux_sym_303 M y).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary M,
    (by simp [hT, finset_aux] : (aux_sym_303 M y).T (fun _ => Classical.arbitrary M) = 1).trans_ne one_ne_zero⟩
  rw [aux_sym_9299, show (aux_sym_303 M y).wt = 0 from rfl, AuxNs2581.aux_eq_lem_5975 _ h0, hT]
  exact (add_zero _).trans ((F.aux_sym_303 (A := M) y).trans (by rw [aux_sym_3134]))

theorem aux_lem_12981 {ι : Type} [Fintype ι] (a : aux_sym_10314) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G)
    (h : aux_sym_9435 a.y ≤ G) : (a.auxDef_7188 (∑ i, T i)).ex F G ≤ ∑ i, (a.auxDef_7188 (T i)).ex F G := by
  by_cases hs : ∑ i, T i = 0
  · exact (aux_eq_zero_lem_2009 (a := a.auxDef_7188 _) F G hs).trans_le (sum_nonneg fun i _ => aux_le_lem_863 F G _)
  have e : ∀ U, U ≠ 0 → (a.auxDef_7188 U).ex F G =
      Real.exp ((auxDef_11793 F.toAuxStruct18 a.y).auxDef_2674 U a.wt / G) * Real.exp (a.aux_sym_6643 / G) := fun U hU => by
    rw [exp_eq_lem_79 F G hU, ← Real.exp_add, ← add_div]; rfl
  rw [e _ hs]
  refine (mul_le_mul_of_nonneg_right (AuxNs2581.exp_sum_ne_zero_lem _ T a.wt (by simpa [auxDef_11793, aux_sym_3134] using h)
    hG hs) (Real.exp_pos _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun m hm => (e _ (mem_filter.1 hm).2).ge).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => aux_le_lem_863 F G _

open Classical in
theorem sum_le_of_finset_lem_109 {M : Type} [Fintype M] (a : aux_sym_10314) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.finsetDef_282 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ aux_sym_9435 fun v : S => a.y v) :
    ∑ m, (a.auxDef_7188 fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  by_cases ha : a.T = 0
  · rw [aux_eq_zero_lem_2009 F G ha]
    exact (sum_eq_zero fun m _ => aux_eq_zero_lem_2009 F G (by
      funext x; show ite _ _ _ = (0 : ℚ); split_ifs <;> [exact congr_fun ha x; rfl])).le
  rw [exp_eq_lem_79 F G ha, ← Fintype.sum_subtype_add_sum_subtype
    (fun m => (fun x => if c v₀ (x v₀) = m then a.T x else 0) = 0)]
  rw [Fintype.sum_eq_zero _ fun m => aux_eq_zero_lem_2009 F G m.2, zero_add]
  exact (sum_congr rfl fun m _ => exp_eq_lem_79 F G m.2).trans_le
    (AuxNs1794.exp_sum_le_of_finset_lem F a S c hc h₀ hG h Subtype.val (fun i => i.2) Subtype.val_injective)

theorem exp_log_le_of_finset_lem_3 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : aux_sym_10314) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.finsetDef_282 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → AuxNs119) (hG : 0 < G) :
    (a.aux_sym_5038 v₀ (c v₀) q).ex F G ≤ a.ex F G * Real.exp ((aux_sym_9435 (Sum.elim (fun v : S => a.y v) q) -
      aux_sym_9435 fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  refine exp_le_lem_351 F hG fun h0 => ?_
  have ha : a.T ≠ 0 := fun ha => h0 (by
    funext z; unfold aux_sym_5038; dsimp only; rw [ha]; split <;> rfl)
  exact ⟨ha, AuxNs1794.log_card_le_of_finset_lem_4 F a v₀ q c ha S hc h₀⟩

theorem aux_lem_31727 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : aux_sym_10314) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → AuxNs119) : a.aux_sym_7606 (a.aux_sym_5038 v₀ c q) :=
  (AuxNs1794.aux_lem_18141 a v₀ c q).aux_sym_4418

theorem exp_log_le_lem_99 {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M]
    [MulAction.IsPretransitive Γ M] [Fintype Q] [DecidableEq Q] (a : aux_sym_10314)
    (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M)
    (hc : ∀ g x, c (ρ v₀ g x) = g • c x) (q : Q → AuxNs119) (hG : 0 < G) :
    a.ex F G * Real.exp ((aux_sym_9435 (Sum.elim a.y q) - aux_sym_9435 a.y) * Real.log (Fintype.card M) / G) ≤
      (a.aux_sym_5038 v₀ c q).ex F G := by
  by_cases ha : a.T = 0
  · simpa [aux_eq_zero_lem_2009 F G ha] using aux_le_lem_863 F G _
  obtain ⟨x, -⟩ := Function.ne_iff.1 ha
  have key := AuxNs1794.log_card_le_lem_37 F a v₀ q (Function.update (fun _ _ => c (x v₀)) v₀ c) ρ ha
    hT hw (by simpa using hc)
  simp only [Function.update_self] at key
  rw [mul_comm, ← aux_eq_lem_1656]
  exact aux_le_lem_5764 F hG fun _ =>
    ⟨AuxNs1794.AuxNs57.aux_sym_356 (AuxNs1794.aux_lem_18141 a v₀ c q) ha, by rw [aux_eq_lem_4006]; exact key⟩

theorem aux_le_lem_2903 {M : Type} [Fintype M] (a : aux_sym_10314) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → aux_sym_10314)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.auxDef_14259 v₀ fun x => (Y (c x)).aux_sym_9299 F).ex F G ≤ (a.optionDef_2 v₀ c Y).ex F G := by
  by_cases ha : a.T = 0
  · rw [aux_eq_zero_lem_2009 F G (a := a.auxDef_14259 _ _) ha]; exact aux_le_lem_863 F G _
  exact aux_le_lem_5764 F hG fun _ =>
    ⟨AuxNs1794.aux_ne_zero_lem_1129 v₀ c ha hY, AuxNs1794.aux_le_lem_630 F v₀ c ha hY⟩

open Classical in
theorem exp_log_le_of_finset_lem_2 {M : Type} [Fintype M] (a : aux_sym_10314) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.finsetDef_282 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → aux_sym_10314) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.optionDef_2 v₀ (c v₀) Y).ex F G ≤ (a.auxDef_14259 v₀ fun x => (Y (c v₀ x)).aux_sym_9299 F).ex F G *
      Real.exp ((aux_sym_9435 (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) -
        aux_sym_9435 fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  by_cases ha : a.T = 0
  · rw [aux_eq_zero_lem_2009 F G (a := a.optionDef_2 _ _ _) (by
    funext z; show a.T _ * _ = (0 : ℚ); rw [ha]; exact zero_mul _)]
    exact mul_nonneg (aux_le_lem_863 F G _) (Real.exp_pos _).le
  have hs := AuxNs1794.aux_lem_25189 v₀ (c v₀) (fun p : Σ m, (Y m).V => (Y p.1).y p.2)
    fun x => (Y (c v₀ x)).aux_sym_9299 F
  have h1 := AuxNs1794.AuxNs57.aux_sym_356 (AuxNs1794.aux_lem_18141 a v₀ (c v₀)
    fun p : Σ m, (Y m).V => (Y p.1).y p.2) ha
  refine (aux_le_lem_5764 F hG fun _ => ⟨AuxNs1794.AuxNs57.aux_sym_356 hs h1,
    (AuxNs1794.aux_le_lem_2102 F v₀ (c v₀) ha hY).trans (AuxNs1794.AuxNs57.aux_le_lem_319 F hs h1)⟩).trans
    (exp_log_le_of_finset_lem_3 F (a.auxDef_14259 v₀ _) S c hc h₀ (fun p : Σ m, (Y m).V => (Y p.1).y p.2) hG)

theorem aux_le_lem_3174 (a : aux_sym_10314) (y y' : a.V → AuxNs119) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hG : 0 < G) :
    (a.aux_sym_5931 ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.aux_sym_5931 y w c).ex F G ^ (1 - θ) * (a.aux_sym_5931 y' w' c').ex F G ^ θ := by
  by_cases ha : a.T = 0
  · rw [show ∀ y w c, (a.aux_sym_5931 y w c).ex F G = 0 from fun _ _ _ => aux_eq_zero_lem_2009 F G ha]
    exact mul_nonneg (Real.rpow_nonneg (aux_le_lem_863 F G _) _) (Real.rpow_nonneg (aux_le_lem_863 F G _) _)
  have aux_sym_6589 := (convex_lem_8 F ha).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w'))
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at aux_sym_6589
  have E : ∀ y w c, (a.aux_sym_5931 y w c).ex F G = Real.exp (((auxDef_11793 F.toAuxStruct18 y).auxDef_2674 a.T w + c) / G) :=
    fun _ _ _ => exp_eq_lem_79 F G ha
  rw [E, E, E, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    Real.exp_le_exp, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  gcongr ?_ / _
  linarith

theorem aux_eq_lem_9117 (hF : F.AuxNs5223) (a : aux_sym_10314) {t : ℝ} (ht : 0 ≤ t) : (a.aux_sym_226 t).aux_sym_9299 F = t * a.aux_sym_9299 F := by
  rw [aux_sym_9299, aux_sym_9299, mul_add, ← aux_eq_lem_14546 F hF a.y a.wt ht]; rfl
theorem aux_eq_lem_1475 (hF : F.AuxNs5223) (a : aux_sym_10314) {t : ℝ} (ht : 0 < t) :
    (a.aux_sym_226 t).ex F (t * G) = a.ex F G := by
  by_cases ha : a.T = 0
  · rw [aux_eq_zero_lem_2009 F _ ha, aux_eq_zero_lem_2009 F _ (a := a.aux_sym_226 t) ha]
  rw [exp_eq_lem_79 F _ ha, exp_eq_lem_79 F _ (a := a.aux_sym_226 t) ha, aux_eq_lem_9117 F hF a ht.le,
    mul_div_mul_left _ _ ht.ne']

theorem aux_eq_lem_397 (a : aux_sym_10314) (h : a.T ≠ 0) (c : AuxNs119) : (a.shift c).aux_sym_9299 F = a.aux_sym_9299 F := by
  exact congrArg (· + a.aux_sym_6643) (aux_eq_lem_14104 F a.y a.wt c)

theorem aux_eq_lem_4647 {F F' : Flat} (h : AuxNs563 F F') (a : aux_sym_10314) : a.aux_sym_9299 F' = a.aux_sym_159.aux_sym_9299 F := by
  simp only [aux_sym_9299, aux_sym_159, aux_sym_5931, AuxNs2581.auxDef_2674, auxDef_11793, h _]
  rfl
end aux_sym_10314

theorem aux_exists_lem_235 (F : Flat) (h : F.AuxNs5223) : ∃ F' : Flat, F'.AuxNs5223 ∧ AuxNs563 F F' :=
  aux_eq_lem_12346 F h
theorem AuxNs563.symm {F F' : Flat} (h : AuxNs563 F F') : AuxNs563 F' F := by
  intro x
  have r : ∀ p : AuxNs119, aux_sym_4445 (aux_sym_4445 p) = p := fun p => by ext i; fin_cases i <;> simp [aux_sym_4445]
  rw [h]; cases x; simp [r]

end aux_sym_4249.AuxNs65
