module

public import Proofs.Polynomial.PolyMatrixTendstoDefs
public import Proofs.Topology.FilterLogFinsetEq2
import Proofs.Topology.TendstoNhdsFilterLe4
import Proofs.Finset.FinsetSumNeZero
import Proofs.Finset.ExpFinsetSumLe

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)

def AuxNs563 (F F' : Flat) : Prop := ∀ x : AuxNs835 AuxNs119, F'.val x = F.val { x with y := fun v => aux_sym_4445 (x.y v) }

def aux_sym_10314.finsetDef_282 (a : aux_sym_10314) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace aux_sym_10314
variable (F : Flat) {G : ℝ} {a b c : aux_sym_10314}

theorem aux_le_lem_863 (G : ℝ) (a : aux_sym_10314) : 0 ≤ a.ex F G := by
  unfold ex
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem exp_eq_lem_79 (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.aux_sym_9299 F / G) := ite_eq_right h
theorem aux_eq_zero_lem_2009 (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

theorem exp_le_lem_351 (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.aux_sym_9299 F ≤ b.aux_sym_9299 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases h0 : a.T = 0
  · exact (aux_eq_zero_lem_2009 F G h0).trans_le (mul_nonneg (aux_le_lem_863 F G b) (Real.exp_pos _).le)
  · rw [exp_eq_lem_79 F G h0, exp_eq_lem_79 F G (h h0).1, ← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h h0).2 hG.le)

theorem aux_le_lem_5764 (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.aux_sym_9299 F ≤ b.aux_sym_9299 F) : a.ex F G ≤ b.ex F G := by
  simpa using exp_le_lem_351 F hG (s := 0) (by simpa using h)

theorem aux_lem_17856 (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := (Real.exp_pos _).trans_eq (exp_eq_lem_79 F G h).symm
theorem aux_eq_lem_2041 (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : aux_sym_10314) : a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases h0 : a.T = 0
  · rw [aux_eq_zero_lem_2009 F G h0, aux_eq_zero_lem_2009 F G' h0, Real.zero_rpow (div_pos hG hG').ne']
  · rw [exp_eq_lem_79 F G h0, exp_eq_lem_79 F G' h0, ← Real.exp_mul, div_mul_div_cancel₀ hG.ne']

theorem aux_eq_lem_4006 (a : aux_sym_10314) (c : ℝ) : (a.up c).aux_sym_9299 F = a.aux_sym_9299 F + c := (add_assoc ..).symm
theorem aux_eq_lem_1656 (a : aux_sym_10314) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [aux_eq_zero_lem_2009 F G h0, aux_eq_zero_lem_2009 F G (a := a.up c) h0, mul_zero]
  · rw [exp_eq_lem_79 F G h0, exp_eq_lem_79 F G (a := a.up c) h0, aux_eq_lem_4006, add_div, Real.exp_add, mul_comm]

theorem aux_sym_7606.aux_sym_169 (a : aux_sym_10314) : a.aux_sym_7606 a := Relation.ReflTransGen.refl
theorem aux_sym_7606.trans (h : a.aux_sym_7606 b) (h' : b.aux_sym_7606 c) : a.aux_sym_7606 c := Relation.ReflTransGen.trans h h'
theorem AuxNs57.aux_sym_4418 (h : a.AuxNs57 b) : a.aux_sym_7606 b := Relation.ReflTransGen.single h

theorem aux_sym_7606.of_prod_lem (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.aux_decl_350 z ≤ b.aux_decl_350 fun v => r v (z (h v))) : a.aux_sym_7606 b :=
  AuxNs57.aux_sym_4418 (AuxNs1794.AuxNs57.of_prod_lem h hy f r hT hw)
theorem aux_sym_7606.aux_le_lem_319 (h : a.aux_sym_7606 b) (h0 : a.T ≠ 0) : a.aux_sym_9299 F ≤ b.aux_sym_9299 F := AuxNs1794.aux_sym_7606.aux_le_lem_319 F h h0
theorem aux_sym_7606.aux_lem_7908 (h : a.aux_sym_7606 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  aux_le_lem_5764 F hG fun h0 => ⟨AuxNs1794.aux_sym_7606.aux_sym_356 h h0, AuxNs1794.aux_sym_7606.aux_le_lem_319 F h h0⟩
theorem AuxNs6552.aux_lem_7908 (h : a.AuxNs6552 b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  aux_le_lem_5764 F hG fun h0 => ⟨AuxNs1794.AuxNs6552.aux_sym_356 h h0, AuxNs1794.AuxNs6552.aux_le_lem_319 F h h0⟩

theorem aux_eq_lem_8492 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).aux_sym_9299 F = a.aux_sym_9299 F + b.aux_sym_9299 F := AuxNs1794.aux_eq_lem_8492 F ha hb
theorem aux_eq_lem_6110 (a b : aux_sym_10314) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [aux_eq_zero_lem_2009 F G ha, zero_mul]
    exact aux_eq_zero_lem_2009 F G (funext fun _ => mul_eq_zero_of_left (congrFun ha _) _)
  by_cases hb : b.T = 0
  · rw [aux_eq_zero_lem_2009 F G hb, mul_zero]
    exact aux_eq_zero_lem_2009 F G (funext fun _ => mul_eq_zero_of_right _ (congrFun hb _))
  rw [exp_eq_lem_79 F G ha, exp_eq_lem_79 F G hb, exp_eq_lem_79 F G (AuxNs1794.aux_ne_zero_lem_26 ha hb), aux_eq_lem_8492 F ha hb, add_div,
    Real.exp_add]

theorem log_card_eq_lem_10 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → AuxNs119) :
    (aux_sym_303 M y).aux_sym_9299 F = aux_sym_9435 y * Real.log (Fintype.card M) := by
  classical
  have hT : (aux_sym_303 M y).T = finset_aux (A := M) univ := funext fun z : V → M => by
    by_cases h : ∀ u v, z u = z v
    · exact (ite_eq_left h).trans (ite_eq_left fun u _ v _ => h u v).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)).symm
  rw [← AuxNs1794.aux_eq_lem_6618 F, ← F.aux_sym_303, ← aux_eq_lem_4486, ← AuxNs2581.aux_eq_lem_5975 _ (ne_zero_of_finset_lem_31 _)]
  exact (add_zero _).trans (congrArg (fun T => (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 (X := fun _ => M) T 0) hT)

theorem aux_lem_12981 {ι : Type} [Fintype ι] (a : aux_sym_10314) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G) (h : aux_sym_9435 a.y ≤ G) :
    (a.auxDef_7188 (∑ i, T i)).ex F G ≤ ∑ i, (a.auxDef_7188 (T i)).ex F G := by
  classical
  by_cases h0 : ∑ i, T i = 0
  · exact (aux_eq_zero_lem_2009 F G (a := a.auxDef_7188 _) h0).trans_le (sum_nonneg fun _ _ => aux_le_lem_863 ..)
  have h1 := mul_le_mul_of_nonneg_right
    ((auxDef_11793 F.toAuxStruct18 a.y).exp_sum_ne_zero_lem T a.wt ((AuxNs1794.aux_eq_lem_6618 F a.y).trans_le h) hG h0) (Real.exp_pos (a.aux_sym_6643 / G)).le
  rw [← Real.exp_add, ← add_div, sum_mul, sum_filter] at h1
  refine (exp_eq_lem_79 F G (a := a.auxDef_7188 _) h0).trans_le (h1.trans_eq (sum_congr rfl fun i _ => ?_))
  split_ifs with hi
  · rw [← Real.exp_add, ← add_div]
    exact (exp_eq_lem_79 F G (a := a.auxDef_7188 _) hi).symm
  · exact (aux_eq_zero_lem_2009 F G (a := a.auxDef_7188 _) (not_not.1 hi)).symm

open Classical in
theorem sum_le_of_finset_lem_109 {M : Type} [Fintype M] (a : aux_sym_10314) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.finsetDef_282 S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ aux_sym_9435 fun v : S => a.y v) :
    ∑ m, (a.auxDef_7188 fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  set T : M → (∀ v, a.X v) → ℚ := fun m x => if c v₀ (x v₀) = m then a.T x else 0 with hT
  by_cases h0 : a.T = 0
  · refine (sum_eq_zero fun m _ => aux_eq_zero_lem_2009 F G (funext fun x => ?_)).trans_le (aux_le_lem_863 ..)
    exact (ite_congr rfl (fun _ => congrFun h0 x) fun _ => rfl).trans (ite_self _)
  rw [exp_eq_lem_79 F G h0, ← Fintype.sum_subtype_add_sum_subtype (T · ≠ 0),
    sum_eq_zero (s := (univ : Finset {m // ¬T m ≠ 0})) fun m _ => aux_eq_zero_lem_2009 F G (not_not.1 m.2), add_zero]
  exact (sum_congr rfl fun m _ => exp_eq_lem_79 F G m.2).trans_le
    (AuxNs1794.exp_sum_le_of_finset_lem F a S c hc h₀ hG h (fun m : {m // T m ≠ 0} => m.1) (fun m => m.2) Subtype.val_injective)

theorem exp_log_le_of_finset_lem_3 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : aux_sym_10314) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.finsetDef_282 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → AuxNs119) (hG : 0 < G) :
    (a.aux_sym_5038 v₀ (c v₀) q).ex F G ≤ a.ex F G *
      Real.exp ((aux_sym_9435 (Sum.elim (fun v : S => a.y v) q) - aux_sym_9435 fun v : S => a.y v) * Real.log (Fintype.card M) / G) :=
  exp_le_lem_351 F hG fun h => by
    classical
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    have h0 : a.T ≠ 0 := Function.ne_iff.2 ⟨_, (ite_ne_right_iff.1 hz).2⟩
    exact ⟨h0, AuxNs1794.log_card_le_of_finset_lem_4 F a v₀ q c h0 S hc h₀⟩

theorem aux_lem_31727 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : aux_sym_10314) (v₀ : a.V) (c : a.X v₀ → M)
    (q : Q → AuxNs119) : a.aux_sym_7606 (a.aux_sym_5038 v₀ c q) := AuxNs57.aux_sym_4418 (AuxNs1794.aux_lem_18141 a v₀ c q)

theorem exp_log_le_lem_99 {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M] [MulAction.IsPretransitive Γ M] [Fintype Q]
    [DecidableEq Q] (a : aux_sym_10314) (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M) (hc : ∀ g x, c (ρ v₀ g x) = g • c x)
    (q : Q → AuxNs119) (hG : 0 < G) :
    a.ex F G * Real.exp ((aux_sym_9435 (Sum.elim a.y q) - aux_sym_9435 a.y) * Real.log (Fintype.card M) / G) ≤
      (a.aux_sym_5038 v₀ c q).ex F G := by
  rw [mul_comm, ← aux_eq_lem_1656]
  refine aux_le_lem_5764 F hG fun h0 => ⟨AuxNs1794.AuxNs57.aux_sym_356 (AuxNs1794.aux_lem_18141 ..) h0, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨c', rfl⟩ : ∃ c' : ∀ v, a.X v → M, c' v₀ = c :=
    ⟨Function.update (fun _ _ => c (x v₀)) v₀ c, Function.update_self ..⟩
  exact (aux_eq_lem_4006 ..).trans_le (AuxNs1794.log_card_le_lem_37 F a v₀ q c' ρ h0 hT hw hc)

theorem aux_le_lem_2903 {M : Type} [Fintype M] (a : aux_sym_10314) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → aux_sym_10314)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.auxDef_14259 v₀ fun x => (Y (c x)).aux_sym_9299 F).ex F G ≤ (a.optionDef_2 v₀ c Y).ex F G :=
  aux_le_lem_5764 F hG fun h0 => ⟨AuxNs1794.aux_ne_zero_lem_1129 v₀ c h0 hY, AuxNs1794.aux_le_lem_630 F v₀ c h0 hY⟩

open Classical in
theorem exp_log_le_of_finset_lem_2 {M : Type} [Fintype M] (a : aux_sym_10314) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.finsetDef_282 S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → aux_sym_10314) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.optionDef_2 v₀ (c v₀) Y).ex F G ≤ (a.auxDef_14259 v₀ fun x => (Y (c v₀ x)).aux_sym_9299 F).ex F G *
      Real.exp ((aux_sym_9435 (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) - aux_sym_9435 fun v : S => a.y v) *
        Real.log (Fintype.card M) / G) := by
  refine le_trans ?_ (exp_log_le_of_finset_lem_3 F (a.auxDef_14259 v₀ fun x => (Y (c v₀ x)).aux_sym_9299 F) S c hc h₀ _ hG)
  refine le_trans (aux_le_lem_5764 F hG fun h => ?_) ((AuxNs1794.aux_lem_25189 v₀ (c v₀) _ _).aux_sym_4418.aux_lem_7908 F hG)
  have h0 : a.T ≠ 0 := fun h0 => h (funext fun _ => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := AuxNs1794.AuxNs57.aux_sym_356 (AuxNs1794.aux_lem_18141 a v₀ (c v₀) fun p : Σ m, (Y m).V => (Y p.1).y p.2) h0
  exact ⟨h1, AuxNs1794.aux_le_lem_2102 F v₀ (c v₀) h0 hY⟩

theorem aux_le_lem_3174 (a : aux_sym_10314) (y y' : a.V → AuxNs119) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hG : 0 < G) :
    (a.aux_sym_5931 ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.aux_sym_5931 y w c).ex F G ^ (1 - θ) * (a.aux_sym_5931 y' w' c').ex F G ^ θ := by
  by_cases h0 : a.T = 0
  · exact (ite_eq_left h0).trans_le
      (mul_nonneg (Real.rpow_nonneg (aux_le_lem_863 ..) _) (Real.rpow_nonneg (aux_le_lem_863 ..) _))
  have h := (convex_lem_8 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) (sub_nonneg.2 hθ.2) hθ.1
    (sub_add_cancel ..)
  have hex (y w c) : (a.aux_sym_5931 y w c).ex F G = Real.exp (((auxDef_11793 F.toAuxStruct18 y).auxDef_2674 a.T w + c) / G) := ite_eq_right h0
  rw [hex, hex, hex, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((add_le_add_left h _).trans_eq ?_) hG.le)
  simp only [smul_eq_mul]
  ring

theorem aux_eq_lem_9117 (hF : F.AuxNs5223) (a : aux_sym_10314) {t : ℝ} (ht : 0 ≤ t) : (a.aux_sym_226 t).aux_sym_9299 F = t * a.aux_sym_9299 F :=
  (congrArg (· + t * a.aux_sym_6643) (aux_eq_lem_14546 F hF a.y a.wt ht)).trans (mul_add ..).symm
theorem aux_eq_lem_1475 (hF : F.AuxNs5223) (a : aux_sym_10314) {t : ℝ} (ht : 0 < t) : (a.aux_sym_226 t).ex F (t * G) = a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [aux_eq_zero_lem_2009 F G h0, aux_eq_zero_lem_2009 F _ (a := a.aux_sym_226 t) h0]
  · rw [exp_eq_lem_79 F G h0, exp_eq_lem_79 F _ (a := a.aux_sym_226 t) h0, aux_eq_lem_9117 F hF a ht.le, mul_div_mul_left _ _ ht.ne']

theorem aux_eq_lem_397 (a : aux_sym_10314) (h : a.T ≠ 0) (c : AuxNs119) : (a.shift c).aux_sym_9299 F = a.aux_sym_9299 F :=
  have _ := h
  congrArg (· + a.aux_sym_6643) (aux_eq_lem_14104 F a.y a.wt c)

theorem aux_eq_lem_4647 {F F' : Flat} (h : AuxNs563 F F') (a : aux_sym_10314) : a.aux_sym_9299 F' = a.aux_sym_159.aux_sym_9299 F := by
  have h1 (n : ℕ) (R : (∀ v, Fin n → a.X v) → ℚ) : F'.val (aux_sym_2072 R a.y) = F.val (aux_sym_2072 R fun v => aux_sym_4445 (a.y v)) := h _
  change _ = (auxDef_11793 F.toAuxStruct18 fun v => aux_sym_4445 (a.y v)).auxDef_2674 a.T a.wt + a.aux_sym_6643
  simp only [aux_sym_9299, AuxNs2581.auxDef_2674, aux_eq_lem_4486, h1]
end aux_sym_10314

theorem aux_exists_lem_235 (F : Flat) (h : F.AuxNs5223) : ∃ F' : Flat, F'.AuxNs5223 ∧ AuxNs563 F F' := aux_eq_lem_12346 F h
theorem AuxNs563.symm {F F' : Flat} (h : AuxNs563 F F') : AuxNs563 F' F := fun x => by
  have h2 (p : AuxNs119) : aux_sym_4445 (aux_sym_4445 p) = p := by
    ext i
    fin_cases i <;> simp [aux_sym_4445]
  simp only [h _, h2]

end aux_sym_4249.AuxNs65
