module

public import Proofs.CoreArithmetic.CoreArithmeticNs662CoreArithmeticEq
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem core_arithmetic_le_lem_2768 (φ : CoreArithmeticNs1488 V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v)) (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) : φ.IsAbsExistsPred88 S ws ≤ φ.IsAbsExistsPred88 T wt := by
  have h : PolynomialRingsNs1934 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (PolynomialRingsNs1934.core_arithmetic_eq_lem_114 _ _).tensorLiouvilleDef_10 f p h1 h2 fun _ _ => sum_le_sum fun _ _ => hw _ _
  refine φ.core_arithmetic_le_lem_1420 h0 fun n τ hp => φ.core_arithmetic_le_of_sum_lem_10 (PolynomialRingsNs1934.poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.tensorPower n

structure CoreArithmeticCatNs (V : Type) : Type 1 where
  U : Type
  X : Type
  [val_fld_6090 : Fintype U]
  [prop_fld_1054 : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] CoreArithmeticCatNs.val_fld_6090 CoreArithmeticCatNs.prop_fld_1054

namespace CoreArithmeticCatNs
variable (N : CoreArithmeticCatNs V)

def sum_iff_lem_44 (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem core_arithmetic_exists_lem_910 (u : N.U) : N.sum_iff_lem_44 (N.l u) = N.c u := by
  rw [sum_iff_lem_44, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp), ite_eq_left rfl]

variable {N} in
theorem core_arithmetic_exists_lem_970 {z : V → N.X} (h : N.sum_iff_lem_44 z ≠ 0) : ∃ u, z = N.l u := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, core_arithmetic_eq_lem_17136 hu⟩

variable {N} in
theorem witt_subspace_ne_zero_lem_298 (h : ∃ u, N.c u ≠ 0) : N.sum_iff_lem_44 ≠ 0 :=
  let ⟨u, hu⟩ := h
  Function.ne_iff.2 ⟨N.l u, N.core_arithmetic_exists_lem_910 u ▸ hu⟩

def val (φ : CoreArithmeticNs1488 V) (o : V) (w : N.X → ℝ) : ℝ := φ.IsAbsExistsPred88 N.sum_iff_lem_44 fun v a => if v = o then w a else 0

variable {N} {N' : CoreArithmeticCatNs V} (φ : CoreArithmeticNs1488 V) (o : V)

private theorem sum_exists_lem_40 {A : Type} (w : A → ℝ) (x : V → A) : ∑ v, (if v = o then w (x v) else 0) = w (x o) := by
  simp

theorem core_arithmetic_le_lem_1898 (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ} (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.core_arithmetic_le_of_sum_lem_52 (witt_subspace_ne_zero_lem_298 h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := core_arithmetic_exists_lem_970 hx
  rw [sum_exists_lem_40, sum_exists_lem_40]
  exact h u

theorem val_le_lem_2 (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) : N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))
  set A : V → N'.X → N.X → ℤ := fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0 with hA
  have h_eq_hyp_322 (x : V → N'.X) (u : N.U) : (∀ v, A v (x v) (N.l u v) ≠ 0) ↔ ∃ u', e u' = u ∧ x = N'.l u' := by
    simp only [hA, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h' => h'.2
      refine ⟨u', rfl, funext fun v => ?_⟩
      obtain ⟨u'', h1, h2⟩ := h v
      exact h1.symm.trans (hl _ _ v h2)
    · rintro ⟨u', rfl, rfl⟩ v
      exact ⟨u', rfl, rfl⟩
  have mvpoly_poly_tot_deg_le_lem_206 (x : V → N'.X) (u : N.U) :
      ∏ v, (A v (x v) (N.l u v) : ℚ) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun v _ => by
        have := (h_eq_hyp_322 x u).2 h v
        simp only [hA] at this ⊢
        rw [ite_eq_left (ite_ne_right_iff.1 this).1, Int.cast_one]
    · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := not_forall.1 (mt (h_eq_hyp_322 x u).1 h)
      exact prod_eq_zero (mem_univ v) (by rw [not_not.1 core_arithmetic_eq_lem_15176, Int.cast_zero])
  refine φ.core_arithmetic_le_of_sum_lem_6 A (fun x => ?_) (witt_subspace_ne_zero_lem_298 h0) fun x z hz hx => ?_
  · have h1 : tensorLiouvilleDef_120 (fun v a b => (A v a b : ℚ)) N.sum_iff_lem_44 x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [tensorLiouvilleDef_120, sum_iff_lem_44, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    rw [h1, sum_iff_lem_44]
    refine Fintype.sum_of_injective e he _ _ (fun u hu => ?_) fun u => ?_
    · rw [mvpoly_poly_tot_deg_le_lem_206, ite_eq_right (fun ⟨u', h, _⟩ => hu ⟨u', h⟩), zero_mul]
    · simp only [mvpoly_poly_tot_deg_le_lem_206, he.eq_iff, exists_eq_left, hc, ite_mul, one_mul, zero_mul]
  · obtain ⟨u, rfl⟩ := core_arithmetic_exists_lem_970 hz
    obtain ⟨u', rfl, rfl⟩ := (h_eq_hyp_322 x u).1 hx
    rw [sum_exists_lem_40, sum_exists_lem_40]
    exact hw u'

theorem matrix_linear_eq_lem_226 (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  have hinv := Function.surjInv_eq hs
  refine le_antisymm (val_le_lem_2 φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0 fun u => (hw u).le)
    (val_le_lem_2 φ o (Function.surjInv hs) (fun u => by rw [← hc, hinv]) (fun u u' v h => ?_)
      (fun u _ => ⟨e u, he (hinv _)⟩) (h0.elim fun u hu => ⟨e u, hc u ▸ hu⟩) fun u => by rw [hw, hinv])
  simpa only [hinv] using (hl _ _ v).2 h

theorem core_arithmetic_eq_lem_8024 (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  let N₀ : CoreArithmeticCatNs V := ⟨N'.U, N.X, N'.c, fun u => N.l (e u), N.inj.comp he⟩
  have h_le_hyp_1552 : N₀.sum_iff_lem_44 = N.sum_iff_lem_44 := funext fun z =>
    Fintype.sum_of_injective e he _ _ (fun u hu => by rw [hs u hu, ite_self]) fun u => by rw [hc]
  exact (matrix_linear_eq_lem_226 (N := N₀) (N' := N') φ o (fun u => u) Function.surjective_id (fun _ => rfl) hl h0 hw).trans
    (congrArg (φ.IsAbsExistsPred88 · _) h_le_hyp_1552)

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V} (ho : o ∈ S) (m₀ : M)

include ho in
theorem inj_mem_lem_2 : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}) (v : V) =>
    (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := fun p q h => by
  refine Subtype.ext (Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v))) ?_)
  simpa [ho] using congrArg Prod.snd (congrFun h o)

def cat : CoreArithmeticCatNs V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.inj_mem_lem_2 b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem core_arithmetic_eq_lem_16148 (p : (N.cat b ho m₀).U) :
    IsCoreArithmeticEqPred2836 (fun _ => b) o S m₀ N.sum_iff_lem_44 ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  change N.sum_iff_lem_44 (N.l u) * (if b (N.l u o) then core_arithmetic_prop_lem_1934 S fun v => if v ∈ S then m else m₀
    else if ∀ v, (if v ∈ S then m else m₀) = m₀ then 1 else 0) = N.c u
  rw [core_arithmetic_exists_lem_910]
  split_ifs with h1 h2
  · rw [core_arithmetic_prop_lem_1934, ite_eq_left fun u hu v core_arithmetic_eq_lem_15176 => by simp [hu, core_arithmetic_eq_lem_15176], mul_one]
  · exact mul_one _
  · obtain rfl : m = m₀ := hp.resolve_left h1
    simp at h2

include hb in
private theorem core_arithmetic_eq_lem_3806 (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).sum_iff_lem_44 x = IsCoreArithmeticEqPred2836 (fun _ => b) o S m₀ N.sum_iff_lem_44 x := by
  by_cases h : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := h
    rw [core_arithmetic_eq_lem_16148, core_arithmetic_exists_lem_910]
    rfl
  have h1 : (N.cat b ho m₀).sum_iff_lem_44 x = 0 := by_contra fun h' => h (core_arithmetic_exists_lem_970 h')
  refine h1.trans (Eq.symm (by_contra fun coeff_ne_zero_of_val_lem => h ?_))
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 coeff_ne_zero_of_val_lem
  obtain ⟨u, hu⟩ := core_arithmetic_exists_lem_970 h2
  have hu' (v : V) : (x v).1 = N.l u v := congrFun hu v
  by_cases hm : b (x o).1
  · rw [ite_eq_left hm] at h3
    refine ⟨⟨(u, (x o).2), .inl (hu' o ▸ hm)⟩, funext fun v => Prod.ext (hu' v) ?_⟩
    change _ = if v ∈ S then (x o).2 else m₀
    split_ifs with core_arithmetic_eq_lem_15176
    · exact core_arithmetic_eq_lem_17136 h3 v core_arithmetic_eq_lem_15176 o ho
    · exact hx v core_arithmetic_eq_lem_15176 (by rw [hu', hb, ← hu', hm])
  · rw [ite_eq_right hm] at h3
    exact ⟨⟨(u, m₀), .inr rfl⟩, funext fun v => Prod.ext (hu' v) ((core_arithmetic_eq_lem_17136 h3 v).trans (ite_self _).symm)⟩

include hb in
theorem log_card_eq_lem_16 (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hb' (x : V → N.X) (hx : N.sum_iff_lem_44 x ≠ 0) (v : V) : b (x v) = b (x o) := by
    obtain ⟨u, rfl⟩ := core_arithmetic_exists_lem_970 hx
    exact hb u v
  have h1 := log_card_eq_lem_8 (b := fun _ => b) (o := o) (S := S) (m₀ := m₀) φ (witt_subspace_ne_zero_lem_298 h0) hb'
    fun v a => if v = o then w a else 0
  refine Eq.trans (le_antisymm ?_ ?_) (h1.trans ?_)
  · obtain ⟨u, hu⟩ := h0
    refine core_arithmetic_le_lem_2768 φ (fun _ a => a) (fun v (a : N.X × M) => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => core_arithmetic_eq_lem_3806 ho m₀ hb x hx) (fun x hx => by_contra fun coeff_ne_zero_of_val_lem => hx ?_)
      (witt_subspace_ne_zero_lem_298 ⟨⟨(u, m₀), .inr rfl⟩, hu⟩) fun _ _ => le_rfl
    obtain ⟨p, rfl⟩ := core_arithmetic_exists_lem_970 coeff_ne_zero_of_val_lem
    exact fun v core_arithmetic_eq_lem_15176 _ => ite_eq_right core_arithmetic_eq_lem_15176
  · refine φ.core_arithmetic_le_lem_3354 (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
      (core_arithmetic_ne_zero_lem_524 (witt_subspace_ne_zero_lem_298 h0)) fun _ _ => le_rfl
    rw [core_arithmetic_eq_lem_3806 ho m₀ hb _ fun v core_arithmetic_eq_lem_15176 hm => ite_eq_left ⟨core_arithmetic_eq_lem_15176, hm⟩]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun coeff_ne_zero_of_val_lem => ?_)
    have h2 := hb' _ coeff_ne_zero_of_val_lem
    by_cases hm : b (x o).1
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact core_arithmetic_eq_lem_6280 (forall₂_congr fun u hu => forall₂_congr fun v core_arithmetic_eq_lem_15176 => by simp [hu, core_arithmetic_eq_lem_15176])
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact core_arithmetic_eq_lem_6280 (forall_congr' fun v => by simp [h2 v, hm])
  · congr 1
    funext v a
    by_cases core_arithmetic_eq_lem_15176 : v = o <;> simp [core_arithmetic_eq_lem_15176]

end cat
end CoreArithmeticCatNs
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
