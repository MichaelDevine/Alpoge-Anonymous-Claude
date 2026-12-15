module

public import Proofs.CoreArithmetic.CoreArithmeticNs662CoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCoreArithmeticLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem core_arithmetic_le_lem_2768 (φ : CoreArithmeticNs1488 V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v))
    (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.IsAbsExistsPred88 S ws ≤ φ.IsAbsExistsPred88 T wt := by
  have h : PolynomialRingsNs1934 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (PolynomialRingsNs1934.core_arithmetic_eq_lem_114 _ _).tensorLiouvilleDef_10 f p h1 h2 fun x _ => sum_le_sum fun v _ => hw v (x v)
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
  rw [sum_iff_lem_44, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp)]
  exact ite_eq_left rfl

variable {N} in
theorem core_arithmetic_exists_lem_970 {z : V → N.X} (h : N.sum_iff_lem_44 z ≠ 0) : ∃ u, z = N.l u := by
  rw [sum_iff_lem_44] at h
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, core_arithmetic_eq_lem_17136 hu⟩

variable {N} in
theorem witt_subspace_ne_zero_lem_298 (h : ∃ u, N.c u ≠ 0) : N.sum_iff_lem_44 ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  exact fun h0 => hu ((N.core_arithmetic_exists_lem_910 u).symm.trans (congrFun h0 _))

def val (φ : CoreArithmeticNs1488 V) (o : V) (w : N.X → ℝ) : ℝ := φ.IsAbsExistsPred88 N.sum_iff_lem_44 fun v a => if v = o then w a else 0

variable {N} {N' : CoreArithmeticCatNs V} (φ : CoreArithmeticNs1488 V) (o : V)

theorem core_arithmetic_le_lem_1898 (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ}
    (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.core_arithmetic_le_of_sum_lem_52 (witt_subspace_ne_zero_lem_298 h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := core_arithmetic_exists_lem_970 hx
  simpa using h u

private theorem inj_prop_lem_210 {e : N'.U → N.U}
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v) :
    Function.Injective e :=
  fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))

theorem val_le_lem_2 (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he := inj_prop_lem_210 hl
  have key : ∀ x u, (∀ v, ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v) ↔
      ∃ u', e u' = u ∧ x = N'.l u' := by
    refine fun x u => ⟨fun h => ?_, fun ⟨u', hu, hx⟩ v => ⟨u', by rw [hx], by rw [hu]⟩⟩
    obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h => h.2
    refine ⟨u', rfl, funext fun v => ?_⟩
    obtain ⟨u'', h1, h2⟩ := h v
    rw [← h1]
    exact hl _ _ v h2
  refine φ.core_arithmetic_le_of_sum_lem_6 (fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0)
    (fun x => ?_) (witt_subspace_ne_zero_lem_298 h0) fun x z hz hA => ?_
  · have hp : ∀ u, (∏ v, ((if ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v then 1 else 0 : ℤ)
        : ℚ)) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := fun u => by
      push_cast
      rw [Fintype.prod_boole]
      exact core_arithmetic_eq_lem_6280 (key x u)
    simp only [tensorLiouvilleDef_120, sum_iff_lem_44, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true, hp]
    refine Fintype.sum_of_injective e he _ _
      (fun u hu => by rw [ite_eq_right fun ⟨u', h1, _⟩ => hu ⟨u', h1⟩, zero_mul]) fun u' => ?_
    by_cases hx : x = N'.l u' <;> simp [hx, he.eq_iff, hc]
  · obtain ⟨u, rfl⟩ := core_arithmetic_exists_lem_970 hz
    obtain ⟨u', rfl, rfl⟩ := (key x u).1 fun v => (ite_ne_right_iff.1 (hA v)).1
    simpa using hw u'

theorem matrix_linear_eq_lem_226 (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := inj_prop_lem_210 fun u u' v => (hl u u' v).1
  have hi := Function.surjInv_eq hs
  refine le_antisymm (val_le_lem_2 φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0
    fun u => (hw u).le) (val_le_lem_2 φ o (Function.surjInv hs) (fun u => by rw [← hc, hi])
    (fun u u' v h => ?_) (fun u _ => ⟨e u, he (hi _)⟩) ?_ fun u => le_of_eq (by rw [hw, hi]))
  · rw [← hi u, ← hi u']
    exact (hl _ _ v).2 h
  · obtain ⟨u, hu⟩ := h0
    exact ⟨e u, by rwa [hc]⟩

theorem core_arithmetic_eq_lem_8024 (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0)
    (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := inj_prop_lem_210 fun u u' v => (hl u u' v).1
  let N₀ : CoreArithmeticCatNs V := { U := N'.U, X := N.X, c := N'.c, l := N.l ∘ e, inj := N.inj.comp he }
  have ht : N₀.sum_iff_lem_44 = N.sum_iff_lem_44 := funext fun z => by
    unfold sum_iff_lem_44
    exact Fintype.sum_of_injective e he _ _ (fun u hu => by simp [hs u hu])
      fun u => by simp [N₀, hc]
  rw [matrix_linear_eq_lem_226 φ o (N := N₀) (N' := N') id Function.surjective_id (fun _ => rfl) hl h0 hw]
  exact congrArg (fun T => φ.IsAbsExistsPred88 T _) ht

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V}
  (ho : o ∈ S) (m₀ : M)

include ho in
theorem inj_mem_lem_2 : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀})
    (v : V) => (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := by
  intro p q h
  have h' := fun v => Prod.ext_iff.1 (congrFun h v)
  exact Subtype.ext (Prod.ext (N.inj (funext fun v => (h' v).1)) (by simpa [ho] using (h' o).2))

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
  dsimp only at hp
  simp only [IsCoreArithmeticEqPred2836, cat, core_arithmetic_exists_lem_910]
  split_ifs with h1 h2
  · rw [core_arithmetic_prop_lem_1934, ite_eq_left fun a ha c hc => by simp [ha, hc], mul_one]
  · rw [mul_one]
  · exact absurd (fun v => by simp [hp.resolve_left h1]) h2

include hb in
private theorem core_arithmetic_eq_lem_3806 (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).sum_iff_lem_44 x = IsCoreArithmeticEqPred2836 (fun _ => b) o S m₀ N.sum_iff_lem_44 x := by
  by_cases hc : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := hc
    rw [core_arithmetic_exists_lem_910, core_arithmetic_eq_lem_16148]
    rfl
  have h1 : (N.cat b ho m₀).sum_iff_lem_44 x = 0 := by_contra fun h => hc (core_arithmetic_exists_lem_970 h)
  rw [h1, eq_comm]
  by_contra hm
  apply hc
  simp only [IsCoreArithmeticEqPred2836] at hm
  obtain ⟨u, hu⟩ := core_arithmetic_exists_lem_970 (left_ne_zero_of_mul hm)
  have h2 := right_ne_zero_of_mul hm
  have hxv : ∀ v, (x v).1 = N.l u v := fun v => congrFun hu v
  split_ifs at h2 with polynomial_rings_eq_lem_496 hm0
  · refine ⟨⟨(u, (x o).2), Or.inl (by rw [← hxv]; exact polynomial_rings_eq_lem_496)⟩,
      funext fun v => Prod.ext (hxv v) ?_⟩
    unfold core_arithmetic_prop_lem_1934 at h2
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · simpa [cat, core_arithmetic_eq_lem_15176] using (core_arithmetic_eq_lem_17136 h2) v core_arithmetic_eq_lem_15176 o ho
    · simpa [cat, core_arithmetic_eq_lem_15176] using hx v core_arithmetic_eq_lem_15176 (by rw [hxv v, hb u v, ← hxv o]; exact polynomial_rings_eq_lem_496)
  · exact ⟨⟨(u, m₀), Or.inr rfl⟩, funext fun v => Prod.ext (hxv v) (by simp [cat, hm0 v])⟩
  · exact absurd rfl h2

include hb in
theorem log_card_eq_lem_16 (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hT := witt_subspace_ne_zero_lem_298 h0
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := h0
  have e1 : (N.cat b ho m₀).val φ o (fun a => w a.1) =
      φ.IsAbsExistsPred88 (IsCoreArithmeticEqPred2836 (fun _ => b) o S m₀ N.sum_iff_lem_44) fun v a => if v = o then w a.1 else 0 := by
    refine le_antisymm (core_arithmetic_le_lem_2768 φ (fun _ a => a) (fun v a => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => core_arithmetic_eq_lem_3806 ho m₀ hb x hx) (fun x hx => by_contra fun h => hx ?_)
      (witt_subspace_ne_zero_lem_298 ⟨⟨(u₀, m₀), Or.inr rfl⟩, h_ne_zero_hyp_810⟩) fun _ _ => le_rfl)
      (φ.core_arithmetic_le_lem_3354 (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
        (core_arithmetic_ne_zero_lem_524 hT) fun _ _ => le_rfl)
    · obtain ⟨p, rfl⟩ := core_arithmetic_exists_lem_970 h
      intro v core_arithmetic_eq_lem_15176 _
      simp [cat, core_arithmetic_eq_lem_15176]
    rw [core_arithmetic_eq_lem_3806 ho m₀ hb _ fun v core_arithmetic_eq_lem_15176 hbv => by simp_all]
    simp only [IsCoreArithmeticEqPred2836]
    by_cases h : N.sum_iff_lem_44 (fun v => (x v).1) = 0
    · simp [h]
    obtain ⟨u, hu⟩ := core_arithmetic_exists_lem_970 h
    have hbx : ∀ v, b (x v).1 = b (x o).1 := fun v => by rw [congrFun hu v, congrFun hu o, hb]
    cases hbo : b (x o).1
    · simp [fun v => (hbx v).trans hbo]
    · simp (config := {contextual := true}) [hbo, core_arithmetic_prop_lem_1934]
  refine e1.trans ((log_card_eq_lem_8 φ hT (b := fun _ => b) (S := S) (m₀ := m₀)
    (fun x hx v => by obtain ⟨u, rfl⟩ := core_arithmetic_exists_lem_970 hx; exact hb u v)
    fun v a => if v = o then w a else 0).trans ?_)
  exact congrArg (φ.IsAbsExistsPred88 N.sum_iff_lem_44)
    (funext fun v => funext fun a => by by_cases core_arithmetic_eq_lem_15176 : v = o <;> simp [core_arithmetic_eq_lem_15176])

end cat
end CoreArithmeticCatNs
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
