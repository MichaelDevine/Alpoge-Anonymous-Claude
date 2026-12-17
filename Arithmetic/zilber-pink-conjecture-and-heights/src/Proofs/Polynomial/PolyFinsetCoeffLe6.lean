module

public import Proofs.Polynomial.PolyMatrixTendstoDefs2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1794
open aux_sym_10314
variable {a b : aux_sym_10314}

theorem le_of_poly_sum_lem_3 {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (F : Flat) (o : V) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (y : V → AuxNs119) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : IsTensorDegenerationAt A e S T) (h0 : S ≠ 0) (hT : T ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} {c : ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v) + c) :
    (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 S ws ≤ (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 T wt + c :=
  (le_of_poly_sum_lem_2 F.toAuxStruct18 y A e h h0 (wt := fun v z => wt v z + if v = o then c else 0)
    fun x z hz hA => by simpa [sum_add_distrib] using hw x z hz hA).trans
    (AuxNs2581.le_of_sum_lem_33 _ hT fun _ _ => by simp [sum_add_distrib])

section h_step_27457
variable {K V V' : Type} {X : V → Type} {X' : V' → Type} {y : V → AuxNs119} {y' : V' → AuxNs119}
  (S : AuxStruct15 K X X' y y')

open Classical in
def aux_decl_225 [Zero K] [One K] (x₀ : ∀ v, X' v) (o : Option S.Z) (α : ∀ v, X v) (β : ∀ v, X' v) : K :=
  if ∀ v, some (S.p' v) ≠ o → β v = x₀ v then o.elim 1 fun z => S.A z α β else 0

open Classical in
def aux_sym_10485 (x₀ x' : ∀ v, X' v) (o : Option S.Z) (v : V') : X' v :=
  if some (S.p' v) = o then x' v else x₀ v

theorem aux_eq_lem_9545 (x₀ x' : ∀ v, X' v) (v : V') : aux_sym_10485 S x₀ x' (some (S.p' v)) v = x' v :=
  if_pos rfl

theorem aux_eq_lem_6451 [Zero K] [One K] {x₀ : ∀ v, X' v} {ζ : Option S.Z → ∀ v, X v}
    {η : Option S.Z → ∀ v, X' v} (h : ∀ o, aux_decl_225 S x₀ o (ζ o) (η o) ≠ 0) :
    η = aux_sym_10485 S x₀ fun v => η (some (S.p' v)) v := by
  classical
  funext o v
  unfold aux_sym_10485
  split_ifs with aux_sym_6589
  · subst aux_sym_6589; rfl
  · exact (ite_ne_right_iff.1 (h o)).1 v aux_sym_6589

theorem of_option_lem_4 [Zero K] [One K] (x₀ x' : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v)
    (o : Option S.Z) : aux_decl_225 S x₀ o (ζ o) (aux_sym_10485 S x₀ x' o) =
      o.elim 1 fun z => S.A z (fun v => ζ (some (S.p v)) v) x' := by
  classical
  have hc : ∀ v, some (S.p' v) ≠ o → aux_sym_10485 S x₀ x' o v = x₀ v := fun v aux_sym_6589 => if_neg aux_sym_6589
  rw [aux_decl_225, if_pos hc]
  cases o with
  | none => rfl
  | some z =>
    refine S.loc z _ _ _ _ (fun v aux_sym_6589 => by rw [aux_sym_6589]) fun v aux_sym_6589 => ?_
    exact if_pos (congrArg some aux_sym_6589)

theorem sum_lem_63 [CommSemiring K] [Fintype V'] [DecidableEq V'] [DecidableEq S.Z]
    [∀ v, Fintype (X' v)] (x₀ : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (t : (∀ v, X' v) → K) :
    ∑ η : Option S.Z → ∀ v, X' v, (∏ o, aux_decl_225 S x₀ o (ζ o) (η o)) *
        t (fun v => η (some (S.p' v)) v) =
      ∑ x', (∏ z, S.A z (fun v => ζ (some (S.p v)) v) x') * t x' := by
  refine (Fintype.sum_of_injective (aux_sym_10485 S x₀) (fun x₁ x₂ hx => funext fun v => ?_) _ _
    (fun η hη => ?_) fun x' => ?_).symm
  · rw [← aux_eq_lem_9545 S x₀ x₁, hx, aux_eq_lem_9545]
  · by_contra aux_sym_8036
    exact hη ⟨_, (aux_eq_lem_6451 S fun o h0 => aux_sym_8036 (by
      rw [prod_eq_zero (mem_univ o) h0, zero_mul])).symm⟩
  · simp only [of_option_lem_4, aux_eq_lem_9545, Fintype.prod_option, Option.elim, one_mul]
end h_step_27457

theorem AuxNs6552.aux_sym_356 (h : a.AuxNs6552 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := fun hb => by
  obtain ⟨S, e, hc, -⟩ := h
  exact h0 (funext fun x => by simpa [hb] using (hc x e le_rfl).symm)

theorem AuxNs6552.aux_le_lem_319 (F : Flat) (h : a.AuxNs6552 b) (h0 : a.T ≠ 0) : a.aux_sym_9299 F ≤ b.aux_sym_9299 F := by
  classical
  have hb := AuxNs6552.aux_sym_356 h h0
  obtain ⟨S, e, hc, hw⟩ := h
  have aux_sym_5479 : ∀ {W : Type} {Z : W → Type} {U : Type} (q : W → U) {R : (∀ v, Z v) → ℚ},
      R ≠ 0 → push q R ≠ 0 := by
    intro _ _ _ q R hR
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hR
    exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩
  have fib : ∀ {W : Type} [Fintype W] {Z : W → Type} (q : W → S.Z) (w : ∀ v, Z v → ℝ)
      (ζ : Option S.Z → ∀ v, Z v),
      ∑ o, ∑ v with some (q v) = o, w v (ζ o v) = ∑ v, w v (ζ (some (q v)) v) := fun q w ζ => by
    rw [← sum_fiberwise univ fun v => some (q v)]
    exact sum_congr rfl fun o _ => sum_congr rfl fun v aux_sym_6589 => by rw [(mem_filter.1 aux_sym_6589).2]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hb
  let y : Option S.Z → AuxNs119 := fun o => o.elim 0 S.place
  have aux_sym_10896 := sum_eq_lem_61 F.toAuxStruct18 (some ∘ S.p) h0 y a.wt
  have aux_sym_8738 := sum_eq_lem_61 F.toAuxStruct18 (some ∘ S.p') hb y b.wt
  rw [show y ∘ (some ∘ S.p) = a.y from (funext S.hp).symm] at aux_sym_10896
  rw [show y ∘ (some ∘ S.p') = b.y from (funext S.hp').symm] at aux_sym_8738
  unfold aux_sym_10314.aux_sym_9299
  rw [← aux_sym_10896, ← aux_sym_8738]
  have key := le_of_poly_sum_lem_3 (c := b.aux_sym_6643 - a.aux_sym_6643) F none y
    (ws := fun o α => ∑ v with (some ∘ S.p) v = o, a.wt v (α v))
    (wt := fun o α => ∑ v with (some ∘ S.p') v = o, b.wt v (α v))
    (fun o α β => aux_decl_225 S x₀ o α β) e ?_ (aux_sym_5479 (some ∘ S.p) h0)
    (aux_sym_5479 (some ∘ S.p') hb) ?_
  · linarith
  · intro ζ i hi
    simpa [push] using (congrArg (Polynomial.coeff · i)
      (sum_lem_63 S _ ζ fun x' => Polynomial.C (b.T x'))).trans (hc _ i hi)
  · intro ζ η hη hA
    have hs := aux_eq_lem_6451 S hA
    have := hw (fun v => ζ (some (S.p v)) v) (fun v => η (some (S.p' v)) v) hη fun z => by
      have h1 := of_option_lem_4 S x₀ (fun v => η (some (S.p' v)) v) ζ (some z)
      rw [← hs] at h1
      have h2 := hA (some z)
      rwa [h1] at h2
    simp only [Function.comp_apply, fib]
    simp only [aux_sym_10314.aux_decl_350] at this
    linarith

theorem AuxNs57.aux_sym_377 (h : a.AuxNs57 b) : a.AuxNs6552 b := by
  obtain ⟨S, hT, hw⟩ := h
  refine ⟨⟨S.Z, S.place, S.p, S.p', S.hp, S.hp', fun z x x' => Polynomial.C (S.A z x x'),
    fun z x₁ x₂ x₁' x₂' h h' => by rw [S.loc z x₁ x₂ x₁' x₂' h h']⟩, 0,
    fun x i hi => ?_, fun x x' hb hA => hw x x' hb fun z => Polynomial.C_ne_zero.1 (hA z)⟩
  obtain rfl := Nat.le_zero.1 hi
  have : ∑ x', (∏ z, Polynomial.C (S.A z x x')) * Polynomial.C (b.T x') =
      Polynomial.C (a.T x) := by
    simp only [hT x, map_sum, map_mul, map_prod]
  simpa using congrArg (Polynomial.coeff · 0) this

theorem AuxNs57.aux_sym_356 (h : a.AuxNs57 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := AuxNs6552.aux_sym_356 (AuxNs57.aux_sym_377 h) h0

theorem AuxNs57.aux_le_lem_319 (F : Flat) (h : a.AuxNs57 b) (h0 : a.T ≠ 0) : a.aux_sym_9299 F ≤ b.aux_sym_9299 F :=
  AuxNs6552.aux_le_lem_319 F (AuxNs57.aux_sym_377 h) h0

theorem aux_sym_7606.aux_sym_356 (h : a.aux_sym_7606 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih => exact AuxNs57.aux_sym_356 hs ih

theorem aux_sym_7606.aux_le_lem_319 (F : Flat) (h : a.aux_sym_7606 b) (h0 : a.T ≠ 0) : a.aux_sym_9299 F ≤ b.aux_sym_9299 F := by
  induction h with
  | refl => exact le_rfl
  | tail hab hs ih => exact ih.trans (AuxNs57.aux_le_lem_319 F hs (aux_sym_7606.aux_sym_356 hab h0))

theorem AuxNs57.aux_lem_14324 (S : AuxStruct15 Prop a.X b.X a.y b.y)
    (hT : ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x') → a.T x = b.T x' ∧ a.aux_decl_350 x ≤ b.aux_decl_350 x')
    (huniq : ∀ x x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → (∀ z, S.A z x x₁) → (∀ z, S.A z x x₂) →
      x₁ = x₂)
    (hex : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x') : a.AuxNs57 b := by
  classical
  refine ⟨⟨S.Z, S.place, S.p, S.p', S.hp, S.hp', fun z x x' => if S.A z x x' then 1 else 0,
    fun z x₁ x₂ x₁' x₂' h h' => by simp only [S.loc z x₁ x₂ x₁' x₂' h h']⟩,
    fun x => ?_, fun x x' hb hA => (hT x x' hb fun z => by simpa using hA z).2⟩
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  by_cases hx : ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x'
  · obtain ⟨x', hb, hr⟩ := hx
    rw [sum_eq_single x', if_pos hr, (hT x x' hb hr).1]
    · intro x₂ _ aux_sym_8036
      by_cases hb₂ : b.T x₂ = 0
      · simp [hb₂]
      · exact if_neg fun hr₂ => aux_sym_8036 (huniq x x₂ x' hb₂ hb hr₂ hr)
    · simp
  · simp only [not_exists, not_and, not_forall] at hx
    rw [sum_eq_zero fun x' _ => ?_]
    · refine not_not.1 fun aux_sym_8036 => ?_
      obtain ⟨x', hb, hr⟩ := hex x aux_sym_8036
      obtain ⟨z, hz⟩ := hx x' hb
      exact hz (hr z)
    · by_cases hb : b.T x' = 0
      · simp [hb]
      · obtain ⟨z, hz⟩ := hx x' hb
        exact if_neg fun h => hz (h z)

theorem AuxNs57.of_prod_lem (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.aux_decl_350 z ≤ b.aux_decl_350 fun v => r v (z (h v))) : a.AuxNs57 b := by
  classical
  refine ⟨⟨a.V, a.y, id, h, fun _ => rfl, hy,
    fun u x x' => f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0,
    fun u x₁ x₂ x₁' x₂' e e' => ?_⟩, fun x => ?_, fun x x' hb hA => ?_⟩
  · rw [e u rfl, if_congr (forall_congr' fun v => imp_congr_right fun aux_sym_6589 => by
      rw [e' v aux_sym_6589, e (h v) aux_sym_6589]) rfl rfl]
  · have hi : ∀ x' : ∀ v, b.X v, (∏ u, if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0) =
        if x' = fun v => r v (x (h v)) then (1 : ℚ) else 0 := fun x' => by
      rw [Fintype.prod_boole]
      exact if_congr ⟨fun H => funext fun v => H _ v rfl, fun H u v _ => H ▸ rfl⟩ rfl rfl
    simp only [prod_mul_distrib, hi]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hT x]
  · obtain rfl : x' = fun v => r v (x (h v)) := funext fun v =>
      (ite_ne_right_iff.1 (right_ne_zero_of_mul (hA (h v)))).1 v rfl
    exact hw x (by
      rw [hT x]
      exact mul_ne_zero (prod_ne_zero_iff.2 fun u _ => left_ne_zero_of_mul (hA u)) hb)

theorem AuxNs57.aux_lem_31278 (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (p : ∀ v, a.X v → Prop)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, (∀ v, p v (z v)) → a.T z = b.T fun v => r v (z (h v)))
    (h0 : ∀ z, a.T z ≠ 0 → ∀ v, p v (z v))
    (hw : ∀ z, a.T z ≠ 0 → a.aux_decl_350 z ≤ b.aux_decl_350 fun v => r v (z (h v))) : a.AuxNs57 b := by
  classical
  refine AuxNs57.of_prod_lem h hy (fun v x => if p v x then 1 else 0) r (fun z => ?_) hw
  rw [Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, hT z hp]
  · rw [zero_mul]
    exact not_not.1 fun aux_sym_8036 => hp (h0 z aux_sym_8036)

theorem aux_eq_lem_16271 (a b : aux_sym_10314) (z : ∀ v, (a.mul b).X v) :
    (a.mul b).aux_decl_350 z = a.aux_decl_350 (fun v => z (.inl v)) + b.aux_decl_350 fun v => z (.inr v) := by
  rw [aux_sym_10314.aux_decl_350, show ∑ v, (a.mul b).wt v (z v) = _ from Fintype.sum_sum_type _]
  simp only [aux_sym_10314.aux_decl_350, aux_sym_10314.mul]
  ring

end aux_sym_4249.AuxNs65.AuxNs1794
