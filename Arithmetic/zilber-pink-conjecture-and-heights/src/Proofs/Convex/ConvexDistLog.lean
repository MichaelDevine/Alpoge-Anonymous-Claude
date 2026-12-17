module

public import Proofs.Matrix.MatrixTendstoEventually13
public import Proofs.Euclidean.EuclideanDistNorm2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs733
open Flat (aux_sym_9435)

variable (F : Flat) {A : Type} [Fintype A] (c u : aux_sym_340 A) (n : ℕ) (l : ℝ) (q : AuxNs119)

def sym : aux_sym_10314 :=
  { aux_decl_451 0 (prodDef_48 c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev auxDef_7540 : (sym c u n l q).V := .inl (.inl false)

section aux_sym_2772
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def aux_sym_204 : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def aux_decl_456 (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def aux_decl_34 (v : u.L) : u.X v := z (.inr v)

theorem aux_lem_21318 : (sym c u n l q).T z =
    u.T (top z (aux_sym_204 z)) (aux_decl_34 z) * ∏ p, c.T (top z ((aux_sym_204 z).succAbove p)) (aux_decl_456 z p) := by
  refine (sum_eq_lem_508 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((sum_eq_lem_849 (top z (aux_sym_204 z)) fun ω =>
    (∏ p, c.T (top z ((aux_sym_204 z).succAbove p)) (aux_decl_456 z p)) * u.T ω (aux_decl_34 z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (aux_eq_lem_3408 _)).trans (mul_assoc ..)

theorem sum_eq_lem_320 : (sym c u n l q).aux_decl_350 z = u.aux_decl_350 (aux_decl_34 z) + ∑ p, c.aux_decl_350 (aux_decl_456 z p) := by
  refine (aux_eq_lem_432 0 (prodDef_48 c n 0 0) u (fun β α => aux_sym_4076 (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.aux_sym_6643) (Fintype.sum_sum_type
    fun v => (prodDef_48 c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (prodDef_48 c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (prodDef_48 c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (aux_decl_456 z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [aux_sym_340.aux_decl_350, sum_add_distrib]
end aux_sym_2772

variable {c u} in
theorem aux_ne_zero_lem_642 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', h_step_22505⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h_step_22505
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (aux_lem_21318 z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem aux_eq_lem_8251 (δ h : ℝ) : aux_decl_451 δ (prodDef_48 c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine aux_lem_19846 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (aux_eq_lem_11886 h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem aux_eq_lem_6430 (δ h : ℝ) :
    (aux_decl_451 0 (prodDef_48 c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : AuxNs119) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [aux_eq_zero_lem_1650, add_zero]
  refine aux_lem_19846 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((aux_eq_lem_11886 h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem dist_log_le_lem_41 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : AuxNs119) :
    (sym c u n l q').aux_sym_9299 F ≤ (sym c u n l q).aux_sym_9299 F + dist q q' * Real.log (n + 1) := by
  have h := dist_log_le_lem_16 F (sym c u n l q) (aux_ne_zero_lem_642 n l q hc hu) (auxDef_7540 c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) aux_sym_6589
    exacts [absurd rfl aux_sym_6589, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (auxDef_7540 c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem aux_lem_2158 : (sym c u n l !₂[0, l]).aux_sym_7606 ((aux_decl_451 l (aux_sym_340.aux_decl_189 A) u).mul (aux_sym_4875 l c n)) := by
  refine aux_lem_31326 (fun z => Sum.rec (aux_decl_669 l u (top z (aux_sym_204 z)) (aux_decl_34 z))
    (auxDef_6099 l c (fun p => top z ((aux_sym_204 z).succAbove p)) (aux_decl_456 z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ aux_sym_204 x₁ = aux_sym_204 x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (aux_lem_21318 z).trans (congrArg₂ (· * ·) (aux_eq_lem_803 l u ..) (prod_eq_lem_62 l c n ..)).symm
  · exact ((sum_eq_lem_320 z).trans
      ((AuxNs1794.aux_eq_lem_16271 ..).trans (congrArg₂ (· + ·) (aux_eq_lem_14361 l u ..) (sum_eq_lem_597 l c n ..))).symm).le

variable {c u} in
theorem aux_le_lem_1770 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).aux_sym_9299 F ≤
    (aux_decl_451 l (aux_sym_340.aux_decl_189 A) u).aux_sym_9299 F + n * (aux_decl_451 l (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F := by
  have h := (aux_lem_2158 c u n l).aux_le_lem_319 F (aux_ne_zero_lem_642 n l _ hc hu)
  rwa [aux_sym_10314.aux_eq_lem_8492 F (aux_ne_zero_lem_56 l hu) (aux_ne_zero_lem_456 l n hc), aux_eq_lem_9945 F l n hc] at h

abbrev auxDef_8647 : aux_sym_10314 := (sym c c n l 0).aux_sym_5038 (M := Fin (n + 1)) (auxDef_7540 c c n l 0) (fun i => i) c.d

abbrev aux_decl_51 : aux_sym_10314 := aux_sym_10314.aux_sym_303 (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem aux_lem_33466 : (auxDef_8647 c n l).aux_sym_7606 ((aux_decl_51 c n).mul (aux_sym_4875 l c (n + 1))) := by
  let s (z : ∀ v, (auxDef_8647 c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (auxDef_8647 c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (auxDef_8647 c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (aux_decl_34 (s z) v) (fun p => aux_decl_456 (s z) p v) j
  have hw (z) (h : ∀ v, i z v = aux_sym_204 (s z)) :
      w z (aux_sym_204 (s z)) = aux_decl_34 (s z) ∧ ∀ p, w z ((aux_sym_204 (s z)).succAbove p) = aux_decl_456 (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (auxDef_8647 c n l).T z = aux_sym_4076 (∀ v, i z v = aux_sym_204 (s z)) * (sym c c n l 0).T (s z) := aux_eq_lem_3408 _
  refine aux_lem_31326 (fun z => Sum.rec (Option.rec (aux_sym_204 (s z)) (i z)) (auxDef_6099 l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁ : i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂ : aux_decl_34 (s x₁) v = aux_decl_34 (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p) : aux_decl_456 (s x₁) p v = aux_decl_456 (s x₂) p v := h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU : (aux_decl_51 c n).T (Option.rec (aux_sym_204 (s z)) (i z)) = aux_sym_4076 (∀ v, i z v = aux_sym_204 (s z)) := by
      refine (aux_eq_lem_3408 1).trans ((mul_one _).trans (congrArg aux_sym_4076 (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (prod_eq_lem_62 l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = aux_sym_204 (s z)
    · rw [aux_lem_21318, Fin.prod_univ_succAbove _ (aux_sym_204 (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [aux_eq_zero_lem_1474 h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = aux_sym_204 (s z) := aux_iff_lem_373.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (aux_decl_51 c n).aux_decl_350 x = 0 := (add_zero _).trans sum_const_zero
    refine (aux_sym_10314.aux_eq_lem_10015 _ _ _ _ z).trans_le (ge_of_eq
      ((AuxNs1794.aux_eq_lem_16271 ..).trans ((congrArg₂ (· + ·) (hU _) (sum_eq_lem_597 l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (aux_sym_204 (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (sum_eq_lem_320 (s z)).symm

variable {c} in
theorem log_le_lem_377 (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.aux_sym_6549 ≤ R) : (sym c c n l 0).aux_sym_9299 F ≤
    (n + 1) * (aux_decl_451 l (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F + Real.pi * R * Real.log (n + 1) := by
  have h := ((aux_sym_10314.aux_lem_31727 ..).trans (aux_lem_33466 c n l)).aux_le_lem_319 F (aux_ne_zero_lem_642 n l 0 hc hc)
  have h0 : 0 ≤ R := c.aux_le_lem_8747.trans hR
  have hU : (aux_decl_51 c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((aux_eq_lem_3408 1).trans (mul_one _)).trans_ne (aux_iff_lem_373.2 fun _ _ => rfl)⟩
  have hV : aux_sym_9435 (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (le_of_dist_lem _ (fun _ => 0) h0 ?_).trans_eq (by rw [aux_eq_zero_lem_1873, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_le_lem_305 v).trans hR)]
  rw [aux_sym_10314.aux_eq_lem_8492 F hU (aux_ne_zero_lem_456 l _ hc), aux_eq_lem_9945 F l _ hc, aux_sym_10314.log_card_eq_lem_10, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem aux_le_lem_9656 (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.aux_sym_226 s) n l !₂[0, t * l]).aux_sym_9299 F ≤
      s * (sym c c n l 0).aux_sym_9299 F + t * (sym c (c.aux_sym_226 0) n l !₂[0, l]).aux_sym_9299 F := by
  let b := sym c (c.aux_sym_226 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (aux_sym_10314.aux_sym_9299 F) (aux_lem_19846 (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (aux_le_lem_9038 F (sym c c n l 0) (aux_ne_zero_lem_642 n l 0 hc hc) _ b.y _ b.wt _ b.aux_sym_6643 hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : AuxNs119) + t • !₂[0, l]
      rw [smul_zero, zero_add, aux_eq_lem_12442]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.aux_sym_6643 + s * c.aux_sym_6643 = s * (n * c.aux_sym_6643 + c.aux_sym_6643) + t * (n * c.aux_sym_6643 + 0 * c.aux_sym_6643)
    linear_combination -(n * c.aux_sym_6643) * hst

end aux_sym_4249.AuxNs65.AuxNs733
