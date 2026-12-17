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
  refine (sum_eq_lem_508 0 (prodDef_48 c n 0 0) u z).trans ?_
  simp only [prodDef_48, aux_eq_lem_3408, mul_assoc, sum_eq_lem_849]
  exact mul_comm _ _

theorem sum_eq_lem_320 : (sym c u n l q).aux_decl_350 z = u.aux_decl_350 (aux_decl_34 z) + ∑ p, c.aux_decl_350 (aux_decl_456 z p) := by
  refine (aux_eq_lem_432 0 (prodDef_48 c n 0 0) u (fun β α => aux_sym_4076 (β = α)) z).trans ?_
  rw [add_comm]
  congr 1
  refine (congrArg (· + _) (Fintype.sum_sum_type (α₁ := Bool) (α₂ := Fin n × c.L) _)).trans ?_
  simp [aux_sym_340.aux_decl_350, prodDef_48, aux_decl_456, Fintype.sum_prod_type, sum_add_distrib]
end aux_sym_2772

variable {c u} in
theorem aux_ne_zero_lem_642 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, h⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  obtain ⟨ω', h'⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h'
  refine Function.ne_iff.2 ⟨fun
    | .inl (.inl false) => (0 : Fin (n + 1))
    | .inl (.inl true) => (Fin.cons ω' fun _ => ω : Fin (n + 1) → A)
    | .inl (.inr p) => x p.2
    | .inr v => x' v, ?_⟩
  rw [aux_lem_21318]
  refine mul_ne_zero hx' (prod_ne_zero_iff.2 fun p _ => ?_)
  exact hx

theorem aux_eq_lem_8251 (δ h : ℝ) : aux_decl_451 δ (prodDef_48 c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine aux_lem_19846 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · exact zero_add _
  · show !₂[0, h] + !₂[0, δ] = !₂[0, δ + h]
    rw [aux_eq_lem_11886, add_comm h δ]
  · exact sub_add_cancel _ _
  · rfl

theorem aux_eq_lem_6430 (δ h : ℝ) :
    (aux_decl_451 0 (prodDef_48 c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  refine aux_lem_19846 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · show 0 + !₂[0, 0] + !₂[0, δ] = !₂[0, δ]
    rw [aux_eq_zero_lem_1650, zero_add, zero_add]
  · show !₂[0, h] + !₂[0, 0] + !₂[0, δ] = !₂[0, δ + h]
    rw [aux_eq_zero_lem_1650, add_zero, aux_eq_lem_11886, add_comm h δ]
  · show c.d _ - !₂[0, δ] + !₂[0, 0] + !₂[0, δ] = c.d _
    rw [aux_eq_zero_lem_1650, add_zero, sub_add_cancel]
  · rfl

variable {c u} in
theorem dist_log_le_lem_41 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : AuxNs119) :
    (sym c u n l q').aux_sym_9299 F ≤ (sym c u n l q).aux_sym_9299 F + dist q q' * Real.log (n + 1) := by
  refine (dist_log_le_lem_16 F (sym c u n l q) (aux_ne_zero_lem_642 n l q hc hu) (auxDef_7540 c u n l q) (sym c u n l q').y
    (by rintro (((_ | _) | _) | _) h <;> first | exact (h rfl).elim | rfl)).trans_eq ?_
  show _ + dist q q' * Real.log (Fintype.card (Fin (n + 1))) = _
  rw [Fintype.card_fin, Nat.cast_succ]

theorem aux_lem_2158 : (sym c u n l !₂[0, l]).aux_sym_7606 ((aux_decl_451 l (aux_sym_340.aux_decl_189 A) u).mul (aux_sym_4875 l c n)) := by
  refine aux_lem_31326 (fun z v => match v with
    | .inl v => aux_decl_669 l u (top z (aux_sym_204 z)) (aux_decl_34 z) v
    | .inr v => auxDef_6099 l c (fun p => top z ((aux_sym_204 z).succAbove p)) (aux_decl_456 z) v) ?_
    (fun z => (aux_lem_21318 z).trans (congrArg₂ (· * ·) (aux_eq_lem_803 l u _ _).symm (prod_eq_lem_62 l c n _ _).symm))
    fun z _ => by
      rw [AuxNs1794.aux_eq_lem_16271, sum_eq_lem_320]
      exact (congrArg₂ (· + ·) (aux_eq_lem_14361 l u (top z (aux_sym_204 z)) (aux_decl_34 z))
        (sum_eq_lem_597 l c n (fun p => top z ((aux_sym_204 z).succAbove p)) (aux_decl_456 z))).ge
  rintro ((⟨⟩ | v) | ⟨p, ⟨⟩ | v⟩) x₁ x₂ h
  · show top x₁ (aux_sym_204 x₁) = top x₂ (aux_sym_204 x₂)
    exact congr (h (.inl (.inl true)) (zero_add _).symm) (h (.inl (.inl false)) (zero_add _).symm)
  · exact h (.inr v) rfl
  · show top x₁ ((aux_sym_204 x₁).succAbove p) = top x₂ ((aux_sym_204 x₂).succAbove p)
    exact congr (h (.inl (.inl true)) (zero_add _).symm)
      (congrArg (fun i : Fin (n + 1) => i.succAbove p) (h (.inl (.inl false)) (zero_add _).symm))
  · exact h (.inl (.inr (p, v))) rfl

variable {c u} in
theorem aux_le_lem_1770 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).aux_sym_9299 F ≤
    (aux_decl_451 l (aux_sym_340.aux_decl_189 A) u).aux_sym_9299 F + n * (aux_decl_451 l (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F :=
  ((aux_lem_2158 c u n l).aux_le_lem_319 F (aux_ne_zero_lem_642 n l _ hc hu)).trans_eq (by
    rw [aux_sym_10314.aux_eq_lem_8492 F (aux_ne_zero_lem_56 l hu) (aux_ne_zero_lem_456 l n hc), aux_eq_lem_9945 F l n hc])

abbrev auxDef_8647 : aux_sym_10314 := (sym c c n l 0).aux_sym_5038 (M := Fin (n + 1)) (auxDef_7540 c c n l 0) (fun i => i) c.d

abbrev aux_decl_51 : aux_sym_10314 := aux_sym_10314.aux_sym_303 (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem aux_lem_33466 : (auxDef_8647 c n l).aux_sym_7606 ((aux_decl_51 c n).mul (aux_sym_4875 l c (n + 1))) := by
  classical
  let w (z : ∀ v, (auxDef_8647 c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (z (.inr v)) (z (.inl (.inr v)))
      (fun p => z (.inl (.inl (.inr (p, v))))) j
  have hw (z : ∀ v, (auxDef_8647 c n l).X v)
      (hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false)))) :
      w z (z (.inl (.inl (.inl false)))) = (fun v => z (.inl (.inr v))) ∧
        ∀ p, w z (Fin.succAbove (z (.inl (.inl (.inl false)))) p) =
          fun v => z (.inl (.inl (.inr (p, v)))) :=
    ⟨funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_same _ _ _,
      fun p => funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_succAbove _ _ _ _⟩
  refine aux_lem_31326 (fun z v => match v with
    | .inl o => o.elim (z (.inl (.inl (.inl false)))) fun v => z (.inr v)
    | .inr v => auxDef_6099 l c (z (.inl (.inl (.inl true)))) (w z) v) ?_ (fun z => ?_) fun z h0 => ?_
  · rintro ((_ | v) | ⟨j, ⟨⟩ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have aux_sym_7858 : ∀ p, x₁ (.inl (.inl (.inr (p, v)))) = x₂ (.inl (.inl (.inr (p, v)))) :=
        fun p => h _ rfl
      show w x₁ j v = w x₂ j v
      simp only [w, h (.inr v) rfl, h (.inl (.inr v)) rfl, aux_sym_7858]
  · show (if _ then _ else _) = (if _ then _ else _) * (aux_sym_4875 l c (n + 1)).T (auxDef_6099 l c _ (w z))
    refine Eq.trans ?_ (congrArg (_ * ·) (prod_eq_lem_62 l c (n + 1) _ _).symm)
    split_ifs with hA hB hB
    · obtain ⟨h1, h2⟩ := hw z hA
      rw [one_mul]
      refine (aux_lem_21318 _).trans ?_
      rw [Fin.prod_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
      simp only [h2]
      rfl
    · refine absurd ?_ hB
      rintro (_ | a) (_ | b)
      exacts [rfl, (hA b).symm, hA a, (hA a).trans (hA b).symm]
    · exact (hA fun v => hB (some v) none).elim
    · rw [zero_mul]
  · have hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false))) := by
      by_contra hz
      exact h0 (by
        show (if _ then _ else _) = _
        split_ifs with h <;> first | rfl | exact (hz h).elim)
    obtain ⟨h1, h2⟩ := hw z hz
    refine le_of_eq (((aux_sym_10314.aux_eq_lem_10015 _ _ _ _ z).trans (sum_eq_lem_320 _)).trans
      (Eq.trans ?_ (AuxNs1794.aux_eq_lem_16271 _ _ _).symm))
    refine Eq.trans ?_ ((congrArg (· + _)
      (by simp [aux_decl_51, aux_sym_10314.aux_decl_350, aux_sym_10314.aux_sym_303] : (aux_decl_51 c n).aux_decl_350 _ = 0)).trans (zero_add _)).symm
    refine Eq.trans ?_ (sum_eq_lem_597 l c (n + 1) (z (.inl (.inl (.inl true)))) (w z)).symm
    rw [Fin.sum_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
    simp only [h2]
    rfl

variable {c} in
theorem log_le_lem_377 (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.aux_sym_6549 ≤ R) : (sym c c n l 0).aux_sym_9299 F ≤
    (n + 1) * (aux_decl_451 l (aux_sym_340.aux_decl_189 A) c).aux_sym_9299 F + Real.pi * R * Real.log (n + 1) := by
  have h_step_12408 : 0 ≤ R := c.aux_le_lem_8747.trans hR
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  have hV : aux_sym_9435 (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (le_of_dist_lem _ (fun _ => 0) h_step_12408 ?_).trans_eq (by rw [aux_eq_zero_lem_1873, zero_add])
    rintro (_ | v)
    · simpa using h_step_12408
    · simpa using (c.norm_le_lem_305 v).trans hR
  have aux_sym_8036 : (aux_decl_51 c n).T ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)), by simp [aux_decl_51, aux_sym_10314.aux_sym_303]; exact one_ne_zero⟩
  have h1 := ((aux_sym_10314.aux_lem_31727 (sym c c n l 0) (auxDef_7540 c c n l 0) (fun i : Fin (n + 1) => i)
    c.d).trans (aux_lem_33466 c n l)).aux_le_lem_319 F (aux_ne_zero_lem_642 n l 0 hc hc)
  rw [aux_sym_10314.aux_eq_lem_8492 F aux_sym_8036 (aux_ne_zero_lem_456 l (n + 1) hc), aux_sym_10314.log_card_eq_lem_10 F, aux_eq_lem_9945 F l (n + 1) hc,
    Fintype.card_fin, Nat.cast_succ] at h1
  linarith [mul_le_mul_of_nonneg_right hV hL]

variable {c} in
theorem aux_le_lem_9656 (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.aux_sym_226 s) n l !₂[0, t * l]).aux_sym_9299 F ≤
      s * (sym c c n l 0).aux_sym_9299 F + t * (sym c (c.aux_sym_226 0) n l !₂[0, l]).aux_sym_9299 F := by
  refine le_of_eq_of_le (congrArg (aux_sym_10314.aux_sym_9299 F) (aux_lem_19846 (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (aux_le_lem_9038 F (sym c c n l 0) (aux_ne_zero_lem_642 n l 0 hc hc) _ (sym c (c.aux_sym_226 0) n l !₂[0, l]).y _
      (sym c (c.aux_sym_226 0) n l !₂[0, l]).wt _ (sym c (c.aux_sym_226 0) n l !₂[0, l]).aux_sym_6643 hs ht hst)
  · rintro (((_ | _) | _) | v)
    · show !₂[0, t * l] = s • (0 : AuxNs119) + t • !₂[0, l]
      rw [smul_zero, zero_add, aux_eq_lem_12442]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · show s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (((_ | _) | ⟨p, v⟩) | v) <;> funext x
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show c.wt v x = s * c.wt v x + t * c.wt v x
      linear_combination (-c.wt v x) * hst
    · show s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · show (n : ℝ) * c.aux_sym_6643 + s * c.aux_sym_6643 = s * (n * c.aux_sym_6643 + c.aux_sym_6643) + t * (n * c.aux_sym_6643 + 0 * c.aux_sym_6643)
    linear_combination (-(n * c.aux_sym_6643)) * hst

end aux_sym_4249.AuxNs65.AuxNs733
