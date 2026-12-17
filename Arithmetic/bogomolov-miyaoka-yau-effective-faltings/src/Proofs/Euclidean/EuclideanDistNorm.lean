module

public import Proofs.Matrix.MatrixEuclideanTendstoLe
public import Proofs.Polynomial.PolyMatrixEuclideanEq
public import Proofs.Finset.FinsetOptionSumEq

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs733
open Flat (aux_sym_9435)

variable (F : Flat) {A : Type} [Fintype A]

theorem aux_lem_31326 {a b : aux_sym_10314} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.aux_decl_350 x ≤ b.aux_decl_350 (ψ x)) : a.aux_sym_7606 b := by
  refine (aux_sym_10314.of_sum_lem_4 (K := fun x x' => aux_sym_4076 (x' = ψ x)) (aux_mem_lem_2255 b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).aux_sym_4418
  · rw [sum_eq_lem_27, hT]
  · obtain rfl : x' = ψ x := aux_iff_lem_373.1 h'
    exact hw x (hT x ▸ h)

theorem dist_log_le_lem_16 (a : aux_sym_10314) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → AuxNs119) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.aux_sym_5931 y a.wt a.aux_sym_6643).aux_sym_9299 F ≤ a.aux_sym_9299 F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := log_card_le_of_finset_lem_22 F.toAuxStruct18 h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.aux_sym_8423, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 a.T a.wt + a.aux_sym_6643 ≤ (auxDef_11793 F.toAuxStruct18 a.y).auxDef_2674 a.T a.wt + a.aux_sym_6643 + _
  linarith

private theorem le_of_exp_lem_23 {a b : aux_sym_10314} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.aux_sym_9299 F ≤ b.aux_sym_9299 F + s := by
  rw [aux_sym_10314.exp_eq_lem_79 F 1 ha, aux_sym_10314.exp_eq_lem_79 F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem log_card_le_of_dist_lem {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : aux_sym_10314) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → AuxNs119) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.aux_sym_5038 v₀ c q).aux_sym_9299 F ≤ a.aux_sym_9299 F + Real.pi * R * Real.log (Fintype.card M) :=
  le_of_exp_lem_23 F ((aux_sym_10314.aux_lem_31727 a v₀ c q).aux_sym_356 h0) h0 (aux_sym_10314.exp_log_le_of_dist_lem F a v₀ c q hR hq one_pos)

theorem aux_le_lem_9038 (a : aux_sym_10314) (h0 : a.T ≠ 0) (y y' : a.V → AuxNs119) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.aux_sym_5931 (s • y + t • y') (s • w + t • w') (s * c + t * c')).aux_sym_9299 F ≤
      s * (a.aux_sym_5931 y w c).aux_sym_9299 F + t * (a.aux_sym_5931 y' w' c').aux_sym_9299 F := by
  have h := (convex_lem_8 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (auxDef_11793 F.toAuxStruct18 (s • y + t • y')).auxDef_2674 a.T (s • w + t • w') ≤
    s * (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 a.T w + t * (auxDef_11793 F.toAuxStruct18 y').auxDef_2674 a.T w' at h
  change (auxDef_11793 F.toAuxStruct18 (s • y + t • y')).auxDef_2674 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((auxDef_11793 F.toAuxStruct18 y).auxDef_2674 a.T w + c) + t * ((auxDef_11793 F.toAuxStruct18 y').auxDef_2674 a.T w' + c')
  linarith

theorem aux_lem_19846 (a : aux_sym_10314) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.aux_sym_5931 y w c = a.aux_sym_5931 y' w' c' := by rw [hy, hw, hc]

theorem aux_eq_lem_11886 (s t : ℝ) : (!₂[0, s] : AuxNs119) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem aux_eq_lem_12442 (s t : ℝ) : s • (!₂[0, t] : AuxNs119) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem aux_eq_zero_lem_1650 : (!₂[0, 0] : AuxNs119) = 0 := by
  ext i
  fin_cases i <;> simp

theorem norm_eq_lem_110 {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : AuxNs119)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def aux_decl_451 (s : ℝ) (t u : aux_sym_340 A) : aux_sym_10314 := aux_sym_307 s t u fun β α => aux_sym_4076 (β = α)

theorem log_card_eq_lem_9 (s : ℝ) (t u : aux_sym_340 A) :
    (aux_sym_352 s t u).aux_sym_9299 F + s * Real.log (Fintype.card A) = (aux_decl_451 s t u).aux_sym_9299 F :=
  (congrArg (· + _) (aux_sym_10314.aux_eq_lem_4006 F (aux_decl_451 s t u) _)).trans (neg_add_cancel_right ..)

theorem sum_eq_lem_508 (s : ℝ) (t u : aux_sym_340 A) (z) :
    (aux_decl_451 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_eq_lem_849 β _)

theorem aux_eq_lem_5396 (ω : A) (z) : (aux_sym_340.aux_decl_189 A).T ω z = aux_sym_4076 (z () = ω) := (aux_eq_lem_3408 1).trans (mul_one _)

theorem aux_eq_zero_lem_34 (z) : (aux_sym_340.aux_decl_189 A).aux_decl_350 z = 0 := (add_zero _).trans sum_const_zero

theorem aux_ne_zero_lem_1013 [Nonempty A] : ∃ ω, (aux_sym_340.aux_decl_189 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (aux_eq_lem_5396 ..).trans_ne (aux_iff_lem_373.2 rfl)⟩⟩

def aux_decl_669 (s : ℝ) (u : aux_sym_340 A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).X v := Sum.rec (fun _ => ω) x

theorem aux_eq_lem_803 (s : ℝ) (u : aux_sym_340 A) (ω x) : (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).T (aux_decl_669 s u ω x) = u.T ω x :=
  (sum_eq_lem_508 ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (aux_eq_lem_5396 ..)).trans (sum_eq_lem_849 _ _))

theorem aux_eq_lem_14361 (s : ℝ) (u : aux_sym_340 A) (ω x) : (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).aux_decl_350 (aux_decl_669 s u ω x) = u.aux_decl_350 x :=
  (aux_eq_lem_432 ..).trans ((congrArg (· + _) (aux_eq_zero_lem_34 _)).trans (zero_add _))

theorem aux_ne_zero_lem_56 (s : ℝ) {u : aux_sym_340 A} (hu : ∃ ω, u.T ω ≠ 0) : (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨aux_decl_669 s u ω x, (aux_eq_lem_803 ..).trans_ne hx⟩

section aux_sym_4875
variable (s : ℝ) (u : aux_sym_340 A) (m : ℕ)

def aux_sym_4875 : aux_sym_10314 := AuxNs1794.aux_decl_151 fun _ : Fin m => aux_decl_451 s (aux_sym_340.aux_decl_189 A) u

variable {m} in
def auxDef_6099 (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (aux_sym_4875 s u m).X v :=
  fun p => aux_decl_669 s u (ω p.1) (x p.1) p.2

theorem prod_eq_lem_62 (ω x) : (aux_sym_4875 s u m).T (auxDef_6099 s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).T (aux_decl_669 s u (ω p) (x p))) _ fun p => aux_eq_lem_803 s u (ω p) (x p)

theorem sum_eq_lem_597 (ω x) : (aux_sym_4875 s u m).aux_decl_350 (auxDef_6099 s u ω x) = ∑ p, u.aux_decl_350 (x p) :=
  (AuxNs1794.sum_eq_lem_795 ..).trans (sum_congr rfl fun p _ => aux_eq_lem_14361 s u (ω p) (x p))

variable {u}
theorem aux_ne_zero_lem_456 (hu : ∃ ω, u.T ω ≠ 0) : (aux_sym_4875 s u m).T ≠ 0 := AuxNs1794.aux_ne_zero_lem_19 fun _ => aux_ne_zero_lem_56 s hu

theorem aux_eq_lem_9945 (hu : ∃ ω, u.T ω ≠ 0) : (aux_sym_4875 s u m).aux_sym_9299 F = m * (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).aux_sym_9299 F := by
  rw [aux_sym_4875, AuxNs1794.sum_eq_lem_536 F _ fun _ => aux_ne_zero_lem_56 s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end aux_sym_4875

theorem log_card_eq_lem_22 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (aux_decl_451 s (aux_sym_340.aux_decl_189 A) (aux_sym_340.aux_decl_189 A)).aux_sym_9299 F = s * Real.log (Fintype.card A) := by
  have h := aux_eq_lem_7942 (A := A) F hs 1
  rw [aux_sym_10314.exp_eq_lem_79 F 1 (a := aux_sym_352 s _ _) (aux_ne_zero_lem_56 s aux_ne_zero_lem_1013), div_one, Real.exp_eq_one_iff] at h
  rw [← log_card_eq_lem_9, h, zero_add]

end aux_sym_4249.AuxNs65.AuxNs733
