module

public import Proofs.Matrix.MatrixEuclideanTendstoLe3
public import Proofs.Matrix.MatrixDistNormLe3
public import Proofs.Finset.FinsetOptionSumEq4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs733
open Flat (aux_sym_9435)

variable (F : Flat) {A : Type} [Fintype A]

theorem aux_lem_31326 {a b : aux_sym_10314} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v')
    (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.aux_decl_350 x ≤ b.aux_decl_350 (ψ x)) : a.aux_sym_7606 b := by
  refine (aux_sym_10314.of_sum_lem_4 (K := fun x x' => aux_sym_4076 (x' = ψ x)) ?_ (fun x => ?_) ?_).aux_sym_4418
  · refine aux_mem_lem_2255 b.y (fun j x x' => x' j = ψ x j) (fun j x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff
    show (x₁' j = ψ x₁ j) = (x₂' j = ψ x₂ j)
    rw [h' j rfl, hψ j x₁ x₂ h]
  · rw [hT, sum_eq_lem_27]
  · intro x x' hb hK
    obtain rfl := aux_iff_lem_373.1 hK
    exact hw x (hT x ▸ hb)

theorem dist_log_le_lem_16 (a : aux_sym_10314) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → AuxNs119)
    (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.aux_sym_5931 y a.wt a.aux_sym_6643).aux_sym_9299 F ≤ a.aux_sym_9299 F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have hu : y = Function.update a.y v (y v) := Function.eq_update_iff.2 ⟨rfl, hy⟩
  have := log_card_le_of_finset_lem_22 F.toAuxStruct18 h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [card_univ, F.aux_sym_8423, ← hu, mul_comm] at this
  change (auxDef_11793 F.toAuxStruct18 y).auxDef_2674 a.T a.wt + a.aux_sym_6643 ≤ (auxDef_11793 F.toAuxStruct18 a.y).auxDef_2674 a.T a.wt + a.aux_sym_6643 + _
  linarith

theorem log_card_le_of_dist_lem {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : aux_sym_10314)
    (h0 : a.T ≠ 0) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → AuxNs119) {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.aux_sym_5038 v₀ c q).aux_sym_9299 F ≤ a.aux_sym_9299 F + Real.pi * R * Real.log (Fintype.card M) := by
  have h := aux_sym_10314.exp_log_le_of_dist_lem F a v₀ c q hR hq one_pos
  rw [aux_sym_10314.exp_eq_lem_79 F 1 ((a.aux_lem_31727 v₀ c q).aux_sym_356 h0), aux_sym_10314.exp_eq_lem_79 F 1 h0,
    ← Real.exp_add, Real.exp_le_exp] at h
  simpa using h

theorem aux_le_lem_9038 (a : aux_sym_10314) (h0 : a.T ≠ 0) (y y' : a.V → AuxNs119) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.aux_sym_5931 (s • y + t • y') (s • w + t • w') (s * c + t * c')).aux_sym_9299 F ≤
      s * (a.aux_sym_5931 y w c).aux_sym_9299 F + t * (a.aux_sym_5931 y' w' c').aux_sym_9299 F := by
  have h := (convex_lem_8 F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  change (auxDef_11793 F.toAuxStruct18 (s • y + t • y')).auxDef_2674 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((auxDef_11793 F.toAuxStruct18 y).auxDef_2674 a.T w + c) + t * ((auxDef_11793 F.toAuxStruct18 y').auxDef_2674 a.T w' + c')
  linarith

theorem aux_lem_19846 (a : aux_sym_10314) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.aux_sym_5931 y w c = a.aux_sym_5931 y' w' c' := by
  subst hy hw hc; rfl

theorem aux_eq_lem_11886 (s t : ℝ) : (!₂[0, s] : AuxNs119) + !₂[0, t] = !₂[0, s + t] := by
  ext i; fin_cases i <;> simp

theorem aux_eq_lem_12442 (s t : ℝ) : s • (!₂[0, t] : AuxNs119) = !₂[0, s * t] := by
  ext i; fin_cases i <;> simp

theorem aux_eq_zero_lem_1650 : (!₂[0, 0] : AuxNs119) = 0 := by
  ext i; fin_cases i <;> simp

theorem norm_eq_lem_110 {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : AuxNs119)‖ = s := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq hs]

def aux_decl_451 (s : ℝ) (t u : aux_sym_340 A) : aux_sym_10314 := aux_sym_307 s t u fun β α => aux_sym_4076 (β = α)

theorem log_card_eq_lem_9 (s : ℝ) (t u : aux_sym_340 A) :
    (aux_sym_352 s t u).aux_sym_9299 F + s * Real.log (Fintype.card A) = (aux_decl_451 s t u).aux_sym_9299 F := by
  simp only [aux_sym_352, aux_sym_10314.aux_eq_lem_4006, neg_add_cancel_right]; rfl

theorem sum_eq_lem_508 (s : ℝ) (t u : aux_sym_340 A) (z) :
    (aux_decl_451 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  simp only [aux_decl_451, aux_sym_307, mul_assoc]
  exact sum_congr rfl fun β _ => sum_eq_lem_849 β fun α => t.T β _ * u.T α _

theorem aux_eq_lem_5396 (ω : A) (z) : (aux_sym_340.aux_decl_189 A).T ω z = aux_sym_4076 (z () = ω) := by
  rfl

theorem aux_eq_zero_lem_34 (z) : (aux_sym_340.aux_decl_189 A).aux_decl_350 z = 0 := by
  simp [aux_sym_340.aux_decl_350, aux_sym_340.aux_decl_189]

theorem aux_ne_zero_lem_1013 [Nonempty A] : ∃ ω, (aux_sym_340.aux_decl_189 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  exact ⟨ω, Function.ne_iff.2 ⟨fun _ => ω, show aux_sym_4076 (ω = ω) ≠ 0 by simp [aux_sym_4076]⟩⟩

def aux_decl_669 (s : ℝ) (u : aux_sym_340 A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).X v :=
  Sum.rec (fun _ => ω) x

theorem aux_eq_lem_803 (s : ℝ) (u : aux_sym_340 A) (ω x) : (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).T (aux_decl_669 s u ω x) = u.T ω x := by
  rw [sum_eq_lem_508]
  simp only [aux_decl_669]
  exact sum_eq_lem_849 ω fun ω' => u.T ω' x

theorem aux_eq_lem_14361 (s : ℝ) (u : aux_sym_340 A) (ω x) :
    (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).aux_decl_350 (aux_decl_669 s u ω x) = u.aux_decl_350 x := by
  exact (aux_eq_lem_432 s _ u _ (aux_decl_669 s u ω x)).trans
    ((congrArg (· + _) (aux_eq_zero_lem_34 _)).trans (zero_add _))

theorem aux_ne_zero_lem_56 (s : ℝ) {u : aux_sym_340 A} (hu : ∃ ω, u.T ω ≠ 0) : (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨aux_decl_669 s u ω x, by rwa [aux_eq_lem_803]⟩

section aux_sym_4875
variable (s : ℝ) (u : aux_sym_340 A) (m : ℕ)

def aux_sym_4875 : aux_sym_10314 := AuxNs1794.aux_decl_151 fun _ : Fin m => aux_decl_451 s (aux_sym_340.aux_decl_189 A) u

variable {m} in
def auxDef_6099 (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (aux_sym_4875 s u m).X v :=
  fun p => aux_decl_669 s u (ω p.1) (x p.1) p.2

theorem prod_eq_lem_62 (ω x) : (aux_sym_4875 s u m).T (auxDef_6099 s u ω x) = ∏ p, u.T (ω p) (x p) := by
  show ∏ p, (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).T (aux_decl_669 s u (ω p) (x p)) = _
  exact prod_congr rfl fun p _ => aux_eq_lem_803 s u (ω p) (x p)

theorem sum_eq_lem_597 (ω x) : (aux_sym_4875 s u m).aux_decl_350 (auxDef_6099 s u ω x) = ∑ p, u.aux_decl_350 (x p) := by
  exact (AuxNs1794.sum_eq_lem_795 _ (auxDef_6099 s u ω x)).trans
    (sum_congr rfl fun p _ => aux_eq_lem_14361 s u (ω p) (x p))

variable {u}
theorem aux_ne_zero_lem_456 (hu : ∃ ω, u.T ω ≠ 0) : (aux_sym_4875 s u m).T ≠ 0 := by
  exact AuxNs1794.aux_ne_zero_lem_19 fun _ => aux_ne_zero_lem_56 s hu

theorem aux_eq_lem_9945 (hu : ∃ ω, u.T ω ≠ 0) : (aux_sym_4875 s u m).aux_sym_9299 F = m * (aux_decl_451 s (aux_sym_340.aux_decl_189 A) u).aux_sym_9299 F := by
  unfold aux_sym_4875
  rw [AuxNs1794.sum_eq_lem_536 F _ fun _ => aux_ne_zero_lem_56 s hu, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
end aux_sym_4875

theorem log_card_eq_lem_22 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (aux_decl_451 s (aux_sym_340.aux_decl_189 A) (aux_sym_340.aux_decl_189 A)).aux_sym_9299 F = s * Real.log (Fintype.card A) := by
  have h := aux_eq_lem_7942 F (A := A) hs 1
  unfold aux_sym_10314.ex at h
  split_ifs at h with hT
  · norm_num at h
  rw [div_one, Real.exp_eq_one_iff] at h
  rw [← log_card_eq_lem_9, h, zero_add]

end aux_sym_4249.AuxNs65.AuxNs733
