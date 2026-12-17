module

public import Proofs.Matrix.MatrixLogFinset2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2244
open Flat (aux_sym_9435)

variable (F : Flat) {q : ℕ}

abbrev AuxNs2091 (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_eq_lem_5 {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (AuxNs2091 n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun r _ => by simpa using (hn r).ne']
  simp

open Classical in
def aux_sym_5217 (n : Fin q → ℕ) (p₀ : AuxNs119) (p : Fin q → AuxNs119) (c : ℝ) : aux_sym_340 (AuxNs2091 n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  h_step_24426 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  aux_sym_6643 := c

variable {n : Fin q → ℕ}

def optionDef_132 (p₀ : AuxNs119) (p : Fin q → AuxNs119) (c : ℝ) (ω : AuxNs2091 n) : ∀ l, (aux_sym_5217 n p₀ p c).X l := Option.rec ω ω

theorem aux_lem_7894 (p₀ : AuxNs119) (p : Fin q → AuxNs119) (c : ℝ) : AuxNs3160 (aux_sym_5217 n p₀ p c) (optionDef_132 p₀ p c) := by
  refine aux_lem_30241 (fun ω => ite_eq_left ⟨rfl, fun _ => rfl⟩) fun ω z hz => ?_
  have h : z none = ω ∧ ∀ i, z (some i) = ω i := not_not.1 fun aux_sym_8036 => hz (ite_eq_right aux_sym_8036)
  funext l
  rcases l with _ | r
  exacts [h.1, h.2 r]

theorem aux_eq_lem_517 (p₀ : AuxNs119) (p : Fin q → AuxNs119) (c : ℝ) (x) : (aux_sym_5217 n p₀ p c).aux_decl_350 x = c :=
  (congrArg (· + c) sum_const_zero).trans (zero_add c)

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def aux_sym_112 (n : Fin q → ℕ) (y : Fin q → U → AuxNs119) : aux_sym_10314 where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : AuxNs2091 n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  aux_sym_6643 := 0

theorem aux_lem_23069 (y : Fin q → U → AuxNs119) :
    AuxNs1640 (aux_sym_112 n y) (fun _ : AuxNs2091 n => 1) fun ω (v : Fin q × U) => ω v.1 := fun _ => rfl

theorem aux_eq_zero_lem_1273 (y : Fin q → U → AuxNs119) (x) : (aux_sym_112 n y).aux_decl_350 x = 0 := (add_zero _).trans sum_const_zero

theorem aux_lem_24209 [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → AuxNs119) (G : ℝ) :
    (aux_sym_10314.aux_sym_303 M y).ex F G = Real.exp (aux_sym_9435 y * Real.log (Fintype.card M) / G) := by
  have hT : (aux_sym_10314.aux_sym_303 M y).T ≠ 0 := fun h =>
    one_ne_zero ((ite_eq_left fun _ _ => rfl).symm.trans (congrFun h fun _ => Classical.arbitrary M))
  rw [aux_sym_10314.ex, ite_eq_right hT, aux_sym_10314.log_card_eq_lem_10]

theorem aux_eq_lem_11704 (n : Fin 0 → ℕ) (y : Fin 0 → U → AuxNs119) {G : ℝ} (hG : 0 < G) : (aux_sym_112 n y).ex F G = 1 := by
  have h := (aux_lem_4857 Unit fun _ : Unit => (0 : AuxNs119)).aux_sym_89 (Equiv.ofUnique (AuxNs2091 n) Unit)
  have h_step_25190 : ∀ x, (aux_sym_10314.aux_sym_303 Unit fun _ : Unit => (0 : AuxNs119)).aux_decl_350 x = 0 := fun _ => (add_zero _).trans sum_const_zero
  have h1 := (aux_lem_23069 y).aux_sym_4418 h (fun v : Fin 0 × U => v.1.elim0) fun _ =>
    ((aux_eq_zero_lem_1273 y _).trans (h_step_25190 _).symm).le
  have h2 := h.aux_sym_4418 (aux_lem_23069 y) (fun _ _ _ _ => rfl) fun _ => ((aux_eq_zero_lem_1273 y _).trans (h_step_25190 _).symm).ge
  rw [le_antisymm (h1.aux_lem_7908 F hG) (h2.aux_lem_7908 F hG), aux_lem_24209]
  simp

theorem aux_lem_23973 [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → AuxNs119) {G : ℝ} (hG : 0 < G) :
    (aux_sym_112 n y).ex F G = (aux_sym_10314.aux_sym_303 (Fin (n 0)) (y 0)).ex F G * (aux_sym_112 (Fin.tail n) (Fin.tail y)).ex F G := by
  have h := ((aux_lem_4857 (Fin (n 0)) (y 0)).mul (aux_lem_23069 (n := Fin.tail n) (Fin.tail y))).aux_sym_89
    (Fin.consEquiv fun r => Fin (n r)).symm
  have hμ : ((fun _ : Fin (n 0) × AuxNs2091 (Fin.tail n) => (1 : ℚ) * 1) ∘ (Fin.consEquiv fun r => Fin (n r)).symm) =
      fun _ => 1 := funext fun _ => mul_one 1
  erw [hμ] at h
  have h_step_25190 : ∀ x, ((aux_sym_10314.aux_sym_303 (Fin (n 0)) (y 0)).mul (aux_sym_112 (Fin.tail n) (Fin.tail y))).aux_decl_350 x = 0 := fun x => by
    refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (add_zero 0)).trans (add_zero 0)
    rintro (v | v) - <;> rfl
  have h1 := (aux_lem_23069 y).aux_sym_4418 h ?_ fun _ => ((aux_eq_zero_lem_1273 y _).trans (h_step_25190 _).symm).le
  have h2 := h.aux_sym_4418 (aux_lem_23069 y) ?_ fun _ => ((aux_eq_zero_lem_1273 y _).trans (h_step_25190 _).symm).ge
  · rw [le_antisymm (h1.aux_lem_7908 F hG) (h2.aux_lem_7908 F hG), aux_sym_10314.aux_eq_lem_6110]
  · rintro (u | ⟨r, u⟩) ω ω' hω
    exacts [hω (0, u) rfl, hω (r.succ, u) rfl]
  · rintro ⟨r, u⟩ ω ω' hω
    induction r using Fin.cases with
    | zero => exact hω (.inl u) rfl
    | succ r => exact hω (.inr (r, u)) rfl

theorem exp_log_eq_lem_11 [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → AuxNs119) {G : ℝ} (hG : 0 < G) :
    (aux_sym_112 n y).ex F G = Real.exp ((∑ r, aux_sym_9435 (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [aux_eq_lem_11704 F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [aux_lem_23973 F n y hG, aux_lem_24209, ih (n := Fin.tail n) (fun r => hn r.succ), Fin.sum_univ_succ, add_div, Real.exp_add,
      Fintype.card_fin]
    rfl
end units

theorem exp_log_eq_lem_7 (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : AuxNs119) (p p' : Fin q → AuxNs119) (c c' : ℝ) {G : ℝ}
    (hG : 0 < G) :
    (aux_sym_352 s (aux_sym_5217 n p₀' p' c') (aux_sym_5217 n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (aux_sym_9435 ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  let y : Fin q → Fin 4 → AuxNs119 := fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  have hp := aux_lem_1720 s (aux_lem_7894 (n := n) p₀' p' c') (aux_lem_7894 p₀ p c)
  have hu := (aux_lem_23069 (n := n) y).up (c' + c - s * Real.log (Fintype.card (AuxNs2091 n)))
  have h_step_25190 : ∀ ω x, (aux_sym_352 s (aux_sym_5217 n p₀' p' c') (aux_sym_5217 n p₀ p c)).aux_decl_350 (auxDef_9793 s (optionDef_132 p₀' p' c') (optionDef_132 p₀ p c) ω) =
      ((aux_sym_112 n y).up (c' + c - s * Real.log (Fintype.card (AuxNs2091 n)))).aux_decl_350 x := fun ω x => by
    rw [log_card_lem_13, aux_eq_lem_517, aux_eq_lem_517]
    exact (((aux_eq_lem_4311 _ _ x).trans (congrArg (· + _) (aux_eq_zero_lem_1273 y x))).trans (zero_add _)).symm
  have h1 := hp.aux_sym_4418 hu ?_ fun _ => (h_step_25190 _ _).le
  have h2 := hu.aux_sym_4418 hp ?_ fun _ => (h_step_25190 _ _).ge
  · rw [le_antisymm (h1.aux_lem_7908 F hG) (h2.aux_lem_7908 F hG), aux_sym_10314.aux_eq_lem_1656, exp_log_eq_lem_11 F hn y hG, ← Real.exp_add, ← add_div,
      log_card_eq_lem_5 hn]
    simp only [sub_mul, sum_sub_distrib, mul_sum, y]
    congr 2
    ring
  · rintro ⟨r, u⟩ ω ω' hω
    fin_cases u
    exacts [congrFun (hω (.inr none) rfl) r, hω (.inr (some r)) rfl, congrFun (hω (.inl none) rfl) r,
      hω (.inl (some r)) rfl]
  · rintro ((_ | r) | _ | r) ω ω' hω
    exacts [funext fun r => hω (r, 2) rfl, hω (r, 3) rfl, funext fun r => hω (r, 0) rfl, hω (r, 1) rfl]

theorem le_of_matrix_lem_86 {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ) (p₀ : AuxNs119)
    (p p' : ι → Fin q → AuxNs119) (c c' : ι → ℝ) (t t' : κ → Fin q → AuxNs119) (d d' : κ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (aux_sym_5631 s (fun k => aux_sym_5217 n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => aux_sym_5217 n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (aux_sym_5631 s (fun k => aux_sym_5217 n p₀ (t k) (d k)) (fun i => aux_sym_5217 n p₀ (p i) (c i)) m).ex F G ^ (1 - θ) *
        (aux_sym_5631 s (fun k => aux_sym_5217 n p₀ (t' k) (d' k)) (fun i => aux_sym_5217 n p₀ (p' i) (c' i)) m).ex F G ^ θ := by
  let P := aux_sym_5631 s (fun k => aux_sym_5217 n p₀ (t k) (d k)) (fun i => aux_sym_5217 n p₀ (p i) (c i)) m
  let P' := aux_sym_5631 s (fun k => aux_sym_5217 n p₀ (t' k) (d' k)) (fun i => aux_sym_5217 n p₀ (p' i) (c' i)) m
  let h_step_7037 := aux_sym_5631 s (fun k => aux_sym_5217 n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
    (fun i => aux_sym_5217 n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m
  let y' : P.V → AuxNs119 := P'.y
  let w' : ∀ v, P.X v → ℝ := P'.wt
  have h_step_14397 : ∀ x : AuxNs119, x = (1 - θ) • x + θ • x := fun x => by module
  have hy : h_step_7037.y = (1 - θ) • P.y + θ • y' := by
    funext v
    rcases v with (_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩
    · exact h_step_14397 _
    · exact h_step_14397 _
    · change (1 - θ) • t k r + θ • t' k r + !₂[0, s] = (1 - θ) • (t k r + !₂[0, s]) + θ • (t' k r + !₂[0, s])
      module
    · exact h_step_14397 _
    · exact h_step_14397 _
    · rfl
  have aux_sym_6647 : ∀ {X : Type} (o : Option X), o.elim (0 : ℝ) (fun _ => 0) =
      (1 - θ) * o.elim (0 : ℝ) (fun _ => 0) + θ * o.elim (0 : ℝ) fun _ => 0 := by
    rintro X (_ | x) <;> simp
  have hw : h_step_7037.wt = (1 - θ) • P.wt + θ • w' := by
    funext v x
    rcases v with (_ | ⟨k, l⟩) | _ | ⟨i, l⟩
    exacts [rfl, aux_sym_6647 x, rfl, aux_sym_6647 x]
  have h0 : h_step_7037.aux_sym_6643 = (1 - θ) * P.aux_sym_6643 + θ * P.aux_sym_6643 := by
    change P.aux_sym_6643 = _
    ring
  have h := aux_sym_10314.aux_le_lem_3174 F P P.y y' P.wt w' P.aux_sym_6643 P.aux_sym_6643 hθ hG
  rw [← hy, ← hw, ← h0] at h
  exact h

end aux_sym_4249.AuxNs65.AuxNs2244
