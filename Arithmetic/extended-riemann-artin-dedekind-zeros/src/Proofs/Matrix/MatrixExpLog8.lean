module

public import Proofs.Matrix.MatrixLogFinset8

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2244
open Flat (aux_sym_9435)

variable (F : Flat) {q : ℕ}

abbrev AuxNs2091 (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_eq_lem_5 {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (AuxNs2091 n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  exact Real.log_prod fun r _ => by exact_mod_cast (hn r).ne'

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

def optionDef_132 (p₀ : AuxNs119) (p : Fin q → AuxNs119) (c : ℝ) (ω : AuxNs2091 n) : ∀ l, (aux_sym_5217 n p₀ p c).X l :=
  Option.rec ω ω

theorem aux_lem_7894 (p₀ : AuxNs119) (p : Fin q → AuxNs119) (c : ℝ) : AuxNs3160 (aux_sym_5217 n p₀ p c) (optionDef_132 p₀ p c) := by
  refine aux_lem_30241 (fun ω => by simp [aux_sym_5217, optionDef_132]) fun ω z h => ?_
  simp only [aux_sym_5217] at h
  split_ifs at h with hz
  · funext o
    cases o with
    | none => exact hz.1
    | some i => exact hz.2 i
  · exact absurd rfl h

theorem aux_eq_lem_517 (p₀ : AuxNs119) (p : Fin q → AuxNs119) (c : ℝ) (x) : (aux_sym_5217 n p₀ p c).aux_decl_350 x = c := by
  simp [aux_sym_340.aux_decl_350, aux_sym_5217]

private theorem aux_eq_lem_9550 {S : Type} [Fintype S] {μ : S → ℚ} {a b : aux_sym_10314} {φ : S → ∀ v, a.X v}
    {ψ : S → ∀ v, b.X v} (ha : AuxNs1640 a μ φ) (hb : AuxNs1640 b μ ψ)
    (hab : ∀ v, AuxNs6446 b ψ (a.y v) fun s => φ s v) (hba : ∀ v, AuxNs6446 a φ (b.y v) fun s => ψ s v)
    (hw : ∀ s, a.aux_decl_350 (φ s) = b.aux_decl_350 (ψ s)) {G : ℝ} (hG : 0 < G) : a.ex F G = b.ex F G :=
  le_antisymm (by simpa using ha.aux_lem_7908 hb hab (c := 0) (fun s => by simp [hw]) F hG)
    (by simpa using hb.aux_lem_7908 ha hba (c := 0) (fun s => by simp [hw]) F hG)

private theorem aux_eq_zero_lem_1874 {a : aux_sym_10314} (hw : ∀ v x, a.wt v x = 0) (h0 : a.aux_sym_6643 = 0) (x) : a.aux_decl_350 x = 0 := by
  simp [aux_sym_10314.aux_decl_350, hw, h0]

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
    AuxNs1640 (aux_sym_112 n y) (fun _ : AuxNs2091 n => 1) fun ω (v : Fin q × U) => ω v.1 :=
  fun _ => rfl

theorem aux_eq_zero_lem_1273 (y : Fin q → U → AuxNs119) (x) : (aux_sym_112 n y).aux_decl_350 x = 0 := by
  simp [aux_sym_10314.aux_decl_350, aux_sym_112]

theorem aux_lem_24209 [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → AuxNs119) (G : ℝ) :
    (aux_sym_10314.aux_sym_303 M y).ex F G = Real.exp (aux_sym_9435 y * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have hT : (aux_sym_10314.aux_sym_303 M y).T ≠ 0 := fun h => by
    have := congrFun h fun _ => m
    simp [aux_sym_10314.aux_sym_303] at this
    exact one_ne_zero this
  rw [aux_sym_10314.exp_eq_lem_79 F G hT, aux_sym_10314.log_card_eq_lem_10]

theorem aux_eq_lem_11704 (n : Fin 0 → ℕ) (y : Fin 0 → U → AuxNs119) {G : ℝ} (hG : 0 < G) :
    (aux_sym_112 n y).ex F G = 1 := by
  have hb := (aux_lem_4857 Unit fun _ : Unit => (0 : AuxNs119)).aux_sym_89 (Equiv.ofUnique (AuxNs2091 n) Unit)
  rw [aux_eq_lem_9550 F (aux_lem_23069 y) hb (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ => (aux_eq_zero_lem_1874 (fun _ _ => rfl) rfl _).trans (aux_eq_zero_lem_1874 (fun _ _ => rfl) rfl _).symm) hG,
    aux_lem_24209]
  simp

theorem aux_lem_23973 [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → AuxNs119) {G : ℝ}
    (hG : 0 < G) : (aux_sym_112 n y).ex F G =
      (aux_sym_10314.aux_sym_303 (Fin (n 0)) (y 0)).ex F G * (aux_sym_112 (Fin.tail n) (Fin.tail y)).ex F G := by
  have hb := (aux_lem_4857 (Fin (n 0)) (y 0)).mul (aux_lem_23069 (n := Fin.tail n) (Fin.tail y))
  simp only [mul_one] at hb
  have ha := (aux_lem_23069 (n := n) y).aux_sym_89 (Fin.consEquiv fun r => Fin (n r))
  rw [← aux_sym_10314.aux_eq_lem_6110, aux_eq_lem_9550 F ha hb ?_ ?_ (fun _ => (aux_eq_zero_lem_1874 (fun _ _ => rfl) rfl _).trans
    (aux_eq_zero_lem_1874 (by rintro (v | v) x <;> rfl) (by simp [aux_sym_10314.mul, aux_sym_10314.aux_sym_303, aux_sym_112]) _).symm) hG]
  · rintro ⟨r, u⟩
    cases r using Fin.cases with
    | zero => exact fun s s' hs => hs (.inl u) rfl
    | succ r => exact fun s s' hs => hs (.inr (r, u)) rfl
  · rintro (u | ⟨r, u⟩) s s' hs
    · exact hs (0, u) rfl
    · exact hs (r.succ, u) rfl

theorem exp_log_eq_lem_11 [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → AuxNs119) {G : ℝ} (hG : 0 < G) :
    (aux_sym_112 n y).ex F G = Real.exp ((∑ r, aux_sym_9435 (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [aux_eq_lem_11704 F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [aux_lem_23973 F n y hG, aux_lem_24209, ih (n := Fin.tail n) (fun r => hn r.succ),
      Fin.sum_univ_succ, add_div, Real.exp_add, Fintype.card_fin]
    rfl
end units

theorem exp_log_eq_lem_7 (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : AuxNs119) (p p' : Fin q → AuxNs119) (c c' : ℝ)
    {G : ℝ} (hG : 0 < G) :
    (aux_sym_352 s (aux_sym_5217 n p₀' p' c') (aux_sym_5217 n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (aux_sym_9435 ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  have ha := aux_lem_1720 s (aux_lem_7894 (n := n) p₀' p' c') (aux_lem_7894 p₀ p c)
  have hb := (aux_lem_23069 (n := n) fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]).up
    (c' + c - s * Real.log (Fintype.card (AuxNs2091 n)))
  rw [aux_eq_lem_9550 F ha hb ?_ ?_ ?_ hG, aux_sym_10314.aux_eq_lem_1656, exp_log_eq_lem_11 F hn _ hG, log_card_eq_lem_5 hn,
    ← Real.exp_add, ← add_div]
  · congr 2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · rintro ((_ | r) | (_ | r)) ω ω' hs
    · exact funext fun r => hs (r, 2) rfl
    · exact hs (r, 3) rfl
    · exact funext fun r => hs (r, 0) rfl
    · exact hs (r, 1) rfl
  · rintro ⟨r, j⟩ ω ω' hs
    fin_cases j
    · exact congrFun (hs (.inr none) rfl) r
    · exact hs (.inr (some r)) rfl
    · exact congrFun (hs (.inl none) rfl) r
    · exact hs (.inl (some r)) rfl
  · intro ω
    rw [log_card_lem_13, aux_eq_lem_517, aux_eq_lem_517]
    simp [aux_sym_10314.aux_decl_350, aux_sym_10314.up, aux_sym_112]

theorem le_of_matrix_lem_86 {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ)
    (p₀ : AuxNs119) (p p' : ι → Fin q → AuxNs119) (c c' : ι → ℝ) (t t' : κ → Fin q → AuxNs119) (d d' : κ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (aux_sym_5631 s (fun k => aux_sym_5217 n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => aux_sym_5217 n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (aux_sym_5631 s (fun k => aux_sym_5217 n p₀ (t k) (d k)) (fun i => aux_sym_5217 n p₀ (p i) (c i)) m).ex F G
          ^ (1 - θ) *
        (aux_sym_5631 s (fun k => aux_sym_5217 n p₀ (t' k) (d' k)) (fun i => aux_sym_5217 n p₀ (p' i) (c' i)) m).ex F G
          ^ θ := by
  let P := aux_sym_5631 s (fun k => aux_sym_5217 n p₀ (t k) (d k)) (fun i => aux_sym_5217 n p₀ (p i) (c i)) m
  let P' := aux_sym_5631 s (fun k => aux_sym_5217 n p₀ (t' k) (d' k)) (fun i => aux_sym_5217 n p₀ (p' i) (c' i)) m
  convert aux_sym_10314.aux_le_lem_3174 F P P.y P'.y P.wt P'.wt P.aux_sym_6643 P'.aux_sym_6643 hθ hG using 3
  · simp only [P, P', aux_sym_5631, aux_sym_307, aux_sym_10314.up, aux_sym_10314.aux_sym_5931]
    congr 1
    · funext v
      erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_340.aux_sym_7739, aux_sym_5217, Option.elim_none, Option.elim_some,
          Pi.add_apply, Pi.smul_apply] <;> module
    · funext v x
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;> first
        | rfl | cases x <;> exact (by ring : (0 : ℝ) = (1 - θ) * 0 + θ * 0)
    · simp [aux_sym_340.aux_sym_7739]
      ring
  · rfl
  · rfl

end aux_sym_4249.AuxNs65.AuxNs2244
