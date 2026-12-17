module
public import Proofs.General.AuxLemmas1433
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs5789.AuxNs1675

theorem aux_sym_7464 (γ e : ℝ) : aux_sym_338 γ e 0 = 0 := rfl

theorem aux_eq_lem_479 (γ e : ℝ) (N : ℕ) : aux_sym_338 γ e (N + 1) = aux_sym_153 γ e (aux_sym_338 γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem aux_eq_lem_3682 (γ : ℝ) (om : ℕ → ℝ) : aux_sym_8356 γ om 0 = om 0 + max γ 0 := if_pos rfl

theorem aux_eq_lem_4984 (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : aux_sym_8356 γ om (i + 1) = om i := by
  simp [aux_sym_8356]

theorem aux_le_lem_6600 {a b g : ℝ} (hg : 0 ≤ g) (h : a ≤ b + g) : max a 0 ≤ max b 0 + g :=
  max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

theorem aux_le_lem_8425 {x c : ℝ} (hc : 0 ≤ c) : max x 0 - c ≤ max (x - c) 0 := by
  have h1 := le_max_left (x - c) 0
  have h2 := le_max_right (x - c) 0
  have : max x 0 ≤ max (x - c) 0 + c := max_le (by linarith) (by linarith)
  linarith

theorem aux_eq_lem_295 {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : max (γ * x) 0 = γ * max x 0 := by
  rw [mul_max_of_nonneg _ _ hγ, mul_zero]

theorem aux_le_lem_103 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ aux_sym_153 γ e om i := by
  have h1 := le_max_right ((aux_sym_8356 γ om i + om i) / 2 - e) 0
  have h2 := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [aux_sym_153, auxDef_4841, auxDef_2225]
  linarith

theorem aux_lem_27384 {γ e : ℝ} {om : ℕ → ℝ} (h : Antitone om) : Antitone (aux_sym_153 γ e om) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have hp : aux_sym_8356 γ om (i + 1) ≤ aux_sym_8356 γ om i := by
    rw [aux_eq_lem_4984]
    cases i with
    | zero => rw [aux_eq_lem_3682]; linarith [le_max_right γ 0]
    | succ k => rw [aux_eq_lem_4984]; exact h (Nat.le_succ k)
  have h1 : om (i + 1) ≤ om i := h (Nat.le_succ i)
  have h2 : om (i + 1 + 1) ≤ om (i + 1) := h (Nat.le_succ (i + 1))
  have a1 : max ((aux_sym_8356 γ om (i + 1) + om (i + 1)) / 2 - e) 0 ≤ max ((aux_sym_8356 γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om (i + 1) + om (i + 1 + 1)) / 2 - e) 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [aux_sym_153, auxDef_4841, auxDef_2225]
  linarith

theorem aux_le_lem_7179 {γ : ℝ} {om aux_sym_5885 : ℕ → ℝ} (h : ∀ i, om i ≤ aux_sym_5885 i) (i : ℕ) : aux_sym_8356 γ om i ≤ aux_sym_8356 γ aux_sym_5885 i := by
  cases i with
  | zero => rw [aux_eq_lem_3682, aux_eq_lem_3682]; linarith [h 0]
  | succ k => rw [aux_eq_lem_4984, aux_eq_lem_4984]; exact h k

theorem aux_le_lem_109 {γ e : ℝ} {om aux_sym_5885 : ℕ → ℝ} (h : ∀ i, om i ≤ aux_sym_5885 i) (i : ℕ) :
    aux_sym_153 γ e om i ≤ aux_sym_153 γ e aux_sym_5885 i := by
  have hp := aux_le_lem_7179 (γ := γ) h i
  have a1 : max ((aux_sym_8356 γ om i + om i) / 2 - e) 0 ≤ max ((aux_sym_8356 γ aux_sym_5885 i + aux_sym_5885 i) / 2 - e) 0 :=
    max_le_max (by linarith [h i]) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e) 0 ≤ max ((aux_sym_5885 i + aux_sym_5885 (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [aux_sym_153, auxDef_4841, auxDef_2225]
  linarith

theorem aux_le_lem_8265 {γ e e' : ℝ} (he : e ≤ e') (om : ℕ → ℝ) (i : ℕ) : aux_sym_153 γ e' om i ≤ aux_sym_153 γ e om i := by
  have a1 : max ((aux_sym_8356 γ om i + om i) / 2 - e') 0 ≤ max ((aux_sym_8356 γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e') 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [aux_sym_153, auxDef_4841, auxDef_2225]
  linarith

theorem aux_le_lem_4030 {γ e : ℝ} (he : 0 ≤ e) (om : ℕ → ℝ) (i : ℕ) : aux_sym_153 γ 0 om i - e ≤ aux_sym_153 γ e om i := by
  have a1 := aux_le_lem_8425 (x := (aux_sym_8356 γ om i + om i) / 2) he
  have a2 := aux_le_lem_8425 (x := (om i + om (i + 1)) / 2) he
  simp only [aux_sym_153, auxDef_4841, auxDef_2225, sub_zero]
  linarith

theorem aux_le_lem_8494 {γ c : ℝ} (hc : 0 ≤ c) (om : ℕ → ℝ) (i : ℕ) :
    aux_sym_153 γ 0 om i - c ≤ aux_sym_153 γ 0 (fun k => om k - c) i := by
  have hp : aux_sym_8356 γ (fun k => om k - c) i = aux_sym_8356 γ om i - c := by
    cases i with
    | zero => rw [aux_eq_lem_3682, aux_eq_lem_3682]; show om 0 - c + max γ 0 = om 0 + max γ 0 - c; ring
    | succ k => rw [aux_eq_lem_4984, aux_eq_lem_4984]
  have a1 := aux_le_lem_8425 (x := (aux_sym_8356 γ om i + om i) / 2) hc
  have a2 := aux_le_lem_8425 (x := (om i + om (i + 1)) / 2) hc
  rw [show (aux_sym_8356 γ om i + om i) / 2 - c = (aux_sym_8356 γ om i - c + (om i - c)) / 2 by ring] at a1
  rw [show (om i + om (i + 1)) / 2 - c = (om i - c + (om (i + 1) - c)) / 2 by ring] at a2
  simp only [aux_sym_153, auxDef_4841, auxDef_2225, sub_zero, hp]
  linarith

theorem aux_eq_lem_6660 {γ : ℝ} (hγ : 0 ≤ γ) (om : ℕ → ℝ) (i : ℕ) :
    aux_sym_153 γ 0 (fun k => γ * om k) i = γ * aux_sym_153 1 0 om i := by
  have hp : aux_sym_8356 γ (fun k => γ * om k) i = γ * aux_sym_8356 1 om i := by
    cases i with
    | zero =>
      rw [aux_eq_lem_3682, aux_eq_lem_3682, max_eq_left hγ, max_eq_left zero_le_one]
      show γ * om 0 + γ = γ * (om 0 + 1)
      ring
    | succ k => rw [aux_eq_lem_4984, aux_eq_lem_4984]
  simp only [aux_sym_153, auxDef_4841, auxDef_2225, sub_zero, hp]
  rw [show (γ * aux_sym_8356 1 om i + γ * om i) / 2 = γ * ((aux_sym_8356 1 om i + om i) / 2) by ring,
    show (γ * om i + γ * om (i + 1)) / 2 = γ * ((om i + om (i + 1)) / 2) by ring,
    aux_eq_lem_295 hγ, aux_eq_lem_295 hγ]
  ring

theorem aux_le_lem_5804 (γ e : ℝ) (N i : ℕ) : 0 ≤ aux_sym_338 γ e N i := by
  cases N with
  | zero => simp [aux_sym_7464]
  | succ N => rw [aux_eq_lem_479]; exact aux_le_lem_103 _ _ _ _

theorem aux_lem_11652 {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (aux_sym_338 γ e N) := by
  induction N with
  | zero => intro a b _; simp [aux_sym_7464]
  | succ N ih => rw [aux_eq_lem_479]; exact aux_lem_27384 ih

theorem aux_le_lem_9108 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : aux_sym_338 γ e N i ≤ aux_sym_338 γ e N (i + 1) + max γ 0 := by
  have hg : 0 ≤ max γ 0 := le_max_right γ 0
  induction N generalizing i with
  | zero => simp only [aux_sym_7464, Pi.zero_apply, zero_add]; exact hg
  | succ N ih =>
    have hp : aux_sym_8356 γ (aux_sym_338 γ e N) i ≤ aux_sym_8356 γ (aux_sym_338 γ e N) (i + 1) + max γ 0 := by
      rw [aux_eq_lem_4984]
      cases i with
      | zero => rw [aux_eq_lem_3682]
      | succ k => rw [aux_eq_lem_4984]; exact ih k
    have a1 := aux_le_lem_6600 hg (show (aux_sym_8356 γ (aux_sym_338 γ e N) i + aux_sym_338 γ e N i) / 2 - e ≤
      (aux_sym_8356 γ (aux_sym_338 γ e N) (i + 1) + aux_sym_338 γ e N (i + 1)) / 2 - e + max γ 0 by linarith [ih i])
    have a2 := aux_le_lem_6600 hg (show (aux_sym_338 γ e N i + aux_sym_338 γ e N (i + 1)) / 2 - e ≤
      (aux_sym_338 γ e N (i + 1) + aux_sym_338 γ e N (i + 1 + 1)) / 2 - e + max γ 0 by linarith [ih i, ih (i + 1)])
    rw [aux_eq_lem_479]
    simp only [aux_sym_153, auxDef_4841, auxDef_2225]
    linarith

theorem aux_le_lem_10187 {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : aux_sym_338 γ e N i ≤ N / 4 := by
  have h0 : ∀ N : ℕ, aux_sym_338 γ e N 0 ≤ N / 4 := by
    intro N
    induction N with
    | zero => simp [aux_sym_7464]
    | succ N ih =>
      have n0 := aux_le_lem_5804 γ e N 0
      have n1 := aux_le_lem_5804 γ e N 1
      have a1 : aux_sym_338 γ e N 1 ≤ aux_sym_338 γ e N 0 := aux_lem_11652 he N (Nat.zero_le 1)
      have hg : max γ 0 ≤ 1 := max_le hγ zero_le_one
      have hg0 : 0 ≤ max γ 0 := le_max_right γ 0
      have aux_sym_8407 : auxDef_4841 γ e (aux_sym_338 γ e N) 0 ≤ (aux_sym_338 γ e N 0 + max γ 0 + aux_sym_338 γ e N 0) / 2 := by
        unfold auxDef_4841; rw [aux_eq_lem_3682]; exact max_le (by linarith) (by linarith)
      have aux_sym_6691 : auxDef_2225 e (aux_sym_338 γ e N) 0 ≤ (aux_sym_338 γ e N 0 + aux_sym_338 γ e N 1) / 2 := by
        show max ((aux_sym_338 γ e N 0 + aux_sym_338 γ e N 1) / 2 - e) 0 ≤ _
        exact max_le (by linarith) (by linarith)
      have ht : aux_sym_338 γ e (N + 1) 0 = (auxDef_4841 γ e (aux_sym_338 γ e N) 0 + auxDef_2225 e (aux_sym_338 γ e N) 0) / 2 := by
        rw [aux_eq_lem_479]; rfl
      rw [ht]
      push_cast
      linarith
  exact (aux_lem_11652 he N (Nat.zero_le i)).trans (h0 N)

theorem aux_eq_zero_lem_902 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : aux_sym_338 γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [aux_eq_lem_479, ih]
    funext i
    have hg : max γ 0 = 0 := max_eq_right hγ
    have hp : aux_sym_8356 γ (0 : ℕ → ℝ) i = 0 := by
      cases i with
      | zero => rw [aux_eq_lem_3682, hg]; simp
      | succ k => rw [aux_eq_lem_4984]; rfl
    have hx : max (((0 : ℝ) + 0) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    show (max ((aux_sym_8356 γ 0 i + 0) / 2 - e) 0 + max ((0 + 0) / 2 - e) 0) / 2 = 0
    rw [hp, hx]
    norm_num

theorem measurable_lem_155 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => aux_sym_338 (γ μ) e N i := by
  induction N generalizing i with
  | zero => simp only [aux_sym_7464, Pi.zero_apply]; exact measurable_const
  | succ N ih =>
    have hp : Measurable fun μ => aux_sym_8356 (γ μ) (aux_sym_338 (γ μ) e N) i := by
      cases i with
      | zero => simp only [aux_eq_lem_3682]; exact (ih 0).add (hγ.max measurable_const)
      | succ k => simp only [aux_eq_lem_4984]; exact ih k
    have hx : Measurable fun μ => max ((aux_sym_8356 (γ μ) (aux_sym_338 (γ μ) e N) i + aux_sym_338 (γ μ) e N i) / 2 - e) 0 :=
      (((hp.add (ih i)).div_const 2).sub_const e).max measurable_const
    have hy : Measurable fun μ => max ((aux_sym_338 (γ μ) e N i + aux_sym_338 (γ μ) e N (i + 1)) / 2 - e) 0 :=
      ((((ih i).add (ih (i + 1))).div_const 2).sub_const e).max measurable_const
    simp only [aux_eq_lem_479, aux_sym_153, auxDef_4841, auxDef_2225]
    exact (hx.add hy).div_const 2

theorem aux_eq_lem_12237 {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : aux_sym_338 γ 0 N = fun i => γ * aux_sym_338 1 0 N i := by
  induction N with
  | zero => funext i; simp [aux_sym_7464]
  | succ N ih => rw [aux_eq_lem_479, aux_eq_lem_479, ih]; funext i; exact aux_eq_lem_6660 hγ _ i

theorem aux_le_lem_2504 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : aux_sym_338 γ e N i ≤ aux_sym_338 γ 0 N i := by
  induction N generalizing i with
  | zero => simp [aux_sym_7464]
  | succ N ih =>
    rw [aux_eq_lem_479, aux_eq_lem_479]
    exact (aux_le_lem_8265 he _ i).trans (aux_le_lem_109 ih i)

theorem aux_le_lem_9203 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : aux_sym_338 γ 0 N i - e * N ≤ aux_sym_338 γ e N i := by
  induction N generalizing i with
  | zero => simp [aux_sym_7464]
  | succ N ih =>
    have hc : 0 ≤ e * N := mul_nonneg he (Nat.cast_nonneg N)
    have h1 := aux_le_lem_8494 (γ := γ) hc (aux_sym_338 γ 0 N) i
    have h2 := aux_le_lem_109 (γ := γ) (e := 0) (om := fun k => aux_sym_338 γ 0 N k - e * N) (aux_sym_5885 := aux_sym_338 γ e N)
      (fun k => by show aux_sym_338 γ 0 N k - e * N ≤ aux_sym_338 γ e N k; linarith [ih k]) i
    have h3 := aux_le_lem_4030 (γ := γ) he (aux_sym_338 γ e N) i
    rw [aux_eq_lem_479, aux_eq_lem_479]
    push_cast
    linarith

theorem aux_le_lem_3959 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * aux_sym_338 1 0 N i - e * N ≤ aux_sym_338 γ e N i ∧ aux_sym_338 γ e N i ≤ γ * aux_sym_338 1 0 N i := by
  have hs : aux_sym_338 γ 0 N i = γ * aux_sym_338 1 0 N i := by rw [aux_eq_lem_12237 hγ N]
  exact ⟨hs ▸ aux_le_lem_9203 he N i, hs ▸ aux_le_lem_2504 he N i⟩

theorem aux_le_lem_8393 {γ γ' D : ℝ} {om aux_sym_5885 : ℕ → ℝ} (h : ∀ i, |om i - aux_sym_5885 i| ≤ D) (i : ℕ) :
    |aux_sym_8356 γ om i - aux_sym_8356 γ' aux_sym_5885 i| ≤ D + |max γ 0 - max γ' 0| := by
  have hδ := abs_nonneg (max γ 0 - max γ' 0)
  cases i with
  | zero =>
    rw [aux_eq_lem_3682, aux_eq_lem_3682, show om 0 + max γ 0 - (aux_sym_5885 0 + max γ' 0) = (om 0 - aux_sym_5885 0) + (max γ 0 - max γ' 0) by ring]
    exact (abs_add_le _ _).trans (by linarith [h 0])
  | succ k => rw [aux_eq_lem_4984, aux_eq_lem_4984]; linarith [h k]

theorem aux_le_lem_6961 {γ γ' e D : ℝ} {om aux_sym_5885 : ℕ → ℝ} (h : ∀ i, |om i - aux_sym_5885 i| ≤ D) (i : ℕ) :
    |aux_sym_153 γ e om i - aux_sym_153 γ' e aux_sym_5885 i| ≤ D + |max γ 0 - max γ' 0| / 4 := by
  have hp := abs_le.1 (aux_le_lem_8393 (γ := γ) (γ' := γ') h i)
  have h0 := abs_le.1 (h i)
  have h1 := abs_le.1 (h (i + 1))
  have m1 := (abs_max_sub_max_le_abs ((aux_sym_8356 γ om i + om i) / 2 - e) ((aux_sym_8356 γ' aux_sym_5885 i + aux_sym_5885 i) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ :
      |(aux_sym_8356 γ om i + om i) / 2 - e - ((aux_sym_8356 γ' aux_sym_5885 i + aux_sym_5885 i) / 2 - e)| ≤ D + |max γ 0 - max γ' 0| / 2)
  have aux_sym_1112 := (abs_max_sub_max_le_abs ((om i + om (i + 1)) / 2 - e) ((aux_sym_5885 i + aux_sym_5885 (i + 1)) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ : |(om i + om (i + 1)) / 2 - e - ((aux_sym_5885 i + aux_sym_5885 (i + 1)) / 2 - e)| ≤ D)
  have h_step_11073 := abs_le.1 m1
  have h_step_52644 := abs_le.1 aux_sym_1112
  simp only [aux_sym_153, auxDef_4841, auxDef_2225]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem aux_le_lem_1796 {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |aux_sym_338 γ e N i - aux_sym_338 γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  induction N generalizing i with
  | zero => simp [aux_sym_7464]
  | succ N ih =>
    rw [aux_eq_lem_479, aux_eq_lem_479]
    refine (aux_le_lem_6961 ih i).trans (le_of_eq ?_)
    push_cast
    ring

end aux_sym_9833.AuxNs5789.AuxNs1675
