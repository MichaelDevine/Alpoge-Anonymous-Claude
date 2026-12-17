module

public import Proofs.Finset.FinsetOptionSumEq5
public import Proofs.Finset.LogFinsetCardLe16

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1794
open aux_sym_10314
open Flat (aux_sym_9435)
variable (F : Flat) (a : aux_sym_10314) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem aux_ne_zero_lem_1113 {a : aux_sym_10314} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ}
    {z : ∀ v, Fin n → a.X v} (hz : (aux_sym_5829 a v₀ c n k).T z ≠ 0) : aux_sym_4293 c (z v₀) = k ∧ aux_sym_9569 n a.T z ≠ 0 :=
        by
  dsimp only [aux_sym_5829] at hz
  split_ifs at hz with h
  exacts [⟨h, hz⟩, absurd rfl hz]

theorem aux_le_lem_7362 (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (aux_sym_5829 a v₀ c n k).T ≠ 0) :
    (aux_sym_5829 a v₀ c n k).aux_sym_9299 F ≤ n * a.aux_sym_9299 F :=
  (AuxNs57.aux_le_lem_319 F (AuxNs57.aux_lem_31278 (a := aux_sym_5829 a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, aux_sym_4293 c (h ▸ x) = k) (fun _ x => x) (fun _ hz => ite_eq_left (hz v₀
        rfl))
    (fun _ hz v aux_sym_6589 => by subst v; exact (aux_ne_zero_lem_1113 hz).1) fun _ _ => le_rfl) h).trans (aux_eq_lem_11083 F
        ha n).le

theorem aux_eq_lem_8777 (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.auxDef_14259 v₀ g).aux_decl_350 x = a.aux_decl_350 x + g (x v₀) :=
    by
  show ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.aux_sym_6643 = ∑ v, a.wt v (x v) +
      a.aux_sym_6643 + _
  rw [sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _)]
  ring

variable [Fintype M]

theorem sum_eq_lem_63 (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (aux_sym_5829 a v₀ c n k).T ≠ 0) :
    (aux_sym_5829 (a.auxDef_14259 v₀ fun x => g (c x)) v₀ c n k).aux_sym_9299 F = (aux_sym_5829 a v₀ c n k).aux_sym_9299 F + ∑ m, k m * g m := by
  have e (z : ∀ v, Fin n → a.X v) (hz : (aux_sym_5829 a v₀ c n k).T z ≠ 0) :
      (aux_sym_5829 (a.auxDef_14259 v₀ fun x => g (c x)) v₀ c n k).aux_decl_350 z = ((aux_sym_5829 a v₀ c n k).up (∑ m, k m * g
          m)).aux_decl_350 z := by
    rw [show ((aux_sym_5829 a v₀ c n k).up _).aux_decl_350 z = (pow a n).aux_decl_350 z + _ from (add_assoc _ _ _).symm]
    change (pow (a.auxDef_14259 v₀ fun x => g (c x)) n).aux_decl_350 z = _
    rw [sum_eq_lem_452]
    refine (sum_eq_lem_452 (a.auxDef_14259 v₀ fun x => g (c x)) n z).trans ?_
    refine (sum_congr rfl fun i _ => aux_eq_lem_8777 a v₀ (fun x => g (c x)) fun v => z v i).trans ?_
    rw [sum_add_distrib, sum_eq_lem_473 c (z v₀) g, (aux_ne_zero_lem_1113 hz).1]
    simp only [mul_comm]
  have s₁ : (aux_sym_5829 (a.auxDef_14259 v₀ fun x => g (c x)) v₀ c n k).AuxNs57 ((aux_sym_5829 a v₀ c n k).up (∑ m, k m * g
      m)) :=
    AuxNs57.aux_lem_31278 id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).le
  have s₂ : ((aux_sym_5829 a v₀ c n k).up (∑ m, k m * g m)).AuxNs57 (aux_sym_5829 (a.auxDef_14259 v₀ fun x => g (c x)) v₀ c n
      k) :=
    AuxNs57.aux_lem_31278 id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
        ⟨⟩)
      fun z hz => (e z hz).ge
  exact le_antisymm ((AuxNs57.aux_le_lem_319 F s₁ h).trans_eq (add_assoc _ _ _).symm)
    ((add_assoc _ _ _).trans_le (AuxNs57.aux_le_lem_319 F s₂ h))

variable (Y : M → aux_sym_10314)

theorem sum_lem_51 (z : ∀ v, (a.optionDef_2 v₀ c Y).X v) : (a.optionDef_2 v₀ c Y).aux_decl_350 z =
    a.aux_decl_350 (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).aux_sym_6643 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have e := aux_eq_lem_8777 a v₀ (fun x => (Y (c x)).aux_sym_6643) fun v => z (.inl v)
  refine (congrArg (· + a.aux_sym_6643) (Fintype.sum_sum_type fun v => (a.optionDef_2 v₀ c Y).wt v (z v))).trans ?_
  exact (add_right_comm _ _ _).trans ((congrArg (· + _) e).trans (add_assoc _ _ _))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.optionDef_2 v₀ c Y).X v}

theorem pattern (hz : (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(aux_sym_347 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ aux_sym_347 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := aux_ne_zero_lem_1113 hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  exact (aux_iff_lem_1406 (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ _)))
      p).trans
    (aux_lem_6036 (ω := fun i => c (z (.inl v₀) i))).symm

private theorem of_finset_option_lem {A n k} {P P' : Finset (Fin n)} {h : #P = k} {h' : #P' = k} {η : _ →
    Option A}
    {ξ} (e : P = P') (hc : AuxNs5 P h η ξ) : AuxNs5 P' h' η ξ := by
  subst e; exact hc

private theorem aux_lem_30961 (hz : (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) {ω : Fin n → M}
    (hω : ∀ i, c (z (.inl v₀) i) = ω i) {p P} {hP : #P = k p.1} {ξ}
    (hc : AuxNs5 P hP (z (.inr p)) ξ) : P = aux_sym_347 ω p.1 := by
  ext i
  exact (hc.aux_iff_lem_64 i).symm.trans (((pattern hz).2 p i).trans (by simp only [aux_lem_6036, hω]))

variable (h : ∀ m, #(aux_sym_347 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, AuxNs5 (aux_sym_347 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem aux_lem_1549 : (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k).T z =
    (aux_sym_5829 a v₀ c n k).T (fun v => z (.inl v)) * (aux_decl_151 fun m => pow (Y m) (k m)).T ξ := by
  have hk : aux_sym_4293 c (z (.inl v₀)) = k := funext h
  simp only [aux_sym_9569, ite_eq_left hk, aux_sym_10314.optionDef_2, prod_mul_distrib]
  congr 1
  exact prod_lem_8 Y h hc

theorem aux_lem_23863 : (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k).aux_decl_350 z =
    (aux_sym_5829 a v₀ c n k).aux_decl_350 (fun v => z (.inl v)) + (aux_decl_151 fun m => pow (Y m) (k m)).aux_decl_350 ξ := by
  refine (sum_eq_lem_452 (a.optionDef_2 v₀ c Y) n z).trans ((sum_congr rfl fun i _ => sum_lem_51 a v₀ c Y
      _).trans ?_)
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (sum_eq_lem_452 a n _).symm (sum_lem_134 Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem aux_lem_7073 :
    ((aux_sym_5829 a v₀ c n k).mul (aux_decl_151 fun m => pow (Y m) (k m))).AuxNs57 (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n
        k) := by
  refine AuxNs57.aux_lem_14324 ⟨(a.optionDef_2 v₀ c Y).V, (a.optionDef_2 v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl v)
      | .inr p => ∃ P h, AuxNs5 P h (x' (.inr p)) (x (.inr p)),
    by rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only <;> rw [h _ rfl, h' _ rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have hc p : AuxNs5 (aux_sym_347 (fun i => c (x' (.inl v₀) i)) p.1) ((pattern hx').1 p.1) (x' (.inr p)) (x
        (.inr p)) := by
      obtain ⟨P, hP, hc⟩ := hA (.inr p)
      exact of_finset_option_lem (aux_lem_30961 hx' (fun _ => rfl) hc) hc
    have e : (fun v => x' (.inl v)) = fun v => x (.inl v) := funext fun v => (hA (.inl v)).symm
    rw [aux_lem_1549 _ hc, aux_lem_23863 _ hc, e, aux_eq_lem_16271]
    exact ⟨rfl, le_rfl⟩
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl v) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl v) := fun v => hA₂ (.inl v)
    funext v
    rcases v with v | p
    · rw [← e₁, ← e₂]
    · obtain ⟨P₁, hP₁, hc₁⟩ := hA₁ (.inr p)
      obtain ⟨P₂, hP₂, hc₂⟩ := hA₂ (.inr p)
      obtain rfl := aux_lem_30961 (ω := fun i => c (x (.inl v₀) i)) h₁ (fun i => by rw [e₁]) hc₁
      obtain rfl := aux_lem_30961 (ω := fun i => c (x (.inl v₀) i)) h₂ (fun i => by rw [e₂]) hc₂
      exact hc₁.aux_eq_lem_228 hc₂
  · intro x hx
    have hk : ∀ m, #(aux_sym_347 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (aux_ne_zero_lem_1113 (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => aux_exists_lem_566 (hk p.1) (x (.inr p))
    let x' : ∀ v, Fin n → (a.optionDef_2 v₀ c Y).X v := fun s => match s with
      | .inl v => x (.inl v)
      | .inr p => η p
    refine ⟨x', ?_, fun s => ?_⟩
    · rw [aux_lem_1549 (z := x') hk hη]; exact hx
    · rcases s with v | p
      exacts [rfl, ⟨_, _, hη p⟩]

open Classical in
def auxDef_9600 : aux_sym_10314 := a.aux_sym_5038 v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem aux_eq_lem_1758 {x : ∀ v, Fin n → (auxDef_9600 a v₀ c Y).X v}
    (hx : (aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  funext i
  by_contra aux_sym_8036
  exact prod_ne_zero_iff.1 (aux_ne_zero_lem_1113 hx).2 i (mem_univ _) (ite_eq_right fun h' => aux_sym_8036 (h' p))

variable {a v₀ c Y n k} in
theorem aux_eq_lem_3171 {x : ∀ v, Fin n → (auxDef_9600 a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).T x = (aux_sym_5829 a v₀ c n k).T fun v => x (.inl v) := by
  dsimp only [aux_sym_5829]
  congr 1
  exact prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i

open Classical in
theorem aux_eq_lem_926 (x : ∀ v, Fin n → (auxDef_9600 a v₀ c Y).X v) :
    (aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).aux_decl_350 x = (aux_sym_5829 a v₀ c n k).aux_decl_350 fun v => x (.inl v) :=
  (sum_eq_lem_452 (auxDef_9600 a v₀ c Y) n x).trans ((sum_congr rfl fun _ _ => aux_eq_lem_10015 a v₀ c _ _).trans
    (sum_eq_lem_452 a n _).symm)

theorem aux_lem_16269 : (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k).AuxNs57
    ((aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).mul (aux_decl_151 fun m => pow (Y m) (k m))) := by
  refine AuxNs57.aux_lem_14324 ⟨(a.optionDef_2 v₀ c Y).V, (a.optionDef_2 v₀ c Y).y, id, Sum.elim id Sum.inr, fun _ =>
      rfl,
    by rintro ((v | p) | p) <;> rfl,
    fun s x x' => match s with
      | .inl v => x (.inl v) = x' (.inl (.inl v))
      | .inr p => ∃ h, AuxNs5 (aux_sym_347 (x' (.inl (.inr p))) p.1) h (x (.inr p)) (x' (.inr p)),
    by
      rintro (v | p) x₁ x₂ x₁' x₂' h h' <;> dsimp only
      · rw [h _ rfl, h' (.inl (.inl v)) rfl]
      · rw [h _ rfl, h' (.inl (.inr p)) rfl, h' (.inr p) rfl]⟩ ?_ ?_ ?_
  · intro x x' hx' hA
    have e : ∀ v, x (.inl v) = x' (.inl (.inl v)) := fun v => hA (.inl v)
    have hs := aux_eq_lem_1758 (left_ne_zero_of_mul hx')
    have hk : ∀ m, #(aux_sym_347 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun ((e v₀).symm ▸ (aux_ne_zero_lem_1113 (left_ne_zero_of_mul hx')).1)
    have hc p : AuxNs5 (aux_sym_347 (fun i => c (x (.inl v₀) i)) p.1) (hk p.1) (x (.inr p)) (x' (.inr p)) :=
        by
      obtain ⟨h, hc⟩ := hA (.inr p)
      refine of_finset_option_lem ?_ hc
      rw [hs p, ← e]
      rfl
    have e' := funext e
    refine ⟨?_, ?_⟩
    · rw [aux_lem_1549 hk hc, e']
      exact congrArg (· * _) (aux_eq_lem_3171 (x := fun v => x' (.inl v)) hs).symm
    · rw [aux_lem_23863 hk hc, aux_eq_lem_16271, e']
      exact (congrArg (· + _) (aux_eq_lem_926 a v₀ c Y n k fun v => x' (.inl v)).symm).le
  · intro x x₁ x₂ h₁ h₂ hA₁ hA₂
    have e₁ : ∀ v, x (.inl v) = x₁ (.inl (.inl v)) := fun v => hA₁ (.inl v)
    have e₂ : ∀ v, x (.inl v) = x₂ (.inl (.inl v)) := fun v => hA₂ (.inl v)
    have s₁ := aux_eq_lem_1758 (left_ne_zero_of_mul h₁)
    have s₂ := aux_eq_lem_1758 (left_ne_zero_of_mul h₂)
    funext v
    rcases v with (v | p) | p
    · rw [← e₁, ← e₂]
    · rw [s₁, s₂, ← e₁, ← e₂]
    · obtain ⟨h₁', hc₁⟩ := hA₁ (.inr p)
      obtain ⟨h₂', hc₂⟩ := hA₂ (.inr p)
      have aux_sym_2418 : aux_sym_347 (x₁ (.inl (.inr p))) p.1 = aux_sym_347 (x₂ (.inl (.inr p))) p.1 := by
        rw [s₁ p, s₂ p, ← e₁, ← e₂]
      exact (of_finset_option_lem aux_sym_2418 hc₁).aux_eq_lem_79 hc₂
  · intro x hx
    obtain ⟨hk, hpat⟩ := pattern hx
    choose ξ hξ using fun p : Σ m, (Y m).V => aux_exists_lem_254 (hk p.1) (hpat p)
    let x' : ∀ v, ((aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).mul (aux_decl_151 fun m => pow (Y m) (k m))).X v
        :=
      fun s => match s with
        | .inl (.inl v) => x (.inl v)
        | .inl (.inr _) => fun i => c (x (.inl v₀) i)
        | .inr p => ξ p
    refine ⟨x', ?_, fun s => ?_⟩
    · have := aux_lem_1549 hk hξ ▸ hx
      exact (congrArg (· * _) (aux_eq_lem_3171 (x := fun v => x' (.inl v)) fun _ => rfl)).trans_ne this
    · rcases s with v | p
      exacts [rfl, ⟨hk p.1, hξ p⟩]

private theorem aux_ne_zero_lem_488 {b : aux_sym_10314} (hb : b.T ≠ 0) (m : ℕ) : (pow b m).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨fun v _ => x v, by simp only [aux_sym_9569, prod_const]; exact pow_ne_zero _ hx⟩

private theorem aux_ne_zero_lem_423 {b b' : aux_sym_10314} (h : (b.mul b').T ≠ 0) : b.T ≠ 0 := fun h0 =>
  h (funext fun x => show b.T _ * _ = 0 by rw [h0]; exact zero_mul _)

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem aux_ne_zero_lem_359 : (aux_decl_151 fun m => pow (Y m) (k m)).T ≠ 0 :=
  aux_ne_zero_lem_19 fun m => aux_ne_zero_lem_488 (hY m) _

theorem sum_eq_lem_364 : (aux_decl_151 fun m => pow (Y m) (k m)).aux_sym_9299 F = ∑ m, k m * (Y m).aux_sym_9299 F :=
  (sum_eq_lem_536 F _ fun m => aux_ne_zero_lem_488 (hY m) _).trans (sum_congr rfl fun m _ => aux_eq_lem_11083 F (hY m) _)

include ha

theorem aux_ne_zero_lem_1129 : (a.optionDef_2 v₀ c Y).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose y hy using fun m => Function.ne_iff.1 (hY m)
  classical
  refine Function.ne_iff.2 ⟨fun s => match s with
    | .inl v => x v
    | .inr p => if p.1 = c (x v₀) then some (y p.1 p.2) else none, ?_⟩
  exact (congrArg (a.T x * ·) (aux_eq_lem_14139 (x := y _) (fun j l hj => ite_eq_right hj)
    fun l => ite_eq_left rfl)).trans_ne (_root_.mul_ne_zero hx (hy _))

theorem aux_le_lem_630 : (a.auxDef_14259 v₀ fun x => (Y (c x)).aux_sym_9299 F).aux_sym_9299 F ≤ (a.optionDef_2 v₀ c Y).aux_sym_9299 F := by
  refine aux_le_lem_9806 F (a := a.auxDef_14259 v₀ fun x => (Y (c x)).aux_sym_9299 F) ha v₀ c fun n k h => ?_
  replace h : (aux_sym_5829 a v₀ c n k).T ≠ 0 := h
  have hm := AuxNs1794.aux_ne_zero_lem_26 h (aux_ne_zero_lem_359 k hY)
  have hs := aux_lem_7073 a v₀ c Y n k
  refine (sum_eq_lem_63 F a v₀ c (fun m => (Y m).aux_sym_9299 F) h).trans_le ?_
  rw [← sum_eq_lem_364 F k hY, ← aux_eq_lem_8492 F h (aux_ne_zero_lem_359 k hY)]
  exact (AuxNs57.aux_le_lem_319 F hs hm).trans
    (aux_le_lem_7362 F (a.optionDef_2 v₀ c Y) (.inl v₀) c (aux_ne_zero_lem_1129 v₀ c ha hY) (AuxNs57.aux_sym_356 hs hm))

theorem aux_le_lem_2102 :
    (a.optionDef_2 v₀ c Y).aux_sym_9299 F ≤ ((auxDef_9600 a v₀ c Y).auxDef_14259 (.inl v₀) fun x => (Y (c x)).aux_sym_9299 F).aux_sym_9299 F := by
  refine aux_le_lem_9806 F (aux_ne_zero_lem_1129 v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := aux_lem_16269 a v₀ c Y n k
  have hl := aux_ne_zero_lem_423 (AuxNs57.aux_sym_356 hs h)
  refine (AuxNs57.aux_le_lem_319 F hs h).trans ?_
  rw [aux_eq_lem_8492 F hl (aux_ne_zero_lem_359 k hY), sum_eq_lem_364 F k hY, ← sum_eq_lem_63 F (auxDef_9600 a v₀ c Y)
      (.inl v₀) c (fun m => (Y m).aux_sym_9299 F) hl]
  have ht : (auxDef_9600 a v₀ c Y).T ≠ 0 := by classical exact AuxNs57.aux_sym_356 (aux_lem_18141 a v₀ c _) ha
  exact aux_le_lem_7362 F ((auxDef_9600 a v₀ c Y).auxDef_14259 (.inl v₀) fun x => (Y (c x)).aux_sym_9299 F) (.inl v₀) c ht hl

omit ha hY in
theorem aux_lem_25189 {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → AuxNs119) (g : a.X v₀ → ℝ) :
    ((a.aux_sym_5038 v₀ c q).auxDef_14259 (.inl v₀) g).AuxNs57 ((a.auxDef_14259 v₀ g).aux_sym_5038 v₀ c q) :=
  AuxNs57.aux_lem_31278 id (fun _ => rfl) (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ =>
      trivial)
    fun z _ => ((aux_eq_lem_8777 (a.aux_sym_5038 v₀ c q) (.inl v₀) g z).trans ((congrArg (· + _) (aux_eq_lem_10015 a v₀ c
        q z)).trans
      ((aux_eq_lem_8777 a v₀ g _).symm.trans (aux_eq_lem_10015 (a.auxDef_14259 v₀ g) v₀ c q z).symm))).le

end aux_sym_4249.AuxNs65.AuxNs1794
