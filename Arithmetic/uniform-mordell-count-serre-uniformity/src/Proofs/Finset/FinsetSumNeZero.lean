module

public import Proofs.Finset.FinsetOptionSumEq2
public import Proofs.Finset.LogFinsetCardLe

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1794
open aux_sym_10314
open Flat (aux_sym_9435)
variable (F : Flat) (a : aux_sym_10314) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem aux_ne_zero_lem_1113 {a : aux_sym_10314} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → a.X v}
    (hz : (aux_sym_5829 a v₀ c n k).T z ≠ 0) : aux_sym_4293 c (z v₀) = k ∧ aux_sym_9569 n a.T z ≠ 0 := ite_ne_right_iff.1 hz

theorem aux_sym_2959 (n : ℕ) (k : M → ℕ) : (aux_sym_5829 a v₀ c n k).AuxNs57 (pow a n) := by
  refine AuxNs57.aux_lem_31278 (a := aux_sym_5829 a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, aux_sym_4293 c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (aux_ne_zero_lem_1113 hz).1

theorem aux_le_lem_7362 (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (aux_sym_5829 a v₀ c n k).T ≠ 0) :
    (aux_sym_5829 a v₀ c n k).aux_sym_9299 F ≤ n * a.aux_sym_9299 F :=
  (AuxNs57.aux_le_lem_319 F (aux_sym_2959 a v₀ c n k) h).trans_eq (aux_eq_lem_11083 F ha n)

theorem aux_eq_lem_8777 (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.auxDef_14259 v₀ g).aux_decl_350 x = a.aux_decl_350 x + g (x v₀) := by
  have : (a.auxDef_14259 v₀ g).aux_decl_350 x = ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.aux_sym_6643 := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), aux_decl_350, add_right_comm]

variable [Fintype M]

theorem sum_eq_lem_63 (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (aux_sym_5829 a v₀ c n k).T ≠ 0) :
    (aux_sym_5829 (a.auxDef_14259 v₀ fun x => g (c x)) v₀ c n k).aux_sym_9299 F = (aux_sym_5829 a v₀ c n k).aux_sym_9299 F + ∑ m, k m * g m := by
  classical
  have h_step_25190 (z : ∀ v, Fin n → a.X v) (hz : (aux_sym_5829 a v₀ c n k).T z ≠ 0) :
      (pow (a.auxDef_14259 v₀ fun x => g (c x)) n).aux_decl_350 z = (pow a n).aux_decl_350 z + ∑ m, k m * g m := by
    refine (sum_eq_lem_452 ..).trans <| (sum_congr rfl fun i _ => aux_eq_lem_8777 a v₀ _ _).trans ?_
    rw [sum_add_distrib, sum_eq_lem_452, sum_eq_lem_473 c (z v₀) g, (aux_ne_zero_lem_1113 hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1 : (aux_sym_5829 (a.auxDef_14259 v₀ fun x => g (c x)) v₀ c n k).AuxNs57 ((aux_sym_5829 a v₀ c n k).up (∑ m, k m * g m)) :=
    AuxNs57.aux_lem_31278 (a := aux_sym_5829 (a.auxDef_14259 v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((h_step_25190 z hz).trans (add_assoc ..)).le
  have h2 : ((aux_sym_5829 a v₀ c n k).up (∑ m, k m * g m)).AuxNs57 (aux_sym_5829 (a.auxDef_14259 v₀ fun x => g (c x)) v₀ c n k) :=
    AuxNs57.aux_lem_31278 (b := aux_sym_5829 (a.auxDef_14259 v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((h_step_25190 z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (AuxNs57.aux_le_lem_319 F h1 h) (AuxNs57.aux_le_lem_319 F h2 h)).trans (add_assoc ..).symm

variable (Y : M → aux_sym_10314)

theorem sum_lem_51 (z : ∀ v, (a.optionDef_2 v₀ c Y).X v) : (a.optionDef_2 v₀ c Y).aux_decl_350 z = a.aux_decl_350 (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).aux_sym_6643 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have : (a.optionDef_2 v₀ c Y).aux_decl_350 z = ∑ v : a.V ⊕ Σ m, (Y m).V, (a.optionDef_2 v₀ c Y).wt v (z v) + a.aux_sym_6643 := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (aux_eq_lem_8777 a v₀ (fun x => (Y (c x)).aux_sym_6643) fun v => z (.inl v))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.optionDef_2 v₀ c Y).X v}

theorem pattern (hz : (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(aux_sym_347 (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ aux_sym_347 (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := aux_ne_zero_lem_1113 hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [aux_lem_6036]
  exact aux_iff_lem_1406 (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p

variable (h : ∀ m, #(aux_sym_347 (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, AuxNs5 (aux_sym_347 (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem aux_lem_1549 : (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k).T z =
    (aux_sym_5829 a v₀ c n k).T (fun v => z (.inl v)) * (aux_decl_151 fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (prod_lem_8 Y h hc)))
  exact (ite_eq_left (funext h)).symm

theorem aux_lem_23863 : (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k).aux_decl_350 z =
    (aux_sym_5829 a v₀ c n k).aux_decl_350 (fun v => z (.inl v)) + (aux_decl_151 fun m => pow (Y m) (k m)).aux_decl_350 ξ := by
  refine (sum_eq_lem_452 (a.optionDef_2 v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => sum_lem_51 a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (sum_eq_lem_452 a n _).symm (sum_lem_134 Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem aux_lem_7073 :
    ((aux_sym_5829 a v₀ c n k).mul (aux_decl_151 fun m => pow (Y m) (k m))).AuxNs57 (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z : ∀ v, Fin n → (a.optionDef_2 v₀ c Y).X v} (hz : (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p : Σ m, (Y m).V} {ξ} (hξ : ∃ P h, AuxNs5 P h (z (.inr p)) ξ) :
      AuxNs5 (aux_sym_347 (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl : P = aux_sym_347 (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.aux_iff_lem_64 i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine AuxNs57.aux_lem_14324 ⟨(a.optionDef_2 v₀ c Y).V, (a.optionDef_2 v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, AuxNs5 P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, AuxNs5 P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx : (fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((aux_lem_1549 _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((aux_lem_23863 _ hc).trans <| Eq.symm <| (aux_eq_lem_16271 ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e : z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.aux_eq_lem_228 h2
  · have h : ∀ m, #(aux_sym_347 (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (aux_ne_zero_lem_1113 (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => aux_exists_lem_566 (h p.1) (x (.inr p))
    let z : ∀ v, Fin n → (a.optionDef_2 v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (aux_lem_1549 (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩

open Classical in
def auxDef_9600 : aux_sym_10314 := a.aux_sym_5038 v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem aux_eq_lem_1758 {x : ∀ v, Fin n → (auxDef_9600 a v₀ c Y).X v}
    (hx : (aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (aux_ne_zero_lem_1113 hx).2 i (mem_univ i))).1 p

variable {a v₀ c Y n k} in
theorem aux_eq_lem_3171 {x : ∀ v, Fin n → (auxDef_9600 a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).T x = (aux_sym_5829 a v₀ c n k).T fun v => x (.inl v) := by
  have h : aux_sym_9569 n (auxDef_9600 a v₀ c Y).T x = aux_sym_9569 n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl

theorem aux_eq_lem_926 (x : ∀ v, Fin n → (auxDef_9600 a v₀ c Y).X v) :
    (aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).aux_decl_350 x = (aux_sym_5829 a v₀ c n k).aux_decl_350 fun v => x (.inl v) := by
  classical
  exact (sum_eq_lem_452 _ n x).trans ((sum_congr rfl fun i _ => aux_eq_lem_10015 ..).trans (sum_eq_lem_452 a n _).symm)

theorem aux_lem_16269 : (aux_sym_5829 (a.optionDef_2 v₀ c Y) (.inl v₀) c n k).AuxNs57
    ((aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).mul (aux_decl_151 fun m => pow (Y m) (k m))) := by
  have key {z : ∀ v, Fin n → (a.optionDef_2 v₀ c Y).X v} {x : ∀ v, Fin n → (auxDef_9600 a v₀ c Y).X v}
      (hx : (aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e : x (.inl v₀) = z (.inl v₀))
      {p : Σ m, (Y m).V} {ξ : Fin (k p.1) → (Y p.1).X p.2} (hξ : ∃ h, AuxNs5 (aux_sym_347 (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, AuxNs5 (aux_sym_347 (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [aux_eq_lem_1758 hx, e] at hξ
  refine AuxNs57.aux_lem_14324 ⟨(a.optionDef_2 v₀ c Y).V, (a.optionDef_2 v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, AuxNs5 (aux_sym_347 (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, AuxNs5 (aux_sym_347 (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, AuxNs5 (aux_sym_347 μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e : (fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h : ∀ m, #(aux_sym_347 (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (aux_sym_4293 c) (hA (.inl v₀))).symm.trans (aux_ne_zero_lem_1113 h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(aux_lem_1549 h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (aux_eq_lem_3171 (aux_eq_lem_1758 h0)).trans (congrArg _ e),
      ((aux_lem_23863 h hc).trans <| Eq.symm <| (aux_eq_lem_16271 ..).trans <| congrArg (· + _) <|
        (aux_eq_lem_926 ..).trans (congrArg _ e)).le⟩
  · have e (v : a.V) : x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (aux_eq_lem_1758 (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (aux_eq_lem_1758 (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.aux_eq_lem_79
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p : Σ m, (Y m).V => aux_exists_lem_254 (h p.1) (hp p)
    let x : ∀ v, Fin n → (auxDef_9600 a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((aux_lem_1549 h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (aux_eq_lem_3171 (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem aux_ne_zero_lem_359 : (aux_decl_151 fun m => pow (Y m) (k m)).T ≠ 0 := aux_ne_zero_lem_19 fun m => aux_sym_9249 (hY m) _

theorem sum_eq_lem_364 : (aux_decl_151 fun m => pow (Y m) (k m)).aux_sym_9299 F = ∑ m, k m * (Y m).aux_sym_9299 F :=
  (sum_eq_lem_536 F _ fun m => aux_sym_9249 (hY m) _).trans (sum_congr rfl fun m _ => aux_eq_lem_11083 F (hY m) _)

include ha

theorem aux_ne_zero_lem_1129 : (a.optionDef_2 v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    _root_.mul_ne_zero hx ?_⟩
  exact (aux_eq_lem_14139 (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)

theorem aux_le_lem_630 : (a.auxDef_14259 v₀ fun x => (Y (c x)).aux_sym_9299 F).aux_sym_9299 F ≤ (a.optionDef_2 v₀ c Y).aux_sym_9299 F := by
  refine aux_le_lem_9806 F (a := a.auxDef_14259 v₀ fun x => (Y (c x)).aux_sym_9299 F) ha v₀ c fun n k h => ?_
  have h0 := aux_ne_zero_lem_26 (a := aux_sym_5829 a v₀ c n k) h (aux_ne_zero_lem_359 k hY)
  have hs := aux_lem_7073 a v₀ c Y n k
  have h1 := (AuxNs57.aux_le_lem_319 F hs h0).trans (aux_le_lem_7362 F _ _ _ (aux_ne_zero_lem_1129 v₀ c ha hY) (AuxNs57.aux_sym_356 hs h0))
  rw [aux_eq_lem_8492 F (a := aux_sym_5829 a v₀ c n k) h (aux_ne_zero_lem_359 k hY), sum_eq_lem_364 F k hY] at h1
  exact (sum_eq_lem_63 F a v₀ c (fun m => (Y m).aux_sym_9299 F) h).trans_le h1

theorem aux_le_lem_2102 :
    (a.optionDef_2 v₀ c Y).aux_sym_9299 F ≤ ((auxDef_9600 a v₀ c Y).auxDef_14259 (.inl v₀) fun x => (Y (c x)).aux_sym_9299 F).aux_sym_9299 F := by
  have hB : (auxDef_9600 a v₀ c Y).T ≠ 0 := by
    classical
    exact AuxNs57.aux_sym_356 (aux_lem_18141 ..) ha
  refine aux_le_lem_9806 F (aux_ne_zero_lem_1129 v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := aux_lem_16269 a v₀ c Y n k
  have h0 : (aux_sym_5829 (auxDef_9600 a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    AuxNs57.aux_sym_356 hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := AuxNs57.aux_le_lem_319 F hs h
  rw [aux_eq_lem_8492 F h0 (aux_ne_zero_lem_359 k hY), sum_eq_lem_364 F k hY] at h1
  exact (h1.trans_eq (sum_eq_lem_63 F _ _ _ (fun m => (Y m).aux_sym_9299 F) h0).symm).trans
    (aux_le_lem_7362 F ((auxDef_9600 a v₀ c Y).auxDef_14259 (.inl v₀) fun x => (Y (c x)).aux_sym_9299 F) (.inl v₀) c hB h0)

omit ha hY in
theorem aux_lem_25189 {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → AuxNs119) (g : a.X v₀ → ℝ) :
    ((a.aux_sym_5038 v₀ c q).auxDef_14259 (.inl v₀) g).AuxNs57 ((a.auxDef_14259 v₀ g).aux_sym_5038 v₀ c q) :=
  AuxNs57.aux_lem_31278 (a := (a.aux_sym_5038 v₀ c q).auxDef_14259 (.inl v₀) g) (b := (a.auxDef_14259 v₀ g).aux_sym_5038 v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((aux_eq_lem_8777 ..).trans <| Eq.symm <| (aux_eq_lem_10015 (a.auxDef_14259 v₀ g) v₀ c q z).trans <| (aux_eq_lem_8777 ..).trans <|
      congrArg (· + _) (aux_eq_lem_10015 a v₀ c q z).symm).le

end aux_sym_4249.AuxNs65.AuxNs1794
