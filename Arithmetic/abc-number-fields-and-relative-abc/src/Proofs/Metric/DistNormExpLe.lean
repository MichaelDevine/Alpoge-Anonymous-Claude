module

public import Proofs.Finset.ExpFinsetSumEq

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q] [DecidableEq Q]
  [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem aux_sym_10314.exp_log_le_of_dist_lem (a : aux_sym_10314) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → AuxNs119) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.aux_sym_5038 v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · rw [aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun z => hM.elim (c (z (Sum.inl v₀))))]
    exact mul_nonneg (aux_sym_10314.aux_le_lem_863 F G a) (Real.exp_pos _).le
  have h := aux_sym_10314.exp_log_le_of_finset_lem_3 F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => m₀) v₀ c)
    (fun x _ u hu v aux_sym_6589 => by rw [mem_singleton.1 hu, mem_singleton.1 aux_sym_6589]) (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  have h₁ : aux_sym_9435 (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) ≤ Real.pi * R := by
    refine (le_of_dist_lem _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [aux_eq_zero_lem_1873, zero_add])
    rintro (⟨v, aux_sym_6589⟩ | p)
    · simpa [mem_singleton.1 aux_sym_6589] using hR
    · exact hq p
  have h₂ := aux_sym_7701 fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := aux_sym_10314.aux_le_lem_863 F G a
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

def aux_sym_340.aux_sym_5829 (e : aux_sym_340 A) (π : C → A) (c : C → M) (q : Q → AuxNs119) : aux_sym_340 C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  h_step_24426 := Sum.rec e.h_step_24426 fun _ => inferInstance
  T γ z := aux_sym_4076 (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  aux_sym_6643 := e.aux_sym_6643

omit [Fintype A] [Fintype C] in
theorem aux_sym_340.aux_eq_lem_13000 (e : aux_sym_340 A) (π : C → A) (c : C → M) (q : Q → AuxNs119) (z) :
    (e.aux_sym_5829 π c q).aux_decl_350 z = e.aux_decl_350 fun l => z (.inl l) := by
  refine congrArg (· + e.aux_sym_6643) ((Fintype.sum_sum_type fun l => (e.aux_sym_5829 π c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

theorem aux_sym_10314.aux_eq_lem_10015 (a : aux_sym_10314) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → AuxNs119) (z) :
    (a.aux_sym_5038 v₀ c q).aux_decl_350 z = a.aux_decl_350 fun v => z (.inl v) := by
  refine congrArg (· + a.aux_sym_6643) ((Fintype.sum_sum_type fun l => (a.aux_sym_5038 v₀ c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

omit [Fintype A] in
private theorem aux_lem_29743 (s : ℝ) (t : aux_sym_340 B) (e : aux_sym_340 A) (π : C → A) (c : C → M) (q : Q → AuxNs119) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) : (aux_sym_307 s t (e.aux_sym_5829 π c q) k).aux_sym_7606
      ((aux_sym_307 s t (e.aux_sym_5829 π c fun _ : Unit => 0) k).aux_sym_5038 (M := M) (.inr (.inr ())) (fun x => x) q) := by
  refine aux_sym_10314.aux_sym_7606.of_prod_lem (Sum.elim (Sum.map id (Sum.map id fun _ => q₀)) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
    (fun | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id)
    (fun z => ?_) fun z _ => ?_
  · rintro ((l | l | l) | p)
    exacts [rfl, rfl, h₀.symm, rfl]
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((aux_eq_lem_3408 _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
      (sum_congr rfl fun γ _ => (mul_left_comm ..).trans (congrArg _ ((mul_assoc ..).symm.trans ?_))))))
    refine congrArg (· * _) ((aux_eq_lem_3210 _ _).symm.trans (congrArg aux_sym_4076 (propext ?_)))
    exact ⟨fun h p => (h.1 p).trans (h.2 ()), fun h => ⟨fun p => (h p).trans (h q₀).symm, fun _ => h q₀⟩⟩
  · refine ((aux_eq_lem_432 ..).trans (Eq.symm ((aux_sym_10314.aux_eq_lem_10015 ..).trans ((aux_eq_lem_432 ..).trans ?_)))).le
    exact congrArg₂ (· + ·) rfl ((aux_sym_340.aux_eq_lem_13000 ..).trans (aux_sym_340.aux_eq_lem_13000 e π c q fun l => z (.inr l)).symm)

omit [Fintype A] in
theorem exp_log_le_of_norm_lem_6 (s : ℝ) (t : aux_sym_340 B) (e : aux_sym_340 A) (π : C → A) (c : C → M) (q : Q → AuxNs119) {q₀ : Q} (h₀ : q q₀ = 0)
    (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) : (aux_sym_307 s t (e.aux_sym_5829 π c q) k).ex F G ≤
      (aux_sym_307 s t (e.aux_sym_5829 π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((aux_lem_29743 s t e π c q h₀ k).aux_lem_7908 F hG).trans
    (aux_sym_10314.exp_log_le_of_dist_lem F (M := M) (aux_sym_307 s t (e.aux_sym_5829 π c fun _ : Unit => 0) k) (.inr (.inr ())) (fun x => x) q hR
      (fun p => (dist_zero_right _).trans_le (hq p)) hG)

omit [Fintype A] in
open Classical in
theorem aux_sym_340.aux_lem_17917 (a : ι → aux_sym_340 A) (f : P → ι) :
    (aux_sym_7739 fun p => a (f p)).Loc ((aux_sym_7739 a).aux_sym_5829 (Prod.map f id) Prod.fst (aux_sym_7739 a).d) := by
  let n (p : P) (y : ∀ l, (a (f p)).X l) : ∀ l, ((aux_sym_7739 a).aux_sym_5829 (Prod.map f id) Prod.fst (aux_sym_7739 a).d).X l :=
    Sum.rec (aux_sym_240 a (f p) y) fun _ => p
  let φ (x : ∀ l, ((aux_sym_7739 a).aux_sym_5829 (Prod.map f id) Prod.fst (aux_sym_7739 a).d).X l) : ∀ o, (aux_sym_7739 fun p => a (f p)).X o :=
    Option.rec (x (.inr none)) fun q =>
      if x (.inr (some ⟨f q.1, q.2⟩)) = q.1 then x (.inl (some ⟨f q.1, q.2⟩)) else none
  have hφ (p y) : φ (n p y) = aux_sym_240 (fun p => a (f p)) p y := (aux_iff_lem_908 _).2
    ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (aux_sym_8029 y l)⟩
  refine Loc.aux_lem_191 (fun ω => n ω.1) (fun ω => (a (f ω.1)).T ω.2) (fun ω x => ?_)
    (aux_mem_lem_2255 (aux_sym_7739 fun p => a (f p)).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, sum_eq_lem_139]) fun ω x y _ h => ?_
  · refine (congrArg _ (sum_eq_lem_139 ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((aux_eq_lem_3210 _ _).symm.trans (congrArg aux_sym_4076 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | q
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (p : P) (c : Option _) => if p = q.1 then c else none)
          (h' (.inr (some ⟨f q.1, q.2⟩)) rfl) (h' (.inl (some ⟨f q.1, q.2⟩)) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (aux_iff_lem_373.1 h).trans (hφ _ _)
    exact ((aux_eq_lem_4136 (a := fun p => a (f p)) y).trans ((aux_eq_lem_13000 ..).trans (aux_eq_lem_4136 y)).symm).le

omit [Fintype B] in
theorem aux_sym_340.aux_lem_1328 (a : ι → aux_sym_340 A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((aux_sym_7739 a).aux_sym_5829 (Prod.map f id) Prod.fst fun _ : Unit => 0).aux_sym_378 fun β α => c α.1 * k β (Prod.map f id α)).Loc
      ((aux_sym_7739 a).aux_sym_378 k) := by
  refine Loc.aux_lem_25595 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * aux_sym_4076 (x (.inl none) = f (x (.inr ()))))
    (AuxNs3781.aux_sym_208 (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, h (.inl none) rfl]) (fun β x => ?_)
    fun _ x _ => (aux_eq_lem_13000 (aux_sym_7739 a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  refine Eq.trans ?_ (congrArg _ (sum_eq_lem_383 a (k β) _).symm)
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single (α := P) (x (.inr ())) fun p hp => ?_).trans ?_)
  · exact sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left (aux_eq_zero_lem_1474 fun h => hp (h ()).symm) _)
  refine (sum_congr rfl fun ω _ => ?_).trans (mul_sum ..).symm
  refine (congrArg _ ((congrArg (· * _) (aux_eq_lem_13159 fun _ => rfl)).trans (one_mul _))).trans ?_
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [aux_eq_lem_13159 h, mul_one, mul_assoc, h]
    rfl
  · rw [aux_eq_zero_lem_1474 h, mul_zero, zero_mul]
    exact mul_eq_zero_of_right _ (aux_eq_zero_lem_1158 h)

theorem exp_log_le_of_norm_lem_3 (s : ℝ) (t : aux_sym_340 B) (a : ι → aux_sym_340 A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (aux_sym_307 s t (aux_sym_340.aux_sym_7739 fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  refine ((aux_lem_33094 (aux_sym_340.Loc.aux_sym_169 t) (aux_sym_340.aux_lem_17917 a f) _).aux_sym_4418.aux_lem_7908 F hG).trans
    ((exp_log_le_of_norm_lem_6 F s t _ _ _ (aux_sym_340.aux_sym_7739 a).d (q₀ := none) rfl _ hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((aux_lem_7561 t (aux_sym_340.aux_lem_1328 a f c k)).aux_sym_4418.aux_lem_7908 F hG) (Real.exp_pos _).le))
  rintro (_ | ⟨i, l⟩)
  · exact norm_zero.trans_le hR
  · exact ha i l

theorem exp_log_le_of_norm_lem_2 (s : ℝ) (t : aux_sym_340 B) (a : ι → aux_sym_340 A) (a' : ι' → aux_sym_340 A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').aux_sym_7606 (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R)
    (hG : 0 < G) : (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  let k' : B → P × A → ℚ := fun β α => q α.1.1.1 α.1.1.2 * k β (α.1.1.1, α.2)
  have e : (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a') fun β α => ∑ i, k β (i, α.2) * q i α.1) =
      aux_sym_307 s t ((aux_sym_340.aux_sym_7739 a').aux_sym_254 (Prod.map (fun p : P => p.1.2) id)) k' := by
    refine (eq_of_sum_lem_22 s t (aux_sym_340.aux_sym_7739 a') id _ fun f => sum_congr rfl fun β _ => ?_).symm
    have hP (g : ι × ι' → ℚ) : ∑ p : P, q p.1.1 p.1.2 * g p.1 = ∑ p : ι × ι', q p.1 p.2 * g p := by
      rw [← sum_subtype (univ.filter fun p : ι × ι' => q p.1 p.2 ≠ 0) (by simp) fun p => q p.1 p.2 * g p]
      exact sum_filter_of_ne fun _ _ => left_ne_zero_of_mul
    calc _ = ∑ p : P, q p.1.1 p.1.2 * ∑ ω, k β (p.1.1, ω) * f β (p.1.2, ω) := by
          simp only [Fintype.sum_prod_type, mul_sum, k', mul_assoc, Prod.map, id]
      _ = _ := by
          rw [hP fun p => ∑ ω, k β (p.1, ω) * f β (p.2, ω), Fintype.sum_prod_type_right, Fintype.sum_prod_type]
          refine sum_congr rfl fun i' _ => ?_
          simp only [mul_sum, sum_mul]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have h₁ := (aux_lem_33094 (s := s) (aux_sym_340.Loc.aux_sym_169 t) (aux_sym_340.aux_lem_4077 a' fun p : P => p.1.2) k').aux_sym_4418
  have h₂ := aux_lem_6026 (s := s) (Relation.ReflTransGen.refl (a := t)) (aux_sym_340.aux_lem_32173 fun p : P => h _ _ p.2) k'
  have h₃ := exp_log_le_of_norm_lem_3 F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
  have h₄ : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (Fintype.card_subtype_le _))
  have h₅ := aux_sym_10314.aux_le_lem_863 F G (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a) k)
  rw [e]
  refine ((h₁.trans h₂).aux_lem_7908 F hG).trans (h₃.trans ?_)
  gcongr

end aux_sym_4249.AuxNs65
