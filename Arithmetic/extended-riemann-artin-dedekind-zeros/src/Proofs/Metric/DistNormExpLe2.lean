module

public import Proofs.Finset.FinsetSumEq22

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q]
  [DecidableEq Q] [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem aux_sym_10314.exp_log_le_of_dist_lem (a : aux_sym_10314) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → AuxNs119) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.aux_sym_5038 v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m⟩⟩
  · have hT : (a.aux_sym_5038 v₀ c q).T = 0 := funext fun z => (hM.false (c (z (.inl v₀)))).elim
    rw [aux_sym_10314.aux_eq_zero_lem_2009 F G hT]
    exact mul_nonneg (a.aux_le_lem_863 F G) (Real.exp_pos _).le
  classical
  have h := a.exp_log_le_of_finset_lem_3 F {v₀} (Function.update (fun _ _ => m) v₀ c)
    (fun _ _ u hu v aux_sym_6589 => by rw [mem_singleton.1 hu, mem_singleton.1 aux_sym_6589])
    (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (a.aux_le_lem_863 F G))
  have h1 := le_of_dist_lem (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) (fun _ => a.y v₀)
    hR (by
      rintro (⟨v, aux_sym_6589⟩ | p)
      · simp [mem_singleton.1 aux_sym_6589, hR]
      · simpa [dist_comm] using hq p)
  rw [aux_eq_zero_lem_1873] at h1
  have := aux_sym_7701 fun v : ({v₀} : Finset a.V) => a.y v
  have : 0 ≤ Real.log (Fintype.card M) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨m⟩))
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
  simp only [aux_sym_340.aux_decl_350]
  erw [Fintype.sum_sum_type]
  simp [aux_sym_340.aux_sym_5829]

theorem aux_sym_10314.aux_eq_lem_10015 (a : aux_sym_10314) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → AuxNs119) (z) :
    (a.aux_sym_5038 v₀ c q).aux_decl_350 z = a.aux_decl_350 fun v => z (.inl v) := by
  simp only [aux_sym_10314.aux_decl_350]
  erw [Fintype.sum_sum_type]
  simp [aux_sym_10314.aux_sym_5038]

omit [Fintype A] in
private theorem aux_lem_29743 (s : ℝ) (t : aux_sym_340 B) (e : aux_sym_340 A) (π : C → A) (c : C → M)
    (q : Q → AuxNs119) {q₀ : Q} (h₀ : q q₀ = 0) (k : B → C → ℚ) :
    (aux_sym_307 s t (e.aux_sym_5829 π c q) k).aux_sym_7606 ((aux_sym_307 s t (e.aux_sym_5829 π c fun _ : Unit => 0) k).aux_sym_5038 (M := M)
      (.inr (.inr ())) (fun x => x) q) := by
  classical
  refine aux_sym_10314.aux_sym_7606.of_prod_lem (Sum.elim (Sum.elim Sum.inl
      (Sum.elim (Sum.inr ∘ Sum.inl) fun _ => .inr (.inr q₀))) (Sum.inr ∘ Sum.inr))
    ?_ (fun _ _ => 1) ?_ (fun z => ?_) (fun z _ => ?_)
  · rintro ((l | l | ⟨⟩) | p) <;> simp [aux_sym_307, aux_sym_340.aux_sym_5829, aux_sym_10314.aux_sym_5038, h₀]
  · rintro ((l | l | ⟨⟩) | p) x <;> exact x
  ·
    rw [prod_const_one, one_mul]
    refine Eq.trans ?_ (aux_eq_lem_3408 (p := ∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) _).symm
    have key : ∀ α, aux_sym_4076 (∀ p, z (.inr (.inr p)) = c α) =
        aux_sym_4076 (∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) *
          aux_sym_4076 (∀ _ : Unit, z (.inr (.inr q₀)) = c α) := by
      intro α
      rw [← aux_eq_lem_3210]
      congr 1
      exact propext ⟨fun H => ⟨fun p => (H p).trans (H q₀).symm, fun _ => H q₀⟩,
        fun H p => (H.1 p).trans (H.2 ())⟩
    simp only [aux_sym_307, aux_sym_340.aux_sym_5829, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, mul_sum]
    exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by erw [key α]; ac_rfl
  · erw [aux_sym_10314.aux_eq_lem_10015, aux_eq_lem_432, aux_eq_lem_432, aux_sym_340.aux_eq_lem_13000, aux_sym_340.aux_eq_lem_13000]
    exact le_rfl

omit [Fintype A] in
theorem exp_log_le_of_norm_lem_6 (s : ℝ) (t : aux_sym_340 B) (e : aux_sym_340 A) (π : C → A) (c : C → M) (q : Q → AuxNs119) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) :
    (aux_sym_307 s t (e.aux_sym_5829 π c q) k).ex F G ≤
      (aux_sym_307 s t (e.aux_sym_5829 π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((aux_lem_29743 s t e π c q h₀ k).aux_lem_7908 F hG).trans
    (aux_sym_10314.exp_log_le_of_dist_lem F _ _ _ q hR (fun p => by simpa [aux_sym_307, aux_sym_340.aux_sym_5829] using hq p) hG)

omit [Fintype A] in
open Classical in
theorem aux_sym_340.aux_lem_17917 (a : ι → aux_sym_340 A) (f : P → ι) :
    (aux_sym_7739 fun p => a (f p)).Loc ((aux_sym_7739 a).aux_sym_5829 (Prod.map f id) Prod.fst (aux_sym_7739 a).d) := by
  let φ (x' : ∀ l, ((aux_sym_7739 a).aux_sym_5829 (Prod.map f id) Prod.fst (aux_sym_7739 a).d).X l) :
      ∀ o, (aux_sym_7739 fun p => a (f p)).X o :=
    Option.rec (motive := fun o => (aux_sym_7739 fun p => a (f p)).X o) (x' (.inr none)) fun r =>
      if x' (.inr (some ⟨f r.1, r.2⟩)) = r.1 then x' (.inl (some ⟨f r.1, r.2⟩)) else none
  have hφ (p : P) (y : ∀ l, (a (f p)).X l) :
      φ (Sum.rec (aux_sym_240 a (f p) y) fun _ => p) = aux_sym_240 _ p y := by
    refine (aux_iff_lem_908 (a := fun p => a (f p)) (i := p) y).2 ⟨rfl, fun j l hj => ?_, fun l => ?_⟩
    · exact ite_eq_right_iff.2 fun h => (hj h.symm).elim
    · exact (ite_eq_left_iff.2 fun h => (h rfl).elim).trans (aux_sym_8029 y l)
  refine Loc.aux_lem_191 (P := fun ω : P × A => ∀ l, (a (f ω.1)).X l)
    (fun ω y => Sum.rec (aux_sym_240 a (f ω.1) y) fun _ => ω.1) (fun ω y => (a (f ω.1)).T ω.2 y)
    (fun ω x' => ?_) (K := fun x x' => aux_sym_4076 (x = φ x')) ?_ (fun ω x => ?_) fun ω x y _ hK => ?_
  · change aux_sym_4076 _ * (aux_sym_7739 a).T (f ω.1, ω.2) _ = _
    erw [sum_eq_lem_139, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← aux_eq_lem_3210]
    congr 2
    exact propext ⟨fun h => funext (Sum.rec (fun l => congrFun h.2 l) h.1),
      by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩
  · refine aux_mem_lem_2255 (fun j => (aux_sym_7739 fun p => a (f p)).d j) (fun j x x' => x j = φ x' j)
      (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun _ _ => funext_iff
    rcases j with _ | ⟨p, l⟩
    · simp only [φ, h none rfl, h' (.inr none) rfl]
    · simp only [φ, h _ rfl, h' (.inr (some ⟨f p, l⟩)) rfl, h' (.inl (some ⟨f p, l⟩)) rfl]
  · rw [sum_eq_lem_139]
    exact sum_congr rfl fun y _ => by rw [hφ]
  · rw [aux_iff_lem_373, hφ] at hK
    subst hK
    erw [aux_eq_lem_4136, aux_eq_lem_13000]
    exact (aux_eq_lem_4136 (a := a) y).ge

omit [Fintype B] in
theorem aux_sym_340.aux_lem_1328 (a : ι → aux_sym_340 A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((aux_sym_7739 a).aux_sym_5829 (Prod.map f id) Prod.fst fun _ : Unit => 0).aux_sym_378
      fun β α => c α.1 * k β (Prod.map f id α)).Loc ((aux_sym_7739 a).aux_sym_378 k) := by
  classical
  refine Loc.aux_lem_25595 (fun x l => x (.inl l)) (fun l x₁ x₂ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * aux_sym_4076 (x (.inl none) = f (x (.inr ()))))
    (AuxNs3781.aux_sym_208 (z := 0) fun x₁ x₂ _ _ h _ => by simp only [h (.inl none) rfl, h (.inr ()) rfl])
    (fun β x => ?_) fun β x _ => (aux_eq_lem_13000 (aux_sym_7739 a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  change ∑ α : P × A, c α.1 * k β (Prod.map f id α) * (aux_sym_4076 (∀ u : Unit, x (.inr u) = α.1) *
      (aux_sym_7739 a).T (Prod.map f id α) fun l => x (.inl l)) =
    c (x (.inr ())) * aux_sym_4076 (x (.inl none) = f (x (.inr ()))) *
      ∑ ω, k β ω * (aux_sym_7739 a).T ω fun l => x (.inl l)
  erw [sum_eq_lem_383, Fintype.sum_prod_type, Fintype.sum_eq_single (show P from x (.inr ()))
    fun p hp => sum_eq_zero fun α _ => by rw [aux_eq_zero_lem_1474 fun h => hp (h ()).symm]; ring]
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [aux_eq_lem_13159 h, mul_one, mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [aux_eq_lem_13159 fun _ => rfl]
    simp only [h, one_mul, mul_assoc]
    rfl
  · rw [aux_eq_zero_lem_1474 h, mul_zero, zero_mul]
    refine sum_eq_zero fun α _ => ?_
    rw [Prod.map_apply, aux_eq_zero_lem_1158 (ω := (f (x (.inr ())), id α)) (z := fun l => x (.inl l)) h]
    ring

theorem exp_log_le_of_norm_lem_3 (s : ℝ) (t : aux_sym_340 B) (a : ι → aux_sym_340 A) (f : P → ι) (c : P → ℚ)
    (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (aux_sym_307 s t (aux_sym_340.aux_sym_7739 fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  classical
  have hq : ∀ o, ‖(aux_sym_340.aux_sym_7739 a).d o‖ ≤ R := by
    rintro (_ | ⟨i, l⟩)
    · simpa [aux_sym_340.aux_sym_7739] using hR
    · exact ha i l
  refine ((aux_lem_7561 t ((aux_sym_340.aux_lem_17917 a f).aux_sym_378 _)).aux_sym_4418.aux_lem_7908 F hG).trans ?_
  refine (exp_log_le_of_norm_lem_6 F s t _ _ _ _ (q₀ := none) rfl _ hR hq hG).trans ?_
  gcongr
  exact (aux_lem_7561 t (aux_sym_340.aux_lem_1328 a f c k)).aux_sym_4418.aux_lem_7908 F hG

theorem exp_log_le_of_norm_lem_2 (s : ℝ) (t : aux_sym_340 B) (a : ι → aux_sym_340 A) (a' : ι' → aux_sym_340 A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').aux_sym_7606 (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (aux_sym_307 s t (aux_sym_340.aux_sym_7739 a) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  have ext (Φ : ι × ι' → ℚ) (hΦ : ∀ x, q x.1 x.2 = 0 → Φ x = 0) : ∑ x : P, Φ x.1 = ∑ x, Φ x :=
    (sum_subtype (univ.filter fun x : ι × ι' => q x.1 x.2 ≠ 0) (by simp) Φ).symm.trans
      (sum_filter_of_ne fun x _ hx h0 => hx (hΦ x h0))
  have hc := eq_of_sum_lem_22 s t (aux_sym_340.aux_sym_7739 a') id (Prod.map (fun p : P => p.1.2) id)
    (k' := fun β α => q α.1.1.1 α.1.1.2 * k β (Prod.map (fun p : P => p.1.1) id α))
    (k := fun β α => ∑ i, k β (i, α.2) * q i α.1) fun g => sum_congr rfl fun β _ => by
      simp only [Fintype.sum_prod_type, Prod.map_apply, id, sum_mul]
      refine (ext (fun x => ∑ a, q x.1 x.2 * k β (x.1, a) * g β (x.2, a))
        fun x h0 => by simp [h0]).trans ?_
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  have aux_sym_5417 : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Fintype.card_subtype_le _)
  rw [← hc]
  calc _ ≤ _ := (aux_lem_7561 _ ((aux_sym_340.aux_lem_4077 a' fun p : P => p.1.2).aux_sym_378 _)).aux_sym_4418.aux_lem_7908 F hG
    _ ≤ _ := (aux_lem_6026 .refl (aux_sym_340.aux_lem_32173 fun p : P => h _ _ p.2) _).aux_lem_7908 F hG
    _ ≤ _ := exp_log_le_of_norm_lem_3 F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left aux_sym_5417 (mul_nonneg Real.pi_pos.le hR)) hG.le)) (aux_sym_10314.aux_le_lem_863 F G _)

end aux_sym_4249.AuxNs65
