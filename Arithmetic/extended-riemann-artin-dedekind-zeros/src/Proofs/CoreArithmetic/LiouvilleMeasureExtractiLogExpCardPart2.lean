module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart5

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q]
  [DecidableEq Q] [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem CoreArithmeticNs3752.log_exp_card_le_lem_12 (a : CoreArithmeticNs3752) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.IsTensorLiouvillePropPred4 v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m⟩⟩
  · have hT : (a.IsTensorLiouvillePropPred4 v₀ c q).T = 0 := funext fun z => (hM.false (c (z (.inl v₀)))).elim
    rw [CoreArithmeticNs3752.exp_ne_zero_lem_16 F G hT]
    exact mul_nonneg (a.exp_ne_zero_lem_4 F G) (Real.exp_pos _).le
  classical
  have h := a.log_exp_card_le_lem_8 F {v₀} (Function.update (fun _ _ => m) v₀ c)
    (fun _ _ u hu v core_arithmetic_eq_lem_15176 => by rw [mem_singleton.1 hu, mem_singleton.1 core_arithmetic_eq_lem_15176])
    (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (a.exp_ne_zero_lem_4 F G))
  have h1 := convex_measure_le_lem_110 (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) (fun _ => a.y v₀)
    hR (by
      rintro (⟨v, core_arithmetic_eq_lem_15176⟩ | p)
      · simp [mem_singleton.1 core_arithmetic_eq_lem_15176, hR]
      · simpa [dist_comm] using hq p)
  rw [convex_measure_eq_zero_lem_996] at h1
  have := convex_measure_le_lem_3032 fun v : ({v₀} : Finset a.V) => a.y v
  have : 0 ≤ Real.log (Fintype.card M) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨m⟩))
  gcongr
  linarith

def TensorLiouvilleTellNs.convexMeasureDef_462 (e : TensorLiouvilleTellNs A) (π : C → A) (c : C → M) (q : Q → EuclideanPlaneR2) : TensorLiouvilleTellNs C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  prop_fld_1054 := Sum.rec e.prop_fld_1054 fun _ => inferInstance
  T γ z := polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  polynomial_rings_lt_lem_158 := e.polynomial_rings_lt_lem_158

omit [Fintype A] [Fintype C] in
theorem TensorLiouvilleTellNs.core_arithmetic_eq_lem_20164 (e : TensorLiouvilleTellNs A) (π : C → A) (c : C → M) (q : Q → EuclideanPlaneR2) (z) :
    (e.convexMeasureDef_462 π c q).witt_subspace_eq_lem_40 z = e.witt_subspace_eq_lem_40 fun l => z (.inl l) := by
  simp only [TensorLiouvilleTellNs.witt_subspace_eq_lem_40]
  erw [Fintype.sum_sum_type]
  simp [TensorLiouvilleTellNs.convexMeasureDef_462]

theorem CoreArithmeticNs3752.sum_eq_lem_1594 (a : CoreArithmeticNs3752) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) (z) :
    (a.IsTensorLiouvillePropPred4 v₀ c q).witt_subspace_eq_lem_40 z = a.witt_subspace_eq_lem_40 fun v => z (.inl v) := by
  simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40]
  erw [Fintype.sum_sum_type]
  simp [CoreArithmeticNs3752.IsTensorLiouvillePropPred4]

omit [Fintype A] in
private theorem core_arithmetic_eq_lem_23014 (s : ℝ) (t : TensorLiouvilleTellNs B) (e : TensorLiouvilleTellNs A) (π : C → A) (c : C → M)
    (q : Q → EuclideanPlaneR2) {q₀ : Q} (h₀ : q q₀ = 0) (k : B → C → ℚ) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t (e.convexMeasureDef_462 π c q) k).TensorLiouvilleNs146 ((core_arithmetic_eq_of_matrix_zmod_lem s t (e.convexMeasureDef_462 π c fun _ : Unit => 0) k).IsTensorLiouvillePropPred4 (M := M)
      (.inr (.inr ())) (fun x => x) q) := by
  classical
  refine CoreArithmeticNs3752.TensorLiouvilleNs146.tensor_liouville_prop_of_prod_lem (Sum.elim (Sum.elim Sum.inl
      (Sum.elim (Sum.inr ∘ Sum.inl) fun _ => .inr (.inr q₀))) (Sum.inr ∘ Sum.inr))
    ?_ (fun _ _ => 1) ?_ (fun z => ?_) (fun z _ => ?_)
  · rintro ((l | l | ⟨⟩) | p) <;> simp [core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.convexMeasureDef_462, CoreArithmeticNs3752.IsTensorLiouvillePropPred4, h₀]
  · rintro ((l | l | ⟨⟩) | p) x <;> exact x
  ·
    rw [prod_const_one, one_mul]
    refine Eq.trans ?_ (core_arithmetic_lt_lem_154 (p := ∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) _).symm
    have key : ∀ α, polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ p, z (.inr (.inr p)) = c α) =
        polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) *
          polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ _ : Unit, z (.inr (.inr q₀)) = c α) := by
      intro α
      rw [← prod_lt_lem_8]
      congr 1
      exact propext ⟨fun H => ⟨fun p => (H p).trans (H q₀).symm, fun _ => H q₀⟩,
        fun H p => (H.1 p).trans (H.2 ())⟩
    simp only [core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.convexMeasureDef_462, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, mul_sum]
    exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by erw [key α]; ac_rfl
  · erw [CoreArithmeticNs3752.sum_eq_lem_1594, core_arithmetic_eq_lem_524, core_arithmetic_eq_lem_524, TensorLiouvilleTellNs.core_arithmetic_eq_lem_20164, TensorLiouvilleTellNs.core_arithmetic_eq_lem_20164]
    exact le_rfl

omit [Fintype A] in
theorem log_exp_le_of_norm_lem_14 (s : ℝ) (t : TensorLiouvilleTellNs B) (e : TensorLiouvilleTellNs A) (π : C → A) (c : C → M) (q : Q → EuclideanPlaneR2) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t (e.convexMeasureDef_462 π c q) k).ex F G ≤
      (core_arithmetic_eq_of_matrix_zmod_lem s t (e.convexMeasureDef_462 π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((core_arithmetic_eq_lem_23014 s t e π c q h₀ k).combinatorics_graph_le_lem_722 F hG).trans
    (CoreArithmeticNs3752.log_exp_card_le_lem_12 F _ _ _ q hR (fun p => by simpa [core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.convexMeasureDef_462] using hq p) hG)

omit [Fintype A] in
open Classical in
theorem TensorLiouvilleTellNs.core_arithmetic_eq_lem_13866 (a : ι → TensorLiouvilleTellNs A) (f : P → ι) :
    (core_arithmetic_eq_lem_17920 fun p => a (f p)).Loc ((core_arithmetic_eq_lem_17920 a).convexMeasureDef_462 (Prod.map f id) Prod.fst (core_arithmetic_eq_lem_17920 a).d) := by
  let φ (x' : ∀ l, ((core_arithmetic_eq_lem_17920 a).convexMeasureDef_462 (Prod.map f id) Prod.fst (core_arithmetic_eq_lem_17920 a).d).X l) :
      ∀ o, (core_arithmetic_eq_lem_17920 fun p => a (f p)).X o :=
    Option.rec (motive := fun o => (core_arithmetic_eq_lem_17920 fun p => a (f p)).X o) (x' (.inr none)) fun r =>
      if x' (.inr (some ⟨f r.1, r.2⟩)) = r.1 then x' (.inl (some ⟨f r.1, r.2⟩)) else none
  have hφ (p : P) (y : ∀ l, (a (f p)).X l) :
      φ (Sum.rec (IsCoreArithmeticEqPred10 a (f p) y) fun _ => p) = IsCoreArithmeticEqPred10 _ p y := by
    refine (core_arithmetic_iff_lem_484 (a := fun p => a (f p)) (i := p) y).2 ⟨rfl, fun j l hj => ?_, fun l => ?_⟩
    · exact ite_eq_right_iff.2 fun h => (hj h.symm).elim
    · exact (ite_eq_left_iff.2 fun h => (h rfl).elim).trans (core_arithmetic_eq_lem_18616 y l)
  refine Loc.polynomial_rings_prop_of_matrix_lem (P := fun ω : P × A => ∀ l, (a (f ω.1)).X l)
    (fun ω y => Sum.rec (IsCoreArithmeticEqPred10 a (f ω.1) y) fun _ => ω.1) (fun ω y => (a (f ω.1)).T ω.2 y)
    (fun ω x' => ?_) (K := fun x x' => polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = φ x')) ?_ (fun ω x => ?_) fun ω x y _ hK => ?_
  · change polynomial_rings_prop_of_mvpoly_poly_lem_412 _ * (core_arithmetic_eq_lem_17920 a).T (f ω.1, ω.2) _ = _
    erw [sum_eq_lem_436, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← prod_lt_lem_8]
    congr 2
    exact propext ⟨fun h => funext (Sum.rec (fun l => congrFun h.2 l) h.1),
      by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩
  · refine core_arithmetic_mem_lem_1082 (fun j => (core_arithmetic_eq_lem_17920 fun p => a (f p)).d j) (fun j x x' => x j = φ x' j)
      (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun _ _ => funext_iff
    rcases j with _ | ⟨p, l⟩
    · simp only [φ, h none rfl, h' (.inr none) rfl]
    · simp only [φ, h _ rfl, h' (.inr (some ⟨f p, l⟩)) rfl, h' (.inl (some ⟨f p, l⟩)) rfl]
  · rw [sum_eq_lem_436]
    exact sum_congr rfl fun y _ => by rw [hφ]
  · rw [core_arithmetic_iff_lem_216, hφ] at hK
    subst hK
    erw [sum_eq_lem_628, core_arithmetic_eq_lem_20164]
    exact (sum_eq_lem_628 (a := a) y).ge

omit [Fintype B] in
theorem TensorLiouvilleTellNs.core_arithmetic_eq_lem_908 (a : ι → TensorLiouvilleTellNs A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((core_arithmetic_eq_lem_17920 a).convexMeasureDef_462 (Prod.map f id) Prod.fst fun _ : Unit => 0).matrix_linear_prop_of_mvpoly_poly_lem_16
      fun β α => c α.1 * k β (Prod.map f id α)).Loc ((core_arithmetic_eq_lem_17920 a).matrix_linear_prop_of_mvpoly_poly_lem_16 k) := by
  classical
  refine Loc.core_arithmetic_prop_lem_3004 (fun x l => x (.inl l)) (fun l x₁ x₂ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * polynomial_rings_prop_of_mvpoly_poly_lem_412 (x (.inl none) = f (x (.inr ()))))
    (CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := 0) fun x₁ x₂ _ _ h _ => by simp only [h (.inl none) rfl, h (.inr ()) rfl])
    (fun β x => ?_) fun β x _ => (core_arithmetic_eq_lem_20164 (core_arithmetic_eq_lem_17920 a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  change ∑ α : P × A, c α.1 * k β (Prod.map f id α) * (polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ u : Unit, x (.inr u) = α.1) *
      (core_arithmetic_eq_lem_17920 a).T (Prod.map f id α) fun l => x (.inl l)) =
    c (x (.inr ())) * polynomial_rings_prop_of_mvpoly_poly_lem_412 (x (.inl none) = f (x (.inr ()))) *
      ∑ ω, k β ω * (core_arithmetic_eq_lem_17920 a).T ω fun l => x (.inl l)
  erw [sum_eq_lem_1104, Fintype.sum_prod_type, Fintype.sum_eq_single (show P from x (.inr ()))
    fun p hp => sum_eq_zero fun α _ => by rw [core_arithmetic_iff_lem_722 fun h => hp (h ()).symm]; ring]
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [core_arithmetic_eq_zero_lem_854 h, mul_one, mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [core_arithmetic_eq_zero_lem_854 fun _ => rfl]
    simp only [h, one_mul, mul_assoc]
    rfl
  · rw [core_arithmetic_iff_lem_722 h, mul_zero, zero_mul]
    refine sum_eq_zero fun α _ => ?_
    rw [Prod.map_apply, core_arithmetic_eq_zero_lem_554 (ω := (f (x (.inr ())), id α)) (z := fun l => x (.inl l)) h]
    ring

theorem log_exp_le_of_norm_lem_4 (s : ℝ) (t : TensorLiouvilleTellNs B) (a : ι → TensorLiouvilleTellNs A) (f : P → ι) (c : P → ℚ)
    (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (core_arithmetic_eq_of_matrix_zmod_lem s t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  classical
  have hq : ∀ o, ‖(TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).d o‖ ≤ R := by
    rintro (_ | ⟨i, l⟩)
    · simpa [TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920] using hR
    · exact ha i l
  refine ((core_arithmetic_prop_lem_880 t ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_13866 a f).matrix_linear_prop_of_mvpoly_poly_lem_16 _)).IsAbsExistsPred156.combinatorics_graph_le_lem_722 F hG).trans ?_
  refine (log_exp_le_of_norm_lem_14 F s t _ _ _ _ (q₀ := none) rfl _ hR hq hG).trans ?_
  gcongr
  exact (core_arithmetic_prop_lem_880 t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_908 a f c k)).IsAbsExistsPred156.combinatorics_graph_le_lem_722 F hG

theorem log_exp_le_of_norm_lem_2 (s : ℝ) (t : TensorLiouvilleTellNs B) (a : ι → TensorLiouvilleTellNs A) (a' : ι' → TensorLiouvilleTellNs A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').TensorLiouvilleNs146 (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (core_arithmetic_eq_of_matrix_zmod_lem s t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (core_arithmetic_eq_of_matrix_zmod_lem s t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  have ext (Φ : ι × ι' → ℚ) (hΦ : ∀ x, q x.1 x.2 = 0 → Φ x = 0) : ∑ x : P, Φ x.1 = ∑ x, Φ x :=
    (sum_subtype (univ.filter fun x : ι × ι' => q x.1 x.2 ≠ 0) (by simp) Φ).symm.trans
      (sum_filter_of_ne fun x _ hx h0 => hx (hΦ x h0))
  have hc := core_arithmetic_eq_of_sum_lem_50 s t (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a') id (Prod.map (fun p : P => p.1.2) id)
    (k' := fun β α => q α.1.1.1 α.1.1.2 * k β (Prod.map (fun p : P => p.1.1) id α))
    (k := fun β α => ∑ i, k β (i, α.2) * q i α.1) fun g => sum_congr rfl fun β _ => by
      simp only [Fintype.sum_prod_type, Prod.map_apply, id, sum_mul]
      refine (ext (fun x => ∑ a, q x.1 x.2 * k β (x.1, a) * g β (x.2, a))
        fun x h0 => by simp [h0]).trans ?_
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Fintype.card_subtype_le _)
  rw [← hc]
  calc _ ≤ _ := (core_arithmetic_prop_lem_880 _ ((TensorLiouvilleTellNs.core_arithmetic_eq_lem_3086 a' fun p : P => p.1.2).matrix_linear_prop_of_mvpoly_poly_lem_16 _)).IsAbsExistsPred156.combinatorics_graph_le_lem_722 F hG
    _ ≤ _ := (core_arithmetic_prop_lem_730 .refl (TensorLiouvilleTellNs.core_arithmetic_eq_lem_24836 fun p : P => h _ _ p.2) _).combinatorics_graph_le_lem_722 F hG
    _ ≤ _ := log_exp_le_of_norm_lem_4 F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (mul_nonneg Real.pi_pos.le hR)) hG.le)) (CoreArithmeticNs3752.exp_ne_zero_lem_4 F G _)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
