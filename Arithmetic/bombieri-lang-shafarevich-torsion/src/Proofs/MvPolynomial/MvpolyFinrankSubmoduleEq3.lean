import Proofs.Measure.MeasurableMeasureIntegrable7
set_option autoImplicit false

namespace aux_sym_10601.AuxNs4710
open MvPolynomial Filter Topology Classical aux_sym_10601.A

theorem aux_sym_357 {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [Finite I] (v : I → V) : ∃ (ρ : ℕ) (a : Fin ρ → I),
    LinearIndependent K (v ∘ a) ∧ Submodule.span K (Set.range (v ∘ a)) = Submodule.span K (Set.range v) ∧
      Module.finrank K (Submodule.span K (Set.range v)) = ρ := by
  obtain ⟨κ, a, i, s, l⟩ := exists_linearIndependent' K v
  have := Finite.of_injective a i
  have := Fintype.ofFinite κ
  exact ⟨_, a ∘ (Fintype.equivFin κ).symm, l.comp _ (Equiv.injective _), by
    rw [← s, ← Function.comp_assoc, (Equiv.surjective _).range_comp], by rw [← s, finrank_span_eq_card l]⟩

theorem conv {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) (r : ℕ) : (1 + ε) ^ r ≤ 1 + (2 ^ r - 1) * ε := by
  induction r with
  | zero => simp
  | succ r ih =>
    have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ one_le_two
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + ε by linarith), mul_nonneg (mul_nonneg (sub_nonneg.2 this) e0.le) (sub_nonneg.2 e1)]

theorem eventually_filter_le_of_tendsto_lem_5 {f g : ℕ → ℝ} {R δ ε : ℝ} {r : ℕ} (aux_sym_7579 : 0 < R) (d0 : 0 < δ) (e0 : 0 < ε) (e1 : ε ≤ 1)
    (hf : Tendsto (fun e : ℕ => f e * R / e ^ r) atTop (𝓝 δ)) (hg : Tendsto (fun e : ℕ => g e * R / e ^ r) atTop (𝓝 δ)) :
    ∀ᶠ e : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ ε * e → g (n + e) ≤ (1 + 2 ^ r * ε) * f e := by
  have c := conv e0 e1 r
  have a0 : 0 < (1 + ε) ^ r := by positivity
  generalize hA : 1 + 2 ^ r * ε = A
  have l : (1 + ε) ^ r < A := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hg.const_mul ((1 + ε) ^ r)).eventually
    (gt_mem_nhds (show (1 + ε) ^ r * δ < ((1 + ε) ^ r + A) / 2 * δ by nlinarith)))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0, (hf.const_mul A).eventually
    (lt_mem_nhds (show ((1 + ε) ^ r + A) / 2 * δ < A * δ by nlinarith))] with e a b x n m
  have y := hN (n + e) (a.trans (Nat.le_add_left _ _))
  have z : ((n + e : ℕ) : ℝ) ^ r ≤ (1 + ε) ^ r * e ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) r
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at y
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at x
  have w := y.trans_le (mul_le_mul_of_nonneg_left z (mul_nonneg (by linarith) d0.le))
  refine le_of_mul_le_mul_left (a := (1 + ε) ^ r * R) ?_ (by positivity)
  nlinarith [mul_lt_mul_of_pos_left x a0]

theorem aux_decl_80 {f : ℕ → ℕ} {δ : ℝ} {r : ℕ} (h : Tendsto (fun e : ℕ => (f e : ℝ) * r.factorial / e ^ r) atTop (𝓝 δ)) :
    ∃ c : ℕ, ∀ e, f e ≤ c * (e + 1) ^ r := by
  obtain ⟨M, hM⟩ := h.bddAbove_range
  refine ⟨⌈M⌉₊ + f 0, fun e => ?_⟩
  obtain rfl | e0 := e.eq_zero_or_pos
  · simp
  have a := (div_le_iff₀ (by positivity)).1 ((hM ⟨e, rfl⟩).trans (Nat.le_ceil M))
  have b : f e * r.factorial ≤ ⌈M⌉₊ * e ^ r := by exact_mod_cast a
  exact (Nat.le_mul_of_pos_right _ r.factorial_pos).trans (b.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left e.le_succ r)))

theorem aux_sym_5406 (h : integrableIntegralMatrixDef) (A : AuxStruct122) {κ : Type} [Fintype κ] {x : κ → ℂ} (x0 : x ≠ 0) (e : ℕ) :
    (fun k : Fin e → κ => ∏ i, x (k i)) ≠ 0 ∧ A.h (fun k : Fin e → κ => ∏ i, x (k i)) ≤ e * A.h x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 x0
  have n : ∀ e : ℕ, (fun k : Fin e → κ => ∏ i, x (k i)) ≠ 0 := fun e => Function.ne_iff.2 ⟨fun _ => j, Finset.prod_ne_zero_iff.2 fun _ _ => hj⟩
  refine ⟨n e, ?_⟩
  induction e with
  | zero => exact ((h A κ _ (x ^ 0) (Function.ne_iff.2 ⟨j, by simp⟩)).2.2.2.2.2.1 _ (n 0)
      (Set.range_subset_iff.2 fun _ => .inr ⟨j, by simp⟩)).trans_eq ((h A κ κ x x0).2.2.2.1 0)
  | succ e ih =>
    have a := (h A κ _ x x0).2.2.2.2.1 _ (n e)
    have b := (h A _ _ (fun k : κ × (Fin e → κ) => x k.1 * ∏ i, x (k.2 i)) (Function.ne_iff.2 ⟨(j, fun _ => j),
      mul_ne_zero hj (Finset.prod_ne_zero_iff.2 fun _ _ => hj)⟩)).2.2.2.2.2.1 _ (n (e + 1))
      (Set.range_subset_iff.2 fun k => .inr ⟨(k 0, Fin.tail k), (Fin.prod_univ_succ fun i => x (k i)).symm⟩)
    push_cast
    linarith

theorem aux_sym_1281 {ι : Type} {p : Ideal (aux_sym_360 ι)} {b : aux_sym_5898 p} (h : b.FG) : ∃ (n : ℕ) (t : Fin n → aux_sym_360 ι), aux_sym_251 p t = b := by
  obtain ⟨n, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h
  choose u hu using fun i => Ideal.Quotient.mk_surjective (t i)
  exact ⟨n, u, by rw [aux_sym_251, _root_.funext hu]⟩

theorem aux_sym_283 {ι : Type} (p : Ideal (aux_sym_360 ι)) [p.IsPrime] :
    aux_sym_10583.aux_sym_407 ℂ (fun i => algebraMap (aux_sym_360 ι ⧸ p) (FractionRing (aux_sym_360 ι ⧸ p)) (Ideal.Quotient.mk p (X i))) = p := Ideal.ext fun g => by
  have e : aeval (fun i => algebraMap (aux_sym_360 ι ⧸ p) (FractionRing (aux_sym_360 ι ⧸ p)) (Ideal.Quotient.mk p (X i))) =
      (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ p) := algHom_ext fun i => aeval_X _ i
  show aeval _ g = 0 ↔ _
  rw [e]
  exact (map_eq_zero_iff _ (IsFractionRing.injective (aux_sym_360 ι ⧸ p) _)).trans Ideal.Quotient.eq_zero_iff_mem

theorem exists_of_ideal_lem_2 (sub : auxDef_9379) {ι κ : Type} [Finite κ] {p : Ideal (aux_sym_360 ι)} (hp : p.IsPrime) {s : κ → aux_sym_360 ι} (h : aux_sym_6058 p s) : ∃ k, s k ∉ p := by
  by_contra! H
  obtain ⟨m, g, N, aux_sym_6713, aux_sym_3759, -, l⟩ := h
  rw [((sub ι p hp ⊥ ⊥ ⊥).2.2.2.2.2.2.2 κ κ s s).2.1.2 H, pow_succ, Submodule.mul_bot, Submodule.bot_mul] at l
  obtain ⟨x, a, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_3759
  exact mul_ne_zero (mul_ne_zero aux_sym_6713 one_ne_zero) x0 (l (Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self g)
    (Submodule.subset_span ⟨none, rfl⟩)) a))

theorem aux_decl_33 (aux_sym_9338 : aux_sym_3208) (sub : auxDef_9379) (aux_sym_7269 : auxDef_10264) (aux_sym_10069 : auxDef_4962) (h0 : integrableIntegralMatrixDef) (ht : aux_sym_6091) : auxDef_3558 := by
  intro ι _ p r v A κ _ s aux_sym_8675
  have hp := v.1
  have S := (sub ι p hp ⊥ ⊥ ⊥).2.2.2.2.2.2.2
  obtain ⟨k₀, hk⟩ := exists_of_ideal_lem_2 sub hp aux_sym_8675
  obtain ⟨δ, d0, b₀, f₀, hb⟩ := (aux_sym_10069 ι p r v).1 κ s aux_sym_8675
  have fb : (b₀ ⊔ aux_sym_251 p s).FG := f₀.sup (S κ κ s s).1
  obtain ⟨n, t, e⟩ := aux_sym_1281 fb
  obtain ⟨j₀, hj⟩ : ∃ j, t j ∉ p := not_forall.1 fun H => hk ((S κ κ s s).2.1.1
    (le_bot_iff.1 (le_sup_right.trans (e.symm.trans ((S _ κ t s).2.1.2 H)).le)) k₀)
  have aux_sym_9569 : ∀ e : ℕ, aux_sym_251 p (fun k : Fin e → κ => ∏ i, s (k i)) = aux_sym_251 p s ^ e := fun e => by
    simpa using (S κ κ s s).2.2.2 (Fin e) (fun _ => κ) fun _ => s
  have aux_sym_9551 : ∀ (e : ℕ) y, ev (fun k : Fin e → κ => ∏ i, s (k i)) y = fun k => ∏ i, ev s y (k i) := fun e y => _root_.funext fun k => _root_.map_prod _ _ _
  obtain ⟨m, hm⟩ := ((aux_sym_7269 ι p r v).2 κ _ _ s (aux_sym_283 p) ⟨k₀, hk⟩).2.1 aux_sym_8675 _ fb
  obtain ⟨c₁, h₁⟩ := ht A ι _ _ p t (fun k : Fin (m + 1) → κ => ∏ i, s (k i)) hp ⟨j₀, hj⟩ (by rwa [e, aux_sym_9569])
  obtain ⟨g, aux_sym_6713, hg⟩ := (((aux_sym_9338 ι p).1 hp).2.2 _).1.1 h₁
  choose ρ a li aux_sym_3644 fr using fun e : ℕ => aux_sym_357 (K := ℂ) fun k : (Fin e → κ) × Fin n => Ideal.Quotient.mk p ((∏ i, s (k.1 i)) * t k.2)
  have sq : ∀ d : ℕ, aux_sym_251 p (fun k : (Fin d → κ) × Fin n => (∏ i, s (k.1 i)) * t k.2) = aux_sym_251 p s ^ d * (b₀ ⊔ aux_sym_251 p s) := fun d => by
    rw [← aux_sym_9569, ← e]
    exact (S _ _ (fun k : Fin d → κ => ∏ i, s (k i)) t).2.2.1
  replace aux_sym_3644 : ∀ d, aux_sym_251 p (fun i => (∏ j, s ((a d i).1 j)) * t (a d i).2) = aux_sym_251 p s ^ d * (b₀ ⊔ aux_sym_251 p s) := fun d => (aux_sym_3644 d).trans (sq d)
  replace fr : ∀ d, Module.finrank ℂ ↥(aux_sym_251 p s ^ d * (b₀ ⊔ aux_sym_251 p s)) = ρ d := fun d => sq d ▸ fr d
  have aux_sym_6746 := hb _ fb le_sup_left
  simp only [fr] at aux_sym_6746
  obtain ⟨c₂, h₂⟩ := aux_decl_80 aux_sym_6746
  refine ⟨c₂ + (m + 1) + ⌈c₁⌉₊, g * s k₀, ρ, fun d i => (∏ j, s ((a d i).1 j)) * t (a d i).2, fun x => (hp.mem_or_mem x).elim aux_sym_6713 hk,
    fun d => ⟨Fin.pos_iff_nonempty.2 (not_isEmpty_iff.1 fun H => ?_), (h₂ d).trans (Nat.mul_le_mul_right _ (by omega)), fun w hw => ?_,
      fun y my z => ?_⟩, fun B u hu ε he => ?_⟩
  · refine (hp.mem_or_mem ((S _ κ _ s).2.1.1 ((sq d).trans ((aux_sym_3644 d).symm.trans ((S _ κ _ s).2.1.2 H.elim))) (fun _ => k₀, j₀))).elim
      (fun x => ?_) hj
    obtain ⟨_, -, x⟩ := Ideal.IsPrime.prod_mem_iff.1 x
    exact hk x
  · refine _root_.funext (Fintype.linearIndependent_iff.1 (li d) w ?_)
    have := (Ideal.Quotient.eq_zero_iff_mem.2 (((aux_sym_9338 ι p).1 hp).2.1 _ hw) : Ideal.Quotient.mkₐ ℂ p _ = 0)
    rw [map_sum] at this
    exact this
  · rw [map_mul] at z
    have s0 : ev s y ≠ 0 := Function.ne_iff.2 ⟨k₀, right_ne_zero_of_mul z⟩
    refine ⟨s0, fun x => ?_⟩
    have q : ∀ i, ev (fun i => (∏ j, s ((a d i).1 j)) * t (a d i).2) y i = (∏ j, ev s y ((a d i).1 j)) * ev t y (a d i).2 := fun i => by
      simp only [ev, map_mul, _root_.map_prod]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 x
    rw [q] at hi
    have u₁ := (h0 A.toAuxStruct122 _ _ _ (aux_sym_5406 h0 A.toAuxStruct122 s0 d).1).2.2.2.2.1 (ev t y) (Function.ne_iff.2 ⟨_, right_ne_zero_of_mul hi⟩)
    have aux_sym_2424 := (h0 A.toAuxStruct122 _ _ (fun k : (Fin d → κ) × Fin n => (∏ j, ev s y (k.1 j)) * ev t y k.2) (Function.ne_iff.2 ⟨a d i, hi⟩)).2.2.2.2.2.1 _ x
      (Set.range_subset_iff.2 fun i => .inr ⟨a d i, (q i).symm⟩)
    have u₃ : A.h (ev t y) ≤ _ := hg y my (left_ne_zero_of_mul z)
    rw [aux_sym_9551] at u₃
    have u₄ := (aux_sym_5406 h0 A.toAuxStruct122 s0 d).2
    have u₅ := (aux_sym_5406 h0 A.toAuxStruct122 s0 (m + 1)).2
    have u₆ := mul_nonneg (show (0 : ℝ) ≤ c₂ + ⌈c₁⌉₊ by positivity) (h0 A.toAuxStruct122 κ κ _ s0).2.1
    have h_step_53460 := Nat.le_ceil c₁
    have h_step_51219 : (0 : ℝ) ≤ c₂ + (m + 1) := by positivity
    push_cast at u₅ ⊢
    linarith
  · obtain ⟨N, -, fN, hN⟩ := (sub ι p hp B _ ⊥).2.2.2.2.2.2.1 hu
    have f₂ := f₀.sup (fb.mul fN)
    filter_upwards [eventually_filter_le_of_tendsto_lem_5 (Nat.cast_pos.2 r.factorial_pos) (Nat.cast_pos.2 d0) he.1 he.2 aux_sym_6746 (hb _ f₂ le_sup_left)] with d x j l
    refine le_trans (Nat.cast_le.2 ?_) (x (u * j) (by exact_mod_cast l))
    have := Module.Finite.iff_fg.2 (((S κ κ s s).1.pow (u * j + d)).mul f₂)
    rw [aux_sym_3644]
    refine (hN j _ (((S κ κ s s).1.pow d).mul fb) ((S κ κ s s).1.pow u)).trans (Submodule.finrank_mono ?_)
    rw [← pow_mul, ← mul_assoc, ← pow_add, mul_assoc]
    exact mul_le_mul_right le_sup_right _

theorem aux_lem_15115 : auxDef_13186 := by
  intro sub nn aux_sym_1416 ι _ p r v
  have hp := v.1
  have le : ∀ L L' : aux_sym_5898 p, L'.FG → A.Sub L L' → ∃ N : aux_sym_5898 p, N.FG ∧ ∀ E b : aux_sym_5898 p, E.FG → b.FG → E * N ≤ b → ∀ e : ℕ,
      (Module.finrank ℂ ↥(L ^ e * E) : ℝ) * r.factorial / e ^ r ≤ Module.finrank ℂ ↥(L' ^ e * b) * r.factorial / e ^ r := fun L L' f h => by
    obtain ⟨N, -, fN, hN⟩ := (sub ι p hp L L' ⊥).2.2.2.2.2.2.1 h
    refine ⟨N, fN, fun E b aux_sym_9634 fb l e => ?_⟩
    have := Module.Finite.iff_fg.2 ((f.pow e).mul fb)
    have := (hN e E aux_sym_9634 f).trans (Submodule.finrank_mono ((mul_assoc _ _ _).trans_le (mul_le_mul_right l _)))
    gcongr
  have eqv : ∀ (L L' : aux_sym_5898 p) δ, L.FG → L'.FG → AuxNs5324 L r δ → A.Sub L L' → A.Sub L' L → AuxNs5324 L' r δ := fun L L' δ f f' ⟨d0, b₀, f₀, hb⟩ h h' => by
    obtain ⟨N, fN, hN⟩ := le L L' f' h
    obtain ⟨N', h_step_36808, hN'⟩ := le L' L f h'
    exact ⟨d0, b₀ * N, f₀.mul fN, fun b fb l => (hb _ f₀ le_rfl).squeeze (hb _ (f₀.sup (fb.mul h_step_36808)) le_sup_left) (hN _ _ f₀ fb l)
      (hN' _ _ fb (f₀.sup (fb.mul h_step_36808)) le_sup_right)⟩
  refine ⟨fun κ _ s aux_sym_8675 => ?_, fun L L' δ f f' h => ⟨fun a a0 => ⟨Nat.mul_pos (pow_pos a0 r) h.1, h.2.imp fun b₀ hb => ⟨hb.1, fun b fb l => ?_⟩⟩,
    eqv L L' δ f f' h, fun δ' ⟨_, b', h_step_31102, hb'⟩ u => ?_⟩⟩
  · obtain ⟨ζ, -, n, hn⟩ := nn ι p r v κ s 0 (exists_of_ideal_lem_2 sub hp aux_sym_8675)
    have S := (sub ι p hp ⊥ ⊥ ⊥).2.2.2.2.2.2.2
    have u := (sub ι p hp _ _ ⊥).2.2.2.2.2.1 n (S κ κ s s).1 hn
    obtain ⟨δ, h, -⟩ := aux_sym_1416 ι p r v _ (aux_sym_8675.imp fun m w => (sub ι p hp _ _ _).2.1 w ((sub ι p hp _ _ ⊥).2.2.2.1 u _))
    refine ⟨δ, eqv _ _ δ (S _ κ _ s).1 (S κ κ s s).1 h ((sub ι p hp _ _ ⊥).1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))) u⟩
    rw [map_sum]
    exact (aux_sym_251 p s).sum_mem fun k _ => (aux_sym_251 p s).smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  · push_cast
    refine (((hb.2 b fb l).comp (tendsto_id.const_mul_atTop' a0)).const_mul _).congr fun e => ?_
    rw [← pow_mul, Function.comp, id, Nat.cast_mul, mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  · obtain ⟨N, fN, hN⟩ := le L L' f' u
    obtain ⟨b₀, f₀, hb⟩ := h.2
    exact Nat.cast_le.1 (le_of_tendsto_of_tendsto' (hb _ f₀ le_rfl) (hb' _ (h_step_31102.sup (f₀.mul fN)) le_sup_left)
      (hN _ _ f₀ (h_step_31102.sup (f₀.mul fN)) le_sup_right))
end aux_sym_10601.AuxNs4710
