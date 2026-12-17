import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom
set_option autoImplicit false

namespace aux_sym_10004.C
open AuxNs MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def comp {N e e' : ℕ} (f : aux_sym_328 K N e) (g : aux_sym_328 K N e') : aux_sym_328 K N (e * e') :=
  ⟨fun i => aeval f.F (g.F i), fun i => (g.hom i).aeval _ f.hom, fun x h => f.aux_sym_5360 x (congrFun
    (g.aux_sym_5360 (fun i => aeval x (f.F i)) fun i => (comp_aeval_apply f.F (aeval x) _).symm.trans (h i)))⟩
theorem aux_lem_9641 {N e e' : ℕ} {f : aux_sym_328 K N e} {g : aux_sym_328 K N e'} {X Y Z : Set (auxDef_270 K N)} (h : f.AuxNs8 X Y)
    (h' : g.AuxNs8 Y Z) : (comp f g).AuxNs8 X Z := fun x hx => by
  obtain ⟨a, a0, a1⟩ := h x hx
  obtain ⟨b, aux_sym_3389, aux_sym_8407⟩ := h' _ a1
  refine ⟨b * a ^ e', mul_ne_zero aux_sym_3389 (pow_ne_zero _ a0), ?_⟩
  convert aux_sym_8407 using 1
  exact _root_.funext fun i => (mul_assoc _ _ _).trans (congrArg (b * ·) ((congrArg (a ^ e' * ·)
    (comp_aeval_apply f.F (aeval x) (g.F i))).trans (aeval_eq_lem_68 (g.hom i) a (f.aux_sym_47 x)).symm))

theorem le_of_number_field_lem_101 [NumberField K] {σ : Type} [Finite σ] (s₀ : σ) {q n : ℕ} (Y : σ → Set (auxDef_270 K 1)) (d : σ → ℕ)
    (hY : ∀ s, (Y s).Finite ∧ 0 ∉ Y s ∧ AuxStruct27 n (Y s))
    (h : ∀ s, ∃ (s' : σ) (m : ℕ) (ψ : aux_sym_328 K 1 m), 0 < m ∧ m ≤ q ∧ (m = 1 → d s < d s') ∧ ψ.AuxNs8 (Y s) (Y s')) :
    ∃ H₀ : ℝ, ∀ T, ∃ C : AuxNs423 K q n T, ∀ ν ≤ T, AuxNs1402 H₀ (C.Y ν) := by
  obtain ⟨B, hB⟩ := (Set.finite_range d).bddAbove
  have aux_sym_1727 : ∀ (r : ℕ) s, B < d s + r → ∃ (s' : σ) (m : ℕ) (ψ : aux_sym_328 K 1 m), (2 ≤ m ∧ m ≤ q) ∧ ψ.AuxNs8 (Y s) (Y s') := by
    intro r
    induction r with
    | zero => exact fun s e => absurd (hB ⟨s, rfl⟩) e.not_ge
    | succ r ih =>
      intro s e
      obtain ⟨s', m, ψ, a, b, c, p⟩ := h s
      rcases eq_or_ne m 1 with rfl | m1
      · obtain ⟨s'', m', ψ', a', p'⟩ := ih s' (by have := c rfl; omega)
        exact ⟨s'', _, comp ψ ψ', by omega, aux_lem_9641 p p'⟩
      · exact ⟨s', m, ψ, by omega, p⟩
  choose aux_sym_8270 m ψ a p using fun s => aux_sym_1727 (B + 1) s (by omega)
  obtain ⟨H, hH⟩ := ((Set.finite_iUnion fun s => (hY s).1).image ht).bddAbove
  let s : ℕ → σ := fun ν => ν.rec s₀ fun _ => aux_sym_8270
  exact ⟨H, fun T => ⟨⟨fun ν => m (s ν), fun ν => ψ (s ν), fun ν => Y (s ν), fun ν _ => a _, fun ν _ => p _,
    fun ν _ => (hY _).2.2⟩, fun ν _ x hx => ⟨fun e => (hY _).2.1 (e ▸ hx), hH ⟨x, Set.mem_iUnion.2 ⟨_, hx⟩, rfl⟩⟩⟩⟩

theorem aux_lem_28218 [Infinite K] {n : ℕ} {Y : Set (auxDef_270 K 1)} (V : Finset K) (hn : n < V.card) (h : ∀ c ∈ V, ![c, 1] ∈ Y) :
    AuxStruct27 n Y := by
  rintro ⟨G, m, aux_sym_6713, g1, g2, aux_sym_8244⟩
  have ev : ∀ c : K, (aeval ![Polynomial.X, 1] G : Polynomial K).eval c = aeval ![c, 1] G := fun c => by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
    exact congrArg (aeval · G) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ V
    (fun c hc => (ev c).trans (by_contra (aux_sym_8244 _ (h c hc))))
    ((aeval_natDegree_le (n := 1) G (g1.totalDegree_le.trans g2) _ (Fin.forall_fin_two.2 (by simp))).trans_lt (by omega))
  refine mul_ne_zero aux_sym_6713 (X_ne_zero 1) (MvPolynomial.funext fun y => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, Polynomial.eval_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), aeval_eq_lem_68 g1] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))

theorem aux_decl_481 {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (G : aux_sym_7951 k 2) : AuxNs781 G →
    ∃ (r : ℕ) (C : Fin r → aux_sym_3628 k 2), ∑ i, (C i).e ≤ G.totalDegree ∧ G ∣ ∏ i, (C i).H := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, hx.dvd⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2⟩ := ih (h.aux_sym_339 (dvd_mul_left _ _))
    obtain ⟨P, h3⟩ := aux_sym_9066 (h.aux_sym_339 (dvd_mul_right _ _)) hp
    refine ⟨r + 1, Fin.cons P C, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, totalDegree_mul_of_isDomain hp.ne_zero ha]
      exact add_le_add (totalDegree_le_of_dvd_of_isDomain h3.dvd hp.ne_zero) h1
    · rw [Fin.prod_univ_succ]
      exact mul_dvd_mul h3.symm.dvd h2

abbrev aux_sym_360 (K : Type) [Field K] : Type := Projectivization K (Fin 3 → K)
theorem aux_lem_5275 (p q : aux_sym_360 K) (c : aux_sym_7932 K) (h : up p.rep = c • up q.rep) : p = q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 q.rep_nonzero
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨p.rep i / q.rep i, _root_.funext fun j => (algebraMap K (aux_sym_7932 K)).injective ?_⟩
  have a : algebraMap K (aux_sym_7932 K) (p.rep i) = c * algebraMap K _ (q.rep i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact (congrFun h j).symm
theorem eval_eq_of_mvpoly_lem_26 (x : Fin 3 → K) (A : MvPolynomial (Fin 3) K) :
    eval (up x) (map (algebraMap K (aux_sym_7932 K)) A) = algebraMap K _ (eval x A) := (MvPolynomial.map_eval _ x A).symm

section
variable {δ : ℕ} (f : AuxNs1847 K δ)
theorem aux_ne_zero_lem_1096 {x : Fin 3 → K} (h : x ≠ 0) : f.aux_sym_47 x ≠ 0 := fun e => h (_root_.funext fun i => (map_eq_zero _).1 (congrFun
  (f.aux_sym_5360 (up x) fun j => by rw [aeval_def, ← eval_map, eval_eq_of_mvpoly_lem_26, show eval x (f.F j) = 0 from congrFun e j, map_zero]) i))
def aux_decl_298 (p : aux_sym_360 K) : aux_sym_360 K := .mk K _ (aux_ne_zero_lem_1096 f p.rep_nonzero)
theorem aux_decl_214 (p : aux_sym_360 K) (n : ℕ) : ∃ c : K, c ≠ 0 ∧ ((aux_decl_298 f)^[n] p).rep = c • f.aux_sym_47^[n] p.rep := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K _ (aux_ne_zero_lem_1096 f ((aux_decl_298 f)^[n] p).rep_nonzero)
    refine ⟨a * c ^ δ, mul_ne_zero a.ne_zero (pow_ne_zero _ c0), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mul_smul]
    refine ha.symm.trans (congrArg (fun u : Fin 3 → K => (a : K) • u) ?_)
    rw [e]
    exact _root_.funext fun i => aeval_eq_lem_68 (f.hom i) c _
theorem aux_sym_5348 (S : Finset (aux_sym_360 K)) (h : ∀ p ∈ S, f.AuxStruct325 p.rep) : ∃ Z : Set (aux_sym_360 K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (aux_decl_298 f) Z Z ∧ Set.InjOn (aux_decl_298 f) Z ∧ ∀ p ∈ Z, f.AuxStruct28 p.rep := by
  have h1 : ∀ p ∈ S, ∃ n > 0, Function.IsPeriodicPt (aux_decl_298 f) n p := fun p hp => by
    obtain ⟨n, c, n0, e⟩ := h p hp
    obtain ⟨a, -, e'⟩ := aux_decl_214 f p n
    refine ⟨n, n0, ?_⟩
    change (aux_decl_298 f)^[n] p = p
    rw [← ((aux_decl_298 f)^[n] p).mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' K _ _ _ p.rep_nonzero).2 ⟨a * c, by rw [e', e, mul_smul]⟩).trans p.mk_rep
  have h2 : (⋃ p ∈ S, Set.range fun n => (aux_decl_298 f)^[n] p) ⊆ Function.periodicPts (aux_decl_298 f) := by
    simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
    exact fun p hp m => (h1 p hp).imp fun n e => ⟨e.1, e.2.apply_iterate m⟩
  refine ⟨⋃ p ∈ S, Set.range fun n => (aux_decl_298 f)^[n] p, S.finite_toSet.biUnion fun p hp => ?_,
    fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, fun q hq => ?_,
    (Function.bijOn_periodicPts (aux_decl_298 f)).injOn.mono h2, fun p hp => ?_⟩
  · obtain ⟨n, n0, e⟩ := h1 p hp
    exact ((Set.finite_lt_nat n).image fun m => (aux_decl_298 f)^[m] p).subset
      (Set.range_subset_iff.2 fun m => ⟨_, Nat.mod_lt m n0, e.iterate_mod_apply m⟩)
  · obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  · obtain ⟨n, n0, e⟩ := h2 hp
    obtain ⟨a, a0, e'⟩ := aux_decl_214 f p n
    rw [e.eq] at e'
    exact ⟨0, n, a⁻¹, n0, (eq_inv_smul_iff₀ a0).2 e'.symm⟩
def aux_sym_2528 (h : 0 < δ) : AuxNs.aux_sym_328 (aux_sym_7932 K) 2 :=
  ⟨fun i => map (algebraMap K _) (f.F i), δ, h, fun i => (f.hom i).map _, fun y e => f.aux_sym_5360 y fun i => by
    rw [aeval_def, ← eval_map]; exact e i⟩
theorem aux_ne_zero_lem_949 (h : 0 < δ) (p : aux_sym_360 K) : ∃ a : aux_sym_7932 K, a ≠ 0 ∧ up (aux_decl_298 f p).rep = a • (aux_sym_2528 f h).aux_sym_387 (up p.rep) := by
  obtain ⟨a, a0, e⟩ := aux_decl_214 f p 1
  refine ⟨algebraMap K _ a, (map_ne_zero _).2 a0, _root_.funext fun i => ?_⟩
  exact (congrArg (algebraMap K (aux_sym_7932 K)) (congrFun e i)).trans ((map_mul _ _ _).trans
    (congrArg (_ * ·) (eval_eq_of_mvpoly_lem_26 p.rep (f.F i)).symm))
end

def aux_sym_6738 (P : aux_sym_3628 (aux_sym_7932 K) 2) (v : aux_sym_9762 (aux_sym_7932 K) P.Φ) (p : aux_sym_360 K) : Prop := aux_sym_34 P v ∧ v.AuxNs4442 P.y (up p.rep)
theorem aux_sym_6738.eq {P : aux_sym_3628 (aux_sym_7932 K) 2} {v : aux_sym_9762 (aux_sym_7932 K) P.Φ} {p q : aux_sym_360 K} (h : aux_sym_6738 P v p) (h' : aux_sym_6738 P v q) : p = q :=
  (h'.2.aux_lem_392 h.2).elim (aux_lem_5275 p q)

theorem aux_lem_12028 : numberFieldFinsetCardDef_13 := by
  intro δ hδ
  refine ⟨δ ^ 2, δ + 7, fun K _ _ f D n S hG hS hc => ?_⟩
  classical
  have δ0 : 0 < δ := by omega
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ := aux_sym_5348 f S hS
  obtain ⟨G, m, aux_sym_6713, g1, g2, aux_sym_8244⟩ := not_not.1 hG
  obtain ⟨aux_sym_10718, aux_sym_1654⟩ := AuxNs781.mvpoly_eq_lem_164 (g1.map (algebraMap K (aux_sym_7932 K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (aux_sym_7932 K)).injective)).2 aux_sym_6713)
  have aux_sym_4651 : ∀ p ∈ Z, eval (up p.rep) (map (algebraMap K (aux_sym_7932 K)) G) = 0 := fun p hp => by
    rw [eval_eq_of_mvpoly_lem_26, show eval p.rep G = 0 from by_contra (aux_sym_8244 _ ⟨p.rep_nonzero, h_step_14060 p hp⟩), map_zero]
  obtain ⟨r, C, c1, c2⟩ := aux_decl_481 _ aux_sym_10718
  generalize map (algebraMap K (aux_sym_7932 K)) G = G at aux_sym_10718 aux_sym_1654 aux_sym_4651 c1 c2
  have aux_sym_1682 : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have aux_sym_4307 : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).aux_sym_1729
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨N, n1, aux_sym_6544, aux_sym_1186⟩ : ∃ N, δ * D * D ≤ N ∧ (2 * D + 3) * D * (n + 1) < N ∧ D * (N + (D ^ 2 + 1)) < S.card := by
    obtain ⟨w, hw⟩ : ∃ w, w = D + n + 1 := ⟨_, rfl⟩
    rw [← hw] at hc
    have a1 : D ≤ w := by omega
    have a2 : 0 < w ^ 3 := pow_pos (by omega) 3
    have a3 : D * D ≤ w ^ 3 := (Nat.mul_le_mul a1 a1).trans (sq w ▸ Nat.pow_le_pow_right (by omega) (by omega))
    have aux_sym_6438 : (2 * D + 3) * D * (n + 1) ≤ 3 * w * w * w :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) a1) (by omega)
    refine ⟨(δ + 4) * w ^ 3, by nlinarith, by nlinarith, lt_of_le_of_lt ?_ hc⟩
    calc _ ≤ w * ((δ + 7) * w ^ 3) := Nat.mul_le_mul a1 (by nlinarith)
      _ = (δ + 7) * w ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨AuxStruct77, h_step_43943⟩ : ∃ AuxStruct77 : (Σ i, aux_sym_9762 (aux_sym_7932 K) (C i).Φ × aux_sym_360 K) → Prop, ∀ s, AuxStruct77 s ↔ s.2.2 ∈ Z ∧ aux_sym_6738 (C s.1) s.2.1 s.2.2 ∧
    ∃ t : Finset (aux_sym_360 K), N < t.card ∧ ∀ p ∈ t, p ∈ Z ∧ ∃ v, aux_sym_6738 (C s.1) v p := ⟨_, fun _ => Iff.rfl⟩
  have aux_sym_3724 : ∀ s, AuxStruct77 s → aux_sym_7622 (C s.1) := fun s h => by
    obtain ⟨-, -, t, a, b⟩ := (h_step_43943 s).1 h
    exact of_finset_card_lem_13 t (fun p => p.rep) (lt_of_le_of_lt ((Nat.mul_le_mul ((aux_sym_1682 _).trans (Nat.le_mul_of_pos_left D δ0))
      (aux_sym_1682 _)).trans n1) a) aux_lem_5275 fun p hp => (b p hp).2.imp fun _ e => e.2
  have co : ∀ s, ∃ x, AuxStruct77 s → AuxNs165 (C s.1) s.2.1 x ∧
      AuxStruct27 n {y | ∃ c, y = ![c, 1] ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, aux_sym_6738 (C s.1) v p ∧ Val (C s.1) x v c} := fun s => by
    by_cases h : AuxStruct77 s
    swap
    · exact ⟨0, fun a => absurd a h⟩
    refine Exists.imp (fun _ a _ => a) ?_
    obtain ⟨-, h1, t, a, b⟩ := (h_step_43943 s).1 h
    choose v aux_sym_6589 using fun p : t.erase s.2.2 => (b p (Finset.mem_of_mem_erase p.2)).2
    have aux_sym_5336 : ∀ w ∈ Finset.univ.image v, ∃ p ∈ Z, p ≠ s.2.2 ∧ aux_sym_6738 (C s.1) w p := fun w hw => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨p, (b p (Finset.mem_of_mem_erase p.2)).1, Finset.ne_of_mem_erase p.2, aux_sym_6589 p⟩
    have aux_sym_5555 : (2 * (C s.1).e + 3) * (C s.1).e * (n + 1) < (Finset.univ.image v).card := by
      rw [Finset.card_image_of_injective (f := v) _ fun p q e => Subtype.ext ((aux_sym_6589 p).eq (e ▸ aux_sym_6589 q)), Finset.card_univ,
        Fintype.card_coe]
      have := Finset.pred_card_le_card_erase (s := t) (a := s.2.2)
      have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (aux_sym_1682 s.1)) 3) (aux_sym_1682 s.1))
      omega
    generalize Finset.univ.image v = T at aux_sym_5336 aux_sym_5555
    have aux_sym_3657 : s.2.1 ∉ T := fun e => let ⟨_, _, a, b⟩ := aux_sym_5336 _ e; a (b.eq h1)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt aux_sym_5555)
    obtain ⟨x₀, l1, aux_sym_1247⟩ := aux_sym_308 (C s.1) (ne_of_mem_of_not_mem hw aux_sym_3657)
    obtain ⟨x, aux_sym_2187, aux_sym_3490⟩ := aux_lem_2543 h1.1 l1 aux_sym_1247 T aux_sym_3657 (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) aux_sym_5555)
      fun w hw => let ⟨_, _, _, b⟩ := aux_sym_5336 w hw; b.1
    obtain ⟨V, aux_sym_10256, aux_sym_6523⟩ := aux_sym_2187.1.aux_decl_413 aux_sym_3490 T aux_sym_3657 aux_sym_5555
    have aux_sym_2344 : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, aux_sym_6738 (C s.1) v p ∧ Val (C s.1) x v a :=
      fun c hc => by
        obtain ⟨w, hw, e⟩ := aux_sym_6523 c hc
        obtain ⟨p, p1, p2, aux_sym_838⟩ := aux_sym_5336 w hw
        obtain ⟨a, rfl⟩ := aux_sym_2187.val (aux_sym_3724 s h) aux_sym_838.1 e
        exact ⟨a, rfl, p, p1, p2, w, aux_sym_838, e⟩
    choose! a a1 a2 using aux_sym_2344
    refine ⟨x, aux_sym_2187, aux_lem_28218 (V.image a) ?_ fun c hc => ?_⟩
    · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
      omega
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
      exact ⟨_, rfl, a2 c' hc'⟩
  choose x hx using co
  have aux_sym_8270 : ∀ s, AuxStruct77 s → ∃ (i : Fin r) (o : Over (aux_sym_2528 f δ0) (C s.1) (C i)),
      (∀ v p, aux_sym_6738 (C s.1) v p → aux_sym_6738 (C i) (aux_sym_81 o.φ v) (aux_decl_298 f p)) ∧ AuxStruct77 ⟨i, aux_sym_81 o.φ s.2.1, aux_decl_298 f s.2.2⟩ := fun s h => by
    obtain ⟨h0, h1, t, a, b⟩ := (h_step_43943 s).1 h
    have aux_sym_5270 := (aux_sym_2528 f δ0).aux_lem_10327 aux_sym_10718.2
    have aux_sym_5336 := (((C s.1).aux_iff_lem_739 aux_sym_5270).1 (aeval_eq_zero_of_finset_card_lem_2 (C s.1) aux_sym_5270 t (fun p => up p.rep) (lt_of_le_of_lt
      ((Nat.mul_le_mul (Nat.mul_le_mul_left δ (aux_sym_1654.le.trans g2)) (aux_sym_1682 _)).trans n1) a) aux_lem_5275 fun p hp => ⟨by
        obtain ⟨c, c0, e⟩ := aux_ne_zero_lem_949 f δ0 p
        have aux_sym_5555 : aeval (up (aux_decl_298 f p).rep) G = 0 := aux_sym_4651 _ (aux_sym_2634 (b p hp).1)
        rw [e, aeval_eq_lem_68 aux_sym_10718.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at aux_sym_5555
        exact ((aux_sym_2528 f δ0).aeval_eq_lem_87 _ G).trans aux_sym_5555,
      (b p hp).2.imp fun _ e => e.2⟩)).trans (map_dvd (aux_sym_2528 f δ0).pull c2)
    rw [map_prod] at aux_sym_5336
    obtain ⟨i, -, aux_sym_5555⟩ := (C s.1).prime_lem_28.exists_mem_finset_dvd aux_sym_5336
    obtain ⟨o⟩ := aux_lem_6010 _ aux_sym_5555
    have aux_sym_3657 : ∀ v p, aux_sym_6738 (C s.1) v p → aux_sym_6738 (C i) (aux_sym_81 o.φ v) (aux_decl_298 f p) := fun v p e => by
      obtain ⟨c, c0, e'⟩ := aux_ne_zero_lem_949 f δ0 p
      obtain ⟨aux_sym_9236, u, aux_sym_4183⟩ := o.aux_decl_415 e.2
      refine ⟨e.1.aux_sym_81 (fun _ => ⟨_, rfl⟩) o (aux_sym_3724 s h), ?_⟩
      rw [e']
      refine ⟨smul_ne_zero c0 aux_sym_9236, c • u, fun j => ?_⟩
      convert (aux_sym_4183 j).smul c using 1
      rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]
    refine ⟨i, o, aux_sym_3657, (h_step_43943 _).2 ⟨aux_sym_2634 h0, aux_sym_3657 _ _ h1, t.image (aux_decl_298 f), ?_, fun q hq => ?_⟩⟩
    · rwa [Finset.card_image_of_injOn (aux_sym_6603.mono fun p hp => (b p hp).1)]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨aux_sym_2634 (b p hp).1, (b p hp).2.elim fun v e => ⟨_, aux_sym_3657 v p e⟩⟩
  have ne : ∃ s, AuxStruct77 s := by
    have aux_sym_5336 : ∀ p : S, ∃ i, ∃ v : aux_sym_9762 (aux_sym_7932 K) (C i).Φ, v.AuxNs4442 (C i).y (up p.1.rep) := fun p => by
      have aux_sym_5555 := map_dvd (eval (up p.1.rep)) c2
      rw [aux_sym_4651 _ (aux_sym_619 _ p.2), zero_dvd_iff, map_prod, Finset.prod_eq_zero_iff] at aux_sym_5555
      exact aux_sym_5555.imp fun i e => (C i).aux_lem_24376
        (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e.2
    choose c v aux_sym_6589 using aux_sym_5336
    obtain ⟨i, aux_sym_5555⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := N + (D ^ 2 + 1)) (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ aux_sym_4307) aux_sym_1186)
    have aux_sym_3657 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, aux_sym_6738 (C i) w p.1
    have aux_sym_9236 := card_le_of_finset_lem_29 (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, aux_sym_6738 (C i) w p.1)
      (fun p => up p.1.rep) (fun p q a e => Subtype.ext (aux_lem_5275 _ _ a e)) fun p hp => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
        obtain rfl := (Finset.mem_filter.1 a).2
        by_contra e
        exact b ⟨v p, aux_lem_11789 (aux_sym_6589 p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, aux_sym_6589 p⟩, aux_sym_6589 p⟩
    have aux_sym_4183 := Nat.pow_le_pow_left (aux_sym_1682 i) 2
    obtain ⟨p, hp⟩ := Finset.card_pos.1
      (show 0 < ((Finset.univ.filter (c · = i)).filter fun p => ∃ w, aux_sym_6738 (C i) w p.1).card by omega)
    obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hp).2
    refine ⟨⟨i, w, p⟩, (h_step_43943 _).2 ⟨aux_sym_619 _ p.2, hw, ((Finset.univ.filter (c · = i)).filter
      fun p => ∃ w, aux_sym_6738 (C i) w p.1).image Subtype.val, ?_, fun q hq => ?_⟩⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      exact ⟨aux_sym_619 _ q'.2, (Finset.mem_filter.1 hq').2⟩
  obtain ⟨μ, ⟨s₀, hs₀⟩, hμ⟩ := Int.exists_greatest_of_bdd (P := fun μ => ∃ s, AuxStruct77 s ∧ s.2.1.aux_sym_61 (x s) = μ)
    ⟨0, fun _ ⟨s, a, b⟩ => b ▸ (hx s a).1.1.neg.le⟩ (ne.elim fun s a => ⟨_, s, a, rfl⟩)
  have fin : ∀ i, (⋃ p ∈ Z, {v : aux_sym_9762 (aux_sym_7932 K) (C i).Φ | v.AuxNs4442 (C i).y (up p.rep)}).Finite :=
    fun i => aux_sym_7014.biUnion fun p _ => aux_lem_3333 _ _
  have : Finite {s // AuxStruct77 s ∧ s.2.1.aux_sym_61 (x s) = μ} := (Set.finite_iUnion fun i => ((fin i).prod aux_sym_7014).image
    (Sigma.mk (β := fun i => aux_sym_9762 (aux_sym_7932 K) (C i).Φ × aux_sym_360 K) i)).subset fun s h =>
      let ⟨a, b, _⟩ := (h_step_43943 s).1 h.1
      Set.mem_iUnion.2 ⟨s.1, s.2, ⟨Set.mem_biUnion a b.2, a⟩, rfl⟩
  refine le_of_number_field_lem_101 (σ := {s // AuxStruct77 s ∧ s.2.1.aux_sym_61 (x s) = μ}) ⟨s₀, hs₀⟩ _ (fun s => (C s.1.1).e)
    (fun s => ⟨?_, ?_, (hx s.1 s.2.1).2⟩) fun s => ?_
  · refine (((fin s.1.1).biUnion fun v _ => Set.Subsingleton.finite (s := {c | Val (C s.1.1) (x s.1) v c})
      fun c a c' b => (algebraMap K (aux_sym_7932 K)).injective (aux_lem_823 a b)).image fun c => ![c, 1]).subset ?_
    rintro _ ⟨c, rfl, p, a, -, v, b, e⟩
    exact ⟨c, Set.mem_biUnion (Set.mem_biUnion a b.2) e, rfl⟩
  · rintro ⟨c, e, -⟩
    exact zero_ne_one (congrFun e 1)
  obtain ⟨s, h, e⟩ := s
  obtain ⟨i, o, aux_sym_5336, aux_sym_5555⟩ := aux_sym_8270 s h
  have aux_sym_3657 := (hμ _ ⟨_, aux_sym_5555, rfl⟩).trans e.ge
  obtain ⟨l, ψ, aux_sym_7933, l1, aux_sym_1247, -, aux_sym_2187⟩ := aux_sym_18 (fun _ => ⟨_, rfl⟩) o (aux_sym_3724 s h) (aux_sym_3724 _ aux_sym_5555) (hx s h).1 (hx _ aux_sym_5555).1 aux_sym_3657
  refine ⟨⟨_, aux_sym_5555, (aux_sym_3657.antisymm (aux_sym_302 o.φ (hx s h).1.1 (hx _ aux_sym_5555).1.1).1).trans e⟩, l, ψ, aux_sym_7933, l1.trans o.aux_sym_8621,
    fun a => ?_, ?_⟩
  · have aux_sym_9236 : aux_sym_332 o.φ * (C i).e = δ * (C s.1).e := o.aux_sym_10668
    have aux_sym_4183 := (C s.1).aux_sym_1729
    rw [aux_sym_1247 a, one_mul] at aux_sym_9236
    change (C s.1).e < (C i).e
    nlinarith
  · rintro _ ⟨c, rfl, p, a, b, v, u, w⟩
    have aux_sym_9236 : aux_decl_298 f p ≠ aux_decl_298 f s.2.2 := fun e => b (aux_sym_6603 a ((h_step_43943 s).1 h).1 e)
    obtain ⟨c', aux_sym_4183⟩ := (aux_sym_81 o.φ v).aux_lem_9818 ((hx _ aux_sym_5555).1.1.reg _ fun e =>
      aux_sym_9236 ((aux_sym_5336 v p u).eq (e ▸ ((h_step_43943 _).1 aux_sym_5555).2.1)))
    obtain ⟨c', rfl⟩ := (hx _ aux_sym_5555).1.val (aux_sym_3724 _ aux_sym_5555) (aux_sym_5336 v p u).1 aux_sym_4183
    obtain ⟨t, t0, t1⟩ := aux_sym_2187 v c c' w aux_sym_4183
    exact ⟨t, t0, c', t1, _, aux_sym_2634 a, aux_sym_9236, _, aux_sym_5336 v p u, aux_sym_4183⟩

end
end aux_sym_10004.C
