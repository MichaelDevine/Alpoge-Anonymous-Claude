import Proofs.ArtinGalois.CAlgClosureLoc6
set_option autoImplicit false

namespace ArtinGaloisNs2890.C
open PolynomialRingsNs MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def comp {N e e' : ℕ} (f : ArtinGaloisNs82 K N e) (g : ArtinGaloisNs82 K N e') : ArtinGaloisNs82 K N (e * e') :=
  ⟨fun i => aeval f.F (g.F i), fun i => (g.hom i).aeval _ f.hom, fun x h => f.matrix_linear_eq_zero_lem_812 x (congrFun
    (g.matrix_linear_eq_zero_lem_812 (fun i => aeval x (f.F i)) fun i => (comp_aeval_apply f.F (aeval x) _).symm.trans (h i)))⟩
theorem polynomial_rings_prop_lem_594 {N e e' : ℕ} {f : ArtinGaloisNs82 K N e} {g : ArtinGaloisNs82 K N e'} {X Y Z : Set (ArtinGaloisStruct14 K N)} (h : f.PolynomialRingsNs4 X Y)
    (h' : g.PolynomialRingsNs4 Y Z) : (comp f g).PolynomialRingsNs4 X Z := fun x hx => by
  obtain ⟨a, a0, a1⟩ := h x hx
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := h' _ a1
  refine ⟨b * a ^ e', mul_ne_zero matrix_linear_eq_lem_4104 (pow_ne_zero _ a0), ?_⟩
  convert mvpoly_poly_eq_lem_1986 using 1
  exact _root_.funext fun i => (mul_assoc _ _ _).trans (congrArg (b * ·) ((congrArg (a ^ e' * ·)
    (comp_aeval_apply f.F (aeval x) (g.F i))).trans (matrix_linear_eq_lem_5798 (g.hom i) a (f.arithmeticAction x)).symm))

theorem polynomial_rings_le_lem_1420 [NumberField K] {σ : Type} [Finite σ] (s₀ : σ) {q n : ℕ} (Y : σ → Set (ArtinGaloisStruct14 K 1)) (d : σ → ℕ)
    (hY : ∀ s, (Y s).Finite ∧ 0 ∉ Y s ∧ GeneralPosition n (Y s))
    (h : ∀ s, ∃ (s' : σ) (m : ℕ) (ψ : ArtinGaloisNs82 K 1 m), 0 < m ∧ m ≤ q ∧ (m = 1 → d s < d s') ∧ ψ.PolynomialRingsNs4 (Y s) (Y s')) :
    ∃ H₀ : ℝ, ∀ T, ∃ C : Chain2 K q n T, ∀ ν ≤ T, AbelianHeightsNs112 H₀ (C.Y ν) := by
  obtain ⟨B, hB⟩ := (Set.finite_range d).bddAbove
  have jump : ∀ (r : ℕ) s, B < d s + r → ∃ (s' : σ) (m : ℕ) (ψ : ArtinGaloisNs82 K 1 m), (2 ≤ m ∧ m ≤ q) ∧ ψ.PolynomialRingsNs4 (Y s) (Y s') := by
    intro r
    induction r with
    | zero => exact fun s e => absurd (hB ⟨s, rfl⟩) e.not_ge
    | succ r ih =>
      intro s e
      obtain ⟨s', m, ψ, a, b, c, p⟩ := h s
      rcases eq_or_ne m 1 with rfl | m1
      · obtain ⟨s'', m', ψ', a', p'⟩ := ih s' (by have := c rfl; omega)
        exact ⟨s'', _, comp ψ ψ', by omega, polynomial_rings_prop_lem_594 p p'⟩
      · exact ⟨s', m, ψ, by omega, p⟩
  choose IsCombinatoricsGraphLePred60 m ψ a p using fun s => jump (B + 1) s (by omega)
  obtain ⟨H, hH⟩ := ((Set.finite_iUnion fun s => (hY s).1).image ht).bddAbove
  let s : ℕ → σ := fun ν => ν.rec s₀ fun _ => IsCombinatoricsGraphLePred60
  exact ⟨H, fun T => ⟨⟨fun ν => m (s ν), fun ν => ψ (s ν), fun ν => Y (s ν), fun ν _ => a _, fun ν _ => p _,
    fun ν _ => (hY _).2.2⟩, fun ν _ x hx => ⟨fun e => (hY _).2.1 (e ▸ hx), hH ⟨x, Set.mem_iUnion.2 ⟨_, hx⟩, rfl⟩⟩⟩⟩

theorem sum_prod_eq_lem_152 [Infinite K] {n : ℕ} {Y : Set (ArtinGaloisStruct14 K 1)} (V : Finset K) (hn : n < V.card) (h : ∀ c ∈ V, ![c, 1] ∈ Y) :
    GeneralPosition n Y := by
  rintro ⟨G, m, matrixLinearDef_936, g1, g2, coreArithmeticDef_2204⟩
  have ev : ∀ c : K, (aeval ![Polynomial.X, 1] G : Polynomial K).eval c = aeval ![c, 1] G := fun c => by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
    exact congrArg (aeval · G) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ V
    (fun c hc => (ev c).trans (by_contra (coreArithmeticDef_2204 _ (h c hc))))
    ((aeval_natDegree_le (n := 1) G (g1.totalDegree_le.trans g2) _ (Fin.forall_fin_two.2 (by simp))).trans_lt (by omega))
  refine mul_ne_zero matrixLinearDef_936 (X_ne_zero 1) (MvPolynomial.funext fun y => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, Polynomial.eval_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), matrix_linear_eq_lem_5798 g1] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))

theorem tot_deg_sum_prod_exists_lem {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (G : MatrixLinearNs2040 k 2) : PolynomialRingsNs232 G →
    ∃ (r : ℕ) (C : Fin r → ArtinGaloisNs1088 k 2), ∑ i, (C i).e ≤ G.totalDegree ∧ G ∣ ∏ i, (C i).H := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, hx.dvd⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2⟩ := ih (h.polynomial_rings_eq_lem_88 (dvd_mul_left _ _))
    obtain ⟨P, h3⟩ := artin_galois_eq_of_prime_lem_122 (h.polynomial_rings_eq_lem_88 (dvd_mul_right _ _)) hp
    refine ⟨r + 1, Fin.cons P C, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, totalDegree_mul_of_isDomain hp.ne_zero ha]
      exact add_le_add (totalDegree_le_of_dvd_of_isDomain h3.dvd hp.ne_zero) h1
    · rw [Fin.prod_univ_succ]
      exact mul_dvd_mul h3.symm.dvd h2

abbrev CoreArithmeticNs226 (K : Type) [Field K] : Type := Projectivization K (Fin 3 → K)
theorem polynomial_rings_eq_lem_1100 (p q : CoreArithmeticNs226 K) (c : AlgClosureLoc6 K) (h : up p.rep = c • up q.rep) : p = q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 q.rep_nonzero
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨p.rep i / q.rep i, _root_.funext fun j => (algebraMap K (AlgClosureLoc6 K)).injective ?_⟩
  have a : algebraMap K (AlgClosureLoc6 K) (p.rep i) = c * algebraMap K _ (q.rep i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact (congrFun h j).symm
theorem polynomial_rings_eq_of_mvpoly_poly_lem_460 (x : Fin 3 → K) (A : MvPolynomial (Fin 3) K) :
    eval (up x) (map (algebraMap K (AlgClosureLoc6 K)) A) = algebraMap K _ (eval x A) := (MvPolynomial.map_eval _ x A).symm

section
variable {δ : ℕ} (f : PolynomialRingsNs582 K δ)
theorem polynomial_rings_ne_zero_lem_482 {x : Fin 3 → K} (h : x ≠ 0) : f.arithmeticAction x ≠ 0 := fun e => h (_root_.funext fun i => (map_eq_zero _).1 (congrFun
  (f.matrix_linear_eq_zero_lem_812 (up x) fun j => by rw [aeval_def, ← eval_map, polynomial_rings_eq_of_mvpoly_poly_lem_460, show eval x (f.F j) = 0 from congrFun e j, map_zero]) i))
def IsPolynomialRingsExistsPred10 (p : CoreArithmeticNs226 K) : CoreArithmeticNs226 K := .mk K _ (polynomial_rings_ne_zero_lem_482 f p.rep_nonzero)
theorem abs_le_lem_10 (p : CoreArithmeticNs226 K) (n : ℕ) : ∃ c : K, c ≠ 0 ∧ ((IsPolynomialRingsExistsPred10 f)^[n] p).rep = c • f.arithmeticAction^[n] p.rep := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K _ (polynomial_rings_ne_zero_lem_482 f ((IsPolynomialRingsExistsPred10 f)^[n] p).rep_nonzero)
    refine ⟨a * c ^ δ, mul_ne_zero a.ne_zero (pow_ne_zero _ c0), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mul_smul]
    refine ha.symm.trans (congrArg (fun u : Fin 3 → K => (a : K) • u) ?_)
    rw [e]
    exact _root_.funext fun i => matrix_linear_eq_lem_5798 (f.hom i) c _
theorem core_arithmetic_eq_lem_12122 (S : Finset (CoreArithmeticNs226 K)) (h : ∀ p ∈ S, f.ConvexMeasureNs2114 p.rep) : ∃ Z : Set (CoreArithmeticNs226 K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (IsPolynomialRingsExistsPred10 f) Z Z ∧ Set.InjOn (IsPolynomialRingsExistsPred10 f) Z ∧ ∀ p ∈ Z, f.CoreArithmeticNs228 p.rep := by
  have h1 : ∀ p ∈ S, ∃ n > 0, Function.IsPeriodicPt (IsPolynomialRingsExistsPred10 f) n p := fun p hp => by
    obtain ⟨n, c, n0, e⟩ := h p hp
    obtain ⟨a, -, e'⟩ := abs_le_lem_10 f p n
    refine ⟨n, n0, ?_⟩
    change (IsPolynomialRingsExistsPred10 f)^[n] p = p
    rw [← ((IsPolynomialRingsExistsPred10 f)^[n] p).mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' K _ _ _ p.rep_nonzero).2 ⟨a * c, by rw [e', e, mul_smul]⟩).trans p.mk_rep
  have h2 : (⋃ p ∈ S, Set.range fun n => (IsPolynomialRingsExistsPred10 f)^[n] p) ⊆ Function.periodicPts (IsPolynomialRingsExistsPred10 f) := by
    simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
    exact fun p hp m => (h1 p hp).imp fun n e => ⟨e.1, e.2.apply_iterate m⟩
  refine ⟨⋃ p ∈ S, Set.range fun n => (IsPolynomialRingsExistsPred10 f)^[n] p, S.finite_toSet.biUnion fun p hp => ?_,
    fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, fun q hq => ?_,
    (Function.bijOn_periodicPts (IsPolynomialRingsExistsPred10 f)).injOn.mono h2, fun p hp => ?_⟩
  · obtain ⟨n, n0, e⟩ := h1 p hp
    exact ((Set.finite_lt_nat n).image fun m => (IsPolynomialRingsExistsPred10 f)^[m] p).subset
      (Set.range_subset_iff.2 fun m => ⟨_, Nat.mod_lt m n0, e.iterate_mod_apply m⟩)
  · obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  · obtain ⟨n, n0, e⟩ := h2 hp
    obtain ⟨a, a0, e'⟩ := abs_le_lem_10 f p n
    rw [e.eq] at e'
    exact ⟨0, n, a⁻¹, n0, (eq_inv_smul_iff₀ a0).2 e'.symm⟩
def IsPolynomialRingsExistsPred102 (h : 0 < δ) : PolynomialRingsNs.ArtinGaloisNs82 (AlgClosureLoc6 K) 2 :=
  ⟨fun i => map (algebraMap K _) (f.F i), δ, h, fun i => (f.hom i).map _, fun y e => f.matrix_linear_eq_zero_lem_812 y fun i => by
    rw [aeval_def, ← eval_map]; exact e i⟩
theorem polynomial_rings_ne_zero_lem_392 (h : 0 < δ) (p : CoreArithmeticNs226 K) : ∃ a : AlgClosureLoc6 K, a ≠ 0 ∧ up (IsPolynomialRingsExistsPred10 f p).rep = a • (IsPolynomialRingsExistsPred102 f h).matrix_linear_exists_lem_20 (up p.rep) := by
  obtain ⟨a, a0, e⟩ := abs_le_lem_10 f p 1
  refine ⟨algebraMap K _ a, (map_ne_zero _).2 a0, _root_.funext fun i => ?_⟩
  exact (congrArg (algebraMap K (AlgClosureLoc6 K)) (congrFun e i)).trans ((map_mul _ _ _).trans
    (congrArg (_ * ·) (polynomial_rings_eq_of_mvpoly_poly_lem_460 p.rep (f.F i)).symm))
end

def ArtinGaloisNs1958 (P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2) (v : Place (AlgClosureLoc6 K) P.Φ) (p : CoreArithmeticNs226 K) : Prop := ConvexMeasureConeNs2 P v ∧ v.CoreArithmeticNs2600 P.y (up p.rep)
theorem ArtinGaloisNs1958.eq {P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2} {v : Place (AlgClosureLoc6 K) P.Φ} {p q : CoreArithmeticNs226 K} (h : ArtinGaloisNs1958 P v p) (h' : ArtinGaloisNs1958 P v q) : p = q :=
  (h'.2.convex_measure_mem_lem_14 h.2).elim (polynomial_rings_eq_lem_1100 p q)

theorem polynomial_rings_lt_lem_100 : IsCardAbsExistsPred28 := by
  intro δ hδ
  refine ⟨δ ^ 2, δ + 7, fun K _ _ f D n S hG hS hc => ?_⟩
  classical
  have δ0 : 0 < δ := by omega
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ := core_arithmetic_eq_lem_12122 f S hS
  obtain ⟨G, m, matrixLinearDef_936, g1, g2, coreArithmeticDef_2204⟩ := not_not.1 hG
  obtain ⟨artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := PolynomialRingsNs232.tot_deg_eq_lem_24 (g1.map (algebraMap K (AlgClosureLoc6 K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (AlgClosureLoc6 K)).injective)).2 matrixLinearDef_936)
  have artin_galois_eq_lem_4184 : ∀ p ∈ Z, eval (up p.rep) (map (algebraMap K (AlgClosureLoc6 K)) G) = 0 := fun p hp => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_460, show eval p.rep G = 0 from by_contra (coreArithmeticDef_2204 _ ⟨p.rep_nonzero, h_step_hyp_15942 p hp⟩), map_zero]
  obtain ⟨r, C, c1, c2⟩ := tot_deg_sum_prod_exists_lem _ artin_galois_eq_lem_10278
  generalize map (algebraMap K (AlgClosureLoc6 K)) G = G at artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 artin_galois_eq_lem_4184 c1 c2
  have coreArithmeticDef_430 : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have prod_eq_lem_196 : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).polynomial_rings_lt_lem_40
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ : ∃ N, δ * D * D ≤ N ∧ (2 * D + 3) * D * (n + 1) < N ∧ D * (N + (D ^ 2 + 1)) < S.card := by
    obtain ⟨w, hw⟩ : ∃ w, w = D + n + 1 := ⟨_, rfl⟩
    rw [← hw] at hc
    have a1 : D ≤ w := by omega
    have a2 : 0 < w ^ 3 := pow_pos (by omega) 3
    have a3 : D * D ≤ w ^ 3 := (Nat.mul_le_mul a1 a1).trans (sq w ▸ Nat.pow_le_pow_right (by omega) (by omega))
    have polynomial_rings_le_lem_1128 : (2 * D + 3) * D * (n + 1) ≤ 3 * w * w * w :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) a1) (by omega)
    refine ⟨(δ + 4) * w ^ 3, by nlinarith, by nlinarith, lt_of_le_of_lt ?_ hc⟩
    calc _ ≤ w * ((δ + 7) * w ^ 3) := Nat.mul_le_mul a1 (by nlinarith)
      _ = (δ + 7) * w ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨ArtinGaloisNs636, h_eq_hyp_7670⟩ : ∃ ArtinGaloisNs636 : (Σ i, Place (AlgClosureLoc6 K) (C i).Φ × CoreArithmeticNs226 K) → Prop, ∀ s, ArtinGaloisNs636 s ↔ s.2.2 ∈ Z ∧ ArtinGaloisNs1958 (C s.1) s.2.1 s.2.2 ∧
    ∃ t : Finset (CoreArithmeticNs226 K), N < t.card ∧ ∀ p ∈ t, p ∈ Z ∧ ∃ v, ArtinGaloisNs1958 (C s.1) v p := ⟨_, fun _ => Iff.rfl⟩
  have polynomial_rings_prop_lem_664 : ∀ s, ArtinGaloisNs636 s → CoreArithmeticNs2824 (C s.1) := fun s h => by
    obtain ⟨-, -, t, a, b⟩ := (h_eq_hyp_7670 s).1 h
    exact artin_galois_prop_of_card_lem_56 t (fun p => p.rep) (lt_of_le_of_lt ((Nat.mul_le_mul ((coreArithmeticDef_430 _).trans (Nat.le_mul_of_pos_left D δ0))
      (coreArithmeticDef_430 _)).trans n1) a) polynomial_rings_eq_lem_1100 fun p hp => (b p hp).2.imp fun _ e => e.2
  have co : ∀ s, ∃ x, ArtinGaloisNs636 s → MatrixLinearNs44 (C s.1) s.2.1 x ∧
      GeneralPosition n {y | ∃ c, y = ![c, 1] ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, ArtinGaloisNs1958 (C s.1) v p ∧ Val (C s.1) x v c} := fun s => by
    by_cases h : ArtinGaloisNs636 s
    swap
    · exact ⟨0, fun a => absurd a h⟩
    refine Exists.imp (fun _ a _ => a) ?_
    obtain ⟨-, h1, t, a, b⟩ := (h_eq_hyp_7670 s).1 h
    choose v core_arithmetic_eq_lem_15176 using fun p : t.erase s.2.2 => (b p (Finset.mem_of_mem_erase p.2)).2
    have linear_recurrence_eq_lem_486 : ∀ w ∈ Finset.univ.image v, ∃ p ∈ Z, p ≠ s.2.2 ∧ ArtinGaloisNs1958 (C s.1) w p := fun w hw => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨p, (b p (Finset.mem_of_mem_erase p.2)).1, Finset.ne_of_mem_erase p.2, core_arithmetic_eq_lem_15176 p⟩
    have linear_recurrence_eq_lem_500 : (2 * (C s.1).e + 3) * (C s.1).e * (n + 1) < (Finset.univ.image v).card := by
      rw [Finset.card_image_of_injective (f := v) _ fun p q e => Subtype.ext ((core_arithmetic_eq_lem_15176 p).eq (e ▸ core_arithmetic_eq_lem_15176 q)), Finset.card_univ,
        Fintype.card_coe]
      have := Finset.pred_card_le_card_erase (s := t) (a := s.2.2)
      have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (coreArithmeticDef_430 s.1)) 3) (coreArithmeticDef_430 s.1))
      omega
    generalize Finset.univ.image v = T at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    have linear_recurrence_eq_lem_320 : s.2.1 ∉ T := fun e => let ⟨_, _, a, b⟩ := linear_recurrence_eq_lem_486 _ e; a (b.eq h1)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt linear_recurrence_eq_lem_500)
    obtain ⟨x₀, l1, sqrtNormIntegralDef⟩ := artin_galois_exists_lem_16 (C s.1) (ne_of_mem_of_not_mem hw linear_recurrence_eq_lem_320)
    obtain ⟨x, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := artin_galois_exists_of_card_lem h1.1 l1 sqrtNormIntegralDef T linear_recurrence_eq_lem_320 (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) linear_recurrence_eq_lem_500)
      fun w hw => let ⟨_, _, _, b⟩ := linear_recurrence_eq_lem_486 w hw; b.1
    obtain ⟨V, core_arithmetic_le_lem_6338, core_arithmetic_le_lem_4034⟩ := core_arithmetic_le_lem_1308.1.ideal_mem_of_mvpoly_poly_lem core_arithmetic_le_lem_2090 T linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_500
    have core_arithmetic_le_lem_1406 : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, ArtinGaloisNs1958 (C s.1) v p ∧ Val (C s.1) x v a :=
      fun c hc => by
        obtain ⟨w, hw, e⟩ := core_arithmetic_le_lem_4034 c hc
        obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := linear_recurrence_eq_lem_486 w hw
        obtain ⟨a, rfl⟩ := core_arithmetic_le_lem_1308.val (polynomial_rings_prop_lem_664 s h) core_arithmetic_ne_zero_lem_70.1 e
        exact ⟨a, rfl, p, p1, p2, w, core_arithmetic_ne_zero_lem_70, e⟩
    choose! a a1 a2 using core_arithmetic_le_lem_1406
    refine ⟨x, core_arithmetic_le_lem_1308, sum_prod_eq_lem_152 (V.image a) ?_ fun c hc => ?_⟩
    · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
      omega
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
      exact ⟨_, rfl, a2 c' hc'⟩
  choose x hx using co
  have IsCombinatoricsGraphLePred60 : ∀ s, ArtinGaloisNs636 s → ∃ (i : Fin r) (o : Over (IsPolynomialRingsExistsPred102 f δ0) (C s.1) (C i)),
      (∀ v p, ArtinGaloisNs1958 (C s.1) v p → ArtinGaloisNs1958 (C i) (tensor_liouville_le_lem_2 o.φ v) (IsPolynomialRingsExistsPred10 f p)) ∧ ArtinGaloisNs636 ⟨i, tensor_liouville_le_lem_2 o.φ s.2.1, IsPolynomialRingsExistsPred10 f s.2.2⟩ := fun s h => by
    obtain ⟨h0, h1, t, a, b⟩ := (h_eq_hyp_7670 s).1 h
    have linear_recurrence_eq_lem_476 := (IsPolynomialRingsExistsPred102 f δ0).matrix_linear_eq_lem_4342 artin_galois_eq_lem_10278.2
    have linear_recurrence_eq_lem_486 := (((C s.1).polynomial_rings_iff_lem_186 linear_recurrence_eq_lem_476).1 (artin_galois_eq_zero_of_card_lem (C s.1) linear_recurrence_eq_lem_476 t (fun p => up p.rep) (lt_of_le_of_lt
      ((Nat.mul_le_mul (Nat.mul_le_mul_left δ (artin_galois_eq_lem_1364.le.trans g2)) (coreArithmeticDef_430 _)).trans n1) a) polynomial_rings_eq_lem_1100 fun p hp => ⟨by
        obtain ⟨c, c0, e⟩ := polynomial_rings_ne_zero_lem_392 f δ0 p
        have linear_recurrence_eq_lem_500 : aeval (up (IsPolynomialRingsExistsPred10 f p).rep) G = 0 := artin_galois_eq_lem_4184 _ (matrix_linear_mem_lem_616 (b p hp).1)
        rw [e, matrix_linear_eq_lem_5798 artin_galois_eq_lem_10278.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at linear_recurrence_eq_lem_500
        exact ((IsPolynomialRingsExistsPred102 f δ0).matrix_linear_eq_lem_7390 _ G).trans linear_recurrence_eq_lem_500,
      (b p hp).2.imp fun _ e => e.2⟩)).trans (map_dvd (IsPolynomialRingsExistsPred102 f δ0).pull c2)
    rw [map_prod] at linear_recurrence_eq_lem_486
    obtain ⟨i, -, linear_recurrence_eq_lem_500⟩ := (C s.1).prime_eq_lem_242.exists_mem_finset_dvd linear_recurrence_eq_lem_486
    obtain ⟨o⟩ := artin_galois_eq_lem_1870 _ linear_recurrence_eq_lem_500
    have linear_recurrence_eq_lem_320 : ∀ v p, ArtinGaloisNs1958 (C s.1) v p → ArtinGaloisNs1958 (C i) (tensor_liouville_le_lem_2 o.φ v) (IsPolynomialRingsExistsPred10 f p) := fun v p e => by
      obtain ⟨c, c0, e'⟩ := polynomial_rings_ne_zero_lem_392 f δ0 p
      obtain ⟨linear_recurrence_eq_lem_844, u, linear_recurrence_eq_lem_372⟩ := o.polynomial_rings_prop_lem_22 e.2
      refine ⟨e.1.tensor_liouville_le_lem_2 (fun _ => ⟨_, rfl⟩) o (polynomial_rings_prop_lem_664 s h), ?_⟩
      rw [e']
      refine ⟨smul_ne_zero c0 linear_recurrence_eq_lem_844, c • u, fun j => ?_⟩
      convert (linear_recurrence_eq_lem_372 j).smul c using 1
      rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]
    refine ⟨i, o, linear_recurrence_eq_lem_320, (h_eq_hyp_7670 _).2 ⟨matrix_linear_mem_lem_616 h0, linear_recurrence_eq_lem_320 _ _ h1, t.image (IsPolynomialRingsExistsPred10 f), ?_, fun q hq => ?_⟩⟩
    · rwa [Finset.card_image_of_injOn (polynomialRingsDef_754.mono fun p hp => (b p hp).1)]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨matrix_linear_mem_lem_616 (b p hp).1, (b p hp).2.elim fun v e => ⟨_, linear_recurrence_eq_lem_320 v p e⟩⟩
  have ne : ∃ s, ArtinGaloisNs636 s := by
    have linear_recurrence_eq_lem_486 : ∀ p : S, ∃ i, ∃ v : Place (AlgClosureLoc6 K) (C i).Φ, v.CoreArithmeticNs2600 (C i).y (up p.1.rep) := fun p => by
      have linear_recurrence_eq_lem_500 := map_dvd (eval (up p.1.rep)) c2
      rw [artin_galois_eq_lem_4184 _ (matrix_linear_ne_zero_lem_38 _ p.2), zero_dvd_iff, map_prod, Finset.prod_eq_zero_iff] at linear_recurrence_eq_lem_500
      exact linear_recurrence_eq_lem_500.imp fun i e => (C i).polynomial_rings_eq_lem_5426
        (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e.2
    choose c v core_arithmetic_eq_lem_15176 using linear_recurrence_eq_lem_486
    obtain ⟨i, linear_recurrence_eq_lem_500⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := N + (D ^ 2 + 1)) (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ prod_eq_lem_196) convexMeasureDef_106)
    have linear_recurrence_eq_lem_320 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, ArtinGaloisNs1958 (C i) w p.1
    have linear_recurrence_eq_lem_844 := card_le_lem_616 (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, ArtinGaloisNs1958 (C i) w p.1)
      (fun p => up p.1.rep) (fun p q a e => Subtype.ext (polynomial_rings_eq_lem_1100 _ _ a e)) fun p hp => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
        obtain rfl := (Finset.mem_filter.1 a).2
        by_contra e
        exact b ⟨v p, artin_galois_prop_lem_1174 (core_arithmetic_eq_lem_15176 p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, core_arithmetic_eq_lem_15176 p⟩, core_arithmetic_eq_lem_15176 p⟩
    have linear_recurrence_eq_lem_372 := Nat.pow_le_pow_left (coreArithmeticDef_430 i) 2
    obtain ⟨p, hp⟩ := Finset.card_pos.1
      (show 0 < ((Finset.univ.filter (c · = i)).filter fun p => ∃ w, ArtinGaloisNs1958 (C i) w p.1).card by omega)
    obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hp).2
    refine ⟨⟨i, w, p⟩, (h_eq_hyp_7670 _).2 ⟨matrix_linear_ne_zero_lem_38 _ p.2, hw, ((Finset.univ.filter (c · = i)).filter
      fun p => ∃ w, ArtinGaloisNs1958 (C i) w p.1).image Subtype.val, ?_, fun q hq => ?_⟩⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      exact ⟨matrix_linear_ne_zero_lem_38 _ q'.2, (Finset.mem_filter.1 hq').2⟩
  obtain ⟨μ, ⟨s₀, hs₀⟩, hμ⟩ := Int.exists_greatest_of_bdd (P := fun μ => ∃ s, ArtinGaloisNs636 s ∧ s.2.1.nat_deg_exists_lem (x s) = μ)
    ⟨0, fun _ ⟨s, a, b⟩ => b ▸ (hx s a).1.1.neg.le⟩ (ne.elim fun s a => ⟨_, s, a, rfl⟩)
  have fin : ∀ i, (⋃ p ∈ Z, {v : Place (AlgClosureLoc6 K) (C i).Φ | v.CoreArithmeticNs2600 (C i).y (up p.rep)}).Finite :=
    fun i => matrix_linear_mem_lem_1776.biUnion fun p _ => abs_eq_lem_164 _ _
  have : Finite {s // ArtinGaloisNs636 s ∧ s.2.1.nat_deg_exists_lem (x s) = μ} := (Set.finite_iUnion fun i => ((fin i).prod matrix_linear_mem_lem_1776).image
    (Sigma.mk (β := fun i => Place (AlgClosureLoc6 K) (C i).Φ × CoreArithmeticNs226 K) i)).subset fun s h =>
      let ⟨a, b, _⟩ := (h_eq_hyp_7670 s).1 h.1
      Set.mem_iUnion.2 ⟨s.1, s.2, ⟨Set.mem_biUnion a b.2, a⟩, rfl⟩
  refine polynomial_rings_le_lem_1420 (σ := {s // ArtinGaloisNs636 s ∧ s.2.1.nat_deg_exists_lem (x s) = μ}) ⟨s₀, hs₀⟩ _ (fun s => (C s.1.1).e)
    (fun s => ⟨?_, ?_, (hx s.1 s.2.1).2⟩) fun s => ?_
  · refine (((fin s.1.1).biUnion fun v _ => Set.Subsingleton.finite (s := {c | Val (C s.1.1) (x s.1) v c})
      fun c a c' b => (algebraMap K (AlgClosureLoc6 K)).injective (artin_galois_eq_lem_202 a b)).image fun c => ![c, 1]).subset ?_
    rintro _ ⟨c, rfl, p, a, -, v, b, e⟩
    exact ⟨c, Set.mem_biUnion (Set.mem_biUnion a b.2) e, rfl⟩
  · rintro ⟨c, e, -⟩
    exact zero_ne_one (congrFun e 1)
  obtain ⟨s, h, e⟩ := s
  obtain ⟨i, o, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := IsCombinatoricsGraphLePred60 s h
  have linear_recurrence_eq_lem_320 := (hμ _ ⟨_, linear_recurrence_eq_lem_500, rfl⟩).trans e.ge
  obtain ⟨l, ψ, convexMeasureDef_642, l1, sqrtNormIntegralDef, -, core_arithmetic_le_lem_1308⟩ := IsSuppAbsLePred (fun _ => ⟨_, rfl⟩) o (polynomial_rings_prop_lem_664 s h) (polynomial_rings_prop_lem_664 _ linear_recurrence_eq_lem_500) (hx s h).1 (hx _ linear_recurrence_eq_lem_500).1 linear_recurrence_eq_lem_320
  refine ⟨⟨_, linear_recurrence_eq_lem_500, (linear_recurrence_eq_lem_320.antisymm (matrix_linear_eq_lem_192 o.φ (hx s h).1.1 (hx _ linear_recurrence_eq_lem_500).1.1).1).trans e⟩, l, ψ, convexMeasureDef_642, l1.trans o.finrank_le_lem_280,
    fun a => ?_, ?_⟩
  · have linear_recurrence_eq_lem_844 : artinGaloisDef_56 o.φ * (C i).e = δ * (C s.1).e := o.polynomial_rings_eq_lem_7218
    have linear_recurrence_eq_lem_372 := (C s.1).polynomial_rings_lt_lem_40
    rw [sqrtNormIntegralDef a, one_mul] at linear_recurrence_eq_lem_844
    change (C s.1).e < (C i).e
    nlinarith
  · rintro _ ⟨c, rfl, p, a, b, v, u, w⟩
    have linear_recurrence_eq_lem_844 : IsPolynomialRingsExistsPred10 f p ≠ IsPolynomialRingsExistsPred10 f s.2.2 := fun e => b (polynomialRingsDef_754 a ((h_eq_hyp_7670 s).1 h).1 e)
    obtain ⟨c', linear_recurrence_eq_lem_372⟩ := (tensor_liouville_le_lem_2 o.φ v).abelian_heights_prop_of_mvpoly_poly_lem_34 ((hx _ linear_recurrence_eq_lem_500).1.1.reg _ fun e =>
      linear_recurrence_eq_lem_844 ((linear_recurrence_eq_lem_486 v p u).eq (e ▸ ((h_eq_hyp_7670 _).1 linear_recurrence_eq_lem_500).2.1)))
    obtain ⟨c', rfl⟩ := (hx _ linear_recurrence_eq_lem_500).1.val (polynomial_rings_prop_lem_664 _ linear_recurrence_eq_lem_500) (linear_recurrence_eq_lem_486 v p u).1 linear_recurrence_eq_lem_372
    obtain ⟨t, t0, t1⟩ := core_arithmetic_le_lem_1308 v c c' w linear_recurrence_eq_lem_372
    exact ⟨t, t0, c', t1, _, matrix_linear_mem_lem_616 a, linear_recurrence_eq_lem_844, _, linear_recurrence_eq_lem_486 v p u, linear_recurrence_eq_lem_372⟩

end
end ArtinGaloisNs2890.C
