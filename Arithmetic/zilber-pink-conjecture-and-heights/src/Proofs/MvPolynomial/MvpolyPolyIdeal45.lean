import Proofs.MvPolynomial.MvpolyPolyIdeal50
import Proofs.Derivation.DerivationMvpolyPolyEq46
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_5200
open aux_sym_4504 aux_sym_4504.aux_sym_5200 Polynomial
open MvPowerSeries (constantCoeff)
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {W : Type} [CommRing W] {U : aux_sym_8950 p W m}

variable (U) in
def aux_sym_2118 (θ : U.S →+* aux_sym_4890 m W) : Prop := U.aux_sym_2678 (constantCoeff.comp θ) θ
variable (U) in
def aux_sym_8606 (𝓡 : (U.S →+* aux_sym_4890 m W) → aux_sym_4890 m W → Prop) : Prop := ∃ (h : U.S) (V : aux_sym_8950 p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ aux_sym_10576 U V π ∧ ∀ θ u, 𝓡 θ u → aux_sym_2118 U θ → IsUnit (θ h) → ∃ θ' : V.S →+* aux_sym_4890 m W, θ'.comp π = θ ∧ θ' y = u
variable {𝓡 : (U.S →+* aux_sym_4890 m W) → aux_sym_4890 m W → Prop}

theorem aux_sym_2118.aux_decl_279 (e2 : auxDef_13114) (w : aux_sym_4396 p W) (d : U.aux_sym_9049) {θ} (h : aux_sym_2118 U θ) : aux_sym_305 p θ := fun a ha => by
  obtain ⟨s, s1, s2⟩ := (e2 p W m U w _ (show (constantCoeff.comp θ).comp U.j = _ by
    rw [RingHom.comp_assoc, h.1]; exact MvPowerSeries.constantCoeff_comp_C)).2 θ h a 0
    (Ideal.span_mono (by simp) (mem_span_singleton.2 ha))
  obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.1 s2
  by_contra h
  refine aux_lem_3880 d (a := s) (fun h' => aux_lem_26344 w.2.2.1.isPrime ?_) h ⟨x, by linear_combination -e⟩
  have := map_dvd (constantCoeff.comp θ) h'
  rw [map_natCast] at this
  exact this.trans s1.dvd

theorem aux_sym_8606.aux_lem_9 (d : U.aux_sym_9049) {α : Type} {s : Set α} (hs : s.Finite) (𝓢 : α → (U.S →+* aux_sym_4890 m W) → aux_sym_4890 m W → Prop)
    (h : ∀ a ∈ s, aux_sym_8606 U (𝓢 a)) (c : ∀ θ u, 𝓡 θ u → aux_sym_2118 U θ → ∃ a ∈ s, 𝓢 a θ u) : aux_sym_8606 U 𝓡 := by
  haveI := hs.fintype
  choose g V π y h1 h2 h3 using fun a : s => h a a.2
  refine ⟨∏ a, g a, aux_decl_151 V, RingHom.pi π, y, Finset.prod_induction _ (fun x => ¬ (p : U.S) ∣ x) (fun _ _ => aux_lem_3880 d) (aux_lem_26344 d)
    fun a _ => h1 a, ⟨RingHom.ext fun x => funext fun a => RingHom.congr_fun (h2 a).1 x, fun i => funext fun a => (h2 a).2 i⟩,
    fun θ u a b e => ?_⟩
  obtain ⟨i, hi, a⟩ := c θ u a b
  obtain ⟨θ', e1, e2⟩ := h3 ⟨i, hi⟩ θ u a b (isUnit_of_dvd_unit (map_dvd θ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) e)
  exact ⟨θ'.comp (Pi.evalRingHom (fun a => (V a).S) ⟨i, hi⟩), e1, e2⟩

theorem aux_sym_8606.pull (w : aux_sym_4396 p W) (d : U.aux_sym_9049) {V : aux_sym_8950 p W m} {π} (hm : aux_sym_10576 U V π) {h : U.S} (h0 : ¬ (p : U.S) ∣ h)
    (aux_sym_10648 : ∀ b, ¬ (p : V.S) ∣ b → ∃ a c, ¬ (p : U.S) ∣ a ∧ (p : V.S) ∣ π a - b * c) {𝓢} (g : aux_sym_8606 V 𝓢)
    (c : ∀ θ u, 𝓡 θ u → IsUnit (θ h) → ∃ θ' : V.S →+* aux_sym_4890 m W, θ'.comp π = θ ∧ 𝓢 θ' u) : aux_sym_8606 U 𝓡 := by
  obtain ⟨b, V', π', y, h1, h2, h3⟩ := g
  obtain ⟨a, x, a0, e⟩ := aux_sym_10648 b h1
  refine ⟨h * a, V', π'.comp π, y, aux_lem_3880 d h0 a0, aux_lem_31089 hm h2, fun θ u r X un => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at un
  obtain ⟨θ', rfl, r'⟩ := c θ u r un.1
  replace e := map_dvd θ' e
  rw [map_natCast, map_sub, map_mul] at e
  obtain ⟨h_step_28066, rfl, e2⟩ := h3 θ' u r' ⟨by rw [← hm.1]; exact X.1, rfl, fun i => by rw [← hm.2]; exact X.2.2 i⟩
    (isUnit_of_mul_isUnit_left (aux_sym_9398 (aux_sym_287 w.2.1).2 un.2 e))
  exact ⟨h_step_28066, rfl, e2⟩

def aux_sym_9152 (N : ℕ) (P : U.S[X]) (y : U.S) (n : ℕ) (θ : U.S →+* aux_sym_4890 m W) (u : aux_sym_4890 m W) : Prop :=
  P.eval₂ θ u = 0 ∧ ¬ (p : aux_sym_4890 m W) ^ N ∣ P.derivative.eval₂ θ u ∧ (p : aux_sym_4890 m W) ^ n ∣ u - θ y

variable (el : aux_sym_8539) (ex : aux_sym_9697) (e1 : auxDef_12116) (e2 : auxDef_13114) (w : aux_sym_4396 p W) (d : U.aux_sym_9049)

include e1 e2 w d in
theorem aux_sym_363 (N : ℕ) (P : U.S[X]) (y : U.S) : aux_sym_8606 U (aux_sym_9152 N P y N) := by
  by_cases h : ∃ θ u, aux_sym_9152 N P y N θ u ∧ aux_sym_2118 U θ
  swap
  · exact .aux_lem_9 d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) fun θ u a b => (h ⟨θ, u, a, b⟩).elim
  obtain ⟨aux_sym_10320, u₀, ⟨a1, a2, a3⟩, aux_sym_6438⟩ := h
  have aux_sym_2382 : AuxNs4262 p (aux_sym_4890 m W) := aux_sym_287 w.2.1
  have n1 : ¬ (p : U.S) ^ N ∣ P.derivative.eval y := fun e => a2 (by
    have a := map_dvd aux_sym_10320 e
    have b := a3.trans (sub_dvd_eval_sub u₀ (aux_sym_10320 y) (P.derivative.map aux_sym_10320))
    rw [eval_map, eval_map, eval₂_hom] at b
    rw [map_pow, map_natCast] at a
    simpa using dvd_add a b)
  obtain ⟨a, c, hc, c0⟩ := aux_eq_lem_11858 ⟨N, n1⟩
  obtain ⟨r, rfl⟩ : ∃ r, N = a + r + 1 := Nat.exists_eq_add_of_lt (not_le.1 fun e => n1 (hc ▸ (pow_dvd_pow _ e).mul_right c))
  obtain ⟨H, hH⟩ := binomExpansion (P.map C) (C y) (C ((p : U.S) ^ (a + r + 1)) * X)
  have T : ∀ (θ : U.S →+* aux_sym_4890 m W) v, P.eval₂ θ (θ y + p ^ (a + r + 1) * v) = θ (P.eval y) +
      p ^ (a + (a + r + 1)) * (θ c * v + p * (C ((p : U.S) ^ r) * H * X ^ 2).eval₂ θ v) := fun θ v => by
    have := congrArg (eval₂ θ v) hH
    rw [derivative_map, eval_map, eval_map, eval_map, eval₂_hom, eval₂_hom, hc, ← comp, eval₂_comp] at this
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] at this ⊢
    simp only [map_mul, map_pow, map_natCast] at this ⊢
    linear_combination this
  generalize C ((p : U.S) ^ r) * H * X ^ 2 = Q at T
  obtain ⟨b, hb⟩ : (p : U.S) ^ (a + (a + r + 1)) ∣ P.eval y := of_ring_hom_lem_99 (aux_sym_6438.aux_decl_279 e2 w d) aux_sym_2382.1 _ (by
    obtain ⟨v, e⟩ := a3
    rw [sub_eq_iff_eq_add'.1 e, T, add_eq_zero_iff_eq_neg] at a1
    rw [a1, dvd_neg]; exact dvd_mul_right _ _)
  obtain ⟨V, π, hm, un, -, -, hV⟩ := (e1 p W m U w).2.2.2.2.1 c
  obtain ⟨c', hc'⟩ := un.exists_right_inv
  obtain ⟨v₀, aux_sym_6589⟩ := aux_lem_32468 V.pad.2 (fun (v : Unit → V.S) _ => -c' * (π b + p * Q.eval₂ π (v ()))) fun k v v' z _ => by
    have := (aux_iff_lem_996.1 (z ())).trans (sub_dvd_eval_sub _ _ (Q.map π))
    rw [eval_map, eval_map] at this
    rw [aux_iff_lem_996, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact (mul_dvd_mul_left _ this).mul_left _
  refine ⟨c, V, π, π y + p ^ (a + r + 1) * v₀ (), c0, hm, ?_⟩
  rintro θ u ⟨aux_sym_8407, -, v, e⟩ - un
  obtain ⟨θ', rfl, -⟩ := hV _ θ aux_sym_2382.2 un
  refine ⟨θ', rfl, ?_⟩
  rw [sub_eq_iff_eq_add'.1 e] at aux_sym_8407 ⊢
  rw [T, hb, map_mul, map_pow, map_natCast, ← mul_add, (aux_sym_2382.1.pow _).left.mul_left_eq_zero_iff] at aux_sym_8407
  have aux_sym_6691 := congrArg θ' (congrFun aux_sym_6589 ())
  have aux_sym_5404 := congrArg θ' hc'
  simp only [map_mul, map_add, map_neg, map_natCast, map_pow, hom_eval₂, map_one, RingHom.comp_apply] at aux_sym_8407 aux_sym_6691 aux_sym_5404 un ⊢
  obtain ⟨s, hs⟩ := sub_dvd_eval_sub (θ' (v₀ ())) v (Q.map (θ'.comp π))
  rw [eval_map, eval_map] at hs
  have aux_sym_9087 : IsUnit (θ' (π c) + p * s) := aux_sym_9398 aux_sym_2382.2 un ⟨-s, by ring⟩
  rw [sub_eq_zero.1 (aux_sym_9087.mul_right_eq_zero.1 (show _ * (θ' (v₀ ()) - v) = 0 by
    linear_combination -aux_sym_8407 - p * hs - θ' (π c) * aux_sym_6691 - (θ' (π b) + p * eval₂ (θ'.comp π) (θ' (v₀ ())) Q) * aux_sym_5404))]

include el ex e1 e2 w d in
theorem aux_sym_302 (N n : ℕ) (ih : ∀ V : aux_sym_8950 p W m, V.aux_sym_9049 → ∀ P y, aux_sym_8606 V (aux_sym_9152 N P y (n + 1))) (P : U.S[X]) (y : U.S) :
    aux_sym_8606 U (aux_sym_9152 N P y n) := by
  have aux_sym_2382 : AuxNs4262 p (aux_sym_4890 m W) := aux_sym_287 w.2.1
  set Q := P.comp (C y + C ((p : U.S) ^ n) * X) with hQ
  have ev : ∀ (F : U.S[X]) (θ : U.S →+* aux_sym_4890 m W) v, (F.comp (C y + C ((p : U.S) ^ n) * X)).eval₂ θ v =
      F.eval₂ θ (θ y + p ^ n * v) := fun F θ v => by
    rw [eval₂_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, map_pow, map_natCast]
  by_cases aux_sym_9284 : Q = 0
  · refine .aux_lem_9 d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) ?_
    rintro θ u ⟨-, a, v, e⟩ -
    have := congrArg (fun F => (derivative F).eval₂ θ v) aux_sym_9284
    simp only [hQ, derivative_comp, derivative_add, derivative_C, derivative_C_mul_X, zero_add, eval₂_mul, eval₂_C, ev,
      derivative_zero, eval₂_zero] at this
    rw [map_pow, map_natCast, (aux_sym_2382.1.pow _).left.mul_left_eq_zero_iff, ← sub_eq_iff_eq_add'.1 e] at this
    exact (a (this ▸ dvd_zero _)).elim
  obtain ⟨a, Q₁, h1, h2⟩ := aux_eq_lem_11858 (π := C (p : U.S)) (x := Q) ((aux_lem_28161 U.pad (leadingCoeff_ne_zero.2 aux_sym_9284)).imp fun k h e =>
    h (by rw [← C_pow, C_dvd_iff_dvd_coeff] at e; exact e _))
  obtain ⟨k, _, _, _, q, hq⟩ := aux_sym_81 w
  haveI := Fact.mk w.1
  haveI := (e1 p W m U w).1
  haveI : IsDomain (aux_sym_4890 m k) := NoZeroDivisors.to_isDomain _
  have ρ := hq.aux_sym_5695 (m := m)
  have aux_sym_4884 : Q₁.map (aux_sym_3042 p _) ≠ 0 := fun e => h2 ((C_dvd_iff_dvd_coeff _ _).2 fun i => (aux_lem_17864.2 _).1 (by
    rw [← coeff_map, e, coeff_zero]))
  refine .aux_lem_9 d (s := {I : Ideal (U.S ⧸ aux_sym_6695 p U.S)[X] | (I.IsPrime ∧ Q₁.map (aux_sym_3042 p _) ∈ I ∧ ∀ c, C c ∈ I → c = 0) ∧ ∃ G ∈ I, derivative G ∉ I})
    ((poly_ideal_eq_zero_lem aux_sym_4884).subset fun I h => h.1) (fun I θ u => aux_sym_9152 N P y n θ u ∧ ∃ (v : _) (g : U.S ⧸ aux_sym_6695 p U.S →+* aux_sym_4890 m k), u = θ y + p ^ n * v ∧
      g.comp (aux_sym_3042 p _) = (MvPowerSeries.map q).comp θ ∧ ∀ r ∈ I, r.eval₂ g (MvPowerSeries.map q v) = 0) ?_ fun θ u r X => ?_
  · rintro I ⟨⟨_, -, aux_sym_4725⟩, G, aux_sym_5959, aux_sym_6145⟩
    obtain ⟨T, _, _, f, x, s, f1, s0, f2, aux_sym_2616⟩ := ring_hom_eval_ne_zero_of_poly_lem aux_sym_4725 aux_sym_5959 aux_sym_6145
    obtain ⟨B, _, i, t, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := ex p _ T f U.pad.1 f1
    have ht : aux_sym_6687 p t := ⟨aux_sym_6691, fun x => by rw [← RingHom.mem_ker, aux_sym_5404, mem_span_singleton]⟩
    have aux_sym_4369 : AuxNs2954 p i := (ring_hom_iff_lem_2 aux_lem_17864 ht).2 ⟨f, f1, aux_sym_9087.symm⟩
    obtain ⟨x, rfl⟩ := aux_sym_6691 x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine .pull w d (V := ext U i aux_sym_8407 aux_sym_4369) (π := i) ⟨rfl, fun _ => rfl⟩ (mt (aux_lem_17864.2 s).2 s0) (fun (b : B) aux_sym_3389 => ?_)
      (ih _ (show (aux_sym_6695 p B).IsPrime from aux_sym_5404 ▸ RingHom.ker_isPrime t) (P.map i) (i y + (p : B) ^ n * x)) ?_
    · obtain ⟨a, a0, c, e⟩ := f2 _ (mt (ht.2 b).1 aux_sym_3389)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c, rfl⟩ := aux_sym_6691 c
      exact ⟨a, c, mt (aux_lem_17864.2 a).2 a0, ht.eq.1 ((RingHom.congr_fun aux_sym_9087 a).trans (e.trans (map_mul t _ _).symm))⟩
    · rintro θ _ ⟨⟨r1, r2, -⟩, v, g, rfl, g1, g2⟩ un
      obtain ⟨g', rfl, aux_sym_10718⟩ := aux_sym_2616 _ g _ ((RingHom.congr_fun g1 s).symm ▸ un.map (MvPowerSeries.map q) :) g2
      obtain ⟨θ', t1, rfl⟩ := aux_sym_1275 el w.1 aux_sym_8407 aux_sym_4369 aux_sym_2382.2 ρ θ (g'.comp t) (by rw [RingHom.comp_assoc, aux_sym_9087]; exact g1)
      refine ⟨θ', rfl, (eval₂_map i θ' _).trans r1, fun e => r2 ?_, ?_⟩
      · rw [← eval₂_map, ← derivative_map]; exact e
      · show _ ∣ θ' (i y) + _ - θ' (i y + (p : B) ^ n * x)
        rw [map_add, map_mul, map_pow, map_natCast, add_sub_add_left_eq_sub, ← mul_sub, pow_succ]
        exact mul_dvd_mul_left _ (ρ.eq.1 (aux_sym_10718.symm.trans (RingHom.congr_fun t1 x).symm))
  · obtain ⟨v, e⟩ := r.2.2
    rw [sub_eq_iff_eq_add'] at e
    obtain ⟨g, g1⟩ := (aux_lem_17864 (p := p)).aux_sym_111 ((MvPowerSeries.map q).comp θ) ρ.aux_sym_256
    have z : (Q₁.map (aux_sym_3042 p _)).eval₂ g (MvPowerSeries.map q v) = 0 := by
      have := r.1
      rw [e, ← ev, ← hQ, h1, eval₂_mul, eval₂_pow, eval₂_C, map_natCast, (aux_sym_2382.1.pow _).left.mul_left_eq_zero_iff] at this
      rw [eval₂_map, g1, ← hom_eval₂, this, map_zero]
    refine ⟨RingHom.ker (eval₂RingHom g (MvPowerSeries.map q v)), ⟨⟨RingHom.ker_isPrime _, z, fun c h => ?_⟩, ?_⟩,
      r, v, g, e, g1, fun _ h => h⟩
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (aux_lem_17864.2 c).2 (X.aux_decl_279 e2 w d c ((ρ.2 _).1 ((RingHom.congr_fun g1 c).symm.trans ((eval₂_C g (MvPowerSeries.map q v)).symm.trans h))))
    · obtain ⟨f, f1, f2⟩ := (ring_hom_iff_lem_2 hq.aux_sym_5331 aux_lem_17864).1 U.aux_sym_4369
      have aux_sym_2616 : ∀ x, g (f (MvPolynomial.map q x)) = MvPowerSeries.map q (θ (MvPolynomial.eval₂Hom U.j U.t x)) := fun x =>
        (congrArg g (RingHom.congr_fun f2 x)).trans (RingHom.congr_fun g1 _)
      obtain ⟨P₀, P0, hP⟩ := poly_eval_ne_zero_of_ring_hom_lem_3 f1 g _ aux_sym_4884 z
      obtain ⟨G, aux_sym_10825, G2⟩ := mvpoly_poly_ne_zero_of_ring_hom_lem_2 (p := p) (MvPowerSeries.pderiv (R := k)) (fun i => g (f (.X i))) (fun i j => by
        rw [← MvPolynomial.map_X q, aux_sym_2616, MvPolynomial.eval₂Hom_X', X.2.2, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X,
          map_add, MvPowerSeries.pderiv_C, zero_add, MvPowerSeries.pderiv_X, Pi.single_apply]
        simp only [eq_comm]) _ (g.comp f) (fun c => by
        obtain ⟨c, rfl⟩ := hq.1 c
        rw [RingHom.comp_apply, ← MvPolynomial.map_C q, aux_sym_2616, MvPolynomial.eval₂Hom_C,
          show θ (U.j c) = MvPowerSeries.C c from RingHom.congr_fun X.1 c, MvPowerSeries.map_C]; rfl) (fun _ => rfl) P0 hP
      exact ⟨G.map f, (eval₂_map f g _).trans aux_sym_10825, fun h => G2 (by rw [← eval₂_map, ← derivative_map]; exact h)⟩

include el ex e1 e2 in
theorem aux_sym_5818 : auxDef_7142 := fun p W _ m U w d P P0 => by
  have aux_sym_2382 : AuxNs4262 p (aux_sym_4890 m W) := aux_sym_287 w.2.1
  have all : ∀ N j n, n + j = N → ∀ V : aux_sym_8950 p W m, V.aux_sym_9049 → ∀ P y, aux_sym_8606 V (aux_sym_9152 N P y n) := fun N j => by
    induction j with
    | zero => rintro n rfl V d; exact aux_sym_363 e1 e2 w d n
    | succ j ih => exact fun n e V d => aux_sym_302 el ex e1 e2 w d N n (ih (n + 1) (by omega))
  haveI := aux_sym_94 U.pad d
  haveI := aux_sym_94 w.2.1 w.2.2.1.isPrime
  haveI : IsDomain (aux_sym_4890 m W) := NoZeroDivisors.to_isDomain _
  haveI := (e1 p W m U w).1
  haveI : CharZero U.S := charZero_of_inj_zero fun n hn => by_contra fun n0 => by
    rw [← Nat.ordProj_mul_ordCompl_eq_self n p, Nat.cast_mul, Nat.cast_pow, (U.pad.1.pow _).left.mul_left_eq_zero_iff] at hn
    have := (Nat.coprime_ordCompl w.1 n0).cast (R := U.S)
    rw [hn, isCoprime_zero_right] at this
    exact aux_lem_26344 d this.dvd
  obtain ⟨h, V, π, y, a, b, c⟩ : aux_sym_8606 U fun θ u => P.eval₂ θ u = 0 := by
    refine .aux_lem_9 d (poly_ideal_eq_zero_lem P0) (fun I θ u => ∀ r ∈ I, r.eval₂ θ u = 0) ?_ fun θ u r X =>
      ⟨RingHom.ker (eval₂RingHom θ u), ⟨RingHom.ker_isPrime _, r, fun c h => aux_lem_465 U.pad.2 fun k => aux_iff_lem_996.2
        (of_ring_hom_lem_99 (X.aux_decl_279 e2 w d) aux_sym_2382.1 k (by rw [(eval₂_C θ u).symm.trans h]; exact dvd_zero _))⟩, fun _ h => h⟩
    rintro I ⟨_, aux_sym_7635, aux_sym_4725⟩
    obtain ⟨G, g1, g2⟩ := aux_lem_29915 aux_sym_4725 P0 aux_sym_7635
    obtain ⟨c, c0, b, e⟩ := ideal_ne_zero_of_poly_lem P0 aux_sym_7635 (mt Ideal.Quotient.eq_zero_iff_mem.1 g2)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq] at e
    obtain ⟨N, hN⟩ := aux_lem_28161 U.pad c0
    refine .aux_lem_9 d (Set.finite_singleton ()) (fun _ => aux_sym_9152 N G 0 0) (fun _ _ => all N N 0 (zero_add N) U d G 0) fun θ u r X =>
      ⟨(), rfl, r G g1, fun h => hN (of_ring_hom_lem_99 (X.aux_decl_279 e2 w d) aux_sym_2382.1 N ?_), by simp⟩
    have := r _ e
    rw [eval₂_sub, eval₂_C, eval₂_mul, sub_eq_zero] at this
    exact this ▸ h.mul_right _
  refine ⟨h, V, π, y, a, b, fun z _ un θ u e r => ?_⟩
  obtain rfl := e.2.1
  exact c θ u r e (MvPowerSeries.isUnit_iff_constantCoeff.2 un)

end aux_sym_6671.aux_sym_6390.aux_sym_5200
