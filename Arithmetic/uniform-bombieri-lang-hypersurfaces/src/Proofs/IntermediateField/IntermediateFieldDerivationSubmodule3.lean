import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe12

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs1228
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set Filter Module
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
def H (n m : ℕ) : Prop := auxDef_959 fun k K _ _ _ => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → AuxNs360 k K → Algebra.trdeg k K = n → auxDef_13048 k K → AuxNs34 k K m
theorem aux_sym_7381 (sub : auxDef_6731) (aux_sym_1193 : auxDef_3595) (tow : auxDef_1890) [CharZero k] [IsScalarTower k F K] [Algebra aux_sym_7787 k] (q : AuxNs15 aux_sym_7787 k) {z : σ → K} (f : AuxStruct153 z D)
    (aux_sym_3824 : AuxNs360 k K) (gt : auxDef_13048 k K) (g : AuxNs360 F K) {d μ m : ℕ} (m0 : 0 < m) (h : H d m) (e : Algebra.trdeg F K = d) (B : aux_sym_8115 F D μ) :
    AuxNs34 k K (2 * μ + 2) ∨ AuxStruct291 F D d ((2 * μ + 2) * m * d + 1) := by
  obtain ⟨w, aux_sym_6643, N, aux_sym_3759, h_step_28287, B⟩ := B
  letI : Algebra aux_sym_7787 F := ((algebraMap k F).comp (algebraMap aux_sym_7787 k)).toAlgebra
  haveI : IsScalarTower aux_sym_7787 k F := .of_algebraMap_eq fun _ => rfl
  have := aux_sym_7755 k F
  have T := tow k F K q f.fg aux_sym_3824 σ z D (2 * μ + 1) w f aux_sym_6643 (aux_lem_19508 (((aux_sym_1193 k F K _ N).2 B).1 (2 * μ + 1) _ (by nlinarith)) (aux_sym_10847 _ _))
  rcases d.eq_zero_or_pos with rfl | d0
  · refine .inl (T.1 fun x => ?_)
    have : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.1 (by simpa using e)
    exact IntermediateField.mem_bot.1 (g x (this.isAlgebraic x))
  · have aux_sym_10862 : auxDef_13048 F K := sub k F K K (.id k K) gt (AuxNs15.top F f.fg)
      ⟨fun x => isAlgebraic_algebraMap (⟨x, subset_adjoin F _ ⟨x, rfl⟩⟩ : adjoin F (range (AlgHom.id k K)))⟩
    obtain ⟨u, hu⟩ := T.2 gt m m0 d (h F K (q.trans (aux_lem_7814 B)) g e aux_sym_10862) e
    refine .inr ⟨_, w * (u + 1), by positivity, ?_, lt_of_lt_of_le ?_ (hu (d * (u + 1)))⟩
    · have : u ≤ w * (u + 1) := by nlinarith
      calc _ = (2 * μ + 2) * m * d * (w * (u + 1)) + u := by ring
        _ ≤ (2 * μ + 2) * m * d * (w * (u + 1)) + w * (u + 1) := Nat.add_le_add_left this _
        _ = _ := by ring
    · rw [mul_left_comm]
      exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d0.ne').trans_le (aux_sym_78 _ _)
end
theorem aux_sym_9406 (sub : auxDef_6731) (box : intermediateFieldFinrankSubmoduleDef_2) (aux_sym_1193 : auxDef_3595) (aux_sym_8551 : auxDef_13503) (tow : auxDef_1890) (n m : ℕ) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∃ C, ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra aux_sym_7787 k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), AuxNs15 aux_sym_7787 k → AuxStruct153 z D → AuxNs360 k K → auxDef_13048 k K →
    AuxNs360 F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, aux_sym_8115 F D μ → AuxStruct291 F D d μ → ∃ l > 0, l ≤ C * μ ∧ AuxNs34 k K l := by
  obtain ⟨c, hc⟩ := aux_sym_6716 box aux_sym_1193 aux_sym_8551 n
  induction s with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero⟩
  | succ s ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a, a = 1 + 2 * c := ⟨_, rfl⟩
    refine ⟨2 * a + 2 + C * ((2 * a + 2) * m * n + 1 + a), fun k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f aux_sym_3824 gt g d aux_sym_4711 aux_sym_9054 e μ aux_sym_3731 B L => ?_⟩
    obtain ⟨E, aux_sym_4126, ⟨d', aux_sym_4684, e'⟩, B'⟩ := hc k F K σ z D f gt g d μ aux_sym_9054 e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : aux_sym_8115 E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases aux_sym_7381 sub aux_sym_1193 tow q f aux_sym_3824 gt aux_sym_4126 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), r⟩
    · obtain ⟨l, aux_sym_7933, t, r⟩ := hC k E K σ z D q f aux_sym_3824 gt aux_sym_4126 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le aux_sym_3731 (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, aux_sym_7933, t.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), r⟩
theorem aux_lem_15343 : aux_sym_9017.auxDef_13306 := fun aux_sym_7649 sub box aux_sym_1193 aux_sym_8551 tow aux_sym_5256 aux_sym_5190 n => by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ d < n, H d m := by
    choose! M M0 hM using ih
    have p := Finset.prod_pos fun d (h : d ∈ Finset.range n) => M0 d (Finset.mem_range.1 h)
    exact ⟨_, p, fun d h k K _ _ _ _ _ a b c e => aux_lem_19916 aux_sym_8551 (hM d h k K a b c e) (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)) p⟩
  obtain ⟨C, hC⟩ := aux_sym_9406 sub box aux_sym_1193 aux_sym_8551 tow n m m0 hm (n + 1)
  obtain ⟨t, ht'⟩ : ∃ t, t = 2 * (C + 1) * ((n + 1) * (n + 3)) := ⟨_, rfl⟩
  have t0 : 0 < t := by subst ht'; positivity
  obtain ⟨m₁, m1, h₁⟩ := aux_sym_5190 n ((n + 1) * t ^ n)
  have pos : 0 < m₁ * (2 * C).factorial := by positivity
  refine ⟨_, pos, fun k K _ _ _ _ _ q g e gt => ?_⟩
  have ex : ∃ l, 0 < l ∧ AuxNs34 k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (aux_sym_7649 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (aux_sym_8551 k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (aux_sym_8551 k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨aux_sym_7933, lv⟩, aux_sym_6281⟩ : ∃ l, (0 < l ∧ AuxNs34 k K l) ∧ ∀ l', 0 < l' ∧ AuxNs34 k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := id lv
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := aux_sym_168 _ (aux_sym_5256 k K f.fg σ z D f q l u u0 hu)
  rw [hc] at hr hs
  have a : u ∈ aux_sym_4644 D l := aux_iff_lem_279.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (aux_le_lem_338 _ _))
  have b : ∀ i, z i * u ∈ aux_sym_4644 D l := fun i => aux_iff_lem_279.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (aux_le_lem_7029 _ _ i) (aux_lt_lem_574 _ _).le)
  let ε := (Fintype.equivFinOfCardEq hc).symm
  rcases aux_sym_4293 (Fin.cons (r / s) (z ∘ ε) : Fin (n + 1) → K) _ _ (aux_sym_8551 k K f.fg σ z D f _).1 (t ^ n) _ (mul_ne_zero u0 s0) (aux_sym_964 a hs) (fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact aux_sym_964 a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact aux_sym_964 (b _) hs) (aux_sym_10847 _ _) with p | p <;> rw [Fintype.card_fin] at p
  · have v := Nat.lt_mul_div_succ l (show 0 < 2 * (C + 1) by positivity)
    have v' := Nat.mul_div_le l (2 * (C + 1))
    generalize l / (2 * (C + 1)) = Q at v v'
    obtain ⟨l', p0, p1, p2⟩ := hC k k K σ z D q f g gt g n n.lt_succ_self le_rfl e (Q + 1) Q.succ_pos
      ⟨l, aux_sym_7933, l, aux_sym_7933, Nat.le_mul_of_pos_left _ Q.succ_pos, (aux_sym_1193 k k K _ l).1 fun h => u0 (by simpa [h] using a)⟩
      ⟨(n + 1) * t ^ n * (l + ((n + 1) * l + 1)), t ^ (n + 1), by positivity, by
        have y : l + ((n + 1) * l + 1) ≤ (n + 3) * l := by nlinarith
        calc _ ≤ (n + 1) * t ^ n * ((n + 3) * (2 * (C + 1) * (Q + 1))) := by gcongr; exact y.trans (by gcongr)
          _ = (Q + 1) * (t ^ n * (2 * (C + 1) * ((n + 1) * (n + 3)))) := by ring
          _ = _ := by rw [← ht', ← _root_.pow_succ], by
        rw [aux_sym_332, span_eq, ← pow_mul, mul_comm (n + 1) n, pow_mul]
        exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) n.succ_ne_zero).trans_le p⟩
    have := (aux_sym_6281 l' ⟨p0, p2⟩).trans p1
    exact aux_lem_19916 aux_sym_8551 lv ((Nat.dvd_factorial aux_sym_7933 (by nlinarith)).mul_left _) pos
  · refine aux_lem_19916 aux_sym_8551 (h₁ k K _ ?_ e g p gt) (dvd_mul_right _ _) pos
    rw [Fin.range_cons, ε.surjective.range_comp, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
end aux_sym_9017.AuxNs1228
