import Proofs.Derivation.DerivationMvpolyPolyDefs5
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq20
import Proofs.Derivation.DerivationMvpolyMatrixIff6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718
open Matrix Finset aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_5162 aux_sym_6671.aux_sym_5162.aux_sym_5200 aux_sym_6671.aux_sym_4504.aux_sym_6424 MvPowerSeries

def Q (m : ℕ) (B : ℝ) (j : ℕ) : ℂ → Prop := aux_sym_7169 ((2 * m + 3) ^ j * B)
theorem aux_lem_33139 {m : ℕ} {B : ℝ} (h : m + 1 ≤ B) : AuxNs1737 m (Q m B) := by
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have l : ∀ j : ℕ, B ≤ (2 * m + 3) ^ j * B := fun j => le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
  have up : ∀ {i j a}, Q m B i a → i ≤ j → Q m B j a := fun u e =>
    aux_lem_27985 u (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) e) (by linarith))
  refine ⟨up, fun {ι j} s f c u => ?_, fun {j _ _} u v => aux_lem_27985 (aux_lem_21772 u v) ?_, fun {j _ _} u v => up (aux_lem_27985 (aux_lem_12031 u v) ?_) (j + 1).le_succ,
    aux_lem_32393, fun j z u => aux_lem_8869 ⟨isIntegral_algebraMap, fun σ => ?_⟩ (by linarith [l j])⟩
  · have : aux_sym_7169 (2 * s.card * ((2 * m + 3) ^ j * B)) (∑ i ∈ s, f i) := by
      clear c
      induction s using Finset.cons_induction with
      | empty => exact aux_lem_8869 W.aux_sym_3091.aux_sym_256 (by simp)
      | cons a s n ih =>
        rw [sum_cons, card_cons, Nat.cast_succ]
        exact aux_lem_27985 (aux_lem_21772 (u a (mem_cons_self _ _)) (ih fun i v => u i (mem_cons_of_mem v))) (by linarith [l j])
    refine aux_lem_27985 this ?_
    rw [pow_succ', mul_assoc _ _ B]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_le (α := ℝ)).2 c]) (by linarith [l j])
  · rw [pow_succ', mul_assoc]; nlinarith [l j]
  · rw [pow_succ', mul_assoc]; nlinarith [l j]
  · rw [map_intCast, Complex.norm_intCast]
    have : |(z : ℝ)| ≤ m + 1 := by exact_mod_cast u
    linarith [l j, Real.add_one_le_exp ((2 * m + 3) ^ j * B)]
variable {m : ℕ} {P : ℕ → ℂ → Prop} (F : AuxNs1737 m P)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxStruct242} {K N} {g : AuxNs6498.DerivationMatrixDetStruct C s.s K N} {d J R n : ℕ} {x : g.R →+* ℂ}
  {ψ : g.R →+* MvPowerSeries (Fin d) ℂ} {W : aux_sym_3583 s.s.N (MvPowerSeries (Fin d) ℂ)}
theorem aux_decl_49 (f : aux_sym_7387 s g x ψ W) (i r) : pderiv i (ψ r) = ∑ b, pderiv i (ψ (g.t b)) * ψ (g.d b r) := by
  have := g.dom
  have := x.charZero
  let Δ : g.R →+ MvPowerSeries (Fin d) ℂ := .mk' (fun r => pderiv i (ψ r) - ∑ b, pderiv i (ψ (g.t b)) * ψ (g.d b r)) fun a b => by
    simp only [map_add, mul_add, sum_add_distrib]; ring
  have l : ∀ a b, Δ (a * b) = ψ a • Δ b + ψ b • Δ a := fun a b => by
    simp only [Δ, AddMonoidHom.mk'_apply, map_mul, map_add, Derivation.leibniz, smul_eq_mul, mul_add, sum_add_distrib, mul_sub, mul_sum,
      mul_left_comm]
    ring
  refine sub_eq_zero.1 (aux_eq_zero_lem_574 g.aux_sym_4369.formallyUnramified ψ Δ l (fun p => ?_) r)
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨p, aux_sym_1403, e⟩ := (NumberField.RingOfIntegers.isIntegral a).map g.o.toIntAlgHom
    have := fun b => aux_sym_9322 (g.d b) _ p (Nat.lt_succ_self _) aux_sym_1403.ne_zero e
    simp_all [Δ, f.pt.2]
  | add _ _ a b => rw [map_add, map_add, a, b, add_zero]
  | mul_X p j a => rw [map_mul, l, a]; simp [Δ, g.dt]
variable (aux_sym_1850 : ∀ j z, P j z → P j z⁻¹) (aux_sym_10448 : s.s.N ≤ m ∧ ∀ i a b, |s.H.L.c i a b| ≤ m)
include F aux_sym_1850 aux_sym_10448
theorem aux_sym_4595 (c : s.s.N.factorial ≤ m) (b) : P (2 * s.s.N + 9) (algebraMap ℚ ℂ ((aux_sym_3297 s).h b)) := by
  have G := complex_lem_238 s
  have i : ∀ i a b, P 0 (s.H.L.c i a b) := fun i a b => F.int _ ((aux_sym_10448.2 i a b).trans (by omega))
  have k : ∀ a b, P 4 (aux_sym_9261 s.H.L ℂ a b) := fun a b => by
    simpa [aux_sym_9261, trace, mul_apply] using F.sum univ ((card_fin _).trans_le aux_sym_10448.1) fun z _ => F.aux_decl_262 aux_sym_10448.1 (i a z) fun y => i b y z
  have t : ∀ a, P 4 ((aux_sym_9261 s.H.L ℂ *ᵥ G.h) a) := fun a => by
    rw [show (aux_sym_9261 s.H.L ℂ *ᵥ G.h) a = ((s.H.L.c a).map Int.cast * ad s.H.L ℂ G.h).trace by
      simp [aux_sym_9261, ad, mulVec, dotProduct, Finset.mul_sum, trace_sum, mul_comm, ← Matrix.map_mul_intCast, trace, Matrix.sum_apply]
      exact sum_comm, G.aux_eq_lem_6403]
    simpa [aux_sym_6867, trace] using F.up (F.aux_decl_262 aux_sym_10448.1 (fun z => i a z z) fun z => F.int 0 ((G.w z).trans (by omega))) (Nat.le_succ _)
  have := F.mul (aux_sym_1850 _ _ (F.det c k)) (F.det (M := (aux_sym_9261 s.H.L ℂ).updateCol b (aux_sym_9261 s.H.L ℂ *ᵥ G.h)) c fun y z => by
    rw [updateCol_apply]; split_ifs
    exacts [t y, k y z])
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ G.k.ne_zero, ← (aux_sym_3297 s).aux_sym_5682 _ G] at this
  exact F.up this (by omega)
theorem small (c : 16 ≤ m) (h : ∀ i, T 4 0 P (W i)) : (∀ i j, P 18 (M₁ W i j)) ∧ ∀ i j, P 18 (M₂ W i j) := by
  have U := aux_lem_26690 (σ := Fin d) (k := 3) F (by omega)
  have b := U.ad (j := 0) aux_sym_10448 (v := -W) fun x => U.neg ((h x).le (by omega))
  refine ⟨fun z y => ?_, fun z y => U.up (U.mul (j := 1) (aux_lem_17567 F y.2.1 F.aux_sym_62) (mvpoly_lem_138 F (by omega) y.1 (h z.1.1))) (j := 9) (by omega) _ z.2.2⟩
  have := U.add (U.up (U.add (U.one' z.1.1 y) (b z.1.1 y)) (by omega)) (U.mul (j := 6) (aux_lem_17567 F 0 (aux_sym_1850 _ _ (F.aux_sym_121 (n := 2) _ (by omega))))
    (U.aux_decl_262 aux_sym_10448.1 (b z.1.1) fun x => b x y)) _ z.2.2
  rwa [show monomial 0 ((2 : ℕ) : ℂ)⁻¹ = Ring.inverse 2 from (left_inv_eq_right_inv ((complex_lem_238 s).map MvPowerSeries.C).aux_sym_105 (by
    rw [← map_ofNat MvPowerSeries.C 2]; exact (map_mul _ _ _).symm.trans (by simp))).symm, ← mul_apply, ← sq] at this
theorem aux_sym_1839 (c : s.s.N.factorial ≤ m) (c1 : 2 ^ (J + 1) ≤ m) (c2 : (R + 1) ^ n ≤ m) (aux_sym_10146 : s.s.N ≤ R) (aux_sym_10046 : R ≤ m) {υ : Fin n → g.R}
    {E : g.R → Prop} (hE : ∀ a, E a → ∃ p : MvPolynomial (Fin n) ℤ, (p.totalDegree ≤ R ∧ ∀ μ, |p.coeff μ| ≤ R) ∧ a = MvPolynomial.aeval υ p)
    (pr : ∀ b, g.t b ∈ Set.range g.f ∧ (∀ i, E (g.d b (υ i))) ∧ ∀ i, E (g.A b i)) (f : aux_sym_7387 s g x ψ W) (hx : ∀ i, P 0 (x (υ i)))
    (hf : ∀ i, T (J + 1) 0 P (ψ (g.f i))) (i) : T (J + 1) (2 * ((J + 2) * (2 * R + 13))) P (W i) := by
  have aux_sym_4544 : ∀ {k}, k ≤ J + 1 → 2 ^ k ≤ m := fun e => (Nat.pow_le_pow_right two_pos e).trans c1
  have U := fun {k} e => aux_lem_26690 (σ := Fin d) (k := k) F (aux_sym_4544 e)
  have aux_sym_6327 : s.s.m ≤ m := le_trans (by simpa using Fintype.card_le_of_injective _ (Subtype.val_injective.comp s.s.low.injective)) aux_sym_10448.1
  have t : ∀ {k}, k + 1 ≤ J + 1 → ∀ l i b, T k (2 * (l + 1)) P (pderiv i (ψ (g.t b))) := fun e l i b => (pr b).1.elim fun y q =>
    (U (by omega)).up (i := 1) (mvpoly_lem_138 F (aux_sym_4544 (by omega)) i (q ▸ (hf y).le e)) (by omega)
  have e : ∀ {k l a}, k ≤ J + 1 → E a → (∀ i, T k (2 * l) P (ψ (υ i))) → T k (2 * (l + 2 * R + 1)) P (ψ a) := fun e u h => by
    obtain ⟨p, v, rfl⟩ := hE _ u
    rw [MvPolynomial.map_aeval]
    exact (U e).ev _ v.1 (by rwa [Fintype.card_fin]) (fun μ => eq_intCast (ψ.comp _) (p.coeff μ) ▸ (U e).int _ ((v.2 μ).trans (by omega))) h
  have h1 : ∀ k ≤ J + 1, ∀ i, T k (2 * (k * (2 * R + 5))) P (ψ (υ i)) := fun k => by
    induction k with
    | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun l i => (U l).up (i := k * (2 * R + 5) + 2 * R + 1 + 3 + 1) (of_mvpoly_coeff_lem_11 F (aux_sym_4544 (by omega)) aux_sym_1850
        (F.up (show P 0 (constantCoeff _) from (f.pt.1 _).symm ▸ hx i) (Nat.zero_le _)) fun y => ?_) (by rw [add_one_mul]; omega)
      rw [aux_decl_49 f]
      exact (U (by omega)).aux_decl_262 aux_sym_6327 (t l _ y) fun b => e (by omega) ((pr b).2.1 i) (ih (by omega))
  obtain ⟨Y, aux_sym_6754, aux_sym_10151, aux_sym_9243⟩ := f.aux_sym_1089
  have aux_sym_3415 : ∀ a b, coeff 0 (Y a b) = (1 : aux_sym_5046 _ ℂ) a b := congrFun₂ aux_sym_6754
  obtain ⟨L, hL⟩ : ∃ L, L = (J + 1) * (2 * R + 5) + 2 * R := ⟨_, rfl⟩
  have h2 : ∀ k ≤ J + 1, ∀ a b, T k (2 * (L + 7 + 4 * k)) P (Y a b) := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun l a b => of_mvpoly_coeff_lem_11 (j := 2 * (L + 7 + 4 * k + 3)) F (aux_sym_4544 (by omega)) aux_sym_1850 (aux_sym_3415 a b ▸ F.one' a b) fun y => ?_
      rw [show pderiv y (Y a b) = _ from congrFun₂ (aux_sym_9243 (pderiv y)) a b]
      refine (U (by omega)).aux_decl_262 aux_sym_10448.1 (fun z => (U (by omega)).up ((U (by omega)).ad (j := L + 1 + 3) aux_sym_10448 (fun c => ?_) a z) (by omega))
        fun z => ih (by omega) z b
      rw [Finset.sum_apply]
      exact (U (by omega)).aux_decl_262 aux_sym_6327 (t l _ y) fun b => (hL ▸ e le_rfl ((pr b).2.2 c) (h1 _ le_rfl)).le (by omega)
  have G := (aux_sym_3297 s).map ((MvPowerSeries.C (σ := Fin d)).comp (algebraMap ℚ ℂ))
  suffices h : ∀ k ≤ J + 1, ∀ a, T k (2 * (L + 8 + 8 * k)) P (W a) from (U le_rfl).up (h _ le_rfl i) (by nlinarith)
  intro k
  induction k with
  | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    intro l a
    by_cases w : s.H.wt a ⬝ᵥ s.μ = -1
    swap
    · exact (by_contra fun z => w (f.low.1 a z).1 : W a = 0) ▸ (U l).aux_sym_256
    rw [sum_eq_lem_287 G ((aux_sym_3297 s).aux_sym_5682 (MvPowerSeries.C.comp (algebraMap ℚ ℂ)) G) f.low.1 aux_sym_10151 w]
    have y : ∀ b, T (k + 1) (2 * (L + 12 + 8 * k)) P (Y a b - (1 : aux_sym_5046 _ _) a b) := fun b => by
      rw [sub_eq_add_neg]; exact (U l).up ((U l).add (h2 _ l a b) ((U l).neg ((U l).one' a b))) (by omega)
    refine (U l).neg ((U l).up ((U l).add (j := L + 12 + 8 * k + 2 + 1) ((U l).up ((U l).aux_decl_262 aux_sym_10448.1 (h2 _ l a) fun b => aux_lem_17567 F 0
      (F.up (aux_sym_4595 F aux_sym_1850 aux_sym_10448 c b) (show _ ≤ 2 * (L + 7 + 4 * (k + 1)) by omega))) (by omega)) ((U l).sum _ ((card_fin _).trans_le aux_sym_10448.1) fun b _ ν v => ?_)) (by omega))
    exact F.up (of_coeff_lem_12 F (aux_sym_4544 (by omega)) (y b) (by rw [map_sub, aux_sym_3415, sub_eq_zero]; simp [one_apply, apply_ite])
      ((U (by omega)).up (ih (by omega) b) (by omega)) ν v) (by omega)

end aux_sym_4729.AuxNs5718
