import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly107
import Proofs.MvPolynomial.MvpolyCardCoeff3
set_option autoImplicit false
open AuxNs AuxNs5292 AuxNs3136 aux_sym_1217.aux_sym_7037
open MvPolynomial (aeval optionEquivLeft)
open AuxNs3482.B.Z (aux_lem_8377 coeff_of_mvpoly_option_lem aeval_of_mvpoly_option_lem_5)
noncomputable section

namespace AuxNs6474.AuxNs4861
variable {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] {O : ValuationSubring Ω} {u u' : Ω} {c c' : aux_sym_4014} {p : Polynomial Ω} {p' : Polynomial aux_sym_4014}
def aux_sym_7106 (O : ValuationSubring Ω) (u : Ω) (c : aux_sym_4014) : Prop := O.valuation (u - algebraMap aux_sym_4014 Ω c) < 1
omit [Algebra aux_sym_4014 Ω] in
theorem aux_sym_10448 (h : O.valuation u < 1) (h' : O.valuation u' ≤ 1) : O.valuation (u * u') < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' h').trans_lt h
omit [Algebra aux_sym_4014 Ω] in
theorem aux_sym_303 (p0 : p ≠ 0) (h : ∀ i ∈ p.support, O.valuation (p.coeff i) = 1) (e : p.eval u = 0) (u0 : u ≠ 0) :
    O.valuation u = 1 := by_contra fun n => by
  have v0 : 0 < O.valuation u := (Valuation.pos_iff _).2 u0
  obtain ⟨j, hj, m⟩ := p.support.exists_max_image (fun i => O.valuation u ^ i) (Polynomial.support_nonempty.2 p0)
  have t : ∀ i ∈ p.support, O.valuation (p.coeff i * u ^ i) = O.valuation u ^ i := fun i s => by rw [map_mul, map_pow, h i s, one_mul]
  have := O.valuation.map_sum_eq_of_lt (f := fun i => p.coeff i * u ^ i) hj fun i s => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 s
    rw [t i a, t j hj]
    exact (m i a).lt_of_ne fun q => b (Finset.mem_singleton.2 (pow_right_injective₀ v0 n q))
  rw [Polynomial.eval_eq_sum, Polynomial.sum] at e
  rw [e, t j hj, map_zero] at this
  exact (pow_pos v0 j).ne this
omit [Algebra aux_sym_4014 Ω] in
theorem aux_sym_158 (sp : p.Splits) (h : ∀ z ∈ p.roots, 1 ≤ O.valuation (u - z)) (l : O.valuation (u' - u) ≤ 1) :
    O.valuation (p.eval u') ≤ O.valuation (p.eval u) := by
  rw [sp.eval_eq_prod_roots, sp.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  refine mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun z m => ?_)
  have := O.valuation.map_add_le (l.trans (h z m)) le_rfl
  rwa [sub_add_sub_cancel] at this
theorem add (h : aux_sym_7106 O u c) (h' : aux_sym_7106 O u' c') : aux_sym_7106 O (u + u') (c + c') := by
  unfold aux_sym_7106; rw [map_add, add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem self (c : aux_sym_4014) : aux_sym_7106 O (algebraMap aux_sym_4014 Ω c) c := by simp [aux_sym_7106]
theorem aux_sym_9551 (h : ∀ i, aux_sym_7106 O (p.coeff i) (p'.coeff i)) (l : O.valuation u ≤ 1) :
    O.valuation (p.eval u - (p'.map (algebraMap aux_sym_4014 Ω)).eval u) < 1 := by
  rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
  exact O.valuation.map_sum_lt one_ne_zero fun i _ => aux_sym_10448 (by rw [Polynomial.coeff_sub, Polynomial.coeff_map]; exact h i)
    (by rw [map_pow]; exact pow_le_one' l i)
theorem aux_sym_4538 (c : aux_sym_4014) : (p'.map (algebraMap aux_sym_4014 Ω)).eval (algebraMap aux_sym_4014 Ω c) = algebraMap aux_sym_4014 Ω (p'.eval c) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
section
variable (aux_sym_2745 : ∀ c, algebraMap aux_sym_4014 Ω c ∈ O)
include aux_sym_2745
theorem aux_sym_4613 (c : aux_sym_4014) : O.valuation (algebraMap aux_sym_4014 Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (aux_sym_2745 c)
theorem aux_sym_2347 (h : c ≠ 0) : O.valuation (algebraMap aux_sym_4014 Ω c) = 1 := (aux_sym_4613 aux_sym_2745 c).antisymm (not_lt.1 fun l => by
  have := aux_sym_10448 l (aux_sym_4613 aux_sym_2745 c⁻¹)
  rw [← map_mul, mul_inv_cancel₀ h, map_one, map_one] at this
  exact this.false)
theorem le (h : aux_sym_7106 O u c) : O.valuation u ≤ 1 := by
  have := O.valuation.map_add_le (le_of_lt h) (aux_sym_4613 aux_sym_2745 c)
  rwa [sub_add_cancel] at this
theorem aux_sym_62 (h : aux_sym_7106 O u c) (n : c ≠ 0) : O.valuation u = 1 :=
  (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h (aux_sym_2347 aux_sym_2745 n).symm)).trans (aux_sym_2347 aux_sym_2745 n)
theorem mul (h : aux_sym_7106 O u c) (h' : aux_sym_7106 O u' c') : aux_sym_7106 O (u * u') (c * c') := by
  unfold aux_sym_7106
  rw [show u * u' - algebraMap aux_sym_4014 Ω (c * c') = (u - algebraMap aux_sym_4014 Ω c) * u' + (u' - algebraMap aux_sym_4014 Ω c') * algebraMap aux_sym_4014 Ω c by
    rw [map_mul]; ring]
  exact O.valuation.map_add_lt (aux_sym_10448 h (le aux_sym_2745 h')) (aux_sym_10448 h' (aux_sym_4613 aux_sym_2745 c))
theorem aux_decl_130 (h : aux_sym_7106 O u c) (n : c ≠ 0) : aux_sym_7106 O u⁻¹ c⁻¹ := by
  have e := aux_sym_62 aux_sym_2745 h n
  have u0 : u ≠ 0 := by rintro rfl; simp at e
  have c0 := (map_ne_zero (algebraMap aux_sym_4014 Ω)).2 n
  unfold aux_sym_7106
  rw [show u⁻¹ - algebraMap aux_sym_4014 Ω c⁻¹ = (u - algebraMap aux_sym_4014 Ω c) * -(u⁻¹ * algebraMap aux_sym_4014 Ω c⁻¹) by rw [map_inv₀]; field_simp; ring]
  exact aux_sym_10448 h (by rw [Valuation.map_neg, map_mul, map_inv₀, e, inv_one, one_mul]; exact aux_sym_4613 aux_sym_2745 _)
theorem aux_sym_192 {R κ : Type} [CommRing R] {_ : Algebra R aux_sym_4014} {_ : Algebra R Ω} (e : ∀ a, algebraMap R Ω a = algebraMap aux_sym_4014 Ω (algebraMap R aux_sym_4014 a))
    {w : κ → Ω} {ξ : κ → aux_sym_4014} (h : ∀ l, aux_sym_7106 O (w l) (ξ l)) (P : MvPolynomial κ R) : aux_sym_7106 O (aeval w P) (aeval ξ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, e]; exact self _
  | add p q hp hq => rw [map_add, map_add]; exact add hp hq
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact mul aux_sym_2745 hp (h i)
theorem aux_sym_7331 {κ : Type} {_ : Algebra ℤ aux_sym_4014} {_ : Algebra ℤ Ω} {w : κ → Ω} {ξ : κ → aux_sym_4014} (h : ∀ l, aux_sym_7106 O (w l) (ξ l)) (P : MvPolynomial κ ℤ) :
    aux_sym_7106 O (aeval w P) (aeval ξ P) := aux_sym_192 aux_sym_2745 (fun a => by rw [eq_intCast, eq_intCast, map_intCast]) h P
theorem aux_decl_444 (h : ∀ i, aux_sym_7106 O (p.coeff i) (p'.coeff i)) (c : aux_sym_4014) : aux_sym_7106 O (p.eval (algebraMap aux_sym_4014 Ω c)) (p'.eval c) := by
  have := aux_sym_9551 h (aux_sym_4613 aux_sym_2745 c)
  rwa [aux_sym_4538] at this
theorem aux_sym_196 (h : ∀ i, aux_sym_7106 O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p.eval u = 0) (l : O.valuation u ≤ 1) : ∃ c, aux_sym_7106 O u c :=
  by_contra fun m => by
  obtain ⟨c, hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := aux_sym_9551 h l
  have b := aux_sym_158 (O := O) (u := u) ((IsAlgClosed.splits p').map (algebraMap aux_sym_4014 Ω)) (fun z s => by
    rw [(IsAlgClosed.splits p').roots_map] at s
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 s
    exact not_lt.1 fun v => m ⟨c, v⟩) (O.valuation.map_sub_le (aux_sym_4613 aux_sym_2745 c) l)
  rw [e, zero_sub, Valuation.map_neg] at a
  rw [aux_sym_4538, aux_sym_2347 aux_sym_2745 hc] at b
  exact a.not_ge b
theorem lift [IsAlgClosed Ω] (h : ∀ i, aux_sym_7106 O (p.coeff i) (p'.coeff i)) (n : p' ≠ 0) (e : p'.eval c = 0) : ∃ z, p.eval z = 0 ∧ aux_sym_7106 O z c :=
  by_contra fun m => by
  obtain ⟨c', hc⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero p') n)
  have a := aux_decl_444 aux_sym_2745 h c
  have b := aux_sym_158 (O := O) (IsAlgClosed.splits p) (fun z s => not_lt.1 fun v => m ⟨z, Polynomial.isRoot_of_mem_roots s,
    (O.valuation.map_sub_swap _ _).trans_lt v⟩) (O.valuation.map_sub_le (aux_sym_4613 aux_sym_2745 c') (aux_sym_4613 aux_sym_2745 c))
  rw [aux_sym_7106, e, map_zero, sub_zero] at a
  rw [aux_sym_62 aux_sym_2745 (aux_decl_444 aux_sym_2745 h c') hc] at b
  exact a.not_ge b
end

theorem val : auxDef_663 := fun Ω τ _ _ _ _ G M => by
  have k : ∀ {u c}, aux_sym_7106 M.O u c → M.AuxNs346 u ∧ M.val u = c := fun h => by
    obtain rfl := M.spec _ _ h
    exact ⟨h, rfl⟩
  refine ⟨fun g u l ⟨_, H, h0, hb, he⟩ => ?_, fun κ w h => ⟨fun P => k (aux_sym_192 M.aux_sym_2745 (fun _ => rfl) h P), fun P => k (aux_sym_7331 M.aux_sym_2745 h P)⟩,
    fun u h n => k (aux_decl_130 M.aux_sym_2745 h n), fun p p' c h n e => (lift M.aux_sym_2745 (fun i => (h i).2 ▸ (h i).1) n e).imp fun z v => ⟨v.1, k v.2⟩⟩
  obtain rfl | u0 := eq_or_ne u 0
  · exact ⟨(k (c := 0) (by simp [aux_sym_7106])).1, fun _ => rfl⟩
  rw [← aeval_of_mvpoly_option_lem_5, Polynomial.eval₂_eq_eval_map] at he
  replace h0 := Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0)
  replace hb := fun j => aux_lem_8377 (coeff_of_mvpoly_option_lem hb j) l
  generalize optionEquivLeft ℤ τ H = q at he h0 hb
  have ne : ∀ j, q.coeff j ≠ 0 → aeval (fun t => M.val (M.y t)) (q.coeff j) ≠ 0 := fun j n e => M.gen ⟨_, n, hb j, e⟩
  have un : ∀ j, q.coeff j ≠ 0 → M.O.valuation (aeval M.y (q.coeff j)) = 1 := fun j n => aux_sym_62 M.aux_sym_2745 (aux_sym_7331 M.aux_sym_2745 M.pt _) (ne j n)
  have v := aux_sym_303 (O := M.O) (fun e => by
    have a := un _ h0
    have b : aeval M.y (q.coeff q.natDegree) = 0 := (Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e)
    rw [b, map_zero] at a
    exact zero_ne_one a) (fun i s => (congrArg _ (Polynomial.coeff_map _ _)).trans
      (un i (Polynomial.mem_support_iff.1 (Polynomial.support_map_subset _ _ s)))) he u0
  obtain ⟨c, hc⟩ := aux_sym_196 (p' := q.map (aeval (fun t => M.val (M.y t)) : _ →ₐ[ℤ] aux_sym_4014)) M.aux_sym_2745 (fun i => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact aux_sym_7331 M.aux_sym_2745 M.pt _)
    (fun e => ne _ h0 ((Polynomial.coeff_map _ _).symm.trans (congrArg (Polynomial.coeff · _) e))) he v.le
  refine ⟨(k hc).1, fun e => ?_⟩
  rw [aux_sym_7106, ← (k hc).2, e, map_zero, sub_zero, v] at hc
  exact hc.false.elim
end AuxNs6474.AuxNs4861
