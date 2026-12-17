import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas1393

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877 aux_eq_lem_15621)

namespace AuxNs2908

theorem eval_eq_lem_44 {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : aux_sym_7815 α} (hx : x.AuxNs366 q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)

theorem aux_lem_8673 {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (aux_sym_8036 : q ≠ p) :
    IsUnit ((q : ℕ) : AuxNs265 p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p q).1 h
  exact aux_sym_8036 ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm

end AuxNs2908

open AuxNs2908 in
theorem aux_lem_6061 : auxDef_676 := by
  intro aux_sym_10706 aux_sym_7772 aux_sym_7282 h_step_33526 aux_sym_1055 aux_sym_3586 aux_sym_8444 congruence
    liouville reduction aux_sym_5710 A T K s m Q' hK hT h_step_17529 hQ hQ' M hM aux_sym_2101
  have hN : K.AuxNs2514 := hK.num
  obtain ⟨h_step_45126, hlen, hcard, -, aux_sym_2516, h_step_18955, h_step_17428, h_step_15209⟩ := aux_sym_10706 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.aux_sym_1412
      rw [h0] at h
      norm_num at h
    · exact h0
  have h_step_40041 : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  have h_step_4686 : aux_sym_4393 M ≤ K.Q * K.J :=
    aux_sym_2101.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_40041) hN.aux_lt_lem_956.le)
  obtain ⟨a, haM, h_step_2240⟩ := h_step_33526 K T.dep T.τ hK h_step_45126 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM h_step_4686
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := aux_sym_7772 T a Q' M aux_sym_2516 y e hK hQ' h_step_18955 hcard hy
  obtain ⟨V⟩ := aux_sym_1055 a hK h_step_45126
  have aux_sym_8119 : ∀ r ∈ T.rules, r.z ∈ aux_sym_2516 ∧ a.nnrealDef_178 r.ω := fun r hr =>
    ⟨h_step_17428 r hr, h_step_2240 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := aux_sym_5710 T a V s m Q' M m₀ aux_sym_2516 y e c hN hT h_step_17529 hQ hM haM hy aux_sym_8119 hc
    (aux_sym_3586 a hN h_step_45126 V) (aux_sym_8444 a hN h_step_45126 V) (congruence a hN h_step_45126 V) (liouville a hN h_step_45126 V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := aux_sym_5167.E.AuxStruct286.aux_sym_8572.aux_sym_4681 T s m hT
  let g : E.AuxNs3967.aux_sym_6738 T → G.AuxNs470 T.dep (T.ι → K.C → ℤ) :=
    G.AuxNs470.map fun v : E.AuxNs3967.aux_sym_3628 T => c v.1
  have h_step_6258 : ∀ x ∈ (E.AuxNs3967.aux_sym_4681 T s).map (fun x => x.map g), x.AuxNs366 a.AuxNs149 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact aux_sym_7815.AuxNs366.aux_decl_5 (q := fun i => a.AuxNs149 (g i)) (fun i hi => (aux_sym_7815.aux_iff_lem_1905 _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have aux_sym_2965 : (((E.AuxNs3967.aux_sym_4681 T s).map fun x => x.map g).map aux_decl_877).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (aux_decl_877 ∘ fun x : aux_sym_7815 (E.AuxNs3967.aux_sym_6738 T) => x.map g) = aux_decl_877 :=
      funext fun x => aux_eq_lem_15621 g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_step_42658, h_step_8840, h_step_31127, h_step_1237, E', h_step_42058, h_step_23599⟩ :=
    reduction a hN h_step_45126 V ((E.AuxNs3967.aux_sym_4681 T s).map fun x => x.map g) M h_step_6258 aux_sym_2965 hM h_step_4686 m₀ hc.ne.1
      hc.ne.2
  have h_step_22354 : IsUnit (((a.q : ℕ) : ℕ) : AuxNs265 P.1) :=
    aux_lem_8673 a.q.2 fun h => h_step_8840 (Subtype.ext h.symm)
  obtain ⟨w, h_step_35565, aux_sym_1515⟩ :=
    aux_sym_7282 K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : AuxNs265 P.1) ^ a.aux_sym_9930 l) h_step_42658 h_step_42058 fun l =>
      h_step_1237.mul (h_step_22354.pow _)
  have hσ := hN.aux_le_lem_9301
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.aux_sym_81 P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, AuxStruct196 T.dep × K.C, inferInstance, inferInstance, E', w, fun h => h_step_8840 (Subtype.ext h), h_step_31127,
    ?_, h_step_42058, h_step_35565, ?_, ?_, ?_⟩
  · rw [aux_sym_190.AuxNs2514.aux_eq_lem_14825]
    exact K.S.cont P h_step_42658
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_step_40041
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.aux_le_lem_2126 (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.aux_sym_6560
    linarith [hσ.1, hN.aux_lt_lem_1298]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.aux_lem_27493.le (by linarith [hσ.2, hN.aux_sym_9855]) 3
      _ ≤ _ := (hN.aux_sym_3054 P h_step_42658).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ aux_sym_2516, ∀ l, P.2 m₀ * ((a.q : ℕ) : AuxNs265 P.1) ^ a.aux_sym_9930 l * y' v l =
        P.2 (K.val (c v l)) := by
      intro v aux_sym_6589 l
      rw [hc.val v aux_sym_6589 l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l,
        ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_step_37700 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_step_46769 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.aux_lt_lem_883 4) (by positivity), h_step_37700]
      have aux_sym_755 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [aux_sym_755]
      nlinarith [mul_le_mul_of_nonneg_left h_step_46769 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := h_step_23599 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [aux_eq_lem_15621] at h1
    have h2 : (x.map g).eval (fun i => aux_sym_4865 K i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.AuxNs470.map fun v : E.AuxNs3967.aux_sym_3628 T => y' v.1)).eval
          (auxDef_2123 (K.S.ξ P.1) E' w K.sig) := by
      rw [aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5]
      exact eval_eq_lem_44 (h_step_15209 x hx) fun i hi => (aux_sym_1515 (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
