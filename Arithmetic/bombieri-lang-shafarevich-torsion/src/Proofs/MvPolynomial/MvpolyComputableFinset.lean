import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2132
open MvPolynomial Set
open aux_sym_9017 (aux_sym_6738 AuxStruct77 aux_sym_4644 ht)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open Fintype (card)

theorem aux_sym_9676 (aux_sym_3549 : aux_sym_4033.aux_sym_7037.computableDef_20) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_2234 : AuxNs2186.mvpolyAevalDef_88) (aux_sym_4293 : AuxNs2186.AuxNs539) (aux_sym_3283 : AuxNs2186.auxDef_9132) : AuxNs2186.auxDef_424 := by
  obtain ⟨c, cc, hc⟩ := aux_sym_4293
  refine ⟨fun s => c s * (2 * s + 1), ((aux_sym_3549 c fun s => 2 * s + 1).2 cc (Computable.succ.comp ((aux_sym_3549 (fun _ => 2) id).2 (.const 2) .id).2.1)).2.1, ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D aux_sym_4243 _ _ M aux_sym_7035 x l u x1 _ _ _ aux_sym_2231 aux_sym_8261 m m0 aux_sym_2765 O b J π pd aux_sym_2110 un
  replace hc := hc s k K fg σ z D aux_sym_4243
  beta_reduce
  generalize c s = a at hc ⊢
  have aux_sym_7426 : ∀ {m m' w w' g g'}, AuxStruct77 D m w g → AuxStruct77 D m' w' g' → AuxStruct77 D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((aux_sym_9394 k K fg σ z D aux_sym_4243 O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, AuxStruct77 D m w g → ∀ n, AuxStruct77 D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using aux_sym_7426 ih p
  have st : ∀ e m c g, AuxStruct77 D m (fun O => ht x O ^ c) g → O.valuation (π ^ e * x b ^ c * (aux_sym_7980 D fun a => x (J a) / x b) ^ m) ≤ O.valuation g →
      ∃ g', AuxStruct77 D (m + 2 * e) (fun O => ht x O ^ (c + 4 * card σ * e)) g' ∧
        O.valuation (x b ^ (c + 4 * card σ * e) * (aux_sym_7980 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g' := fun e => by
    induction e with
    | zero => exact fun m c g p q => ⟨g, p, by simpa using q⟩
    | succ e ih =>
      intro m c g p q
      obtain ⟨g', p', q'⟩ := aux_sym_3283 k K fg σ z D aux_sym_4243 _ x O b J π m c e g x1 pd aux_sym_2110 un p q
      rw [show m + 2 * (e + 1) = m + 2 + 2 * e by ring, show c + 4 * card σ * (e + 1) = c + 4 * card σ + 4 * card σ * e by ring]
      exact ih _ _ g' p' q'
  obtain ⟨g, aux_sym_6713, aux_sym_6909⟩ := aux_sym_8261 m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le aux_sym_2765.le
  obtain ⟨g', h_step_34184, h_step_48701⟩ := aux_sym_8261 m' (by omega)
  refine (lt_or_ge (O.valuation g) _).imp (fun lt j t' ht' => ?_) (st _ m s g aux_sym_6909)
  clear st
  obtain ⟨aux_sym_3389, aux_sym_7898, v, i, aux_sym_3308, -⟩ := pd
  have aux_sym_8177 := (aux_sym_1466 k K fg σ O v i aux_sym_3308).1
  obtain ⟨aux_sym_6643, iff, low⟩ := aux_sym_2234 k K fg σ z D aux_sym_4243 O _ aux_sym_8177.2 aux_sym_2110
  rcases Nat.eq_zero_or_pos j with rfl | aux_sym_3336
  · rw [pow_zero]
    exact aux_sym_9017.aux_iff_lem_279.1 ht' O aux_sym_8177
  obtain ⟨aux_sym_10865, D', h_step_34112, -⟩ := aux_sym_2110
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have le : ∀ l, O.valuation (x l) ≤ O.valuation (x b) := fun l => by
    rw [← div_le_one₀ (pos aux_sym_3389), ← map_div₀]
    exact (O.valuation_le_one_iff _).2 (aux_sym_7898 l)
  have hb : ht x O = O.valuation (x b) := le_antisymm (max_le (by obtain ⟨l, e⟩ := x1; simpa [e] using le l) (Finset.sup_le fun l _ => le l))
    ((Finset.le_sup (f := fun l => O.valuation (x l)) (Finset.mem_univ b)).trans (le_max_right _ _))
  have tm : (g * g' * u ^ (2 * s)) ^ j ∈ aux_sym_4644 D ((m + m') * ((2 * s + 1) * j)) := aux_sym_9017.aux_iff_lem_279.2 fun U d => by
    have h : ht x U ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have := gp (aux_sym_7426 (aux_sym_7426 aux_sym_6909 h_step_48701) (gp aux_sym_2231.2.2.1 (2 * s))) j U d
    beta_reduce at this
    rwa [← pow_add, ← two_mul, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_pow, show (m + m' + (m + m') * (2 * s)) * j = (m + m') * ((2 * s + 1) * j) by ring] at this
  rw [mul_assoc] at ht' ⊢
  obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => h_step_34112.tb.1.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le aux_sym_7035))
    _ x _ u b J aux_sym_2231 h_step_34112.tb.1 _ (by positivity) t' ht' _ tm
  replace hp := hp O aux_sym_8177.2
  rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (aux_sym_10865 i)), one_pow, ← mul_div_assoc,
    map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero aux_sym_6713 h_step_34184) (pow_ne_zero _ aux_sym_2231.2.1)))), map_mul] at hp
  have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le dp).trans (low π un p p0))
  have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (a * (2 * s + 1)) un.1) (pow_ne_zero s aux_sym_3389)) (pow_ne_zero m aux_sym_6643)
  have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
  rw [map_div₀, div_le_iff₀ (pos n)] at a2
  have a3 := (iff _ _ _).1 (h_step_48701 O aux_sym_8177)
  have aux_sym_6438 := (iff _ _ _).1 (aux_sym_2231.2.2.1 O aux_sym_8177)
  refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
  simp only [map_mul, map_pow, hb] at a2 a3 aux_sym_6438 ⊢
  refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' aux_sym_6438 _)) j).trans_eq ?_
  generalize aux_sym_7980 D _ = w
  simp only [← map_inv₀, ← map_pow, ← map_mul]
  refine congrArg O.valuation ?_
  rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
    π * π ^ (a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ aux_sym_3389)]
  ring
end AuxNs2186.AuxNs2132
