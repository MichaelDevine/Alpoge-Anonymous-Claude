import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.Valuation.ValuationDerivationMatrixMem
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs812.W
open MvPolynomial Set
open aux_sym_9017 (aux_sym_6738 AuxStruct77 aux_sym_4644 ht)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open Fintype (card)
open AuxNs2186.W (aux_sym_5701 E)
theorem aux_lem_7904 {q s a : ℕ} (h : a ≤ E q s) : aux_sym_5701 7 (q + 1 + 1 + 1 + 1) s (s * a * (2 * s + 1)) :=
  aux_sym_5701.mul (aux_sym_5701.mul aux_sym_5701.aux_decl_256 (aux_sym_5701.mono h (by omega))) (aux_sym_5701.aux_decl_289 (aux_sym_5701.mul aux_sym_5701.aux_sym_373 aux_sym_5701.aux_decl_256))
theorem aux_sym_9676 (aux_sym_4293 : AuxNs2186.W.AuxNs539) (aux_sym_1032 : AuxNs2186.W.auxDef_13518) (aux_sym_2234 : AuxNs2186.mvpolyAevalDef_88) (aux_sym_3283 : AuxNs2186.auxDef_9132) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_1508 : aux_sym_9017.auxDef_13631) (aux_sym_9394 : aux_sym_9017.cardDef_144) : AuxNs2186.W.auxDef_424 := by
  obtain ⟨c, cc, hc⟩ := aux_sym_4293
  refine ⟨fun s => s * c s * (2 * s + 1), fun s => aux_sym_5701.mono (aux_lem_7904 (cc s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D aux_sym_4243 _ _ _ M aux_sym_7035 x l u x1 top _ rel aux_sym_2231 aux_sym_8261 m m0 aux_sym_2765 O b J π ⟨pd, go⟩ un
  replace hc := hc s k K fg σ z D aux_sym_4243
  beta_reduce
  generalize c s = a at hc ⊢
  have aux_sym_7426 : ∀ {m m' w w' g g'}, AuxStruct77 D m w g → AuxStruct77 D m' w' g' → AuxStruct77 D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((aux_sym_9394 k K fg σ z D aux_sym_4243 O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, AuxStruct77 D m w g → ∀ n, AuxStruct77 D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using aux_sym_7426 ih p
  obtain ⟨g, aux_sym_6713, aux_sym_6909⟩ := aux_sym_8261 m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le aux_sym_2765.le
  obtain ⟨g', h_step_34184, h_step_48701⟩ := aux_sym_8261 m' (by omega)
  have ⟨aux_sym_3389, aux_sym_7898, v, i, aux_sym_3308, _⟩ := pd
  have aux_sym_8177 := (aux_sym_1466 k K fg σ O v i aux_sym_3308).1
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have aux_sym_4537 : ∀ {w}, (∀ m g γ, aux_sym_6738 D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → ∀ (q : K) n (u : σ → K), (∀ j, u j ∈ O) → O.valuation (q * aux_sym_7980 D u ^ n) ≤ O.valuation (q * w ^ n) :=
    fun iff q n u hu => by
      have := (iff 1 (aux_sym_7980 D u) 1).1 ⟨u, hu, by simp⟩
      rw [one_mul, pow_one] at this
      rw [map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' this n) _
  have key : ∀ w ≠ (0 : K), (∀ m g γ, aux_sym_6738 D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → (∀ i, x (J i) / x b ∈ O) → AlgebraicIndependent k (fun i => x (J i) / x b) →
      (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval (fun i => x (J i) / x b) p)) →
      aux_decl_973 D ((m + m') * (2 * s + 1)) O π ∨ O.valuation (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) ≤ O.valuation g := fun w aux_sym_6643 iff aux_sym_10865 aux_sym_5436 low => by
    refine (lt_or_ge (O.valuation g) _).imp_left fun lt j t' ht' => ?_
    rcases Nat.eq_zero_or_pos j with rfl | aux_sym_3336
    · rw [pow_zero]
      exact aux_sym_9017.aux_iff_lem_279.1 ht' O aux_sym_8177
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
    obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => aux_sym_5436.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le aux_sym_7035))
      _ x _ u b J aux_sym_2231 aux_sym_5436 _ (by positivity) t' ht' _ tm
    replace hp := hp O aux_sym_8177.2
    rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (aux_sym_10865 i)), one_pow, ← mul_div_assoc,
      map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero aux_sym_6713 h_step_34184) (pow_ne_zero _ aux_sym_2231.2.1)))), map_mul] at hp
    have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le (Nat.mul_le_mul_left s dp)).trans (low p p0))
    have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (s * a * (2 * s + 1)) un.1) (pow_ne_zero s aux_sym_3389)) (pow_ne_zero m aux_sym_6643)
    have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
    rw [map_div₀, div_le_iff₀ (pos n)] at a2
    have a3 := (iff _ _ _).1 (h_step_48701 O aux_sym_8177)
    have aux_sym_6438 := (iff _ _ _).1 (aux_sym_2231.2.2.1 O aux_sym_8177)
    refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
    simp only [map_mul, map_pow, hb] at a2 a3 aux_sym_6438 ⊢
    refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' aux_sym_6438 _)) j).trans_eq ?_
    simp only [← map_inv₀, ← map_pow, ← map_mul]
    refine congrArg O.valuation ?_
    rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
      π * π ^ (s * a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ aux_sym_3389)]
    ring
  generalize s * a * (2 * s + 1) = e at key ⊢
  by_cases aux_sym_2110 : aux_sym_4167 k O fun a => x (J a) / x b
  · obtain ⟨aux_sym_6643, iff, low⟩ := aux_sym_2234 k K fg σ z D aux_sym_4243 O _ aux_sym_8177.2 aux_sym_2110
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
    refine (key _ aux_sym_6643 iff aux_sym_2110.1 (let ⟨_, f, _⟩ := aux_sym_2110.2; f.tb.1) fun p p0 =>
      (pow_le_pow_right_of_le_one' un.2.1.le (Nat.le_mul_of_pos_left _ (b.pos.trans_le aux_sym_7035))).trans (low π un p p0)).imp_right fun h => ?_
    obtain ⟨G, p, q⟩ := st e m s g aux_sym_6909 h
    exact ⟨0, Nat.zero_le _, fun _ => rfl, G, p, fun u hu => by rw [pow_zero, one_mul]; exact (aux_sym_4537 iff _ _ u hu).trans q⟩
  obtain ⟨sub, i', aux_sym_8322⟩ := go.resolve_left aux_sym_2110
  obtain ⟨low, -, up⟩ := (aux_sym_1032 k K fg σ z D aux_sym_4243 _ x top s _ i' x1 rel sub).2 O π aux_sym_8322 un
  have du := (aux_sym_1466 k K fg σ O v i aux_sym_3308).2.2.2.1 π un
  have iff := fun m g γ => (aux_sym_9394 k K fg σ z D aux_sym_4243 O aux_sym_8177).2.1 _ i m g γ du (by rwa [Function.update_self])
  replace up := up _ (aux_sym_1466 k K fg σ O _ i du).2.1
  generalize aux_sym_7980 D (Function.update v i π) = w at iff up
  have aux_sym_6643 : w ≠ 0 := by
    rintro rfl
    simpa using (iff _ _ _).1 (aux_sym_9394 k K fg σ z D aux_sym_4243 O aux_sym_8177).1
  have aux_sym_3129 : (aux_sym_7980 D fun a => x (J a) / x b) ≠ 0 := (map_ne_zero O.valuation).1 ((pos (mul_ne_zero (pow_ne_zero s un.1) aux_sym_6643)).trans_le up).ne'
  refine (key w aux_sym_6643 iff (aux_sym_1466 k K fg σ O _ i' aux_sym_8322).2.1 aux_sym_8322.1.1 low).imp_right fun h => ⟨_, le_rfl, fun q => (aux_sym_2110 q).elim,
    g * ((x b ^ (2 * card σ) * aux_sym_7980 D fun a => x (J a) / x b) ^ 2) ^ e, ?_, fun u hu => (aux_sym_4537 iff _ _ u hu).trans ?_⟩
  · clear h key
    induction e with
    | zero => simpa using aux_sym_6909
    | succ e ih =>
      rw [show m + 2 * (e + 1) = m + 2 * e + 2 by ring, show s + 4 * card σ * (e + 1) = s + 4 * card σ * e + 4 * card σ by ring, pow_succ _ e, ← mul_assoc g]
      exact (AuxNs993.aux_sym_7617 aux_sym_7649 aux_sym_9242 aux_sym_1508 aux_sym_9394 aux_sym_4243 aux_sym_3389 (y := fun a => x (J a) / x b) (u := fun a => x (J a) / x b) (i := i) (fun j => ⟨J j, rfl⟩) (fun j _ => ⟨J j, rfl⟩) aux_sym_3129 ih).1
  · rw [show π ^ (e * (2 * s + 1)) * x b ^ (s + 4 * card σ * e) * w ^ (m + 2 * e) = π ^ e * x b ^ s * w ^ m * ((x b ^ (2 * card σ) * (π ^ s * w)) ^ 2) ^ e by ring,
      map_mul, map_mul _ g, map_pow _ _ e, map_pow _ _ e, map_pow _ _ 2, map_pow _ _ 2, map_mul _ (x b ^ _), map_mul _ (x b ^ _)]
    exact mul_le_mul' h (pow_le_pow_left' (pow_le_pow_left' (mul_le_mul_right up _) 2) e)
end AuxNs2186.AuxNs812.W
