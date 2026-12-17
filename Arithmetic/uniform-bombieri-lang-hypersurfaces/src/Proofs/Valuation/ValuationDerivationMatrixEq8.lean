import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly19
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldValuationDerivation13
import Proofs.IntermediateField.IntermediateFieldIdealLocalRingMem
import Proofs.Derivation.DerivationMvpolyPolyEqZero3
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq12
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs6023.P
open aux_sym_9017 aux_sym_9017.AuxNs1453 AuxNs5267.aux_sym_2504.J aux_sym_10583 Set IsDedekindDomain
variable {k K N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]

theorem aux_lem_3051 (h_step_47882 : ValuationSubring K) [IsDiscreteValuationRing h_step_47882] {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B N] [IsFractionRing B N] (φ : h_step_47882 →+* B)
    (e : ∀ a, algebraMap B N (φ a) = algebraMap K N a) (P : Ideal B) (m : P.IsPrime) (h : P.comap φ = IsLocalRing.maximalIdeal h_step_47882) :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = h_step_47882 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible h_step_47882
  have p : φ π ∈ P := h.ge hπ.not_isUnit
  have p0 : algebraMap K N π ≠ 0 := (map_ne_zero _).2 fun z => hπ.ne_zero (Subtype.ext z)
  obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum B, v.asIdeal = P := ⟨⟨P, m, fun z => p0 (by rw [← e, Ideal.mem_bot.1 (z.le p), map_zero])⟩, rfl⟩
  have l : h_step_47882 ≤ (v.valuation N).valuationSubring.comap (algebraMap K N) := fun a u => (congrArg _ (e ⟨a, u⟩)).ge.trans (v.valuation_le_one (φ ⟨a, u⟩))
  refine ⟨(v.valuation N).valuationSubring, inferInstance, (h_step_47882.eq_of_le_of_ne_top l fun z => ?_).symm⟩
  have a : v.valuation N (algebraMap K N (π : K)⁻¹) ≤ 1 := z.ge (ValuationSubring.mem_top (π : K)⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0), ← e] at a
  exact a.not_gt ((v.valuation_lt_one_iff_mem _).2 p)

theorem aux_sym_325 [FiniteDimensional K N] [Algebra.IsSeparable K N] (h_step_47882 : ValuationSubring K) [IsDiscreteValuationRing h_step_47882] :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = h_step_47882 := by
  have := IsIntegralClosure.isDedekindDomain h_step_47882 K N (integralClosure h_step_47882 N)
  have := IsIntegralClosure.isFractionRing_of_finite_extension h_step_47882 K N (integralClosure h_step_47882 N)
  obtain ⟨P, m, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure h_step_47882 N) (IsLocalRing.maximalIdeal h_step_47882) (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  exact aux_lem_3051 h_step_47882 (algebraMap h_step_47882 (integralClosure h_step_47882 N)) (fun a => rfl) P m.isPrime h

theorem aux_sym_234 [Algebra.IsAlgebraic K N] {O : ValuationSubring N} (h : aux_sym_10287 k O) : aux_sym_10287 k (O.comap (algebraMap K N)) := by
  refine ⟨(aux_sym_7871.aux_sym_3341 O h.1 _).resolve_left fun q => ?_, fun c => (IsScalarTower.algebraMap_apply k K N c ▸ h.2 c : algebraMap K N (algebraMap k K c) ∈ O)⟩
  obtain ⟨π, p0, p1, -⟩ := AuxNs3441.AuxNs4019.aux_sym_4795 h.1
  let _ := ((algebraMap K N).codRestrict O q).toAlgebra
  have : IsScalarTower K O N := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((Algebra.IsIntegral.isIntegral (R := K) π⁻¹).tower_top (A := O))
  have a := O.valuation_le_one y
  rw [show (y : N) = π⁻¹ from e, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0)] at a
  exact a.not_gt p1

theorem aux_sym_10535 {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : AuxNs2909 O π) (x0 : x ≠ 0) (x1 : O.valuation x < 1) : ∃ e : ℕ, 0 < e ∧ O.valuation x = O.valuation π ^ e := by
  obtain ⟨e, ε, a, b⟩ := aux_sym_7871.aux_sym_111 O h u.2.1 u.2.2 x0 x1
  exact ⟨e + 1, e.succ_pos, by rw [b, map_mul, a, one_mul, map_pow]⟩
theorem aux_decl_54 {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : AuxNs2909 O π) (x0 : x ≠ 0) : ∃ n : ℤ, O.valuation x = O.valuation (π ^ n) := by
  rcases lt_trichotomy (O.valuation x) 1 with l | l | l
  · exact (aux_sym_10535 h u x0 l).elim fun e q => ⟨e, by rw [q.2, zpow_natCast, map_pow]⟩
  · exact ⟨0, by rw [l, zpow_zero, map_one]⟩
  · refine (aux_sym_10535 h u (inv_ne_zero x0) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)).elim fun e q => ⟨-e, ?_⟩
    rw [zpow_neg, zpow_natCast, map_inv₀, map_pow, ← q.2, map_inv₀, inv_inv]
theorem aux_sym_9676 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {p J : Γ} (p0 : 0 < p) (p1 : p < 1) (aux_sym_9461 : 0 < J) (m : ℕ) (a b : ℤ) : J ^ m * p ^ a ≤ 1 * (J * p ^ b) ^ m ↔ b * m ≤ a := by
  rw [one_mul, mul_pow, mul_le_mul_iff_right₀ (pow_pos aux_sym_9461 m), ← zpow_natCast (p ^ b), ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ p0 p1]
theorem aux_sym_4329 {e : ℕ} (e0 : 0 < e) (m : ℕ) (n : ℤ) : (1 - e : ℤ) * m ≤ e * n ↔ (0 : ℤ) * m ≤ n + (m - m ⌈/⌉ e : ℕ) := by
  have a : ∀ t, m ⌈/⌉ e ≤ t ↔ m ≤ e * t := fun t => ceilDiv_le_iff_le_mul e0
  have b := (a m).2 (Nat.le_mul_of_pos_left m e0)
  have c := (a _).1 le_rfl
  rw [Nat.cast_sub b]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + m from le_of_mul_le_mul_left (a := (e : ℤ)) (by linarith [Int.natCast_nonneg m]) (Int.natCast_pos.2 e0))
    have := (a t).2 (by zify; nlinarith)
    omega
  · intro h
    zify at c e0
    nlinarith

variable [Fintype σ] [DecidableEq σ]
theorem aux_lem_24227 {D : σ → Derivation k K K} {O : ValuationSubring K} {m : ℕ} {g b : K} (aux_sym_3389 : b ≠ 0) : aux_sym_6738 D O m g (O.valuation b) ↔ aux_sym_6738 D O m (b⁻¹ * g) 1 :=
  ⟨fun h => h.smul (by rw [← map_mul, inv_mul_cancel₀ aux_sym_3389, map_one]), fun h => mul_inv_cancel_left₀ aux_sym_3389 g ▸ h.smul (mul_one _).le⟩

variable [CharZero k] [Algebra.IsAlgebraic K N] {z : σ → K} {D₀ : σ → Derivation k K K} {D : σ → Derivation k N N}
theorem aux_decl_367 (aux_sym_7649 : auxDef_12162) (aux_sym_9242 : auxDef_14280) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_9394 : cardDef_144) (aux_sym_6360 : auxDef_13449) (f₀ : AuxStruct153 z D₀) (f : AuxStruct153 (algebraMap K N ∘ z) D) {O : ValuationSubring N} {h_step_47882 : ValuationSubring K}
    (o : O.comap (algebraMap K N) = h_step_47882) (d : aux_sym_10287 k O) {π : N} {π₀ : K} (u : AuxNs2909 O π) (u₀ : AuxNs2909 h_step_47882 π₀) {e : ℕ} (e0 : 0 < e) (he : O.valuation (algebraMap K N π₀) = O.valuation π ^ e)
    (m : ℕ) (g : K) : aux_sym_6738 D O m (algebraMap K N g) 1 ↔ aux_sym_6738 D₀ h_step_47882 m (g * π₀ ^ (m - m ⌈/⌉ e)) 1 := by
  have d₀ : aux_sym_10287 k h_step_47882 := o ▸ aux_sym_234 d
  have aux_sym_4775 : ∀ w, aux_sym_7980 D (algebraMap K N ∘ w) = algebraMap K N (aux_sym_7980 D₀ w) := fun w => by
    rw [aux_sym_7980, aux_sym_7980, RingHom.map_det]
    exact congrArg _ (Matrix.ext fun a b => aux_sym_81 f₀.tb f₀.dual D f.dual a (w b))
  rcases aux_sym_9242 k K f₀.fg σ z D₀ f₀ h_step_47882 d₀ with h | ⟨w, i, s₀, w₀⟩
  · cases m with
    | zero =>
      rw [aux_sym_7083, aux_sym_7083, Nat.zero_sub, pow_zero, mul_one]
      exact (aux_decl_23 o).le_one_iff_le_one
    | succ m =>
      have a : ∀ g, aux_sym_6738 D₀ h_step_47882 (m + 1) g 1 := fun g => by simpa using ((h 1).pow m).mul (h g)
      obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := a g
      refine iff_of_true ⟨algebraMap K N ∘ w, fun i => (aux_sym_208 o).2 (aux_sym_3055 i), ?_⟩ (a _)
      rw [one_mul, ← map_pow] at aux_sym_2416
      rw [one_mul, aux_sym_4775, ← map_pow, ← map_pow]
      exact (aux_decl_23 o _ _).2 aux_sym_2416
  have s : aux_sym_2744 k O (algebraMap K N ∘ w) i := ⟨up s₀.1, aux_sym_9905 o s₀.2.1, fun P a b => aux_sym_2347 o (s₀.2.2 P a b)⟩
  have s' := (aux_sym_1466 k N f.fg σ O _ i s).2.2.2.1 π u
  obtain ⟨D₁, f₁, -⟩ := (aux_sym_7649 k N f.fg σ _ s.1).1
  obtain ⟨D', f', -⟩ := (aux_sym_7649 k N f.fg σ _ s'.1).1
  obtain ⟨c, c0, hc⟩ := (aux_sym_6360 k N f.fg σ _ D₁ f₁ O i π D' s u f').1
  have c1 : O.valuation (c : N) = 1 := by
    have n : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    have a := (O.valuation_le_one_iff _).2 (d.2 (c : k)⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 n)), map_natCast] at a
    exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O c)) a
  have p0 := (Valuation.pos_iff O.valuation).2 u.1
  have aux_sym_3336 := ((aux_sym_7649 k K f₀.fg σ w s₀.1).2 z D₀ f₀).1
  have v1 := (O.valuation.map_eq_of_sub_lt (hc.trans_eq c1.symm)).trans c1
  have v2 : O.valuation ((algebraMap K N ∘ w) i) = O.valuation π ^ e := ((aux_decl_23 o).eq_iff.2 (le_antisymm (u₀.2.2 _ w₀.2.1) (w₀.2.2 _ u₀.2.1))).trans he
  rw [map_div₀, map_mul, v2, div_eq_one_iff_eq (pow_pos p0 e).ne'] at v1
  have v3 : O.valuation (aux_sym_7980 D (Function.update (algebraMap K N ∘ w) i π)) = O.valuation (algebraMap K N (aux_sym_7980 D₀ w)) * O.valuation π ^ (1 - e : ℤ) := by
    rw [← aux_sym_4775, ((aux_sym_7649 k N f.fg σ _ s'.1).2 _ D f).2 D' f' (algebraMap K N ∘ w), map_mul, zpow_sub₀ p0.ne', zpow_one, zpow_natCast, mul_assoc, ← mul_div_assoc, v1,
      div_self (pow_pos p0 e).ne', mul_one]
  rw [(aux_sym_9394 k N f.fg σ _ D f O d).2.1 _ i m _ _ s' (by rwa [Function.update_self]), (aux_sym_9394 k K f₀.fg σ z D₀ f₀ h_step_47882 d₀).2.1 w i m _ _ s₀ w₀, v3]
  rcases eq_or_ne g 0 with rfl | aux_sym_6713
  · simp
  obtain ⟨n, hn⟩ := aux_decl_54 d₀.1 u₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero m aux_sym_3336)) aux_sym_6713)
  have g1 : h_step_47882.valuation g = h_step_47882.valuation (aux_sym_7980 D₀ w ^ m * π₀ ^ n) := by rw [map_mul, ← hn, ← map_mul, mul_inv_cancel_left₀ (pow_ne_zero m aux_sym_3336)]
  have g2 : O.valuation (algebraMap K N g) = O.valuation (algebraMap K N (aux_sym_7980 D₀ w ^ m * π₀ ^ n)) := (aux_decl_23 o).eq_iff.2 g1
  have q0 := (Valuation.pos_iff h_step_47882.valuation).2 u₀.1
  rw [g2, map_mul, map_mul, map_pow, map_pow, map_zpow₀, map_zpow₀, he, ← zpow_natCast _ e, ← zpow_mul, aux_sym_9676 p0 u.2.1 ((Valuation.pos_iff _).2 ((map_ne_zero _).2 aux_sym_3336)), aux_sym_4329 e0,
    ← aux_sym_9676 q0 u₀.2.1 ((Valuation.pos_iff _).2 aux_sym_3336), zpow_zero, mul_one, map_mul, g1, map_mul, map_pow, map_pow, map_zpow₀, zpow_add₀ q0.ne', zpow_natCast, mul_assoc]

theorem aux_decl_21 (aux_sym_7649 : auxDef_12162) (aux_sym_9242 : auxDef_14280) (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_9394 : cardDef_144) (aux_sym_6360 : auxDef_13449) (f : AuxStruct153 (algebraMap K N ∘ z) D) : ∃ D₀ μ, AuxStruct153 (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧
    ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g, aux_sym_1905 D₀ μ m (fun O => ht x O ^ c) g ↔ AuxStruct77 D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g) := by
  have tb : IsTranscendenceBasis k z := IsTranscendenceBasis.of_comp_algebraMap f.tb
  have := tb.isAlgebraic_field
  obtain ⟨D₀, f₀, -⟩ := (aux_sym_7649 k K (intermediate_field_lem_66 z f.fg) σ z tb).1
  have := aux_sym_7755 k K
  have : FiniteDimensional K N := AuxNs15.fin (AuxNs15.top K f.fg)
  let E : ValuationSubring K → Set ℕ := fun h_step_47882 => {e | 0 < e ∧ ∃ O π π₀, O.comap (algebraMap K N) = h_step_47882 ∧ aux_sym_10287 k O ∧ AuxNs2909 O π ∧ AuxNs2909 h_step_47882 π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e}
  have ex : ∀ O, aux_sym_10287 k O → ∃ e π π₀, 0 < e ∧ AuxNs2909 O π ∧ AuxNs2909 (O.comap (algebraMap K N)) π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e := fun O d => by
    obtain ⟨π, u⟩ := AuxNs3441.AuxNs4019.aux_sym_4795 d.1
    obtain ⟨π₀, u₀⟩ := AuxNs3441.AuxNs4019.aux_sym_4795 (aux_sym_234 (K := K) d).1
    obtain ⟨e, e0, he⟩ := aux_sym_10535 d.1 u ((map_ne_zero (algebraMap K N)).2 u₀.1) (aux_sym_9905 rfl u₀.2.1)
    exact ⟨e, π, π₀, e0, u, u₀, he⟩
  refine ⟨D₀, fun h_step_47882 => max 1 (sInf (E h_step_47882)), f₀, fun _ => lt_max_of_lt_left one_pos, fun ι _ x c m g => ?_⟩
  have lc : ∀ {O h_step_47882 π π₀ e}, O.comap (algebraMap K N) = h_step_47882 → aux_sym_10287 k O → AuxNs2909 O π → AuxNs2909 h_step_47882 π₀ → 0 < e → O.valuation (algebraMap K N π₀) = O.valuation π ^ e →
      (aux_sym_6738 D O m (algebraMap K N g) (ht (algebraMap K N ∘ x) O ^ c) ↔ aux_sym_6738 D₀ h_step_47882 m (g * π₀ ^ (m - m ⌈/⌉ e)) (ht x h_step_47882 ^ c)) := fun {O h_step_47882 π π₀ e} o d u u₀ e0 he => by
    obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := top N h_step_47882 x
    have aux_sym_5404 : O.valuation (algebraMap K N b) = ht (algebraMap K N ∘ x) O := (aux_sym_6691 O).antisymm (aux_sym_2116
      (by simpa using (aux_decl_23 o 1 b).2 ((map_one _).trans_le ((aux_le_lem_338 x h_step_47882).trans_eq aux_sym_8407.symm))) fun i => (aux_decl_23 o (x i) b).2 ((aux_le_lem_7029 x h_step_47882 i).trans_eq aux_sym_8407.symm))
    rw [← aux_sym_5404, show ht x h_step_47882 = _ from aux_sym_8407.symm, ← map_zpow₀, ← map_zpow₀, ← map_zpow₀, aux_lem_24227 ((map_ne_zero _).2 (zpow_ne_zero c aux_sym_3389)), aux_lem_24227 (zpow_ne_zero c aux_sym_3389), ← map_inv₀, ← map_mul, ← mul_assoc]
    exact aux_decl_367 aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_9394 aux_sym_6360 f₀ f o d u u₀ e0 he m _
  refine ⟨fun h O d => ?_, fun h h_step_47882 d₀ π₁ u₁ => ?_⟩
  · obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O d
    have l : max 1 (sInf (E (O.comap (algebraMap K N)))) ≤ e := max_le e0 (Nat.sInf_le ⟨e0, O, π, π₀, rfl, d, u, u₀, he⟩)
    have a := h _ (aux_sym_234 d) π₀ u₀
    have aux_sym_3731 : 0 < max 1 (sInf (E (O.comap (algebraMap K N)))) := lt_max_of_lt_left one_pos
    beta_reduce at a
    generalize max 1 (sInf (E (O.comap (algebraMap K N)))) = μ at l a aux_sym_3731
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.sub_le_sub_left ((ceilDiv_le_iff_le_mul e0).2 (((ceilDiv_le_iff_le_mul aux_sym_3731).1 le_rfl).trans (Nat.mul_le_mul_right (m ⌈/⌉ μ) l))) m)
    refine (lc rfl d u u₀ e0 he).2 ?_
    rw [hr, pow_add, ← mul_assoc, mul_comm]
    exact a.smul (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' u₀.2.1.le r))
  · have := d₀.1
    obtain ⟨O, d, rfl⟩ := aux_sym_325 (N := N) h_step_47882
    obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩
    obtain ⟨e0, O', π, π₀, o, d', u, u₀, he⟩ := Nat.sInf_mem (s := E (O.comap (algebraMap K N))) ⟨e, e0, O, π, π₀, rfl, ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩, u, u₀, he⟩
    beta_reduce
    rw [max_eq_right e0]
    exact (lc o d' u u₁ e0 (((aux_decl_23 o).eq_iff.2 (le_antisymm (u₀.2.2 _ u₁.2.1) (u₁.2.2 _ u₀.2.1))).trans he)).1 (h O' d')
end AuxNs2186.AuxNs6023.P
