module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

private lemma aux_le_lem_5296 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (aux_sym_6589 : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (aux_sym_6589 _ _).trans (max_le ih (by simp))

private lemma aux_eq_lem_10674 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (aux_sym_6589 : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a := by
  refine le_antisymm ((aux_sym_6589 a b).trans (max_le le_rfl h.le)) ?_
  have h1 := aux_sym_6589 (a + b) (-b)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.mpr h)

private lemma alg_hom_eq_lem_85 {F K : Type} [Field F] [Field K] [Algebra F K] (j : F) :
    (aux_sym_10399 j).baseChange K = aux_sym_10399 (algebraMap F K j) := by
  ext <;> simp [aux_sym_10399, WeierstrassCurve.baseChange, map_div₀, map_ofNat]

private lemma aux_eq_lem_7661 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (aux_sym_6589 : IsNonarchimedean v) {t : K} (ht : 1 < v t) :
    weierstrassDef_52 v (aux_sym_10399 t) ∧ v (aux_sym_10399 t).b₈ = (v t)⁻¹ := by
  have hd : v (t - 1728) = v t := by
    rw [sub_eq_add_neg]
    refine aux_eq_lem_10674 aux_sym_6589 ?_
    rw [AbsoluteValue.map_neg]
    exact lt_of_le_of_lt (by exact_mod_cast aux_le_lem_5296 aux_sym_6589 1728) ht
  have hvt : 0 < v t := one_pos.trans ht
  have aux_sym_6653 : t - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact hvt.ne hd
  have hd' : v (t - 1728 + 1296) = v t := by
    rw [aux_eq_lem_10674 aux_sym_6589, hd]
    rw [hd]
    exact lt_of_le_of_lt (by exact_mod_cast aux_le_lem_5296 aux_sym_6589 1296) ht
  have h_step_54017 : (aux_sym_10399 t).b₈ = -(t - 1728 + 1296) / (t - 1728) ^ 2 := by
    simp only [aux_sym_10399, WeierstrassCurve.b₈]
    field_simp
    ring
  have h_step_27267 : v (aux_sym_10399 t).b₈ = (v t)⁻¹ := by
    rw [h_step_54017, map_div₀, AbsoluteValue.map_neg, map_pow, hd', hd]
    field_simp
  have h_step_31156 : v (72 : K) ≤ 1 := by exact_mod_cast aux_le_lem_5296 aux_sym_6589 72
  have h4 : v (4 : K) ≤ 1 := by exact_mod_cast aux_le_lem_5296 aux_sym_6589 4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, h_step_27267⟩
  · simp [aux_sym_10399, WeierstrassCurve.b₂]
  · have : (aux_sym_10399 t).b₄ = -72 / (t - 1728) := by
      simp only [aux_sym_10399, WeierstrassCurve.b₄]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, h_step_27267, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h_step_31156
  · have : (aux_sym_10399 t).b₆ = -4 / (t - 1728) := by
      simp only [aux_sym_10399, WeierstrassCurve.b₆]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, h_step_27267, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h4
  · rw [h_step_27267]
    exact inv_lt_one_of_one_lt₀ ht
  · intro h
    rw [h, map_zero] at h_step_27267
    exact (inv_pos.mpr hvt).ne h_step_27267

private lemma of_weierstrass_alg_hom_lem_2 {F : Type} [Field F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ x, v (σ x) = v x) (Q : auxDef_4766 W) :
    aux_sym_9238 v (W.baseChange (AlgebraicClosure F)) (aux_sym_5431 W σ Q) =
      aux_sym_9238 v (W.baseChange (AlgebraicClosure F)) Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    simp only [aux_sym_9238, aux_sym_5431, Affine.Point.map_some, Affine.Point.xRep_some]
    simp [hσ]

private lemma eq_of_weierstrass_lem_62 {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) {s : ℤ} (hs : s = 1 ∨ s = -1) (P : W.toAffine.Point) :
    aux_sym_9238 v W (s • P) = aux_sym_9238 v W P := by
  rcases hs with rfl | rfl
  · rw [one_smul]
  · simp [aux_sym_9238]

private lemma zmod_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (u : Fin 2 → ZMod p)
    (h : ∀ a, (∃ c : ZMod p, G a - a = c • u) ∨ ∃ c : ZMod p, G a + a = c • u) :
    ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧ ∀ a, ∃ c : ZMod p, G a = s • a + c • u := by
  set S := Submodule.span (ZMod p) {u}
  have hmem : ∀ x, x ∈ S ↔ ∃ c : ZMod p, x = c • u := fun x => by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have h' : ∀ a, G a - a ∈ S ∨ G a + a ∈ S := fun a => by
    rcases h a with hc | hc
    · exact Or.inl ((hmem _).2 hc)
    · exact Or.inr ((hmem _).2 hc)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have aux_sym_5236 : ∀ x, (2 : ZMod p) • x ∈ S → x ∈ S := fun x hx => by
    have := S.smul_mem (2 : ZMod p)⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∉ S := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    obtain ⟨c₀, h₀⟩ := (hmem _).1 (aux_sym_3246 (Pi.single 0 1))
    obtain ⟨c₁, h₁⟩ := (hmem _).1 (aux_sym_3246 (Pi.single 1 1))
    have aux_sym_6981 := congrFun h₀ 0
    have h_step_39727 := congrFun h₀ 1
    have h_step_19138 := congrFun h₁ 1
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at aux_sym_6981 h_step_39727 h_step_19138
    rw [Pi.single_eq_of_ne (by decide)] at h_step_39727
    have hc₀ : c₀ ≠ 0 := by
      rintro rfl
      simp at aux_sym_6981
    have hu1 : u 1 = 0 := (mul_eq_zero.mp h_step_39727.symm).resolve_left hc₀
    rw [hu1, mul_zero] at h_step_19138
    exact one_ne_zero h_step_19138
  have h_step_38913 : G u ∈ S := by
    rcases h' u with hu | hu
    · have := S.add_mem hu (Submodule.mem_span_singleton_self u)
      rwa [sub_add_cancel] at this
    · have := S.sub_mem hu (Submodule.mem_span_singleton_self u)
      rwa [add_sub_cancel_right] at this
  have h_step_39906 : ∀ x ∈ S, G x ∈ S := fun x hx => by
    obtain ⟨c, rfl⟩ := (hmem _).1 hx
    rw [show G (c • u) = c • G u from ZMod.map_smul G c u]
    exact S.smul_mem c h_step_38913
  rcases h' a₀ with h0 | h0
  · refine ⟨1, Or.inl rfl, fun a => ?_⟩
    suffices hs : G a - a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.sub_mem (h_step_39906 a ha) ha
    rcases h' a with h1 | h1
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha
      apply aux_sym_5236
      have : (2 : ZMod p) • a = (G a + a) + (G a₀ - a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha₀
      apply aux_sym_5236
      have : (2 : ZMod p) • a₀ = (G (a + a₀) + (a + a₀)) - (G a + a) - (G a₀ - a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0
  · refine ⟨-1, Or.inr rfl, fun a => ?_⟩
    suffices hs : G a + a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [neg_one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.add_mem (h_step_39906 a ha) ha
    rcases h' a with h1 | h1
    swap
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha₀
      apply aux_sym_5236
      have : (2 : ZMod p) • a₀ = (G a - a) + (G a₀ + a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha
      apply aux_sym_5236
      have : (2 : ZMod p) • a = (G (a + a₀) + (a + a₀)) - (G a - a) - (G a₀ + a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0

private lemma eq_zero_of_zmod_prime_lem_4 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : p • a = 0 := by
  ext i
  simp [nsmul_eq_mul]

private lemma finset_eq_of_weierstrass_zmod_lem {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ auxDef_4766 W}
    (he₀ : weierstrassZmodDef_3 W p e₀)
    (he : weierstrassZmodDef_3 W p e) :
    (Finset.univ.erase 0).image e₀ = (Finset.univ.erase 0).image e := by
  have key : ∀ e' : (Fin 2 → ZMod p) →+ auxDef_4766 W, weierstrassZmodDef_3 W p e' →
      ∀ T, T ∈ (Finset.univ.erase 0).image e' ↔ T ≠ 0 ∧ p • T = 0 := by
    intro e' aux_sym_7719 T
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun h => ha (aux_sym_7719.1 (by rw [h, map_zero])), ?_⟩
      rw [← map_nsmul, eq_zero_of_zmod_prime_lem_4, map_zero]
    · rintro ⟨hT, hpT⟩
      obtain ⟨a, rfl⟩ := aux_sym_7719.2 T hpT
      exact ⟨a, fun h => hT (by rw [h, map_zero]), rfl⟩
  ext T
  rw [key e₀ he₀, key e he]

private lemma finset_prod_eq_of_weierstrass_lem {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ auxDef_4766 W}
    (he₀ : weierstrassZmodDef_3 W p e₀)
    (he : weierstrassZmodDef_3 W p e) (f : auxDef_4766 W → AlgebraicClosure F) :
    ∏ a ∈ Finset.univ.erase 0, f (e₀ a) = ∏ a ∈ Finset.univ.erase 0, f (e a) := by
  rw [← Finset.prod_image (f := f) (g := e₀) (by intro x _ y _ hxy; exact he₀.1 hxy),
    ← Finset.prod_image (f := f) (g := e) (by intro x _ y _ hxy; exact he.1 hxy),
    finset_eq_of_weierstrass_zmod_lem he₀ he]

private lemma ideal_lt_lem {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (show 1 < Ideal.absNorm w.asIdeal by omega)

theorem aux_lem_4771 : auxDef_11695 := by
  intro h_step_24348 h_step_26262 h_step_35418 h_step_32179 h_step_18997 h_step_39657 F _ _ W p _ w e hΔ aux_sym_8215 hwp he h_step_52772
  obtain ⟨v, D, h_step_50115⟩ := h_step_24348 F w
  obtain ⟨hna, -, h_step_28090, h_step_13017, -⟩ := id h_step_50115
  have hp : p.Prime := Fact.out
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_step_20622 : 0 < aux_sym_7900 w (p : F) := by
    have h0 : w.valuation F (p : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
    have h1 : WithZero.log (w.valuation F (p : F)) <
        WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
      (WithZero.log_lt_log h0 one_ne_zero).mpr hwp
    simp only [WithZero.log_one] at h1
    simp only [aux_sym_7900]
    omega
  have hP : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast aux_sym_8215
    nlinarith
  have h_step_8445 : aux_sym_7900 w (aux_sym_4971 W) < 0 := by
    by_contra h
    push Not at h
    nlinarith
  have hj0 : aux_sym_4971 W ≠ 0 := by
    intro h
    rw [h] at h_step_8445
    simp [aux_sym_7900] at h_step_8445
  set q : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with h_step_34025
  have hq : 1 < q := ideal_lt_lem w
  have h_step_20349 : v (algebraMap F _ (aux_sym_4971 W)) = q ^ (-aux_sym_7900 w (aux_sym_4971 W)) := h_step_28090 _ hj0
  have h_step_13956 : 1 < v (algebraMap F _ (aux_sym_4971 W)) := by
    rw [h_step_20349]
    exact one_lt_zpow₀ hq (by omega)
  have hvp : v (p : AlgebraicClosure F) = q ^ (-aux_sym_7900 w (p : F)) := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    exact h_step_28090 _ hp0
  have h_step_43156 : v (p : AlgebraicClosure F) < 1 := by
    rw [hvp]
    exact zpow_lt_one_of_neg₀ hq (by omega)
  have h_step_30919 : aux_sym_4971 W ≠ 1728 := by
    intro h
    have h1 := aux_le_lem_5296 hna 1728
    rw [h, map_ofNat] at h_step_13956
    push_cast at h1
    linarith
  obtain ⟨-, -, φ, h_step_27194, h_step_44097⟩ := h_step_35418 F W hΔ hj0 h_step_30919
  have aux_sym_10268 : weierstrassDef_52 v ((aux_sym_10399 (aux_sym_4971 W)).baseChange (AlgebraicClosure F)) ∧
      v ((aux_sym_10399 (aux_sym_4971 W)).baseChange (AlgebraicClosure F)).b₈ =
        (v (algebraMap F _ (aux_sym_4971 W)))⁻¹ := by
    rw [alg_hom_eq_lem_85]
    exact aux_eq_lem_7661 hna h_step_13956
  set e' : (Fin 2 → ZMod p) →+ auxDef_4766 (aux_sym_10399 (aux_sym_4971 W)) :=
    φ.toAddMonoidHom.comp e with h_step_7976
  have aux_sym_7719 : Function.Injective e' := φ.injective.comp he.1
  have h_step_45124 : ∀ a, a ≠ 0 → addOrderOf (e a) = p := fun a ha => by
    rw [addOrderOf_injective e he.1 a]
    exact addOrderOf_eq_prime (eq_zero_of_zmod_prime_lem_4 a) ha
  have h_step_28292 : ∀ a, a ≠ 0 →
      (∀ c : ZMod p,
        aux_sym_9238 v ((aux_sym_10399 (aux_sym_4971 W)).baseChange (AlgebraicClosure F)) (e' (c • a)) = 1) →
      v (algebraMap F _ (aux_sym_4971 W)) ^ (p - 1) ≤
        v (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e a)) := by
    intro a ha hpos
    have h_step_26621 : addOrderOf (e' a) = p := by
      rw [addOrderOf_injective e' aux_sym_7719 a]
      exact addOrderOf_eq_prime (eq_zero_of_zmod_prime_lem_4 a) ha
    have h := h_step_18997 (AlgebraicClosure F) v
      ((aux_sym_10399 (aux_sym_4971 W)).baseChange (AlgebraicClosure F)) p (e' a) hna
      aux_sym_10268.1 hp aux_sym_8215 h_step_43156 h_step_26621 (fun k => by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact hpos _)
    rw [h_step_44097 p (e a) (h_step_45124 a ha)]
    rw [aux_sym_10268.2, inv_pow] at h
    have h_step_47541 : 0 < v (algebraMap F _ (aux_sym_4971 W)) ^ (p - 1) := by positivity
    rw [le_mul_inv_iff₀ h_step_47541, one_mul] at h
    exact h
  rcases h_step_32179 (AlgebraicClosure F) v ((aux_sym_10399 (aux_sym_4971 W)).baseChange (AlgebraicClosure F)) p e'
    hna aux_sym_10268.1
    (by omega) aux_sym_7719 with aux_sym_3246 | ⟨u, hu, h_step_39849, h_step_44515⟩
  · exfalso
    obtain ⟨e₀, he₀, aux_sym_8200⟩ := h_step_39657 F W p hΔ (by omega)
    rw [finset_prod_eq_of_weierstrass_lem he₀ he] at aux_sym_8200
    have aux_sym_6589 := congrArg v aux_sym_8200
    rw [map_one, map_mul, map_pow, map_prod] at aux_sym_6589
    have hb : ∀ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
        v (algebraMap F _ (aux_sym_4971 W)) ^ (p - 1) ≤
          v (weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e a)) :=
      fun a ha => h_step_28292 a (Finset.ne_of_mem_erase ha) (fun c => aux_sym_3246 _)
    have hle := Finset.prod_le_prod₀ (fun a _ => by positivity) hb
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
    have h_step_22545 := mul_le_mul_of_nonneg_left hle
      (by positivity : (0 : ℝ) ≤ v (p : AlgebraicClosure F) ^ (12 * (p - 1)))
    rw [aux_sym_6589, hvp, h_step_20349, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (by positivity)] at h_step_22545
    have aux_sym_4200 : 0 < -aux_sym_7900 w (p : F) * ((12 * (p - 1) : ℕ) : ℤ) +
        -aux_sym_7900 w (aux_sym_4971 W) * (((p - 1) * (p ^ 2 - 1) : ℕ) : ℤ) := by
      have h1 : 1 ≤ p := by omega
      have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      have h3 : (0 : ℤ) < (p : ℤ) - 1 := by
        have : (5 : ℤ) ≤ p := by exact_mod_cast aux_sym_8215
        omega
      nlinarith
    exact absurd h_step_22545 (not_le.mpr (one_lt_zpow₀ hq aux_sym_4200))
  · refine ⟨v, D, u, h_step_50115, hu, h_step_28292 u hu h_step_39849, ?_,
      fun ζ hζ => h_step_26262 F w p v D ζ hp h_step_50115 hwp hζ⟩
    intro σ hσ
    have h_step_19508 := h_step_13017 σ hσ
    obtain ⟨s, hs, h_step_22458⟩ := h_step_27194 σ
    have h_step_44887 : ∀ a, ∃ b, e b = aux_sym_5431 W σ (e a) := fun a => by
      obtain ⟨b, hb⟩ := he.2 (aux_sym_5431 W σ (e a)) (by
        rw [← map_nsmul, ← map_nsmul, eq_zero_of_zmod_prime_lem_4, map_zero, map_zero])
      exact ⟨b, hb⟩
    choose g hg using h_step_44887
    let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := g
        map_zero' := he.1 (by rw [hg, map_zero, map_zero])
        map_add' := fun a b => he.1 (by rw [map_add, hg, hg, hg, map_add, map_add]) }
    have hpos : ∀ a,
        aux_sym_9238 v ((aux_sym_10399 (aux_sym_4971 W)).baseChange (AlgebraicClosure F)) (e' (g a)) =
        aux_sym_9238 v ((aux_sym_10399 (aux_sym_4971 W)).baseChange (AlgebraicClosure F)) (e' a) := fun a => by
      change aux_sym_9238 _ _ (φ (e (g a))) = aux_sym_9238 _ _ (φ (e a))
      rw [hg, h_step_22458, eq_of_weierstrass_lem_62 _ _ hs, of_weierstrass_alg_hom_lem_2 (aux_sym_10399 (aux_sym_4971 W)) v σ h_step_19508]
    obtain ⟨s', hs', hG⟩ := zmod_eq_of_prime_lem_3 (by omega) G u (fun a => h_step_44515 (g a) a (hpos a))
    refine ⟨s', hs', fun a => ?_⟩
    obtain ⟨c, hc⟩ := hG a
    exact ⟨c, by rw [← hg]; exact congrArg e hc⟩

end AuxNs3019
