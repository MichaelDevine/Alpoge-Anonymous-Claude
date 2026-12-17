module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField21
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateFieldLe2
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHomEq3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix41

@[expose] public section

namespace AuxNs3019
namespace AuxNs2974

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def aux_sym_245 {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem eq_of_zmod_prime_lem_15 {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem det_eq_of_matrix_zmod_lem_5 {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    aux_sym_245 (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * aux_sym_245 x y * M.det := by
  simp [aux_sym_245, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem aux_lem_477 {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem of_prime_lem_127 (p : ℕ) (hp : p.Prime) (h_step_41701 : 20 ≤ p) :
    ∃ n s k, auxDef_9115 p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold auxDef_9115
  have h_step_21241 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h_step_54981 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h_step_54981 with h_step_54981 | h_step_54981
  · rcases h_step_21241 with h_step_21241 | h_step_21241 | h_step_21241 | h_step_21241
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases h_step_21241 with h_step_21241 | h_step_21241 | h_step_21241 | h_step_21241
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (aux_sym_3730 : WeierstrassCurve K)

private theorem aux_eq_lem_4411 (h : weierstrassDef_52 v aux_sym_3730) : aux_sym_9238 v aux_sym_3730 0 = 1 := by
  have : √(v aux_sym_3730.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [aux_sym_9238, this]

private theorem aux_le_lem_10531 (h : weierstrassDef_52 v aux_sym_3730) (P : aux_sym_3730.toAffine.Point) :
    √(v aux_sym_3730.b₈) ≤ aux_sym_9238 v aux_sym_3730 P ∧ aux_sym_9238 v aux_sym_3730 P ≤ 1 ∧ 0 < aux_sym_9238 v aux_sym_3730 P := by
  have h_step_21241 : 0 < v aux_sym_3730.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v aux_sym_3730.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr h_step_21241).trans_le (le_max_right _ _)

variable (hL : weierstrassMultisetDef_2) (aux_sym_6589 : IsNonarchimedean v) (h : weierstrassDef_52 v aux_sym_3730)
include hL aux_sym_6589 h

private theorem aux_eq_lem_13078 (P Q : aux_sym_3730.toAffine.Point) (hQ : aux_sym_9238 v aux_sym_3730 Q = 1) :
    aux_sym_9238 v aux_sym_3730 (P + Q) = aux_sym_9238 v aux_sym_3730 P := by
  obtain ⟨hs, hs1, hs0⟩ := aux_le_lem_10531 v aux_sym_3730 h P
  have h_step_25479 := hL K v aux_sym_3730 aux_sym_6589 h P Q _ 1 rfl hQ.symm
  have h_step_21241 : v aux_sym_3730.b₈ / (aux_sym_9238 v aux_sym_3730 P * 1) ≤ aux_sym_9238 v aux_sym_3730 P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left h_step_21241, mul_one] at h_step_25479
  have hm : aux_sym_9238 v aux_sym_3730 (P + Q) ∈
      ({aux_sym_9238 v aux_sym_3730 (P + Q), aux_sym_9238 v aux_sym_3730 (P - Q)} : Multiset ℝ) := by simp
  rw [h_step_25479] at hm
  simpa using hm

private theorem aux_eq_lem_8187 (Q : aux_sym_3730.toAffine.Point) :
    aux_sym_9238 v aux_sym_3730 (-Q) = aux_sym_9238 v aux_sym_3730 Q := by
  obtain ⟨hs, hs1, hs0⟩ := aux_le_lem_10531 v aux_sym_3730 h Q
  have h_step_25479 := hL K v aux_sym_3730 aux_sym_6589 h 0 Q 1 _ (aux_eq_lem_4411 v aux_sym_3730 h).symm rfl
  have h_step_21241 : v aux_sym_3730.b₈ / (1 * aux_sym_9238 v aux_sym_3730 Q) ≤ 1 * aux_sym_9238 v aux_sym_3730 Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left h_step_21241, one_mul] at h_step_25479
  have hm : aux_sym_9238 v aux_sym_3730 (0 - Q) ∈
      ({aux_sym_9238 v aux_sym_3730 (0 + Q), aux_sym_9238 v aux_sym_3730 (0 - Q)} : Multiset ℝ) := by simp
  rw [h_step_25479] at hm
  simpa using hm

private theorem aux_sym_1760 (P Q : aux_sym_3730.toAffine.Point)
    (hPQ : aux_sym_9238 v aux_sym_3730 P = aux_sym_9238 v aux_sym_3730 Q) :
    aux_sym_9238 v aux_sym_3730 (P + Q) = 1 ∨ aux_sym_9238 v aux_sym_3730 (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := aux_le_lem_10531 v aux_sym_3730 h P
  have h_step_25479 := hL K v aux_sym_3730 aux_sym_6589 h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at h_step_25479
  have hm : (1 : ℝ) ∈ ({1, max (aux_sym_9238 v aux_sym_3730 P * aux_sym_9238 v aux_sym_3730 P)
      (v aux_sym_3730.b₈ / (aux_sym_9238 v aux_sym_3730 P * aux_sym_9238 v aux_sym_3730 P))} : Multiset ℝ) := by simp
  rw [← h_step_25479] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem eq_of_weierstrass_alg_hom_lem (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) :
    (aux_sym_5431 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : auxDef_4766 W) = 0 from rfl, map_zero]
    simp
  | some h => simp [aux_sym_5431, WeierstrassCurve.Affine.Point.map_some]


private theorem aux_eq_lem_14081 {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hf : ∀ a, ∃ c : ZMod p, f a = c • a) : ∃ c : ZMod p, ∀ a, f a = c • a := by
  obtain ⟨c₀, h₀⟩ := hf ![1, 0]
  obtain ⟨c₁, h₁⟩ := hf ![0, 1]
  obtain ⟨c₂, h₂⟩ := hf (![1, 0] + ![0, 1])
  rw [map_add, h₀, h₁] at h₂
  have e₀ := congrFun h₂ 0
  have e₁ := congrFun h₂ 1
  simp at e₀ e₁
  refine ⟨c₀, fun a => ?_⟩
  have ha : a = a 0 • (![1, 0] : Fin 2 → ZMod p) + a 1 • ![0, 1] := by
    funext i; fin_cases i <;> simp
  rw [ha, map_add, eq_of_zmod_prime_lem_15, eq_of_zmod_prime_lem_15, h₀, h₁, e₀, e₁]
  funext i; fin_cases i <;> simp <;> ring

private theorem eq_of_zmod_lem_315 {p : ℕ} (c : ZMod p) (x y : Fin 2 → ZMod p) :
    aux_sym_245 (c • x) (c • y) = c * c * aux_sym_245 x y := by
  simp [aux_sym_245]; ring

open WeierstrassGaloisNs WeierstrassNumberFieldNs6 WeierstrassNumberFieldNs2 in
theorem aux_lem_28230 : AuxNs2974 := by
  intro hL h_step_9551 h_step_39657 h_step_50758 h_step_13551 h_step_32577 hMod F _ _ W p K hΔ hp h_step_44895 hK h_step_52772 h_step_50883
  obtain ⟨w, hw, h_step_10780⟩ := h_step_52772
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_step_20622 : 0 < aux_sym_7900 w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold aux_sym_7900; omega
  have hj : aux_sym_7900 w (aux_sym_4971 W) < 0 := by
    have h1 : w.valuation F (aux_sym_4971 W) ≠ 0 := fun h => by rw [h] at h_step_10780; exact absurd h_step_10780 (by simp)
    have h2 := h_step_10780
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold aux_sym_7900; omega
  have h_step_2288 : 0 < finrank F K := Module.finrank_pos
  have h_step_23571 : 0 < finrank ℚ F := Module.finrank_pos
  have he := finrank_le_of_prime_lem_3 w p hp
  by_contra hcon
  push Not at hcon
  have h_step_30065 : (12 : ℤ) * finrank F K * finrank ℚ F < p := by exact_mod_cast hcon
  obtain ⟨v, aux_sym_6589, h_step_28090, h_step_5122⟩ := galois_intermediate_field_ne_zero_of_prime_lem w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with h_step_50861
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [h_step_50861]; exact_mod_cast this
  have hj0 : aux_sym_4971 W ≠ 0 := by
    intro h; rw [h] at hj; simp [aux_sym_7900] at hj
  have h_step_20349 : v (algebraMap F _ (aux_sym_4971 W)) = N ^ (-aux_sym_7900 w (aux_sym_4971 W)) := h_step_28090 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-aux_sym_7900 w (p : F)) := by
    rw [← h_step_28090 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have h_step_13956 : 1 < v (algebraMap F _ (aux_sym_4971 W)) := by rw [h_step_20349]; exact one_lt_zpow₀ hN1 (by omega)
  obtain ⟨aux_sym_5737, aux_sym_8753, r, h_step_36501, hu2, aux_sym_10268, h_step_46658, e, aux_sym_7719⟩ := aux_lem_5303 h_step_9551 v aux_sym_6589 W hΔ h_step_13956
  have hoff : ∃ T : auxDef_4766 aux_sym_5737, p • T = 0 ∧
      aux_sym_9238 v (aux_sym_5737.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have h := alg_hom_le_of_weierstrass_prime_lem h_step_39657 v aux_sym_6589 aux_sym_5737 h_step_36501 aux_sym_10268 p (by omega) aux_sym_3246
    have h_step_38616 : v (algebraMap F (AlgebraicClosure F) aux_sym_5737.Δ) = N ^ (aux_sym_7900 w (aux_sym_4971 W)) := by
      rw [eq_inv_of_mul_eq_one_left h_step_46658, h_step_20349, _root_.zpow_neg, inv_inv]
    rw [hvp, h_step_38616, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    have h3 : ((p : ℤ) ^ 2 - 1) * (-aux_sym_7900 w (aux_sym_4971 W)) ≤ 12 * aux_sym_7900 w (p : F) := by
      by_contra h4
      push Not at h4
      nlinarith
    have h5 : ((p : ℤ) ^ 2 - 1) ≤ ((p : ℤ) ^ 2 - 1) * (-aux_sym_7900 w (aux_sym_4971 W)) := by
      have : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
      nlinarith
    have aux_sym_10106 : (1 : ℤ) ≤ finrank F K := by exact_mod_cast h_step_2288
    nlinarith
  obtain ⟨aux_sym_8380, h_step_7235, aux_sym_4786⟩ := hoff
  set aux_sym_3730 := aux_sym_5737.baseChange (AlgebraicClosure F) with h_step_52881
  have hx : ∀ X : auxDef_4766 W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ aux_sym_8753 := by
    intro X hX
    have h := aux_sym_7719 (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) aux_sym_8753 ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, aux_sym_9238 v aux_sym_3730 (e.symm (aux_sym_5431 W σ P)) = aux_sym_9238 v aux_sym_3730 (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have h_step_43696 : aux_sym_5431 W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [aux_sym_5431, WeierstrassCurve.Affine.Point.map_some] at h
    have h_step_38859 : (e.symm (aux_sym_5431 W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ h_step_43696, hx _ hP, eq_of_weierstrass_alg_hom_lem, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold aux_sym_9238
    rw [h_step_38859, hσ]
  obtain ⟨n, s, k, h_step_7797⟩ := of_prime_lem_127 p hp h_step_44895
  obtain ⟨κ, hκ⟩ := h_step_13551 n h_step_7797.1
  obtain ⟨ρ, hρ⟩ := h_step_32577 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, aux_sym_3024, -⟩ := hMod _ _ hc
  obtain ⟨eg, aux_sym_1305, ζ, hbg, -, hζ, hact⟩ := h_step_50758 F W p n s k κ ρ ι τ μ hΔ (by omega) h_step_7797 hκ hρ aux_sym_3024
  have h_step_35904 : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  let S : AddSubgroup (Fin 2 → ZMod p) :=
    { carrier := {a | aux_sym_9238 v aux_sym_3730 (e.symm (eg a)) = 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        rw [aux_eq_lem_13078 v aux_sym_3730 hL aux_sym_6589 aux_sym_10268 _ _ hb, ha]
      zero_mem' := by simp [aux_eq_lem_4411 v aux_sym_3730 aux_sym_10268]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        rw [aux_eq_lem_8187 v aux_sym_3730 hL aux_sym_6589 aux_sym_10268, ha] }
  have h_step_50922 : ∀ a, a ∈ S ↔ aux_sym_9238 v aux_sym_3730 (e.symm (eg a)) = 1 := fun a => Iff.rfl
  obtain ⟨a₀, ha₀⟩ := hbg.2 (e aux_sym_8380) (by rw [← map_nsmul, h_step_7235, map_zero])
  have h_step_40791 : a₀ ∉ S := by
    rw [h_step_50922, ha₀, e.symm_apply_apply]
    exact aux_sym_4786
  have aux_sym_4595 : ∀ (c : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → c • a ∈ S := by
    intro c a ha
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha m
  have hfix : ∀ σ ∈ K.fixingSubgroup, (∀ y, v (σ y) = v y) → σ ζ = ζ := by
    intro σ h_step_45491 hσ
    obtain ⟨t, g, h_step_25150, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := aux_lem_477 eg hbg.1 hbg.2 eg (aux_sym_5431 W σ)
    have h_step_39849 : ∀ a, ∃ c : ZMod p, f a = c • a := by
      intro a
      have hpa : p • eg a = 0 := by
        rw [← map_nsmul]
        have : p • a = 0 := by funext i; simp
        rw [this, map_zero]
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (h_step_50883 σ h_step_45491 (eg a) hpa)
      refine ⟨(m : ZMod p), hbg.1 ?_⟩
      rw [hf, ← hm, Int.cast_smul_eq_zsmul, map_zsmul]
    obtain ⟨c, hc⟩ := aux_eq_lem_14081 f h_step_39849
    have aux_sym_6094 : (c - 1) • a₀ ∈ S ∨ (c + 1) • a₀ ∈ S := by
      have heq : aux_sym_9238 v aux_sym_3730 (e.symm (eg (f a₀))) =
          aux_sym_9238 v aux_sym_3730 (e.symm (eg a₀)) := by
        rw [hf, hinv σ hσ]
      rcases aux_sym_1760 v aux_sym_3730 hL aux_sym_6589 aux_sym_10268 _ _ heq with h1 | h1
      · right
        rw [h_step_50922, add_smul, one_smul, ← hc, map_add, map_add]
        exact h1
      · left
        rw [h_step_50922, sub_smul, one_smul, ← hc, map_sub, map_sub]
        exact h1
    have hc1 : c = 1 ∨ c = -1 := by
      rcases aux_sym_6094 with h | h
      · left
        by_contra h1
        apply h_step_40791
        have := aux_sym_4595 (c - 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h1), one_smul] at this
      · right
        by_contra h1
        apply h_step_40791
        have h2 : c + 1 ≠ 0 := fun h3 => h1 (eq_neg_of_add_eq_zero_left h3)
        have := aux_sym_4595 (c + 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
    have hfg : ∀ a, f a = ![a 0, t * a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      rw [hf, hg]
    have ht : c * c = t := by
      have h1 := det_eq_of_matrix_zmod_lem_5 t ![1, 0] ![0, 1] g.1
      rw [← hfg, ← hfg, hc, hc, eq_of_zmod_lem_315, Matrix.SpecialLinearGroup.det_coe] at h1
      simpa [aux_sym_245] using h1
    have aux_sym_799 : t = 1 := by
      rw [← ht]; rcases hc1 with h | h <;> simp [h]
    rw [h_step_25150, aux_sym_799, ZMod.val_one, pow_one]
  have h1 := h_step_5122 K hK ζ h_step_35904 hζ1 hfix
  have aux_sym_10106 : (1 : ℤ) ≤ finrank F K := by exact_mod_cast h_step_2288
  have h7 : (1 : ℤ) ≤ finrank ℚ F := by exact_mod_cast h_step_23571
  nlinarith

end AuxNs2974
end AuxNs3019
