import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_6501
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)

theorem aux_le_lem_4116 {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem aux_le_lem_1669 {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

open IntermediateField in
theorem aux_sym_4696 {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∃ e : ℕ, ∀ d (x : κ → ℂ), aux_sym_9078.F.AuxNs823 ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ e * d := by
  refine ⟨finrank ℚ ℚ⟮ζ⟯, fun d x ⟨L, fL, aux_sym_5214, hL⟩ => ⟨Module.finrank_pos.trans_le aux_sym_5214, ?_⟩⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ aux_sym_5214))⟩

theorem aux_lem_28396 : auxDef_1120 := by
  intro aux_sym_712 t0 aux_sym_9739 S aux_sym_6827 ht lt D
  obtain ⟨c₁, aux_sym_6827⟩ := aux_sym_6827 D
  obtain ⟨c₂, lt⟩ := lt D
  obtain ⟨c₃, ht⟩ := ht D
  replace aux_sym_9739 := (aux_sym_9739 D).2
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ y k, (S.C D).AuxStruct101 k y → finrank ℚ (D.aux_decl_364 y) < r →
      ∃ N, D.AuxStruct232 y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := aux_sym_712.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun y k hk hr => ?_⟩
      have e := (aux_sym_9739 y hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht y k _ hk hN
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (finrank ℚ k : ℝ) ≤ (finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨U, X, n0, aux_sym_1530, nm, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := aux_sym_6827 y k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((aux_le_lem_1669 (by positivity)
          (aux_le_lem_4116 p2 (aux_le_lem_4116 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨y₁, k₁, i₁, d₁, r₁, up⟩ := lt y k U X hk aux_sym_1530 nm n0 nd
        obtain ⟨N₁, c1, aux_sym_8407⟩ := ih y₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast aux_sym_8407).trans
          (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((aux_le_lem_1669 (by positivity)
          (aux_le_lem_4116 p2 (aux_le_lem_4116 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (finrank ℚ (aux_sym_3583 D.n ℚ) + 1)
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨e, fl⟩ := aux_sym_4696 (κ := Fin ((S.C D).r 3)) hζ
  refine ⟨(e + 2) ^ b, b, fun d y hy hd => ?_⟩
  obtain ⟨d0, k, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_6987⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.aux_decl_364 y)))
  refine ⟨N, hN.trans ?_, (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((aux_sym_9739 y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem aux_lem_451 {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem aux_le_lem_5930 {n : ℕ} (a b : aux_sym_3583 n ℤ) {s : ℤ} (h : ∀ i, |a i| ≤ s) : |a ⬝ᵥ b| ≤ s * ∑ i, |b i| := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)))

theorem aux_sym_9357 (D : AuxStruct54) (t : aux_sym_3583 D.n ℤ) : ∃ B : ℕ, ∀ (v : aux_sym_5046 D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |aux_decl_12 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (aux_sym_9261 D.L ℤ i j))
  refine ⟨T ^ 2 * K, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ aux_le_lem_5930 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(aux_sym_9261 D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (aux_le_lem_5930 w _ a)
  refine (aux_le_lem_5930 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring

theorem aux_lem_12959 : auxDef_4158 := by
  classical
  intro re aux_sym_2767 lv aux_sym_6849 m0 pt t1 t2 aux_sym_9222 aux_sym_8421 aux_sym_9739 aux_sym_7625 S D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C aux_sym_2767 using fun P => aux_sym_2767 D P c c0
  choose κ aux_sym_9222 using fun P P' => aux_sym_9222 D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := aux_sym_9357 D t
  obtain ⟨κ', aux_sym_7625⟩ := aux_sym_7625 D
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, C P ≤ A := ⟨PP.sup fun P => ⌈C P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈C P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K + κ', fun y₀ k U₀ X hk₀ h_step_35773 h_step_44909 aux_sym_1576 h_step_33260 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk₀.1
  have aux_sym_1524 := (((lv D 3).1 γ).1 hγ).1
  have hk := (aux_sym_8421 D _ k y₀ hk₀).1 γ hγ
  obtain ⟨-, -, -, cm, aux_sym_1530⟩ := aux_sym_6849 D D _ U₀ y₀ ((lv D 3).2 γ aux_sym_1524) h_step_35773.1
  rw [aux_sym_122.aux_eq_lem_9447] at cm aux_sym_1530
  replace aux_sym_1530 := aux_sym_1530 h_step_35773
  have de := aux_sym_122.aux_lem_17073 aux_sym_1524 h_step_33260
  have le : U₀.map (aux_sym_5088 γ).mulVecLin ≤ D.aux_decl_364 (aux_sym_47 γ y₀) := (Submodule.map_mono h_step_44909).trans cm.ge
  have aux_sym_4243 : finrank ℚ (D.aux_decl_364 (aux_sym_47 γ y₀)) ≤ finrank ℚ (D.aux_decl_364 y₀) := cm ▸ Submodule.finrank_map_le _ _
  have ne : U₀.map (aux_sym_5088 γ).mulVecLin ≠ ⊥ := fun e => aux_sym_1576 (le_bot_iff.1 fun a ha => by
    have z : aux_sym_7426 ℚ γ *ᵥ a = 0 := e.le ⟨a, ha, rfl⟩
    rw [← one_mulVec a, ← (aux_eq_lem_10532 γ).2, ← mulVec_mulVec, z, mulVec_zero]
    exact zero_mem _)
  have back : ∀ N, D.AuxStruct232 (aux_sym_47 γ y₀) N → D.AuxStruct232 y₀ N := fun N h => by
    have := (((aux_sym_9739 D).2 _ hr.1).2 N h).1 γ⁻¹ (inv_mem hγ)
    rwa [← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324] at this
  generalize U₀.map (aux_sym_5088 γ).mulVecLin = U at aux_sym_1530 de le ne
  clear cm
  generalize aux_sym_47 γ y₀ = y at hr hk aux_sym_1530 le aux_sym_4243 back
  obtain ⟨v, aux_sym_6589, aux_sym_2167⟩ := aux_sym_2767 P U y X hr aux_sym_1530.1 de
  obtain ⟨y₁, w, aux_sym_6069⟩ := t1 D t U y X v pt aux_sym_1530.1 ⟨de.1, aux_sym_2167⟩
  choose Q aux_sym_5078 hQ using fun P' => aux_sym_9222 P P' y U X (B * (A * X ^ 2) ^ 2) hr aux_sym_1530 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (aux_sym_6589 p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := (aux_sym_8421 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (aux_sym_8421 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, aux_sym_6438⟩ := t2 D _ σ y u U _ y₁ mk aux_sym_1530 w aux_sym_6069
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (aux_sym_6438 ▸ tr) r'⟩, _,
      ((m0 D (auxDef_13783 (S.C D)) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    fun P' h => (aux_sym_5078 P').trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h))
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((aux_lem_451 le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((aux_sym_9739 D).1 U _ y y₁ aux_sym_1530 le ne w aux_sym_6069)).trans_le aux_sym_4243, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := aux_sym_7625 U y y₁ X N₁ aux_sym_1530.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end aux_sym_6671.aux_sym_2902.aux_sym_6501
