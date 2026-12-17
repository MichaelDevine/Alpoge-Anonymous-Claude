import Proofs.Matrix.MatrixDetTraceLe15
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankLe3
import Proofs.Matrix.MatrixFinrankSubmodule
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank16

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_6501
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
theorem aux_le_lem_7847 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {D : AuxStruct54} (z : aux_sym_4729.AuxNs4961.aux_sym_1601 D aux_sym_6930) {t : aux_sym_3583 D.n ℤ} (l : ∀ i, |t i| ≤ aux_sym_6930) : ∃ B ≤ aux_sym_4729.A 9 aux_sym_6930, ∀ (v : aux_sym_5046 D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |aux_decl_12 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (aux_sym_9261 D.L ℤ i j))
  have u : ∀ {f : Fin D.n → ℤ} {a : ℕ}, (∀ i, f i ≤ a) → ∑ i, f i ≤ (D.n * a : ℕ) := fun h =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp)
  have := z.1
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  have : T ≤ aux_sym_4729.A 1 aux_sym_6930 := (Int.ofNat_le.1 (hT.ge.trans (u l))).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  have : K ≤ aux_sym_4729.A 6 aux_sym_6930 := (Int.ofNat_le.1 (hK.ge.trans (u fun i => u (aux_sym_4729.AuxNs4685.aux_le_lem_670 z i)))).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  refine ⟨T ^ 2 * K, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ aux_le_lem_5930 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(aux_sym_9261 D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (aux_le_lem_5930 w _ a)
  refine (aux_le_lem_5930 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
theorem aux_lem_17144 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_9828 : auxDef_11408) (m0 : aux_sym_67) (t1 : AuxNs475) (t2 : aux_sym_1183) (aux_sym_8421 : aux_sym_3388)
    (aux_sym_9739 : AuxNs81) : aux_sym_4729.AuxNs4685.auxDef_3807 := by
  classical
  intro D aux_sym_10149 A aux_sym_8675 s aux_sym_3555 ⟨t, tb, pt⟩
  have aux_sym_7625 := aux_sym_463.aux_lem_33176 aux_sym_8675 lv aux_sym_5791 aux_sym_6849 aux_sym_9739 s aux_sym_3555
  obtain ⟨c, PP, ⟨c0, re⟩, _, aux_sym_2767⟩ := aux_sym_3555
  have aux_sym_9222 := fun P a P' b => aux_sym_463.aux_lem_6485 aux_sym_8675 lv aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_6849 aux_sym_9828 s (aux_sym_2767 P a).1 (aux_sym_2767 P' b).1 ((aux_sym_2767 P a).2 P' b) ((aux_sym_2767 P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := aux_le_lem_7847 aux_sym_8675 s tb
  have : A ≤ A := le_rfl
  have : aux_sym_4729.A 50 A ≤ aux_sym_4729.A 50 A := le_rfl
  have : PP.card + (B * A ^ 2 + 4 + 1) * aux_sym_4729.A 50 A + aux_sym_4729.A 50 A ≤ aux_sym_4729.A 99 A := by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  generalize aux_sym_4729.A 50 A = K at *
  intro y₀ k U₀ X hk₀ h_step_35773 h_step_44909 aux_sym_1576 h_step_33260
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
  obtain ⟨v, aux_sym_6589, aux_sym_2167⟩ := (aux_sym_2767 P hP).1 U y X hr aux_sym_1530.1 de
  obtain ⟨y₁, w, aux_sym_6069⟩ := t1 D t U y X v pt aux_sym_1530.1 ⟨de.1, aux_sym_2167⟩
  choose! Q aux_sym_5078 hQ using fun P' b => aux_sym_9222 P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr aux_sym_1530 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast aux_sym_6589 p q
  obtain ⟨k₁, i₁, d₁⟩ := (aux_sym_8421 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (aux_sym_8421 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, aux_sym_6438⟩ := t2 D _ σ y u U _ y₁ mk aux_sym_1530 w aux_sym_6069
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (aux_sym_6438 ▸ tr) r'⟩, _,
      ((m0 D (auxDef_13783 aux_sym_10149) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    aux_sym_5078
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((aux_lem_451 le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((aux_sym_9739 D).1 U _ y y₁ aux_sym_1530 le ne w aux_sym_6069)).trans_le aux_sym_4243, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := aux_sym_7625 U y y₁ X N₁ aux_sym_1530.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
open IntermediateField in
theorem aux_lem_33269 {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∀ d (x : κ → ℂ), aux_sym_9078.F.AuxNs823 ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ finrank ℚ ℚ⟮ζ⟯ * d := by
  refine fun d x ⟨L, fL, aux_sym_5214, hL⟩ => ⟨Module.finrank_pos.trans_le aux_sym_5214, ?_⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ aux_sym_5214))⟩
theorem aux_lem_12638 (t0 : F.auxDef_4846) (aux_sym_9739 : AuxNs81) : aux_sym_4729.AuxNs4685.auxDef_1058 := by
  intro D C c₁ aux_sym_8675 nb az aux_sym_6827 ht lt
  replace aux_sym_9739 := (aux_sym_9739 D).2
  have key : ∀ r : ℕ, ∃ b ≤ aux_sym_3620.aux_sym_8248 (99 * r) c₁, ∀ y k, C.AuxStruct101 k y → finrank ℚ (D.aux_decl_364 y) < r →
      ∃ N, D.AuxStruct232 y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, aux_sym_10896⟩ : ∃ a, a = (1 + c₁ + 1 + 1 + 1) * c₁ + (c₁ + (1 + (c₁ + 1 + 1) * c₁ + 1 + 1) * b + 1 + 1 + 1) * c₁ := ⟨_, rfl⟩
      have hb := aux_sym_9078.aux_sym_7320.le_of_log_lem_31 a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, aux_sym_3620.aux_le_lem_5926 aux_sym_8675 (by
        rw [aux_sym_10896]; have := aux_sym_3620.aux_le_lem_8309 (99 * r) c₁
        repeat' first | exact .aux_decl_256 (by with_reducible assumption) | exact .aux_lem_283 (by decide) | with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul),
        fun y k hk hr => ?_⟩
      clear β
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
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₁ + 1 + 1) * c₁) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₁ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast aux_sym_8407).trans
          (aux_le_lem_1669 (by positivity) (aux_le_lem_4116 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₁ by exact_mod_cast hN').trans ((aux_le_lem_1669 (by positivity)
          (aux_le_lem_4116 p2 (aux_le_lem_4116 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (finrank ℚ (aux_sym_3583 D.n ℚ) + 1)
  replace β := aux_sym_4729.AuxNs4685.aux_sym_253 aux_sym_8675 (β.trans (aux_sym_3620.aux_le_lem_3425 (aux_sym_3620.aux_sym_10407 aux_sym_8675 (by
    rw [finrank_fin_fun]; exact .mul .aux_sym_373 (.add (.aux_decl_256 nb) .aux_sym_373)))))
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  have fl := aux_lem_33269 (κ := Fin (C.r 3)) hζ
  have := aux_sym_4729.AuxNs4685.intermediate_field_finrank_le_of_complex_lem az
  generalize finrank ℚ (IntermediateField.adjoin ℚ {C.ζ 3}) = e at *
  have u : (e + 2) ^ b ≤ aux_sym_4729.A 9 c₁ := by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  intro d y hy hd
  obtain ⟨d0, k, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_6987⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.aux_decl_364 y)))
  refine ⟨N, hN.trans (le_trans ?_ (Nat.mul_le_mul u (Nat.pow_le_pow_right d0 (aux_sym_4729.AuxNs4961.up β)))), (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((aux_sym_9739 y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b
theorem aux_lem_19630 (f1 : aux_sym_2859.aux_sym_5369) (t0 : aux_sym_4729.F.auxDef_6795) (aux_sym_822 : aux_sym_4729.AuxNs4685.auxDef_1058) : aux_sym_4729.auxDef_1429 := fun F g ar D C M R s n l => by
  obtain ⟨S, nm, rfl, -⟩ := n.aux_sym_376 n
  have aux_sym_8675 : aux_sym_4729.aux_sym_6058 (F R) := s.1.trans (aux_sym_4729.AuxNs4685.aux_sym_10656 g.toAuxStruct114 R)
  have z := fun M l => aux_sym_4729.AuxNs4961.aux_sym_7446 (nm.nm D M R s l).ζ (g.aux_sym_1305 R)
  have aux_sym_2634 := z 3 ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  obtain ⟨a, b, c⟩ := ar D _ M R s n l
  have : F R ≤ F R := le_rfl
  have : aux_sym_4729.A 9 (F R) ≤ aux_sym_4729.A 9 (F R) := le_rfl
  exact aux_sym_4729.F.AuxNs1994.of_finrank_lem_10 f1 t0 _ l.1 l.2.1 (aux_sym_822 D _ _ aux_sym_8675 (s.2.1.1.trans (aux_sym_4729.AuxNs4685.aux_sym_10656 g.toAuxStruct114 R)) aux_sym_2634 a b c)
    (Nat.mul_le_mul (aux_sym_4729.AuxNs4685.intermediate_field_finrank_le_of_complex_lem (z M l)) (aux_sym_4729.AuxNs4685.intermediate_field_finrank_le_of_complex_lem aux_sym_2634)) (aux_sym_4729.AuxNs4685.aux_sym_249 g.toAuxStruct114 (i := 1) (j := 15) (by rw [Function.iterate_one]; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675))
theorem aux_lem_24458 : aux_sym_4729.AuxNs4685.auxDef_4158 := fun lt F S g re pt D R s => by
  have s' := aux_sym_4729.AuxNs4685.aux_lem_30134 s (aux_sym_4729.AuxNs4685.aux_sym_10656 g R)
  intro y k U X a b c d e
  obtain ⟨y₁, k₁, a, b, c, d⟩ := lt D _ _ s'.1 (aux_sym_4729.AuxNs4685.aux_lem_13301 s') (re D R _ s le_rfl) (pt D R _ s le_rfl) y k U X a b c d e
  have l := aux_sym_4729.AuxNs4685.aux_sym_249 g (i := 1) (j := 99) (R := R) le_rfl
  exact ⟨y₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (aux_sym_4729.AuxNs4685.aux_sym_7971 le_rfl l)), c, fun N h => (d N h).imp fun _ h => ⟨h.1, aux_sym_4729.AuxNs4685.aux_sym_7971 h.2 l⟩⟩
end aux_sym_6671.aux_sym_2902.aux_sym_6501
