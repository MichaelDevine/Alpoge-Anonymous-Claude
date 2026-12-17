import Proofs.MvPolynomial.MvpolyMatrixFinrankLe4
import Proofs.MvPolynomial.MvpolyPolyMatrix176
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq10

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs3977
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_5562 aux_sym_6671.aux_sym_2902.aux_sym_463
open aux_sym_7836 (aux_sym_10647)
open W (aux_sym_816 AuxNs79)
open aux_sym_2962.AuxNs5446 (aux_iff_lem_1971)
variable {D : AuxStruct54}
theorem aux_le_lem_8322 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {S : aux_sym_10109} (sz : aux_sym_4729.AuxNs4961.aux_sym_1601 D aux_sym_6930) (aux_sym_5344 : aux_sym_4729.AuxNs301.auxDef_502 S D D.n aux_sym_6930) (c : aux_sym_10278.AuxNs363 D) :
    ∃ w r z, ∃ Δ ≤ aux_sym_4729.A 9 aux_sym_6930, AuxNs79 D 3 w (r := r) z Δ := by
  have := aux_sym_4729.AuxNs4961.det_le_lem_20 aux_sym_8675 sz
  obtain ⟨_, _, _, _, h⟩ := aux_sym_5344
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((aux_sym_9261 D.L ℤ).det.natAbs + 3) 3 c.cut.aux_sym_10990.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) aux_eq_lem_4667).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, e⟩
theorem aux_lem_17827 (cn : aux_sym_10665.auxDef_10560) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_5862 : auxDef_6380) (S : aux_sym_10109) : aux_sym_4729.AuxNs301.auxDef_4046 S := by
  intro fr D aux_sym_6930 cr aux_sym_9322 aux_sym_5344
  have aux_sym_8675 := aux_sym_9322.aux_sym_7269
  have := aux_sym_9322.sz.1
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  obtain ⟨w, r, z, Δ, _, E⟩ := aux_le_lem_8322 aux_sym_8675 aux_sym_9322.sz aux_sym_5344 cr
  obtain ⟨c, PP, re, -, aux_sym_2767, -⟩ := aux_sym_4729.AuxNs301.B.aux_sym_27 aux_sym_9322.red
  obtain ⟨c1, _, aux_sym_2030⟩ := aux_sym_9322.aux_sym_8198
  obtain ⟨c2, _, el⟩ := aux_sym_9322.aux_sym_8719
  obtain ⟨aux_sym_10146, _, fx⟩ : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs301.auxDef_7797 D.n 1 c := ⟨_, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, (fr D.n).2.2.2.2 1⟩
  obtain ⟨s, _, hs⟩ := aux_sym_4729.AuxNs301.B.aux_le_lem_7835 aux_sym_8675 aux_sym_9322.sz
  obtain ⟨Y, hY, aux_sym_9633⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (aux_sym_6930 * T ^ 2 + D.n + 2) ^ c1) ∧ aux_sym_207 Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow⟩
  have : Y 2 ≤ aux_sym_4729.A 9 aux_sym_6930 := by rw [hY]; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
  obtain ⟨e, aux_sym_7933, he⟩ := aux_sym_4729.AuxNs4961.aux_le_lem_2282 (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ aux_sym_10146)
    (by repeat' first | exact aux_sym_9633 | exact .aux_decl_6 | exact .aux_sym_2745 _ | apply aux_sym_207.add | apply aux_sym_207.mul | apply aux_sym_207.pow)
  refine ⟨e, aux_sym_7933.trans (by beta_reduce; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun y U B M o de aux_sym_1372 M0 aux_sym_7414 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := aux_sym_298.aux_sym_9507.aux_lem_7335 hγ
  refine aux_lem_3410 cn aux_sym_6198 lv aux_sym_6849 hγ (aux_sym_10256 D U y o).2.2.2.1 ?_
  replace o := (aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).1
  replace de := aux_sym_122.aux_lem_17073 g de
  replace aux_sym_1372 : aux_sym_6671.E.aux_sym_2561 D (U.map (aux_sym_5088 γ).mulVecLin) := aux_sym_1372.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : aux_sym_7426 ℚ γ *ᵥ aux_sym_7426 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]
    rw [← aux_lem_18597 g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (aux_eq_lem_10532 γ).2, ← mulVec_mulVec, aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [aux_lem_18597 g]
  generalize U.map (aux_sym_5088 γ).mulVecLin = U at o de aux_sym_1372
  generalize aux_sym_47 γ y = y at o hr
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := gen aux_sym_10256 o aux_sym_1372
  obtain ⟨t, x, m, p, n, b⟩ := aux_sym_2030 U y _ _ G o (aux_sym_5562.mono (aux_sym_2767 P hP U y B hr o de).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, aux_sym_6544, aux_sym_1186, -, aux_sym_9071⟩ := (el x m.1 t _ (aux_lem_313 p)).2 (aux_sym_5562.aux_sym_2926 b fun i => aux_sym_5562.aux_sym_2926 (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := aux_sym_1186.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨aux_sym_6544, aux_sym_1186, aux_eq_lem_2494 (fun b => (aux_sym_9071 b).2) (aux_lem_313 p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ aux_decl_816 (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [aux_decl_816, sub_mulVec, sub_eq_zero]) (aux_sym_9071 b)
  obtain ⟨l1, aux_sym_1247⟩ := aux_decl_55 aux_sym_10256 aux_sym_5791 ((aux_sym_5791 D U y o).1 x m).1 p (aux_lem_4423 (d2 0).1) z fun b q => aux_sym_8244 _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [aux_sym_4818, ← l1, ← aux_sym_1247] at k
  rw [Fin.sum_univ_one] at d1
  refine aux_lem_9834 (aux_sym_5862 D w r _ Δ M _ y x _ E M0 aux_sym_7414 (aux_sym_10256 D U y o).2.2.2.1 ⟨m.1, aux_sym_2070.2 (aux_le_lem_1761 le_rfl) m.2⟩
    (aux_lem_9834 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr
end aux_sym_6671.aux_sym_2639.AuxNs3977
namespace aux_sym_6671.aux_sym_2639.AuxNs3977
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_5562 aux_sym_6671.aux_sym_2902.aux_sym_463 aux_sym_6671.aux_sym_2902.aux_sym_6501
open aux_sym_9078 (matrixDef_73)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_decl_297)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : AuxStruct54}
theorem finset_card_le_lem_17 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_9828 : auxDef_11408) (_ : D.n ≤ aux_sym_6930)
    (aux_sym_10448 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_11365 D c) {Cb : ℝ} (_ : ⌈Cb⌉₊ ≤ aux_sym_6930) (c : ℝ) : ∃ k ≤ aux_sym_4729.A 20 aux_sym_6930, ∀ P P', aux_sym_4729.AuxNs301.B.auxDef_4637 D P c aux_sym_6930 → aux_sym_4729.AuxNs301.B.auxDef_4637 D P' c aux_sym_6930 →
    aux_sym_4729.AuxNs301.B.auxDef_1335 D P P' c Cb → aux_sym_4729.AuxNs301.B.auxDef_1335 D P' P' c Cb → ∀ y U (B : ℕ), D.aux_sym_22 P c y → D.AuxNs458 U y → D.AuxNs313 U B →
    ∃ S : Finset (aux_sym_3583 D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.aux_sym_179 (D.aux_sym_5619 U) y, ∀ γ ∈ D.aux_sym_5807 3, aux_sym_2902.AuxNs2409 D (D.aux_sym_5619 U) t x →
      |aux_decl_12 D t t| ≤ B → D.aux_sym_22 P' c (aux_sym_47 γ x) → aux_sym_47 γ x ∈ S := by
  obtain ⟨a, _, ha⟩ := aux_sym_10448
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  obtain ⟨k, kl, hk⟩ := aux_sym_4729.AuxNs4961.eval_le_lem_25 ((2 * (C aux_sym_6930 * (((C aux_sym_6930 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈Cb⌉₊ * (.X + 1) + C ⌈Cb⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk kl
  simp only [Fintype.card_prod, Fintype.card_fin] at kl
  refine ⟨k, kl.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun P P' h1 h2 h3 h4 y U B r aux_sym_1530 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, aux_sym_1860, -⟩ := aux_sym_10256 D U y aux_sym_1530.1
  obtain ⟨s, v, aux_sym_2167, -⟩ := h1 U y B r aux_sym_1530.1 d
  obtain ⟨N, nb, aux_sym_9322⟩ := (ha (D.aux_sym_5619 U) _ ((ha U _ s).2 ⊥ (show (⊥ : aux_sym_5898 D.n) ≤ _ from bot_le)).2).1 y aux_sym_1860
  obtain ⟨S, S1, aux_sym_7370⟩ := aux_decl_297 (aux_sym_6930 * N ^ 2 + ⌈Cb⌉₊ * (B + 1) + ⌈Cb⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : aux_sym_3583 D.n ℝ) => ∃ V t, D.aux_sym_5787 V p ∧ D.AuxNs244 V N (of fun i j => d (0, i, j)) ∧
      aux_sym_2902.AuxNs2409 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - matrixDef_73 (of fun i j => d (2, i, j)) *ᵥ y ∈ aux_sym_4713 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ ⟨V', t', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩
    obtain rfl := le_antisymm (aux_sym_5684 a2 a1 fun _ => (aux_sym_6691.2 _).1) (aux_sym_5684 aux_sym_6691 aux_sym_8407 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (aux_injective_lem_139 D.mem
      (by rw [aux_eq_lem_12982, aux_eq_lem_12982, aux_sym_6438, aux_sym_9087] : ad D.L ℚ (aux_sym_7755 t) = ad D.L ℚ (aux_sym_7755 t'))) i)
    refine aux_eq_lem_4048 aux_sym_5791 aux_sym_8407 ⟨a1.1, ((aux_sym_4713 V).smul_mem_iff (aux_decl_421 aux_sym_2167).ne').1 ?_⟩ a3 aux_sym_5404
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem aux_sym_6135 aux_sym_7089)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (aux_sym_122.aux_sym_79 lv aux_sym_6849 g ((aux_sym_5791 D _ y aux_sym_1860).1 x m).1).1
  obtain ⟨-, v', h_step_7448, aux_sym_8407⟩ := h2 _ _ N r' o' (aux_sym_122.aux_lem_17073 g aux_sym_9322)
  have p' := aux_lem_30875 g pi
  have aux_sym_6691 := h4 _ _ _ _ (B + 1 : ℕ) r' r' (aux_sym_3752 (aux_lem_313 p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← trace_eq_lem_82, ← aux_decl_12, aux_eq_lem_15963 g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have aux_sym_5404 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [aux_eq_lem_13430, aux_eq_lem_13430, transpose_mul, mul_assoc, aux_eq_lem_12043 g, ← mul_assoc, aux_sym_2364 aux_sym_2167 (aux_sym_10867 aux_sym_1530 m).1, ← mul_assoc]
    refine congrArg (· * _) (aux_lem_10768 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_sym_122.aux_lem_31129, aux_sym_122.aux_lem_31129, aux_sym_122.aux_eq_lem_5950 (aux_sym_10256 D _ y aux_sym_1860).2.2.2.1 m.2
      (aux_sym_2070.2 (aux_le_lem_1761 le_rfl) (aux_decl_233 aux_sym_2167 b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact aux_sym_7726 aux_sym_2167 aux_sym_1530.1)
  refine aux_sym_7370 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_step_7448, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(aux_sym_8407 i j).trans (Nat.cast_le.2 (by omega)), (aux_sym_119 (aux_sym_6691 i j)).trans (Nat.cast_le.2 (by omega)),
      (aux_sym_119 (aux_sym_5404 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := aux_sym_115 aux_sym_1530.1 (aux_decl_233 aux_sym_2167 (y - u)) fun z k => (aux_decl_287 aux_sym_2167 _ k).trans (mul_eq_zero_of_right _ ((aux_eq_lem_3627 _ _).trans
      (((aux_sym_9828 D).2 y aux_sym_1530.1.1).2.2 U ((aux_sym_5655 D U y).2 aux_sym_1530).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, aux_sym_838 aux_sym_2167 aux_sym_1530.1 hu] at e
    change (B : ℝ) • matrixDef_73 γ.1 *ᵥ x - matrixDef_73 (γ.1 * v) *ᵥ y ∈ _
    rw [aux_eq_lem_13430, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact aux_sym_122.aux_mem_lem_127 (Submodule.smul_mem _ _ (add_mem m.2 hz))
theorem aux_lem_19455 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (c2 : F.aux_sym_2246) (m0 : aux_sym_67) (c1 : AuxNs335) (aux_sym_1771 : aux_sym_9258) (aux_sym_7413 : auxDef_10222)
    (aux_sym_9828 : auxDef_11408) (aux_sym_3262 : aux_sym_7836) (pc : aux_sym_5976) (aux_sym_1338 : auxDef_6274) (aux_sym_8421 : aux_sym_3388) (S : aux_sym_10109) : aux_sym_4729.AuxNs301.auxDef_1313 S := by
  classical
  intro D aux_sym_6930 aux_sym_9322
  have aux_sym_8675 := aux_sym_9322.aux_sym_7269
  obtain ⟨c, PP, re, _, aux_sym_2767, Cb, aux_sym_3044, bs⟩ := aux_sym_4729.AuxNs301.B.aux_sym_27 aux_sym_9322.red
  obtain ⟨K, _, aux_sym_9222⟩ := finset_card_le_lem_17 aux_sym_8675 lv aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_6849 aux_sym_9828 aux_sym_9322.sz.1 aux_sym_9322.aux_sym_10448 aux_sym_3044 c
  obtain ⟨e, el, he⟩ := aux_sym_4729.AuxNs4961.eval_le_lem_25 (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675), fun y k₀ U t x B hk aux_sym_1530 de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_step_47765 := (aux_sym_6849 D D _ U y ((lv D 3).2 γ g) aux_sym_1530.1).2.2.2.2 aux_sym_1530
  rw [aux_sym_122.aux_eq_lem_9447] at h_step_47765
  choose! Q aux_sym_5078 hQ using fun P' (h' : P' ∈ PP) => aux_sym_9222 P P' (aux_sym_2767 P hP) (aux_sym_2767 P' h') (bs P hP P' h') (bs P' h' P' h') _ _ B hr h_step_47765 (aux_sym_122.aux_lem_17073 g de)
  obtain ⟨k₁, i₁, d₁⟩ := (aux_sym_8421 D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (aux_sym_8421 D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, aux_sym_5312, aux_sym_3836, -⟩ := aux_eq_lem_11987 aux_sym_10256 aux_sym_5655 c2 m0 c1 aux_sym_1771 aux_sym_7413 m aux_sym_1530 h
    obtain ⟨t', p, q⟩ := aux_eq_lem_13497 m0 aux_sym_3262 pc aux_sym_1338 mv (k D v' v aux_sym_5312.symm U U aux_sym_3836).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (aux_sym_122.aux_sym_7798 g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' _ _ (aux_lem_18597 g ▸ (aux_sym_122.aux_sym_79 lv aux_sym_6849 g (aux_sym_10256 D U y aux_sym_1530.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (aux_lem_18597 g ▸ aux_lem_30875 g p) (by rwa [aux_eq_lem_15963 g, q]) r⟩, _, aux_sym_122.aux_sym_10662 β γ x' ▸
        ((m0 D (auxDef_13783 _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (aux_sym_5078 P' h').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) le_rfl)))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => aux_sym_1274 lv aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_6849 c2 m0 c1 aux_sym_1771 aux_sym_7413 m m' aux_sym_1530 h⟩
end aux_sym_6671.aux_sym_2639.AuxNs3977
