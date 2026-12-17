import Proofs.General.AuxLemmas1463
import Proofs.Matrix.MatrixSubgroupComplexLe4

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10278
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_6806 aux_decl_156 auxDef_10560)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10662 aux_sym_9938 aux_sym_8275 aux_sym_1428 mem_of_complex_lem_2 aux_sym_4150 aux_sym_95)
open Z.aux_sym_9554 (aux_decl_416)
theorem aux_lem_30402 {n c : ℕ} (a : aux_sym_4729.AuxNs301.C.auxDef_6130 n c) : aux_sym_4729.AuxNs4961.aux_sym_2926 (fun h : auxDef_10688 aux_sym_5232 => h n) c := ⟨a.1, fun D l ι q δ R k s x hx d0 d1 aux_sym_6612 aux_sym_5653 sep aux_sym_3399 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(aux_sym_7793 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, aux_eq_zero_lem_2058]))]
  refine a.2 D l δ R k _ x hx d0 d1 aux_sym_6612 aux_sym_5653 fun y m => ?_
  obtain ⟨i, aux_sym_3, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, aux_sym_3399 i aux_sym_3, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
end aux_sym_6671.aux_sym_6966.Q
namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex Filter Topology Asymptotics Metric aux_sym_6671.aux_sym_10278
open aux_sym_7836 (aux_sym_83)
open W (aux_decl_190)
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_6806 aux_decl_156 auxDef_10560)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006 aux_sym_10662 aux_sym_324 aux_sym_9938 mem_of_complex_lem_2 aux_sym_4150 continuous_lem_21)
open Z.aux_sym_9554 (aux_decl_416)
attribute [local irreducible] aux_sym_7793 aux_decl_452 aux_sym_10665.aux_decl_156 AuxStruct54.aux_sym_9256
theorem aux_le_lem_8256 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (cn : auxDef_10560) (aux_sym_2468 : aux_sym_8323) (aux_sym_1771 : aux_sym_298.auxDef_11976) {n c₀ c₁ c₂ : ℕ} (_ : c₀ ≤ aux_sym_6930) (_ : c₁ ≤ aux_sym_6930) (_ : c₂ ≤ aux_sym_6930)
    (nu : aux_sym_4729.AuxNs301.C.auxDef_12880 n c₀) (aux_sym_6458 : aux_sym_4729.AuxNs301.C.auxDef_7915 n c₁) (ta : aux_sym_4729.AuxNs301.C.auxDef_6130 n c₂) : ∃ c ≤ aux_sym_4729.A 12 aux_sym_6930, aux_sym_4729.AuxNs301.C.auxDef_8331 n c := by
  classical
  obtain ⟨p0, nu⟩ := nu
  obtain ⟨p1, aux_sym_6458⟩ := aux_sym_6458
  obtain ⟨p2, ta⟩ := aux_lem_30402 ta
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ c₀ * (c₂ * 2 ^ c₂) := ⟨_, rfl⟩
  refine ⟨4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2 + 2, by subst hH; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun D Γ M Z Ξ l lv aux_sym_3399 j k hk => ?_⟩
  have N : AuxStruct196 c₀ D := fun x a y b => let ⟨u1, aux_sym_8753, aux_sym_10939, u4, _⟩ := nu D l x a y b
    ⟨u1, aux_sym_8753, aux_sym_10939, ((aux_sym_2468 D y b).2.2.1 x a).2.2.1, u4⟩
  have aux_sym_1718 := fun y : Ξ => (aux_sym_3399 y y.2).1
  have : ∀ y : Ξ, ∃ β χ, aux_sym_10278.AuxStruct76 c₁ D 1 y.1 (d := aux_decl_190 D) β χ := fun y => by
    obtain ⟨d, -, e, h⟩ := aux_sym_6458 D l 1 y ⟨⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩, mul_one _, one_mulVec _, aux_sym_1718 y⟩
    obtain rfl := e rfl
    exact h
  choose β χ ch using this
  obtain ⟨m, g, m0, m1, hg⟩ := aux_sym_7090 j
  have aux_sym_5270 : (4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2) * ((Z + 2) ^ 2 * (j + 1)) ≤ k := by
    rw [pow_add, mul_assoc] at hk
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans hk
  have aux_sym_5336 : c₀ * c₂ * 2 ≤ k := (le_add_self.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans aux_sym_5270
  have aux_sym_5555 : 256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) ≤ k / 4 := (Nat.le_div_iff_mul_le four_pos).2
    (le_trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ le_self_add)) aux_sym_5270)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (by positivity) aux_sym_5336)
  have c1 : (1 : ℝ) ≤ c₁ := Nat.one_le_cast.2 p1
  have aux_sym_1112 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have A1 := one_le_pow₀ (n := c₀) (one_le_two (α := ℝ))
  have aux_sym_10729 := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p2) (one_le_pow₀ (n := c₂) (one_le_two (α := ℝ)))
  replace hH : (H : ℝ) = 2 ^ c₀ * (c₂ * 2 ^ c₂) := by exact_mod_cast hH
  have aux_sym_8455 : (0 : ℝ) ≤ Z := Z.cast_nonneg
  obtain ⟨ε, ε0, h_step_52731⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * H * (Z + 2) * ε = 1 := ⟨_, by rw [hH]; positivity, mul_inv_cancel₀ (by rw [hH]; positivity)⟩
  have h1 : H * ε * (Z + 2) = 1 / 4 := by linarith
  have h2 : 2 ^ c₀ * ε ≤ H * ε := mul_le_mul_of_nonneg_right (hH ▸ le_mul_of_one_le_right (by positivity) aux_sym_10729) ε0.le
  have h3 := le_mul_of_one_le_left ε0.le A1
  have h4 : H * ε ≤ 1 / 8 := by nlinarith
  let a : (Fin (aux_decl_190 D) → Fin j) → Fin (aux_decl_190 D) → ℂ := fun I l => (ε / (2 * m) : ℝ) • g (I l)
  have a1 : ∀ I, ‖a I‖ ≤ ε := fun I => (pi_norm_le_iff_of_nonneg ε0.le).2 fun l => (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _).1 ε0.le)
  have a2 := fun I => mem_ball_zero_iff.2 ((a1 I).trans_lt (show ε < 1 by linarith))
  have aux_sym_861 := fun y I => ((ch y).pt _ (a2 I)).1.1
  have dl : ∀ y I, aux_decl_452 D y.1 (χ y (a I)) ≤ ε ^ 2 := fun y I => le_trans (by simpa only [(ch y).aux_sym_1139.1, zero_sub, norm_neg] using
    (((ch y).pt 0 (mem_ball_self one_pos)).2.2 _ (a2 I)).2) (pow_le_pow_left₀ (norm_nonneg _) (a1 I) 2)
  have d1 : (ε / (2 * m)) ^ 2 / c₁ ≤ ε ^ 2 := (div_le_self (by positivity) c1).trans
    (pow_le_pow_left₀ (by positivity) (div_le_self ε0.le (by linarith)) 2)
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le (by linarith)
  let e := (Fintype.equivFinOfCardEq (α := Ξ × (Fin (aux_decl_190 D) → Fin j)) (n := Ξ.card * j ^ aux_sym_3558 D.L D.y₀) (by simp)).symm
  obtain ⟨f, aux_sym_4243, hf⟩ := aux_decl_431 cn aux_sym_2468 aux_sym_1771 N p0 (ta D l) p2 lv.2.2.2 (P := fun i => χ (e i).1 (a (e i).2)) (fun _ => aux_sym_861 _ _)
    (by positivity) (d1.trans e1) (fun i i' γ q l => by
      rw [← e.injective.eq_iff]
      generalize e i = u at l ⊢
      generalize e i' = u' at l ⊢
      obtain ⟨⟨y, I⟩, y', I'⟩ := u, u'
      have aux_sym_1524 := aux_decl_416 (lv.2.2.2 q)
      have t1 := N.aux_sym_7890 (z := aux_sym_47 γ y') (aux_sym_1718 y) (aux_sym_861 y I) ((dl y I).trans e1)
      have t2 := N.aux_sym_7890 (z := aux_sym_47 γ y') (aux_sym_861 y I) (aux_sym_9938 aux_sym_1524 (aux_sym_861 y' I')) (l.le.trans (d1.trans e1))
      rw [aux_eq_lem_4767 cn aux_sym_1524, (N _ (aux_sym_1718 y') _ (aux_sym_861 y' I')).2.2.2.1] at t2
      obtain ⟨rfl, z⟩ := (aux_sym_3399 y y.2).2 y' y'.2 γ q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (aux_eq_lem_15947.symm.trans_le <| show _ ≤ 10 * (H * ε) ^ 2 from
        calc _ ≤ 2 * (1 * 1 * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (1 * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := t1.trans (by
              simp only [one_mul]
              gcongr
              exacts [dl y I, t2.trans (by gcongr; exacts [l.le.trans d1, dl y' I'])])
          _ ≤ 2 * (2 ^ c₀ * 2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := by gcongr
          _ = 10 * (2 ^ c₀ * ε) ^ 2 := by ring
          _ ≤ _ := by gcongr) aux_sym_8455) (by nlinarith [mul_le_mul h4 (show H * ε * Z ≤ 1 / 4 by linarith) (by positivity) (by norm_num)]))
      obtain rfl := Subtype.ext z
      refine ⟨Prod.ext rfl (funext fun r => by_contra fun n => l.not_ge ?_), rfl⟩
      rw [aux_sym_324, div_le_iff₀' (by positivity)]
      refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (norm_le_pi_norm _ r)) 2) (((ch y').pt _ (a2 I)).2.2 _ (a2 I')).1
      rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) ((hg _).2 _ n)) aux_sym_5336 (by
      have u1 : (m : ℝ) ^ 2 ≤ 2 * (j + 1) := by exact_mod_cast m1
      have aux_sym_8753 : c₂ * 2 ^ c₂ ≤ (H : ℝ) := hH ▸ le_mul_of_one_le_left (by positivity) A1
      rw [div_pow, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ = 8 * (c₂ * 2 ^ c₂) * c₂ * c₁ * m ^ 2 * (1 : ℝ) ^ 2 := by ring
        _ ≤ 8 * H * c₂ * c₁ * (2 * (j + 1)) * (4 * H * (Z + 2) * ε) ^ 2 := by rw [h_step_52731]; gcongr
        _ = (256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) : ℕ) * ε ^ 2 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_5555) (by positivity))
  refine ⟨f, aux_sym_4243, fun b o => norm_le_zero_iff.1 ?_⟩
  have := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖b‖ * (1 / 8) + ‖b‖ / 2)).2 fun i => ((hf b).2 i).trans (add_le_add
    ((aux_decl_466 cn aux_sym_2468 aux_sym_1771 N (aux_sym_1718 _) (ch _) (aux_sym_10665.P.aux_sym_5526 _ fun i => (aux_sym_10006 D).smul_mem (aux_sym_4243 i).1 (b i)) (hf b).1 (o _ (e i).1.2)
      (mem_ball_zero_iff.1 (a2 _))).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ h4)
        (norm_nonneg _)))) le_rfl)
  · linarith [norm_nonneg b]
  have u := mul_le_mul_of_nonneg_left (a1 (e i).2) (zero_le_one.trans A1)
  exact (mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (by linarith) k.succ_ne_zero).trans u)
    (by positivity)).trans_eq (by rw [hH]; ring)
end aux_sym_6671.aux_sym_6966.Q
