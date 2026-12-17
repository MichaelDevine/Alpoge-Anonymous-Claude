import Proofs.General.AuxLemmas1497
import Proofs.NumberField.NumberFieldMvpolyMatrixLe4
import Proofs.NumberField.NumberFieldMvpolyFinrank40
import Proofs.Matrix.MatrixComplexNorm31

set_option autoImplicit false

noncomputable section
namespace AuxNs893.G
open aux_sym_9078 aux_sym_9078.N aux_sym_3620 aux_sym_3620.G Matrix

theorem aux_le_lem_1009 {k g M : ℕ} (h : AuxNs34 k g M) : aux_sym_6058 (g + 65536) ∧ (∀ a, 0 < a → a ≤ E k (g + 65536) → a ∣ M) ∧
    E k (g + 65536) ≤ M :=
  ⟨Nat.le_add_left _ _, fun _ h0 l => (Nat.dvd_factorial h0 l).trans h.2,
    (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)⟩

theorem aux_lem_14532 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_9967 : aux_sym_5475.auxDef_10251) (aux_sym_9222 : aux_sym_5475.aux_sym_6445) (conn : aux_sym_5475.auxDef_13077) (aux_sym_6696 : aux_sym_5475.complexAnalyticEventuallyDef_22)
    (p1 : aux_sym_3096.aux_sym_918) {g M R : ℕ} (hM : 0 < M) (hR : aux_sym_6058 R) (hg : g ≤ R) (aux_sym_3308 : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M)
    (h_step_35330 : E 4 R ≤ M) : aux_sym_3620.aux_sym_8606 g M (E 20 M) := by
  obtain ⟨h_step_23599, hbase, hconj, aux_sym_2965, hrel⟩ := aux_decl_184
  have bM : aux_sym_6058 M := (hR.E 4).mono h_step_35330
  have aux_sym_3479 : g ≤ M := (aux_sym_8093 4 hg).trans h_step_35330
  have aux_sym_6612 := aux_lt_lem_743 g
  have r1 := aux_lem_17724 hR hg
  have h_step_12556 : aux_sym_27 g ≤ M := le_trans (by omega) ((up r1).trans h_step_35330)
  have h_step_10505 : ∀ n, n ≤ E 1 R → aux_sym_649 g n * auxDef_13846 g ∣ M := fun n hn => aux_sym_3308 _ (Nat.mul_pos (aux_lt_lem_1157 g n) (aux_lt_lem_1270 g))
    (up (j := 2) (aux_eq_lem_9873 1 1 R ▸ aux_le_lem_6310 (hR.E 1) (aux_sym_8093 1 hg) (by omega) hn))
  obtain ⟨aux_sym_5663, aux_sym_8407, aux_sym_7769⟩ := hbase g (aux_sym_27 g) M aux_sym_6612 hM ((dvd_mul_right _ _).trans (h_step_10505 _ (by omega)))
  obtain ⟨-, h_step_40029, -⟩ := hbase g (8 * aux_sym_27 g) M (by omega) hM ((dvd_mul_right _ _).trans (h_step_10505 _ r1))
  have c0 : (0 : ℝ) < 1 / aux_sym_27 g := by positivity
  rw [show (1 : ℝ) / ((8 * aux_sym_27 g : ℕ) : ℝ) = 1 / aux_sym_27 g / 8 by push_cast; ring] at h_step_40029
  have hL : AuxNs5727 g M (aux_sym_1465 g M) := ⟨hM, aux_sym_5663, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((h_step_23599 g).1 τ hτ).imp fun γ h => (h_step_23599 g).2 _ h, aux_lem_22858 g _ c0, h_step_40029⟩
  have s1 := (aux_sym_2965 g).2 M hM (aux_sym_3308 _ (aux_sym_2965 g).1 (aux_le_lem_9424 aux_lem_17254 hR hg (aux_le_lem_107 hR)))
  have s2 := aux_lem_27392 aux_lem_17254 bM aux_sym_3479 le_rfl (aux_le_lem_107 bM)
  have aux_sym_1323 := (hrel g).2 M hM (aux_sym_3308 _ (hrel g).1 (up (aux_le_lem_5724 hR hg)))
  have aux_sym_1492 : rel g M ≤ E 20 M := up (aux_sym_7796 bM aux_sym_3479 le_rfl)
  have e1 : aux_decl_456 g (aux_sym_27 g) ≤ E 20 M := up (aux_le_lem_8520 bM aux_sym_3479 h_step_12556)
  have aux_sym_7098 : finsetSumDef_77 AuxNs4386.size g M ≤ E 20 M := up s2.1
  have aux_sym_9858 : finsetSumDef_97 AuxNs4386.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := aux_le_lem_6896 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (aux_sym_7602 bM aux_sym_3479 le_rfl).2
  generalize E 20 M = b at aux_sym_1492 e1 aux_sym_7098 aux_sym_9858 h1 h2 ⊢
  generalize finsetSumDef_77 AuxNs4386.size g M = A at s1 aux_sym_7098
  generalize finsetSumDef_97 AuxNs4386.size g = B at s1 aux_sym_9858
  have e0 : (0 : ℝ) < aux_decl_456 g (aux_sym_27 g) := Nat.cast_pos.2 (by unfold aux_decl_456; positivity)
  have e2 : (aux_decl_456 g (aux_sym_27 g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have aux_sym_7858 : 1 / (b : ℝ) ≤ 1 / aux_decl_456 g (aux_sym_27 g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (aux_sym_7602 hR hg hg).1).trans h_step_35330, ⟨h1, h2⟩, aux_sym_3308 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    AuxNs6879.of_ring_hom_complex_lem_74 l1 aux_sym_1247 (fun L h h' => ?_) (hconj g) hM (h_step_10505 1 (by omega)), aux_sym_5475.of_finset_lem_340 aux_sym_4350 aux_sym_9967 aux_sym_9222 conn aux_sym_6696 hL,
    ⟨(h_step_23599 g).1, (h_step_23599 g).2, h_step_12556.trans h1⟩, aux_sym_8407, fun τ hτ => ?_, fun τ k _ c₀ y aux_sym_5336 aux_sym_5555 aux_sym_3657 => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at aux_sym_5555
    exact ⟨aux_sym_5336, _, aux_sym_5555⟩
  · obtain ⟨⟨i, aux_sym_5336⟩, aux_sym_5555, aux_sym_3657⟩ := aux_sym_7769 τ hτ
    refine ⟨⟨i, aux_sym_7858.trans aux_sym_5336⟩, fun i => (aux_sym_5555 i).trans e2, fun T hT => (aux_sym_3657 T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right aux_sym_7858
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y aux_sym_5336 aux_sym_5555 aux_sym_3657).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 aux_sym_7098)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) aux_sym_9858) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, aux_sym_6886, aux_sym_2167⟩ := aux_sym_1323.1 c
    exact ⟨P, p0, aux_sym_6886.mono aux_sym_1492 (pow_le_pow_right₀ one_le_two aux_sym_1492), fun τ hτ s => aux_sym_2167 s τ hτ⟩
  · obtain ⟨P, p0, aux_sym_6886, aux_sym_2167⟩ := aux_sym_1323.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ aux_sym_6886).1.trans aux_sym_1492), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, aux_sym_1573, ← det_transpose]
      exact aux_sym_2167 s τ hτ

def auxDef_6421 : Prop := ∀ g M, AuxNs34 5 g M → aux_sym_3620.aux_sym_8606 g M (E 20 M)

theorem aux_lem_9025 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_9967 : aux_sym_5475.auxDef_10251) (aux_sym_9222 : aux_sym_5475.aux_sym_6445) (conn : aux_sym_5475.auxDef_13077) (aux_sym_6696 : aux_sym_5475.complexAnalyticEventuallyDef_22)
    (p1 : aux_sym_3096.aux_sym_918) {g M : ℕ} (h : AuxNs34 4 g M) : aux_sym_3620.aux_sym_8606 g M (E 20 M) :=
  aux_lem_14532 l1 aux_sym_1247 aux_sym_4350 aux_sym_9967 aux_sym_9222 conn aux_sym_6696 p1 h.1 (AuxNs34.aux_sym_7269 g) (Nat.le_add_right _ _) (fun _ => h.aux_lem_104) h.le

theorem aux_lem_1718 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_9967 : aux_sym_5475.auxDef_10251) (aux_sym_9222 : aux_sym_5475.aux_sym_6445) (conn : aux_sym_5475.auxDef_13077) (aux_sym_6696 : aux_sym_5475.complexAnalyticEventuallyDef_22)
    (p1 : aux_sym_3096.aux_sym_918) : auxDef_6421 := fun _ _ h => aux_lem_9025 l1 aux_sym_1247 aux_sym_4350 aux_sym_9967 aux_sym_9222 conn aux_sym_6696 p1 (h.mono (by norm_num) le_rfl)

theorem aux_eq_lem_539 {g M : ℕ} (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) (z : Fin g → ℂ) :
    aux_sym_2832.aux_sym_7288.aux_sym_3795 M τ c z = aux_sym_2832.B.aux_sym_3879 τ (fun i => ((c i : ℕ) : ℝ) / M) z := by
  refine tsum_congr fun n => ?_
  have ha : (fun j => -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = -aux_sym_2832.B.aux_decl_363 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [aux_sym_2832.B.aux_decl_363]
  have hb : (fun j => ((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = aux_sym_2832.B.aux_sym_173 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [aux_sym_2832.B.aux_sym_173]
  have hu : (fun j => (n j : ℂ) + -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      aux_sym_2832.B.aux_decl_329 n - aux_sym_2832.B.aux_decl_363 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [aux_sym_2832.B.aux_decl_363, aux_sym_2832.B.aux_decl_329, sub_eq_add_neg]
  simp only []
  rw [hu, ha, hb, aux_sym_2832.B.complexDef_484, neg_dotProduct]
  congr 1; ring

open aux_sym_9078.aux_sym_956 aux_sym_5167.aux_sym_6953 MvPolynomial in
theorem mvpoly_complex_ne_zero_lem_34 {g M : ℕ} (hM : 0 < M) (hd : auxDef_2185 g ∣ M) (f : Option (aux_sym_5475.aux_sym_6959 g) → aux_sym_6119 g M) (c : Fin (g + 2) → aux_sym_6119 g M) :
    ∃ P : MvPolynomial (Option (aux_sym_5475.aux_sym_6959 g) ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ aux_sym_3096.aux_sym_4958 P (rel g M) (2 ^ rel g M) ∧
      ∀ τ ∈ aux_sym_5808 g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
        aeval (Sum.elim (fun i => s * aux_sym_9136 M τ (f i)) fun j => s' * aux_sym_2832.aux_sym_7288.aux_sym_3795 M τ (c j) z) P = 0 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨P, p0, pb, aux_sym_2167⟩ := (AuxNs110.aux_lem_26701 aux_decl_313 hM hd).2.2.2 (fun i => aux_sym_78 (f i))
    fun j => aux_sym_78 (c j)
  obtain ⟨R, aux_sym_6612, aux_sym_8370, aux_sym_9299⟩ := aux_lem_26260 (n := 8 * M ^ 2) (by positivity) p0 (of_mvpoly_lem_440 pb)
    (fun o => (aux_sym_165 (Sum.elim f c o))⁻¹) fun o => by rw [inv_pow, aux_eq_lem_2796, inv_one]
  refine ⟨R, aux_sym_6612, aux_sym_8370, fun τ hτ z s s' => aux_sym_9299 _ ?_⟩
  refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (aux_sym_2167 ((s, s'), τ, z) hτ)
  rcases o with i | j
  · have := aux_ne_zero_lem_576 (f i)
    simp only [Sum.elim_inl, aux_eq_lem_4366]; field_simp
  · have := aux_ne_zero_lem_576 (c j)
    simp only [Sum.elim_inr, aux_eq_lem_539, aux_sym_2832.B.eq_of_complex_lem_525]; field_simp

theorem aux_le_lem_4193 {R g D : ℕ} (hR : aux_sym_6058 R) (hg : g ≤ R) (hD : D ≤ R) : AuxNs1741.auxDef_10946 g D ≤ E 1 R ∧ AuxNs1741.aux_sym_5704 g D ≤ E 1 R := by
  unfold AuxNs1741.auxDef_10946 AuxNs1741.aux_sym_5704
  refine ⟨aux_sym_10407 hR ?_, aux_sym_10407 hR ?_⟩
  all_goals repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

theorem aux_lem_19952 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_9967 : aux_sym_5475.auxDef_10251) (aux_sym_9222 : aux_sym_5475.aux_sym_6445) (conn : aux_sym_5475.auxDef_13077) (aux_sym_6696 : aux_sym_5475.complexAnalyticEventuallyDef_22)
    (p1 : aux_sym_3096.aux_sym_918) (hq : ∀ g M, 0 < M → ∀ T, T ∈ aux_sym_1465 g M ↔ aux_sym_6091.finsetCardDef_52 T) (aux_sym_6827 : auxDef_13752) (eqn : auxDef_9641) (ht : auxDef_9219) : auxDef_9242 := by
  intro g M h
  obtain ⟨hR, aux_sym_3308, h_step_1289⟩ := aux_le_lem_1009 h
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have hM := h.1
  generalize g + 65536 = R at hR aux_sym_3308 h_step_1289 hg
  have aux_sym_1573 := aux_lem_14532 l1 aux_sym_1247 aux_sym_4350 aux_sym_9967 aux_sym_9222 conn aux_sym_6696 p1 hM hR hg (fun a h0 l => aux_sym_3308 a h0 (up l)) ((up le_rfl).trans h_step_1289)
  have bM : aux_sym_6058 M := (hR.E 6).mono h_step_1289
  have aux_sym_3479 : g ≤ M := (aux_sym_8093 6 hg).trans h_step_1289
  obtain ⟨e1, -⟩ := aux_sym_6827 g M _ aux_sym_1573
  have lv : aux_sym_6091.AuxNs34 g M := ⟨dvd_trans ⟨4, rfl⟩ aux_sym_1573.dvd, ⟨_, aux_sym_1573.aux_sym_5190, hq g M hM⟩, aux_sym_1573.aux_sym_7594, _, e1⟩
  have e2 := eqn g M _ aux_sym_1573 lv
  rw [aux_eq_lem_9873] at e1 e2
  have aux_sym_9989 : ∀ k, 50 ≤ k → AuxNs3916 g M (E k M) := fun k hk =>
    ⟨aux_sym_1573.mono (aux_le_lem_9176 (by omega) M), e1.mono (aux_le_lem_9176 hk M), e2.mono (aux_le_lem_9176 (by omega) M)⟩
  have h1 := ht g M _ lv (aux_sym_9989 55 (by norm_num))
  rw [aux_eq_lem_9873] at h1
  have r1 := aux_lem_17724 hR hg
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_le_lem_4193 (D := aux_sym_27 g) (hR.E 1) (aux_sym_8093 1 hg) (by omega)
  rw [aux_eq_lem_9873] at aux_sym_3055 aux_sym_2416
  have lw := AuxNs1741.aux_lem_23747 (C := (E 95 M : ℕ)) (aux_lt_lem_743 g) ((up aux_sym_3055).trans h_step_1289) (Nat.cast_le.2 (aux_sym_8093 95 ((up aux_sym_2416).trans h_step_1289)))
  have aux_sym_1492 : rel g M ≤ E 95 M := up (aux_sym_7796 bM aux_sym_3479 le_rfl)
  refine ⟨⟨aux_sym_9989 95 (by norm_num), h1⟩, ⟨aux_sym_1573.aux_sym_5190, ⟨one_div_pos.2 (Nat.cast_pos.2 (aux_lt_lem_743 g)), fun τ hτ =>
    (aux_sym_1573.red.1 τ hτ).imp fun γ h => aux_sym_1573.red.2.1 _ h⟩, aux_sym_1573.base, ⟨_, Nat.cast_pos.2 (hM.trans_le (aux_le_lem_6896 95 M)), lw⟩, aux_sym_1573.aux_sym_7594⟩,
    lw, fun f c => ?_⟩
  obtain ⟨P, p0, aux_sym_6886, aux_sym_2167⟩ := mvpoly_complex_ne_zero_lem_34 hM (aux_sym_3308 _ (aux_lem_28373 g).1 (up (aux_le_lem_5724 hR hg))) f c
  exact ⟨P, p0, aux_sym_6886.mono aux_sym_1492 (pow_le_pow_right₀ one_le_two aux_sym_1492), aux_sym_2167⟩

end AuxNs893.G
