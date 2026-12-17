module

public import Proofs.Measure.MeasureMatrixDetLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

theorem aux_le_lem_5816 {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l) (hR : (R : ℝ) ≤ l) :
    logDef_7 C k R k ≤ 4 * C * l ^ 6 := by
  have h₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₂ : Real.log (2 * k * R) ≤ 2 * l * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  calc logDef_7 C k R k ≤ C * l ^ 3 * l ^ 2 * (2 * l) + C * (l * l) ^ 2 * (2 * l * l) := by unfold logDef_7; gcongr
    _ = 4 * C * l ^ 6 := by ring

theorem aux_lem_29916 {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.aux_sym_10349 (aux_sym_154 (Q, 1)) :=
  aux_lem_4366 E.toAuxStruct29 (fun v => by rw [E.cast, hg]) fun v => by
    have : (0 : ℚ) < Q := by exact_mod_cast hQ
    push_cast
    positivity

theorem log_sum_le_lem_29 (hA : aux_decl_646 d C) {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {R Q : ℕ} (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R)
    (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]) : d.D (E.aux_sym_347 (aux_sym_154 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728 * (∑ v, aux_sym_2804 (E.z v).aux_sym_2728 - aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728)) +
      (k + 1) * logDef_7 C k R E.H := by
  obtain ⟨main, aux_sym_6923, -⟩ := hA.fld_2180 E R (Q, 1) (.triv A) hR isCoprime_one_right (aux_lem_29916 E hg hQ)
    (by simp [aux_sym_279.AuxNs3.triv])
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e : ht ((Q : ℤ), 1) = Real.log Q := by simp [ht, hQ]
  have h_step_29011 : ∑ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v (Q, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => max_eq_right (sub_nonpos.2 (e ▸ Real.log_le_log hQ' (le_trans
      (by simp [aux_sym_279.AuxNs3693.u, hg]) (le_abs_self _))))
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => aux_sym_6923 v
  rw [h_step_29011] at main
  simp only [d.aux_eq_lem_2290, e] at main sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at sum
  linarith

theorem eventually_log_le_lem_6 (hA : aux_decl_646 d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.aux_sym_347 (aux_sym_154 (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728 * (∑ v, aux_sym_2804 (E.z v).aux_sym_2728 - aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (Q, 1))).aux_sym_2728)) +
      s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [eventually_le_lem_19 (8 * C), eventually_le_lem_19 1] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (log_sum_le_lem_29 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ logDef_7 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold logDef_7
    positivity
  calc (k + 1) * logDef_7 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact aux_le_lem_5816 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring

def aux_sym_2742 {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.AuxNs1526 (z v)) (hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) R) :
    aux_sym_279.AuxNs3693 A k where
  toAuxStruct29 := auxDef_7061 (fun v w h => by simpa [aux_sym_118, Fin.ext_iff] using h) z R hz
  aux_sym_9587 v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include h₀

theorem aux_lem_7048 (C₁ : ℝ) : ∀ᶠ s : Sc in aux_decl_282, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    AuxNs6603 (s.aux_sym_1530 1) fun p : aux_sym_4191 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [eventually_le_lem_9 h₀, eventually_le_lem_14 (2 * C₁ + 2), eventually_le_lem_51 1 2, eventually_lem_13] with s hn hC h2 ⟨ht, aux_sym_3877, h_step_17263⟩ k Q hQ hk aux_sym_5417
  have hl : 0 < s.lam := by linarith
  have aux_sym_5952 : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, AuxNs6603 (s.aux_sym_1530 2) fun p : aux_sym_4191 C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine AuxNs6603.aux_lem_5863 (by omega) ?_
    have aux_sym_6589 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans h_step_17263)
    have aux_sym_10642 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.aux_sym_1530 2 * s.J ^ 9 := by
      rw [Sc.aux_sym_1530, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ aux_sym_5952 (by norm_num)
    have h₃ : 0 ≤ s.aux_sym_1530 2 := by unfold Sc.aux_sym_1530; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.aux_sym_1530 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (AuxNs6603.aux_lem_4033 one).mono ?_ fun _ h => h
  calc k * s.aux_sym_1530 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.aux_sym_1530; gcongr
    _ = s.aux_sym_1530 1 := by unfold Sc.aux_sym_1530; field_simp

include hA
theorem aux_lem_30409 : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.AuxNs1526 z ∧ aux_sym_10033.AuxNs2652 z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.aux_sym_181| ≤ 2 ∧ d.D z ≤ lo s.aux_sym_36 s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      AuxNs6603 (s.aux_sym_1530 1) fun p : aux_sym_4191 C₀ s.J => ∀ a b, dist (A.auxDef_6224 p.1 z) (aux_sym_2232 s.aux_sym_36 s.lam • (a ⊞₂ b)) ≤
        lo s.aux_sym_36 s.lam * (dist (A.auxDef_6224 p.1 y₁) a + dist (A.auxDef_6224 p.1 y₂) b) + 3 := by
  obtain ⟨C', aux_sym_903⟩ := eventually_dist_le_lem_9 hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [aux_sym_903, eventually_lem_24, aux_lem_28924 8 1, eventually_lem_13] with s aux_sym_903 hw h_step_21241 ⟨ht, aux_sym_3877, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ h_step_41229 h_step_1551
  rw [pow_one] at aux_sym_903 h_step_21241
  have hlo : 0 ≤ lo s.aux_sym_36 s.lam := by linarith [hw.aux_sym_4805]
  have e : (aux_sym_2232 s.aux_sym_36 s.lam : ℝ) = lo s.aux_sym_36 s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, h_step_23599⟩ := aux_sym_903 y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) h_step_41229 h_step_1551
  obtain ⟨z, fin, aux_sym_5647, hD, aux_sym_3679, mean⟩ := (hw₀.smul hA (aux_sym_2232 s.aux_sym_36 s.lam)).aux_decl_82 hA one_pos
    (Nat.le_ceil (aux_sym_2232 s.aux_sym_36 s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, aux_iff_lem_984.1 aux_sym_5647, ?_, by simpa using mean, e ▸ hD, h_step_23599.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.aux_sym_36 s.lam * s.aux_sym_1530 1 ≤ 1 := by
      rw [Sc.aux_sym_1530, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (aux_lem_20003 p.1 _ _).trans aux_sym_3679
    rw [aux_sym_279.eq_of_nnreal_lem_449] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (dist_lem_19 _ _ a b))
    have h₅ := dist_triangle (A.auxDef_6224 p.1 z) (aux_sym_2232 s.aux_sym_36 s.lam • A.auxDef_6224 p.1 w) (aux_sym_2232 s.aux_sym_36 s.lam • (a ⊞₂ b))
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]

theorem eventually_dist_le_lem_8 (C₁ : ℝ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    AuxNs6603 (2 * s.aux_sym_1530 1) fun p => ∀ x, dist (A.auxDef_6224 p.1 ((aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1))))
      ((𝒮 p).aux_decl_62 (aux_sym_5944 p.1 (aux_sym_118 k) x Q)) ≤ ∑ v, dist (A.auxDef_6224 p.1 (z v)) ((𝒮 p).aux_decl_62 (x v)) + 1 := by
  filter_upwards [eventually_dist_le_lem_6 hA h₀ 5, aux_lem_7048 h₀ C₁, eventually_lt_lem_7, eventually_lem_13]
    with s h_step_23817 hdvd ⟨_, _, _, anti⟩ ⟨ht, aux_sym_3877, h_step_17263⟩ 𝒮 k z R Q hf hz hQ hk hR aux_sym_5417 hD
  have hl : 2 ≤ s.lam := ht.trans aux_sym_3877
  have aux_sym_5734 : ((aux_sym_2742 z R hf hz).aux_sym_5734 : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (aux_sym_2742 z R hf hz).aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, aux_sym_2742, auxDef_7061]
    rw [this, Nat.cast_mul]
    gcongr
  have h_step_23817 := h_step_23817 (aux_sym_2742 z R hf hz) (aux_sym_5734.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (h_step_23817.aux_decl_400 (hdvd k Q hQ hk aux_sym_5417)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h_step_17263.trans (this.trans p.2.1))
    let D := auxDef_7061 (M := (A.res p.1).M) (aux_injective_lem_112 _ p.1 hkp) (fun v => A.auxDef_6224 p.1 (z v)) R
      fun v => aux_sym_279.aux_lem_9393 _ (hz v)
    have off : D.aux_sym_10349 ((Q : ℤ), (1 : ℤ)) := aux_lem_4366 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := dist_le_lem_139 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.aux_sym_1530 5 ≤ 1 := by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((aux_sym_2742 z R hf hz).H : ℝ) * (aux_sym_2742 z R hf hz).aux_sym_5734 ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring

end aux_sym_4249.aux_sym_1256.AuxNs284
