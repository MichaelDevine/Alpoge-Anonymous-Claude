module
public import Proofs.Derivation.DerivationMvpolyMatrix27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs2099
open Filter Matrix aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370 aux_sym_5167.V.aux_sym_6479.aux_sym_66

theorem det_le_of_matrix_lem {r : ℕ} (w : AbsoluteValue ℚ ℝ) (N : Matrix (Fin r) (Fin r) ℚ) {B : ℝ}
    (hB : ∀ b c, w (N b c) ≤ B) : w N.det ≤ aux_decl_754 w (r.factorial : ℝ) * B ^ r := by
  have h_step_12338 : ∀ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) ≤ B ^ r := by
    intro σ
    have h1 : w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) = w (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, map_prod]
    calc ∏ i, w (N (σ i) i) ≤ ∏ _i : Fin r, B :=
          Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
      _ = B ^ r := by simp
  rw [Matrix.det_apply]
  unfold aux_decl_754
  split_ifs with hna
  · have aux_sym_8036 : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty := Finset.univ_nonempty
    rw [one_mul]
    exact (hna.apply_sum_le_sup aux_sym_8036).trans (Finset.sup'_le aux_sym_8036 _ fun σ _ => h_step_12338 σ)
  · calc w (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, N (σ i) i)
        ≤ ∑ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) := w.sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := Finset.sum_le_sum fun σ _ => h_step_12338 σ
      _ = (r.factorial : ℝ) * B ^ r := by simp [Fintype.card_perm]

theorem aux_le_lem_6386 (w : AbsoluteValue ℚ ℝ) (r : ℕ) : 0 ≤ aux_decl_754 w (r.factorial : ℝ) := by
  unfold aux_decl_754
  split_ifs <;> positivity

theorem aux_le_lem_2798 (𝒮 : AuxNs1802) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 ≤ bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_nonneg]

theorem aux_lem_5742 (aux_sym_7738 : AuxNs1230) {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes)
    (aux_sym_6395 : 𝒮.𝔸.val i e.det = (e.map (𝒮.𝔸.val i)).det)
    (hmul : ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.aux_sym_7139 v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.aux_sym_7139 v f a))
    (h_step_54498 : ∀ f ∈ Φ, X.aux_sym_9047 i w f → ∀ c, aux_sym_5179 w (𝒮.𝔸.val i ((e *ᵥ X.aux_sym_7139 v f) c)) ≤ bound 𝒮 (-μ) i w) :
    aux_sym_5179 w (𝒮.𝔸.val i e.det) * aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X v) i w) ≤
      aux_decl_754 (aux_sym_195 w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r * 1 := by
  have hw : ∀ x, aux_sym_5179 w x = aux_sym_195 w x := fun x => (aux_sym_7738.1 w x).symm
  have hB0 := aux_le_lem_2798 𝒮 (-μ) i w
  have hR : 0 ≤ aux_decl_754 (aux_sym_195 w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r :=
    mul_nonneg (aux_le_lem_6386 _ r) (pow_nonneg hB0 r)
  rw [mul_one, aux_sym_6395, hw, aux_sym_219, Real.mul_iSup_of_nonneg ((aux_sym_195 w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases aux_sym_3246 : ∀ b, X.aux_sym_9047 i w (f b).1
  · have hM : (Matrix.of fun b a => aux_sym_6674 X Φ (derivationDef_54 X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose =
        Matrix.of fun b c => 𝒮.𝔸.val i ((e *ᵥ X.aux_sym_7139 v (f b).1) c) := by
      ext b c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply, aux_sym_6674,
        aux_sym_3246 b, ↓reduceIte]
      rw [hmul _ (f b).2 c]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← map_mul, show (e.map (𝒮.𝔸.val i)).det * (Matrix.of fun b a => aux_sym_6674 X Φ (derivationDef_54 X v) i w (f b) a).det =
        ((Matrix.of fun b a => aux_sym_6674 X Φ (derivationDef_54 X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose).det by
      rw [Matrix.det_mul, Matrix.det_transpose, mul_comm], hM]
    refine det_le_of_matrix_lem (aux_sym_195 w) _ fun b c => ?_
    rw [Matrix.of_apply, ← hw]
    exact h_step_54498 _ (f b).2 (aux_sym_3246 b) c
  · obtain ⟨b, hb⟩ := not_forall.1 aux_sym_3246
    have hz : (Matrix.of fun b a => aux_sym_6674 X Φ (derivationDef_54 X v) i w (f b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [aux_sym_6674, hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem aux_le_lem_2273 (values : AuxNs1781) (aux_sym_7738 : AuxNs1230) (aux_sym_4871 : derivationSubmoduleTendstoDef) (sum : AuxNs4503) {𝒮 : AuxNs1802}
    (X : AuxNs1544 𝒮) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) (hΦ : X.AuxNs2493 Φ)
    (aux_sym_6589 : X.AuxNs670 v) (hs : X.derivationMatrixDetDef_15 Φ v μ) : X.aux_sym_10069 Φ (X.aux_sym_7139 v) ≤ r * μ := by
  obtain ⟨e, he, h_step_54498⟩ := hs
  obtain ⟨-, -, -, -, -, hsum, -, aux_sym_6395⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨h_step_52168, hlim⟩ := aux_sym_4871 𝒮 X Φ (Fin r) v r v hΦ aux_sym_6589 aux_sym_6589 rfl
  have hmul : ∀ᶠ i in 𝒮.U, ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.aux_sym_7139 v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.aux_sym_7139 v f a) := by
    refine (Filter.eventually_all_finset Φ).2 fun f _ => Filter.eventually_all.2 fun c => ?_
    filter_upwards [hsum (Fin r) Finset.univ (fun a => e c a * X.aux_sym_7139 v f a),
      Filter.eventually_all.2 fun a => 𝒮.𝔸.val_mul (e c a) (X.aux_sym_7139 v f a)] with i h1 h2
    rw [show (e *ᵥ X.aux_sym_7139 v f) c = ∑ a ∈ Finset.univ, e c a * X.aux_sym_7139 v f a from rfl, h1.1]
    exact Finset.sum_congr rfl fun a _ => h2 a
  have h_step_45126 := Filter.eventually_all.2 h_step_54498
  have key : X.aux_sym_10069 Φ (X.aux_sym_7139 v) + (r : ℝ) * (-μ) ≤ 0 := by
    refine sum 𝒮 (fun i w => aux_sym_219 (aux_sym_195 w) (aux_sym_6674 X Φ (derivationDef_54 X v) i w)) (fun _ _ => 1)
      (X.aux_sym_10069 Φ (X.aux_sym_7139 v)) 0 (-μ) (r.factorial : ℝ) r e.det he ?_ hlim ?_
    · filter_upwards [h_step_52168, hmul, h_step_45126, aux_sym_6395 (Fin r) e] with i hg hm hs hd
      refine ⟨hg.2, by simp, fun w => ⟨hg.1 w, one_pos, ?_⟩⟩
      refine aux_lem_5742 aux_sym_7738 X Φ v e μ i w hd hm fun f hf ha c => ?_
      have hb : bound 𝒮 (-μ) i w = w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1 := by
        cases w <;> simp [bound]
      rw [hb]
      exact hs c w f hf ha
    · simp
  linarith

end aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs2099

namespace aux_sym_5167.V.aux_sym_6479.AuxNs5464

theorem aux_lem_1676 : auxDef_12893 := by
  intro values aux_sym_7738 aux_sym_4871 sum 𝒮 X Φ r v μ hΦ aux_sym_6589 h_step_54498 η hη
  let V : Set ℝ := {x | ∃ Φ', X.AuxNs2493 Φ' ∧ Φ ⊆ Φ' ∧ X.aux_sym_10069 Φ' (X.aux_sym_7139 v) = x}
  have aux_sym_8036 : V.Nonempty := ⟨_, Φ, hΦ, subset_rfl, rfl⟩
  have hbdd : BddAbove V := ⟨r * μ, by
    rintro _ ⟨Φ', h1, h2, rfl⟩
    exact AuxNs2099.aux_le_lem_2273 values aux_sym_7738 aux_sym_4871 sum X Φ' v μ h1 aux_sym_6589 (h_step_54498 Φ' h1 h2)⟩
  obtain ⟨_, ⟨Φ₁, h1, h2, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup aux_sym_8036 (sub_lt_self (sSup V) hη)
  refine ⟨Φ₁, h1, h2, fun Φ' h_step_48525 h2' => ?_⟩
  have : X.aux_sym_10069 Φ' (X.aux_sym_7139 v) ≤ sSup V := le_csSup hbdd ⟨Φ', h_step_48525, h2.trans h2', rfl⟩
  linarith

end aux_sym_5167.V.aux_sym_6479.AuxNs5464
