import Proofs.Metric.ZmodPrimeDist15
import Proofs.Metric.ZmodDistExpEq
import Proofs.Metric.ZmodDistCard
import Proofs.Measure.MeasureZmodPrime53
import Proofs.Metric.ZmodDistNnrealLe3
import Proofs.Measure.MeasureMatrixDet9
import Proofs.Measure.MeasureMatrixEventuallyMem

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs3552

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4781.AuxNs6801

def logNnrealCardDef : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_3536} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : AuxNs6612 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ}
        (S : AuxNs2854 d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.AuxNs1526 y → AuxNs4748 S Z a y e p m →
    aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.fld_1468 ∧
        2 * H < S.fld_1468 → F.AuxNs331 s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := aux_sym_127 n S.κ (fun j => a (α, j)) - aux_sym_127 n S.κ (fun j => a (γ, j)) + S.aux_sym_3088 k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.logDef_41 S / S.η + 2 * (k + 1) * T
    AuxNs4748 S (auxDef_9074 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.aux_decl_154 s) (δ / k + √(2 * μ /
        k))
        (p - π') m' ∧
      ∀ m'', aux_decl_738 S Z (p - π') m'' → m' + m'' < S.aux_sym_5528.card →
        k * nnrealDef_119 S a 0 ^ 2 - μ - δ * nnrealDef_119 S a 0 ≤ aux_sym_2804 (F.aux_decl_154 s).aux_sym_2728 * nnrealDef_119 S a 0 ∧
            aux_sym_2804 (F.aux_decl_154 s).aux_sym_2728 ≤ k * nnrealDef_119 S a 0 + δ

private theorem aux_lem_16232 (P : Nat.Primes) (n : ℕ) {b : ℤ}
    (h : ¬ ((P : ℕ) : ℤ) ∣ b) : IsUnit (b : ZMod ((P : ℕ) ^ n)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp P.2).coprime_iff_not_dvd.2 h).pow_left

private theorem of_zmod_dist_lem {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → auxDef_3536} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
    (F : AuxNs6612 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) {P : Nat.Primes} (hP : P ∈ S.aux_sym_5528) (hn : 0 < n) (hαγ : α ≠ γ)
    (hk : 0 < k) (h_step_10441 : 2 * k + 8 ≤ S.fld_1468)
    (hint : aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)))
    (h_step_23749 : ∀ (g : aux_sym_4202) E, AuxNs2068 ((P : ℕ) ^ n) (auxDef_14037 g Z) E p →
      dist (A.auxDef_6224 P (g • y)) (S.aux_sym_5969 P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective fun v => (N v : ZMod P))
    (h_step_23599 : dist (A.auxDef_6224 P (F.aux_decl_154 s)) (aux_decl_254 (K := AlgebraicClosure (ZMod P)) P
      (fun v => algHomZmodDef_7 (N v : ZMod P)) (fun v => A.auxDef_6224 P (F.aux_sym_2742.z v))
        (algHomZmodDef_7 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2068 ((P : ℕ) ^ n) Z E (p - π')) :
    let aux_sym_991 := Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := aux_sym_2804 (S.aux_sym_5969 P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := aux_sym_127 n S.κ (fun j => a (α, j)) - aux_sym_127 n S.κ (fun j => a (γ, j)) +
      S.aux_sym_3088 k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ aux_sym_6129 (A.auxDef_6224 P (F.aux_decl_154 s)) (S.aux_sym_5969 P aux_sym_991 a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.auxDef_6224 P (F.aux_decl_154 s)) (S.aux_sym_5969 P aux_sym_991 a) ≤ δ / k + √(2 * μ / k) ∧
      aux_sym_2804 (A.auxDef_6224 P (F.aux_decl_154 s)) ≤ k * r + δ := by
  refine aux_lem_27456 (P : ℕ) (A.res P) n (S.aux_sym_5969 P) S.κ S.κ₁ S.lam α γ a k _ e _ E N s.1 s.2
    _ _ (S.fld_76 P hP) (S.aux_sym_3671 P hP α γ a k hαγ hint h_step_10441) hn hαγ hk hE.1 hinj hnd
    (fun v => ?_) h_step_23599
  have h_step_15399 := aux_lem_21758 _ Z E (p - π') α γ 1 (N v) hE hαγ
      (by rw [Int.cast_one]; exact isUnit_one)
  have h_step_27897 := aux_lem_28465 _ _ _ _ _ π' h_step_15399 (aux_lem_31508 _ _ _ (F.aux_sym_8243 v))
  rw [sub_add_cancel] at h_step_27897
  simpa only [Int.cast_one, one_mul, F.fld_1619] using h_step_23749 (F.translation v) _ h_step_27897

theorem aux_lem_23504 : logNnrealCardDef := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ h_step_46249 _ hrep hint hk aux_sym_6094 hadm hT
    δ μ m'
  obtain ⟨h_step_10441, h_step_1207⟩ := aux_sym_6094
  obtain ⟨B, hB, h_step_52168⟩ := aux_lem_5786 S _ _ _ _
    (aux_lem_16243 S Z _ y e p m hrep (aux_lem_28780 S a).1 h_step_46249)
    (aux_lem_8739 F S s T hadm h_step_1207 hT)
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP h_step_55255 E' h_step_42058 => ?_⟩, fun m'' aux_sym_9871 hcard => ?_⟩
  · obtain ⟨h_step_23749, hnd, hinj, -, h_step_23599⟩ := h_step_52168 P hP h_step_55255
    obtain ⟨E, hE, rfl⟩ :=
      aux_lem_31649 _ Z E' (p - π') α γ s.2 s.1 hαγ (aux_lem_16232 P n
          hnd) h_step_42058
    rw [aux_sym_279.eq_of_nnreal_lem_449]
    exact (of_zmod_dist_lem F S s a e p hP hn hαγ hk h_step_10441 hint h_step_23749 hnd hinj h_step_23599 E hE).2.1
  · obtain ⟨P, hP, ⟨h_step_23749, hnd, hinj, -, h_step_23599⟩, E, hE⟩ :=
      aux_lem_20892 S _ _ (aux_lem_5786 S _ _ _ _ ⟨B, hB', h_step_52168⟩ aux_sym_9871) hcard
    obtain ⟨aux_sym_8976, -, aux_sym_10764⟩ :=
      of_zmod_dist_lem F S s a e p hP hn hαγ hk h_step_10441 hint h_step_23749 hnd hinj h_step_23599 E hE
    have h_step_47734 := (aux_lem_21758 _ Z E (p - π') α γ s.2 s.1 hE hαγ
      (aux_lem_16232 P n hnd)).1
    generalize Function.update E α (fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω +
      (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω) = aux_sym_991 at aux_sym_8976 h_step_47734
    rw [(aux_lem_17417 S P E a a hP hE.1).2.1] at aux_sym_8976 aux_sym_10764
    refine ⟨aux_sym_8976.trans ?_, (aux_sym_6440.aux_le_lem_2853 (L := A.M.Sub Unit) A.mass _).trans
      ((aux_sym_279.aux_eq_lem_7953 P _).symm.trans_le aux_sym_10764)⟩
    rw [← (aux_lem_17417 S P aux_sym_991 a a hP h_step_47734).2.1, ← aux_sym_279.aux_eq_lem_7953 P, aux_sym_1256.Lift.aux_eq_lem_12875]
    have hip := aux_sym_6440.aux_eq_lem_6867 (L := (A.res P).M.Sub Unit) (A.res P).mass
      (A.auxDef_6224 P (F.aux_decl_154 s)) (S.aux_sym_5969 P aux_sym_991 a)
    rw [(S.fld_76 P hP).mean _ a h_step_47734, mul_zero, sub_zero] at hip
    rw [← hip]
    exact (le_abs_self _).trans ((aux_le_lem_2748 _ _).trans
      (mul_le_mul_of_nonneg_left
        (aux_sym_6440.aux_le_lem_2853 (L := (A.res P).M.Sub Unit) (A.res P).mass _) (aux_sym_6881 _)))

end aux_sym_4781.AuxNs3552
