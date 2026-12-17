import Proofs.Matrix.MatrixSubmoduleNormLe
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmodule11
import Proofs.Matrix.MatrixDetLinIndep8
import Proofs.Matrix.MatrixSubmoduleLinearMapMem5
import Proofs.Matrix.MatrixEq10
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_13207 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.e2 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.e2 (n h_step_10517)) h_step_18191 := h_step_38883
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_16875 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_6731 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.e2 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.e2 n)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_37529 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191 := h_step_38883
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_5268
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_10278.U aux_sym_6671.aux_sym_6529.aux_sym_7990 Submodule
open aux_sym_2962.AuxNs4467 (aux_sym_9224 aux_mem_lem_1004 aux_decl_445 aux_sym_3501)
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_11009 aux_sym_995)
open N.A (aux_sym_6353 AuxStruct67 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_1750)
open NormedSpace (exp)
open scoped N.aux_sym_10325
theorem aux_eq_lem_1727 (aux_sym_10256 : F.aux_sym_3740) (sp : aux_sym_2902.auxDef_11408) (w : AuxNs2779) (h : AuxNs2640) {D₀ H₀ : AuxStruct54} {t₀ φ₀ h_step_36782 c₀ q} (Y : aux_sym_10140 D₀ H₀ t₀ φ₀ h_step_36782 c₀ q) (tt : t₀ * t₀ = 1)
    (s₀ : auxDef_194 D₀) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 t₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 H₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 φ₀).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n))))) (aux_sym_4729.aux_sym_10314.aux_sym_326 34) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun k => ∀ W D ι l, AuxNs149 n W D → aux_sym_8415 D₀ D ι W W → aux_sym_1042 ι l t₀ → ∃ H φ ψ ι',
      aux_sym_7591 n (W ^ k) D H l φ ψ (aux_sym_4062 ι *ᵥ c₀) q ∧ φ * ι' = ι * φ₀ ∧ aux_sym_8415 H₀ H ι' (W ^ k) (W ^ k) := by
  by_cases h₀ : ∀ ω ∈ auxDef_2239 D₀, ω * t₀ = t₀ * ω
  swap
  · exact ⟨0, fun W D ι l _ b x => (h₀ (x.aux_sym_1126 b s₀)).elim⟩
  obtain ⟨⟨h_step_42705, h_step_30969⟩, ⟨M, d₀⟩, ⟨R, z⟩, h_step_10517⟩ := aux_sym_4729.W.AuxNs2935.aux_decl_34 Y tt s₀
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨aux_sym_10146, h⟩, aux_sym_10046, w⟩ := h_step_10517 _ (.inl rfl) h₀, h_step_10517 _ (.inr rfl) Y.aux_decl_444, aux_mem_lem_1738 h n, aux_exists_lem_517 w n
  obtain ⟨i, h_step_18191, aux_sym_7635, aux_sym_4725⟩ : ∃ i : ℕ, aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 (max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) (3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R))))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 i) 0 ∧
    (q ≤ i ∧ q⁻¹ ≤ i) ∧ 3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R)) ≤ i :=
    ⟨max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) _, .aux_sym_3724 le_rfl, ⟨Nat.ceil_le.1 (by omega), Nat.ceil_le.1 (by omega)⟩, le_max_right _ _⟩
  refine ⟨i * ((3 + (aux_sym_10146 + 1) * (aux_sym_10046 + 1)) * (n * n + n + 1)), fun W D ι l o b xl => ?_⟩
  have t := o.2.2.2
  obtain ⟨⟨l', a1, a2, a3⟩, π, p1, p2, aux_sym_838⟩ := e1 D ι W W b, e2 D ι W W b
  obtain rfl := aux_sym_1042.eq b xl ⟨a1, a2⟩ rfl
  obtain ⟨H, φ, ψ, rfl, f1, d1, sat, hm, aux_sym_3129, aux_sym_4418⟩ := aux_lem_436 Y tt b xl ⟨p1, p2⟩ aux_sym_10256 sp
  obtain ⟨Λ, e, aux_sym_10091⟩ := aux_sym_4593 Y tt s₀ o.2.1 b xl ⟨p1, p2⟩ f1 hm aux_sym_3129 aux_sym_4418
  have u : ∀ c, (W + 2) ^ c ≤ W ^ (3 * c) := aux_sym_6826 (b := 0) t le_rfl W.zero_le
  have aux_sym_5892 : (i : ℚ) ≤ (W ^ i : ℕ) := Nat.cast_le.2 (aux_decl_603 t le_rfl)
  have dl := aux_lem_9774 a3 ((u _).trans (aux_sym_5620 (j := i) t (by omega)))
  have dp := aux_lem_9774 (sat _ _ _ aux_sym_838) ((u _).trans (aux_sym_5620 (j := i) t (by omega)))
  have aux_sym_9439 := aux_lem_9774 (sat _ _ _ (e ▸ aux_lem_296 b.1 d₀)) (((Nat.mul_le_mul_left W (aux_decl_603 t le_rfl)).trans_eq (pow_succ' W M).symm).trans
    (aux_sym_5620 (j := i) t (by omega)))
  have aux_sym_2416 := (inv_le_iff_one_le_mul₀ Y.q0).1 (aux_sym_7635.2.trans aux_sym_5892)
  have aux_sym_5578 : aux_sym_4062 ι *ᵥ c₀ ∈ span ℝ (aux_sym_4529 D l (W ^ i)) := (span_le (p := comap (aux_sym_4062 ι).mulVecLin (span ℝ (aux_sym_4529 D l (W ^ i))))).2 (by
    rintro _ ⟨⟨a, rfl⟩, a1, a2⟩
    obtain ⟨k, aux_sym_5270, aux_sym_5336, d⟩ := aux_le_lem_5732 b.1
    have a3 := aux_sym_4761 tt b xl a1
    have m := Y.aux_sym_208 aux_mem_lem_1004
    have v := aux_eq_lem_12066 s₀ o.2.1 b (aux_sym_4062 φ₀ *ᵥ H₀.y₀ + c₀) (aux_sym_3459 a)
    have m' := (aux_sym_1771 (b.2.2.2.1 _ m.1)).aux_sym_4426 (aux_sym_4062 ι *ᵥ aux_sym_3459 a)
    rw [aux_eq_lem_9594, aux_eq_lem_9594, aux_eq_lem_2690 (v := aux_sym_3459 a) (a1.2 _ m.2)] at v
    change aux_sym_4062 ι *ᵥ aux_sym_8218 (aux_sym_7755 a) ∈ span ℝ _
    refine (smul_mem_iff _ (Nat.cast_ne_zero.2 aux_sym_5270.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(d a).imp fun z e => (congrArg aux_sym_8218 e).trans
      ((aux_eq_lem_3820 _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (eq_of_matrix_lem_481 ι _).symm)), smul_mem _ _ a3, ?_⟩)
    refine ((aux_eq_lem_2690 ((smul_mem _ (k : ℝ) a3).2 _ ((eq_of_matrix_lem_355 xl.1 _).trans (congrArg _ m.2)))).symm.trans (aux_eq_lem_14344 _ _)).trans_le ?_
    rw [Nat.cast_pow]
    exact (aux_lem_2302 o.aux_sym_105 (aux_le_lem_10494 o.aux_sym_105 k.cast_nonneg ((Nat.cast_le.2 aux_sym_5336).trans_eq (pow_one _).symm)) ((le_mul_of_one_le_left m'
      (Nat.one_le_cast.2 (aux_sym_10535 s₀))).trans (v.trans_le ((mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)).trans
      (aux_lem_2302 o.aux_sym_105 (aux_le_lem_5953 o.1 o.aux_sym_105) (aux_le_lem_5953 le_rfl o.aux_sym_105) R.cast_nonneg)))) m').trans (aux_sym_5684 o.aux_sym_105 (by omega))) z
  replace o := o.mono (Nat.le_self_pow (by omega : i ≠ 0) W)
  replace aux_sym_5892 := aux_sym_7635.1.trans aux_sym_5892
  rw [pow_mul]
  generalize W ^ i = W at o aux_sym_5892 dl dp aux_sym_9439 aux_sym_2416 aux_sym_5578
  obtain ⟨x, m, aux_sym_5344⟩ := h W D l _ o Λ.i dl (aux_sym_10140.aux_sym_208 Λ aux_mem_lem_1004)
  obtain ⟨P, B⟩ := w D _ x (o.mono (Nat.le_self_pow aux_sym_10146.succ_ne_zero W)) aux_sym_5344
  obtain ⟨y, m', rfl⟩ := aux_sym_10140.aux_sym_625 Λ m.1 m.2
  obtain ⟨k, aux_sym_5270, aux_sym_9054⟩ := aux_sym_10140.aux_sym_9054 Λ dp aux_sym_2416 m'
  have aux_sym_3055 := Nat.le_self_pow (by omega : 3 + (aux_sym_10146 + 1) * (aux_sym_10046 + 1) ≠ 0) W
  have hn : H.n ≤ n := (Λ.S.hom.2.1.ge.trans (rank_le_height _)).trans o.1
  have aux_sym_7769 := (aux_sym_8326 hn (o.2.2.2.trans aux_sym_3055) m' fun u _ => by
    rw [Nat.cast_pow, pow_add, pow_mul, ← Nat.cast_pow W (aux_sym_10146 + 1), ← smul_mem_iff _ aux_sym_5270, ← aux_sym_10140.aux_decl_167 Λ u]
    exact span_mono (Set.image_subset_iff.2 fun v a => by exact aux_sym_9054 _ v a) (apply_mem_span_image_of_mem_span (k • (aux_sym_4062 ψ).mulVecLin)
      (aux_le_lem_6771 B (mem_top (x := aux_sym_4062 φ *ᵥ u))))).trans
    (Nat.cast_le.2 (aux_sym_5620 (o.2.2.2.trans aux_sym_3055) (Nat.le_succ _)))
  replace aux_sym_3055 := aux_sym_3055.trans (Nat.le_self_pow (n * n + n).succ_ne_zero _)
  rw [pow_mul]
  exact ⟨H, φ, ψ, _, ⟨Λ, o.mono aux_sym_3055, ⟨hn, Λ.S.hom.1, aux_sym_7769, o.2.2.2.trans aux_sym_3055⟩, d1, sat _ _, aux_lem_9774 dp aux_sym_3055, aux_lem_9774 dl aux_sym_3055,
    aux_sym_5892.trans (Nat.cast_le.2 aux_sym_3055), aux_sym_2416.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_3055) Y.q0.le), aux_lem_25928 aux_sym_3055 aux_sym_5578⟩, e,
    aux_sym_10091 _ _ (aux_lem_9774 aux_sym_9439 aux_sym_3055) aux_sym_7769⟩
theorem aux_lem_27490 (aux_sym_10256 : F.aux_sym_3740) (sp : aux_sym_2902.auxDef_11408) (w : AuxNs2779) (z : AuxNs600) (cn : AuxNs3929) (h : AuxNs2640) : AuxNs4862 := fun D₀ t₀ H₀ φ₀ c₀ s₀ i₀ tt S n => by
  obtain ⟨q, q0, k⟩ := S.aux_sym_9261
  have Y : aux_sym_10140 D₀ H₀ t₀ φ₀ ((q • aux_sym_9261 H₀.L ℚ)⁻¹ * (φ₀ᵀ * aux_sym_9261 D₀.L ℚ)) c₀ q := ⟨S, i₀, q0, k, mul_nonsing_inv_cancel_left _ _ (by
    rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ q0.ne') (det_ne_zero_lem_7 H₀.mem)).isUnit)⟩
  have h_step_42705 := (aux_sym_4729.W.AuxNs2935.aux_decl_34 Y tt s₀).1.1
  obtain ⟨⟨c1, a⟩, ⟨c2, b⟩, aux_sym_10146, c⟩ := aux_eq_lem_1727 aux_sym_10256 sp w h Y tt s₀ n, aux_iff_lem_1570 w h cn n, aux_lem_11906 w z n
  refine ⟨(2 * c1 + 1) * (c2 + aux_sym_10146 + 1), q, fun D ι X t B α l s o e x i f => ?_⟩
  have g := aux_eq_lem_5959 i.2.1
  have t2 := Nat.le_self_pow two_ne_zero (X + B + 2)
  have e' := aux_lem_16920 (W := (X + B + 2) ^ 2) e i.1 g i.2.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have xl : aux_sym_1042 (α * ι) l t₀ := ⟨by rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, (x 0).1, Matrix.mul_assoc], fun ω v =>
    (aux_sym_303.1 i.1.1).mul_right_cancel (by
      rw [mul_assoc, f, ← mul_assoc, g ω v, mul_assoc, (x 0).2 ω v, ← mul_assoc, ← f, mul_assoc, mul_assoc, g ω v])⟩
  obtain ⟨H, φ, ψ, ι', I, p, r⟩ := a _ D _ l ⟨o, s, e'.2.2.2.2.1, by omega⟩ e' xl
  rw [← pow_mul] at I r
  have u : ∀ V T, X + B + 2 ≤ V → T ≤ V → (X + B + 2) ^ (2 * c1) ≤ V ^ (2 * c1 + 1) ∧ T ≤ V ^ (2 * c1 + 1) ∧
      ∀ j ≤ c2 + aux_sym_10146 + 1, (V ^ (2 * c1 + 1)) ^ j ≤ V ^ ((2 * c1 + 1) * (c2 + aux_sym_10146 + 1)) := fun V T v v' =>
    ⟨(Nat.pow_le_pow_left v _).trans (aux_sym_5620 (by omega) (by omega)), v'.trans (Nat.le_self_pow (by omega) V), fun j l =>
      (pow_mul _ _ _).ge.trans (aux_sym_5620 (by omega) (Nat.mul_le_mul_left _ l))⟩
  have u0 := (u _ _ le_rfl le_rfl).1.trans ((pow_one _).ge.trans ((u _ _ le_rfl le_rfl).2.2 1 (by omega)))
  refine ⟨H, φ, ι', I.L.S, I.d1, p, ⟨aux_lem_9774 r.1 u0, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1.trans (Nat.cast_le.2 u0), r.2.2.2.2.2⟩,
    I.L.k, I.L.i, (aux_eq_lem_3889 Y tt e' xl).1, aux_lem_9774 I.dl u0, fun Γ V v => ?_, fun y m T => ?_⟩
  · obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := u (X + V + B + 2) V (by omega) (by omega)
    obtain ⟨Γ', v', k⟩ := b _ D H l φ ψ _ q Γ (I.mono u1) ⟨v.1, v.2.1, v.2.2.trans aux_sym_8753⟩
    exact ⟨Γ', ⟨v'.1, v'.2.1, v'.2.2.trans (aux_sym_10939 _ (by omega))⟩, fun γ m e => (I.aux_sym_81 (v.1 m) e).imp fun _ a =>
      ⟨a.2, (aux_sym_4863 _ _).trans (I.aux_sym_9281 (v.1 m) e)⟩, k⟩
  obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := u (X + B + T + 2) T (by omega) (by omega)
  exact (c _ D H l φ ψ _ q (I.mono u1) y m).imp (fun a s => aux_lem_29261 (a (aux_lem_29261 s aux_sym_8753)) (aux_sym_10939 _ (by omega)))
    fun a s => aux_lem_29261 (a (aux_lem_29261 s aux_sym_8753)) (aux_sym_10939 _ (by omega))
end aux_sym_6671.aux_sym_6529.aux_sym_5268
