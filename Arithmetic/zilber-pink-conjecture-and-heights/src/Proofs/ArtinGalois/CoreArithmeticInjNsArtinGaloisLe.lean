import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs
import Proofs.CoreArithmetic.CoreArithmeticInjNsCoreArithmeticExistsPart2
import Proofs.CoreArithmetic.KCoreArithmeticEqPart11
import Proofs.PolynomialRings.KPolynomialRingsExists
import Proofs.ArtinGalois.KArtinGaloisExists
set_option autoImplicit false
noncomputable section

section
namespace OptimalSubvarieties.CoreArithmeticInjNs
theorem artin_galois_le_lem_1260 : MatrixLinearNs1842.IsMatrixLinearExistsPred432 := by
  refine ⟨6, rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ a b m, b = a + j m → φ b ≤ ψ a := fun a b m e => e ▸ S.le a m
  have matrix_linear_le_lem_2210 : ∀ a b m, b = -(a + j m) → φ b ≤ ψ a := fun a b m e => by rw [e, S.even]; exact S.le a m
  have convex_measure_exists_lem_240 : ∀ a m, ψ (a + j m) = ψ a := fun a m => le_antisymm
    (by obtain ⟨k, hk⟩ := S.ex (a + j m); rw [← hk]; exact witt_subspace_le_of_fin_place_ideal_lem_2 _ _ (m + k) (by rw [map_add, add_assoc]))
    (by obtain ⟨k, hk⟩ := S.ex a; rw [← hk]; exact witt_subspace_le_of_fin_place_ideal_lem_2 _ _ (k - m) (by rw [map_sub]; abel))
  have ev : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨k, hk⟩ := S.ex (-a); rw [← hk]; exact matrix_linear_le_lem_2210 _ _ (-k) (by rw [map_neg]; abel)
  have K0 : K ≠ 0 := (zero_lt_one.trans_le S.one.1).ne'
  have convexMeasureDef_642 : lam ≠ 0 := (zero_lt_one.trans_le S.one.2).ne'
  have c0 := mul_ne_zero K0 convexMeasureDef_642
  have kl : K * (lam * lam) ≤ K * lam * (K * lam) := by
    rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_mul_of_one_le_left' S.one.1))
  have up : ∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ K * lam * (K * lam) * (ψ P * ψ P * ψ Q * ψ Q) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex (P + Q)
    obtain ⟨b, hb⟩ := S.ex (P - Q)
    obtain ⟨c, hc⟩ := S.cls (a + b)
    obtain ⟨d, hd⟩ := S.cls 0
    obtain ⟨m, hm⟩ := S.core_arithmetic_prop_of_sum_lem_62 (P + Q + j a) (P - Q + j b) (j (a + b + (2 : ℤ) • c)) (j (0 + (2 : ℤ) • d))
      (-P - j (a + b + c + d)) (by simp only [map_add, map_zsmul, map_zero]; module)
    rw [ha, hb] at hm
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (witt_subspace_le_of_fin_place_ideal_lem_2 Q (P + Q + j a + (-P - j (a + b + c + d)) + H • j m) (H • m - b - c - d) (by
        simp only [map_add, map_sub, map_zsmul]; module))
      (matrix_linear_le_lem_2210 Q (P - Q + j b + (-P - j (a + b + c + d)) + H • j m) (a + c + d - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (matrix_linear_le_lem_2210 P (j (a + b + (2 : ℤ) • c) + (-P - j (a + b + c + d)) + H • j m) (d - c - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (matrix_linear_le_lem_2210 P (j (0 + (2 : ℤ) • d) + (-P - j (a + b + c + d)) + H • j m) (a + b + c - d - H • m) (by
        simp only [map_add, map_sub, map_zsmul, map_zero]; module))
    calc _ ≤ ψ (P + Q) * ψ (P - Q) * ((lam * _) * (lam * _)) := le_mul_of_one_le_right' (one_le_mul hc hd)
      _ = lam * lam * (ψ (P + Q) * ψ (P - Q) * φ (j (a + b + (2 : ℤ) • c)) * φ (j (0 + (2 : ℤ) • d))) := by ac_rfl
      _ ≤ lam * lam * (K * (ψ Q * ψ Q * ψ P * ψ P)) := mul_le_mul' le_rfl (hm.trans (mul_le_mul' le_rfl e))
      _ = K * (lam * lam) * (ψ P * ψ P * ψ Q * ψ Q) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have lo : ∀ P Q, ψ P * ψ P * ψ Q * ψ Q ≤ K * lam * (K * lam) * (ψ (P + Q) * ψ (P - Q)) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex P
    obtain ⟨b, hb⟩ := S.ex Q
    obtain ⟨m, hm⟩ := S.core_arithmetic_prop_of_sum_lem_62 (P + j a) (P + j a) (Q + j b) (-(Q + j b)) (-(P + j a)) (by module)
    rw [S.even, ha, hb] at hm
    have z := (witt_subspace_le_of_fin_place_ideal_lem_2 0 (P + j a + -(P + j a) + H • j m) (H • m) (by rw [map_zsmul]; module)).trans S.up
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul' z z)
      (matrix_linear_le_lem_2210 (P - Q) (Q + j b + -(P + j a) + H • j m) (a - b - H • m) (by simp only [map_sub, map_zsmul]; module)))
      (matrix_linear_le_lem_2210 (P + Q) (-(Q + j b) + -(P + j a) + H • j m) (a + b - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module))
    calc _ ≤ K * (lam * lam * ψ (P - Q) * ψ (P + Q)) := hm.trans (mul_le_mul' le_rfl e)
      _ = K * (lam * lam) * (ψ (P + Q) * ψ (P - Q)) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have c1 : 1 ≤ K * lam := one_le_mul S.one.1 S.one.2
  simp only [mul_assoc _ K lam]
  generalize K * lam = c at c0 c1 up lo
  have cp : 0 ≤ matrixLinearDef_900 c := matrix_linear_eq_zero_lem_146 (Γ := Γ) ▸ (log_le_lem_776 one_ne_zero c0).2 c1
  have Q : CoreArithmeticNs2378 (fun a => matrixLinearDef_900 (ψ a)) (matrixLinearDef_900 c + matrixLinearDef_900 c) := ⟨add_nonneg cp cp,
    fun a => congrArg matrixLinearDef_900 (le_antisymm (ev a) (by simpa using ev (-a))),
    fun P Q => by simpa [artin_galois_le_lem_1172, h0, c0] using (log_le_lem_776 (by simp [h0]) (by simp [h0, c0])).2 (up P Q),
    fun P Q => by simpa [artin_galois_le_lem_1172, h0, c0] using (log_le_lem_776 (by simp [h0]) (by simp [h0, c0])).2 (lo P Q)⟩
  have polynomial_rings_prop_lem_1164 : c * c ≤ c ^ 6 := by rw [← sq]; exact pow_le_pow_right₀ c1 (by norm_num)
  have sq' : ∀ a b : Γ, (a * b) ^ 2 = a * a * b * b := fun a b => by rw [sq]; ac_rfl
  refine ⟨fun P Q => ⟨sq' _ _ ▸ (up P Q).trans (mul_le_mul' polynomial_rings_prop_lem_1164 le_rfl), sq' _ _ ▸ (lo P Q).trans (mul_le_mul' polynomial_rings_prop_lem_1164 le_rfl)⟩,
    fun P x n hn ⟨m, hm⟩ => ?_, fun P n => ⟨?_, ?_⟩, fun r p B m n WittSubspaceNs1172 h1 h2 hm => ?_⟩
  · rw [← log_le_lem_776 (h0 _) (by simp [h0, c0]), artin_galois_le_lem_1172 (by simp [c0]) (h0 _), card_eq_lem_550 c0]
    have := Q.tor hn (x := x) (fun a k => by
      rw [mul_comm, mul_smul, natCast_zsmul, ← hm, ← map_zsmul, convex_measure_exists_lem_240]) P
    linear_combination (norm := (apply le_of_eq; module)) this
  · rw [← log_le_lem_776 (by simp [h0]) (by simp [h0, c0]), artin_galois_le_lem_1172 (by simp [c0]) (h0 _), card_eq_lem_550 c0, card_eq_lem_550 (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.mvpoly_poly_eq_lem_14.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · rw [← log_le_lem_776 (h0 _) (by simp [h0, c0]), artin_galois_le_lem_1172 (by simp [c0]) (by simp [h0]), card_eq_lem_550 c0, card_eq_lem_550 (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · have constantZero : B ≠ 0 := (zero_lt_one.trans_le WittSubspaceNs1172).ne'
    have bp : 0 ≤ matrixLinearDef_900 B := matrix_linear_eq_zero_lem_146 (Γ := Γ) ▸ (log_le_lem_776 one_ne_zero constantZero).2 WittSubspaceNs1172
    have t : ∀ a, ψ a ≤ B ∧ 1 ≤ B * ψ a → matrixLinearDef_900 (ψ a) ≤ matrixLinearDef_900 B ∧ -matrixLinearDef_900 (ψ a) ≤ matrixLinearDef_900 B := fun a h => by
      have := (log_le_lem_776 one_ne_zero (mul_ne_zero constantZero (h0 a))).2 h.2
      rw [matrix_linear_eq_zero_lem_146, artin_galois_le_lem_1172 constantZero (h0 a)] at this
      exact ⟨(log_le_lem_776 (h0 a) constantZero).2 h.1, by linear_combination (norm := (apply le_of_eq; module)) this⟩
    have complexAnalyticDef_134 := mul_ne_zero constantZero c0
    constructor
    · rw [← log_le_lem_776 (h0 _) (pow_ne_zero _ complexAnalyticDef_134), card_eq_lem_550 complexAnalyticDef_134, artin_galois_le_lem_1172 constantZero c0]
      linear_combination (norm := (apply le_of_eq; module)) Q.core_arithmetic_prop_lem_8 p bp (fun i => t _ (h1 i)) (fun i i' c => t _ (h2 i i' c)) n m hm +
        nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
    · rw [← log_le_lem_776 one_ne_zero (mul_ne_zero (pow_ne_zero _ complexAnalyticDef_134) (h0 _)), matrix_linear_eq_zero_lem_146, artin_galois_le_lem_1172 (pow_ne_zero _ complexAnalyticDef_134) (h0 _),
        card_eq_lem_550 complexAnalyticDef_134, artin_galois_le_lem_1172 constantZero c0]
      have := Q.mvpoly_poly_eq_lem_14.core_arithmetic_prop_lem_8 p bp (fun i => by simpa using (t _ (h1 i)).symm)
        (fun i i' c => by simpa using (t _ (h2 i i' c)).symm) n m hm
      linear_combination (norm := (apply le_of_eq; module)) this + nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
end OptimalSubvarieties.CoreArithmeticInjNs
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94)
variable {g r M : ℕ}
theorem SumStruct42 (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : MatrixLinearNs1568 g M), 4 ∣ M → 0 < M → ∀ T ∈ absDef_574 g r,
    OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, matrix_linear_le_lem_562 (M * L) c₀ T a ∈ A) →
    (∀ k, coreArithmeticDef_2886 (2 * (M * L)) k ∈ A ∧ ν (coreArithmeticDef_2886 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (artinGaloisDef_1040 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : ArtinGaloisFramesNs (g + r), ∃ m : ArtinGaloisFramesNs g, ν (matrix_linear_le_lem_562 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • matrix_det_eq_lem m)) ≠ 0) →
    (∀ c, ν (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c) ≤ B) →
    (∃ U, IsAbsProdExistsPred U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (a : ArtinGaloisFramesNs (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (matrix_linear_le_lem_562 (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : ArtinGaloisFramesNs g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (matrix_linear_le_lem_562 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • matrix_det_eq_lem m)) := by
  obtain ⟨e, h_step_hyp_16620, tr⟩ := CoreArithmeticInjNs.artin_galois_le_lem_1260
  refine ⟨3 * ((e + 2) * e), by rw [h_step_hyp_16620], ?_⟩
  clear h_step_hyp_16620
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB core_arithmetic_mem_lem_1174 zmodZmodDef_140 mul det_eq_lem_342 nz mvpoly_poly_ideal_exists_lem_42 ⟨U, ⟨⟨U₀, PolynomialRingsNs994, PolynomialRingsNs2000⟩, PolynomialRingsNs1746⟩, lo⟩ a n hn
  have convexMeasureDef_642 : 0 < M * L := Nat.mul_pos hM hL
  have S := core_arithmetic_prop_lem_752 IsMatrixSumEqPred2 convexMeasureDef_642 c₀ hT n0
  have co := core_arithmetic_eq_lem_7450 hM hL c₀ T
  generalize matrix_linear_le_lem_562 (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have h_lt_hyp_74 : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : ArtinGaloisFramesNs (g + r) → Γ := fun a => ν (u a)
  have matrixMatrixDef_208 : ∀ {a b k}, u a = coreArithmeticDef_2886 (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (zmodZmodDef_140 k).1 _ (core_arithmetic_mem_lem_1174 b), (zmodZmodDef_140 k).2, one_mul]
  have red : ∀ (a : ArtinGaloisFramesNs (g + r)) (m : ArtinGaloisFramesNs g), ∃ c : artinGaloisDef_1040 g → Fin 4, φ (a + l • matrix_det_eq_lem m) = φ (a + l • matrix_det_eq_lem fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (matrixMatrixDef_208 (S.convex_measure_exists_lem_240 _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_2944]; module
  choose cm abs_eq_lem_1044 using fun a : ArtinGaloisFramesNs (g + r) => Finite.exists_max fun c : artinGaloisDef_1040 g → Fin 4 => φ (a + l • matrix_det_eq_lem fun i => ((c i : ℕ) : ℤ))
  let ψ : ArtinGaloisFramesNs (g + r) → Γ := fun a => φ (a + l • matrix_det_eq_lem fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : ArtinGaloisFramesNs (g + r)) (m : ArtinGaloisFramesNs g), φ (a + l • matrix_det_eq_lem m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (abs_eq_lem_1044 a c)
  have matrix_linear_mem_lem_1976 : ∀ a, φ a ≤ ψ a := fun a => by simpa [show matrix_det_eq_lem (r := r) (0 : ArtinGaloisFramesNs g) = 0 from (coreArithmeticDef_1448 r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (IsMvpolyPolyLtPred22 o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := mvpoly_poly_ideal_exists_lem_42 (o, fun i => ⟨q * cm ((-(4 * l)) • up (IsMvpolyPolyLtPred22 o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [h_lt_hyp_74, mul_smul, ← core_arithmetic_eq_lem_2944, ← h_lt_hyp_74]
    rfl
  have polynomial_rings_lt_lem_158 : (-(4 * l)) • up (g := g) (IsMvpolyPolyLtPred22 (none : complexAnalyticDef_96 r)) = 0 :=
    core_arithmetic_eq_lem_6052 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, IsMvpolyPolyLtPred22])
  obtain ⟨-, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := tr _ _ Γ (l • coreArithmeticDef_1448 r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have val_fld_1812 : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (core_arithmetic_mem_lem_1174 a) (core_arithmetic_mem_lem_1174 b)) (core_arithmetic_mem_lem_1174 c)) (core_arithmetic_mem_lem_1174 d), by
          rw [mul _ (mul_mem (mul_mem (core_arithmetic_mem_lem_1174 a) (core_arithmetic_mem_lem_1174 b)) (core_arithmetic_mem_lem_1174 c)) _ (core_arithmetic_mem_lem_1174 d), mul _ (mul_mem (core_arithmetic_mem_lem_1174 a) (core_arithmetic_mem_lem_1174 b)) _ (core_arithmetic_mem_lem_1174 c),
            mul _ (core_arithmetic_mem_lem_1174 a) _ (core_arithmetic_mem_lem_1174 b)]⟩
      obtain ⟨i, hi⟩ := det_eq_lem_342 _ (val_fld_1812 a b c d).1 _ (fun i => mul_mem (zmodZmodDef_140 _).1 (val_fld_1812 _ _ _ _).1) (S.core_arithmetic_prop_of_sum_lem_62 a b c d y h)
      rw [(val_fld_1812 _ _ _ _).2, mul _ (zmodZmodDef_140 _).1 _ (val_fld_1812 _ _ _ _).1, (zmodZmodDef_140 _).2, one_mul, (val_fld_1812 _ _ _ _).2, mul_smul] at hi
      exact ⟨coreArithmeticDef_20 i, hi⟩, le, fun a => ⟨_, rfl⟩, polynomial_rings_lt_lem_158 ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := PolynomialRingsNs994.2 m
      choose k hk using h
      have := lo _ (PolynomialRingsNs2000 c hc)
      rw [← co, polynomial_rings_lt_lem_158, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • matrix_det_eq_lem _
      rw [← core_arithmetic_eq_lem_2944, ← core_arithmetic_eq_lem_2944, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have matrix_linear_mem_lem_1776 : 1 ≤ K * B := one_le_mul hK hB
  have contDef_4 : ∀ o, ψ ((-(4 * l)) • up (IsMvpolyPolyLtPred22 o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (IsMvpolyPolyLtPred22 o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ matrix_linear_mem_lem_1776)), by
      obtain ⟨c, hc⟩ := PolynomialRingsNs1746 o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((matrix_linear_mem_lem_1976 _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • matrix_det_eq_lem _ = _
      rw [core_arithmetic_eq_lem_2944, ← hl']; module⟩
  have e1 : ∀ i : Fin r, IsMvpolyPolyLtPred22 (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [IsMvpolyPolyLtPred22, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (IsMvpolyPolyLtPred22 (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine core_arithmetic_eq_lem_6052 (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, IsMvpolyPolyLtPred22, a1, h.ne]
    · simp [up, IsMvpolyPolyLtPred22, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := matrix_linear_lt_lem_352 r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ matrix_linear_mem_lem_1776)) (fun i => e1 i ▸ contDef_4 _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ contDef_4 _
      · rw [add_comm]; exact e2 i' i h ▸ contDef_4 _) (by simpa [hN'] using hn)
  have coreArithmeticDef_660 : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [sum_eq_lem_2080 fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [coreArithmeticDef_660] at s1 s2
  have sh : ∀ m : ArtinGaloisFramesNs g, φ (N • a + l • matrix_det_eq_lem m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • matrix_det_eq_lem m) := fun m => by
    obtain ⟨k, hk⟩ := witt_subspace_ne_lem_30 S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • matrix_det_eq_lem m + (2 * (2 * l)) • matrix_det_eq_lem (card_abs_prod_le_lem a))
    refine Eq.trans (congrArg φ ?_) ((matrixMatrixDef_208 hk).trans (matrixMatrixDef_208 (S.convex_measure_exists_lem_240 _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', sum_eq_lem_1494 a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_le_lem_2088 a N
  have MatrixLinearNs996 : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ matrix_linear_mem_lem_1776 ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero MatrixLinearNs996
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(matrix_linear_mem_lem_1976 a).trans (le_of_pow_le_pow_left₀ MatrixLinearNs996 zero_le' (witt_subspace_eq_lem_2272.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' MatrixLinearNs996).1 (s2.trans ((mul_le_mul' le_rfl witt_subspace_eq_lem_3180).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl
theorem val_abs_sum_exists_lem (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : MatrixLinearNs1568 g M), 4 ∣ M → 0 < M → ∀ T ∈ absDef_574 g r,
    OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c) ≤ B) →
    (∃ U, IsAbsProdExistsPred U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (a : ArtinGaloisFramesNs (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (matrix_linear_le_lem_562 (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : ArtinGaloisFramesNs g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (matrix_linear_le_lem_562 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • matrix_det_eq_lem m)) := by
  obtain ⟨e, h_step_hyp_16620, h⟩ := SumStruct42 IsMatrixSumEqPred2
  refine ⟨e, h_step_hyp_16620, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have convexMeasureDef_642 : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrix_card_exists_lem convexMeasureDef_642, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (core_arithmetic_prop_lem_752 IsMatrixSumEqPred2 convexMeasureDef_642 c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [core_arithmetic_eq_lem_2944, ← mul_smul, mul_comm _ (2 : ℤ)])⟩
end OptimalSubvarieties.MatrixLinearNs1842.K
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270 AbelianHeightsNs314 PolynomialRingsNs1260 polynomial_rings_le_lem_1078)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem artin_galois_exists_lem_436 (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) (r : ℕ) : ∃ E : ℕ, E = 288 * (r ^ 2 + 1) ∧ ∀ g M m (c₀ : MatrixLinearNs1568 g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ absDef_574 g r,
    OptimalSubvarieties.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : tensorLiouvilleDef_74 g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, CoreArithmeticNs1650 T (N * ξ i) X (2 ^ X)) → w ≠ 0 → CoreArithmeticNs1650 T w 1 1 → 0 < D →
    (∃ U, IsAbsProdExistsPred U ∧ ∀ c ∈ U, ∃ f, MatrixLinearNs1270 f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : ArtinGaloisFramesNs (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = matrix_linear_le_lem_562 L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ∧ CoreArithmeticNs1650 T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, h_step_hyp_16620, matrixLinearDef_1624⟩ := val_abs_sum_exists_lem IsMatrixSumEqPred2
  obtain ⟨e', h_step_hyp_55178, gb⟩ := SumStruct42 IsMatrixSumEqPred2
  refine ⟨(e + e') * (r ^ 2 + 1), by rw [h_step_hyp_16620, h_step_hyp_55178], ?_⟩
  clear h_step_hyp_16620 h_step_hyp_55178
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx MatrixLinearNs996 h_step_hyp_1050 hξ polynomial_rings_lt_lem_158 hw CoreArithmeticNs646 ⟨U, hU, inv⟩ hY L a y hL ha hy
  have core_arithmetic_eq_lem_13294 : j w ≠ 0 := (map_ne_zero j).2 polynomial_rings_lt_lem_158
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = mvpolyPolyDef_146 (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have WittSubspaceWeightNs10 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have mvpoly_poly_eq_lem_1986 : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O WittSubspaceWeightNs10)).2 (CurveReduction.artin_galois_ne_zero_lem_780 _ N)
    have polynomial_rings_eq_lem_4406 : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O core_arithmetic_eq_lem_13294)).2 ((O.valuation_le_one_iff _).2 h2))
    have polynomial_rings_eq_lem_3516 : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O WittSubspaceWeightNs10), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact matrixLinearDef_1624 g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ mvpoly_poly_eq_lem_1986) polynomial_rings_eq_lem_4406) (fun c => hx c ▸ (polynomial_rings_eq_lem_3516 _).trans
        ((le_self_pow₀ mvpoly_poly_eq_lem_1986 CoreArithmeticNs646.ne').trans (le_mul_of_one_le_right' polynomial_rings_eq_lem_4406))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, coreArithmeticDef_570⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O core_arithmetic_eq_lem_13294) X), mul_one, ← map_pow,
        ← map_pow j, ← coreArithmeticDef_570, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (CurveReduction.val_le_of_mvpoly_poly_lem_30 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 (CurveReduction.ArtinGaloisNs678.submoduleAbsDef_2 _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize h_exp_le_hyp_114 : e' * (r ^ 2 + 1) = E' at hY
  have abelianHeightsDef_334 : (2 * N) ^ Y * w ^ Y * y ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := CurveReduction.artin_galois_iff_lem_48.2 fun O hO => by
    obtain ⟨O, rfl⟩ := CoreArithmeticInjNs.artin_galois_eq_lem_3026 j O
    have h2 : j w ∈ O := CurveReduction.artin_galois_iff_lem_48.1 hw.1 _ hO
    have := (vb O (fun i => CurveReduction.artin_galois_iff_lem_48.1 (hξ i).1 _ hO) h2 _ r (sum_mem_lem_182 M ha)).1
    rw [core_arithmetic_eq_lem_5574 hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (matrix_linear_eq_lem_3186 (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (matrix_linear_eq_lem_3186 (pos O WittSubspaceWeightNs10) (CurveReduction.artin_galois_ne_zero_lem_780 _ N) (show D * E ≤ Y by omega)))
      (matrix_linear_eq_lem_3186 (pos O core_arithmetic_eq_lem_13294) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨abelianHeightsDef_334, mul_mem hw.1 abelianHeightsDef_334, fun φ ρ r1 r2 => ?_⟩
  by_cases linear_recurrence_eq_lem_96 : val φ w = 0
  · rw [CurveReduction.artin_galois_mem_lem_24 φ hw.artin_galois_le_lem_2152 (CurveReduction.artin_galois_mem_lem_1018 abelianHeightsDef_334), linear_recurrence_eq_lem_96, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := polynomial_rings_exists_of_inj_lem_2 (j.comp (mvpolyPolyDef_588 T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.artin_galois_le_lem_2152⟩ core_arithmetic_eq_lem_13294
    (by rwa [← CurveReduction.artin_galois_eq_lem_2930])
  replace hψ : ∀ b ∈ mvpolyPolyDef_588 T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (CurveReduction.artin_galois_eq_lem_2930 φ hb).symm⟩
  have convexMeasureDef_642 : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : mvpolyPolyDef_588 T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : ArtinGaloisFramesNs (g + r), matrix_linear_le_lem_562 (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : ArtinGaloisFramesNs g, 1 ≤ O.valuation (matrix_linear_le_lem_562 (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • matrix_det_eq_lem m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => CurveReduction.mvpoly_poly_tot_deg_le_lem_134 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, CurveReduction.mvpoly_poly_mem_lem_24 T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).artin_galois_le_lem_2152⟩) (h1 ⟨w, hw.artin_galois_le_lem_2152⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N MatrixLinearNs996.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      CurveReduction.mvpoly_poly_tot_deg_le_lem_134 core_arithmetic_eq_lem_13294 (h1 ⟨w, hw.artin_galois_le_lem_2152⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have core_arithmetic_mem_lem_1174 : ∀ a, matrix_linear_le_lem_562 (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have h_mem_hyp_3112 : ∀ i, ξ i ∈ mvpolyPolyDef_588 T := fun i => CurveReduction.polynomial_rings_mem_lem_538 MatrixLinearNs996 (hξ i).artin_galois_le_lem_2152
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 linear_recurrence_eq_lem_96
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have h_le_hyp_11092 : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (polynomial_rings_le_lem_1078 X) (one_le_pow₀ r1)
  have h_le_hyp_1686 : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (CurveReduction.val_le_lem_2 φ MatrixLinearNs996 (h_mem_hyp_3112 i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, abs_eq_zero_lem_310, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have h_card_le_hyp_254 : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ h_le_hyp_11092 CoreArithmeticNs646.ne').trans (le_mul_of_one_le_left (by positivity) (polynomial_rings_le_lem_1078 D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ abs_eq_zero_lem_310))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (h_le_hyp_11092.trans h_card_le_hyp_254)) core_arithmetic_mem_lem_1174 (fun k => by
      have zmodZmodDef_140 := mem _ fun O _ _ => val_mem_lem_84 convexMeasureDef_642 k O
      exact ⟨zmodZmodDef_140, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← CurveReduction.artin_galois_eq_zero_lem_8 ψ zmodZmodDef_140, matrix_card_exists_lem convexMeasureDef_642, CurveReduction.tensor_liouville_eq_zero_lem_2]) (by positivity))⟩)
    (fun p hp q hq => by simp only [CurveReduction.artin_galois_mem_lem_24 ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, CurveReduction.artin_galois_mem_lem_24 ψ (natCast_mem A _) hp, CurveReduction.sum_mem_lem,
        CurveReduction.sum_mem_lem_4 ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, core_arithmetic_mem_lem_1174 _⟩,
        (CurveReduction.artin_galois_eq_lem_2930 ψ (core_arithmetic_mem_lem_1174 _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (h_mem_hyp_3112 _)).2]; exact (h_le_hyp_1686 _).trans h_card_le_hyp_254)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, coreArithmeticDef_570⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) coreArithmeticDef_570
      simp only [CurveReduction.artin_galois_mem_lem_24 φ (h_mem_hyp_3112 _) (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ h_mem_hyp_3112 f), CurveReduction.mvpoly_poly_mem_lem_304 φ h_mem_hyp_3112, CurveReduction.artin_galois_eq_zero_lem_8 φ hw.artin_galois_le_lem_2152, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (h_mem_hyp_3112 _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ h_le_hyp_11092 h_le_hyp_1686⟩ _ r (sum_mem_lem_182 M ha)).1
  have mvpolyPolyDef_1426 := core_arithmetic_mem_lem_1174 ((M : ℤ) • a)
  rw [core_arithmetic_eq_lem_5574 hM, ← hy] at this mvpolyPolyDef_1426
  rw [h_exp_le_hyp_114, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have coreArithmeticDef_2748 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ mvpolyPolyDef_588 T := mul_mem hw.artin_galois_le_lem_2152 (mul_mem (natCast_mem _ _) (pow_mem hw.artin_galois_le_lem_2152 Y))
  rw [← (hψ _ (mul_mem hw.artin_galois_le_lem_2152 (CurveReduction.artin_galois_mem_lem_1018 abelianHeightsDef_334))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, CurveReduction.artin_galois_mem_lem_24 ψ (hψ _ coreArithmeticDef_2748).1 mvpolyPolyDef_1426, (hψ _ coreArithmeticDef_2748).2, CurveReduction.artin_galois_mem_lem_24 φ hw.artin_galois_le_lem_2152 (mul_mem (natCast_mem _ _)
    (pow_mem hw.artin_galois_le_lem_2152 Y)), CurveReduction.artin_galois_mem_lem_24 φ (natCast_mem _ _) (pow_mem hw.artin_galois_le_lem_2152 Y), CurveReduction.artin_galois_eq_zero_lem_8 φ hw.artin_galois_le_lem_2152, CurveReduction.sum_mem_lem, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_step_hyp_1050) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at h_le_hyp_11092
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]
end OptimalSubvarieties.MatrixLinearNs1842.K
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270 AbelianHeightsNs314 PolynomialRingsNs1260 polynomial_rings_le_lem_1078)
open MatrixLinearNs2372.ComplexAnalyticNs108.I (card_prod_mem_lem_46)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem artin_galois_eq_lem_10086 (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) (artin_galois_eq_lem_6502 : IsArtinGaloisExistsPred458) (aut : F.IsArtinGaloisExistsPred448) : IsArtinGaloisExistsPred312 := by
  intro g r M m n lv R₀ hB₀ hg₀ hr₀ h_step_hyp_8892 hm₀ _
  classical
  have M0 := polynomial_rings_lt_lem_180 lv
  obtain ⟨E, h_step_hyp_16620, hE⟩ := artin_galois_exists_lem_436 IsMatrixSumEqPred2 r
  let artinGaloisDef_670 : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (tensorLiouvilleDef_74 g r M) + g + X) * E
  let q := Fintype.card (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r))
  have coreArithmeticDef_1234 : CoreArithmeticNs1418.ArtinGaloisNs394 _ artinGaloisDef_670 := ((((((((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6)).add ((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6)).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).add
    (CoreArithmeticNs1418.ArtinGaloisNs394.const _)).add (CoreArithmeticNs1418.ArtinGaloisNs394.const g)).add CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).mul (CoreArithmeticNs1418.ArtinGaloisNs394.const E))
  have mvpoly_poly_eq_lem_1986 := (CoreArithmeticNs1418.ArtinGaloisNs394.const 32).mul (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow 2)
  have polynomial_rings_eq_lem_4406 := (CoreArithmeticNs1418.ArtinGaloisNs394.const (8 * M ^ 2)).mul (mvpoly_poly_eq_lem_1986.pow q)
  obtain ⟨c, h_step_hyp_29458, hc⟩ := CoreArithmeticNs1418.ArtinGaloisNs394.ex <| (((((coreArithmeticDef_1234.add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.mul coreArithmeticDef_1234)).add ((((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 3)).mul
    coreArithmeticDef_1234)).add CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).add (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.mul (mvpoly_poly_eq_lem_1986.mul (polynomial_rings_eq_lem_4406.mul polynomial_rings_eq_lem_4406)))).add ((CoreArithmeticNs1418.ArtinGaloisNs394.const (m + 1)).add ((CoreArithmeticNs1418.ArtinGaloisNs394.const 2).mul
      ((((CoreArithmeticNs1418.ArtinGaloisNs394.const 4).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).pow (g + g)).mul ((((CoreArithmeticNs1418.ArtinGaloisNs394.const 8).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).pow r))))
  have h_eq_hyp_8764 := ArtinGaloisNs298.R.card_le_lem_370 hB₀ hg₀ hr₀ h_step_hyp_8892
  have h_le_hyp_10738 : q ≤ CoreArithmeticNs1418.E 2 R₀ := ArtinGaloisNs298.R.card_le_lem_1100 (hB₀.E 1) (ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 hB₀ hg₀ hr₀)
  refine ⟨c, (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hB₀ ?_) (by norm_num); rw [h_step_hyp_29458, h_step_hyp_16620]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)), ?_⟩
  clear h_step_hyp_29458 h_step_hyp_16620 h_eq_hyp_8764 h_le_hyp_10738
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨PolynomialRingsNs1210, mvpolyPolyDef_182, ⟨Q, sQ, coreArithmeticDef_482⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, polynomial_rings_not_lem_24, complexAnalyticDef_58, norm_sum_le_lem_4⟩, ok⟩
  have c1 := hc X PolynomialRingsNs1210
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have convexMeasureDef_642 := odd.pos
  obtain ⟨IsMvpolyPolyCoeffNeZeroPred, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have polynomial_rings_lt_lem_158 : w ≠ 0 ∧ CoreArithmeticNs1650 T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨mvpolyPolyDef_182.basis.1.ne_zero 0, CoreArithmeticNs1650.polynomialRingsDef_42 0⟩, ⟨one_ne_zero, CoreArithmeticNs1650.mvpoly_poly_eq_lem.mono zero_le_one le_rfl⟩]
  let U : Bool → ArtinGaloisFramesNs (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have artin_galois_le_lem_2234 : ∀ b, cond b G.T' G.T ∈ absDef_574 g r ∧ OptimalSubvarieties.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = matrix_linear_le_lem_562 l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (norm_sum_le_lem_4 c).1, fun a => (sU a).1⟩, ⟨s2, polynomial_rings_not_lem_24, fun c => (norm_sum_le_lem_4 c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : MatrixLinearNs2108 l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (artin_galois_le_lem_2234 b).1 (artin_galois_le_lem_2234 b).2.1 _ L T ξ G.j
    _ w N X _ (artinGaloisDef_670 X) (artin_galois_le_lem_2234 b).2.2.1 mvpolyPolyDef_182.pos mvpolyPolyDef_182.le mvpolyPolyDef_182.hs polynomial_rings_lt_lem_158.1 polynomial_rings_lt_lem_158.2 (by omega)
    (by simpa only [← coreArithmeticDef_482] using artin_galois_exists_of_mvpoly_poly_lem_62 ty sQ le_rfl b) le_rfl l a _ convexMeasureDef_642 (abs_sum_le_lem_232 ha) ((artin_galois_le_lem_2234 b).2.2.2 a)
  generalize artinGaloisDef_670 X = Y at hU c1
  have abelianHeightsDef_106 : ∀ k, G.ζ l k ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := fun k => CurveReduction.artin_galois_iff_lem_48.2 fun O _ => by
    obtain ⟨O, rfl⟩ := CoreArithmeticInjNs.artin_galois_eq_lem_3026 G.j O
    exact ValuationSubring.mem_comap.2 (IsMvpolyPolyCoeffNeZeroPred k ▸ val_mem_lem_84 convexMeasureDef_642 k O)
  have int : ∀ b a, MatrixLinearNs2108 l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (CurveReduction.artin_galois_mem_lem_346 T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (CoreArithmeticNs98 T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | MatrixLinearNs2108 l a} ∪ G.U' l '' {a | MatrixLinearNs2108 l a})
  have IsTensorLiouvilleLePred : ∀ E : IntermediateField (CoreArithmeticNs98 T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, CurveReduction.artin_galois_mem_lem_278 T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have MatrixLinearNs996 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 mvpolyPolyDef_182.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × CoreArithmeticNs3880 g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if MatrixLinearNs2108 l (absDef_20 p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (absDef_20 p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, IsMvpolyPolyCoeffNeZeroPred, IsMvpolyPolyCoeffNeZeroPred, CoreArithmeticNs1376.artin_galois_eq_lem_6108, CoreArithmeticNs1376.artin_galois_eq_lem_6108, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, MatrixLinearNs2108 l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := artin_galois_exists_lem_910 convexMeasureDef_642 (core_arithmetic_prop_lem_752 IsMatrixSumEqPred2 convexMeasureDef_642 c₀ (artin_galois_le_lem_2234 b).1 (artin_galois_le_lem_2234 b).2.1) ha
        rw [← IsMvpolyPolyCoeffNeZeroPred, ← (artin_galois_le_lem_2234 b).2.2.2, ← (artin_galois_le_lem_2234 b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero polynomial_rings_lt_lem_158.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero MatrixLinearNs996)))
          (pow_ne_zero _ polynomial_rings_lt_lem_158.1)) (mul_assoc w _ _ ▸ IsTensorLiouvilleLePred E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ MatrixLinearNs996 (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (IsTensorLiouvilleLePred (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := mvpolyPolyDef_182.basis.isAlgebraic_field
  have fd : FiniteDimensional (CoreArithmeticNs98 T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨abelianHeightsDef_106, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have contDef_4 : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨contDef_4.ne'⟩
    have pr := CoreArithmeticNs1376.artin_galois_eq_lem_9808 contDef_4
    have IsTensorLiouvilleLePred : Countable (CoreArithmeticNs98 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have artinGaloisDef_1328 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (CoreArithmeticNs98 T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (CoreArithmeticNs98 T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | MatrixLinearNs2108 l a} ∪ G.U' l '' {a | MatrixLinearNs2108 l a})
    have e : G.K l T ξ = K.restrictScalars (CoreArithmeticNs98 T) := by
      rw [IntermediateField.adjoin_adjoin_left, CoreArithmeticNs3620.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have h_finite_hyp_108 : FiniteDimensional (CoreArithmeticNs98 T) K := fd
    have abelianHeightsDef_568 : FiniteDimensional E K := Module.Finite.right (CoreArithmeticNs98 T) E K
    have rk := CoreArithmeticNs1376.mvpoly_poly_finrank_exists_lem (D := Fin (32 * l ^ 2) × PolynomialRingsNs64 g r M l × PolynomialRingsNs64 g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = absDef_436 c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = absDef_436 c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := CoreArithmeticNs1376.artin_galois_eq_lem_6674 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := artin_galois_eq_lem_5278 artin_galois_eq_lem_6502 IsMatrixSumEqPred2 lv convexMeasureDef_642 s1 n1 (σ := s) (complexAnalyticDef_58 ▸ fx _) fun c => (norm_sum_le_lem_4 c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := artin_galois_eq_lem_5278      artin_galois_eq_lem_6502 IsMatrixSumEqPred2 lv convexMeasureDef_642 s2 polynomial_rings_not_lem_24 (σ := s) (complexAnalyticDef_58 ▸ fx _) fun c => (norm_sum_le_lem_4 c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, IsMvpolyPolyCoeffNeZeroPred, CoreArithmeticNs1376.artin_galois_eq_lem_6108, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (CoreArithmeticNs98 T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have mvpoly_poly_eq_lem_1986 : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have polynomial_rings_eq_lem_4406 : Fintype.card (PolynomialRingsNs64 g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mvpoly_poly_eq_lem_1986 _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (mvpolyPolyDef_182.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul mvpoly_poly_eq_lem_1986 (Nat.mul_le_mul polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_4406)))
  · intro l' hl'
    obtain ⟨core_arithmetic_ne_zero_lem_186, h_step_hyp_51746⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right convexMeasureDef_642
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [IsMvpolyPolyCoeffNeZeroPred, core_arithmetic_ne_zero_lem_186, coreArithmeticDef_2886, coreArithmeticDef_2886]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, artin_galois_eq_lem_9080 ha p, G.j.injective (by rw [(sU _).1, (h_step_hyp_51746 _).1, core_arithmetic_eq_lem_5574 p0])⟩))
    · exact sub _ (.inr ⟨_, artin_galois_eq_lem_9080 ha p, G.j.injective (by rw [(sU _).2, (h_step_hyp_51746 _).2, core_arithmetic_eq_lem_5574 p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (mvpolyPolyDef_182.hs i).mono (by omega) ((AbelianHeightsNs314.submoduleDef_184 X).le (by omega))
    · refine CoreArithmeticNs1650.mono (D := 0) (B := 1) ⟨abelianHeightsDef_106 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (polynomial_rings_le_lem_1078 _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← CurveReduction.artin_galois_eq_zero_lem_8 φ (CurveReduction.artin_galois_mem_lem_1018 (abelianHeightsDef_106 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, IsMvpolyPolyCoeffNeZeroPred, matrix_card_exists_lem convexMeasureDef_642, map_one]), CurveReduction.tensor_liouville_eq_zero_lem_2]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((AbelianHeightsNs314.submoduleDef_184 _).le (by omega))
      · exact CoreArithmeticNs1650.mvpoly_poly_eq_lem_20 (by positivity)
end OptimalSubvarieties.MatrixLinearNs1842.K
end
