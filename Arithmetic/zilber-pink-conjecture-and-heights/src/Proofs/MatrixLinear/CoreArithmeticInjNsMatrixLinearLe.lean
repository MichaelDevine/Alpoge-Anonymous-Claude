import Proofs.MatrixLinear.MatrixLinearNs1698ArtinGaloisNs636
import Proofs.CoreArithmetic.CoreArithmeticInjNsCoreArithmeticExistsPart2
import Proofs.CombinatoricsGraph.KCombinatoricsGraphEq
import Proofs.MatrixLinear.CoreArithmeticInjNsMatrixEq242
import Proofs.ArtinGalois.AbelianHeightsNs384FinrankLe286
import Proofs.CombinatoricsGraph.MatrixLinearNs1698AbsMvpolyPoly
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.CoreArithmeticInjNs
theorem matrix_linear_le_lem_1698 : MatrixLinearNs1842.IsMatrixLinearExistsPred406 := by
  refine ⟨6, le_rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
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
theorem SumStruct38 (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) (tr : IsMatrixLinearExistsPred406) : ∃ e : ℕ, e ≤ 144 ∧ ∀ g r M (c₀ : MatrixLinearNs1568 g M), 4 ∣ M → 0 < M → ∀ T ∈ absDef_574 g r,
    OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, matrix_linear_le_lem_562 (M * L) c₀ T a ∈ A) →
    (∀ k, coreArithmeticDef_2886 (2 * (M * L)) k ∈ A ∧ ν (coreArithmeticDef_2886 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (artinGaloisDef_1040 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : ArtinGaloisFramesNs (g + r), ∃ m : ArtinGaloisFramesNs g, ν (matrix_linear_le_lem_562 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • matrix_det_eq_lem m)) ≠ 0) →
    (∀ c, ν (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c) ≤ B) →
    (∃ U, IsAbsProdExistsPred U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (a : ArtinGaloisFramesNs (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (matrix_linear_le_lem_562 (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : ArtinGaloisFramesNs g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (matrix_linear_le_lem_562 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • matrix_det_eq_lem m)) := by
  obtain ⟨e, core_arithmetic_eq_lem_18972, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), by nlinarith, ?_⟩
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
end OptimalSubvarieties.MatrixLinearNs1842.K
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94)
open OptimalSubvarieties.MatrixLinearNs748 (polynomial_rings_eq_lem_1228 val_iff_lem_8 ArtinGaloisNs2550)
open MatrixLinearNs2372.CurveReduction (PolynomialRingsNs1260)
variable {g r M : ℕ}
theorem matrix_linear_eq_lem_4248 : MatrixLinearNs748.Ext → MatrixLinearNs1698.IsMatrixLinearExistsPred382 := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, -, coreArithmeticDef_2492, gc⟩, -, coreArithmeticDef_2204, -⟩ g
  rintro M ⟨c, 𝒯, G⟩ r T k σ ⟨hT, _, hz, hk⟩ hσ
  have hM := G.polynomial_rings_prop_lem_952.1
  have B := coreArithmeticDef_2492 g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.galois_mem_lem_4 σ (by
    rw [MatrixLinearNs2372.CoreArithmeticNs3844.artin_galois_eq_lem_3402, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 ε ∧ TensorLiouvilleNs68 (2 * M) (artin_galois_mem_lem_1100 ε.1) 1 ∧ arithmeticAction γ.1 T₁ = arithmeticAction ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, CoreArithmeticNs3844.matrix_lt_lem_52 a, (CoreArithmeticNs3844.polynomial_rings_eq_lem_5172 _ _).symm⟩
  have log_sum_prod_exists_lem : TensorLiouvilleStruct16 σ T (arithmeticAction ε.1 T₁) fun N => ε.1 * u N := ((coreArithmeticDef_2204 g r).1 _ _ _ _ m).2.1 _ _ _
    ((coreArithmeticDef_2204 g r).2 ε e0 (PolynomialRingsNs244.matrix_linear_eq_lem_9064 (G.polynomial_rings_prop_lem_952.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ log_sum_prod_exists_lem⟩
theorem matrix_linear_eq_lem_8458 : MatrixLinearNs748.Ext → MatrixLinearNs748.IsAbsSumExistsPred18 := by
  rintro ⟨-, -, -, -, -, ⟨-, mvpoly_poly_eq_lem_1986, -⟩, -⟩ g R₀ hR hg
  obtain ⟨e, core_arithmetic_eq_lem_18972, gb⟩ := SumStruct38 CoreArithmeticNs3844.core_arithmetic_ne_zero_lem_348 CoreArithmeticInjNs.matrix_linear_le_lem_1698
  replace core_arithmetic_eq_lem_18972 : e ≤ R₀ := core_arithmetic_eq_lem_18972.trans (le_trans (by norm_num) hR)
  refine ⟨(Fintype.card (artinGaloisDef_1040 g → Fin 2) + (g + 1)) * e, (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))), fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((mvpoly_poly_eq_lem_1986 g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M => ν (![1, 1 / 2] p.1 * IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) p.2)
  obtain ⟨R, coreArithmeticDef_1016⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) p.2) := ⟨_, rfl⟩
  rw [← coreArithmeticDef_1016] at hR
  have abelianHeightsDef_526 : ∀ a b, ν (OptimalSubvarieties.co M T a / OptimalSubvarieties.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := abelianHeightsDef_526 (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [IsMvpolyPolyCoeffNeZeroPred, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have convexMeasureDef_642 : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (artinGaloisDef_1040 g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrix_card_exists_lem convexMeasureDef_642, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (sum_le_of_inj_lem_2 hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (core_arithmetic_prop_lem_752 CoreArithmeticNs3844.core_arithmetic_ne_zero_lem_348 convexMeasureDef_642 c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [core_arithmetic_eq_lem_2944, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => abelianHeightsDef_526 _ _)
    ((combinatorics_graph_exists_lem_98 h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.linear_recurrence_le_lem, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (abelianHeightsDef_526 (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (matrix_det_eq_lem x + up (-(N : ℤ) • m))) n (sum_mem_lem_182 M (by
      simp only [Pi.smul_apply, Pi.add_apply, core_arithmetic_eq_zero_lem_1018, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [core_arithmetic_eq_lem_5574 hM, CoreArithmeticNs3844.core_arithmetic_eq_lem_12532, ← combinatorics_graph_eq_lem_1678 four_pos, ← combinatorics_graph_eq_lem_1428 mvpoly_poly_eq_lem_1986 hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (artinGaloisDef_1040 g → Fin 2))))).trans ?_))
  rw [coreArithmeticDef_1016, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M => ν ((![1, 1 / 2] p.1 * IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) p.2) ^ _))
    (Finset.mem_univ p)
theorem matrix_linear_eq_lem_6842 : MatrixLinearNs748.Ext → MatrixLinearNs748.IsFinrankExistsPred126 := by
  rintro ⟨-, -, -, -, -, ⟨-, mvpoly_poly_eq_lem_1986, -⟩, -⟩ g r M hM R₀ hR hg hr h_lt_hyp_276
  classical
  obtain ⟨c, matrixDef_284, hc⟩ := (((CoreArithmeticNs272.const 2).mul (CoreArithmeticNs272.polynomial_rings_eq_lem_6.pow 2)).mul (((CoreArithmeticNs272.const 2).mul (((CoreArithmeticNs272.const M).mul CoreArithmeticNs272.polynomial_rings_eq_lem_6).pow 2)).pow
    (Fintype.card (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r))))).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  refine ⟨c, matrixDef_284, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have convexMeasureDef_642 : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := CoreArithmeticNs1376.artin_galois_eq_lem_9808 p2
  let s : ArtinGaloisFramesNs (g + r) → ℂ := fun a => matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := MatrixLinearNs1568 g M × (artinGaloisDef_1040 g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → ArtinGaloisFramesNs (g + r) := fun p => (M : ℤ) • (matrix_det_eq_lem (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → ArtinGaloisFramesNs (g + r) := fun p => (N : ℤ) • CoreArithmeticNs3844.coreArithmeticDef_1940 (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := MatrixLinearNs790.linear_recurrence_eq_lem_6 MatrixLinearNs790.polynomial_rings_eq_lem_3572 k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (absMeasurableDef d.2 (a₁ p)) / s (absMeasurableDef d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := combinatorics_graph_dvd_lem_12 (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (absMeasurableDef d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (CoreArithmeticNs3844.statement_type_bridge hT.1 convexMeasureDef_642 (hd a).1 (hd a).2))
    obtain ⟨i, hi, matrixLinearDef_166⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact matrixLinearDef_166
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have matrix_linear_eq_lem_4104 : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : artinGaloisDef_1040 g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (matrix_linear_eq_lem_4104 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (matrix_linear_eq_lem_4104 _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((mvpoly_poly_eq_lem_1986 g r).1 T hT).2.2.2 M (none, c₀)).2, combinatorics_graph_eq_lem_1428 mvpoly_poly_eq_lem_1986 hT hN, CoreArithmeticNs3844.complex_analytic_eq_lem_226 hM, combinatorics_graph_eq_lem_1678 hN M, mul_comm N,
      CoreArithmeticNs3844.statement_type_bridge hT.1 hN (b := matrix_det_eq_lem (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨matrix_det_eq_lem y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_2944]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), combinatorics_graph_eq_lem_1678 hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))
end OptimalSubvarieties.MatrixLinearNs1842.K
end
section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs748 OptimalSubvarieties.MatrixLinearNs748.I
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred CardStruct)
open MatrixLinearNs790 (matrix_linear_exists_lem artinGaloisDef_98 SchemesCurvesNs116)
variable {g r : ℕ}
theorem matrix_linear_le_lem_2104 (h0 : CardStruct) (h1 : AbelianHeightsNs24) : absDef_560 ![(1 : ℂ), 1 / 2] ≤ (1 : ℕ) := by
  have := MatrixLinearNs1698.sum_exists_of_lin_indep_lem ⊥
  have a := MatrixLinearNs1698.log_height_ne_zero_lem_6 h0 ⊥ (x := 2) (by simp) (-1)
  have b := MatrixLinearNs1698.log_height_ne_zero_lem_6 h0 ⊥ (x := 2) (by simp) 0
  have c := ((h1.1 _ _ ![(1 : ℂ), 2] ![(1 : ℂ), 1] 1 fun Γ _ ν t p => by
    have x : (1 : Γ) ≤ val_iff_lem_8 ν ![(1 : ℂ), 1] := le_trans (by simp) (artin_galois_le_lem_1446 ν _ 0)
    have y := p.2 1 1
    rw [one_add_one_eq_two, max_self, map_one, mul_one] at y
    refine le_trans (Finset.sup_le fun i _ => ?_) (le_mul_of_one_le_right' x)
    fin_cases i
    · simpa using p.1
    · simpa using y).2 ((h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨0, by simp⟩, fun i j => by
      fin_cases i <;> fin_cases j <;> simpa using isAlgebraic_one⟩) (Function.ne_iff.2 ⟨0, by simp⟩)).2
  simp only [MatrixLinearNs1698.IsAbsMvpolyPolyEqZeroPred, _root_.zpow_neg_one, zpow_zero, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_mul] at a b c ⊢
  rw [one_div, a]
  linarith
def IsFinrankAbsSumExistsPred (g r M b : ℕ) : Prop := (∀ T ∈ absDef_574 g r, co M T ≠ 0) ∧ ∃ c C : ℕ, c ≤ b ∧ C ≤ b ∧ ∀ (T : ArtinGaloisNs1088 (g + r)) k, MatrixLinearNs1698.CoreArithmeticNs1482 M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : AlgClosureLoc10) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ WittSubspaceNs1056 Z ∧
      absDef_560 Z ≤ C + absDef_560 (IsMvpolyPolyCoeffNeZeroPred (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, ConvexMeasureSitesNs2 k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (polynomial_rings_eq_lem_1228 T (matrix_linear_exists_lem N x) m / ϑ)
theorem matrix_linear_prop_lem_306 (E : Ext) (h0 : CardStruct) (h1 : AbelianHeightsNs24) {g r M R₀ : ℕ} (tac_step_4 : MatrixLinearNs1698.ArtinGaloisNs636 g M) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (hM : M ≤ R₀) : IsFinrankAbsSumExistsPred g r M (CoreArithmeticNs1418.E 2 R₀) := by
  have matrix_linear_le_lem_2338 := MatrixLinearNs1842.K.matrix_linear_eq_lem_4248 E g M tac_step_4
  obtain ⟨c₁, 𝒯, G⟩ := tac_step_4
  have M0 := G.polynomial_rings_prop_lem_952.1
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ absDef_574 g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, mvpoly_poly_eq_lem_1986, he⟩ := MatrixLinearNs1842.K.matrix_linear_eq_lem_8458 E g R₀ hR hg
  obtain ⟨c, polynomial_rings_eq_lem_4406, hc⟩ := MatrixLinearNs1842.K.matrix_linear_eq_lem_6842 E g r M M0 R₀ hR hg hr hM
  have hC := matrix_linear_le_lem_2104 h0 h1
  refine ⟨ne, e + c, 1, (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))), (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))), fun T k core_arithmetic_ne_zero_lem_632 N n 𝓜 MatrixLinearNs996 hm => ?_⟩
  have := core_arithmetic_ne_zero_lem_632.2.1
  have := MatrixLinearNs1698.sum_exists_of_lin_indep_lem k
  obtain ⟨c₀, n0⟩ := (off T core_arithmetic_ne_zero_lem_632.1).2 none
  have one : IsMvpolyPolyCoeffNeZeroPred (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T core_arithmetic_ne_zero_lem_632.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, IsHasSumEqPred, z, core_arithmetic_eq_lem_15176⟩ := hc T k N 𝓜 MatrixLinearNs996 fun σ f => matrix_linear_le_lem_2338 r T k σ core_arithmetic_ne_zero_lem_632 f
  have a2 : WittSubspaceNs1056 ![(1 : ℂ), 1 / 2] := (artin_galois_prop_lem_1316 (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := h1.2.2 _ _ _ _ a2 (artin_galois_prop_lem_1316 h0 (ne T core_arithmetic_ne_zero_lem_632.1) core_arithmetic_ne_zero_lem_632.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    IsHasSumEqPred.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, matrix_linear_mem_lem_1776, by rw [matrix_linear_ne_zero_lem_38]; linarith,
    fun x m h => ⟨core_arithmetic_eq_lem_15176 c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (artin_galois_le_lem_1446 ν _ 0).trans (he r M G.polynomial_rings_prop_lem_952.2.1 M0 T core_arithmetic_ne_zero_lem_632.1 c₀ n0 N n x m MatrixLinearNs996 (hm m h) Γ ν t p)
  rw [tot_deg_le_lem_116] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (artin_galois_le_lem_1446 ν _ (0, (none, c₀), (none, c₀)))) l))
end OptimalSubvarieties.CoreArithmeticInjNs
end
section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs748 OptimalSubvarieties.MatrixLinearNs748.I
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred CardStruct)
open MatrixLinearNs790 (matrix_linear_exists_lem artinGaloisDef_98 SchemesCurvesNs116)
variable {g r : ℕ}
theorem matrix_linear_lt_lem_254 : Ext → CardStruct → AbelianHeightsNs24 → IsMatrixMemPred2 → MatrixLinearNs1698.IsFinrankExistsPred68 := by
  intro E h0 h1 matrix_linear_eventually_of_submodule_lem_4 g M tac_step_4 r R₀ hR hg hr hM
  have M0 : 0 < M := tac_step_4.elim fun _ x => x.elim fun _ y => y.polynomial_rings_prop_lem_952.1
  obtain ⟨ne, c, C, complexAnalyticDef_134, coreArithmeticDef_2754, V⟩ := matrix_linear_prop_lem_306 E h0 h1 tac_step_4 hR hg hr hM
  obtain ⟨c₁, matrixDef_284, b₁⟩ := (((((CoreArithmeticNs3538.const (2 * M)).mul (CoreArithmeticNs3538.polynomial_rings_eq_lem_6.pow 2)).add CoreArithmeticNs3538.IsCoreArithmeticEqPred2).pow c).add
    (((CoreArithmeticNs3538.const (c * (r ^ 2 + 1))).mul (CoreArithmeticNs3538.const (C + 1 + Fintype.card (tensorLiouvilleDef_74 g r M)))).add
      ((CoreArithmeticNs3538.IsCoreArithmeticEqPred2.mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6).pow (Fintype.card (artinGaloisDef_1040 g))))).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  refine ⟨c₁, matrixDef_284, fun T k α D core_arithmetic_ne_zero_lem_632 polynomialRingsDef_1072 ⟨CoreArithmeticNs646, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.artin_galois_le_lem_818.2.1 g r).1 ℚ).1 α).1 polynomialRingsDef_1072
  have hT := core_arithmetic_ne_zero_lem_632.1
  have hτ : tau_2 T ∈ absDef_314 g := hT.2
  obtain ⟨eT, h_step_hyp_38604, -⟩ := (E.artin_galois_le_lem_818.2.2.1 g r).1 T hT
  have e' := ((E.artin_galois_le_lem_818.2.2.1 g r).2.1 _ hτ (polynomial_rings_eq_lem_2610 T) _ h_step_hyp_38604).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', h_step_hyp_8732, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, matrix_linear_le_lem_2088, -⟩ := (E.artin_galois_le_lem_818.2.2.1 g r).2.1 _ hτ' (toR γ * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b)
    (matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T))) (h_step_hyp_38604.add (IsSymm.map
    ((hs.map _).add ((((E.artin_galois_le_lem_818.1 g r).1 ℝ 0 0 0 0 0 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have PolynomialRingsStruct336 : (D : ℚ) ≠ 0 := by exact_mod_cast CoreArithmeticNs646.ne'
  have h_ne_zero_hyp_1782 : (D : ℝ) ≠ 0 := by exact_mod_cast CoreArithmeticNs646.ne'
  have en : ∀ p q, combinatorics_graph_eq_lem_20 γ b s (matrix_linear_eq_lem_9940 g r p) (matrix_linear_eq_lem_9940 g r q) = A (matrix_linear_eq_lem_9940 g r p) (matrix_linear_eq_lem_9940 g r q) / D := fun p q => by
    have := congrFun (congrFun hA (matrix_linear_eq_lem_9940 g r p)) (matrix_linear_eq_lem_9940 g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ PolynomialRingsStruct336]
  let A₀ : AbelianHeightsNs14 g ℤ := of fun i j => A (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inl j))
  let B : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ := of fun i j => A (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))
  let S : MatrixLinearNs1734 r ℤ := of fun i j => A (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))
  have a0 : combinatoricsGraphDef_32 A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ PolynomialRingsStruct336]; rfl
  have matrix_linear_eq_lem_4104 : ∀ i j, submoduleMatrixMatrixDef_2 b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [submoduleMatrixMatrixDef_2, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, matrixLinearDef_906 (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : submoduleMatrixMatrixDef_2 s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((submoduleMatrixMatrixDef_2 b)ᵀ * J (Fin g) ℝ * submoduleMatrixMatrixDef_2 b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← abs_lt_lem_70, submoduleMatrixMatrixDef_2, map_apply, this]
      simp only [toR, submoduleMatrixMatrixDef_2, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := combinatorics_graph_eq_lem_5926 (submoduleMatrixMatrixDef_2 b *ᵥ artinGaloisDef_98 m) (submoduleMatrixMatrixDef_2 b *ᵥ artinGaloisDef_98 m)
    rw [combinatorics_graph_eq_lem_4700, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, combinatorics_graph_eq_lem_242,
      show matrixMatrixDef_114 (submoduleMatrixMatrixDef_2 b *ᵥ artinGaloisDef_98 m) (submoduleMatrixMatrixDef_2 b *ᵥ artinGaloisDef_98 m) = 0 by linarith, smul_zero, add_zero]
    simp only [artinGaloisDef_98, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : AbelianHeightsNs14 g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have artin_galois_eq_lem_1714 : ∀ X : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), abs_lt_lem_70] at this
  have coreArithmeticDef_2204 : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (combinatoricsGraphDef_32 A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have artin_galois_eq_lem_10278 : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : AbelianHeightsNs14 g ℤ) i j / D := fun i j => by
    have : toR (combinatoricsGraphDef_32 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [artin_galois_eq_lem_1714, map_neg, map_mul, map_mul, ← artin_galois_eq_lem_1714 (J _ _), abs_lt_lem_258, tr, map_neg, map_mul, map_mul, ← tr (J _ _), abs_lt_lem_70,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, combinatoricsGraphDef_32, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ h_ne_zero_hyp_1782]
  obtain ⟨σ, n, x, h_step_hyp_7516, key⟩ := matrix_linear_eventually_of_submodule_lem_4.1 g A₀ D CoreArithmeticNs646 (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change combinatoricsGraphDef_32 _ = combinatoricsGraphDef_32 _
      have : combinatoricsGraphDef_32 A₀ᵀ = (combinatoricsGraphDef_32 A₀)ᵀ := rfl
      rw [artin_galois_eq_lem_1714, artin_galois_eq_lem_1714, map_mul, map_mul, map_zsmul, ← artin_galois_eq_lem_1714, ← artin_galois_eq_lem_1714, ← artin_galois_eq_lem_1714, this, a0, abs_lt_lem_258, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, h_step_hyp_8732, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ coreArithmeticDef_2204))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ h_ne_zero_hyp_1782] at key
  have MatrixLinearNs996 : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_step_hyp_3136, fd, le, IsHasSumEqPred, abs_mem_lem_412, IsAbsEqZeroPred22, IsConvexMeasureExistsPred82, ok⟩ := V T k core_arithmetic_ne_zero_lem_632 (2 * M * D ^ 2) r (Finset.univ.image coeffDef_70)
    (Nat.pos_of_ne_zero MatrixLinearNs996) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [coeffDef_70]
      · simp only [coeffDef_70, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 matrix_linear_le_lem_2088
  obtain ⟨core_arithmetic_ne_zero_lem_186, ht⟩ := combinatorics_graph_le_lem_2992 (k := k') h1 IsAbsEqZeroPred22 (div_ne_zero h_step_hyp_7516 h_step_hyp_3136) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := combinatorics_graph_exists_lem_152 (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := combinatorics_graph_exists_lem_152 (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ coeffDef_70 p.1)
    rw [← matrix_linear_eq_lem_5244 B matrix_linear_eq_lem_4104, matrix_linear_ne_zero_lem_858] at e2
    obtain ⟨a₃, matrix_linear_eq_lem_9940⟩ := combinatorics_graph_exists_lem_152 (N := D * (M * D)) ⟨2, by ring⟩ MatrixLinearNs996 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← matrix_linear_eq_lem_5244 _ artin_galois_eq_lem_10278] at matrix_linear_eq_lem_9940
    have matrix_linear_eq_lem_662 : matrix_linear_exists_lem (M * D) a₁ + matrix_linear_exists_lem (M * D) a₂ = toR γ *ᵥ matrix_linear_exists_lem (2 * M * D ^ 2) a₃ := by
      rw [← matrix_linear_eq_lem_9940, mulVec_mulVec, coreArithmeticDef_2204, one_mulVec, artin_galois_lt_lem_932]
    choose x' hx using fun m => combinatorics_graph_exists_lem_152 (N := 2 * D ^ 2) ⟨M, by ring⟩ MatrixLinearNs996 (x m)
    have sh := combinatorics_graph_eq_lem_4416 (artinGaloisDef_1512 γ (tau_2 T)) (matrix_linear_exists_lem (M * D) a₁) (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s)) (coeffDef_70 p.1)
    rw [e2, matrix_linear_eq_lem_662, convex_measure_eq_lem_46 _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, combinatorics_graph_eq_lem_580 (matrixLinearDef_1370 T) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s)), add_div, s0,
      MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_10166] at sh
    have fin : σ / ϑ * co M (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b s) T) p = ∑ m, ex ((-matrixMatrixDef_114 (matrix_linear_exists_lem (M * D) a₁) (matrix_linear_exists_lem (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((coeffDef_70 p.1 ⬝ᵥ S *ᵥ coeffDef_70 p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-matrixMatrixDef_114 (matrix_linear_exists_lem (2 * M * D ^ 2) (x' m)) (matrix_linear_exists_lem (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (polynomial_rings_eq_lem_1228 T (matrix_linear_exists_lem (2 * M * D ^ 2) (x' m + a₃)) (coeffDef_70 p.1) / ϑ)))) := by
      have mvpoly_poly_tot_deg_exists_lem_18 : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T)) =
          matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s) + matrixMatrixDef_14 ((2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [combinatorics_graph_eq_lem_1438 E M m', polynomial_rings_eq_lem_1228, t1, t2, matrix_linear_le_lem_2088, e1, mvpoly_poly_tot_deg_exists_lem_18, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have linear_recurrence_eq_lem_486 := congrArg (· * (ex ((-matrixMatrixDef_114 (matrix_linear_exists_lem (M * D) a₁) (matrix_linear_exists_lem (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-matrixMatrixDef_114 (toR γ *ᵥ matrix_linear_exists_lem (2 * M * D ^ 2) a₃) (toR γ *ᵥ polynomial_rings_eq_lem_2610 T *ᵥ artinGaloisDef_98 (coeffDef_70 p.1)) / 2 : ℝ) : ℂ) *
        (ex (matrixLinearDef_906 (matrixLinearDef_1370 T) (coeffDef_70 p.1) / 2) * ex ((coeffDef_70 p.1 ⬝ᵥ S *ᵥ coeffDef_70 p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (matrix_linear_exists_lem (2 * M * D ^ 2) a₃ + polynomial_rings_eq_lem_2610 T *ᵥ artinGaloisDef_98 (coeffDef_70 p.1)))
      simp only [Finset.sum_mul] at linear_recurrence_eq_lem_486
      refine Eq.trans (by ring) (linear_recurrence_eq_lem_486.trans (Finset.sum_congr rfl fun m _ => ?_))
      have complexAnalyticDef_42 : OptimalSubvarieties.complexAnalyticDef_42 (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := sum_mem_lem_1646 (tau_2 T) (matrix_linear_exists_lem (2 * M * D ^ 2) (x' m)) (polynomial_rings_eq_lem_2610 T *ᵥ artinGaloisDef_98 (coeffDef_70 p.1)) (matrix_linear_exists_lem (2 * M * D ^ 2) a₃) g2
      rw [complexAnalyticDef_42, hx, polynomial_rings_eq_lem_1228, artin_galois_lt_lem_932, ← matrixLinearDef_906]
      linear_combination (ex ((-matrixMatrixDef_114 (matrix_linear_exists_lem (M * D) a₁) (matrix_linear_exists_lem (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (matrixLinearDef_906 (matrixLinearDef_1370 T) (coeffDef_70 p.1) / 2) * ex ((coeffDef_70 p.1 ⬝ᵥ S *ᵥ coeffDef_70 p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact ConvexMeasureSitesNs2.core_arithmetic_prop_lem_8 _ fun m => ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, combinatorics_graph_eq_lem_3666 (by positivity),
        one_pow]) (ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412 (combinatorics_graph_eq_lem_2958 ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412
          (combinatorics_graph_eq_lem_2958 ⟨M ^ 2, by ring⟩ N2 _) (ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412 (combinatorics_graph_eq_lem_3666 MatrixLinearNs996 _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := core_arithmetic_ne_zero_lem_632.2.1
  obtain ⟨al, h_step_hyp_47316⟩ := artin_galois_prop_lem_1316 h0 (ne T hT) core_arithmetic_ne_zero_lem_632.2.2.2
  have p0 := combinatorics_graph_le_lem_410 h0 al
  have p1 := card_le_lem_510 h0 h1 al h_step_hyp_47316
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have IsMvpolyPolyCardExistsPred10 := (b₁ (D + 2) (by linarith)).2
  have witt_subspace_eq_lem_336 : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have core_arithmetic_exists_lem_182 : ((Finset.univ : Finset (artinGaloisDef_1040 g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (artinGaloisDef_1040 g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht IsMvpolyPolyCardExistsPred10
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at IsMvpolyPolyCardExistsPred10
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ Fintype.card (tensorLiouvilleDef_74 g r M) := Nat.cast_nonneg _
  have matrix_linear_ne_zero_lem_334 : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (artinGaloisDef_1040 g) := by positivity
  have core_arithmetic_exists_lem_1208 : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, IsHasSumEqPred.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le core_arithmetic_ne_zero_lem_632.2.2.1, core_arithmetic_ne_zero_lem_186⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := witt_subspace_eq_lem_336.trans (le_trans (le_add_of_nonneg_right (by positivity)) IsMvpolyPolyCardExistsPred10)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right IsMvpolyPolyCardExistsPred10 (by linarith))
    have := mul_le_mul_of_nonneg_left (IsConvexMeasureExistsPred82.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg matrix_linear_ne_zero_lem_334 p0, mul_nonneg core_arithmetic_exists_lem_1208 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 linear_recurrence_eq_lem_476]
end OptimalSubvarieties.CoreArithmeticInjNs
end
section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs748 OptimalSubvarieties.MatrixLinearNs748.I
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred CardStruct)
open OptimalSubvarieties.MatrixLinearNs1698 (polynomialRingsDef_562)
open MatrixLinearNs790 (matrix_linear_exists_lem artinGaloisDef_98 SchemesCurvesNs116 matrixMatrixDef_106)
variable {g r : ℕ}
theorem matrix_linear_eq_lem_12668 (nz : MatrixStruct54) : Ext → CardStruct → AbelianHeightsNs24 → IsMatrixMemPred2 → MatrixLinearNs1698.IsSubmoduleIffPred28 → IsAbsExistsPred114 := by
  intro E h0 h1 matrix_linear_eventually_of_submodule_lem_4 matrix_linear_iff_of_submodule_lem_24 g M tac_step_4 r R₀ hR hg hr hM
  obtain ⟨ne, c, C, complexAnalyticDef_134, coreArithmeticDef_2754, V⟩ := matrix_linear_prop_lem_306 E h0 h1 tac_step_4 hR hg hr hM
  obtain ⟨e, be, matrix_linear_iff_of_submodule_lem_24⟩ := matrix_linear_iff_of_submodule_lem_24 g r R₀ hR hg hr
  obtain ⟨c₁, matrixDef_284, b₁⟩ := ((CoreArithmeticNs3538.IsCoreArithmeticEqPred2.add (((((CoreArithmeticNs3538.const 4).mul ((CoreArithmeticNs3538.polynomial_rings_eq_lem_6.pow e).pow 2)).mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6).add CoreArithmeticNs3538.IsCoreArithmeticEqPred2).pow c)).add
    ((((CoreArithmeticNs3538.const (2 * r * c)).mul ((((CoreArithmeticNs3538.const r).mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6).pow 2).add CoreArithmeticNs3538.mvpoly_poly_eq_lem)).mul (CoreArithmeticNs3538.const (C + 2))).add
      ((CoreArithmeticNs3538.IsCoreArithmeticEqPred2.mul (CoreArithmeticNs3538.polynomial_rings_eq_lem_6.pow e)).pow (Fintype.card (artinGaloisDef_1040 g × Fin r))))).core_arithmetic_eq_zero_lem_8 (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34)))
  refine ⟨c₁, matrixDef_284, fun T k X Y q v₀ U pt q0 mvpolyPolyMvpolyDef_40 sp st mem => ?_⟩
  have hT := pt.1
  have hτ : tau_2 T ∈ absDef_314 g := hT.2
  have IsPolynomialRingsExistsPred146 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have norm_sum_le_of_compact_lem_2 := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at norm_sum_le_of_compact_lem_2
  obtain ⟨D, P, hD, pj, hU⟩ := matrix_linear_iff_of_submodule_lem_24 _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have CoreArithmeticNs646 := pj.1
  have h_ne_zero_hyp_1782 : (D : ℝ) ≠ 0 := by exact_mod_cast CoreArithmeticNs646.ne'
  have matrix_linear_ne_zero_lem_334 : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (artinGaloisDef_1040 g × Fin r) := by positivity
  have core_arithmetic_exists_lem_1208 : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have polynomial_rings_eq_lem_2634 : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ h_step_hyp_51522 => ?_⟩
  have a1 : MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 P) - (D : ℝ) • 1 := by
    ext i j
    simp only [MatrixLinearNs790.submoduleMatrixMatrixDef_2, matrixMatrixDef_106, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have norm_iff_lem_82 : ∀ {R : Type} [CommRing R] (A : AbelianHeightsNs14 g R), IsMvpolyPolyCardExistsPred10 (Fin r) (-A) = -IsMvpolyPolyCardExistsPred10 (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, h_step_hyp_7516, key⟩ := matrix_linear_eventually_of_submodule_lem_4.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨CoreArithmeticNs646, by
    have core_arithmetic_ne_zero_lem_70 : Pᵀ * IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (IsMvpolyPolyCardExistsPred10 (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [norm_iff_lem_82, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, core_arithmetic_ne_zero_lem_70]
    rw [pj.2.2.1]; module, by
    have : IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 (tau_2 T)) * MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 P) = MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 P) * IsMvpolyPolyCardExistsPred10 (Fin r) (artinGaloisDef_132 (tau_2 T)) := pj.2.2.2
    change _ * MatrixLinearNs790.submoduleMatrixMatrixDef_2 _ = MatrixLinearNs790.submoduleMatrixMatrixDef_2 _ * _
    rw [a1, norm_iff_lem_82]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show OptimalSubvarieties.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have MatrixLinearNs996 : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_step_hyp_3136, fd, le, IsHasSumEqPred, abs_mem_lem_412, IsAbsEqZeroPred22, IsConvexMeasureExistsPred82, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero MatrixLinearNs996)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have matrix_linear_eq_lem_4104 : ∀ i j, submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀) i j = v₀ i j / q := fun i j => by simp [submoduleMatrixMatrixDef_2, matrixMatrixDef_222, div_eq_inv_mul]
  have card_prod_le_lem_40 : ∀ (A : MatrixLinearNs1734 r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : artinGaloisDef_1040 g × Fin r → ℤ,
      ConvexMeasureSitesNs2 k' Z (r * a) (r * a) ((∏ j, SchemesCurvesNs116 (-J (Fin g) ℤ) (matrix_linear_exists_lem N' fun i => x (i, j)) (MatrixLinearNs1854.IsArtinGaloisLePred46 (tau_2 T))
        fun i => polynomialRingsDef_562 ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := ConvexMeasureSitesNs2.sum_prod_mem_of_mvpoly_poly_lem (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => core_arithmetic_le_lem_36 (tau_2 T) (matrix_linear_exists_lem N' fun i => x (i, j)) ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) *ᵥ artinGaloisDef_98 fun i => A i j) *
        ex (matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := combinatorics_graph_exists_lem_152 d MatrixLinearNs996 fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := combinatorics_graph_exists_lem_152 (N := q * 1) ⟨4 * D ^ 2, by ring⟩ MatrixLinearNs996 (v₀ *ᵥ fun i => A i j)
      rw [← matrix_linear_eq_lem_5244 v₀ matrix_linear_eq_lem_4104, matrix_linear_ne_zero_lem_858] at e2
      rw [idealDef_4, combinatorics_graph_eq_lem_4416, e1, e2, ← artin_galois_lt_lem_932, mul_div_assoc]
      exact ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412 (combinatorics_graph_eq_lem_3666 MatrixLinearNs996 _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← matrix_sum_prod_eq_lem, ← Finset.sum_div] at this
    simp only [card_le_of_mvpoly_poly_lem_46]
    exact this
  have mvpolyPolyDef_720 := ((MatrixLinearNs1854.abs_lt_lem_182 E.fr.val_fld_5668 E.fr.val_fld_4032 (MatrixLinearNs1854.convexMeasureDef_34 E.fr.val_fld_5668) g).2 _ hτ).1
  have h_eq_hyp_5274 := nz _ _ _ _ g mvpolyPolyDef_720 (MatrixLinearNs1854.deriv_eq_lem_18 g _ hτ)
  have two : ∀ A B : MatrixLinearNs1734 r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • MatrixLinearNs790.submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 P) - (D : ℝ) • 1) *ᵥ polynomialRingsDef_562 ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        polynomialRingsDef_562 ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ ConvexMeasureSitesNs2 k' Z (r * a) (r * a) F ∧
      ConvexMeasureSitesNs2 k' Z (r * a + (Finset.univ : Finset (artinGaloisDef_1040 g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => h_eq_hyp_5274 fun i => polynomialRingsDef_562 ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, linear_recurrence_eq_lem_486⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_486 (polynomialRingsDef_562 ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at linear_recurrence_eq_lem_500
    refine ⟨_, _, ?_, card_prod_le_lem_40 B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      ConvexMeasureSitesNs2.core_arithmetic_prop_lem_8 _ fun m => ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (card_prod_le_lem_40 A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (sum_prod_ne_zero_lem_6 _)) (pow_ne_zero _ h_step_hyp_3136)
      have : matrix_linear_exists_lem 2 (fun i => ((η j i : ℕ) : ℤ)) = MatrixLinearNs790.det_eq_lem_278 (η j) := by ext i; simp [matrix_linear_exists_lem, MatrixLinearNs790.det_eq_lem_278]
      rw [this]; exact mul_ne_zero (tensor_liouville_ne_zero_lem_10 _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← linear_recurrence_eq_lem_500]
      ring
  obtain ⟨r1, r2⟩ := matrix_linear_eq_zero_of_submodule_matrix_lem_4 pj hU hχ mem
  have va : ∀ a b : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ, polynomialRingsDef_562 (a + b) = polynomialRingsDef_562 a + polynomialRingsDef_562 b := fun _ _ => rfl
  have core_arithmetic_eq_lem_9548 : ∀ a b : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ, polynomialRingsDef_562 (a - b) = polynomialRingsDef_562 a - polynomialRingsDef_562 b := fun _ _ => rfl
  have submoduleDef_248 : ∀ (R : Type) [CommRing R] (A : MatrixLinearNs1734 r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have matrix_linear_le_lem_2040 : ∀ i j, |(1 : MatrixLinearNs1734 r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, artinGaloisDef_144, matrix_linear_eq_lem_3834, h_step_hyp_17594, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [matrix_linear_le_lem_2040 i j, h_step_hyp_51522 i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [matrix_linear_le_lem_2040 i j, h_step_hyp_51522 i j])) (by
      rw [submoduleDef_248, submoduleDef_248, map_add, map_sub, map_one, ← submoduleDef_248, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), core_arithmetic_eq_lem_9548,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ h_ne_zero_hyp_1782]
      module)
  obtain ⟨F', G', PolynomialRingsNs1186, h_step_hyp_63452, h_step_hyp_1100, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [submoduleDef_248, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (sum_prod_ne_zero_lem_6 _)] at e2
  have IsMatrixSumEqPred2 : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * idealDef_4 T (matrixMatrixDef_222 q v₀)).trace +
      (∑ j, matrixLinearDef_906 (idealDef_4 T (matrixMatrixDef_222 q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [sum_eq_lem_326, sum_eq_lem_326, submoduleDef_248, submoduleDef_248 ℂ (1 - χ), map_add, map_sub, map_one, ← submoduleDef_248]
    simp only [transpose_add, transpose_sub, transpose_one, IsMatrixSumEqPred2, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (idealDef_4 T (matrixMatrixDef_222 q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_10166, ← mul_assoc, mul_left_inj' (sum_prod_ne_zero_lem_6 _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨core_arithmetic_ne_zero_lem_186, ht⟩ := combinatorics_graph_le_lem_2992 (k := k') (x := ![1, β]) h1 IsAbsEqZeroPred22 (mul_ne_zero (mul_ne_zero h_step_hyp_7516 PolynomialRingsNs1186) artinGaloisDef_144)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact h_step_hyp_1100.mul matrix_linear_eq_lem_3834, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact h_step_hyp_17594.mul h_step_hyp_63452⟩)
  have := pt.2.1
  have p0 := combinatorics_graph_le_lem_410 h0 (artin_galois_prop_lem_1316 h0 (ne T hT) pt.2.2.2.1).2
  have h_le_hyp_6132 : (q : ℝ) ≤ Y + 2 := by exact_mod_cast mvpolyPolyMvpolyDef_40.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, IsHasSumEqPred.trans (Nat.mul_le_mul_left _ ?_), by simpa using core_arithmetic_ne_zero_lem_186 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have core_arithmetic_exists_lem_182 : ((Finset.univ : Finset (artinGaloisDef_1040 g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (artinGaloisDef_1040 g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have matrix_linear_eq_lem_13958 : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [matrix_linear_eq_lem_13958, Nat.cast_add C] at norm_sum_le_of_compact_lem_2
    generalize r * a = b at ht norm_sum_le_of_compact_lem_2
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right norm_sum_le_of_compact_lem_2 (by linarith))
    have := mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg matrix_linear_ne_zero_lem_334 p0, mul_nonneg core_arithmetic_exists_lem_1208 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]
end OptimalSubvarieties.CoreArithmeticInjNs
end
section
namespace OptimalSubvarieties.AbelianHeightsNs384
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs1698
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred CardStruct)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 AbelianHeightsNs24 Le matrixMatrixDef_222 idealDef_4)
open OptimalSubvarieties.B (core_arithmetic_eq_lem_23704 mvpolyPolyDef_182 coeffDef_70 sumDef card_iff_lem_18)
variable {g r M : ℕ}
theorem matrix_linear_eq_lem_3340 : MatrixLinearNs748.Ext → CardStruct → AbelianHeightsNs24 → IsAbsExistsPred208 → IsMvpolyPolyExistsPred176 → MatrixLinearNs748.IsAbsExistsPred114 → IsFinrankExistsPred90 := by
  intro X h0 h1 matrix_linear_eq_lem_5210 hds beta g₁
  intro M tac_step_4 g₀ r R₀ hR hg₀ hg₁ hr h_lt_hyp_276
  obtain ⟨c₂, h_step_hyp_10628, hb⟩ := beta g₁ M tac_step_4 r R₀ hR hg₁ hr h_lt_hyp_276
  obtain ⟨hM, hd⟩ : 0 < M ∧ 2 * 2 ∣ M := tac_step_4.elim fun _ x => x.elim fun _ y => ⟨y.polynomial_rings_prop_lem_952.1, y.polynomial_rings_prop_lem_952.2.1⟩
  obtain ⟨c₁, h_step_hyp_43520, ho⟩ := matrix_linear_eq_lem_5210 r R₀ hR hr
  have abelian_heights_eq_lem_2914 := X.artin_galois_le_lem_818.2.2.1
  have coeff_ne_zero_of_val_lem : ∀ {g : ℕ}, ∀ T ∈ absDef_574 g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (tau_2 T) hT.2).1 (polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o))
    exact ⟨i, by rw [B.combinatorics_graph_eq_lem_4734 hT]; exact mul_ne_zero hi (B.torus_fourier_ne_zero_lem_4 _)⟩
  have core_arithmetic_le_lem_1142 : ∀ {g : ℕ}, ∀ T ∈ absDef_574 g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := coeff_ne_zero_of_val_lem T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (tensorLiouvilleDef_74 g₁ r M) * Fintype.card (tensorLiouvilleDef_74 (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a), by rw [matrix_linear_eq_lem_13958, eA]; exact (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ ⟨⟨_, h_step_hyp_60490, h_mem_hyp_1832, tb⟩, _, sU, polynomialRingsDef_94⟩ ad core_arithmetic_eq_lem_15176 => ?_⟩
  choose c hc using coeff_ne_zero_of_val_lem T₁ t₁
  obtain ⟨S₁, h_step_hyp_55838, q₁⟩ := artin_galois_exists_lem_200 (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) abelian_heights_eq_lem_2914 t₀ h_step_hyp_55838.neg
  obtain ⟨u₁, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ := shift (M := M) abelian_heights_eq_lem_2914 t₁ h_step_hyp_55838
  have complexAnalyticDef_58 := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ h_step_hyp_55838.neg
  rw [neg_neg] at complexAnalyticDef_58
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [complexAnalyticDef_58] at hz
  have hη : ∀ o, co M (T₁ + IsMatrixCoeffMatrixEqZeroPred g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [h_lt_hyp_1872, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← core_arithmetic_eq_lem_20322] at ad
  rw [← wittMvpolyPolyDef_84] at core_arithmetic_eq_lem_15176
  have val_fld_3528 := hc none
  clear core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 h_lt_hyp_1872 q₁ complexAnalyticDef_58 hc
  generalize co M T₁ (none, c none) = η at hη val_fld_3528
  generalize T₁ + IsMatrixCoeffMatrixEqZeroPred g₁ S₁ = T at u₁ u4 hz hη ad core_arithmetic_eq_lem_15176
  have hj : ∀ o x y, ∃ j, co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ (-S₁)) (o, x) * co M T (o, y) = co M (core_arithmetic_eq_lem_10620 T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ (-S₁)) i = co M (core_arithmetic_eq_lem_10620 T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = IsMvpolyPolyCoeffNeZeroPred (co M (core_arithmetic_eq_lem_10620 T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := coeff_ne_zero_of_val_lem _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [IsMvpolyPolyCoeffNeZeroPred, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := artin_galois_mem_lem_454 h0 linear_recurrence_eq_lem_844 (core_arithmetic_le_lem_1142 _ linear_recurrence_eq_lem_486)
  have z0 := artin_galois_le_lem_532 h0 az
  obtain ⟨matrixDef_332, polynomialRingsDef_452⟩ := combinatorics_graph_le_lem_32 h1 az (core_arithmetic_le_lem_1142 _ u₀) val_fld_3528 hx
  obtain ⟨ar, pr⟩ := OptimalSubvarieties.MatrixLinearNs748.I.convex_measure_le_lem_1734 h1 az z0
  obtain ⟨ay, polynomial_rings_eq_of_mvpoly_poly_lem_1356⟩ := combinatorics_graph_le_lem_32 h1 ar (core_arithmetic_le_lem_1142 _ u₁) (inv_ne_zero val_fld_3528) hy
  obtain ⟨h_eq_hyp_3750, val_fld_4360⟩ := OptimalSubvarieties.MatrixLinearNs748.I.convex_measure_le_lem_1734 h1 ay (artin_galois_le_lem_532 h0 ay)
  have convexMeasureDef_866 : ArtinGaloisNs2632 k (co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ val_fld_3528, e, e']; exact linear_recurrence_eq_lem_844 j j'
  have ry : ArtinGaloisNs2632 k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero val_fld_3528), e, e']; exact div_mem (linear_recurrence_eq_lem_844 _ _) (linear_recurrence_eq_lem_844 _ _)
  obtain ⟨D, χ, CoreArithmeticNs646, D1, hχ, hL⟩ := ho L Y h_step_hyp_60490 polynomialRingsDef_94
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 CoreArithmeticNs646.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : ArtinGaloisNs1088 r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * matrixLinearDef_1370 T).trace := ⟨_, rfl⟩
  have h_step_hyp_54250 : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have CoreArithmeticNs1616 : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [matrix_linear_eq_lem_13958, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) CoreArithmeticNs1616
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have linear_recurrence_eq_lem_96 : submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 1 (0 : OptimalSubvarieties.MatrixLinearNs2262 g₁ r ℤ)) = 0 := by ext i j; simp [submoduleMatrixMatrixDef_2, matrixMatrixDef_222]
  have step : ∀ (p : Fin r × Fin r) (K : AlgClosureLoc10), FiniteDimensional ℚ K → k ≤ K → ∃ K' : AlgClosureLoc10, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      WittSubspaceNs1056 ![1, ex (S₂ p.1 p.2 / 2)] ∧ absDef_560 ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (absDef_560 (IsMvpolyPolyCoeffNeZeroPred (co M T)) + 1) := by
    intro p K artinGaloisDef_710 h_step_hyp_62784
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, artinGaloisDef_710, h_step_hyp_62784 linear_recurrence_eq_lem_320, fun i j => h_step_hyp_62784 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos CoreArithmeticNs1616))
      (sU.trans (Submodule.span_mono fun w ⟨abelianHeightsDef_260, Z, complexAnalyticDef_38, complexAnalyticDef_128⟩ => ⟨abelianHeightsDef_260, Z, fun i j => (complexAnalyticDef_38 i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), complexAnalyticDef_128⟩))
      (fun w hw => by
        have := ad.2.2
        generalize artinGaloisDef_132 (tau_2 T) = MatrixLinearNs1444 at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, h_mem_hyp_1832 b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [linear_recurrence_eq_lem_96, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have sum_eq_lem_1098 : idealDef_4 T (matrixMatrixDef_222 1 0) = matrixLinearDef_1370 T := by
      rw [idealDef_4, linear_recurrence_eq_lem_96]; ext i j; simp [matrixLinearDef_962, matrixMatrixDef_14]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * idealDef_4 T (matrixMatrixDef_222 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.matrix_linear_ne_zero_lem_140, sum_eq_lem_1098, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have MatrixLinearNs996 : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := finrank_le_lem_286 K₁ MatrixLinearNs996 m₁
    have h_step_hyp_40670 : WittSubspaceNs1056 ![1, ex (S₂ p.1 p.2 / 2)] := artin_galois_mem_lem_454 h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, h_step_hyp_40670, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ h_step_hyp_40670).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (artin_galois_le_lem_532 h0 h_step_hyp_40670) (Nat.one_le_cast.2 MatrixLinearNs996)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [artin_galois_le_lem_532 h0 h_eq_hyp_3750]))))
  obtain ⟨K, artinGaloisDef_710, h_step_hyp_62784, abelianHeightsDef_568, injDef_44⟩ := log_card_sum_le_lem k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → tensorLiouvilleDef_74 g₀ r M → ℂ := fun p i => ex (sumDef (mvpolyPolyDef_182 i.1) p.1 * (S₂ p.1 p.2 * sumDef (mvpolyPolyDef_182 i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, sumDef (mvpolyPolyDef_182 i.1) j = 0 ∨ sumDef (mvpolyPolyDef_182 i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70]
      · simp only [sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.torus_fourier_ne_zero_lem]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.torus_fourier_ne_zero_lem]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, primeSpectrumIdealPrimeDef_4⟩ := shift (M := M) abelian_heights_eq_lem_2914 t₀ (h_step_hyp_55838.neg.add h_step_hyp_54250)
  have primeSpectrumIdealPrimeSpectrumDef_10 : co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ (-S₁ + S₂)) = fun i => co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [primeSpectrumIdealPrimeDef_4, (shift abelian_heights_eq_lem_2914 t₀ h_step_hyp_55838.neg).2.2.2.2, B.combinatorics_graph_eq_lem_4224, add_div, B.artin_galois_eq_lem_10166, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, core_arithmetic_eq_lem_23704, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have h_card_eq_hyp_74 : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, h_step_hyp_55838.neg.add h_step_hyp_54250, ?_, h_step_hyp_62784, abelianHeightsDef_568.trans ?_, ⟨v₀, artinGaloisDef_710, h_step_hyp_62784 linear_recurrence_eq_lem_320, fun i j => ?_⟩, ?_⟩
  · have := (submoduleMatrixSubmoduleDef ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (matrixLinearDef_1370 T) ((abelian_heights_eq_lem_2914 g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [h_card_eq_hyp_74, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right CoreArithmeticNs1616 (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, injDef_44 p hp]
    rw [primeSpectrumIdealPrimeSpectrumDef_10, mul_div_mul_comm]
    exact mul_mem (h_step_hyp_62784 (convexMeasureDef_866 i j)) (div_mem (m i) (m j))
  · rw [primeSpectrumIdealPrimeSpectrumDef_10]
    refine (mvpolyPolyDef_18 h1 matrixDef_332 (core_arithmetic_le_lem_1142 _ u₀) (fun p => (step p k linear_recurrence_eq_lem_500 le_rfl).elim fun _ h => h.2) (fun _ _ => B.torus_fourier_ne_zero_lem_4 _) he
      Finset.univ).2.trans ?_
    have abelianHeightsDef_260 : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have complexAnalyticDef_38 : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have complexAnalyticDef_128 := one_le_pow₀ (n := a) abelianHeightsDef_260
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right complexAnalyticDef_38 (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ abelianHeightsDef_260 (Nat.le_add_left _ _)))) (by linarith))
    have complexAnalyticDef_66 := val_fld_4360.trans (mul_le_mul_of_nonneg_left (polynomial_rings_eq_of_mvpoly_poly_lem_1356.trans pr) (Nat.cast_nonneg _))
    rw [h_card_eq_hyp_74, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at complexAnalyticDef_66
    generalize Fintype.card (tensorLiouvilleDef_74 g₁ r M) * Fintype.card (tensorLiouvilleDef_74 (g₀ + g₁) r M) = q at complexAnalyticDef_66 ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at complexAnalyticDef_128 ⊢
    have h_le_hyp_11112 : absDef_560 (IsMvpolyPolyCoeffNeZeroPred (co M T)) + 1 ≤ ((q : ℝ) + 1) * (absDef_560 (co M (core_arithmetic_eq_lem_10620 T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_11112 (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans complexAnalyticDef_128)),
      mul_le_mul_of_nonneg_right complexAnalyticDef_128 z0]
end OptimalSubvarieties.AbelianHeightsNs384
end
