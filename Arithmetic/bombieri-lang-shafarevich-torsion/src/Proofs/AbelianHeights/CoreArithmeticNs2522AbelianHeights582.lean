import Proofs.MatrixLinear.CoreArithmeticNs2522Add
import Proofs.MatrixLinear.CoreArithmeticNs2522CoreArithmeticExists
import Proofs.PolynomialRings.CoreArithmeticNs2522MvpolyPolyEqPart4
import Proofs.AbelianHeights.CoreArithmeticNs2522SumProdEq
import Proofs.SchemesCurves.CoreArithmeticNs2522Tor
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart4
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisEq

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CoreArithmeticNs1168.K Height Module

def abelianHeightsDef_582 (b k : ℕ) : ℕ := 16 * k * wittSubspaceDef_174 b (16 * k) * k

def IsAbelianHeightsNeZeroPred42 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ wittSubspaceDef_174 b (16 * k)) ^ 2 *
    (abelianHeightsDef_662 B (wittSubspaceDef_174 b (16 * k) * abelianHeightsDef_662 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + wittSubspaceDef_174 b (16 * k) + abelianHeightsDef_662 B B * n + n

theorem abelian_heights_le_lem_1034 {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) : wittSubspaceDef_174 g N ≤ wittSubspaceDef_174 b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : AlgClosureLoc10} [NumberField K]

theorem abelian_heights_mem_lem_104 (e : AlgebraicNumbers →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K AlgebraicNumbers)).range := by
  obtain ⟨w, rfl⟩ := matrix_linear_exists_lem_1038 e hz
  refine ⟨⟨w, SchemesCurvesNs36.artin_galois_mem_lem_1382 fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := SchemesCurvesNs286.T.prime_spectrum_ideal_prop_lem e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem abelian_heights_prop_of_log_height_finrank_lem_4 (i : K →+* ℂ) {H : ℕ} (hK : finrank ℚ K ≤ H) {x : K} (hx : logHeight₁ x ≤ H) :
    IsLogHeightExistsPred10 (3 ^ H) (IsWittSubspaceLePred60 ((3 ^ H * 3 ^ H) ^ 3 ^ H * 2 ^ 3 ^ H * (3 ^ H) ^ 3 ^ H) (3 ^ H + 1)) x := by
  have h3 : H ≤ 3 ^ H := (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨l, hl, l₀, e⟩ := witt_subspace_exists_of_finrank_lem_2 i (x := x) (hK.trans h3) (by
    rw [mulHeight₁_eq_mulHeight]
    exact log_height_finrank_ne_zero_lem_10 (logHeight₁_eq_logHeight x ▸ hx))
  refine ⟨hx.trans (Nat.cast_le.2 h3), l, hl, l₀, i.injective (((map_zero i).trans e.symm).trans ?_).symm⟩
  clear hl l₀ e
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem SchemesCurvesNs684.AbelianHeightsNs8.log_height_le_of_finrank_lem_10 (frames : IsSchemesCurvesExistsPred94) (linear : SchemesCurvesNs18) {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ}
    {g k b n B : ℕ} {F : SchemesCurvesNs684 A e g} {X : CombinatoricsGraphNs30 g k _ _} (cover : F.AbelianHeightsNs8 X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.CombinatoricsGraphNs2 (abelianHeightsDef_582 g k) B ω)
    (low : ∀ b, X.MatrixLinearNs2268 (abelianHeightsDef_582 g k) B (c • X.matrix_linear_prop_lem_16 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (abelianHeightsDef_582 g k • x) = 0 → σ (c * X.matrix_linear_prop_lem_16 b x) = c * X.matrix_linear_prop_lem_16 b x) :
    SchemesCurvesNs802 (IsAbelianHeightsNeZeroPred42 b n k B) (logHeight₁ · ≤ IsAbelianHeightsNeZeroPred42 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : abelianHeightsDef_582 g k ≠ 0 := by
    unfold abelianHeightsDef_582 wittSubspaceDef_174
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := CombinatoricsGraphNs30.matrix_linear_prop_lem_998 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.matrix_linear_exists_lem_94
  obtain ⟨A', ch, iso, origin, points⟩ := abelian_heights_exists_lem_34 frames linear cover s model fun i => (hψ i).core_arithmetic_prop_lem_1492
  have zero : X.map (abelianHeightsDef_582 g k • 0) = 0 := by simp
  choose o ho using fun i => abelian_heights_mem_lem_104 (K := K) e ((hψ i).low 0 zero).polynomial_rings_eq_lem_8 fun σ => by
    simpa using s.matrix_linear_eq_lem_2868 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := abelian_heights_le_lem_1034 (N := 16 * k) (by omega) hg
  have value (v : (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → K) (y : Fin m → AlgebraicNumbers) :
      e (∑ μ, (v μ : AlgebraicNumbers) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K AlgebraicNumbers) (v μ) * ∏ j, (e ∘ y) (μ j) := by simp
  refine SchemesCurvesNs802.schemes_curves_prop_lem_350 ⟨m, by unfold IsAbelianHeightsNeZeroPred42; omega, wittSubspaceDef_174 g (16 * k),
    by unfold IsAbelianHeightsNeZeroPred42; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K AlgebraicNumbers) (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ IsAbelianHeightsNeZeroPred42 b n k B}, origin _ (funext ho), fun i => ?_, fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off => ?_⟩)⟩ iso
  · refine (ArtinGaloisNs2078.log_height_finrank_le_lem_36 (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (abelianHeightsDef_662 B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, IsAbelianHeightsNeZeroPred42]
    omega
  · rintro ⟨z, a, hz⟩ v core_arithmetic_eq_lem_15176
    obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, core_arithmetic_eq_lem_15176.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.sum_exists_lem_64 s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, core_arithmetic_eq_lem_15176⟩ := s.sum_prod_eq_zero_of_mvpoly_poly_lem M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgebraicNumbers))
      (fun _ => abelian_heights_mem_lem_104 e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ => (core_arithmetic_eq_lem_15176 μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, IsAbelianHeightsNeZeroPred42, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold abelianHeightsDef_662
      gcongr

attribute [local irreducible] Computable in
theorem computable_eq_lem_616 {b k B : ℕ → ℕ} (hb : Computable b) (hk : Computable k) (hB : Computable B) :
    Computable fun n => IsAbelianHeightsNeZeroPred42 (b n) n (k n) (B n) := by
  obtain ⟨r, hr, e⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ n, r n = wittSubspaceDef_174 (b n) (16 * k n) :=
    ⟨_, by unfold wittSubspaceDef_174; fun_prop, fun _ => rfl⟩
  obtain ⟨t, ht, e'⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ n, t n = abelianHeightsDef_662 (B n) (B n) :=
    ⟨_, by unfold abelianHeightsDef_662; fun_prop, fun _ => rfl⟩
  simp only [IsAbelianHeightsNeZeroPred42, ← e, ← e']
  unfold abelianHeightsDef_662
  fun_prop

attribute [local irreducible] Computable in
theorem abelian_heights_prop_of_computable_lem_2 {β : ℕ → ℕ} (hβ : Computable β) (frames : IsSchemesCurvesExistsPred94) (linear : SchemesCurvesNs18)
    (covers : CoreArithmeticNs150 β) (abelian_heights_eq_zero_lem_152 : IsComputableExistsPred204 β) : IsDiscrFinrankComputableExistsPred16 β := by
  obtain ⟨k, hk, covers⟩ := covers
  obtain ⟨B, hB, abelian_heights_eq_zero_lem_152⟩ := abelian_heights_eq_zero_lem_152
  have h₁ : Computable fun n => abelianHeightsDef_582 (β n) (k n).factorial := by
    unfold abelianHeightsDef_582 wittSubspaceDef_174
    fun_prop
  have h₂ : Computable fun n => B n (abelianHeightsDef_582 (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨H, hH, eq⟩ : ∃ H : ℕ → ℕ, Computable H ∧
      ∀ n, H n = IsAbelianHeightsNeZeroPred42 (β n) n (k n).factorial (B n (abelianHeightsDef_582 (β n) (k n).factorial)) :=
    ⟨_, computable_eq_lem_616 hβ (by fun_prop) h₂, fun _ => rfl⟩
  have h₃ : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, h₃, computable_eq_lem_1242.comp h₃, fun n K _ A d₁ d₂ hK good => ?_⟩
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := abelian_heights_eq_zero_lem_152 n (abelianHeightsDef_582 (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (abelianHeightsDef_582 (dim A) (k n).factorial) X (by unfold abelianHeightsDef_582 wittSubspaceDef_174; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (abelian_heights_le_lem_1034 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  have h3 : H n ≤ 3 ^ H n := (Nat.lt_pow_self (by norm_num)).le
  have IsCoreArithmeticMemPred22 {x : K} := abelian_heights_prop_of_log_height_finrank_lem_4 (H := H n) (x := x) (e.comp (algebraMap K AlgebraicNumbers))
    (hK.1.trans (eq n ▸ Nat.le_add_left _ _))
  obtain ⟨m, hm, d, hd, ch, o, S, s₁, s₂, s₃, s₄⟩ := eq n ▸ cover.log_height_le_of_finrank_lem_10 frames linear d₂ hK.1 c₀ h low
  exact ⟨m, hm.trans h3, d, hd.trans h3, ch, o, S, s₁, fun i => IsCoreArithmeticMemPred22 (s₂ i), fun Q hQ μ => IsCoreArithmeticMemPred22 (s₃ Q hQ μ), s₄⟩

end CoreArithmeticNs2522
