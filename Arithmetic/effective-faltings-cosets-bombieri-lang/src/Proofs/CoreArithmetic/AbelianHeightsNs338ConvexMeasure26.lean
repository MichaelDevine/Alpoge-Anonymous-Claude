import Proofs.ArtinGalois.AbelianHeightsNs338ArtinGaloisNs3006
import Proofs.ArtinGalois.ArtinGaloisNs2628DiscrLeFinrankPart2
import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44Part2

section

open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M L : artinGaloisDef_1604} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesPointsNs K}
    {e : artinGaloisDef_782 →+* ℂ}
  {ε : ℚ → artinGaloisDef_782} {g l : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 (Fin g)}

theorem ArtinGaloisNs3006.convexMeasureDef_26 (z : ArtinGaloisNs3006 X π W φ l) (le : K ≤ L) (f : ∀ γ : primeDef_158 L,
    IsArtinGaloisPropPred144 ε π φ (core_arithmetic_prop_of_inj_lem le γ)) :
    ∃ Y : MatrixLinearStruct148 L e ε n, Y.Ω = W ∧ (∀ γ (a a' : WittSubspaceStruct296 n),
      (∀ i, core_arithmetic_prop_of_inj_lem le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, IsPrimeLtPred12 (fun (γ : primeDef_158 K) (P : SchemesCurvesStruct92 A) => γ • P) m →
        IsPrimeLtPred12 (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, finrankDef_12, law⟩ := z.artin_galois_exists_lem_450
  let w : primeDef_158 L →* AddMonoid.End (SchemesCurvesStruct92 A) :=
    (DistribMulAction.toAddMonoidEnd (primeDef_158 K) (SchemesCurvesStruct92 A)).comp (core_arithmetic_prop_of_inj_lem le)
  let ρ : ι → WittSubspaceStruct296 n →+ SchemesCurvesStruct92 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, MatrixLinearNs996, hN⟩ := complex_analytic_ne_zero_lem_14 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N MatrixLinearNs996
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ submoduleMatrixPrimeDef n := z.low
  have up : ∀ a ∈ submoduleMatrixPrimeDef n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := schemes_curves_eq_lem_2436 w ρ (submoduleMatrixPrimeDef n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, val_iff_lem_160⟩ := coprime_exists_lem_8 (r := 2) l z.iso.ne
  have fx : ∀ γ : primeDef_158 L, (∀ (j : ℕ) (P : SchemesCurvesStruct92 A), 2 ^ j • P = 0 →
    core_arithmetic_prop_of_inj_lem le γ • P = P) →
      ∀ j, IsArtinGaloisPropPred146 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (schemes_curves_eq_zero_of_coprime_lem (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := val_iff_lem_160
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have IsIntegralExistsPred : CoreArithmeticStruct440 ε θ Φ := by
    refine combinatorics_graph_prop_lem_1292 finrankDef_12 ⟨fun γ N MatrixLinearNs996 => ?_, fun N MatrixLinearNs996 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N MatrixLinearNs996
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : CoreArithmeticStruct10 n N × ι =>
        schemes_curves_mem_lem_392 (ρ x.2 (wittSubspaceDef_624 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := complex_analytic_mem_lem_92 MatrixLinearNs996 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (core_arithmetic_prop_of_inj_lem le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.abs_lt_lem_418.schemes_curves_eq_zero_lem_86.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, IsIntegralExistsPred, finrankDef_12⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n) = x • (p ^ s • a : WittSubspaceStruct296 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (core_arithmetic_prop_of_inj_lem le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.ArtinGaloisNs2628

open Matrix Module NumberField

theorem core_arithmetic_prop_of_finrank_matrix_lem_2 {K M : artinGaloisDef_1604} [NumberField K] [NumberField M]
    {A : SchemesCurvesStruct128 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : schemesCurvesDef_674 A ≤ n) (hR : R ≠ 0) (h_le_hyp_3060 : R ≤ n) (h_dvd_hyp_90 : 8 ∣ R)
    {S : Finset (primeSpectrumDef_50 K)} (good : ∀ w ∉ S, IsSchemesCurvesPropPred20 A w) {e ε} {X : MatrixLinearStruct148 M e ε
      (Fin (schemesCurvesDef_674 A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : AbelianHeightsNs338.ArtinGaloisNs3006 (A := AbelianHeightsNs338.matrixDef_248 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : primeDef_158 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : SchemesCurvesStruct92 (AbelianHeightsNs338.matrixDef_248 A), (8 * m) • P = 0 → γ • P = P) →
        AbelianHeightsNs338.IsArtinGaloisPropPred144 ε π φ γ) :
    ∃ (L : artinGaloisDef_1604) (_ : NumberField L) (y : CoreArithmeticNs2522.WittSubspaceNs800 g R L), y.Ω = W ∧
      finrank ℚ L ≤ IsFinrankNeZeroPred n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ IsIdealMemPred10 w (IsFinrankNeZeroPred n).factorial → ∀ γ, IsSchemesCurvesExistsPred16 w γ → ∀ x ∈ L,
        γ.1 x = x := by
  have hε := X.finrankDef_12.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have matrix_linear_le_lem_796 : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, wittSubspaceDef_304, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, wittSubspaceDef_304, wittSubspaceDef_304, ← Complex.exp_nat_mul, Nat.cast_mul,
      Nat.cast_div_charZero h_dvd_hyp_90]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have h_le_hyp_12796 : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, logDef_28, h_step_hyp_52016⟩ := artin_galois_mem_of_finrank_lem (K := K) hN matrix_linear_le_lem_796
  have h_dvd_hyp_98 : 8 * m ≠ 0 := by omega
  have fin := schemes_curves_finite_lem_40 matrix_eq_lem_1900
    (AbelianHeightsNs338.matrixDef_248 A) h_dvd_hyp_98
  obtain ⟨K₂, _, le₂, logDef_44, h_step_hyp_42250⟩ := artin_galois_iff_of_finrank_ncard_lem
    ((DistribMulAction.toAddMonoidEnd (primeDef_158 K) (SchemesCurvesStruct92 (AbelianHeightsNs338.matrixDef_248 A))).comp
      (core_arithmetic_prop_of_inj_lem le₁)) fin
    ((matrix_eq_lem_1900 _ (AbelianHeightsNs338.matrixDef_248 A) _ h_dvd_hyp_98).2.le.trans
      ((Nat.pow_le_pow_right h_dvd_hyp_98.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((schemes_curves_mem_lem_170 fin).imp fun S k γ => k (core_arithmetic_prop_of_inj_lem le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := prime_eq_zero_lem_62 z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((h_step_hyp_42250 (core_arithmetic_prop_of_inj_lem le₂ γ)).1 γ.2)
  obtain ⟨L, _, h_step_hyp_32924, h_step_hyp_62380, h_le_hyp_4024⟩ :=
    artin_galois_iff_of_finrank_ncard_lem Y.Φ (ncard_abs_eq_zero_lem_22 hN).1
    (((ncard_abs_eq_zero_lem_22 hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left h_le_hyp_12796 _)) (Y.IsIntegralExistsPred.cont _ hN)
  have mem (b : CoreArithmeticStruct10 (Fin g) R) : Y.θ (wittSubspaceDef_624 b) ∈ L :=
    schemes_curves_mem_lem_100 fun γ =>
    artin_galois_eq_lem_6464 Y.IsIntegralExistsPred (g := core_arithmetic_prop_of_inj_lem h_step_hyp_32924 γ) hR ((h_le_hyp_4024 _).1 γ.2)
      (matrix_linear_mem_lem_1900 hR b)
  have deg : finrank ℚ L ≤ IsFinrankNeZeroPred n := (h_step_hyp_62380.trans (Nat.mul_le_mul_left _ (logDef_44.trans
    (Nat.mul_le_mul_left _ (logDef_28.trans (Nat.mul_le_mul hK h_le_hyp_12796)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ IsFinrankNeZeroPred n := Nat.le_add_left n _
  generalize IsFinrankNeZeroPred n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, h_step_hyp_32924 (le₂ hζ)⟩, (hε _).trans (by
      simp)⟩, Y.c, (combinatorics_graph_ne_zero_lem_124 Y.finrankDef_12 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans h_step_hyp_32924, fun w hw hf γ h => ?_⟩
  · rw [CoreArithmeticNs2522.matrixMatrixDef_44, show matrixDef_680 b = wittSubspaceDef_998 (wittSubspaceDef_624 b) by
      ext <;> simp [matrixDef_680, wittSubspaceDef_998, wittSubspaceDef_624], Y.finrankDef_12.mvpolyPolyDef_720]
    rfl
  obtain ⟨F, h⟩ := h
  let E : SchemesCurvesPointsNs4 w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have h_eq_hyp_6070 {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.artin_galois_iff_lem_444 _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have h_eq_hyp_7056 := h_eq_hyp_6070 hR h_le_hyp_3060
  have h_dvd_hyp_62 : ¬ E.p ∣ 2 * R ^ 2 := fun c => h_eq_hyp_7056 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) h_dvd_hyp_90)) hp.dvd_of_dvd_pow)
  have h_step_hyp_42908 {a : ℕ} (c : IsSubmodulePrimeLePred2 w a) : E.p ∣ a :=
    Int.natCast_dvd_natCast.1 ((E.artin_galois_iff_lem_444 _).1 c)
  have IsMatrixMatrixExistsPred12 (a : ℕ) (P : SchemesCurvesStruct92 (AbelianHeightsNs338.matrixDef_248 A)) (c : ¬ E.p ∣ a) :
    a • P = 0 → (⟨γ.1, γ.2⟩ : primeDef_158 K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt h_step_hyp_42908 c)
  have h₁ := h_step_hyp_52016 γ (artin_galois_eq_lem_566 E (mt h_step_hyp_42908 h_dvd_hyp_62) h matrix_linear_le_lem_796)
  have h₂ := (h_step_hyp_42250 ⟨γ.1, h₁⟩).2 fun P => IsMatrixMatrixExistsPred12 _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => h_eq_hyp_7056 (c.trans h_dvd_hyp_90)) (h_eq_hyp_6070 hm hmn)
  exact (h_le_hyp_4024 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp IsMatrixMatrixExistsPred12 _ h_dvd_hyp_62)

theorem core_arithmetic_prop_of_finrank_matrix_lem_4 {K M : artinGaloisDef_1604} [NumberField K] [NumberField M]
    {A : SchemesCurvesStruct128 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : schemesCurvesDef_674 A ≤ n) (hR : R ≠ 0) (h_le_hyp_3060 : R ≤ n) (h_dvd_hyp_90 : 8 ∣ R)
    {S : Finset (primeSpectrumDef_50 K)} (good : ∀ w ∉ S, IsSchemesCurvesPropPred20 A w) {e ε} {X : MatrixLinearStruct148 M e ε
      (Fin (schemesCurvesDef_674 A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : AbelianHeightsNs338.ArtinGaloisNs3006 (A := AbelianHeightsNs338.matrixDef_248 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : primeDef_158 K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : SchemesCurvesStruct92 (AbelianHeightsNs338.matrixDef_248 A), (8 * m) • P = 0 → γ • P = P) →
        AbelianHeightsNs338.IsArtinGaloisPropPred144 ε π φ γ) :
    ∃ (L : artinGaloisDef_1604) (_ : NumberField L) (y : CoreArithmeticNs2522.WittSubspaceNs800 g R L), y.Ω = W ∧
      finrank ℚ L ≤ IsFinrankNeZeroPred n ∧
      Real.log |(discr L : ℝ)| ≤ towerConst (IsFinrankNeZeroPred n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ :=
    core_arithmetic_prop_of_finrank_matrix_lem_2 hK hA hR h_le_hyp_3060 h_dvd_hyp_90 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, ideal_norm_ideal_le_of_finrank_lem_4 h₂ S h₃⟩

end ExplicitBounds.ArtinGaloisNs2628

end
