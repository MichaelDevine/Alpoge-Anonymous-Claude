module
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinear404
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart3
public import Proofs.AbelianHeights.ConvexMeasureNs62ZmodEq1028
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart12
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsExistsPart3
public import Proofs.ArtinGalois.ConvexMeasureNs62DetLeFinrank

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private def abelianHeightsDef_516 (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) : F →+* L :=
  ((s ^ n : L ≃ₐ[ℚ] L) : L →+* L).comp a

omit [NumberField F] in
private lemma abelian_heights_eq_lem_946 (s : L ≃ₐ[ℚ] L) (a : F →+* L) : abelianHeightsDef_516 s a 0 = a := by
  ext x; simp [abelianHeightsDef_516]

omit [NumberField F] in
private lemma abelian_heights_eq_lem_1854 (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) :
    (s : L →+* L).comp (abelianHeightsDef_516 s a n) = abelianHeightsDef_516 s a (n + 1) := by
  ext x; simp [abelianHeightsDef_516, pow_succ']

private lemma abelian_heights_exists_of_finrank_lem {d : ℕ} (hd : finrank ℚ F ≤ d) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ abelianHeightsDef_516 s a m = a := by
  have key : ∀ i j : ℕ, i < j → abelianHeightsDef_516 s a i = abelianHeightsDef_516 s a j → abelianHeightsDef_516 s a (j - i) = a := by
    intro i j hij h
    ext x
    have hx := congrArg (fun g : F →+* L => g x) h
    simp only [abelianHeightsDef_516, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply] at hx ⊢
    rw [show j = i + (j - i) by omega, pow_add, AlgEquiv.mul_apply] at hx
    exact ((s ^ i).injective hx).symm
  have hcard : Fintype.card (F →+* L) < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_congr (RingHom.equivRatAlgHom F L)]
    exact Nat.lt_succ_of_le ((card_algHom_le_finrank ℚ F L).trans hd)
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (d + 1) => abelianHeightsDef_516 s a i) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact ⟨j - i, by omega, by omega, key i j hlt h⟩
  · exact ⟨i - j, by omega, by omega, key j i hlt h.symm⟩

private lemma val_le_of_prime_spectrum_lem_18 {w : HeightOneSpectrum (𝓞 L)} {s : L ≃ₐ[ℚ] L}
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (n : ℕ) :
    ∀ x, w.valuation L x ≤ 1 → w.valuation L ((s ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := ih x hx
    have h2 : w.valuation L ((s ^ n) x) ≤ 1 := by
      rw [show (s ^ n) x = ((s ^ n) x - x) + x by ring]
      exact Valuation.map_add_le _ h1.le hx
    rw [show (s ^ (n + 1)) x - x = (s ((s ^ n) x) - (s ^ n) x) + ((s ^ n) x - x) by
      rw [pow_succ', AlgEquiv.mul_apply]; ring]
    exact Valuation.map_add_lt _ (hs _ h2) h1

private lemma abelian_heights_eq_lem_2812 {M : Type*} [Monoid M] (g : ℕ → M) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => g (n + 1 - 1 - i)).prod =
      g n * (List.ofFn fun i : Fin n => g (n - 1 - i)).prod := by
  have h : ∀ i : Fin n, n + 1 - 1 - ((i.succ : Fin (n + 1)) : ℕ) = n - 1 - i := fun i => by
    simp only [Fin.val_succ]; omega
  rw [List.ofFn_succ, List.prod_cons]
  congr 2
  exact List.ofFn_inj.mpr (funext fun i => congrArg g (h i))

private lemma matrix_det_zmod_ne_zero_lem_6 (τ : ℍ) : CoreArithmeticNs3616 1 τ τ := ⟨by simp, by simp⟩

private lemma det_zmod_ne_zero_of_matrix_lem_2 {X : Matrix (Fin 2) (Fin 2) ℤ} (h0 : 0 < X.det) (hlt : X.det < p) :
    (X.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
  rw [show X.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X from rfl,
    ← RingHom.map_det, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have := Int.le_of_dvd h0 hdvd
  omega

theorem abelian_heights_prop_of_prime_spectrum_finrank_lem_6 {B : ℕ → ℕ} (hB : FinrankStruct136 B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728) (abs_eq_lem_1044 : IsAbelianHeightsExistsPred52 W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (h_step_hyp_24618 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (h_step_hyp_40824 : CoreArithmeticNs3616 X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, CoreArithmeticNs3616 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (hw : valPrimeSpectrumDef_6 w (6 * p : L) = 0)
    (h_step_hyp_29518 : 0 ≤ valPrimeSpectrumDef_6 w (a (jInv W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ IsZmodMatrixZmodExistsPred (((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) ^ (6 * m)) := by
  set e := abelianHeightsDef_516 s a with he
  have e0 : e 0 = a := abelian_heights_eq_lem_946 s a
  have schemes_curves_eq_lem_3942 : ∀ n, (s : L →+* L).comp (e n) = e (n + 1) := fun n => abelian_heights_eq_lem_1854 s a n
  have e1 : e 1 = b := by
    have h := schemes_curves_eq_lem_3942 0
    rw [e0, hsab] at h
    exact h.symm
  have h_step_hyp_56182 : ∀ i, ∀ α : ℂ, (∀ ω ∈ (abelianHeightsDef_192 (f.τ (e i))).lattice, α * ω ∈ (abelianHeightsDef_192 (f.τ (e i))).lattice) →
      ∃ n : ℤ, α = n := fun i _ hα => abelian_heights_eq_lem_976 f hΔ abs_eq_lem_1044 (e i) hα
  have h_step_hyp_61474 : ∀ i, ∃ X, CoreArithmeticNs3616 X (f.τ (e i)) (f.τ (e (i + 1))) := by
    intro i
    induction i with
    | zero => exact ⟨X₀, by rw [e0, zero_add, e1]; exact h_step_hyp_40824⟩
    | succ i ih =>
      have h := abelian_heights_exists_lem_146 f hΔ s _ _ ih
      rwa [schemes_curves_eq_lem_3942, schemes_curves_eq_lem_3942] at h
  choose G hG h_eq_hyp_1288 using fun i => matrix_linear_eq_lem_10964 (h_step_hyp_56182 i) (h_step_hyp_61474 i)
  let Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun i => if i = 0 then X₀ else G i
  have IsConvexMeasureExistsPred82 : ∀ i, CoreArithmeticNs3616 (Z i) (f.τ (e i)) (f.τ (e (i + 1))) ∧
      ∀ X, CoreArithmeticNs3616 X (f.τ (e i)) (f.τ (e (i + 1))) → ∃ k : ℤ, X = k • Z i := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [Z, ite_true, e0, zero_add, e1]
      exact ⟨h_step_hyp_40824, hgen⟩
    · simp only [Z, hi, ite_false]
      exact ⟨hG i, h_eq_hyp_1288 i⟩
  let Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => (Z i).map ((↑) : ℤ → ZMod p)
  let T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => f.S s (e i)
  have hY : ∀ i, (Y i).det ≠ 0 := by
    intro i
    have hle := det_le_of_finrank_matrix_lem hB f hΔ abs_eq_lem_1044 hd (e i) (e (i + 1)) (IsConvexMeasureExistsPred82 i).1 (IsConvexMeasureExistsPred82 i).2
    refine det_zmod_ne_zero_of_matrix_lem_2 (IsConvexMeasureExistsPred82 i).1.1 ?_
    have : (B (60 * d ^ 2) : ℤ) < p := by exact_mod_cast (by omega : B (60 * d ^ 2) < p)
    omega
  have hT : ∀ i, (T i).det ≠ 0 := fun i => det_ne_zero_lem_92 f s (e i)
  have h_sum_mem_hyp_86 : ∀ i, ∃ k : ℤ, T (i + 1) * Y i = (k : ZMod p) • (Y (i + 1) * T i) := by
    intro i
    have h1 := (IsConvexMeasureExistsPred82 (i + 1)).1
    have h2 := (IsConvexMeasureExistsPred82 (i + 1)).2
    rw [← schemes_curves_eq_lem_3942, ← schemes_curves_eq_lem_3942] at h1 h2
    obtain ⟨k, hk⟩ := zmod_eq_of_matrix_lem_20 f hΔ hj hj' hp s (e i) (e (i + 1)) (IsConvexMeasureExistsPred82 i).1 h2
    exact ⟨k, hk⟩
  choose k hk using h_sum_mem_hyp_86
  obtain ⟨m, hm1, h_finrank_le_hyp_74, hem⟩ := abelian_heights_exists_of_finrank_lem hd s a
  refine ⟨m, hm1, h_finrank_le_hyp_74, ?_⟩
  have h_step_hyp_55576 : ∀ n, CoreArithmeticNs3616 (List.ofFn fun i : Fin n => Z (n - 1 - i)).prod (f.τ (e 0)) (f.τ (e n)) := by
    intro n
    induction n with
    | zero => simpa using matrix_det_zmod_ne_zero_lem_6 (f.τ (e 0))
    | succ n ih =>
      rw [abelian_heights_eq_lem_2812 Z n]
      exact core_arithmetic_iff_lem_136 ih (IsConvexMeasureExistsPred82 n).1
  have mvpoly_poly_tot_deg_le_lem_206 : IsZmodMatrixZmodExistsPred (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod := by
    have hc := h_step_hyp_55576 m
    rw [show e m = e 0 from hem.trans e0.symm] at hc
    obtain ⟨c, hc⟩ := matrix_linear_eq_of_matrix_lem_156 (h_step_hyp_56182 0) hc
    refine ⟨(c : ZMod p), ?_⟩
    have mvpoly_poly_coeff_eq_lem_106 : (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod =
        (Int.castRingHom (ZMod p)).mapMatrix (List.ofFn fun i : Fin m => Z (m - 1 - i)).prod := by
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [mvpoly_poly_coeff_eq_lem_106, hc, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hS : ∀ n, 1 ≤ n → ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S (s ^ n) a = ε • (List.ofFn fun i : Fin n => T (n - 1 - i)).prod := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, Or.inl rfl, by simp [T, e0]⟩
    | succ n hn ih =>
      obtain ⟨ε, hε, h_le_hyp_14482⟩ := ih
      obtain ⟨δ, hδ, h_le_hyp_6056⟩ := zmod_eq_lem_1028 f hj hj' hp s (s ^ n) a
      refine ⟨δ * ε, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
      · rw [pow_succ', h_le_hyp_6056, abelian_heights_eq_lem_2812 T n, h_le_hyp_14482, mul_smul_comm, smul_smul]
        rfl
  have hP : IsZmodMatrixZmodExistsPred ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6) := by
    obtain ⟨ε, hε, h_le_hyp_14482⟩ := hS m hm1
    have h_val_hyp_232 := abelian_heights_prop_of_prime_spectrum_val_lem_4 f hp w (s ^ m) a hem hw h_step_hyp_29518 (val_le_of_prime_spectrum_lem_18 hs m)
    rw [h_le_hyp_14482, smul_pow] at h_val_hyp_232
    rcases hε with rfl | rfl
    · simpa using h_val_hyp_232
    · simpa [show ((-1 : ZMod p)) ^ 6 = 1 by norm_num] using h_val_hyp_232
  have hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = (k i : ZMod p) • (Y (i + 1) * T i) := fun i _ => hk i
  have := matrix_linear_prop_of_matrix_det_lem_24 m T Y (fun i => (k i : ZMod p)) hT hY hrel mvpoly_poly_tot_deg_le_lem_206 hP
  simpa [Y, Z, T, e0] using this

end Corollaries.ConvexMeasureNs62
