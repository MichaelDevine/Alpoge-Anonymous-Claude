module
public import Proofs.ArtinGalois.CurveReductionPoints2
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs1820

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

variable (F K Φ) in
structure MatrixLinearNs2866 where
  frame : Φ → Frame F K
  prime_spectrum_fld_2 : HeightOneSpectrum (𝓞 F) → Set Φ
  inf_place_fld_4 : InfinitePlace F → Set Φ
  prop_fld_1794 : ∀ l, (prime_spectrum_fld_2 l).Nonempty
  prop_fld_2010 : ∀ v, (inf_place_fld_4 v).Nonempty

def Frame.primeSpectrumSubmoduleCoeffDef (η : Frame F K) (k : ℕ) {m : ℕ} (g : Fin m → K) (γ : Fin m → ℕ) (i : ℕ) (s : K) : F :=
  (η.artinGaloisDef_116 (η.triv k s * ∏ a, η.triv k (g a) ^ γ a)).coeff i

namespace MatrixLinearNs2866

variable (S : MatrixLinearNs2866 F K Φ)

def core_arithmetic_mem_lem_4 (E : Submodule F K) (k : ℕ) (l : HeightOneSpectrum (𝓞 F)) : Submodule (𝓞 F) K where
  carrier := {s | s ∈ E ∧ ∀ c ∈ S.prime_spectrum_fld_2 l, (S.frame c).triv k s ∈ (S.frame c).valPrimeDef l}
  zero_mem' := ⟨zero_mem _, fun c _ => by rw [map_zero]; exact zero_mem _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun c hc => by rw [map_add]; exact add_mem (h.2 c hc) (h'.2 c hc)⟩
  smul_mem' a s h := by
    rw [← algebraMap_smul F a s]
    exact ⟨E.smul_mem _ h.1, fun c hc => by
      rw [map_smul]; exact Frame.artin_galois_mem_of_val_lem_32 (l.valuation_le_one a) (h.2 c hc)⟩

def submodule_eq_lem_8 (E : Submodule F K) (k : ℕ) : Submodule (𝓞 F) K := ⨅ l, S.core_arithmetic_mem_lem_4 E k l

def norm (B k : ℕ) (v : InfinitePlace F) (s : K) : ℝ :=
  ⨆ c : S.inf_place_fld_4 v, (S.frame c).matrixMatrixDef_2 v B ((S.frame c).triv k s)

structure PrimeSpectrumInfPlaceStruct (E : Submodule F K) (k n D : ℕ) : Prop where
  degree_le : ∀ c, (S.frame c).degree_2 ≤ n
  isBounded : ∀ c, ∀ s ∈ E, (S.frame c).MatrixLinearNs102 D ((S.frame c).triv k s)

variable {S} {E E' E'' : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F} {B k j : ℕ} {s t : K}

theorem complex_analytic_mem_lem_6 : s ∈ S.core_arithmetic_mem_lem_4 E k l ↔
    s ∈ E ∧ ∀ c ∈ S.prime_spectrum_fld_2 l, (S.frame c).triv k s ∈ (S.frame c).valPrimeDef l := Iff.rfl

theorem prime_spectrum_submodule_iff_lem : s ∈ S.submodule_eq_lem_8 E k ↔ ∀ l, s ∈ S.core_arithmetic_mem_lem_4 E k l := Submodule.mem_iInf _

private theorem prime_spectrum_eq_lem_14 : Nonempty (HeightOneSpectrum (𝓞 F)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩⟩

theorem artin_galois_mem_lem_704 (h : s ∈ S.submodule_eq_lem_8 E k) : s ∈ E := by
  obtain ⟨l⟩ := prime_spectrum_eq_lem_14 (F := F)
  exact (prime_spectrum_submodule_iff_lem.1 h l).1

theorem artin_galois_mem_of_val_lem_28 {c : F} (hc : l.valuation F c ≤ 1) (h : s ∈ S.core_arithmetic_mem_lem_4 E k l) : c • s ∈ S.core_arithmetic_mem_lem_4 E k l :=
  ⟨E.smul_mem c h.1, fun c' hc' => by rw [map_smul]; exact Frame.artin_galois_mem_of_val_lem_32 hc (h.2 c' hc')⟩

theorem artin_galois_mem_lem_302 (h : s ∈ S.core_arithmetic_mem_lem_4 E k l) (h' : t ∈ S.core_arithmetic_mem_lem_4 E' j l) (hE : s * t ∈ E'') :
    s * t ∈ S.core_arithmetic_mem_lem_4 E'' (k + j) l :=
  ⟨hE, fun c hc => by rw [Frame.inj_eq_lem_316]; exact mul_mem (h.2 c hc) (h'.2 c hc)⟩

omit [NumberField F] in
private theorem prod_eq_lem_222 (η : Frame F K) (k : ℕ) {m : ℕ} (u : Fin m → K) :
    η.triv (k * m) (∏ i, u i) = ∏ i, η.triv k (u i) := by
  simp [Finset.prod_mul_distrib, pow_mul]

theorem prod_mem_lem_356 {m : ℕ} {u : Fin m → K} (h : ∀ i, u i ∈ S.submodule_eq_lem_8 E k) (hE : ∏ i, u i ∈ E') :
    ∏ i, u i ∈ S.submodule_eq_lem_8 E' (k * m) := by
  refine prime_spectrum_submodule_iff_lem.2 fun l => ⟨hE, fun c hc => ?_⟩
  rw [prod_eq_lem_222]
  exact Subring.prod_mem _ fun i _ => (prime_spectrum_submodule_iff_lem.1 (h i) l).2 c hc

theorem artin_galois_iff_lem_588 {c : Φ} (hc : S.prime_spectrum_fld_2 l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).ArtinGaloisNs1820 l W y G) {n D : ℕ} (hE : S.PrimeSpectrumInfPlaceStruct E k n D) :
    s ∈ S.core_arithmetic_mem_lem_4 E k l ↔ s ∈ E ∧ (S.frame c).triv k s ∈ W := by
  rw [complex_analytic_mem_lem_6, hc]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact and_congr_right fun hs => ⟨hW.artin_galois_mem_lem_1214, hW.ideal_prime_norm_iff_lem (hE.isBounded c s hs).1⟩

variable [Finite Φ]

omit [NumberField F] in
theorem artin_galois_le_lem_498 {c : Φ} (hc : c ∈ S.inf_place_fld_4 v) (s : K) :
    (S.frame c).matrixMatrixDef_2 v B ((S.frame c).triv k s) ≤ S.norm B k v s :=
  le_ciSup (f := fun c : S.inf_place_fld_4 v => (S.frame c).matrixMatrixDef_2 v B ((S.frame c).triv k s))
    (Finite.bddAbove_range _) ⟨c, hc⟩

omit [NumberField F] in
theorem artin_galois_exists_lem_14 (s : K) :
    ∃ c ∈ S.inf_place_fld_4 v, S.norm B k v s = (S.frame c).matrixMatrixDef_2 v B ((S.frame c).triv k s) := by
  have := (S.prop_fld_2010 v).to_subtype
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
    (f := fun c : S.inf_place_fld_4 v => (S.frame c).matrixMatrixDef_2 v B ((S.frame c).triv k s))
  exact ⟨c.1, c.2, hc.symm⟩

theorem abs_iff_lem (s : K) : 0 ≤ S.norm B k v s := by
  obtain ⟨c, -, h⟩ := S.artin_galois_exists_lem_14 (B := B) (k := k) (v := v) s
  rw [h]
  exact Frame.artin_galois_le_lem_22 _

theorem abs_le_lem_18 (s t : K) : S.norm B k v (s + t) ≤ S.norm B k v s + S.norm B k v t := by
  obtain ⟨c, hc, h⟩ := S.artin_galois_exists_lem_14 (B := B) (k := k) (v := v) (s + t)
  rw [h, map_add]
  exact (Frame.artin_galois_le_lem_3000 _ _).trans (add_le_add (artin_galois_le_lem_498 hc s) (artin_galois_le_lem_498 hc t))

omit [NumberField F] [Finite Φ] in
theorem matrix_linear_eq_lem_100 (c : F) (s : K) : S.norm B k v (c • s) = v c * S.norm B k v s := by
  simp only [norm, map_smul, Frame.norm_eq_lem_98]
  exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

theorem poly_norm_eq_zero_lem (s t : K) : S.norm B (k + j) v (s * t) ≤ S.norm B k v s * S.norm B j v t := by
  obtain ⟨c, hc, h⟩ := S.artin_galois_exists_lem_14 (B := B) (k := k + j) (v := v) (s * t)
  rw [h, Frame.inj_eq_lem_316]
  exact (Frame.artin_galois_le_lem_2718 _ _).trans
    (mul_le_mul (artin_galois_le_lem_498 hc s) (artin_galois_le_lem_498 hc t) (Frame.artin_galois_le_lem_22 _) (abs_iff_lem s))

theorem abs_prod_le_lem_2 {m : ℕ} (u : Fin m → K) : S.norm B (k * m) v (∏ i, u i) ≤ ∏ i, S.norm B k v (u i) := by
  induction m with
  | zero =>
    simp only [mul_zero, Fin.prod_univ_zero]
    obtain ⟨c, -, h⟩ := S.artin_galois_exists_lem_14 (B := B) (k := 0) (v := v) 1
    have h1 := Frame.artin_galois_eq_lem_4876 (η := S.frame c) (v := v) (B := B) 1 0
    simp only [pow_zero] at h1
    simp [h, h1]
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show k * (m + 1) = k + k * m by ring]
    exact (poly_norm_eq_zero_lem _ _).trans (mul_le_mul_of_nonneg_left (ih _) (abs_iff_lem _))

end MatrixLinearNs2866

end Arithmetic2.CurveReduction
