module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq22
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyMem5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe27

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace AuxNs6782

variable {S : AuxNs6782 F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {b : Fin m → K}

private theorem aux_sym_5099 (N : ℕ) : l.valuation F (N : F) ≤ 1 := by
  simpa using l.valuation_le_one (N : 𝓞 F)

theorem mem_of_coeff_lem (hE : S.SubmoduleStruct E k n D) {s : K} (hs : s ∈ E) {N : ℕ}
    (h : ∀ c j i, j < n →
      l.valuation F (N * ((S.frame c).polyTraceDef ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ 1) :
    ((n.factorial * N : ℕ) : F) • s ∈ S.aux_decl_65 E k l := by
  refine aux_lem_556.2 ⟨E.smul_mem _ hs, fun c _ => ?_⟩
  have hu := (hE.isBounded c s hs).1
  have hf : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [map_smul]
  refine Frame.aux_mem_lem_1625 (IsIntegral.smul _ hu) (hE.degree_le c) fun j hj i => ?_
  have key : ∀ x : F, (n.factorial : F)⁻¹ * (((n.factorial * N : ℕ) : F) ^ (j + 1) * x) =
      ((n.factorial * N : ℕ) : F) ^ j * (N * x) := fun x => by push_cast; field_simp; ring
  rw [_root_.smul_pow, Frame.aux_eq_lem_1512 (hu.pow _), coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, key,
    map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (aux_sym_5099 _) _) (h c j i (hj.trans_le (hE.degree_le c)))

theorem norm_le_of_coeff_lem [Finite Φ] (hE : S.SubmoduleStruct E k n D) {s : K} (hs : s ∈ E) {A : ℝ}
    (h : ∀ c j i, j < n → v (((S.frame c).polyTraceDef ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ A) :
    S.norm B k v s ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨c, hc, heq⟩ := norm_eq_lem_8 (S := S) (B := B) (k := k) (v := v) s
  rw [heq]
  exact Frame.le_of_coeff_lem_9 (hE.isBounded c s hs) (hE.degree_le c)
    fun j hj i => h c j i (hj.trans_le (hE.degree_le c))

theorem le_of_sum_lem_31 {N : ℕ} (hb : ∀ a, (N : F) • b a ∈ S.aux_decl_65 E k l) {c : Φ}
    (hc : c ∈ S.fld_2796 l) {s : K} (hs : s ∈ S.aux_decl_65 E k l) (hN : N ≠ 0) {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n)
    (i : ℕ) : l.valuation F ((N : F) ^ (n - 1) * (S.frame c).auxDef_6991 k b γ i s) ≤ 1 := by
  classical
  have aux_sym_9897 := (aux_lem_556.1 hs).2 c hc
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hy : ∀ a, (N : F) • (S.frame c).triv k (b a) ∈ (S.frame c).aux_decl_438 l := fun a => by
    rw [← map_smul]; exact (aux_lem_556.1 (hb a)).2 c hc
  have hxi : (S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a ∈ (S.frame c).aux_decl_438 l :=
    mul_mem aux_sym_9897 (prod_mem fun a _ => pow_mem (hy a) _)
  have hxw : (S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a =
      ((N : F) ^ ∑ a, γ a)⁻¹ • ((S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a) := by
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ hN')]
    simp only [Algebra.smul_def, map_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  rw [Frame.auxDef_6991, hxw, Frame.aux_eq_lem_1512 (Frame.aux_lem_7314 hxi), coeff_smul, smul_eq_mul,
    ← mul_assoc, ← pow_sub₀ _ hN' (by omega : ∑ a, γ a ≤ n - 1), map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (aux_sym_5099 _) _) (Frame.aux_lem_28610 hxi i)

theorem norm_le_of_sum_lem_7 [Finite Φ] (hE : S.SubmoduleStruct E k n D) (hB : n * D ≤ B) (h_step_36039 : ∀ a, b a ∈ E) {A : ℝ}
    (hA : 1 ≤ A) (hb : ∀ a, S.norm B k v (b a) ≤ A) {c : Φ} (hc : c ∈ S.place_fld_2 v) {s : K} (hs : s ∈ E)
    {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n) (i : ℕ) :
    v ((S.frame c).auxDef_6991 k b γ i s) ≤ normFinsetCoeffDef B * n * A ^ (n - 1) * S.norm B k v s := by
  classical
  have aux_sym_7917 : ∀ a, (S.frame c).AuxNs314 D ((S.frame c).triv k (b a)) := fun a => hE.isBounded c _ (h_step_36039 a)
  have hu : (S.frame c).AuxNs314 B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) :=
    ((hE.isBounded c s hs).mul (Frame.sum_prod_lem_13 aux_sym_7917 γ)).mono
      (by nlinarith [Nat.mul_le_mul_right D (show ∑ a, γ a + 1 ≤ n by omega)])
  have aux_sym_8200 : (S.frame c).aux_sym_109 v B (∏ a, (S.frame c).triv k (b a) ^ γ a) ≤ A ^ (n - 1) := by
    refine (Frame.prod_le_of_finset_lem_9 _ _).trans ?_
    calc ∏ a, (S.frame c).aux_sym_109 v B ((S.frame c).triv k (b a) ^ γ a) ≤ ∏ a, A ^ γ a := by
          refine Finset.prod_le_prod₀ (fun a _ => Frame.aux_le_lem_63 _) fun a _ => ?_
          rw [Frame.aux_eq_lem_7836]
          exact pow_le_pow_left₀ (Frame.aux_le_lem_63 _) ((norm_le_lem_48 hc _).trans (hb a)) _
      _ = A ^ ∑ a, γ a := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ A ^ (n - 1) := pow_le_pow_right₀ hA (by omega)
  have hsup : (S.frame c).aux_sym_109 v B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) ≤
      S.norm B k v s * A ^ (n - 1) :=
    (Frame.aux_le_lem_7651 _ _).trans
      (mul_le_mul (norm_le_lem_48 hc s) aux_sym_8200 (Frame.aux_le_lem_63 _) (norm_le_lem_4 s))
  have h0 : 0 ≤ normFinsetCoeffDef B := zero_le_one.trans (aux_le_lem_6199 B)
  have aux_sym_8921 : ((S.frame c).aux_sym_327 : ℝ) ≤ n := by exact_mod_cast hE.degree_le c
  refine (hu.coeff_le_lem_31 i).trans ?_
  calc normFinsetCoeffDef B * (S.frame c).aux_sym_327 * (S.frame c).aux_sym_109 v B
        ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a)
      ≤ normFinsetCoeffDef B * n * (S.norm B k v s * A ^ (n - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_8921 h0) hsup (Frame.aux_le_lem_63 _)
          (mul_nonneg h0 (Nat.cast_nonneg _))
    _ = _ := by ring

end AuxNs6782

end aux_sym_5167.aux_sym_3096
