module
public import Proofs.ArtinGalois.CurvesDefsArtinGalois1298
import Proofs.ArtinGalois.ArtinGaloisNs1512ArtinGaloisNs524
import Proofs.WittSubspace.CorollariesFinrankLt70
import Proofs.ArtinGalois.CoreArithmeticNs3454IdealPrime16

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128
open Corollaries.Curves.ArtinGaloisNs1512

section Instances
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
private theorem CombinatoricsGraphNs10.artin_galois_eq_zero_of_sum_lem_18 (𝓑 : CombinatoricsGraphNs10 F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t (p a) * 𝓑.ω a = 0) (a : Fin (𝓑.m + 1)) : p a = 0 := by
  have hgen : ∀ r : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) r) =
      aeval 𝓑.t r := by
    intro r
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent
    (fun a => aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (p a)) (by
      simp only [Algebra.smul_def, hgen]
      exact hp) a
  have h0 : aeval 𝓑.t (p a) = 0 := by rw [← hgen, hli, map_zero]
  by_contra coeff_ne_zero_of_val_lem
  exact 𝓑.transcendental ⟨p a, coeff_ne_zero_of_val_lem, h0⟩

omit [NumberField F] in
private theorem CombinatoricsGraphNs10.artin_galois_eq_zero_of_sum_lem_10 (𝓑 : CombinatoricsGraphNs10 F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t⁻¹ (p a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) = 0) (a : Fin (𝓑.m + 1)) :
    p a = 0 := by
  have matrix_linear_exists_lem_1318 : 𝓑.t ≠ 0 := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs1352.matrix_linear_ne_zero_lem_824 𝓑.transcendental
  let r : Fin (𝓑.m + 1) → F⟮𝓑.t⟯ := fun a =>
    aeval (Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs1352.artinGaloisDef_832 (k := F) 𝓑.t) (p a) /
      IntermediateField.AdjoinSimple.gen F 𝓑.t ^ 𝓑.d a
  have hr : ∀ a, algebraMap F⟮𝓑.t⟯ K (r a) = aeval 𝓑.t⁻¹ (p a) / 𝓑.t ^ 𝓑.d a := by
    intro a
    simp only [r, map_div₀, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs1352.artin_galois_eq_lem_6564]
    rfl
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent r (by
    simp only [Algebra.smul_def, hr]
    rw [← hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]) a
  have h0 : aeval 𝓑.t⁻¹ (p a) = 0 := by
    have := hr a
    rw [hli, map_zero] at this
    exact (div_eq_zero_iff.mp this.symm).resolve_right (pow_ne_zero _ matrix_linear_exists_lem_1318)
  by_contra coeff_ne_zero_of_val_lem
  exact Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs1352.submodule_ne_zero_lem_2 𝓑.transcendental ⟨p a, coeff_ne_zero_of_val_lem, h0⟩

private def CombinatoricsGraphNs10.sumDef_38 (𝓑 : CombinatoricsGraphNs10 F K) (l l' a : Fin (𝓑.m + 1)) : F[X] :=
  reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a)

omit [NumberField F] in
private theorem CombinatoricsGraphNs10.sum_eq_lem_1234 (𝓑 : CombinatoricsGraphNs10 F K) (l l' : Fin (𝓑.m + 1)) :
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') =
      ∑ a, aeval 𝓑.t⁻¹ (𝓑.sumDef_38 l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have matrix_linear_exists_lem_1318 : 𝓑.t ≠ 0 := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs1352.matrix_linear_ne_zero_lem_824 𝓑.transcendental
  have h_abs_hyp_36 : ∀ a, aeval 𝓑.t⁻¹ (𝓑.sumDef_38 l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) =
      aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a / 𝓑.t ^ (𝓑.d l + 𝓑.d l') := by
    intro a
    by_cases hT : 𝓑.table l l' a = 0
    · simp [CombinatoricsGraphNs10.sumDef_38, hT]
    have hle := 𝓑.nat_deg_ne_zero_fld l l' a hT
    have key := Arithmetic2.CoreArithmeticNs3454.ArtinGaloisNs1352.artin_galois_eq_of_nat_deg_lem_8 matrix_linear_exists_lem_1318
      (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (p := 𝓑.table l l' a) (by omega)
    have deriv_coeff_nat_deg_le_lem_6 : 𝓑.t ^ (𝓑.d l + 𝓑.d l') = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
      rw [← pow_add]
      congr 1
      omega
    have artin_galois_eq_lem_4406 : aeval 𝓑.t⁻¹ (𝓑.sumDef_38 l l' a) =
        aeval 𝓑.t (𝓑.table l l' a) / 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) :=
      eq_div_of_mul_eq (pow_ne_zero _ matrix_linear_exists_lem_1318) key
    rw [artin_galois_eq_lem_4406, deriv_coeff_nat_deg_le_lem_6]
    field_simp
  rw [Finset.sum_congr rfl fun a _ => h_abs_hyp_36 a, ← Finset.sum_div, ← 𝓑.mul_eq, pow_add]
  field_simp

private theorem CombinatoricsGraphNs10.artin_galois_prop_lem_1612 (𝓑 : CombinatoricsGraphNs10 F K) {n : ℕ} {h : ℝ} (l l' a : Fin (𝓑.m + 1))
    (hp : ArtinGaloisNs1618 n h (𝓑.table l l' a)) (hd : 𝓑.d l + 𝓑.d l' ≤ n) :
    ArtinGaloisNs1618 n h (𝓑.sumDef_38 l l' a) := by
  refine ⟨natDegree_reflect_le.trans (max_le (by omega) hp.1), fun j => ?_⟩
  rw [CombinatoricsGraphNs10.sumDef_38, coeff_reflect]
  exact hp.2 _

omit [NumberField F] in
private theorem CombinatoricsGraphNs10.artin_galois_eq_lem_9662 (𝓑 : CombinatoricsGraphNs10 F K) :
    ((𝓑.t ^ 2) • 𝓑.D) 𝓑.t⁻¹ = algebraMap F K (-1) := by
  have matrix_linear_exists_lem_1318 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have h := 𝓑.D.leibniz_inv 𝓑.t
  rw [Derivation.smul_apply, h, 𝓑.prop_fld_716, smul_eq_mul]
  simp only [map_neg, map_one, smul_eq_mul, mul_one]
  field_simp

omit [NumberField F] in
private theorem CombinatoricsGraphNs10.artin_galois_eq_lem_8680 (𝓑 : CombinatoricsGraphNs10 F K) (a b : 𝓑.WittSubspaceNs16) :
    𝓑.t ^ 6 * 𝓑.detMatrixDef a b = 𝓑.t ^ 2 * 𝓑.s a * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s b) -
      𝓑.t ^ 2 * 𝓑.s b * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s a) := by
  simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow,
    𝓑.prop_fld_716, CombinatoricsGraphNs10.detMatrixDef]
  ring

private def CombinatoricsGraphNs10.artinGaloisDef_492 (𝓑 : CombinatoricsGraphNs10 F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : ArtinGaloisNs1618 n (c * A) q) (h_exists_hyp_210 : ∀ l l' a, ArtinGaloisNs1618 n (c * A) (𝓑.table l l' a))
    (diff_deriv_eq_lem_12 : ∀ i, 𝓑.IsMvpolyPolyPrimeLePred4 n (c * A) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.artinGaloisDef_1298 i)) :
    ArtinGaloisNs524 F K (𝓑.m + 1) n c A where
  x := 𝓑.t
  b l := 𝓑.ω l
  T := 𝓑.table
  δ := 𝓑.D
  ε := 1
  Q := q
  e i a := (diff_deriv_eq_lem_12 i).choose a ()
  indep := 𝓑.artin_galois_eq_zero_of_sum_lem_18
  mul_eq := 𝓑.mul_eq
  schemes_curves_eq_lem_1624 := by rw [𝓑.prop_fld_716, map_one]
  ε_eq := Or.inl rfl
  convex_measure_ne_zero_lem_76 := hq
  polynomial_rings_iff_lem_178 i := by
    have h := (diff_deriv_eq_lem_12 i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    exact h
  prop_fld_2028 := h_exists_hyp_210
  val_fld_3772 := hqs
  prop_fld_544 i a := (diff_deriv_eq_lem_12 i).choose_spec.1 a ()

private def CombinatoricsGraphNs10.artinGaloisDef_1068 (𝓑 : CombinatoricsGraphNs10 F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : ArtinGaloisNs1618 n (c * A) q) (h_exists_hyp_210 : ∀ l l' a, ArtinGaloisNs1618 n (c * A) (𝓑.sumDef_38 l l' a))
    (diff_deriv_eq_lem_12 : ∀ i, 𝓑.IsCoeffNatDegSumExistsPred n (c * A) (fun _ : Unit => (1 : K))
      (aeval 𝓑.t⁻¹ q * 𝓑.artinGaloisDef_300 i)) :
    ArtinGaloisNs524 F K (𝓑.m + 1) n c A where
  x := 𝓑.t⁻¹
  b l := 𝓑.ω l / 𝓑.t ^ 𝓑.d l
  T := 𝓑.sumDef_38
  δ := (𝓑.t ^ 2) • 𝓑.D
  ε := -1
  Q := q
  e i a := (diff_deriv_eq_lem_12 i).choose a ()
  indep := 𝓑.artin_galois_eq_zero_of_sum_lem_10
  mul_eq := 𝓑.sum_eq_lem_1234
  schemes_curves_eq_lem_1624 := 𝓑.artin_galois_eq_lem_9662
  ε_eq := Or.inr rfl
  convex_measure_ne_zero_lem_76 := hq
  polynomial_rings_iff_lem_178 i := by
    have h := (diff_deriv_eq_lem_12 i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    rw [← h]
    cases i <;> simp [CombinatoricsGraphNs10.artinGaloisDef_300, Derivation.smul_apply, smul_eq_mul]
  prop_fld_2028 := h_exists_hyp_210
  val_fld_3772 := hqs
  prop_fld_544 i a := (diff_deriv_eq_lem_12 i).choose_spec.1 a ()

end Instances

private theorem artin_galois_le_lem_758 (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) {g M : ℕ} (hg : 1 ≤ g) (hM : M ≤ g) :
    combinatorics_graph_eq_lem_2160 M (G g) (G g) + 1 ≤ G^[2] g := by
  have h2 : G^[2] g = G (G g) := rfl
  rw [h2, combinatorics_graph_eq_lem_2160]
  set B := G g with hB
  have hgB : (g + 2) ^ (g + 2) ≤ B := hG.2 g
  have h_eq_hyp_3496 : 27 ≤ B := by
    have h1 : 3 ^ 3 ≤ 3 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ (g + 2) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    have : (3 : ℕ) ^ 3 = 27 := by norm_num
    omega
  have h_step_hyp_3412 : g ≤ B := by
    have : g < (g + 2) ^ (g + 2) := by
      calc g < g + 2 := by omega
        _ = (g + 2) ^ 1 := (pow_one _).symm
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlt : (M + B + B + 2) ^ 20 < (3 * (B + 2)) ^ 20 :=
    Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h3 : (3 : ℕ) ^ 20 ≤ (B + 2) ^ 9 := by
    calc (3 : ℕ) ^ 20 ≤ 29 ^ 9 := by norm_num
      _ ≤ (B + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
  have h4 : (B + 2) ^ 29 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc (M + B + B + 2) ^ 20 + 1 ≤ (3 * (B + 2)) ^ 20 := hlt
    _ = 3 ^ 20 * (B + 2) ^ 20 := by rw [mul_pow]
    _ ≤ (B + 2) ^ 9 * (B + 2) ^ 20 := Nat.mul_le_mul_right _ h3
    _ = (B + 2) ^ 29 := by rw [← pow_add]
    _ ≤ (B + 2) ^ (B + 2) := h4
    _ ≤ G B := hG.2 B

private theorem combinatorics_graph_le_of_matrix_card_lem_4 (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) {g Z : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (IsConvexMeasureExistsPred82 : Z + 1 ≤ G^[2] g) :
    (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A) ≤ (G^[3] g : ℝ) * A := by
  have h3 : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
  set G2 := G^[2] g
  have log_height_abs_le_lem : (Z + 2) ^ (Z + 2) * (Z + 1) ≤ G^[3] g := by
    rw [h3]
    calc (Z + 2) ^ (Z + 2) * (Z + 1) ≤ (Z + 2) ^ (Z + 2) * (Z + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (Z + 2) ^ (Z + 3) := by rw [← pow_succ]
      _ ≤ (G2 + 2) ^ (Z + 3) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G2 + 2) ^ (G2 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G G2 := hG.2 G2
  have h_le_hyp_8752 : (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1) ≤ (G^[3] g : ℝ) := by
    exact_mod_cast log_height_abs_le_lem
  have hpos : (0 : ℝ) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) := by positivity
  have h_mem_hyp_714 : 1 + (Z : ℝ) * A ≤ ((Z : ℝ) + 1) * A := by nlinarith
  calc (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A)
      ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (((Z : ℝ) + 1) * A) := mul_le_mul_of_nonneg_left h_mem_hyp_714 hpos
    _ = ((((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1)) * A := by ring
    _ ≤ (G^[3] g : ℝ) * A := mul_le_mul_of_nonneg_right h_le_hyp_8752 (by linarith)

private theorem ArtinGaloisNs3166.combinatorics_graph_eq_of_finrank_lem {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {x : K} {M : ℕ} {b : Fin M → K} {n : ℕ} {h : ℝ} {f : K}
    (hf : ArtinGaloisNs3166 F x b n h (fun _ : Unit => (1 : K)) f) :
    ∃ p : Fin M → F[X], (∀ a, ArtinGaloisNs1618 n h (p a)) ∧ f = ∑ a, aeval x (p a) * b a := by
  obtain ⟨c, hc, rfl⟩ := hf
  exact ⟨fun a => c a (), fun a => hc a (), by simp⟩

public theorem artin_galois_le_lem_3620 : IsArtinGaloisEqPred1868 := by
  intro h_step_hyp_30772 h_step_hyp_39844 hS G hG hCD F K _ _ _ _ 𝓑 P y g H hs a b
  have hH : 0 ≤ H := by
    refine le_trans ?_ hs.height_le
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => log_height_le_lem_88 _
  have hA : (1 : ℝ) ≤ 1 + H := by linarith
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hs.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]; exact hs.degree.1
  have hg : 1 ≤ g := le_trans (Nat.le_add_left 1 _) hm
  have h_le_hyp_724 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ h_le_hyp_724
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have val_fld_2938 : (1 : ℝ) ≤ (G g : ℝ) := by exact_mod_cast (by omega : 1 ≤ G g)
  obtain ⟨q, q', hq, hq', h_step_hyp_9328, h_step_hyp_36742, hqc, diff_deriv_eq_lem_12, sumDef_264⟩ := hCD F K 𝓑 P y g H hs
  have hsq : ArtinGaloisNs1618 (G g) (G g * (1 + H)) q := ⟨h_step_hyp_9328, fun j => (hqc j).1⟩
  have h_sqrt_le_hyp_24 : ArtinGaloisNs1618 (G g) (G g * (1 + H)) q' := ⟨h_step_hyp_36742, fun j => (hqc j).2⟩
  have h_le_hyp_196 : H ≤ (G g : ℝ) * (1 + H) := by nlinarith
  have h_exists_hyp_210 : ∀ l l' a, ArtinGaloisNs1618 (G g) (G g * (1 + H)) (𝓑.table l l' a) := by
    intro l l' a
    refine ⟨?_, fun j => (hs.table l l' a j).trans h_le_hyp_196⟩
    by_cases h0 : 𝓑.table l l' a = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := 𝓑.nat_deg_ne_zero_fld l l' a h0
      have := hs.card_le_lem_162 l; have := hs.card_le_lem_162 l'
      omega
  have h_step_hyp_44608 : ∀ l l' a, ArtinGaloisNs1618 (G g) (G g * (1 + H)) (𝓑.sumDef_38 l l' a) := by
    intro l l' a
    refine 𝓑.artin_galois_prop_lem_1612 l l' a (h_exists_hyp_210 l l' a) ?_
    have := hs.card_le_lem_162 l; have := hs.card_le_lem_162 l'
    omega
  set 𝓒 := 𝓑.artinGaloisDef_492 (G g) (G g) (1 + H) q hq hsq h_exists_hyp_210 (fun i => (diff_deriv_eq_lem_12 i).1) with h_step_hyp_4384
  set h_eq_hyp_4774 := 𝓑.artinGaloisDef_1068 (G g) (G g) (1 + H) q' hq' h_sqrt_le_hyp_24 h_step_hyp_44608 (fun i => (diff_deriv_eq_lem_12 i).2)
    with h_step_hyp_7828
  set Z := combinatorics_graph_eq_lem_2160 (𝓑.m + 1) (G g) (G g) with IsConvexMeasureExistsPred82
  have h_prod_le_hyp_14 : Z + 1 ≤ G^[2] g := artin_galois_le_lem_758 G hG hg hm
  have h_le_hyp_14548 : Z ≤ G^[3] g := by
    have := (h_step_hyp_30772 G hG).2.2.2.1 2 3 g g (by norm_num) le_rfl
    omega
  have hC := combinatorics_graph_le_of_matrix_card_lem_4 G hG hA h_prod_le_hyp_14
  have hM : 0 < 𝓑.m + 1 := Nat.succ_pos _
  obtain ⟨fa, matrix_eq_lem_2288, hfa'⟩ := ArtinGaloisNs3166.combinatorics_graph_eq_of_finrank_lem (sumDef_264 a).1
  obtain ⟨fb, hfb, h_ne_zero_hyp_184⟩ := ArtinGaloisNs3166.combinatorics_graph_eq_of_finrank_lem (sumDef_264 b).1
  obtain ⟨ga, hga, h_le_hyp_13370⟩ := ArtinGaloisNs3166.combinatorics_graph_eq_of_finrank_lem (sumDef_264 a).2
  obtain ⟨gb, hgb, h_dvd_hyp⟩ := ArtinGaloisNs3166.combinatorics_graph_eq_of_finrank_lem (sumDef_264 b).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (𝓒.artin_galois_prop_of_sum_lem_20 hS hA hM (𝓑.s a) fa hfa' matrix_eq_lem_2288 (h_step_hyp_39844 F K 𝓑 P y g H hs a b).1).mono h_le_hyp_14548 hC
  · exact (h_eq_hyp_4774.artin_galois_prop_of_sum_lem_20 hS hA hM (𝓑.t ^ 2 * 𝓑.s a) ga h_le_hyp_13370 hga
      (h_step_hyp_39844 F K 𝓑 P y g H hs a b).2.1).mono h_le_hyp_14548 hC
  · exact (𝓒.artin_galois_prop_of_sum_lem_34 hS hA hM (𝓑.s a) (𝓑.s b) fa fb hfa' h_ne_zero_hyp_184 matrix_eq_lem_2288 hfb
      (h_step_hyp_39844 F K 𝓑 P y g H hs a b).2.2.1).mono h_le_hyp_14548 hC
  · rw [𝓑.artin_galois_eq_lem_8680 a b]
    have h4 := (h_step_hyp_39844 F K 𝓑 P y g H hs a b).2.2.2
    rw [𝓑.artin_galois_eq_lem_8680 a b] at h4
    exact (h_eq_hyp_4774.artin_galois_prop_of_sum_lem_34 hS hA hM (𝓑.t ^ 2 * 𝓑.s a) (𝓑.t ^ 2 * 𝓑.s b) ga gb h_le_hyp_13370 h_dvd_hyp hga hgb
      h4).mono h_le_hyp_14548 hC

end Corollaries.Curves
