module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation75
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs10
import Proofs.NumberField.NumberFieldPlaceFinrankLt5
import Proofs.IntermediateField.IntermediateFieldValuationPoly38

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892
open AuxNs3019.AuxNs6255.AuxNs3405

section Instances
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
private theorem AuxNs143.eq_zero_of_poly_aeval_lem_7 (𝓑 : AuxNs143 F K) (p : Fin (𝓑.m + 1) → F[X])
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
  by_contra aux_sym_8036
  exact 𝓑.transcendental ⟨p a, aux_sym_8036, h0⟩

omit [NumberField F] in
private theorem AuxNs143.eq_zero_of_poly_aeval_lem_2 (𝓑 : AuxNs143 F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t⁻¹ (p a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) = 0) (a : Fin (𝓑.m + 1)) :
    p a = 0 := by
  have aux_sym_9449 : 𝓑.t ≠ 0 := aux_sym_5167.aux_sym_9420.AuxNs3074.aux_ne_zero_lem_1125 𝓑.transcendental
  let r : Fin (𝓑.m + 1) → F⟮𝓑.t⟯ := fun a =>
    aeval (aux_sym_5167.aux_sym_9420.AuxNs3074.auxDef_7037 (k := F) 𝓑.t) (p a) /
      IntermediateField.AdjoinSimple.gen F 𝓑.t ^ 𝓑.d a
  have hr : ∀ a, algebraMap F⟮𝓑.t⟯ K (r a) = aeval 𝓑.t⁻¹ (p a) / 𝓑.t ^ 𝓑.d a := by
    intro a
    simp only [r, map_div₀, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← aux_sym_5167.aux_sym_9420.AuxNs3074.aeval_eq_of_poly_lem_38]
    rfl
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent r (by
    simp only [Algebra.smul_def, hr]
    rw [← hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]) a
  have h0 : aeval 𝓑.t⁻¹ (p a) = 0 := by
    have := hr a
    rw [hli, map_zero] at this
    exact (div_eq_zero_iff.mp this.symm).resolve_right (pow_ne_zero _ aux_sym_9449)
  by_contra aux_sym_8036
  exact aux_sym_5167.aux_sym_9420.AuxNs3074.aux_lem_4827 𝓑.transcendental ⟨p a, aux_sym_8036, h0⟩

private def AuxNs143.polyDef_7 (𝓑 : AuxNs143 F K) (l l' a : Fin (𝓑.m + 1)) : F[X] :=
  reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a)

omit [NumberField F] in
private theorem AuxNs143.aeval_sum_lem_11 (𝓑 : AuxNs143 F K) (l l' : Fin (𝓑.m + 1)) :
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') =
      ∑ a, aeval 𝓑.t⁻¹ (𝓑.polyDef_7 l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have aux_sym_9449 : 𝓑.t ≠ 0 := aux_sym_5167.aux_sym_9420.AuxNs3074.aux_ne_zero_lem_1125 𝓑.transcendental
  have h_step_12338 : ∀ a, aeval 𝓑.t⁻¹ (𝓑.polyDef_7 l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) =
      aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a / 𝓑.t ^ (𝓑.d l + 𝓑.d l') := by
    intro a
    by_cases hT : 𝓑.table l l' a = 0
    · simp [AuxNs143.polyDef_7, hT]
    have hle := 𝓑.poly_fld_10 l l' a hT
    have key := aux_sym_5167.aux_sym_9420.AuxNs3074.aeval_eq_of_poly_lem_19 aux_sym_9449
      (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (p := 𝓑.table l l' a) (by omega)
    have aux_sym_5406 : 𝓑.t ^ (𝓑.d l + 𝓑.d l') = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
      rw [← pow_add]
      congr 1
      omega
    have aux_sym_4918 : aeval 𝓑.t⁻¹ (𝓑.polyDef_7 l l' a) =
        aeval 𝓑.t (𝓑.table l l' a) / 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) :=
      eq_div_of_mul_eq (pow_ne_zero _ aux_sym_9449) key
    rw [aux_sym_4918, aux_sym_5406]
    field_simp
  rw [Finset.sum_congr rfl fun a _ => h_step_12338 a, ← Finset.sum_div, ← 𝓑.mul_eq, pow_add]
  field_simp

private theorem AuxNs143.aux_lem_16540 (𝓑 : AuxNs143 F K) {n : ℕ} {h : ℝ} (l l' a : Fin (𝓑.m + 1))
    (hp : AuxNs3620 n h (𝓑.table l l' a)) (hd : 𝓑.d l + 𝓑.d l' ≤ n) :
    AuxNs3620 n h (𝓑.polyDef_7 l l' a) := by
  refine ⟨natDegree_reflect_le.trans (max_le (by omega) hp.1), fun j => ?_⟩
  rw [AuxNs143.polyDef_7, coeff_reflect]
  exact hp.2 _

omit [NumberField F] in
private theorem AuxNs143.alg_hom_eq_lem_381 (𝓑 : AuxNs143 F K) :
    ((𝓑.t ^ 2) • 𝓑.D) 𝓑.t⁻¹ = algebraMap F K (-1) := by
  have aux_sym_9449 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have h := 𝓑.D.leibniz_inv 𝓑.t
  rw [Derivation.smul_apply, h, 𝓑.fld_969, smul_eq_mul]
  simp only [map_neg, map_one, smul_eq_mul, mul_one]
  field_simp

omit [NumberField F] in
private theorem AuxNs143.aux_eq_lem_13645 (𝓑 : AuxNs143 F K) (a b : 𝓑.AuxNs73) :
    𝓑.t ^ 6 * 𝓑.aux_decl_280 a b = 𝓑.t ^ 2 * 𝓑.s a * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s b) -
      𝓑.t ^ 2 * 𝓑.s b * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s a) := by
  simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow,
    𝓑.fld_969, AuxNs143.aux_decl_280]
  ring

private def AuxNs143.polyFinsetAevalDef_2 (𝓑 : AuxNs143 F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : AuxNs3620 n (c * A) q) (h_step_24489 : ∀ l l' a, AuxNs3620 n (c * A) (𝓑.table l l' a))
    (aux_sym_2511 : ∀ i, 𝓑.auxDef_2544 n (c * A) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.optionDef_123 i)) :
    AuxNs1338 F K (𝓑.m + 1) n c A where
  x := 𝓑.t
  b l := 𝓑.ω l
  T := 𝓑.table
  δ := 𝓑.D
  ε := 1
  Q := q
  e i a := (aux_sym_2511 i).choose a ()
  indep := 𝓑.eq_zero_of_poly_aeval_lem_7
  mul_eq := 𝓑.mul_eq
  aux_sym_4523 := by rw [𝓑.fld_969, map_one]
  ε_eq := Or.inl rfl
  aux_sym_4877 := hq
  aux_sym_3761 i := by
    have h := (aux_sym_2511 i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    exact h
  fld_2535 := h_step_24489
  fld_1670 := hqs
  fld_760 i a := (aux_sym_2511 i).choose_spec.1 a ()

private def AuxNs143.derivationPolyFinsetDef_2 (𝓑 : AuxNs143 F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : AuxNs3620 n (c * A) q) (h_step_24489 : ∀ l l' a, AuxNs3620 n (c * A) (𝓑.polyDef_7 l l' a))
    (aux_sym_2511 : ∀ i, 𝓑.polyCoeffAevalDef_2 n (c * A) (fun _ : Unit => (1 : K))
      (aeval 𝓑.t⁻¹ q * 𝓑.optionDef_23 i)) :
    AuxNs1338 F K (𝓑.m + 1) n c A where
  x := 𝓑.t⁻¹
  b l := 𝓑.ω l / 𝓑.t ^ 𝓑.d l
  T := 𝓑.polyDef_7
  δ := (𝓑.t ^ 2) • 𝓑.D
  ε := -1
  Q := q
  e i a := (aux_sym_2511 i).choose a ()
  indep := 𝓑.eq_zero_of_poly_aeval_lem_2
  mul_eq := 𝓑.aeval_sum_lem_11
  aux_sym_4523 := 𝓑.alg_hom_eq_lem_381
  ε_eq := Or.inr rfl
  aux_sym_4877 := hq
  aux_sym_3761 i := by
    have h := (aux_sym_2511 i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    rw [← h]
    cases i <;> simp [AuxNs143.optionDef_23, Derivation.smul_apply, smul_eq_mul]
  fld_2535 := h_step_24489
  fld_1670 := hqs
  fld_760 i a := (aux_sym_2511 i).choose_spec.1 a ()

end Instances

private theorem aux_le_lem_2329 (G : ℕ → ℕ) (hG : aux_sym_8606 G) {g M : ℕ} (hg : 1 ≤ g) (hM : M ≤ g) :
    aux_sym_4046 M (G g) (G g) + 1 ≤ G^[2] g := by
  have h2 : G^[2] g = G (G g) := rfl
  rw [h2, aux_sym_4046]
  set B := G g with hB
  have hgB : (g + 2) ^ (g + 2) ≤ B := hG.2 g
  have h_step_19903 : 27 ≤ B := by
    have h1 : 3 ^ 3 ≤ 3 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ (g + 2) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    have : (3 : ℕ) ^ 3 = 27 := by norm_num
    omega
  have h_step_2978 : g ≤ B := by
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

private theorem aux_le_lem_5562 (G : ℕ → ℕ) (hG : aux_sym_8606 G) {g Z : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (aux_sym_5944 : Z + 1 ≤ G^[2] g) :
    (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A) ≤ (G^[3] g : ℝ) * A := by
  have h3 : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
  set G2 := G^[2] g
  have aux_sym_1276 : (Z + 2) ^ (Z + 2) * (Z + 1) ≤ G^[3] g := by
    rw [h3]
    calc (Z + 2) ^ (Z + 2) * (Z + 1) ≤ (Z + 2) ^ (Z + 2) * (Z + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (Z + 2) ^ (Z + 3) := by rw [← pow_succ]
      _ ≤ (G2 + 2) ^ (Z + 3) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G2 + 2) ^ (G2 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G G2 := hG.2 G2
  have h_step_31322 : (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1) ≤ (G^[3] g : ℝ) := by
    exact_mod_cast aux_sym_1276
  have hpos : (0 : ℝ) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) := by positivity
  have h_step_8684 : 1 + (Z : ℝ) * A ≤ ((Z : ℝ) + 1) * A := by nlinarith
  calc (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A)
      ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (((Z : ℝ) + 1) * A) := mul_le_mul_of_nonneg_left h_step_8684 hpos
    _ = ((((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1)) * A := by ring
    _ ≤ (G^[3] g : ℝ) * A := mul_le_mul_of_nonneg_right h_step_31322 (by linarith)

private theorem AuxNs6824.aux_sym_313 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {x : K} {M : ℕ} {b : Fin M → K} {n : ℕ} {h : ℝ} {f : K}
    (hf : AuxNs6824 F x b n h (fun _ : Unit => (1 : K)) f) :
    ∃ p : Fin M → F[X], (∀ a, AuxNs3620 n h (p a)) ∧ f = ∑ a, aeval x (p a) * b a := by
  obtain ⟨c, hc, rfl⟩ := hf
  exact ⟨fun a => c a (), fun a => hc a (), by simp⟩

public theorem aux_lem_32057 : auxDef_11898 := by
  intro h_step_27164 h_step_35176 hS G hG hCD F K _ _ _ _ 𝓑 P y g H hs a b
  have hH : 0 ≤ H := by
    refine le_trans ?_ hs.height_le
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => aux_sym_6339 _
  have hA : (1 : ℝ) ≤ 1 + H := by linarith
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hs.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]; exact hs.degree.1
  have hg : 1 ≤ g := le_trans (Nat.le_add_left 1 _) hm
  have h_step_2695 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ h_step_2695
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have aux_sym_4939 : (1 : ℝ) ≤ (G g : ℝ) := by exact_mod_cast (by omega : 1 ≤ G g)
  obtain ⟨q, q', hq, hq', h_step_8192, h_step_32437, hqc, aux_sym_2511, aux_sym_4336⟩ := hCD F K 𝓑 P y g H hs
  have hsq : AuxNs3620 (G g) (G g * (1 + H)) q := ⟨h_step_8192, fun j => (hqc j).1⟩
  have h_step_12763 : AuxNs3620 (G g) (G g * (1 + H)) q' := ⟨h_step_32437, fun j => (hqc j).2⟩
  have h_step_789 : H ≤ (G g : ℝ) * (1 + H) := by nlinarith
  have h_step_24489 : ∀ l l' a, AuxNs3620 (G g) (G g * (1 + H)) (𝓑.table l l' a) := by
    intro l l' a
    refine ⟨?_, fun j => (hs.table l l' a j).trans h_step_789⟩
    by_cases h0 : 𝓑.table l l' a = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := 𝓑.poly_fld_10 l l' a h0
      have := hs.aux_sym_1636 l; have := hs.aux_sym_1636 l'
      omega
  have h_step_39397 : ∀ l l' a, AuxNs3620 (G g) (G g * (1 + H)) (𝓑.polyDef_7 l l' a) := by
    intro l l' a
    refine 𝓑.aux_lem_16540 l l' a (h_step_24489 l l' a) ?_
    have := hs.aux_sym_1636 l; have := hs.aux_sym_1636 l'
    omega
  set 𝓒 := 𝓑.polyFinsetAevalDef_2 (G g) (G g) (1 + H) q hq hsq h_step_24489 (fun i => (aux_sym_2511 i).1) with h_step_3843
  set h_step_27646 := 𝓑.derivationPolyFinsetDef_2 (G g) (G g) (1 + H) q' hq' h_step_12763 h_step_39397 (fun i => (aux_sym_2511 i).2)
    with h_step_6889
  set Z := aux_sym_4046 (𝓑.m + 1) (G g) (G g) with aux_sym_5944
  have h_step_43784 : Z + 1 ≤ G^[2] g := aux_le_lem_2329 G hG hg hm
  have h_step_52626 : Z ≤ G^[3] g := by
    have := (h_step_27164 G hG).2.2.2.1 2 3 g g (by norm_num) le_rfl
    omega
  have hC := aux_le_lem_5562 G hG hA h_step_43784
  have hM : 0 < 𝓑.m + 1 := Nat.succ_pos _
  obtain ⟨fa, aux_sym_8343, hfa'⟩ := AuxNs6824.aux_sym_313 (aux_sym_4336 a).1
  obtain ⟨fb, hfb, h_step_5610⟩ := AuxNs6824.aux_sym_313 (aux_sym_4336 b).1
  obtain ⟨ga, hga, h_step_48195⟩ := AuxNs6824.aux_sym_313 (aux_sym_4336 a).2
  obtain ⟨gb, hgb, h_step_502⟩ := AuxNs6824.aux_sym_313 (aux_sym_4336 b).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (𝓒.of_poly_aeval_lem_8 hS hA hM (𝓑.s a) fa hfa' aux_sym_8343 (h_step_35176 F K 𝓑 P y g H hs a b).1).mono h_step_52626 hC
  · exact (h_step_27646.of_poly_aeval_lem_8 hS hA hM (𝓑.t ^ 2 * 𝓑.s a) ga h_step_48195 hga
      (h_step_35176 F K 𝓑 P y g H hs a b).2.1).mono h_step_52626 hC
  · exact (𝓒.of_poly_aeval_lem_14 hS hA hM (𝓑.s a) (𝓑.s b) fa fb hfa' h_step_5610 aux_sym_8343 hfb
      (h_step_35176 F K 𝓑 P y g H hs a b).2.2.1).mono h_step_52626 hC
  · rw [𝓑.aux_eq_lem_13645 a b]
    have h4 := (h_step_35176 F K 𝓑 P y g H hs a b).2.2.2
    rw [𝓑.aux_eq_lem_13645 a b] at h4
    exact (h_step_27646.of_poly_aeval_lem_14 hS hA hM (𝓑.t ^ 2 * 𝓑.s a) (𝓑.t ^ 2 * 𝓑.s b) ga gb h_step_48195 h_step_502 hga hgb
      h4).mono h_step_52626 hC

end AuxNs3019.AuxNs6255
