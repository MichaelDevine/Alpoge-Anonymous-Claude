import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
import Proofs.MvPolynomial.MvpolyMatrixRingHom6
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6091.R
open Matrix Complex Filter Topology aux_sym_9078.AuxNs6879
open aux_sym_9078.aux_sym_5475 (AuxNs14)
variable {g : ℕ}

theorem aux_eq_lem_8768 (l : ℕ) (τ : aux_sym_3628 g) (a : AuxStruct24 g) : aux_sym_3191 (2 * l) τ a = auxDef_12410 τ (((4 * l : ℕ) : ℂ)⁻¹ • aux_sym_7755 a) := by
  rw [← aux_eq_lem_7650, aux_sym_3191]; congr 1; ext i; push_cast; ring
theorem eventually_filter_mem_lem_5 : ∀ᶠ u in comap im atTop, u ∈ AuxNs14 := (eventually_gt_atTop (0 : ℝ)).comap im
theorem aux_lem_149 : (comap im atTop).NeBot := Filter.NeBot.comap_of_surj inferInstance im_surjective
theorem eq_of_complex_lem_1089 {f : ℂ → ℂ} {q : ℚ} (h : complexTendstoNhdsDef_5 f q) (n : ℕ) {a : ℂ} (H : ∀ u ∈ AuxNs14, f u = ex a * f (u + n)) :
    ∃ w : ℤ, a + q * n = w := by
  obtain ⟨c, hc, h⟩ := h
  have := aux_lem_149
  have h1 : Tendsto (fun u : ℂ => u + n) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have h2 := (h.comp h1).const_mul (ex (a + q * n))
  refine eq_of_complex_lem_160 (mul_right_cancel₀ hc ((tendsto_nhds_unique_of_eventuallyEq h2 h ?_).trans (one_mul c).symm))
  filter_upwards [eventually_filter_mem_lem_5] with u hu
  have := aux_ne_zero_lem_866 (q * n)
  rw [Function.comp, H u hu, mul_add, aux_lem_32162, aux_lem_32162]; field_simp

theorem aux_sym_10783 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) : primeComplexDef_16 := by
  rintro g M ⟨h_step_17156, ⟨𝒯, ⟨hM, -⟩, -⟩, -⟩ c₀ τ z R e l s₀ N s hl h_step_7713 - - hR aux_sym_6804 aux_sym_2720 hτ hz hN ha
  obtain ⟨N₀, h_step_12408⟩ : ∃ N₀, R.1 = 1 + N₀ := ⟨R.1 - 1, by abel⟩
  have hχ := aux_eq_lem_1797 l1 (N := 2) (Or.inl hR)
  rw [h_step_12408, add_sub_cancel_left] at aux_sym_6804 aux_sym_2720 ⊢
  have hH : ∀ u ∈ AuxNs14, ∀ n : ℕ, u + n ∈ AuxNs14 := fun u hu n => by simpa [AuxNs14] using hu
  have it : ∀ u ∈ AuxNs14, ∀ n : ℕ, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, auxDef_12410 (τ u) y =
      κ * auxDef_12410 (τ (u + (n * e : ℕ))) (y + (n : ℂ) • aux_sym_9701 N₀ *ᵥ y) := fun u hu n => by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ n ih =>
      obtain ⟨κ, hκ, h⟩ := ih
      obtain ⟨a, -, b, -⟩ := hτ _ (hH u hu (n * e))
      obtain ⟨κ', hκ', h'⟩ := aux_lem_12720 l1 aux_sym_1247 R a hχ
      refine ⟨κ * κ', mul_ne_zero hκ hκ', fun y => ?_⟩
      rw [h, h', ← b, mul_assoc, h_step_12408, map_add, map_one, add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec,
        ← map_mul, aux_sym_6804, map_zero, zero_mulVec, smul_zero, add_zero, Nat.cast_succ n, add_smul, one_smul, add_assoc y,
        add_assoc u]
      congr 4; push_cast; ring
  obtain ⟨j, hj⟩ := eq_of_complex_lem_1089 hz e (a := 0) fun u hu => by rw [aux_eq_lem_5043, one_mul, (hτ u hu).2.2.2]
  obtain ⟨M', rfl⟩ : ∃ M', M = 4 * M' := (Dvd.dvd.trans ⟨4, rfl⟩ h_step_17156 : 4 ∣ M)
  have h_step_17229 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have aux_sym_7333 : (M' : ℂ) ≠ 0 := by exact_mod_cast (by omega : M' ≠ 0)
  have := Fact.mk hl
  have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n a b h =>
    absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)
  have h2 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 two_pos (by omega)
  set W := s • N₀ - (-(2 * j)) • N with hW
  have key : ∀ a : AuxStruct24 g, ((aux_sym_251 (W *ᵥ a) a : ℤ) : ZMod l) = 0 := fun a => by
    obtain ⟨η, D, k, q, hD, hq, h_step_12366, b, t, ht, hQ⟩ := ha a
    set X := (4 : ℤ) • a + (2 * l : ℤ) • η with hX
    obtain ⟨w, hw⟩ := eq_of_complex_lem_1089 hq (2 * (4 * M') ^ 2 * l * e) (a := M' ^ 2 * aux_sym_251 (N₀ *ᵥ X) X / l) fun u hu => by
      obtain ⟨κ, hκ, h⟩ := it u hu (2 * (4 * M') ^ 2 * l)
      have AuxStruct54 := aux_sym_3970 l1 (hτ _ (hH u hu (2 * (4 * M') ^ 2 * l * e))).1
      have hy := aux_sym_3705 hM fun j => ((c₀ j : ℕ) : ℤ)
      have e1 : ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • aux_sym_9701 N₀ *ᵥ (((4 * l : ℕ) : ℂ)⁻¹ • aux_sym_7755 X) =
          (2 : ℂ) • ((4 * M' ^ 2 : ℕ) : ℂ) • aux_sym_7755 (N₀ *ᵥ X) := by
        rw [mulVec_smul, eq_of_matrix_lem_315, smul_smul, smul_smul]; congr 1; push_cast; field_simp
      have e2 : ∀ y : aux_sym_6975 g → ℂ, ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • y =
          (2 * (4 * M' : ℕ) : ℂ) • (l : ℂ) • ((4 * M' : ℕ) : ℂ) • y := fun y => by
        rw [smul_smul, smul_smul]; congr 1; push_cast; ring
      simp only [aux_decl_215, aux_eq_lem_8768, aux_eq_lem_4366]
      rw [h, h, mul_div_mul_left _ _ hκ, e1, AuxStruct54.aux_decl_825 (complex_mem_lem_73 _ (aux_mem_lem_2402 _)), e2,
        AuxStruct54.aux_sym_5201 hy (complex_mem_lem_73 l (mem_of_matrix_complex_lem_14 _ hy)), mul_div_assoc, aux_eq_lem_3684, aux_eq_lem_3091, aux_sym_165, eq_of_matrix_lem_315, aux_eq_lem_15892]
      congr 2
      rw [aux_sym_251]; generalize (N₀ *ᵥ X) ⬝ᵥ _ = p
      push_cast; field_simp
    have h_step_37461 : (D : ℂ) * q = k * s₀ := by exact_mod_cast h_step_12366
    have e1 : D * M' ^ 2 * aux_sym_251 (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j = D * l * w := by
      have : (D * M' ^ 2 * aux_sym_251 (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j : ℂ) = D * l * w := by
        push_cast at hw; field_simp at hw
        linear_combination D * hw - 32 * M' ^ 2 * l ^ 2 * k * hj - 32 * M' ^ 2 * l ^ 2 * e * h_step_37461
      exact_mod_cast this
    have e2 : t * M' ^ 2 * (s * aux_sym_251 (N₀ *ᵥ X) X + 32 * j * aux_sym_251 (N *ᵥ a) a) = l * (w * t * s - 32 * M' ^ 2 * j * b) :=
      mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0) (by
        linear_combination t * s * e1 - 32 * M' ^ 2 * j * hQ)
    have aux_sym_7858 := congrArg (Int.cast : ℤ → ZMod l) e2
    have aux_sym_755 : ((aux_sym_251 (N₀ *ᵥ X) X : ℤ) : ZMod l) = 16 * aux_sym_251 (N₀ *ᵥ a) a := by
      simp only [hX, aux_sym_251, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat]
      ring
    have aux_sym_6595 : aux_sym_251 (W *ᵥ a) a = s * aux_sym_251 (N₀ *ᵥ a) a + 2 * j * aux_sym_251 (N *ᵥ a) a := by
      simp only [hW, aux_sym_251, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat, Int.cast_pow, aux_sym_755,
      zero_mul] at aux_sym_7858
    have ht' : (t : ZMod l) ≠ 0 := fun h => ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht' (pow_ne_zero 2 (nz M' (by omega) (by omega))))
      (pow_ne_zero 4 h2)) ?_
    rw [aux_sym_6595]; push_cast; linear_combination aux_sym_7858
  set S := Wᵀ * J (Fin g) ℤ with hS
  have s1 : ∀ a : AuxStruct24 g, ((a ⬝ᵥ S *ᵥ a : ℤ) : ZMod l) = 0 := fun a => by
    rw [← key a, aux_sym_251, hS, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s2 : S - Sᵀ = (2 * j) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) := by
    have : N₀ᵀ * J (Fin g) ℤ = -(J (Fin g) ℤ * N₀) := eq_neg_of_add_eq_zero_left aux_sym_2720
    simp only [hS, hW, transpose_mul, transpose_transpose, J_transpose, transpose_sub, transpose_smul, sub_mul,
      smul_mul_assoc, neg_mul, mul_neg, neg_neg, transpose_neg, this]
    module
  have aux_sym_7098 : aux_sym_7793 l S = 0 := by
    ext i i'
    have a1 := s1 (Pi.single i 1)
    have a2 := s1 (Pi.single i' 1)
    have a3 := s1 (Pi.single i 1 + Pi.single i' 1)
    have aux_sym_6438 := congrArg (Int.cast : ℤ → ZMod l) (congrFun (congrFun s2 i) i')
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hN i i')] at aux_sym_6438
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul, col_apply,
      Int.cast_add, Matrix.sub_apply, transpose_apply, Int.cast_sub] at a1 a2 a3 aux_sym_6438
    refine mul_left_cancel₀ h2 ?_
    rw [aux_eq_lem_10146, Matrix.zero_apply]
    linear_combination a3 - a1 - a2 + aux_sym_6438
  refine ⟨-(2 * j), fun i i' => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  have aux_sym_9858 : aux_sym_7793 l (S * J (Fin g) ℤ) = 0 := by rw [map_mul, aux_sym_7098, zero_mul]
  rw [hS, mul_assoc, J_squared, mul_neg, mul_one, map_neg, neg_eq_zero] at aux_sym_9858
  exact congrFun (congrFun aux_sym_9858 i') i

end aux_sym_9078.aux_sym_6091.R
