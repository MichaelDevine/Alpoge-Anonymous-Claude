import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.PolynomialRings.AbelianHeightsNs186MatrixLinearEq
import Proofs.WittSubspace.AbelianHeightsNs186WittSubspaceMem
import Proofs.ArtinGalois.AbelianHeightsNs186ArtinGalois256

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Height

namespace Arithmetic2.WittSubspaceNs904.AbelianHeightsNs186

theorem abelian_heights_ne_zero_lem_206 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ArtinGaloisNs80 k K} {Δ : PolynomialRingsNs1372 Y} {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (h : Δ.IsFinPlaceEqZeroPred m τ f) : f 0 ≠ 0 := by
  intro h0
  exact h.2.1.1 (by simp [power_2, h0])

theorem discr_abs_le_lem_22 (E : Type) [Field E] [NumberField E] : 0 ≤ Real.log |(discr E : ℝ)| := by
  apply Real.log_nonneg
  have := discr_ne_zero E
  exact_mod_cast Int.one_le_abs this

end Arithmetic2.WittSubspaceNs904.AbelianHeightsNs186

namespace Arithmetic2.WittSubspaceNs904

open AbelianHeightsNs186 WittSubspaceNs894

theorem abelian_heights_ne_zero_lem_226 : IsPolynomialRingsEqPred140 := by
  intro norm_lt_of_prime_lem h_step_hyp_24802 alg rel abs_exists_lem_226 k K _ _ _ _ Y Δ p m e τ f q c hk h_step_hyp_26934 hc hq
  classical
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := abelian_heights_ne_zero_lem_206 h_step_hyp_26934
  obtain ⟨r, t, ht⟩ := artin_galois_exists_lem_998 hk
  obtain ⟨PolynomialRingsNs712, MatrixLinearNs1222, h_ne_zero_hyp_1506, hrel⟩ := rel k K Y Δ p m r τ f t hk ht h_step_hyp_26934
  let h_step_hyp_47238 : Finset K := PolynomialRingsNs712 ∪ PolynomialRingsNs712.image (·⁻¹) ∪ MatrixLinearNs1222 ∪ Finset.univ.image (fun i => (Y.x i)⁻¹)
  obtain ⟨CoreArithmeticNs3954, g1, val_fld_2938, h_step_hyp_56184, matrix_linear_exists_lem_288⟩ := h_step_hyp_24802 k K Y h_step_hyp_47238
  refine ⟨CoreArithmeticNs3954 * q 0, g1 + e, val_fld_2938.mul (hq 0).1, ?_, ?_⟩
  · rw [map_mul, (hq 0).2]
    exact mul_ne_zero h_step_hyp_56184 (mul_ne_zero hc core_arithmetic_eq_zero_lem_46)
  intro F _ _ T hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have h_eq_hyp_1298 := artin_galois_prop_lem_256 hk hF
  obtain ⟨r', t', ht'⟩ := artin_galois_exists_lem_998 h_eq_hyp_1298
  obtain ⟨h, IsMatrixLinearExistsPred476, infPlaceFinPlaceDiscrDef, hA⟩ := alg F (Fin r') t' (T ∪ Finset.univ.image (fun i => algebraMap k F (t i)))
    (fun a _ => artin_galois_prop_lem_2 ht' a)
  choose ArtinGaloisNs842 h_mem_hyp_258 using hrel
  let B : ℕ → ℝ := fun d => max IsMatrixLinearExistsPred476 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (ArtinGaloisNs842 d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ MatrixLinearNs1222} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := abs_exists_lem_226 F ι r' t' C h_eq_hyp_1298 ht'
  have h_step_hyp_51940 : ∀ i : Fin p, f i.succ / f 0 ∈ MatrixLinearNs1222 := fun i => h_ne_zero_hyp_1506 i.succ
  refine (hfin.image (fun σ i => σ (Sum.inl ⟨f i.succ / f 0, h_step_hyp_51940 i⟩))).subset ?_
  rintro v ⟨y, hyp, h_tendsto_hyp_40, h_step_hyp_56058, core_arithmetic_eq_lem_15176⟩
  rw [map_mul] at h_tendsto_hyp_40
  have h_ne_zero_hyp_878 : aeval y CoreArithmeticNs3954 ≠ 0 := left_ne_zero_of_mul h_tendsto_hyp_40
  have h_step_hyp_15286 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul h_tendsto_hyp_40
  obtain ⟨s, h_sum_hyp_338, hsk, hsx⟩ := matrix_linear_exists_lem_288 F y hyp h_ne_zero_hyp_878
  have hy0 : y 0 ≠ 0 := by
    intro h0
    apply hyp.1
    funext i
    rw [(hsx i).2, h0, zero_mul, Pi.zero_apply]
  have h_mem_hyp_3442 : ∀ a ∈ PolynomialRingsNs712, a ∈ s.A ∧ a⁻¹ ∈ s.A := fun a ha =>
    ⟨h_sum_hyp_338 a (by simp [h_step_hyp_47238, ha]), h_sum_hyp_338 _ (by
      simp only [h_step_hyp_47238, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))⟩
  have h_mem_hyp_1156 : ∀ a ∈ MatrixLinearNs1222, a ∈ s.A := fun a ha => h_sum_hyp_338 a (by simp [h_step_hyp_47238, ha])
  have h_step_hyp_54252 : ∀ i, (Y.x i)⁻¹ ∈ s.A := fun i => h_sum_hyp_338 _ (by simp [h_step_hyp_47238])
  have h_step_hyp_36240 : ∀ j, aeval y (q j) = y 0 ^ e * s.val (c * f j) := fun j => by
    rw [← (hq j).2]
    exact (polynomial_rings_mem_of_mvpoly_poly_lem_146 s hsk Y.x y hsx (hq j).1).2
  have h_mem_hyp_2904 : ∀ j, c * f j ∈ s.A := fun j => by
    rw [← (hq j).2]
    exact (polynomial_rings_mem_of_mvpoly_poly_lem_146 s hsk Y.x y hsx (hq j).1).1
  let σ : ι → F := fun
    | Sum.inl a => s.val a.1
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => algebraMap k F (t i)
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro E _ _ π hπ h_step_hyp_51366 h_step_hyp_13188 i
    have hL := discr_abs_le_lem_22 E
    set L := Real.log |(discr E : ℝ)|
    set d := finrank ℚ E
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := h_step_hyp_13188 (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ IsMatrixLinearExistsPred476 * (d + H) → X ≤ B d * (1 + L + H) := by
      intro X hX
      have h1 : IsMatrixLinearExistsPred476 * (d + H) ≤ max IsMatrixLinearExistsPred476 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + L + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right IsMatrixLinearExistsPred476 0)
      calc X ≤ max IsMatrixLinearExistsPred476 0 * (d + H) := hX.trans h1
        _ ≤ max IsMatrixLinearExistsPred476 0 * ((d + 1) * (1 + L + H)) := h3
        _ = B d * (1 + L + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image (fun i => algebraMap k F (t i)), a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + L + H) := fun a ha h_step_hyp_1744 =>
      hB _ (hA E π h_step_hyp_51366 hinv a (Set.mem_insert_of_mem _ ha) h_step_hyp_1744)
    have hBC : B d * (1 + L + H) ≤ C d * (1 + L + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have h_mem_hyp_502 : ∀ c ∈ T, c ∈ π.A := fun c hc => h_step_hyp_13188 (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := h_mem_hyp_258 d E (comp π s) (T.image π.val) rfl
        (fun a ha => polynomial_rings_eq_zero_lem_102 hπ (h_mem_hyp_3442 a ha).1 (h_mem_hyp_3442 a ha).2)
        (fun a ha => polynomial_rings_iff_lem_332.2 ⟨h_mem_hyp_1156 a ha, h_step_hyp_13188 (Sum.inl ⟨a, ha⟩)⟩) (polynomial_rings_mem_lem_474 hπ hsk)
        (fun w hw => witt_subspace_prop_of_fin_place_lem_16 norm_lt_of_prime_lem Δ s hπ y T hsk hsx hy0 h_step_hyp_54252 h_mem_hyp_502 h_step_hyp_56058 w
          (fun c hc => hw _ (Finset.mem_image_of_mem _ hc))) a ha
      simp only [polynomial_rings_mem_lem_616, hsk] at key
      have hS1 : ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) ≤ r * (B d * (1 + L + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (algebraMap k F (t i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (h_step_hyp_13188 (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + L + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (h_mem_hyp_502 c hc)
        simpa using this
      have hW : 1 + L ≤ 1 + L + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + L + H) := by nlinarith
      have hS : 0 ≤ 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val a)) ≤ ArtinGaloisNs842 d * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (ArtinGaloisNs842 d) 0 * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (ArtinGaloisNs842 d) 0 * ((1 + (r + T.card) * B d) * (1 + L + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (ArtinGaloisNs842 d) 0 * (1 + (r + T.card) * B d) * (1 + L + H) := by ring
        _ ≤ C d * (1 + L + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (h_step_hyp_13188 (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (h_step_hyp_13188 (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA E π h_step_hyp_51366 hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · funext i
    have h1 := core_arithmetic_eq_lem_15176 i
    rw [h_step_hyp_36240, h_step_hyp_36240] at h1
    have hmem : f i.succ / f 0 ∈ s.A := h_mem_hyp_1156 _ (h_step_hyp_51940 i)
    have h2 : c * f i.succ = c * f 0 * (f i.succ / f 0) := by field_simp
    rw [h2, artin_galois_mem_lem_24 s (h_mem_hyp_2904 0) hmem] at h1
    have coeff_ne_zero_of_val_lem : y 0 ^ e * s.val (c * f 0) ≠ 0 := by
      rw [← h_step_hyp_36240]
      exact h_step_hyp_15286
    exact mul_right_cancel₀ coeff_ne_zero_of_val_lem (by rw [h1]; ring)

end Arithmetic2.WittSubspaceNs904
