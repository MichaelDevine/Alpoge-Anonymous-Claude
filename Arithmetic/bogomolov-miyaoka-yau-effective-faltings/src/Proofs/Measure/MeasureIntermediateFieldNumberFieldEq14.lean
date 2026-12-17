import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs5120

theorem laurent_eq_lem_9 {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, laurent_alg_hom_eq_lem_28]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def ringHomDef {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (aux_sym_1531 : Derivation F L M) : Derivation ℤ L M where
  toFun := aux_sym_1531
  map_add' := aux_sym_1531.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (aux_sym_1531 x)
    exact (map_zsmul aux_sym_1531 n x).trans h1.symm
  map_one_eq_zero' := aux_sym_1531.map_one_eq_zero
  leibniz' := aux_sym_1531.leibniz

theorem eq_of_derivation_lem_64 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (aux_sym_1531 : Derivation F L M) (f : L) :
    ringHomDef aux_sym_1531 f = aux_sym_1531 f := rfl

theorem eq_of_laurent_subalgebra_lem_2 {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) :
    aux_sym_5167.aux_sym_7962.aux_sym_383 A F = A := by
  have : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y; ext n; simp
  simp only [aux_sym_5167.aux_sym_7962.aux_sym_383, this, Set.image_id]
  exact Algebra.adjoin_eq _

theorem aux_lt_lem_218 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (O : ValuationSubring F⸨X⸩)
    (hO : ∀ c, algebraMap F F⸨X⸩ c ∈ O ↔ w c ≤ 1) (a : F) (ha : w a < 1) :
    O.valuation (algebraMap F F⸨X⸩ a) < 1 := by
  refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO a).2 ha.le)) fun h1 => ?_
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  have hinv : algebraMap F F⸨X⸩ a⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ (w.pos ha0)] at h2
  linarith

end AuxNs5120

theorem aux_lem_1892 : auxDef_13065 := by
  intro h_step_9284 aux_sym_4696 aux_sym_8060 gen red aux_sym_10181 aux_sym_3187 aux_sym_9816 sum F _ _ e R G N a b p hN hR h_step_46016 hb hab hp aux_sym_5417
  set G' := G.map (Int.castRingHom F) with hG'
  obtain ⟨K, _, _, x, y, h_step_35776⟩ := aux_sym_4696 F G'
  have h_step_52168 : AuxNs168 (e + 1) G' := h_step_46016 F (by exact_mod_cast hN)
  have hgen : auxDef_11259 F K (e + 1) := gen F K (e + 1) G' x y h_step_52168 h_step_35776
  have hb2 : b ^ 2 = G'.eval a := by
    rw [hab, Polynomial.aeval_def, hG', Polynomial.eval_map, algebraMap_int_eq]
  obtain ⟨j, hj⟩ := aux_sym_8060 F K G' x y h_step_52168.1 h_step_52168.2.1 (by rw [h_step_52168.2.2.1]; omega) h_step_35776 a b hb hb2
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, h_step_23599⟩ := h_step_9284.aux_sym_8699 F K (e + 1) j (Nat.succ_pos e) hgen ht
  refine ⟨regularOff_2 j, hpc,
    fun w h_step_35341 hws => h_step_23599 w hws (red F K (e + 1) G N x y w h_step_46016 h_step_35341 h_step_35776), fun h hle => ?_⟩
  rw [AuxNs5120.eq_of_laurent_subalgebra_lem_2] at hle
  have aux_sym_7472 : ∀ f : K, j f ∈ Subfield.closure (regularOff_2 j : Set F⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (h_step_9284.aux_sym_7455 F K (e + 1) j hgen ht).2.2 f
    have h1 : j c ∈ regularOff_2 j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ regularOff_2 j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have hjc : j c ≠ 0 := (map_ne_zero j).mpr hc0
    have : j f = j (c * f) / j c := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have aux_sym_446 : Subfield.closure {j x, j y} ≤ Subfield.closure (regularOff_2 j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [aux_sym_7472 x, aux_sym_7472 y]
  obtain ⟨aux_sym_1531, hD0⟩ := aux_sym_10181 F
  have h_step_14152 : AuxNs5120.ringHomDef aux_sym_1531 (j x) = 1 := by
    rw [AuxNs5120.eq_of_derivation_lem_64, hD0, hj.1, AuxNs5120.laurent_eq_lem_9]
  have hY : j y ≠ 0 := by
    intro h0
    have := hj.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have h_step_33477 : j y ^ 2 = G.eval₂ (Int.castRingHom F⸨X⸩) (j x) := by
    rw [← map_pow, h_step_35776.2.1, ← Polynomial.aeval_algHom_apply, hG', Polynomial.aeval_def,
      Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have h_step_23320 : ∀ q : F[X], q.natDegree + 1 ≤ e + 1 →
      IsPluriform2 1 (regularOff_2 j) (j (aeval x q / y)) ∧
        (j (aeval x q / y)).coeff 0 = q.eval a / b :=
    fun q hq => aux_sym_3187 F K (e + 1) G' q x y a b j h_step_52168 h_step_35776 hgen hj hq
  let η : InfinitePlace F → F⸨X⸩ := fun v => j (aeval x (p v) / y)
  let h_step_44334 : FinitePlace F → F[X] := fun v => if v a < 1 then C (R : F) else C (R : F) * X ^ e
  let θ : FinitePlace F → F⸨X⸩ := fun v => j (aeval x (h_step_44334 v) / y)
  have h_step_49406 : ∀ v, (h_step_44334 v).natDegree + 1 ≤ e + 1 := by
    intro v
    simp only [h_step_44334]
    split_ifs
    · simp
    · have := Polynomial.natDegree_C_mul_X_pow_le (R : F) e
      omega
  have h_step_54337 : ∀ v, (θ v).coeff 0 = R * (if v a < 1 then 1 else a ^ e) / b := by
    intro v
    rw [(h_step_23320 _ (h_step_49406 v)).2]
    simp only [h_step_44334]
    split_ifs <;> simp
  have hη : ∀ v, IsPluriform2 1 (regularOff_2 j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → HasUnitMass2 1 (regularOff_2 j) (η v) σ := by
    intro v
    obtain ⟨aux_sym_8921, aux_sym_8036, hm⟩ := hp v
    have hq : (p v).natDegree + 1 ≤ e + 1 := by omega
    obtain ⟨h1, h2⟩ := h_step_23320 _ hq
    refine ⟨h1, by rw [h2]; exact div_ne_zero aux_sym_8036 hb, fun σ hσ => ?_⟩
    apply aux_sym_9816 F K (e + 1) G' (p v) x y a b j h_step_52168 h_step_35776 hgen hj hq σ
    rw [hG', Polynomial.map_map, RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ)]
    exact hm σ hσ
  have hθ : ∀ v : FinitePlace F, IsPluriform2 1 (regularOff_2 j) (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧
      auxDef_13581 1 (regularOff_2 j) (θ v) v.1 := by
    intro v
    refine ⟨(h_step_23320 _ (h_step_49406 v)).1, ?_, fun O hO => ?_⟩
    · rw [h_step_54337]
      have hR' : (R : F) ≠ 0 := by exact_mod_cast hR
      split_ifs with aux_sym_6589
      · simpa using div_ne_zero hR' hb
      · have ha : a ≠ 0 := by
          rintro rfl
          exact aux_sym_6589 (by simp)
        exact div_ne_zero (mul_ne_zero hR' (pow_ne_zero _ ha)) hb
    · obtain ⟨aux_sym_2961, aux_sym_7560⟩ := aux_sym_5417 F⸨X⸩ (AuxNs5120.ringHomDef aux_sym_1531) O (j x) (j y) hY h_step_33477
      simp only [pow_one]
      by_cases aux_sym_6589 : v a < 1
      · obtain ⟨u, hu, aux_sym_1515⟩ := aux_sym_7560 (AuxNs5120.aux_lt_lem_218 v.1 O hO a aux_sym_6589)
        refine ⟨u, aux_sym_446 hu, ?_⟩
        rw [h_step_14152, mul_one, AuxNs5120.eq_of_derivation_lem_64, hD0] at aux_sym_1515
        convert aux_sym_1515 using 2
        simp [θ, h_step_44334, aux_sym_6589]
      · obtain ⟨u, hu, aux_sym_1515⟩ := aux_sym_2961
        refine ⟨u, aux_sym_446 hu, ?_⟩
        rw [h_step_14152, mul_one, AuxNs5120.eq_of_derivation_lem_64, hD0] at aux_sym_1515
        convert aux_sym_1515 using 2
        simp [θ, h_step_44334, aux_sym_6589]
  obtain ⟨hfin, hsum⟩ := sum F a b e R (fun v => (θ v).coeff 0) hb hR h_step_54337
  have key := hle η θ hη hθ hfin
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hq : (p v).natDegree + 1 ≤ e + 1 := by have := (hp v).1; omega
    rw [(h_step_23320 _ hq).2, map_div₀, Real.log_div (InfinitePlace.pos_iff.2 (hp v).2.1).ne'
      (InfinitePlace.pos_iff.2 hb).ne']
  have e2 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v b) - e * log⁺ (v a)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e2]
  rw [e1] at key
  linarith

end aux_sym_5167.aux_sym_7962.AuxNs1254
