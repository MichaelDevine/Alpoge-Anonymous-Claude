import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

theorem aux_mem_lem_71 {K : Type} [Field K] (P : ValuationSubring K) (a : K) (m : ℕ)
    (hm : m ≠ 0) (ha : a ^ m ∈ P) : a ∈ P := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rwa [map_pow, pow_le_one_iff hm] at ha

theorem alg_hom_of_intermediate_field_aeval_lem {κ K K' : Type} [Field κ] [Field K] [Field K'] [Algebra κ K]
    [Algebra K K'] [Algebra κ K'] [IsScalarTower κ K K'] (G : κ[X]) (x y f : K) (w : K') (n : ℕ)
    (hn : 0 < n) (hxy : IntermediateField.adjoin κ {x, y} = ⊤) (hy : y ^ 2 = aeval x G)
    (hw : w ^ n = algebraMap K K' f) (hgen : K⟮w⟯ = ⊤) :
    FiniteDimensional κ⟮algebraMap K K' x⟯ K' := by
  set ι : K →ₐ[κ] K' := IsScalarTower.toAlgHom κ K K' with hι
  set φ := algebraMap K K' x with hφ
  set E := κ⟮φ⟯ with hE
  have h_step_41144 : φ ∈ E := IntermediateField.mem_adjoin_simple_self κ φ
  have h_step_9515 : ι x = φ := rfl
  have h_step_221 : ι y = algebraMap K K' y := rfl
  have hyI : IsIntegral E (algebraMap K K' y) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have h1 : algebraMap E K' (aeval (⟨φ, h_step_41144⟩ : E) G) = aeval φ G := by
      rw [IntermediateField.algebraMap_apply]
      exact (aeval_algHom_apply E.val (⟨φ, h_step_41144⟩ : E) G).symm
    have h2 : algebraMap K K' y ^ 2 = aeval φ G := by
      rw [← h_step_221, ← map_pow, hy, ← aeval_algHom_apply, h_step_9515]
    rw [h2, ← h1]
    exact isIntegral_algebraMap
  have aux_sym_5060 : ∀ z : K, algebraMap K K' z ∈ IntermediateField.adjoin κ {φ, algebraMap K K' y} := by
    intro z
    have hz : z ∈ IntermediateField.adjoin κ {x, y} := hxy ▸ IntermediateField.mem_top
    have h3 : ι z ∈ (IntermediateField.adjoin κ {x, y}).map ι := ⟨z, hz, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_pair, h_step_9515, h_step_221] at h3
  have hfI : IsIntegral E (algebraMap K K' f) := by
    have h_step_34680 := IntermediateField.adjoin.finiteDimensional hyI
    have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
        (E⟮algebraMap K K' y⟯).restrictScalars κ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact IntermediateField.algebraMap_mem _ (⟨φ, h_step_41144⟩ : E)
      · exact IntermediateField.mem_adjoin_simple_self E _
    have hm : algebraMap K K' f ∈ E⟮algebraMap K K' y⟯ := hle (aux_sym_5060 f)
    have h4 : IsIntegral E (⟨_, hm⟩ : E⟮algebraMap K K' y⟯) := IsIntegral.of_finite E _
    exact IntermediateField.isIntegral_iff.1 h4
  have hwI : IsIntegral E w := IsIntegral.of_pow hn (hw ▸ hfI)
  have hfd : FiniteDimensional E E⟮algebraMap K K' y, w⟯ :=
    IntermediateField.finiteDimensional_adjoin_pair hyI hwI
  have aux_sym_3246 : ∀ z : K', z ∈ E⟮algebraMap K K' y, w⟯ := by
    let M : IntermediateField K K' :=
      ((E⟮algebraMap K K' y, w⟯).restrictScalars κ).toSubfield.toIntermediateField (fun z => by
        have hle : IntermediateField.adjoin κ {φ, algebraMap K K' y} ≤
            (E⟮algebraMap K K' y, w⟯).restrictScalars κ := by
          rw [IntermediateField.adjoin_le_iff]
          rintro u (rfl | rfl)
          · exact IntermediateField.algebraMap_mem _ (⟨φ, h_step_41144⟩ : E)
          · exact IntermediateField.subset_adjoin E _ (by simp)
        exact hle (aux_sym_5060 z))
    have h_step_43837 : w ∈ M := IntermediateField.subset_adjoin E _ (by simp)
    have hle : K⟮w⟯ ≤ M := IntermediateField.adjoin_simple_le_iff.2 h_step_43837
    intro z
    have hz : z ∈ M := hle (hgen ▸ IntermediateField.mem_top)
    exact hz
  have htop : E⟮algebraMap K K' y, w⟯ = ⊤ := eq_top_iff.2 fun z _ => aux_sym_3246 z
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem aux_lem_21768 : auxDef_6165 := by
  intro b aux_sym_1096 aux_sym_5695 aux_sym_10783 aux_sym_4790 κ K K' _ _ _ _ _ _ _ n t x y h_step_31583 hn hnd hH
  have aux_sym_10106 : (6 : κ) ≠ 0 := left_ne_zero_of_mul hnd
  have ht : t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 := right_ne_zero_of_mul hnd
  have hK : auxDef_11259 κ K 2 := b.fld_1408 κ K 2 (aux_sym_104 t) x y ((b.fld_930 κ t aux_sym_10106).1 ht) hH
  obtain ⟨⟨i, j, aux_sym_2075, hoff⟩, q, ⟨s, hs⟩, aux_sym_2439, aux_sym_1386⟩ := aux_sym_4790 κ K t x y hnd hH
  set f := AuxNs334 (algebraMap κ K t) x y with hf
  have aux_sym_1930 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨hi1, -, -, hif, aux_sym_4852, h_step_6815, h_step_17045⟩ := aux_sym_2075
    have aux_sym_706 : f ≠ 0 := by
      intro h0
      rw [h0, map_zero, HahnSeries.order_zero] at hif
      norm_num at hif
    intro d h hd hdn heq
    have aux_sym_8602 : h ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at heq
      exact aux_sym_706 (pow_eq_zero_iff (by omega) |>.1 heq.symm)
    have h_step_26621 : ∀ l : K →ₐ[κ] κ⸨X⸩, (2 * n : ℕ) * (l h).order = (2 * d : ℕ) * (l f).order := by
      intro l
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← HahnSeries.order_pow, ← HahnSeries.order_pow, ← map_pow,
        ← map_pow, heq]
    have h_step_54552 := h_step_26621 j
    have h_step_36207 := h_step_26621 i
    rw [aux_sym_4852] at h_step_54552
    rw [hif] at h_step_36207
    push_cast at h_step_54552 h_step_36207
    set aux_sym_5577 := (j h).order
    set aux_sym_4208 := (i h).order
    have hnz : (0 : ℤ) < n := by exact_mod_cast aux_sym_1930
    have h_step_24935 : (0 : ℤ) < d := by exact_mod_cast hd
    have h_step_16187 : (d : ℤ) < n := by exact_mod_cast hdn
    have h_step_14544 : (n : ℤ) * aux_sym_5577 = -4 * d := by linarith
    have h_step_55182 : (n : ℤ) * aux_sym_4208 = 4 * d := by linarith
    have hsum : aux_sym_4208 = -aux_sym_5577 := by
      have : (n : ℤ) * (aux_sym_4208 + aux_sym_5577) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · omega
      · omega
    have hneg : aux_sym_5577 < 0 := by nlinarith
    have hgt : -4 < aux_sym_5577 := by nlinarith
    have hPf : ∀ P : ValuationSubring K, (∀ a, algebraMap κ K a ∈ P) → (∃ y ∈ P, (i y).order < 0) →
        (∃ y ∈ P, (j y).order < 0) → h ∈ P ∧ h⁻¹ ∈ P := by
      intro P hP hPi h_step_48230
      refine ⟨aux_mem_lem_71 P h (2 * n) (by omega) ?_,
        aux_mem_lem_71 P h⁻¹ (2 * n) (by omega) ?_⟩
      · rw [heq]; exact P.pow_mem (h_step_6815 P hP hPi h_step_48230) _
      · rw [inv_pow, heq, ← inv_pow]; exact P.pow_mem (h_step_17045 P hP hPi h_step_48230) _
    have hPL := (b.aux_sym_2113 κ K 2 i hK hi1).2
    have h_step_37829 : laurentAlgHomDef_5 j h := by
      intro P hP h_step_48230
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact (hPf P hP hPi h_step_48230).1
      · push Not at hPi
        exact hPL P hP hPi h (by omega)
    obtain ⟨h1, h2⟩ := hoff h h_step_37829
    have h3 : aux_sym_5577 = -3 := by omega
    have hg : laurentAlgHomDef_5 j (f * h⁻¹) := by
      intro P hP h_step_48230
      by_cases hPi : ∃ z ∈ P, (i z).order < 0
      · exact mul_mem (h_step_6815 P hP hPi h_step_48230) (hPf P hP hPi h_step_48230).2
      · push Not at hPi
        refine hPL P hP hPi _ ?_
        have := HahnSeries.order_mul ((map_ne_zero i).2 (mul_ne_zero aux_sym_706 (inv_ne_zero aux_sym_8602)))
          ((map_ne_zero i).2 aux_sym_8602)
        rw [← map_mul, inv_mul_cancel_right₀ aux_sym_8602, hif] at this
        push_cast at this
        omega
    have := HahnSeries.order_mul ((map_ne_zero j).2 (mul_ne_zero aux_sym_706 (inv_ne_zero aux_sym_8602)))
      ((map_ne_zero j).2 aux_sym_8602)
    rw [← map_mul, inv_mul_cancel_right₀ aux_sym_8602, aux_sym_4852] at this
    push_cast at this
    exact (hoff _ hg).1 (by omega)
  · obtain ⟨j', h_step_52209, -, -⟩ := aux_sym_5695 κ K K' n f w q 1 hn hw one_ne_zero aux_sym_2439 (by rw [aux_sym_1386, one_pow])
    have hunif : ∃ s', (j' s').order = 1 := ⟨algebraMap K K' s, by rw [h_step_52209, hs]⟩
    have hfd := alg_hom_of_intermediate_field_aeval_lem (aux_sym_104 t) x y f w n aux_sym_1930 hH.2.2 hH.2.1 hw.1 hw.2.1
    obtain ⟨g', hg'⟩ := aux_sym_1096 κ K' (algebraMap K K' x) j' hfd hunif
    have he := aux_sym_10783 κ K K' 2 g' n 4 f w i j h_step_31583 hn hK aux_sym_2075 hw hg'
    have e : 2 * n + 1 - n.gcd 4 = g' := by omega
    rwa [e]

end aux_sym_5167.aux_sym_7962.AuxNs1254
