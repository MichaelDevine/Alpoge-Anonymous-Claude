import Proofs.MatrixLinear.MatrixLinearNs2840SubmoduleMemFinrank

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V Module IsLocalRing MatrixLinearNs2840
open scoped Classical

theorem artin_galois_eq_lem_24 (h : CoreArithmeticStruct450) : Lift := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c S hS val_fld_6544 hd y hy
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, hV, -, -⟩ := h.basic K L W hW
  have core_arithmetic_le_lem_3670 : ∀ V : Comp2 L W, CoreArithmeticNs2252 (ResidueField W) V.PolynomialRingsStruct14 := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  have := hfin.fintype
  obtain ⟨hg, huniq, IsPolyCoeffNatDegLePred6, -⟩ := h.exact K L W hW f m Q ν
  obtain ⟨e, -, h_mem_hyp_2074, hind, hmem⟩ := h.lattice K L W hW f ν.tr (matrixDef_200 c.D) inferInstance
  have he : ∀ i, e i ∈ matrixDef_200 c.D ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, e i ∈ V.V := fun i =>
    (hmem _).1 ⟨Pi.single i 1, fun j => by
      rw [Pi.single_apply]; split_ifs
      exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have hgl : ∀ i, c.IsPolynomialRingsExistsPred340 fun V => V.zmodZmodDef (e i) := fun i =>
    (((h.sections K L W hW f ν.tr).1 c).2 _ (he i).1 (he i).2).2
  have ht : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f)) ≠ 0 := fun b hb =>
    b.1.val_iff_lem_198.2 (c.unit b hb)
  have pick : ∀ O : ν.N.image fun b => b.core_arithmetic_eq_lem_236 f, ∃ τ ∈ ν.N, ∃ σ ∈ ν.N, τ.core_arithmetic_eq_lem_236 f = O ∧ σ.core_arithmetic_eq_lem_236 f = O ∧ τ ≠ σ ∧
      τ.1 ∉ S := by
    rintro ⟨O, hO⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨b', hb', ne, eq⟩ := ν.pair b hb
    by_cases s : b.1 ∈ S
    · exact ⟨b', hb', b, hb, eq, rfl, ne, fun s' => ne (val_fld_6544 _ hb' _ hb s' s eq)⟩
    · exact ⟨b, hb, b', hb', rfl, eq, ne.symm, s⟩
  choose τ h_step_hyp_37566 σ h_step_hyp_36070 h_step_hyp_55710 h_step_hyp_33984 ne τS using pick
  let val : ∀ b ∈ ν.N, (∀ V : tot_deg_sum_prod_exists_lem W f, matrixDef_200 (c.E V.1)) →ₗ[ResidueField W] ResidueField W := fun b hb =>
    value_2 (c.E b.1) b.2 _ (ht b (ν.on b hb)) (c.closed b (ν.on b hb)) ∘ₗ
      LinearMap.proj (φ := fun V : tot_deg_sum_prod_exists_lem W f => matrixDef_200 (c.E V.1)) ⟨b.1, ν.on b hb⟩
  let δ := LinearMap.pi fun O => val _ (h_step_hyp_37566 O) - val _ (h_step_hyp_36070 O)
  have ker : ∀ z (hz : c.IsPolynomialRingsExistsPred340 z), δ (fun V => ⟨z V.1, hz.1 V.1 V.2⟩) = 0 := fun z hz => funext fun O =>
    sub_eq_zero.2 (hz.2 _ _ (ν.on _ (h_step_hyp_37566 O)) (ν.on _ (h_step_hyp_36070 O)) ((h_step_hyp_55710 O).trans (h_step_hyp_33984 O).symm))
  have surj : Function.Surjective δ := fun a => by
    let w : MatrixLinearNs118 L W → ResidueField W := Function.extend τ a 0
    have inj : Function.Injective τ := fun O O' e => Subtype.ext (by rw [← h_step_hyp_55710, e, h_step_hyp_55710])
    have abelianHeightsDef_260 : ∀ O, w (τ O) = a O := inj.extend_apply a 0
    have polynomial_rings_lt_lem_158 : ∀ b, (¬ ∃ O, τ O = b) → w b = 0 := fun b hb => Function.extend_apply' _ _ _ hb
    have : ∀ V : tot_deg_sum_prod_exists_lem W f, ∃ z ∈ matrixDef_200 (c.E V.1), ∀ P ∈ abs_le_lem_6 ν.N V.1,
        P.ev (z / V.1.zmodZmodDef (c.t (MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V.1, P⟩ f))) = w ⟨V.1, P⟩ := fun V => by
      by_cases s : V.1 ∈ S
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [polynomial_rings_lt_lem_158 _ fun ⟨O, e⟩ => τS O (by rw [e]; exact s)]
        exact P.mvpoly_poly_eq_lem_994 (by simp)
      · exact sum_mem_lem_1314 h.IsAbsExistsPred204 _ _ _ (fun P => ht ⟨V.1, P⟩ V.2) (fun P => c.closed ⟨V.1, P⟩ V.2)
          (le_trans (add_le_add_right (card_eq_of_prime_lem_4 ν V.1) _) (hd V.1 V.2 s)) fun P => w ⟨V.1, P⟩
    choose z hz hw using this
    refine ⟨fun V => ⟨z V, hz V⟩, funext fun O => ?_⟩
    have e1 := hw ⟨_, ν.on _ (h_step_hyp_37566 O)⟩ (τ O).2 (sum_iff_lem_32.2 (h_step_hyp_37566 O))
    have e2 := hw ⟨_, ν.on _ (h_step_hyp_36070 O)⟩ (σ O).2 (sum_iff_lem_32.2 (h_step_hyp_36070 O))
    have matrix_linear_eq_lem_9940 := polynomial_rings_lt_lem_158 (σ O) fun ⟨O', e⟩ => ne O (by
      rw [← e, show O' = O from Subtype.ext (by rw [← h_step_hyp_55710, e, h_step_hyp_33984])])
    exact (congrArg₂ (· - ·) (e1.trans (abelianHeightsDef_260 O)) (e2.trans matrix_linear_eq_lem_9940)).trans (sub_zero _)
  have card : ν.N.card ≤ 2 * Fintype.card (ν.N.image fun b => b.core_arithmetic_eq_lem_236 f) := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image τ ∪ Finset.univ.image σ) fun b hb => ?_)
      ((Finset.card_union_le _ _).trans (by
        rw [two_mul]; exact add_le_add Finset.card_image_le Finset.card_image_le))
    let O : ν.N.image fun b => b.core_arithmetic_eq_lem_236 f := ⟨b.core_arithmetic_eq_lem_236 f, Finset.mem_image_of_mem _ hb⟩
    rcases (huniq _ _ (ν.on _ (h_step_hyp_37566 O)) (ν.on _ (h_step_hyp_36070 O)) ((h_step_hyp_55710 O).trans (h_step_hyp_33984 O).symm) (ne O)).2 b (ν.on b hb) (h_step_hyp_55710 O)
      with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
  have dim : finrank (ResidueField W) (∀ V : tot_deg_sum_prod_exists_lem W f, matrixDef_200 (c.E V.1)) ≤
      finrank K (matrixDef_200 c.D) + Fintype.card (ν.N.image fun b => b.core_arithmetic_eq_lem_236 f) := by
    have e1 := schemes_curves_prop_lem_330 c.D
    have e2 := IsPolyCoeffNatDegLePred6 c
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype] at e2 hg
    have matrix_linear_eq_lem_9940 : ∑ V : tot_deg_sum_prod_exists_lem W f, (2 * (tensorLiouvilleDef_12 (c.E V.1) : ℤ) + (2 * V.1.g - 2)) =
        ∑ V : tot_deg_sum_prod_exists_lem W f, 2 * (c.E V.1).degree := Finset.sum_congr rfl fun V _ => by
      have := (h.IsAbsExistsPred204 _ V.1.PolynomialRingsStruct14).1 (c.E V.1) (by
        by_cases s : V.1 ∈ S
        · have := (hS _ s).1
          rw [(hS _ s).2, map_zero]
          unfold Comp2.g at this
          omega
        · have := hd _ V.2 s
          unfold Comp2.g ArtinGaloisNs3152.convexMeasureDef_14 at this
          omega)
      unfold Comp2.g
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at matrix_linear_eq_lem_9940
    rw [finrank_pi_fintype]
    unfold tensorLiouvilleDef_12 at e1 matrix_linear_eq_lem_9940
    omega
  have := submodule_mem_of_finrank_lin_indep_lem δ surj (fun i V => ⟨V.1.zmodZmodDef (e i), (hgl i).1 V.1 V.2⟩)
    (LinearIndependent.of_comp (LinearMap.pi fun V : tot_deg_sum_prod_exists_lem W f => (matrixDef_200 (c.E V.1)).subtype ∘ₗ
      LinearMap.proj (φ := fun V : tot_deg_sum_prod_exists_lem W f => matrixDef_200 (c.E V.1)) V) hind) (fun i => ker _ (hgl i)) dim (ker y hy)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  choose a' ha' using fun i => residue_surjective (a i)
  refine ⟨∑ i, (a' i : K) • e i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i).1, fun V hV => ?_⟩
  obtain ⟨e1, e2⟩ := sum_eq_lem_1344 V e (fun i => (he i).2 V hV) a'
  refine ⟨e1, e2.trans ?_⟩
  simpa [ha'] using congrArg Subtype.val (congrFun ha ⟨V, hV⟩)

end Arithmetic2.CoreArithmeticNs50
