import Proofs.WittVector.WittMvpolySubmodule7

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944 MvPolynomial

theorem aux_lem_28989 (h : algHomPrimeFinsetDef) : submoduleLinearMapPrimeDef := by
  intro p _ ι _ _ dep K _ _ _ c hc N hN
  obtain ⟨t, ht, h_step_13995, aux_sym_6778⟩ := aux_lem_5800 (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, h_step_48527, aux_sym_1515⟩ := ht.aux_eq_lem_93
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have aux_sym_6647 : ∀ I l i, dep l ≤ i → p ^ i ≤ aux_sym_8248 p I l → T.coeff I = 0 := fun I l i hi hI => by
    apply hf
    rw [h_step_48527, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [h_step_13995]
    exact aux_eq_zero_lem_935 (hN.trans (aux_le_lem_2654 ((Nat.pow_le_pow_right hp1 hi).trans hI))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, aux_sym_8200⟩ := hT.aux_lem_7490 hc K (Finset.univ.sup dep) fun I l => aux_sym_6647 I l _ (hM l)
  have h_step_12390 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact aux_sym_6647 I l i hi (by rw [hI, Pi.single_eq_same])
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hgr : AuxNs427 p K ν T := aux_sym_8200 ▸ prod_mem_lem_15 hp h_step_12390 _
  have hε : ∀ I, ((aux_decl_632 p K N).comp f.toLinearMap) (T.coeff I) = aux_decl_138 p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_step_48527, coeff_eq_lem_92, ← coeff_eq_lem_158 (p := p), ← h_step_13995]
    rfl
  refine ⟨_, of_linear_map_coeff_lem hT hν hgr _ hε, fun y B M hB => ?_⟩
  have he : f (gen dep K ν (auxDef_253 dep c K y)) = val t y := by
    rw [h p dep c K A ν _ hc.zero h_step_12390 hM y, ← aux_sym_8200, ← aux_sym_1515]
  have hinv : ∀ y y' : aux_sym_3628 p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q => by
    apply Subtype.ext
    rw [aux_sym_6778, aux_sym_6778, ← aux_eq_lem_2881, hy, aux_eq_lem_9178, AlgHom.id_apply]
  rw [← comap_eq_of_submodule_linear_map_lem (aux_sym_6778 y) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, aux_eq_lem_13621]

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
