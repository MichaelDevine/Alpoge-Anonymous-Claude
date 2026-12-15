module
public import Proofs.WittSubspace.WittSubspaceNs148GenPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {N : ℝ}

theorem supp_eq_zero_lem_8 {I : CombinatoricsGraphNs4 dep} (hI : N ≤ deg_ne_lem p 1 I) (Q : submoduleDef_258 p dep K N) : D p K I Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  obtain ⟨b, hb, hab⟩ := supp_exists_lem_6 ha
  refine (supp_iff_lem_40.1 Q.2 b hb).not_ge (hI.trans ?_)
  rw [matrix_linear_eq_lem_4082 1 b, hab, ← witt_subspace_eq_lem_1726, ← matrix_linear_eq_lem_4082, witt_subspace_le_lem_1044]
  exact le_add_of_nonneg_left (witt_subspace_le_lem_98 (fun _ => zero_le_one) a)

theorem matrix_linear_le_lem_636 {I : CombinatoricsGraphNs4 dep} {l : ι} (h : p ^ dep l ≤ absDef_436 p I l) : (p : ℝ) ≤ deg_ne_lem p 1 I := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh : (p : ℝ) ^ dep l ≤ absDef_436 p I l := by exact_mod_cast h
  simp only [sum_eq_lem_1924, Pi.one_apply, one_mul]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => by positivity) (Finset.mem_univ l))
  rw [le_div_iff₀ (pow_pos hp _)]
  nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : CoreArithmeticNs16 A dep} {ν : ι → ℕ → A}

theorem abs_eq_of_coeff_lem (h : WittSubspaceFacNs p T) (hν : ∀ l i, ν l i ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (Pi.single l (p ^ i)))
    (hT : MatrixLinearNs130 p K ν T) (ε : A →ₗ[K] SubmoduleStruct50 p dep K N) (hε : ∀ I, ε (T.coeff I) = coeff_eq_lem_6 p K N I)
    (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : CombinatoricsGraphNs4 dep | S (matrixLinearDef_1284 p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (restrictSupport K {a : CombinatoricsGraphNs4 dep | ¬ S (absDef_436 p a)}) := by
  rw [submodule_eq_lem_414]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.span_le.2 ?_ : IsSubmoduleCoeffAbsExistsPred2 p K T (matrixLinearDef_1284 p a) ≤
      (Submodule.span K (coeff_eq_lem_6 p K N '' {I : CombinatoricsGraphNs4 dep | ¬ S (absDef_436 p I)}ᶜ)).comap ε)
      (witt_subspace_mem_lem_8 h hν a)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.mem_comap.2 (Submodule.subset_span ⟨I, fun hn => hn (hI ▸ ha), (hε I).symm⟩)
  · rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, h_eventually_hyp_160⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a (ha : matrixLinearDef_1284 p a = absDef_436 p I) => ?_) hφ, ?_⟩
    · show S (matrixLinearDef_1284 p a)
      exact ha ▸ not_not.1 hI
    · rw [LinearMap.comp_apply, h_eventually_hyp_160, hε]
end image

variable (p K N) in
def coreArithmeticDef_1008 : Module.End K (submoduleDef_258 p dep K N) →ₗ[K] SubmoduleStruct50 p dep K N := LinearMap.llcomp K _ _ _ (coeff_eq_lem_6 p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_lem_11536 (u u' : Module.End K (submoduleDef_258 p dep K N)) :
    coreArithmeticDef_1008 p K N (u * u') = u'.dualMap (coreArithmeticDef_1008 p K N u) := rfl

theorem schemes_curves_exists_of_scheme_lem_6 [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : WittWittStruct p c) (hN : N ≤ p) :
    ∃ π : CoreArithmeticNs16 K dep →ₗ[K] SubmoduleStruct50 p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : CombinatoricsGraphNs4 dep | S (matrixLinearDef_1284 p a)}).map π =
        poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (restrictSupport K {a : CombinatoricsGraphNs4 dep | ¬ S (absDef_436 p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (CoreArithmeticNs16 K dep)), B.map π = poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M →
        (B.map (LinearMap.mulLeft K (prodDef_148 p dep c K z))).map π =
          poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (M.comap (mvpoly_poly_eq_lem_4 dep K (wittDef_82 p K z)).toLinearMap) := by
  obtain ⟨t, ht, h_le_hyp_3840, matrix_linear_mem_lem_1702⟩ := witt_subspace_prop_of_mvpoly_poly_lem_60 (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, h_prime_spectrum_val_lt_hyp, zmodDef_48⟩ := ht.matrix_linear_eq_of_inj_coeff_lem
  have h_step_hyp_53576 : (p : A) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap K A) (CharP.cast_eq_zero K p)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have witt_subspace_eq_zero_lem_174 : ∀ I l i, dep l ≤ i → p ^ i ≤ absDef_436 p I l → T.coeff I = 0 := fun I l i hi hle => by
    have IsPolyCoeffNatDegLePred6 := hN.trans (matrix_linear_le_lem_636 ((Nat.pow_le_pow_right hp1 hi).trans hle))
    refine hf ((h_prime_spectrum_val_lt_hyp I).trans ((LinearMap.ext fun Q => Subtype.ext ?_).trans (map_zero f).symm))
    exact (h_le_hyp_3840 I Q).trans (supp_eq_zero_lem_8 IsPolyCoeffNatDegLePred6 Q)
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, mvpoly_poly_tot_deg_le_lem_206⟩ := hT.prod_eq_zero_of_coeff_lem hc K (Finset.univ.sup dep) fun I l => witt_subspace_eq_zero_lem_174 I l _ (hM l)
  have h_lt_hyp_468 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    have hbot : IsSubmoduleCoeffAbsExistsPred2 p K T (Pi.single l (p ^ i)) = ⊥ := Submodule.span_eq_bot.2
      fun _ ⟨I, hI, e⟩ => e.trans (witt_subspace_eq_zero_lem_174 I l i hi (by simp [hI]))
    simpa [hbot] using hν l i
  have hgr : MatrixLinearNs130 p K ν T := mvpoly_poly_tot_deg_le_lem_206 ▸ prod_mem_lem_140 h_step_hyp_53576 h_lt_hyp_468 _
  have hε : ∀ I, ((coreArithmeticDef_1008 p K N).comp f.toLinearMap) (T.coeff I) = coeff_eq_lem_6 p K N I := by
    intro I
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_prime_spectrum_val_lt_hyp, submodule_prime_coeff_iff_lem,
      ← coeff_eq_lem_818 (p := p) I (Q : CoreArithmeticNs16 K dep), ← h_le_hyp_3840]
    rfl
  refine ⟨_, abs_eq_of_coeff_lem hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (prodDef_148 p dep c K z)) = val t (wittDef_82 p K z) := by
    rw [prod_mem_lem_24 hc.zero h_lt_hyp_468 hM, ← mvpoly_poly_tot_deg_le_lem_206, ← zmodDef_48, ArtinGaloisNs1088.witt_eq_lem_34]
  have hinv : ∀ y y' : ArtinGaloisNs1088 p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q =>
    Subtype.ext (by rw [matrix_linear_mem_lem_1702, matrix_linear_mem_lem_1702, ← artin_galois_eq_zero_lem_142, hy, matrix_linear_eq_zero_lem_934]; rfl)
  rw [← matrix_linear_eq_of_submodule_lem_66 (matrix_linear_mem_lem_1702 (wittDef_82 p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
    mul_comm (prodDef_148 p dep c K z) φ, map_mul, he, matrix_linear_eq_lem_11536]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
