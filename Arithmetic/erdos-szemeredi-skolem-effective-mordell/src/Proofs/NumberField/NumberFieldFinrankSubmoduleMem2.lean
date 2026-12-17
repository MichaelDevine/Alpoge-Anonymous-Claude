module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs
public import Proofs.NumberField.NumberFieldValuationFinrankMem
public import Proofs.NumberField.NumberFieldPlaceFinrankExists
public import Proofs.NumberField.NumberFieldFinrankIdealLe7
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField IsDedekindDomain aux_sym_4157 Module

theorem AuxNs4701.aux_mem_lem_152 {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : AuxNs4701 K k L l) {x : K} {n : ℕ} {c : F}
    (hc : l.valuation F c ≤ 1) {h : K} (hh : h ∈ r.aux_decl_422 x n) : c • h ∈ r.aux_decl_422 x n := by
  have hh' : r.reduction.AuxNs6697 F x r.coord n h := hh
  show r.reduction.AuxNs6697 F x r.coord n (c • h)
  refine ⟨Submodule.smul_mem _ c hh'.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  exact mul_mem ((r.liesOver c).2 hc) hh'.mem

private theorem submodule_eq_lem_23 {F K ι : Type} [Field F] [Field K] [Algebra F K] {V : Submodule F K}
    (e : Basis ι F V) : Submodule.span F (Set.range fun a => (e a : K)) = V := by
  have h : (Set.range fun a => (e a : K)) = V.subtype '' Set.range e := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem eq_of_number_field_submodule_lem {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : AuxNs4701 K k L l) {x : K} {n : ℕ}
    {ι : Type} [Fintype ι] {u : ι → K} (hu : Submodule.span F (Set.range u) = aux_decl_58 F k L x n)
    (hiff : ∀ c : ι → F, r.reduction.AuxNs6697 F x r.coord n (∑ a, c a • u a) ↔
      ∀ a, algebraMap F L (c a) ∈ r.reduction.W) :
    valuationSubmoduleFinsetDef l u = r.aux_decl_422 x n := by
  ext h
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (hiff c).2 fun a => (r.liesOver (c a)).2 (hc a)
  · intro hh
    have hh' : r.reduction.AuxNs6697 F x r.coord n h := hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hu ▸ hh'.mem_sections)
    exact ⟨c, fun a => (r.liesOver (c a)).1 ((hiff c).1 hh' a), rfl⟩

theorem exists_of_number_field_finrank_lem {g d : ℕ} (hg : 2 ≤ g) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [Algebra (AlgebraicClosure F) L] [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L]
    [Algebra.IsPushout F K (AlgebraicClosure F) L] [aux_sym_6463.V.aux_sym_6047 (AlgebraicClosure F) L]
    (hgen : aux_sym_6463.V.aux_sym_2928 (AlgebraicClosure F) L = g) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ l ∉ S, auxDef_2097 K (AlgebraicClosure F) L l) :
    ∃ (x : K) (hx : Transcendental F x) (r : ∀ l ∉ S, AuxNs4701 K (AlgebraicClosure F) L l) (J : ℝ)
      (e : Fin (aux_sym_8316 g d) → K),
      (aux_sym_2482.mk F K L hd hgen x hx S r).AuxNs63 J e := by
  classical
  obtain ⟨x, hx⟩ := aux_exists_lem_260 F K (AlgebraicClosure F) L
  have hg' : 2 ≤ aux_sym_6463.V.aux_sym_2928 (AlgebraicClosure F) L := hgen ▸ hg
  have := aux_lem_4437 (AlgebraicClosure F) L hx 4
  have hr : finrank F (aux_decl_58 F (AlgebraicClosure F) L x 4) = 7 * (g - 1) := by
    rw [finrank_eq_lem_76 (AlgebraicClosure F) L hx (by norm_num) hg', hgen]
  let b := Module.finBasisOfFinrankEq F _ hr
  let b' : Fin (7 * (g - 1)) → K := fun a => (b a : K)
  have h_step_2945 : Submodule.span F (Set.range b') = aux_decl_58 F (AlgebraicClosure F) L x 4 := submodule_eq_lem_23 b
  have h_step_25865 : LinearIndependent F b' := by
    have h := b.linearIndependent.map' (aux_decl_58 F (AlgebraicClosure F) L x 4).subtype (Submodule.ker_subtype _)
    exact h
  have aux_sym_1538 : AuxNs4718.aux_sym_1376 F x x = 1 := (algebraMap K L).injective (by
    rw [alg_hom_eq_lem_232 (AlgebraicClosure F) L hx,
      AuxNs4718.aux_eq_lem_14274 (alg_hom_lem_174 (AlgebraicClosure F) L hx), map_one])
  obtain ⟨T, hT⟩ := alg_hom_finset_exists_of_lin_indep_lem (AlgebraicClosure F) L hx (I := Unit)
    (κ := fun _ => Fin (7 * (g - 1))) (u := fun _ => b') fun _ => h_step_25865
  have key : ∀ l (hl : l ∉ S), ∃ (r : AuxNs4701 K (AlgebraicClosure F) L l) (u : Fin (7 * (g - 1)) → K),
      Submodule.span F (Set.range u) = aux_decl_58 F (AlgebraicClosure F) L x 4 ∧
      valuationSubmoduleFinsetDef l u = r.aux_decl_422 x 4 ∧ (l ∉ T → u = b') := by
    intro l hl
    by_cases h_step_10141 : l ∈ T
    · obtain ⟨aux_sym_1352, aux_sym_1288, _, _, _, _, _, R, h_step_53634, h_step_52168⟩ := hS l hl
      obtain ⟨z, hz⟩ := h_step_52168.aux_exists_lem_234
      obtain ⟨e, -, he⟩ := h_step_52168.finrank_alg_hom_iff_lem_2 hx hz 4
      let r : AuxNs4701 K (AlgebraicClosure F) L l := ⟨aux_sym_1352, aux_sym_1288, R, h_step_53634, h_step_52168, z, hz⟩
      let σ := finCongr hr
      have h_step_26873 : Submodule.span F (Set.range fun a => (e (σ.symm a) : K)) =
          aux_decl_58 F (AlgebraicClosure F) L x 4 := by
        refine Eq.trans ?_ (submodule_eq_lem_23 e)
        congr 1
        exact σ.symm.surjective.range_comp fun a => (e a : K)
      refine ⟨r, _, h_step_26873, eq_of_number_field_submodule_lem r h_step_26873 fun c => ?_, fun h => absurd h_step_10141 h⟩
      have hs : ∑ a, c a • (e (σ.symm a) : K) = ∑ a, (c ∘ σ) a • (e a : K) := by
        rw [← Equiv.sum_comp σ]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [hs]
      refine (he (c ∘ σ)).trans ⟨fun h a => ?_, fun h a => h (σ a)⟩
      simpa using h (σ.symm a)
    · obtain ⟨aux_sym_1352, aux_sym_1288, _, _, _, _, _, R, h_step_53634, h_step_52168, hprim, h_step_6597⟩ := hT l h_step_10141
      let r : AuxNs4701 K (AlgebraicClosure F) L l := ⟨aux_sym_1352, aux_sym_1288, R, h_step_53634, h_step_52168, x, hprim⟩
      have h1 : ∀ a, b' a / AuxNs4718.aux_sym_1376 F x x ^ 4 = b' a := fun a => by rw [aux_sym_1538, one_pow, div_one]
      have ho : R.AuxNs5679 fun a => algebraMap K L (b' a / AuxNs4718.aux_sym_1376 F x x ^ 4) := by
        simpa only [h1] using h_step_6597 ()
      exact ⟨r, b', h_step_2945, eq_of_number_field_submodule_lem r h_step_2945
        (AuxNs353.AuxNs5679.alg_hom_sum_iff_lem (fun a => (b a).2) ho), fun _ => rfl⟩
  choose r u hu hloc h_step_73 using key
  let U : HeightOneSpectrum (𝓞 F) → Fin (7 * (g - 1)) → K := fun l => if hl : l ∈ S then b' else u l hl
  have hUS : ∀ l ∈ S, U l = b' := fun l hl => by simp [U, hl]
  have hU : ∀ l (hl : l ∉ S), U l = u l hl := fun l hl => by simp [U, hl]
  obtain ⟨e, he, h_step_16731⟩ := submodule_eq_of_finrank_lin_indep_lem hd b' h_step_25865 U (fun l => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, hu l h, h_step_2945]) T (fun l hl => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, h_step_73 l h hl])
  obtain ⟨J, aux_sym_5952⟩ := aux_exists_lem_467 (F := F) (m := 8 * g - 8) e
  refine ⟨x, hx, r, J, e, ⟨⟨he.trans h_step_2945, aux_sym_5952⟩, fun l hl => ?_⟩⟩
  exact (h_step_16731 l).trans (by rw [hU l hl, hloc l hl])

end aux_sym_5167.aux_sym_3096
