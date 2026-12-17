import Proofs.Complex.AlgHomComplex3
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs2870
open AuxNs6291 Module
set_option linter.unusedSectionVars false

section
variable {K : Type} [Field K] [Algebra ℂ K] [AuxNs699 ℂ K]

theorem ne_zero_of_complex_lem_68 (L : AuxNs2638) (X : Frame ℂ K) (P : aux_sym_9762 ℂ K) {u : K} (hu : P.aux_sym_61 u = 1) :
    X.D u ≠ 0 := by
  intro h0
  obtain ⟨D, hD⟩ := L.aux_sym_4124 ℂ K u (aux_sym_1074 L P hu)
  have e := L.fld_949 ℂ K D X.D u hD
  have h1 := X.hD
  rw [e, h0, zero_smul] at h1
  simp at h1

theorem aux_lem_4065 (L : AuxNs2638) (X : Frame ℂ K) (P : aux_sym_9762 ℂ K) {u t : K} (hu : P.aux_sym_61 u = 1)
    (ht : P.aux_sym_61 t = 1) (w : ℕ) (φ : K) : P.aux_decl_218 0 (φ / X.D u ^ w) ↔ P.aux_decl_218 0 (φ / X.D t ^ w) := by
  by_cases aux_sym_5027 : φ = 0
  · simp [aux_sym_5027, aux_sym_9762.aux_decl_218]
  · have du := pow_ne_zero w (ne_zero_of_complex_lem_68 L X P hu)
    have dt := pow_ne_zero w (ne_zero_of_complex_lem_68 L X P ht)
    have e : P.aux_sym_61 (X.D u) = P.aux_sym_61 (X.D t) := by
      have := L.fld_1197 ℂ K X P u hu
      have := L.fld_1197 ℂ K X P t ht
      omega
    rw [aux_iff_lem_29 P (div_ne_zero aux_sym_5027 du), aux_iff_lem_29 P (div_ne_zero aux_sym_5027 dt), aux_eq_lem_10546 L P aux_sym_5027 du,
      aux_eq_lem_10546 L P aux_sym_5027 dt, aux_lem_108 L P (ne_zero_of_complex_lem_68 L X P hu), aux_lem_108 L P (ne_zero_of_complex_lem_68 L X P ht), e]

theorem aux_lem_5061 (L : AuxNs2638) (fd : auxDef_1008) : ∃ X : Frame ℂ K, aux_sym_7568 ℂ X.x ≤ 2 * aux_sym_2928 ℂ K + 1 := by
  have := L.fld_2430 ℂ K
  obtain ⟨P⟩ : Nonempty (aux_sym_9762 ℂ K) := inferInstance
  obtain ⟨t, htd, ht⟩ := (fd ℂ K).param P
  obtain ⟨D, hD⟩ := L.aux_sym_4124 ℂ K t (aux_sym_1074 L P ht)
  exact ⟨⟨t, D, hD⟩, htd⟩

theorem submodule_lin_indep_eq_lem_4 (L : AuxNs2638) (fd : auxDef_1008) (X : Frame ℂ K) {g : ℕ} (hg : aux_sym_2928 ℂ K = g) :
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧
      Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  rw [Nat.cast_one]
  have : FiniteDimensional ℂ (X.R 1 0) := L.fld_1753 ℂ K _
  have hr : finrank ℂ (X.R 1 0) = g := ((fd ℂ K).rank X).trans hg
  refine ⟨fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K),
    (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).linearIndependent.map' (X.R 1 0).subtype
      (Submodule.ker_subtype _), ?_⟩
  have e : Set.range (fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K)) =
      (X.R 1 0).subtype '' Set.range (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr) := by
    rw [← Set.range_comp]
    rfl
  rw [e, Submodule.span_image, (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem aux_iff_lem_345 (L : AuxNs2638) (fd : auxDef_1008) (g : ℕ) : aux_sym_2928 ℂ K = g ↔ ∃ X : Frame ℂ K,
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧ Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  constructor
  · intro hg
    obtain ⟨X, -⟩ := aux_lem_5061 L fd (K := K)
    exact ⟨X, submodule_lin_indep_eq_lem_4 L fd X hg⟩
  · rintro ⟨X, φ, hi, hs⟩
    rw [Nat.cast_one] at hs
    rw [← (fd ℂ K).rank X, ← hs, finrank_span_eq_card hi, Fintype.card_fin]

end

theorem submodule_complex_iff_lem {K : Type} [Field K] [Algebra ℂ K] {J : Type} (v : J → K) (M : Submodule ℂ K) :
    Submodule.span ℂ (Set.range v) = M ↔
      (∀ j, v j ∈ M) ∧ ∀ f, f ∈ M → f ∈ Submodule.span ℂ (Set.range v) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun f hf => ?_⟩
    · rw [← h]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [h]
      exact hf
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 h1)) fun f hf => h2 f hf

variable {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853} {φ : ∀ π x, (C π x).K}

theorem mem_of_complex_lem_7 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (fd : auxDef_1008) (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3)
    {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} (hc : AuxNs4528 Γ C)
    (hX : AuxNs3672 Γ C fun π x => (X π x).x) (aux_sym_8248 : AuxNs5212 w) (hφ : AuxNs3672 Γ C φ) :
    AuxNs111 Γ fun π x => φ π x ∈ (X π x).R (w π) 0 := by
  obtain ⟨g, tg, hg⟩ := kl.fld_779 hc
  refine AuxNs111.congr ?_ fun π x => (fd ℂ _).mem (X π x) (w π) (φ π x)
  refine of_complex_lem_26 dl pb hc fun Γ' ρ P hP => ?_
  have hc' := hc.pull ρ
  refine kl.fld_628 (fun π => 2 * g (ρ.par π) + 1) hc' ((aux_lem_33012 tg).comp ρ.aux_sym_939) ?_ fun Γ'' ρ' u hu =>
    dl.and (aux_eq_lem_13504 L dl fd kl pb (hc'.pull ρ') (hP.pull ρ') hu)
      (aux_lem_17490 L dl kl pb (hc'.pull ρ') (hP.pull ρ') (kl.div (hc'.pull ρ') ((hφ.pull ρ).pull ρ')
        (kl.pow (hc'.pull ρ') (kl.aux_sym_1508 (hc'.pull ρ') ((hX.pull ρ).pull ρ') hu)
          ((aux_sym_8248.comp ρ.aux_sym_939).comp ρ'.aux_sym_939))))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ _).param (P π x)
  have hg' : aux_sym_2928 ℂ (ρ.aux_decl_235 C π x).K ≤ g (ρ.par π) := hg (ρ.par π) (ρ.pt x)
  exact ⟨t, htd.trans (by omega), ht, (aux_lem_4065 L _ _ hu ht _ _).1 h⟩

theorem submodule_complex_eq_lem_2 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (fd : auxDef_1008) (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3)
    {J : Γ.P → Type} {φ' : ∀ π x, J π → (C π x).K} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ}
    (hc : AuxNs4528 Γ C) (hX : AuxNs3672 Γ C fun π x => (X π x).x) (aux_sym_8248 : AuxNs5212 w) (aux_sym_5952 : AuxNs1384 J)
    (hφ : AuxNs5427 Γ C J φ') :
    AuxNs111 Γ fun π x => Submodule.span ℂ (Set.range (φ' π x)) = (X π x).R (w π) 0 := by
  obtain ⟨ex, aux_sym_3448, hex⟩ := hX.1
  obtain ⟨g, tg, hg⟩ := kl.fld_779 hc
  refine AuxNs111.congr ?_ fun π x => submodule_complex_iff_lem (φ' π x) ((X π x).R (w π) 0)
  refine dl.and (dl.fld_1068 aux_sym_5952 fun Γ' ρ j =>
    mem_of_complex_lem_7 L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (aux_sym_8248.comp ρ.aux_sym_939) (hφ.aux_lem_373 ρ j)) ?_
  refine kl.fld_2540 (fun π => w π * (2 * g π + 2 * ex π)) hc
    (aux_sym_8248.mul (((AuxNs5212.const 2).mul tg).add ((AuxNs5212.const 2).mul aux_sym_3448))) ?_ fun Γ' ρ f hf =>
      dl.imp (mem_of_complex_lem_7 L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (aux_sym_8248.comp ρ.aux_sym_939) hf)
        (kl.span (hc.pull ρ) (aux_sym_5952.comp ρ.aux_sym_939) (hφ.pull ρ) hf)
  intro π x h f hf
  exact h f (((fd ℂ _).form (X π x) (w π) f hf).trans
    (Nat.mul_le_mul_left _ (by have := hg π x; have : aux_sym_7568 ℂ (X π x).x ≤ ex π := hex π x; omega))) hf

theorem complex_eq_lem_358 (L : AuxNs2638) (dl : MvpolyComplexAevalStruct) (fd : auxDef_1008) (kl : SubmoduleLinIndepComplexStruct) (pb : ComplexStruct3)
    {g : Γ.P → ℕ} (hc : AuxNs4528 Γ C) (h_step_42962 : AuxNs5212 g) : AuxNs111 Γ fun π x => aux_sym_2928 ℂ (C π x).K = g π := by
  obtain ⟨gb, h_step_4453, hgb⟩ := kl.fld_779 hc
  refine AuxNs111.congr ?_ fun π x => aux_iff_lem_345 L fd (g π)
  refine kl.complex_fld_15 (fun π => 2 * gb π + 1) hc (aux_lem_33012 h_step_4453) ?_ fun Γ' ρ X hX => ?_
  · rintro π x X ⟨φ, hi, hs⟩
    have hgen := (aux_iff_lem_345 L fd (g π)).2 ⟨X, φ, hi, hs⟩
    obtain ⟨X', hX'⟩ := aux_lem_5061 L fd (K := (C π x).K)
    exact ⟨X', hX'.trans (by have := hgb π x; omega), submodule_lin_indep_eq_lem_4 L fd X' hgen⟩
  · obtain ⟨ex, aux_sym_3448, hex⟩ := hX.1
    have hc' := hc.pull ρ
    refine kl.ex (W := fun π => Fin (g (ρ.par π))) (fun π => 2 * gb (ρ.par π) + 2 * ex π) hc'
      ((((AuxNs5212.const 2).mul h_step_4453).comp ρ.aux_sym_939).add ((AuxNs5212.const 2).mul aux_sym_3448)) ?_ fun Γ'' ρ' φ hφ =>
        dl.and (kl.indep (hc'.pull ρ') (AuxNs1384.fin ((h_step_42962.comp ρ.aux_sym_939).comp ρ'.aux_sym_939)) hφ)
          (submodule_complex_eq_lem_2 L dl fd kl pb (w := fun _ => 1) (hc'.pull ρ') (hX.pull ρ') (.const 1)
            (AuxNs1384.fin ((h_step_42962.comp ρ.aux_sym_939).comp ρ'.aux_sym_939)) hφ)
    rintro π x φ ⟨hi, hs⟩
    refine ⟨φ, fun j => ?_, hi, hs⟩
    have hj : φ j ∈ (X π x).R ((1 : ℕ) : ℤ) 0 := by
      rw [← hs]
      exact Submodule.subset_span ⟨j, rfl⟩
    have := (fd ℂ _).form (X π x) 1 (φ j) hj
    have : aux_sym_2928 ℂ (ρ.aux_decl_235 C π x).K ≤ gb (ρ.par π) := hgb (ρ.par π) (ρ.pt x)
    have : aux_sym_7568 ℂ (X π x).x ≤ ex π := hex π x
    omega

end aux_sym_5167.aux_sym_7037.AuxNs2870
