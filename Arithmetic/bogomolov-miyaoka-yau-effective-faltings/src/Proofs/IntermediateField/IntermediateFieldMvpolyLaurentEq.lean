import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxLemmas773

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853

open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace AuxNs1580

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

theorem coeff_eq_of_laurent_ring_hom_lem (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) : (y.map ρ).coeff n = ρ (y.coeff n) := rfl

theorem aux_eq_lem_195 (C : AuxStruct209 R g) (ρ : R →+* R') (ρ' : R' →+* R'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

theorem aux_eq_lem_220 (C : AuxStruct209 R g) : C.map (RingHom.id R) = C := rfl

theorem map_mul' (ρ : R →+* R') (x y : R⸨X⸩) : (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem aux_mem_lem_1580 (C : AuxStruct209 R g) (ρ : R →+* R') {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y.map ρ ∈ Submodule.span R' (Set.range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h : (0 : R⸨X⸩).map ρ = 0 := by ext n; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (x + y).map ρ = x.map ρ + y.map ρ := by ext n; simp
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (a • x).map ρ = ρ a • x.map ρ := by ext n; simp
    rw [h]; exact Submodule.smul_mem _ _ hx

theorem of_ring_hom_lem_37 {C : AuxStruct209 R g} (hC : C.AuxNs91) (ρ : R →+* R') : (C.map ρ).AuxNs91 where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one]; ext n
    rw [coeff_eq_of_laurent_ring_hom_lem, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj]; ext n; simp
  aux_sym_8234 j hj i hi := by
    show ρ ((C.f j).coeff _) = _
    rw [hC.aux_sym_8234 j hj i hi]; split_ifs <;> simp
  mul i j := by
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_mul']
    exact aux_mem_lem_1580 C ρ (hC.mul i j)

theorem aux_lem_18089 [Subsingleton R] (C : AuxStruct209 R g) : C.AuxNs285 ∧ IsUnit C.aux_sym_211 :=
  ⟨⟨HahnSeries.ext (funext fun _ => Subsingleton.elim _ _), fun _ _ _ => Subsingleton.elim _ _⟩,
    isUnit_of_subsingleton _⟩

theorem of_ring_hom_lem_27 (cells : AuxNs66) (hg : 0 < g) (ρ : R →+* R') (C : AuxStruct209 R g) {ι : Type}
    (C' : ι → AuxStruct209 R g) (hs : IsUnit (small g : R)) (hC : C.AuxNs91) (aux_sym_8119 : C.ringHomDef_38 C') :
    (C.map ρ).ringHomDef_38 fun a => (C' a).map ρ := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := aux_sym_8119.1 a
    have hSt := (cells.aux_sym_7146 R g C hg hs hC).1 _ b (C' a) hb.1
    have h_step_33940 : (C.map ρ).finsetDef_398 (C' a).aux_sym_7455 (ρ ∘ b) ((C' a).map ρ) := hSt.2.2 R' ρ
    refine ⟨ρ ∘ b, h_step_33940, ?_⟩
    by_cases hR' : Nontrivial R'
    · have : Nontrivial R := ρ.domain_nontrivial
      obtain ⟨P, m, hP⟩ := cells.aux_sym_8695 R g C (C' a).aux_sym_7455 hg hs hC
      have h1 := (hP R (RingHom.id R) b).1 ⟨C' a, by rw [aux_eq_lem_220]; exact hb⟩
      obtain ⟨C'', hC''⟩ : ∃ C'', (C.map ρ).AuxNs6072 (C' a).aux_sym_7455 (ρ ∘ b) C'' := by
        refine (hP R' ρ (ρ ∘ b)).2 ⟨?_, fun i => ?_⟩
        · have h := h1.1.map ρ
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id] at h
        · have h := congrArg ρ (h1.2 i)
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id, map_zero] at h
      have hs' : IsUnit (small g : R') := by simpa using hs.map ρ
      have he := ((cells.aux_sym_7146 R' g (C.map ρ) hg hs' (of_ring_hom_lem_37 hC ρ)).1 _ _ _
        hC''.1).2.1 _ h_step_33940
      show ((C' a).map ρ).AuxNs285 ∧ IsUnit ((C' a).map ρ).aux_sym_211
      rw [he]; exact hC''.2
    · have : Subsingleton R' := not_nontrivial_iff_subsingleton.mp hR'
      exact aux_lem_18089 _
  · rw [aux_eq_lem_195] at hD
    obtain ⟨a, rfl⟩ := aux_sym_8119.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

theorem ring_hom_exists_of_alg_hom_lem_3 (cells : AuxNs66) (hg : 0 < g) {K : Type} [Field K] [CharZero K] (C : AuxStruct209 K g)
    (hC : C.AuxNs91) (P : (K →+* K) → Prop)
    (hP : ∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
      ∃ τ : L →+* K, P (τ.comp (algebraMap K L))) :
    ∃ τ : K →+* K, P τ ∧ ∃ (r : ℕ) (C' : Fin r → AuxStruct209 K g), (C.map τ).ringHomDef_38 C' := by
  have hs : IsUnit (small g : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have : FaithfulSMul K (AlgebraicClosure K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨T, hT⟩ := cells.aux_sym_9819 K (AlgebraicClosure K) g C hg hs hC
  let L := IntermediateField.adjoin K (T : Set (AlgebraicClosure K))
  have hfd : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨r, C'', hC''⟩ := hT L.toSubalgebra (IntermediateField.subset_adjoin _ _)
  obtain ⟨τ, hτ⟩ := hP L hfd
  let i : L.toSubalgebra →+* L :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs' : IsUnit (small g : L.toSubalgebra) := by simpa using hs.map (algebraMap K L.toSubalgebra)
  have h := of_ring_hom_lem_27 cells hg (τ.comp i) _ C'' hs' (of_ring_hom_lem_37 hC _) hC''
  rw [aux_eq_lem_195] at h
  exact ⟨τ.comp (algebraMap K L), hτ, r, _, h⟩

end AuxNs1580

theorem AuxNs1580 : auxDef_4193 := by
  intro cells aux_sym_6138 g hg
  refine ⟨fun R R' ι _ _ ρ C C' hs hC aux_sym_8119 => AuxNs1580.of_ring_hom_lem_27 cells hg ρ C C' hs hC aux_sym_8119,
    fun G C hC => ?_⟩
  obtain ⟨τ, ⟨N, hN, hτ⟩, r, C', h⟩ := AuxNs1580.ring_hom_exists_of_alg_hom_lem_3 cells hg C hC
    (fun τ => ∃ N > 0, G.AuxNs1018 N τ) fun L _ _ hfd => by
      obtain ⟨N, hN, τ, hτ⟩ := aux_sym_6138 G L hfd
      exact ⟨τ, N, hN, hτ⟩
  exact ⟨N, hN, τ, r, C', hτ, h⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
