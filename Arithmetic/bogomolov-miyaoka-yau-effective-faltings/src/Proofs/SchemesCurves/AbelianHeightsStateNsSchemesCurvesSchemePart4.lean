import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



open CategoryTheory AlgebraicGeometry KaehlerDifferential

namespace SchemesCurvesNs768

lemma schemes_curves_prop_of_scheme_lem_14 {X Y : Scheme.{0}} (f : X ⟶ Y) [GeometricallyIntegral f] :
    GeometricallyConnected f :=
  ⟨fun _ _ y _ fst snd h =>
    haveI := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) y fst snd h
    inferInstance⟩

lemma schemes_curves_prop_lem_734 (F : Type) [Field F] [NumberField F] :
    IsProper (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  infer_instance

lemma schemes_curves_eq_lem_4046 (F K : Type) [Field F] [NumberField F] [Field K] : Finite (F →+* K) := by
  by_cases hK : CharZero K
  · exact Finite.of_equiv _ (RingHom.equivRatAlgHom F K).symm
  · have : IsEmpty (F →+* K) :=
      ⟨fun φ => hK ((RingHom.charZero_iff (φ.comp (algebraMap ℚ F)).injective).mp inferInstance)⟩
    infer_instance

lemma mvpoly_poly_abs_exists_lem_2 (F K : Type) [Field F] [NumberField F] [Field K]
    (S : Set (Spec (.of K) ⟶ Spec (.of F))) : S.Finite := by
  have := schemes_curves_eq_lem_4046 F K
  refine (Set.finite_range fun φ : F →+* K => Spec.map (CommRingCat.ofHom φ)).subset ?_
  intro t _
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  exact ⟨φ.hom, rfl⟩

abbrev mvpolyPolyAbsDef {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (t : C.field)
    (c : C.X → C.field) (coeff_ne_zero_of_val_lem : D (Base C.hom) C.field t ≠ 0)
    (h_step_hyp_260 : ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart C.hom U (e • D (Base C.hom) C.field t) ∧
      ∀ z ∈ U, IsUnitAt z (e / c z)) : SchemesCurvesNs914 where
  X := C.X
  T := Spec (.of F)
  π := C.hom
  b := Spec.map (CommRingCat.ofHom (algebraMap ℚ F))
  schemes_curves_prop_lem_734 := schemes_curves_prop_lem_734 F
  connected := schemes_curves_prop_of_scheme_lem_14 C.hom
  θ := D (Base C.hom) C.field t
  ne := coeff_ne_zero_of_val_lem
  c := c
  artin_galois_eq_lem_7100 := h_step_hyp_260

end SchemesCurvesNs768

theorem SchemesCurvesNs768 : IsCoreArithmeticEqPred938 := by
  intro _ cf cc sl gen F _ _ C hg
  obtain ⟨t, c, hcan, coeff_ne_zero_of_val_lem, h_step_hyp_260⟩ := cc F C
  let Φ := SchemesCurvesNs768.mvpolyPolyAbsDef C t c coeff_ne_zero_of_val_lem h_step_hyp_260
  have h_card_exists_hyp : IsCoreArithmeticNeZeroPred26 c := fun y => (sl Φ y).2.1
  have hgen : IsSchemesCurvesExistsPred96 C.hom c := fun y => by
    obtain ⟨m, hm, s, hs, hu⟩ := cf F C t c hcan hg y
    exact ⟨m, hm, ⊤, s, trivial, fun z _ => hs z, hu⟩
  have : CompactSpace C.X := QuasiCompact.compactSpace_of_compactSpace C.hom
  obtain ⟨m, hm, ν, W, V, η, hcov, hW⟩ := gen C.X (Spec (.of F)) C.hom c (fun _ => ⊤) h_card_exists_hyp hgen
    (fun _ => trivial)
  classical
  let s : Fin ν → C.field := fun i => if (V i : Set (Spec (.of F))).Nonempty then η i else 0
  refine ⟨Φ, 𝟙 _, 𝟙 _, ν, s, m, hgen, fun K _ C' => SchemesCurvesNs768.mvpoly_poly_abs_exists_lem_2 F K _,
    IsPullback.of_id_fst, hm, fun (y : C.X) => ?_⟩
  have h_mem_hyp_4048 : c y ≠ 0 := (hcan.2 y).1
  have hreg : ∀ i, s i / c y ^ m ∈ localRing y := fun i => by
    by_cases h : (V i : Set (Spec (.of F))).Nonempty
    · obtain ⟨p, hp⟩ := h
      have hy : C.hom y ∈ V i := Subsingleton.elim p (C.hom y) ▸ hp
      rw [show s i = η i from ite_eq_left_iff.mpr fun h => (h ⟨p, hp⟩).elim]
      exact (hW i).2.2.2.1 y hy
    · rw [show s i = 0 from ite_eq_right_iff.mpr fun h' => (h h').elim, zero_div]
      exact (localRing y).zero_mem
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.symm ▸ trivial : y ∈ ⨆ i, W i)
  have h_witt_ne_hyp : C.hom y ∈ V i := (hW i).2.1 hi
  have hinv : (c y ^ m)⁻¹ * c y ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ h_mem_hyp_4048)
  have h1 : (1 : C.field) ∈ localRing y := (localRing y).one_mem
  refine ⟨(c y ^ m)⁻¹, ⟨fun j => ?_, i, ?_⟩, fun _ => ?_, 0, ?_⟩
  · change (c y ^ m)⁻¹ * s j ∈ localRing (X := C.X) y
    rw [mul_comm, ← div_eq_mul_inv]
    exact hreg j
  · have hs : s i = η i := ite_eq_left_iff.mpr fun h => (h ⟨_, h_witt_ne_hyp⟩).elim
    change IsUnitAt (X := C.X) y ((c y ^ m)⁻¹ * s i)
    rw [mul_comm, ← div_eq_mul_inv, hs]
    exact (hW i).2.2.2.2 y hi
  · change (c y ^ m)⁻¹ * c y ^ m * (![1] : Fin 1 → C.field) _ ∈ localRing (X := C.X) y
    simp [hinv]
  · change IsUnitAt (X := C.X) y ((c y ^ m)⁻¹ * c y ^ m * (![1] : Fin 1 → C.field) 0)
    simp only [hinv, Matrix.cons_val_zero, mul_one]
    exact ⟨one_ne_zero, h1, by simp⟩

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
