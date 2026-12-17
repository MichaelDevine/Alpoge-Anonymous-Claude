import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



open CategoryTheory AlgebraicGeometry KaehlerDifferential

namespace AuxNs5444

lemma of_scheme_lem_8 {X Y : Scheme.{0}} (f : X ⟶ Y) [GeometricallyIntegral f] :
    GeometricallyConnected f :=
  ⟨fun _ _ y _ fst snd h =>
    haveI := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) y fst snd h
    inferInstance⟩

lemma scheme_alg_hom_of_number_field_lem (F : Type) [Field F] [NumberField F] :
    IsProper (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  infer_instance

lemma ring_hom_of_number_field_lem (F K : Type) [Field F] [NumberField F] [Field K] : Finite (F →+* K) := by
  by_cases hK : CharZero K
  · exact Finite.of_equiv _ (RingHom.equivRatAlgHom F K).symm
  · have : IsEmpty (F →+* K) :=
      ⟨fun φ => hK ((RingHom.charZero_iff (φ.comp (algebraMap ℚ F)).injective).mp inferInstance)⟩
    infer_instance

lemma aux_lem_3895 (F K : Type) [Field F] [NumberField F] [Field K]
    (S : Set (Spec (.of K) ⟶ Spec (.of F))) : S.Finite := by
  have := ring_hom_of_number_field_lem F K
  refine (Set.finite_range fun φ : F →+* K => Spec.map (CommRingCat.ofHom φ)).subset ?_
  intro t _
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  exact ⟨φ.hom, rfl⟩

abbrev aux_sym_104 {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) (t : C.field)
    (c : C.X → C.field) (aux_sym_8036 : D (Base C.hom) C.field t ≠ 0)
    (h_step_206 : ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart2 C.hom U (e • D (Base C.hom) C.field t) ∧
      ∀ z ∈ U, AuxNs5534 z (e / c z)) : AuxStruct314 where
  X := C.X
  T := Spec (.of F)
  π := C.hom
  b := Spec.map (CommRingCat.ofHom (algebraMap ℚ F))
  scheme_alg_hom_of_number_field_lem := scheme_alg_hom_of_number_field_lem F
  connected := of_scheme_lem_8 C.hom
  θ := D (Base C.hom) C.field t
  ne := aux_sym_8036
  c := c
  aux_sym_7565 := h_step_206

end AuxNs5444

theorem AuxNs5444 : auxDef_4414 := by
  intro _ cf cc sl gen F _ _ C hg
  obtain ⟨t, c, hcan, aux_sym_8036, h_step_206⟩ := cc F C
  let Φ := AuxNs5444.aux_sym_104 C t c aux_sym_8036 h_step_206
  have h_step_45800 : auxDef_7880 c := fun y => (sl Φ y).2.1
  have hgen : auxDef_7456 C.hom c := fun y => by
    obtain ⟨m, hm, s, hs, hu⟩ := cf F C t c hcan hg y
    exact ⟨m, hm, ⊤, s, trivial, fun z _ => hs z, hu⟩
  have : CompactSpace C.X := QuasiCompact.compactSpace_of_compactSpace C.hom
  obtain ⟨m, hm, ν, W, V, η, hcov, hW⟩ := gen C.X (Spec (.of F)) C.hom c (fun _ => ⊤) h_step_45800 hgen
    (fun _ => trivial)
  classical
  let s : Fin ν → C.field := fun i => if (V i : Set (Spec (.of F))).Nonempty then η i else 0
  refine ⟨Φ, 𝟙 _, 𝟙 _, ν, s, m, hgen, fun K _ C' => AuxNs5444.aux_lem_3895 F K _,
    IsPullback.of_id_fst, hm, fun (y : C.X) => ?_⟩
  have h_step_52055 : c y ≠ 0 := (hcan.2 y).1
  have hreg : ∀ i, s i / c y ^ m ∈ aux_sym_5398 y := fun i => by
    by_cases h : (V i : Set (Spec (.of F))).Nonempty
    · obtain ⟨p, hp⟩ := h
      have hy : C.hom y ∈ V i := Subsingleton.elim p (C.hom y) ▸ hp
      rw [show s i = η i from ite_eq_left_iff.mpr fun h => (h ⟨p, hp⟩).elim]
      exact (hW i).2.2.2.1 y hy
    · rw [show s i = 0 from ite_eq_right_iff.mpr fun h' => (h h').elim, zero_div]
      exact (aux_sym_5398 y).zero_mem
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.symm ▸ trivial : y ∈ ⨆ i, W i)
  have h_step_1174 : C.hom y ∈ V i := (hW i).2.1 hi
  have hinv : (c y ^ m)⁻¹ * c y ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ h_step_52055)
  have h1 : (1 : C.field) ∈ aux_sym_5398 y := (aux_sym_5398 y).one_mem
  refine ⟨(c y ^ m)⁻¹, ⟨fun j => ?_, i, ?_⟩, fun _ => ?_, 0, ?_⟩
  · change (c y ^ m)⁻¹ * s j ∈ aux_sym_5398 (X := C.X) y
    rw [mul_comm, ← div_eq_mul_inv]
    exact hreg j
  · have hs : s i = η i := ite_eq_left_iff.mpr fun h => (h ⟨_, h_step_1174⟩).elim
    change AuxNs5534 (X := C.X) y ((c y ^ m)⁻¹ * s i)
    rw [mul_comm, ← div_eq_mul_inv, hs]
    exact (hW i).2.2.2.2 y hi
  · change (c y ^ m)⁻¹ * c y ^ m * (![1] : Fin 1 → C.field) _ ∈ aux_sym_5398 (X := C.X) y
    simp [hinv]
  · change AuxNs5534 (X := C.X) y ((c y ^ m)⁻¹ * c y ^ m * (![1] : Fin 1 → C.field) 0)
    simp only [hinv, Matrix.cons_val_zero, mul_one]
    exact ⟨one_ne_zero, h1, by simp⟩

end aux_sym_5167.AuxNs2369.AuxNs409
