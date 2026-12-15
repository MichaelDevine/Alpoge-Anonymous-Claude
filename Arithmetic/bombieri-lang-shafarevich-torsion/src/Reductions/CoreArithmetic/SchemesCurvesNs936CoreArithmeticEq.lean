import Mathlib

namespace SchemesCurvesNs936

variable {k S T : Type*} [CommRing k] [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

theorem core_arithmetic_eq_lem_18074 (f : S →ₐ[k] T) (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom)
    {s s' : S} (h : f s = f s') : f (D s) = f (D s') := by
  have det_exists_lem_30 : s - s' ∈ RingHom.ker f.toRingHom := by
    simp [RingHom.mem_ker, h]
  have hD' := hD _ det_exists_lem_30
  rw [RingHom.mem_ker, map_sub D s s'] at hD'
  have h2 : f (D s) - f (D s') = 0 := by
    rw [← map_sub f (D s) (D s')]
    exact hD'
  exact eq_of_sub_eq_zero h2

noncomputable def surjDef_16 (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S) : T → T :=
  fun t => f (D (Function.surjInv hf t))

theorem core_arithmetic_eq_of_surj_lem_14 (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) (s : S) :
    surjDef_16 f hf D (f s) = f (D s) := by
  have h : f (Function.surjInv hf (f s)) = f s := Function.surjInv_eq hf (f s)
  have h2 := core_arithmetic_eq_lem_18074 f D hD h
  exact h2

theorem core_arithmetic_eq_of_surj_lem_12 (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) :
    ∀ t t' : T, surjDef_16 f hf D (t + t')
      = surjDef_16 f hf D t + surjDef_16 f hf D t' := by
  intro t t'
  obtain ⟨a, rfl⟩ := hf t
  obtain ⟨b, rfl⟩ := hf t'
  rw [← map_add f a b]
  simp only [core_arithmetic_eq_of_surj_lem_14 f hf D hD]
  rw [map_add D a b, map_add f (D a) (D b)]

theorem core_arithmetic_eq_of_surj_lem_6 (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) :
    ∀ (c : k) (t : T), surjDef_16 f hf D (c • t) = c • surjDef_16 f hf D t := by
  intro c t
  obtain ⟨a, rfl⟩ := hf t
  have h1 : f (c • a) = c • f a := map_smul f c a
  have h2 : D (c • a) = c • D a := by
    simp
  have h3 : f (c • D a) = c • f (D a) := map_smul f c (D a)
  rw [← h1]
  simp only [core_arithmetic_eq_of_surj_lem_14 f hf D hD]
  rw [h2]
  exact h3

noncomputable def surjDef_22 (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) : T →ₗ[k] T where
  toFun := surjDef_16 f hf D
  map_add' := core_arithmetic_eq_of_surj_lem_12 f hf D hD
  map_smul' := core_arithmetic_eq_of_surj_lem_6 f hf D hD

theorem core_arithmetic_eq_zero_of_surj_lem (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) :
    surjDef_16 f hf D 1 = 0 := by
  have h : (1 : T) = f 1 := (map_one f).symm
  rw [h]
  rw [core_arithmetic_eq_of_surj_lem_14 f hf D hD, D.map_one_eq_zero, map_zero]

theorem core_arithmetic_eq_of_surj_lem_16 (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) :
    ∀ a b : T, surjDef_16 f hf D (a * b)
      = a • surjDef_16 f hf D b + b • surjDef_16 f hf D a := by
  intro a b
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  rw [← map_mul f x y]
  simp only [core_arithmetic_eq_of_surj_lem_14 f hf D hD]
  rw [D.leibniz]
  simp [smul_eq_mul]

noncomputable def surjDef_20 (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) :
    Derivation k T T where
  toLinearMap := surjDef_22 f hf D hD
  map_one_eq_zero' := core_arithmetic_eq_zero_of_surj_lem f hf D hD
  leibniz' := core_arithmetic_eq_of_surj_lem_16 f hf D hD

@[simp]
theorem core_arithmetic_eq_of_surj_lem (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) (s : S) :
    surjDef_20 f hf D hD (f s) = f (D s) :=
  core_arithmetic_eq_of_surj_lem_14 f hf D hD s

theorem core_arithmetic_eq_of_surj_lem_18 (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom)
    (E : Derivation k T T) (hE : ∀ s : S, E (f s) = f (D s)) :
    E = surjDef_20 f hf D hD := by
  ext t
  obtain ⟨x, rfl⟩ := hf t
  rw [hE x, core_arithmetic_eq_of_surj_lem]

theorem ideal_abs_exists_of_surj_lem (f : S →ₐ[k] T) (hf : Function.Surjective f) (J : Ideal S) :
    Ideal.map f.toRingHom
        (Ideal.span {x : S | ∃ D : Derivation k S S,
          (∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) ∧
            ∃ g ∈ J, x = D g})
      ≤ Ideal.span {y : T | ∃ D' : Derivation k T T,
          ∃ g' ∈ Ideal.map f.toRingHom J, y = D' g'} := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro y ⟨x, ⟨D, hD, g, hg, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨surjDef_20 f hf D hD, f.toRingHom g,
    Ideal.mem_map_of_mem _ hg, ?_⟩
  simp

end SchemesCurvesNs936
