module
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Ideal.Cotangent

@[expose] public section

namespace CoreArithmeticNs3048

variable (P : Type*) {S : Type*} [CommRing P] [CommRing S] [Algebra P S]

def idealIdealDef_48 (I : Ideal S) : Ideal S where
  carrier := {c | ∃ δ : Derivation P S I.Cotangent, ∀ f : I, δ f = c • I.toCotangent f}
  add_mem' := by
    rintro a b ⟨δ, hδ⟩ ⟨ε, hε⟩
    exact ⟨δ + ε, fun f ↦ by simp [hδ, hε, add_smul]⟩
  zero_mem' := ⟨0, fun f ↦ by simp⟩
  smul_mem' := by
    rintro a b ⟨δ, hδ⟩
    exact ⟨a • δ, fun f ↦ by simp [hδ, mul_smul]⟩

variable {P}

theorem matrix_linear_eq_of_ideal_lem_100 {I : Ideal S} {c : S} :
    c ∈ idealIdealDef_48 P I ↔
      ∃ δ : Derivation P S I.Cotangent, ∀ f : I, δ f = c • I.toCotangent f := Iff.rfl

theorem ideal_le_lem_108 (I : Ideal S) : I ≤ idealIdealDef_48 P I :=
  fun c hc ↦ ⟨0, fun f ↦ by rw [Derivation.zero_apply, Ideal.Cotangent.smul_eq_zero_of_mem hc]⟩

private theorem matrix_linear_mem_of_ideal_lem_80 {k : Type*} [CommRing k] [Algebra k S] {I : Ideal S}
    (E : Derivation k S S) (hI : ∀ f ∈ I, E f ∈ I) {x : S} (hx : x ∈ I ^ 2) : E x ∈ I ^ 2 := by
  rw [sq] at hx ⊢
  refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul ha (hI b hb)) (Ideal.mul_mem_mul hb (hI a ha))
  · rw [map_add]
    exact add_mem hx hy

private def idealDef_170 {k : Type*} [CommRing k] [Algebra k S] {I : Ideal S}
    (E : Derivation k S S) (hI : ∀ f ∈ I, E f ∈ I) : I.Cotangent →+ I.Cotangent :=
  QuotientAddGroup.lift (I • ⊤ : Submodule S I).toAddSubgroup
    { toFun := fun f ↦ I.toCotangent ⟨E f, hI f f.2⟩
      map_zero' := by
        rw [← map_zero I.toCotangent]
        exact congrArg _ (Subtype.ext (by simp))
      map_add' := fun f g ↦ by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (by simp)) }
    (fun x hx ↦ by
      rw [AddMonoidHom.mem_ker]
      change I.toCotangent _ = 0
      rw [Ideal.toCotangent_eq_zero]
      refine matrix_linear_mem_of_ideal_lem_80 E hI ?_
      rw [← Ideal.toCotangent_eq_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx)

private theorem matrix_linear_eq_of_ideal_lem_74 {k : Type*} [CommRing k] [Algebra k S] {I : Ideal S}
    (E : Derivation k S S) (hI : ∀ f ∈ I, E f ∈ I) (f : I) :
    idealDef_170 E hI (I.toCotangent f) = I.toCotangent ⟨E f, hI f f.2⟩ :=
  rfl

private theorem matrix_linear_eq_of_ideal_lem_22 {k : Type*} [CommRing k] [Algebra k S] {I : Ideal S}
    (E : Derivation k S S) (hI : ∀ f ∈ I, E f ∈ I) (s : S) (n : I.Cotangent) :
    idealDef_170 E hI (s • n) = E s • n + s • idealDef_170 E hI n := by
  obtain ⟨f, rfl⟩ := I.toCotangent_surjective n
  rw [← map_smul, matrix_linear_eq_of_ideal_lem_74, matrix_linear_eq_of_ideal_lem_74, ← map_smul, ← map_smul,
    ← map_add]
  refine congrArg _ (Subtype.ext ?_)
  simp only [Submodule.coe_smul, Submodule.coe_add, smul_eq_mul, Derivation.leibniz]
  ring

theorem matrix_linear_mem_of_ideal_lem_38 {k : Type*} [CommRing k] [Algebra k S] {I : Ideal S}
    (E : Derivation k S S) (hP : ∀ p : P, E (algebraMap P S p) ∈ (algebraMap P S).range)
    (hI : ∀ f ∈ I, E f ∈ I) {c : S} (hc : c ∈ idealIdealDef_48 P I) :
    E c ∈ idealIdealDef_48 P I := by
  obtain ⟨δ, hδ⟩ := hc
  set L := idealDef_170 E hI
  have hD : ∀ a b : S, L (δ (a * b)) - δ (E (a * b)) =
      a • (L (δ b) - δ (E b)) + b • (L (δ a) - δ (E a)) := by
    intro a b
    rw [δ.leibniz, map_add, matrix_linear_eq_of_ideal_lem_22, matrix_linear_eq_of_ideal_lem_22, E.leibniz, smul_eq_mul,
      smul_eq_mul, map_add, δ.leibniz, δ.leibniz]
    simp only [smul_sub]
    abel
  have hA : ∀ p : P, L (δ (algebraMap P S p)) - δ (E (algebraMap P S p)) = 0 := by
    intro p
    obtain ⟨q, hq⟩ := hP p
    rw [← hq]
    simp [Derivation.map_algebraMap]
  refine ⟨Derivation.mk' { toFun := fun s ↦ L (δ s) - δ (E s), map_add' := ?_, map_smul' := ?_ } hD,
    fun f ↦ ?_⟩
  · intro a b
    simp only [map_add]
    abel
  · intro p s
    rw [RingHom.id_apply, Algebra.smul_def, hD, hA, smul_zero, add_zero, algebraMap_smul]
  · have h2 : δ (E f) = c • I.toCotangent ⟨E f, hI f f.2⟩ := hδ ⟨E f, hI f f.2⟩
    change L (δ f) - δ (E f) = E c • I.toCotangent f
    rw [hδ f, matrix_linear_eq_of_ideal_lem_22, matrix_linear_eq_of_ideal_lem_74, h2, add_sub_cancel_right]

end CoreArithmeticNs3048
