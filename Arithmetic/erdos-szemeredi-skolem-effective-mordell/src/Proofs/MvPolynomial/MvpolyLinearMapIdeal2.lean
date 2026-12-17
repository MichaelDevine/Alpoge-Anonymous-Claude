module
public import Proofs.Measure.MeasureDerivationMvpoly2
public import Proofs.Derivation.DerivationKaehlerMvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

variable (B : Type) {K ι : Type} [CommRing B] [Field K] [Algebra B K]

def aux_sym_2624 (y : ι → K) : Subalgebra B K :=
  Algebra.adjoin B (Set.range fun p : ι × ι => y p.1 / y p.2)

theorem aux_mem_lem_344 (y : ι → K) (a c : ι) : y a / y c ∈ aux_sym_2624 B y :=
  Algebra.subset_adjoin ⟨(a, c), rfl⟩

theorem aux_le_lem_5972 (y : ι → K) (c : ι) : aux_sym_7565 B y c ≤ aux_sym_2624 B y :=
  Algebra.adjoin_mono (by rintro _ ⟨a, rfl⟩; exact ⟨(a, c), rfl⟩)

def auxDef_6989 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (aux_sym_2624 B y)ˣ where
  val := ⟨y a / y o, aux_mem_lem_344 B y a o⟩
  inv := ⟨y o / y a, aux_mem_lem_344 B y o a⟩
  val_inv := Subtype.ext (by simp [div_mul_div_cancel₀ (hy o), hy a])
  inv_val := Subtype.ext (by simp [div_mul_div_cancel₀ (hy a), hy o])

def algHomDef_263 (y : ι → K) (c : ι) : aux_sym_7565 B y c →ₐ[B] aux_sym_2624 B y :=
  Subalgebra.inclusion (aux_le_lem_5972 B y c)

def linearMapDef_50 (y : ι → K) (o : ι) (m : ℕ) : aux_sym_2433 B y m →ₗ[B] aux_sym_2624 B y where
  toFun s := ⟨s / y o ^ m, aux_le_lem_5972 B y o (aux_mem_lem_1704 s.2 o)⟩
  map_add' _ _ := Subtype.ext (add_div _ _ _)
  map_smul' _ _ := Subtype.ext (smul_div_assoc _ _ _)

abbrev aux_decl_31 (y : ι → K) : Ideal (MvPolynomial ι B) := RingHom.ker (aeval (R := B) y)

variable (T : Type) [CommRing T] [Algebra B T]

def auxDef_4159 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (T ⊗[B] aux_sym_2624 B y)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight (R := B) (A := T) (B := aux_sym_2624 B y)).toMonoidHom
    (auxDef_6989 B hy o a)

abbrev mvpolyIdealAlgHomDef_19 (y : ι → K) : Ideal (MvPolynomial ι T) :=
  (aux_decl_31 B y).map (MvPolynomial.map (algebraMap B T))

def linearMapDef_110 {M : Type} [AddCommGroup M] [Module B M] (l : M →ₗ[B] B) : T ⊗[B] M →ₗ[T] T :=
  (AlgebraTensorModule.rid B T T).toLinearMap ∘ₗ l.baseChange T

def auxDef_12144 (y : ι → K) : Prop :=
  ∀ a c, (1 : T) ⊗ₜ[B] (⟨_, aux_mem_lem_2352 y a c⟩ : aux_sym_7565 B y c) ∈
    nonZeroDivisors (T ⊗[B] aux_sym_7565 B y c)

def algHomDef_107 (y : ι → K) : Prop :=
  ∀ c, Function.Injective (Algebra.TensorProduct.map (AlgHom.id T T) (algHomDef_263 B y c))

def linearMapDef_108 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  ∀ m, n ≤ m → Function.Injective ((linearMapDef_50 B y o m).baseChange T) ∧
    ∀ z : T ⊗[B] aux_sym_2624 B y, (∀ c, (((auxDef_4159 B T hy o c)⁻¹ : (T ⊗[B] aux_sym_2624 B y)ˣ) :
      T ⊗[B] aux_sym_2624 B y) ^ m * z ∈ subalgebraDef_21 T (auxDef_4159 B T hy o) c) ↔
        z ∈ LinearMap.range ((linearMapDef_50 B y o m).baseChange T)

def AuxNs168 [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  Function.Injective (algebraMap T (T ⊗[B] aux_sym_2624 B y)) ∧ algHomDef_107 B T y ∧
    aux_decl_704 (mvpolyIdealAlgHomDef_19 B T y) (auxDef_4159 B T hy o) ∧
    (∀ q m, n ≤ m → mvpolyLinearMapIdealDef_2 (mvpolyIdealAlgHomDef_19 B T y) q m) ∧ linearMapDef_108 B T hy o n

def auxDef_9852 {A : Type} [CommRing A] {g : ℕ} (u : A) (i : Fin g) : A :=
  if (i : ℕ) = 0 then 1 else u

end aux_sym_5167.aux_sym_6953.AuxNs1443
