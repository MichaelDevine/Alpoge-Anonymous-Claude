module
public import Proofs.Scheme.SchemeSheafNumberField3

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField Module MvPolynomial

def numberFieldAlgHomDef_18 {k F : Type} [Field k] [NumberField k] [Field F] [Algebra k F] (M : ℕ) (θ : 𝓞 k)
    (y : Fin (M + 1) → F) (j : Fin (2 * M + 1 + 1)) : F :=
  y ⟨j / 2, by have := j.isLt; omega⟩ * algebraMap k F (θ : k) ^ (j.val % 2)

def derivationKaehlerMatrixDef {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)) (E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K) : Prop :=
  ∀ v : Fin n → K, E (exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (v i)) =
    (Matrix.of fun i j => aux_sym_1508 j (v i)).det

namespace AuxNs4306

variable {k : Type} [Field k] [NumberField k] (V : AuxNs4306 k)

instance witt_lem_2 : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

noncomputable def aux_sym_3969 (θ : 𝓞 k) : Fin (2 * V.M + 1 + 1) → V.K :=
  numberFieldAlgHomDef_18 V.M θ fun i => V.coord i / V.coord 0

theorem aux_eq_lem_8113 (θ : 𝓞 k) : V.aux_sym_3969 θ 0 = 1 := by
  simp [aux_sym_3969, numberFieldAlgHomDef_18, div_self (V.aux_sym_10820 0)]

theorem aux_ne_zero_lem_400 (θ : 𝓞 k) (hθ : θ ≠ 0) (j : Fin (2 * V.M + 1 + 1)) :
    V.aux_sym_3969 θ j ≠ 0 := by
  have h : (θ : k) ≠ 0 := by exact_mod_cast hθ
  exact mul_ne_zero (div_ne_zero (V.aux_sym_10820 _) (V.aux_sym_10820 0))
    (pow_ne_zero _ ((map_ne_zero (algebraMap k V.K)).2 h))

def sheafMvpolyLocalRingDef (θ : 𝓞 k) (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) : Prop :=
  ∀ x ∈ D.support, ∀ j : Fin (2 * V.M + 1 + 1),
    x ∈ (V.aux_sym_7565 ⟨j / 2, by have := j.isLt; omega⟩).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.aux_sym_3969 θ i / V.aux_sym_3969 θ j) g

def sheafLocalRingAlgHomDef (D : V.X.IdealSheafData) (x : V.X) (u : V.K) : Prop :=
  u ≠ 0 ∧ AuxNs1037 x u ∧ ∀ f : V.K, AuxNs1037 x f →
    (∀ z : V.X, z ⤳ x → z ∈ D.support →
      ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z), algebraMap _ V.K c = f) →
    AuxNs1037 x (f * u⁻¹)

structure AuxNs484 (D : V.X.IdealSheafData) where
  θ : 𝓞 k
  fld_1915 : θ ≠ 0
  intermediate_field_fld_4 : IntermediateField.adjoin ℚ {(θ : k)} = ⊤
  intermediate_field_fld : IntermediateField.adjoin ℚ (Set.range (V.aux_sym_3969 θ)) = ⊤
  aux_sym_1508 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  aux_sym_3760 : ∀ j, V.sheafMvpolyLocalRingDef θ D (g j)
  span : ∀ G e, G.IsHomogeneous e → V.sheafMvpolyLocalRingDef θ D G → G ∈ Ideal.span (Set.range g)
  proper : ∃ j, aeval (V.aux_sym_3969 θ) (g j) ≠ 0

variable {V}

noncomputable def AuxNs484.aux_sym_163 {D : V.X.IdealSheafData} (d : V.AuxNs484 D) : aux_sym_4157.Pair where
  K := V.K
  M := 2 * V.M + 1
  x := V.aux_sym_3969 d.θ
  x_zero := V.aux_eq_lem_8113 d.θ
  x_ne := V.aux_ne_zero_lem_400 d.θ d.fld_1915
  intermediate_field_fld_3 := d.intermediate_field_fld
  n := V.dim
  aux_sym_1508 := d.aux_sym_1508
  r := d.r
  g := d.g
  deg := d.deg
  homogeneous := d.homogeneous
  proper := d.proper

end AuxNs4306

end aux_sym_5167.V.aux_sym_956
