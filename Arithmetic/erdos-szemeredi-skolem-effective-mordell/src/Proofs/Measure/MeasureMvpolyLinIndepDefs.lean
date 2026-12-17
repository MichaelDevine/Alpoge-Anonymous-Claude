module
public import Proofs.MvPolynomial.MvpolyLinearMapIdeal
public import Proofs.Measure.MeasureMvpolyFinrank
public import Proofs.Kaehler.KaehlerMvpolyMatrix

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

structure AuxNs4935 (F : AuxNs4083 R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K] where
  base : Fin g → F.fld_1262
  fld_1200 : AuxNs1344 B F.fld_1262 g F.coord
  deriv_eq : ∀ j f, fld_1200.deriv j f = F.deriv j f
  fld_2633 : fld_1200.fld_1612 = F.fld_1612
  aux_sym_3572 : fld_1200.volume = F.volume
  aux_sym_4906 : ∀ E, fld_1200.minor E = algebraMap R B (F.minor E)
  fld_1266 : IsUnit (fld_1200.minor base)
  injective : Function.Injective (algebraMap B K)
  smooth : ∀ c, Algebra.Smooth B (aux_sym_7565 B F.coord c)
  faithful : ∀ c, fld_1200.kaehlerDerivSumDef c
  aux_sym_6678 : mvpolyAevalDef_39 B F.coord
  aux_sym_597 : ∀ (T : Type) [CommRing T] [Algebra B T] (q m : ℕ), F.order ≤ m →
    mvpolyLinearMapIdealDef_2 (mvpolyIdealAlgHomDef_19 B T F.coord) q m
  rank_le : Module.rank B (aux_sym_2433 B F.coord F.order) ≤ (F.rank + 1 : ℕ)
  form : F.AuxNs781 → aux_sym_2433 B F.coord (F.order + 2) →ₗ[B] B
  fld_1752 : ∀ l γ, form l ⟨aux_sym_4545 F.coord γ, aux_sym_4486 _ _ _⟩ =
    algebraMap R B (F.aux_sym_530 l γ)
  sum_fld_4 : ∃ s : F.AuxNs781 → aux_sym_2433 B F.coord (F.order + 2), ∀ t, t = ∑ l, form l t • s l
  independent : ∀ (A : Type) [Field A] (x : B →+* A), (F.aux_sym_8494 : A) ≠ 0 →
    ∃ β : Fin F.rank → Fin F.order → F.fld_219,
      LinearIndependent A fun b (l : (Fin g → F.fld_1262) × Fin g × F.AuxNs781) => x (form l.2.2
        ⟨_, fld_1200.aux_mem_lem_2168 F.aux_sym_9665 l.1 l.2.1 F.origin
          (aux_sym_4486 _ F.coord (β b))⟩)
  exists_point : ∀ (A : Type) [Field A] (x : B →+* A),
    ∃ e : aux_sym_7565 B F.coord F.origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  fld_1221 : Algebra.FormallySmooth ℤ B
  fld_2353 : Algebra.FormallySmooth R B
  aux_sym_9004 : ∀ f, AuxNs1260 ℤ (fun i => algebraMap R B (F.frame f i))
    (algebraMap R B (F.jacobian f))

variable (F : AuxNs4083 R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
  [CommRing T] [Algebra B T]

abbrev auxDef_12311 : Type := aux_sym_2482 g F.order (F.order + 2) F.fld_219 B (aux_sym_2624 B F.coord) T
  (T ⊗[B] aux_sym_2624 B F.coord)

abbrev auxDef_7052 : Prop := AuxNs168 B T F.aux_sym_9665 F.origin F.order

abbrev auxDef_3034 : F.fld_219 → (T ⊗[B] aux_sym_2624 B F.coord)ˣ :=
  auxDef_4159 B T F.aux_sym_9665 F.origin

abbrev auxDef_11666 (m : ℕ) : T ⊗[B] aux_sym_2433 B F.coord m →ₗ[T] T ⊗[B] aux_sym_2624 B F.coord :=
  (linearMapDef_50 B F.coord F.origin m).baseChange T

variable {F B T}

abbrev auxDef_5278 (𝒟 : auxDef_12311 F B T) : Type :=
  𝒟.aux_sym_5061 (Fin F.order → F.fld_219) ((Fin g → F.fld_1262) × Fin g × F.AuxNs781)

namespace AuxNs4935

variable (π : AuxNs4935 F B)

def aux_sym_257 (i : Fin g) : B := auxDef_9852 (π.fld_1200.minor π.base) i

def aux_decl_4 (E : Fin g → F.fld_1262) (j i : Fin g) : B :=
  π.fld_1200.minor (Function.update E j (π.base i)) * π.aux_sym_257 i

def AuxNs1447 (𝒟 : auxDef_12311 F B T) : Prop :=
  𝒟.base = algebraMap B T ∧ (∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v) ∧
    𝒟.aux_sym_4269 = subalgebraDef_21 B (auxDef_6989 B F.aux_sym_9665 F.origin) ∧
    𝒟.aux_sym_7565 = subalgebraDef_21 T (auxDef_3034 F B T) ∧
    (∀ c, 𝒟.pole c = ((auxDef_3034 F B T c)⁻¹ : (T ⊗[B] aux_sym_2624 B F.coord)ˣ)) ∧
    𝒟.origin = F.origin ∧ ∀ i (v : aux_sym_2624 B F.coord),
      algebraMap B K (π.aux_sym_257 i) * (𝒟.derivation_fld i v : K) = π.fld_1200.field π.base i v

def algHomSumProdDef_2 {𝒟 : auxDef_12311 F B T} (μ : auxDef_5278 𝒟) : Prop :=
  (∀ β, (μ.func β : T ⊗[B] aux_sym_2624 B F.coord) = ∏ i, (auxDef_3034 F B T (β i) : T ⊗[B] _)) ∧
    ∀ E j l (ω : 𝒟.aux_sym_4531) (t : T ⊗[B] aux_sym_2433 B F.coord (F.order + 2)),
      algebraMap B T (π.fld_1200.minor π.base) • auxDef_11666 F B T _ t =
        ∑ i, algebraMap B T (π.aux_decl_4 E j i) • (ω : Fin g → T ⊗[B] aux_sym_2624 B F.coord) i →
      μ.form (E, j, l) ω = linearMapDef_110 B T (π.form l) t

end AuxNs4935

def algHomDef_148 {𝒟 : auxDef_12311 F B T} (Γ : 𝒟.RingHomAlgHomIUnionStruct) : Prop :=
  (∀ (d : ℤ) b, b ∈ Γ.fld_600 d ↔ F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b) ∧
    ∀ (d : ℤ) (v : aux_sym_2624 B F.coord), v ∈ Γ.degree d ↔ F.scale v = 2 ^ d * (v : K)

variable (F) in
def auxDef_13243 (i : Fin g) : ℤ :=
  if (i : ℕ) = 0 then F.fld_1433 + (g - 1 : ℤ) * F.fld_2171 else -F.fld_2171

end aux_sym_5167.aux_sym_6953.AuxNs1443
