module
public import Proofs.Measure.MeasureMvpolyLinIndepDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']

def auxDef_155 (π : AuxNs4935 F B) (π' : AuxNs4935 F B') {𝒟 : auxDef_12311 F B T}
    {h_step_43268 : auxDef_12311 F B' T'} (φ : 𝒟.AuxStruct150 h_step_43268) : Prop :=
  (∀ v : aux_sym_2624 B F.coord, (φ.ring_hom_fld_5 v : K) = v) ∧
    (∀ t (v : aux_sym_2624 B F.coord), φ.onFun (t ⊗ₜ v) = φ.aux_sym_9295 t ⊗ₜ φ.ring_hom_fld_5 v) ∧ ∀ b i,
      algebraMap B' T' (π'.aux_sym_257 b * φ.onBase (π.fld_1200.minor π.base)) * φ.matrix b i =
        algebraMap B' T' (φ.onBase (π.aux_decl_4 π'.base b i))

def ringHomAlgHomDef_14 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : AuxNs4935 F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : AuxNs4935 F B') (𝒟 : auxDef_12311 F B T) (h_step_43268 : auxDef_12311 F B' T')
    (β : B →ₐ[R] B') (j : T →+* T'), (∀ b, algebraMap B' K (β b) = algebraMap B K b) →
    (∀ b, j (algebraMap B T b) = algebraMap B' T' (β b)) → π.AuxNs1447 𝒟 → π'.AuxNs1447 h_step_43268 →
      ∃ φ : 𝒟.AuxStruct150 h_step_43268, φ.onBase = β ∧ φ.aux_sym_9295 = j ∧ auxDef_155 π π' φ

def auxDef_11729 : Prop := matrixDetAlgHomDef_2 → ringHomAlgHomDef_38 → auxDef_13773 → ringHomAlgHomDef_14

def algHomDef_142 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : AuxNs4935 F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : AuxNs4935 F B') (𝒟 : auxDef_12311 F B T) (h_step_43268 : auxDef_12311 F B' T')
    (μ : auxDef_5278 𝒟) (μ' : auxDef_5278 h_step_43268) (φ : 𝒟.AuxStruct150 h_step_43268), auxDef_7052 F B T →
    π.AuxNs1447 𝒟 → π'.AuxNs1447 h_step_43268 → π.algHomSumProdDef_2 μ → π'.algHomSumProdDef_2 μ' →
    (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) → auxDef_155 π π' φ →
      μ.AuxNs178 μ' φ.toAuxStruct202 1 1

def auxDef_8141 : Prop := matrixDetAlgHomDef_2 → algHomDef_142

def detAlgHomDef : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : AuxNs4935 F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : AuxNs4935 F B') (𝒟 : auxDef_12311 F B T) (h_step_43268 : auxDef_12311 F B' T')
    (φ : 𝒟.AuxStruct150 h_step_43268), 0 < g → (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) →
    auxDef_155 π π' φ → φ.matrix.det = 1

def auxDef_2899 : Prop := matrixDetAlgHomDef_2 → detAlgHomDef

def auxDef_1866 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : AuxNs4935 F B),
    (∀ E, F.scale (algebraMap R K (F.minor E)) =
      2 ^ (F.fld_1433 + g * F.fld_2171) * algebraMap R K (F.minor E)) ∧
    ∀ E j f, F.scale (π.fld_1200.field E j f) =
      2 ^ (F.fld_1433 + (g - 1) * F.fld_2171) * π.fld_1200.field E j (F.scale f)

def localizationAlgHomIUnionDef : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : AuxNs4083 R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h →
    AddSubgroup.closure
      (⋃ d : ℤ, {b : B | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b}) = ⊤ ∧
    AddSubgroup.closure (⋃ d : ℤ, {v : aux_sym_2624 B F.coord | F.scale v = 2 ^ d * (v : K)}) = ⊤ ∧
    ∀ c (v : aux_sym_2624 B F.coord), (v : K) ∈ aux_sym_7565 B F.coord c → v ∈ AddSubgroup.closure
      ((⋃ d : ℤ, {v : aux_sym_2624 B F.coord | F.scale v = 2 ^ d * (v : K)}) ∩
        {v | (v : K) ∈ aux_sym_7565 B F.coord c})

def localizationAlgHomDef : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : AuxNs4083 R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : AuxNs4935 F B) (𝒟 : auxDef_12311 F B T)
    (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h → π.AuxNs1447 𝒟 →
      ∃ Γ : 𝒟.RingHomAlgHomIUnionStruct, algHomDef_148 Γ

theorem aux_lem_31232 (h₁ : localizationAlgHomIUnionDef) (h₂ : AuxNs3) (h₃ : auxDef_13773) :
    localizationAlgHomDef := by
  intro R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ e he hs
  obtain ⟨g₁, g₂, g₃⟩ := h₁ R K g F B h e he
  have hc := (h₃ B K _ F.coord F.aux_sym_9665 F.origin).1
  refine ⟨⟨fun d => {b | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b},
    fun d => {v | F.scale v = 2 ^ d * (v : K)}, fun _ _ hb => hb, g₁, g₂, fun c v aux_sym_6589 => ?_,
    h₂ _ K (aux_sym_2624 B F.coord).val.toRingHom F.scale Subtype.val_injective g₂⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  rw [hs.2.2.1] at aux_sym_6589 ⊢
  exact AddSubgroup.closure_mono (Set.inter_subset_inter_right _ fun w hw => (hc c w).2 hw)
    (g₃ c v ((hc c v).1 aux_sym_6589))

def matrixDef_33 {𝒟 : auxDef_12311 F B T} (t : Tˣ) (φ : 𝒟.AuxStruct202 𝒟) : Prop :=
  (∀ (d : ℤ) (r : T) (v : aux_sym_2624 B F.coord), F.scale v = 2 ^ d * (v : K) →
    φ.onFun (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * φ.aux_sym_9295 r) ⊗ₜ v) ∧
    φ.matrix = Matrix.diagonal fun i => ((t ^ (-auxDef_13243 F i) : Tˣ) : T)

def localizationRingHomAlgHomDef_3 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : AuxNs4083 R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : AuxNs4935 F B) (𝒟 : auxDef_12311 F B T)
    (h : R) [IsLocalization.Away h B] (Γ : 𝒟.RingHomAlgHomIUnionStruct) (t : Tˣ) (σ : T →+* T),
    π.AuxNs1447 𝒟 → algHomDef_148 Γ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap B T (algebraMap R B r)) = (t : T) ^ d * algebraMap B T (algebraMap R B r)) →
      ∃ φ : 𝒟.AuxStruct202 𝒟, φ.aux_sym_9295 = σ ∧ matrixDef_33 t φ

def auxDef_12714 : Prop := auxDef_1866 → ringHomAlgHomDef_38 → localizationRingHomAlgHomDef_3

def detAlgHomDef_2 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : AuxNs4083 R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] [CommRing T]
    [Algebra B T] (π : AuxNs4935 F B) (𝒟 : auxDef_12311 F B T) (μ : auxDef_5278 𝒟) (t : Tˣ)
    (φ : 𝒟.AuxStruct202 𝒟), 0 < g → auxDef_7052 F B T → π.AuxNs1447 𝒟 → π.algHomSumProdDef_2 μ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.aux_sym_9295 (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r)) → matrixDef_33 t φ →
      μ.AuxNs178 μ φ 1 ((t ^ (F.aux_sym_4039 + F.fld_1433 + (g - 1 : ℤ) * F.fld_2171) :
        Tˣ) : T) ∧ φ.matrix.det = ((t ^ (-F.fld_1433 : ℤ) : Tˣ) : T)

def auxDef_8656 : Prop := auxDef_1866 → detAlgHomDef_2

end aux_sym_5167.aux_sym_6953.AuxNs1443
