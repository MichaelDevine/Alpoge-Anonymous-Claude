module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs2
public import Proofs.Measure.MeasureDerivationMvpoly2
public import Proofs.WittVector.WittMvpolyPolyDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial AuxNs60 Matrix aux_sym_5167.AuxNs256

structure AuxNs4832 (B E Θ : Type) (g : ℕ) where
  t : Θ → B
  D : (Fin g → E) → B
  R : Θ → E → E → Θ → B

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : AuxNs1802 k}

structure DerivationMatrixDetStruct2 {T : Type} [CommRing T] [Algebra k T] (M : AuxNs400 𝒮 T) (Λ : AuxNs4832 𝒮.Base E Θ 𝒮.dim) where
  η : E → Fin 𝒮.dim → M.fld_850
  det_eq : ∀ I, (Matrix.of fun i => η (I i)).det = algebraMap _ _ (Λ.D I)
  ℓ : Fin 𝒮.dim → 𝒮.AuxStruct121 → M.Lift
  sub_mem : ∀ b c c', M.aux_sym_3970.red (ℓ b c) - M.aux_sym_3970.red (ℓ b c') ∈ M.aux_sym_3970.overlap c c'
  fld_388 : ∀ f i, ∃ (v : Matrix (Fin 𝒮.dim) (Fin 𝒮.dim) M.fld_850) (d : 𝒮.AuxStruct121 → Derivation ℤ M.Lift M.Lift),
    (∀ c b, d c (algebraMap _ _ b) = algebraMap _ _ ((M.aux_sym_9004 f).part i b)) ∧
    (∀ c, ∀ z ∈ M.aux_sym_3970.aux_sym_4269 c, d c z ∈ M.aux_sym_3970.aux_sym_4269 c) ∧
    (∀ c z, d c z = d M.aux_sym_3970.origin z - ∑ a, ∑ b, v a b • (ℓ b c * M.aux_sym_3970.derivation_fld a z)) ∧
    ∀ a e e', 2 ^ 𝒮.dim * algebraMap _ _ (Λ.t a) ^ 2 * (η e ⬝ᵥ v *ᵥ η e') =
      ∑ c, algebraMap _ _ (Λ.R a e e' c) * (M.aux_sym_9004 f).part i (algebraMap _ _ (Λ.t c))

structure AuxStruct270 (𝒜 : AuxStruct20 𝒮) (Λ : AuxNs4832 𝒮.Base E Θ 𝒮.dim) where
  gen : DerivationMatrixDetStruct2 𝒜.gen Λ
  loc : ∀ a, DerivationMatrixDetStruct2 (𝒜.loc a) Λ
  res : ∀ a e, (𝒜.res a).matrix *ᵥ (fun i => (𝒜.res a).aux_sym_9295 ((𝒜.loc a).aux_sym_3970.base ((loc a).η e i))) =
    fun i => 𝒜.gen.aux_sym_3970.base (gen.η e i)
  aux_sym_930 : ∀ t e, (𝒜.aux_sym_930 t).matrix *ᵥ (fun i => (𝒜.aux_sym_930 t).aux_sym_9295 (𝒜.gen.aux_sym_3970.base (gen.η e i))) =
    fun i => (t : k) • 𝒜.gen.aux_sym_3970.base (gen.η e i)

section Laws
variable (𝒜 : AuxStruct20 𝒮) (Λ : AuxNs4832 𝒮.Base E Θ 𝒮.dim) (p b : ℕ) {ℒ : Type} (P₀ : ℒ → 𝒮.Frame → E → 𝒮.Red)
  (P : ℒ → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red)

def AuxNs6381 : Prop := ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒮.fld_1684 + 1) + b) ∧
  (∀ i, P l f e i ∈ 𝒮.grade (p * 𝒮.fld_1684 + b)) ∧ ∑ i, P l f e i * 𝒮.red (𝒮.frame f i) ^ p = 0

def sumDef_180 : Prop := ∀ l f e I,
  𝒮.red (Λ.D I) ^ p * P₀ l f e = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P₀ l f (I j) ∧
    ∀ i, 𝒮.red (Λ.D I) ^ p * P l f e i = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P l f (I j) i

def ringHomSumDef_3 : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.AuxNs295 x →
  AuxNs1965 p (x.comp 𝒮.red) 1 δ → ∀ l f f' e,
    x (𝒮.red (𝒮.jacobian f')) ^ p * (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i)) =
      x (𝒮.red (𝒮.jacobian f)) ^ p * (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))

def auxDef_11231 : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (v : 𝒮.Base →+ A), 𝒜.AuxNs295 x →
  (∀ a b, v (a * b) = x (𝒮.red a) * v b + x (𝒮.red b) * v a) → ∀ a f I,
  IsUnit (x (𝒮.red (Λ.t a * 𝒮.jacobian f * Λ.D I))) → ∀ z : E → A,
  (∀ e', ∑ e, z e * ∑ c, x (𝒮.red (Λ.R a e e' c)) * v (Λ.t c) = 0) →
    ∀ l, ∑ e, ∑ i, z e ^ p * x (P l f e i) * v (𝒮.frame f i) ^ p = 0

def auxDef_408 : Prop := ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) f I (ξ : 𝒮.Coord → A), 𝒜.AuxNs315 x →
  x (𝒮.red (𝒮.jacobian f * Λ.D I)) ≠ 0 →
    LinearIndependent A fun j l => x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i

def auxDef_4448 : Prop := AuxNs6381 p b P₀ P ∧ sumDef_180 Λ p P₀ P ∧ ringHomSumDef_3 𝒜 p P₀ P ∧ auxDef_11231 𝒜 Λ p P ∧ auxDef_408 𝒜 Λ P₀ P
end Laws

def primeDef_123 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E]
  [DecidableEq E] [Fintype Θ] (𝒮 : AuxNs1802 k) (𝒜 : AuxStruct20 𝒮) (Λ : AuxNs4832 𝒮.Base E Θ 𝒮.dim) (b : ℕ), p ≠ 2 →
  AuxStruct270 𝒜 Λ → 𝒮.rank * 𝒮.fld_139 + (𝒮.rank + 1) * 𝒮.aux_sym_4039 = b →
    ∃ (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _), auxDef_4448 𝒜 Λ p b P₀ P

def derivationMatrixAlgHomDef_3 {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} (F : AuxNs4083 R K g) (ι : E → F.fld_1262)
    (Λ : AuxNs4832 R E Θ g) : Prop := F.fld_2171 = 1 ∧ (∀ I, Λ.D I = F.minor (ι ∘ I)) ∧
  ∀ f i, ∃ (v : Matrix (Fin g) (Fin g) K) (d : F.fld_219 → Derivation ℤ K K),
    (∀ c j, d c (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) ∧
    (∀ o c a, d c (F.coord a / F.coord c) ∈ aux_sym_7565 (aux_decl_45 K (F.den o)) F.coord c) ∧
    (∀ c z, d c z = d F.origin z - ∑ j, ∑ l, v j l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin) * F.deriv j z)) ∧
    (∀ o e e', F.fld_1612 e ⬝ᵥ v *ᵥ F.fld_1612 e' ∈ aux_decl_45 K (F.den o)) ∧
    ∀ a e e', 2 ^ g * algebraMap R K (Λ.t a) ^ 2 * (F.fld_1612 (ι e) ⬝ᵥ v *ᵥ F.fld_1612 (ι e')) =
      ∑ c, algebraMap R K (Λ.R a e e' c) * d F.origin (algebraMap R K (Λ.t c))

def AuxNs2540 : Prop := ∀ (R K E Θ : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
  [Algebra R K] [Fintype Θ] (g : ℕ), 0 < g → ∀ (F : AuxNs4083 R K g) (ι : E → F.fld_1262) (Λ : AuxNs4832 R E Θ g)
  (k : Type) [Field k] (ρ : F.AuxNs353 k), Nonempty F.Open → derivationMatrixAlgHomDef_3 F ι Λ → ∃ 𝒜 : AuxStruct20 (F.aux_sym_4228 ρ),
    Nonempty (AuxStruct270 𝒜 Λ) ∧ (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i I,
      IsUnit (x (ρ.red (F.den i * F.minor I))) → ρ.red (F.minor I) ≠ 0 → 𝒜.AuxNs295 x) ∧
    ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.AuxNs315 x

def aux_sym_3661.aux_sym_2772 {𝒞 : Cone} {g g' : ℕ} (𝓗 : aux_sym_3661 𝒞 g) (h : g = g') {B : Type} [CommRing B]
    (π : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* B) : AuxNs4832 B 𝓗.E 𝒞.θ g' :=
  ⟨fun a => π (X (.inl a)), fun I => π (𝓗.D (I ∘ Fin.cast h)), fun a e e' c => π (𝓗.R a e e' c)⟩

def aux_sym_3661.mvpolyPolyPrimeDef_6 {𝒞 : Cone} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g) (b p₀ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ), root.IsWeightedHomogeneous 𝒞.aux_sym_257 0 ∧ q.Monic ∧
    Polynomial.aeval root q ∈ 𝒞.I ∧ ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    (∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) ∧ (q.map (Int.castRingHom (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))).Separable ∧
    ∀ ω : aux_sym_4249.aux_sym_1256.aux_sym_7932 p, Polynomial.aeval ω q = 0 → ∃ (𝒮 : AuxNs1802 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (𝒜 : AuxStruct20 𝒮)
      (π : 𝒞.MvpolyIdealRingHomStruct (𝒞.mvpolyIdealDef_42 root ω) 𝒜) (h : g = 𝒮.dim) (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _),
        𝒮.fld_1684 = 𝒞.k₁ ∧ auxDef_4448 𝒜 (𝓗.aux_sym_2772 h π.toBase) p b P₀ P

def AuxNs6150 : Prop := ∀ (𝒞 : Cone) (g : ℕ) (𝓗 : aux_sym_3661 𝒞 g) (b p₀ : ℕ), 𝓗.mvpolyPolyPrimeDef_6 b p₀ → 𝓗.AuxNs4590 b p₀

end aux_sym_5167.aux_sym_6953.AuxNs6656
