import Proofs.General.EnnrealNnreal2
import Proofs.WittVector.WittNumberFieldMvpoly15
import Proofs.NumberField.NumberFieldPlaceMatrix11

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_10020 NumberField Module aux_sym_349

abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* AuxNs265 P

def Pair.aux_sym_81 {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* aux_sym_7243 π.1 := WittVector.constantCoeff.comp π.2

def AuxNs2340 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* AuxNs265 P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* AuxNs265 P), finrank ℚ F ≤ s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* AuxNs265 P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) →
    s.card ≤ padicValInt P (Algebra.norm ℤ a)

def matrixDef_145 (A : aux_sym_279) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (aux_sym_7243 P)) (S : A.M.Sub ι),
    aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((A.red P S).map t)

def auxDef_13781 : Prop := Nonempty aux_sym_279 → ∃ A : aux_sym_279, matrixDef_145 A

abbrev aux_sym_137 {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F := t.map (algebraMap (𝓞 F) F)

structure AuxNs4244 (A : aux_sym_279) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends AuxStruct53 𝔽 where
  pl : Nat.Primes → aux_sym_9762 (M.Sub Unit)
  fld_550 : ∀ ℓ, (pl ℓ).B = Set.univ
  aux_sym_3447 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    AuxStruct26.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.aux_sym_9569 (padicValInt ℓ q) S
  aux_sym_2528 : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toAuxStruct26.Sub ι
  fld_2772 : ∀ ℓ S, aux_sym_2528 ℓ S = (pl ℓ).aux_sym_2528 S
  fld_288 : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.AuxNs94 (aux_sym_2528 ℓ S) ∧ (pl ℓ).T.aux_sym_332 (aux_sym_2528 ℓ S) = aux_sym_3844.aux_sym_6360 S
  fld_2377 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    aux_sym_2528 ℓ (S.aux_sym_6126 S' : M.Sub (ι ⊕ κ)) = (aux_sym_2528 ℓ S).aux_sym_6126 (aux_sym_2528 ℓ S')
  aux_sym_4424 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    aux_sym_2528 ℓ (S ⊓ S'.aux_sym_254 (aux_sym_9362 𝔽 t)) = aux_sym_2528 ℓ S ⊓ (aux_sym_2528 ℓ S').aux_sym_254 t
  aux_sym_2198 : ∀ ℓ, (pl ℓ).T.AuxStruct247 (aux_sym_4202 aux_sym_247)
  fld_1185 : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (aux_sym_2198 ℓ).app g (aux_sym_2528 ℓ S) = aux_sym_2528 ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.toAuxStruct26.Sub ι → (pl ℓ).T.toAuxStruct26.Sub κ
  matrix_fld_17 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (aux_sym_9362 (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) S,
    op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') = op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤ op ℓ t S ⊔ op ℓ t' S
  matrix_fld_13 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    op ℓ t (aux_sym_2528 ℓ S) ≤ aux_sym_2528 ℓ (S.map (aux_sym_137 t))
  fld_1415 : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 →
    (pl ℓ).T.rel (aux_sym_2528 ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * aux_sym_3844.aux_sym_6360 S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  aux_sym_9838 : ∀ π {ι} [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := (A.res π.1).M) (red π S) = aux_sym_3844.aux_sym_6360 S
  aux_sym_510 : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (red π S)
  aux_sym_1430 : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red π (S.aux_sym_6126 S' : M.Sub (ι ⊕ κ)) = (red π S).aux_sym_6126 (red π S')
  matrix_fld_2 : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.aux_sym_81) ≤ red π (S.map (aux_sym_137 t))
  aux_sym_8319 : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* AuxNs265 P)) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (aux_sym_9362 𝔽 t))) ((red ⟨P, τ⟩ S).map (aux_sym_9362 _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (aux_sym_2528 P (S.map (aux_sym_9362 𝔽 t))) ((aux_sym_2528 P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  aux_sym_3179 : ∀ U, aux_sym_3844.aux_sym_6360 (ext U) = aux_sym_3844.aux_sym_6360 U
  ext_top : ext ⊤ = ⊤
  fld_1179 : ∀ U, A.AuxNs457 U → toAuxStruct53.AuxNs457 (ext U)
  fld_80 : ∀ π U, red π (ext U) = A.red π.1 U

namespace AuxNs4244
variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] (B : AuxNs4244 A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def matrixEnnrealNnrealDef_2 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ (S.map (aux_sym_9362 F t))) ((B.aux_sym_2528 ℓ S).map t)
def auxDef_10820 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.matrixEnnrealNnrealDef_2 ℓ t S
def aux_sym_358 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * (B.matrixEnnrealNnrealDef_2 ℓ t S).toReal
theorem aux_eq_lem_1295 (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  aux_sym_7861.aux_eq_lem_10454 (L := (A.res π.1).M.Sub Unit) (((B.aux_sym_9838 π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
def auxDef_6224 (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  aux_sym_6440.aux_decl_211 (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.aux_sym_9838 π) (B.aux_eq_lem_1295 π) y
def auxDef_3681 (y : A.M.F) : B.M.F := aux_sym_6440.aux_decl_211 (L' := B.M.Sub Unit) B.ext B.aux_sym_3179 B.ext_top y
def AuxNs1526 (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.toAuxStruct53.AuxNs457 (y.step a)
abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.toAuxStruct262.X
instance (ℓ : Nat.Primes) : MulAction (aux_sym_4202 aux_sym_247) (B.X ℓ) := (B.aux_sym_2198 ℓ).auxDef_183
instance (ℓ : Nat.Primes) : IsIsometricSMul (aux_sym_4202 aux_sym_247) (B.X ℓ) := ⟨(B.aux_sym_2198 ℓ).aux_lem_24831⟩
abbrev aux_decl_657 (g : aux_sym_4202 aux_sym_247) (T : B.M.Sub Unit) : B.M.Sub Unit := (B.act.hom g).app Unit T
def auxDef_9267 (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ := ((B.pl ℓ).T.rel (B.aux_sym_2528 ℓ (S ⊔ S')) (B.aux_sym_2528 ℓ S ⊔ B.aux_sym_2528 ℓ S')).toReal
def aux_decl_345 (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.auxDef_9267 ℓ S S'
def logDef_89 (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.aux_decl_345 S S' - Real.log q * B.auxDef_9267 q S S'
def aux_sym_139 (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => B.aux_sym_2528 ℓ (y.step a ⊓ z.step (c - a)))).toReal
def aux_sym_7820 (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.aux_sym_6907 (B.aux_sym_2528 ℓ S) n.pt.1
def auxDef_13309 (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.aux_sym_2528 ℓ U) (B.aux_sym_2528 ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o)).toReal
open Classical in
def normLogSumDef (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.auxDef_13309 ℓ a U U'
def aux_sym_3621 (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).aux_sym_344 x) - aux_sym_6129 x.aux_sym_2728 z.aux_sym_2728
structure AuxNs3693 (k : ℕ) extends aux_sym_10033.AuxStruct29 B.M k where
  aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = aux_sym_9362 F (aux_sym_9587 v)
  one : ∀ v, (aux_sym_9587 v).det = 1
  fin : ∀ v, B.AuxNs1526 (z v)
  H : ℕ
  bound : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ H
def AuxNs3693.AuxNs3959 {B : AuxNs4244 A F} {k} (E : B.AuxNs3693 k) (π : Pair F) (E' : aux_sym_10033.AuxStruct29 (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = aux_sym_9362 _ (E.aux_sym_9587 v)) ∧ (∀ v, E'.z v = B.auxDef_6224 π (E.z v)) ∧ E'.R = E.R
end AuxNs4244

def numberFieldFinrankNormDef_9 {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  aux_sym_4393 a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q

def aux_sym_9469 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F

structure NumberFieldMatrixLogStruct {A : aux_sym_279} (d : AuxNs273 A) {F : Type} [Field F] [NumberField F] (B : AuxNs4244 A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.AuxNs457 S → B.auxDef_10820 t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.AuxNs457 S → deg S ≤ 0
  aux_sym_6126 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.AuxNs457 S → B.AuxNs457 S' →
    deg (S.aux_sym_6126 S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.AuxNs457 S →
    deg (S.map (aux_sym_2775 F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.AuxNs457 S → deg ((B.act.hom g).app ι S) = deg S
  aux_sym_4418 : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.AuxNs457 S → Function.Injective g.mulVec →
    deg S + B.aux_sym_358 g S - aux_sym_3844.aux_sym_6360 S * Real.log (aux_sym_109 g) - matrixLogFinsetDef g ≤ deg (S.map (aux_sym_9362 F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.AuxNs457 S →
    deg S + B.aux_sym_358 (aux_sym_2340 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.aux_sym_254 (aux_sym_9362 F (aux_sym_8832 ι κ)) : B.M.Sub κ) + deg (S.map (aux_sym_9362 F (aux_sym_2340 ι κ)) : B.M.Sub ι)
  matrix_fld_5 : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.AuxNs457 S → Function.Injective g.mulVec →
    (∀ k i, aux_sym_2211 (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + aux_sym_9469 F + Real.log (1 + Fintype.card ι)) ≤ deg (S.map (aux_sym_137 g) : B.M.Sub ι)
  fld_1886 : ∀ U, A.AuxNs457 U → deg (B.ext U) = d.deg U

def numberFieldDef_98 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (F : Type) [Field F] [NumberField F], matrixDef_145 A →
  ∃ B : AuxNs4244 A F, Nonempty (NumberFieldMatrixLogStruct d B)

end aux_sym_5167.aux_sym_10058
