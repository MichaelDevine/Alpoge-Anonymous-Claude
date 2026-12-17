module
public import Proofs.Measure.MeasureDerivationMvpolyEq
public import Proofs.MvPolynomial.MvpolyDetSubmoduleDefs
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
def aux_decl_45 (h : R) : Subalgebra R K := Algebra.adjoin R {(algebraMap R K h)⁻¹}

def aux_sym_4545 {ι : Type} (y : ι → K) {m : ℕ} (β : Fin m → ι) : K := ∏ i, y (β i)

theorem aux_sym_4486 (B : Type) [CommRing B] [Algebra B K] {ι : Type} (y : ι → K) {m : ℕ}
    (β : Fin m → ι) : aux_sym_4545 y β ∈ aux_sym_2433 B y m := by
  induction m with
  | zero => simp [aux_sym_4545, aux_sym_2433, Submodule.one_eq_span]
  | succ m ih =>
    rw [aux_sym_4545, Fin.prod_univ_castSucc, aux_sym_2433, pow_succ]
    exact Submodule.mul_mem_mul (ih _) (Submodule.subset_span ⟨_, rfl⟩)

variable (R K) in
structure AuxNs4083 (g : ℕ) where
  fld_219 : Type
  fld_1262 : Type
  Open : Type
  AuxNs781 : Type
  Frame : Type
  Member : Type
  [h_step_52042 : Fintype fld_219]
  [h_step_2961 : LinearOrder fld_219]
  [h_step_31620 : Fintype fld_1262]
  [h_step_14955 : Fintype Open]
  [h_step_37927 : Fintype AuxNs781]
  [h_step_24475 : Fintype Frame]
  [h_step_15512 : Fintype Member]
  [h_step_31374 : DecidableEq Member]
  injective : Function.Injective (algebraMap R K)
  scale : K →+* K
  exists_sum : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
    (∀ d, scale (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d
  coord : fld_219 → K
  aux_sym_9665 : ∀ a, coord a ≠ 0
  fld_817 : ∀ a, scale (coord a) = coord a
  origin : fld_219
  den : Open → R
  den_ne_zero : ∀ k, den k ≠ 0
  alg_hom_fld_3 : ∀ k, ∃ d : ℕ, scale (algebraMap R K (den k)) = 2 ^ d * algebraMap R K (den k)
  deriv : Fin g → Derivation R K K
  fld_1612 : fld_1262 → Fin g → K
  volume : K
  minor : (Fin g → fld_1262) → R
  fld_2171 : ℕ
  fld_1433 : ℕ
  deriv_fld : ∀ j f, scale (deriv j f) = deriv j (scale f)
  fld_593 : ∀ e j, scale (fld_1612 e j) = 2 ^ fld_2171 * fld_1612 e j
  measure_fld : scale volume = 2 ^ fld_1433 * volume
  fld_1200 : ∀ k, AuxNs1344 (aux_decl_45 K (den k)) fld_1262 g coord
  deriv_fld_2 : ∀ k j f, (fld_1200 k).deriv j f = deriv j f
  fld_2086 : ∀ k, (fld_1200 k).fld_1612 = fld_1612
  measure_fld_2 : ∀ k, (fld_1200 k).volume = volume
  aux_sym_6143 : ∀ k E, (fld_1200 k).minor E = algebraMap R _ (minor E)
  smooth : ∀ k c, Algebra.Smooth (aux_decl_45 K (den k)) (aux_sym_7565 (aux_decl_45 K (den k)) coord c)
  faithful : ∀ k c, (fld_1200 k).kaehlerDerivSumDef c
  aux_sym_6678 : ∀ k, mvpolyAevalDef_39 (aux_decl_45 K (den k)) coord
  order : ℕ
  aux_sym_597 : ∀ k (B' : Type) [CommRing B'] [Algebra (aux_decl_45 K (den k)) B'] (q m : ℕ), order ≤ m →
    AuxNs41.AuxNs5088
      (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := aux_decl_45 K (den k)) coord)) (Unit →₀ B'))
      (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := aux_decl_45 K (den k)) coord)) (Unit →₀ B')) q m
  rank : ℕ
  projective : ∀ k, Module.Projective (aux_decl_45 K (den k)) (aux_sym_2433 (aux_decl_45 K (den k)) coord order)
  finrank_eq : ∀ k, Module.finrank (aux_decl_45 K (den k)) (aux_sym_2433 (aux_decl_45 K (den k)) coord order) = rank + 1
  aux_sym_530 : AuxNs781 → (Fin (order + 2) → fld_219) → R
  aux_sym_4039 : ℕ
  fld_381 : ∀ l γ,
    scale (algebraMap R K (aux_sym_530 l γ)) = 2 ^ aux_sym_4039 * algebraMap R K (aux_sym_530 l γ)
  form : ∀ k, AuxNs781 → aux_sym_2433 (aux_decl_45 K (den k)) coord (order + 2) →ₗ[aux_decl_45 K (den k)] aux_decl_45 K (den k)
  fld_1752 : ∀ k l γ, form k l ⟨aux_sym_4545 coord γ, aux_sym_4486 _ _ _⟩ = algebraMap R _ (aux_sym_530 l γ)
  sum_fld_4 : ∀ k, ∃ s : AuxNs781 → aux_sym_2433 (aux_decl_45 K (den k)) coord (order + 2), ∀ t, t = ∑ l, form k l t • s l
  aux_sym_8494 : ℕ
  independent : ∀ k (A : Type) [Field A] (x : aux_decl_45 K (den k) →+* A), (aux_sym_8494 : A) ≠ 0 → ∃ β : Fin rank → Fin order → fld_219,
    LinearIndependent A fun b (l : (Fin g → fld_1262) × Fin g × AuxNs781) => x (form k l.2.2
      ⟨_, (fld_1200 k).aux_mem_lem_2168 aux_sym_9665 l.1 l.2.1 origin
        (aux_sym_4486 _ coord (β b))⟩)
  exists_point : ∀ k (A : Type) [Field A] (x : aux_decl_45 K (den k) →+* A),
    ∃ e : aux_sym_7565 (aux_decl_45 K (den k)) coord origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  frame : Frame → Member → R
  jacobian : Frame → R
  fld_1684 : ℕ
  alg_hom_fld_29 : ∀ f i, scale (algebraMap R K (frame f i)) = 2 * algebraMap R K (frame f i)
  alg_hom_fld_26 : ∀ f, scale (algebraMap R K (jacobian f)) = 2 ^ fld_1684 * algebraMap R K (jacobian f)
  fld_2353 : ∀ k, Algebra.FormallySmooth ℤ (aux_decl_45 K (den k))
  aux_sym_9004 : ∀ k f, AuxNs60.AuxNs1260 ℤ (fun i => algebraMap R (aux_decl_45 K (den k)) (frame f i))
    (algebraMap R (aux_decl_45 K (den k)) (jacobian f))

attribute [instance] AuxNs4083.h_step_52042 AuxNs4083.h_step_2961 AuxNs4083.h_step_31620
  AuxNs4083.h_step_14955 AuxNs4083.h_step_37927 AuxNs4083.h_step_24475 AuxNs4083.h_step_15512
  AuxNs4083.h_step_31374

namespace AuxNs4083

variable {g : ℕ} (F : AuxNs4083 R K g)

structure AuxNs353 (k : Type) [Field k] where
  Red : Type
  [h_step_41116 : CommRing Red]
  [h_step_2552 : IsDomain Red]
  [h_step_26441 : Algebra k Red]
  red : R →+* Red
  grade : ℕ → Submodule k Red
  [aux_sym_6678 : GradedAlgebra grade]
  fld_630 : Algebra.adjoin k (Set.range red) = ⊤
  aux_sym_9511 : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r → red r ∈ grade d
  fld_1251 : (F.aux_sym_8494 : k) ≠ 0
  fld_2237 : ∀ i, red (F.den i) ≠ 0
  fld_1211 : ∀ f, red (F.jacobian f) ≠ 0
  aux_sym_871 : ∀ u v : Red, v ≠ 0 → (∀ i, ∃ n : ℕ, v ∣ red (F.den i) ^ n * u) → v ∣ u
  regular : ∀ (i : F.Open) (L : Type) [Field L] [Algebra Red L] [IsFractionRing Red L]
    [Algebra (aux_decl_45 K (F.den i)) L],
    (∀ r, algebraMap (aux_decl_45 K (F.den i)) L (algebraMap R _ r) = algebraMap Red L (red r)) → ∀ a c,
      (1 : L) ⊗ₜ[aux_decl_45 K (F.den i)] (⟨_, aux_mem_lem_2352 F.coord a c⟩ : aux_sym_7565 (aux_decl_45 K (F.den i)) F.coord c) ∈
        nonZeroDivisors (L ⊗[aux_decl_45 K (F.den i)] aux_sym_7565 (aux_decl_45 K (F.den i)) F.coord c)

attribute [instance] AuxNs353.h_step_41116 AuxNs353.h_step_2552 AuxNs353.h_step_26441 AuxNs353.aux_sym_6678

def aux_sym_4228 {k : Type} [Field k] (ρ : F.AuxNs353 k) : AuxNs60.AuxNs1802 k where
  Base := R
  Red := ρ.Red
  AuxStruct121 := F.fld_219
  Func := Fin F.order → F.fld_219
  AuxNs781 := (Fin g → F.fld_1262) × Fin g × F.AuxNs781
  Frame := F.Frame
  Coord := F.Member
  dim := g
  order := F.order
  aux_sym_10907 := F.order + 2
  rank := F.rank
  red := ρ.red
  grade := ρ.grade
  frame := F.frame
  jacobian := F.jacobian
  fld_1684 := F.fld_1684
  fld_1201 f := ρ.aux_sym_9511 _ _ (F.alg_hom_fld_26 f)
  fld_139 := 0
  aux_sym_4039 := F.aux_sym_4039 + F.fld_1433 + (g - 1 : ℤ) * F.fld_2171
  fld_1433 := -F.fld_1433

end AuxNs4083

def ringHomDef_5 : Prop :=
  ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ), 0 < g →
    ∀ (F : AuxNs4083 R K g) (k : Type) [Field k] (ρ : F.AuxNs353 k), Nonempty F.Open →
      ∃ 𝒜 : AuxNs60.AuxStruct20 (F.aux_sym_4228 ρ),
        (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i E,
          IsUnit (x (ρ.red (F.den i * F.minor E))) → ρ.red (F.minor E) ≠ 0 → 𝒜.AuxNs295 x) ∧
        ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.AuxNs315 x

end aux_sym_5167.aux_sym_6953
