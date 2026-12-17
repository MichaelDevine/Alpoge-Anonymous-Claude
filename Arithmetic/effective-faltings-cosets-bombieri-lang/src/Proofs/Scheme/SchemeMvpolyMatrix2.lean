import Mathlib.Analysis.Calculus.FDeriv.Mul
import Proofs.Scheme.SchemeNumberFieldPolyDefs2

section
open aux_sym_4781.AuxNs6036
namespace aux_sym_4781.AuxNs5197

open CategoryTheory AlgebraicGeometry MvPolynomial Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def complexEventuallyNhdsDef_31 {J : Type} {ι : J → Type} (U : Set E) (g : ∀ j, E → ι j → ℂ) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U, (∀ j, ∃ c : ℂ, g j u' = c • g j u) →
    ∀ N ∈ 𝓝 u, ∀ᶠ w in 𝓝 u', ∃ w' ∈ N, ∀ j, ∃ c : ℂ, g j w = c • g j w'

end

def AuxNs5606 {A Ω α J κ : Type} [CommRing A] [Field Ω] {ι : J → Type} (e : A →+* Ω)
    (x : α → ∀ j, ι j → Ω) (y : α → κ → Ω) : Prop :=
  ∀ a₀, ∃ (p : κ → MvPolynomial (Σ j, ι j) A) (d : J →₀ ℕ),
    (∀ k, IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) (p k) d) ∧
    (fun k => eval₂ e (fun s => x a₀ s.1 s.2) (p k)) ≠ 0 ∧
    ∀ a, ∃ c : Ω, (fun k => eval₂ e (fun s => x a s.1 s.2) (p k)) = c • y a

variable {K : Type} [Field K]

structure AuxNs1505 (X : Over (Spec (.of K))) (ι : Type) where
  U : ι → X.left.Opens
  t : ∀ j, ι → Γ(X.left, U j)
  aux_sym_3151 : ∀ j, IsAffineOpen (U j)
  cover : ⨆ j, U j = ⊤
  one : ∀ j, t j j = 1
  inf : ∀ i j, U j ⊓ U i = X.left.basicOpen (t j i)
  mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ U i →
    ⊤ ≤ P ⁻¹ᵁ U j → aux_sym_3936 P (U j) (t j k) = aux_sym_3936 P (U j) (t j i) * aux_sym_3936 P
      (U i) (t i k)
  gen : ∀ j (s : Γ(X.left, U j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : schemeRingHomDef_17 e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ U j →
      aux_sym_3936 P.left (U j) s = eval₂ e (fun i => aux_sym_3936 P.left (U j) (t j i)) p

def AuxNs1505.AuxNs3792 {X : Over (Spec (.of K))} {ι : Type} (c : AuxNs1505 X ι)
    {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.U j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * aux_sym_3936 P (c.U j) (c.t j i)

def schemeDef_22 {T : Scheme} {Ω : Type} [Field Ω] (S : Set (Spec (.of Ω) ⟶ T)) : Prop :=
  ∀ C V : Set T, IsClosed C → IsOpen V → (C ∩ V).Nonempty → ∃ P ∈ S, Set.range P ⊆ C ∩ V

end aux_sym_4781.AuxNs5197

end

section
open aux_sym_4781.AuxNs6036
namespace aux_sym_4781.AuxNs5197

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {U : Y.Opens}
    {P Q : Spec (.of R) ⟶ Y}

noncomputable def schemeRingHomDef_30 (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem aux_eq_lem_1789 (h : ⊤ ≤ P ⁻¹ᵁ U) (s) : aux_sym_3936 P U s = schemeRingHomDef_30 h s :=
  dite_eq_left h

theorem le_of_ring_hom_lem_13 (h : ⊤ ≤ P ⁻¹ᵁ U) (w : R →+* S) :
    ⊤ ≤ (schemeRingHomDef_28 w ≫ P) ⁻¹ᵁ U ∧ ∀ s,
      aux_sym_3936 (schemeRingHomDef_28 w ≫ P) U s = w (aux_sym_3936 P U s) := by
  have h' : ⊤ ≤ (schemeRingHomDef_28 w ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (schemeRingHomDef_28 w x))
  refine ⟨h', fun s => ?_⟩
  rw [aux_sym_3936, aux_sym_3936, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (schemeRingHomDef_28 w) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE U ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem aux_eq_lem_7723 (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    schemeRingHomDef_28 (schemeRingHomDef_30 h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem aux_eq_lem_480 (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, aux_sym_3936 P U s = aux_sym_3936 Q U s) : P = Q := by
  rw [← aux_eq_lem_7723 hU h, ← aux_eq_lem_7723 hU h',
    show schemeRingHomDef_30 h = schemeRingHomDef_30 h' from RingHom.ext fun s => by
    rw [← aux_eq_lem_1789, ← aux_eq_lem_1789, e]]

theorem le_of_ring_hom_lem_11 (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (schemeRingHomDef_28 φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s,
      aux_sym_3936 (schemeRingHomDef_28 φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (schemeRingHomDef_28 φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (aux_eq_lem_7723 hU h))
  rw [aux_eq_lem_1789 h]
  exact congrArg (fun f => f.hom s) this

theorem aux_iff_lem_1031 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (aux_sym_3936 P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, aux_sym_3936, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

end

variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : AuxNs1505 X ι)

theorem AuxNs1505.aux_lem_29750 {R : Type} [CommRing R] [IsLocalRing R]
    (P : Spec (.of R) ⟶ X.left) :
    ∃ x, c.AuxNs3792 P x := by
  have : P (IsLocalRing.closedPoint R) ∈ ⨆ j, c.U j := by rw [c.cover]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  have h := (Scheme.preimage_eq_top_of_closedPoint_mem P hj).ge
  have e : aux_sym_3936 P (c.U j) (c.t j j) = 1 := by rw [c.one, aux_eq_lem_1789 h, map_one]
  exact ⟨fun i => aux_sym_3936 P (c.U j) (c.t j i), j, h, by simp [e], fun i => by simp [e]⟩

theorem AuxNs1505.AuxNs3792.aux_sym_7565 {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left} {x : ι →
    R}
    (h : c.AuxNs3792 P x) (j : ι) : (⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j)) ∧
      (IsUnit (x j) → ∀ i, x i = x j * aux_sym_3936 P (c.U j) (c.t j i)) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have e : ⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j) := by
    rw [h3 j, IsUnit.mul_iff, and_iff_right h2, ← aux_iff_lem_1031 h1, ← c.inf,
      Scheme.Hom.preimage_inf, le_inf_iff,
      and_iff_right h1]
  refine ⟨e, fun u i => ?_⟩
  rw [h3 i, h3 j, c.mul R P j k i (e.2 u) h1, mul_assoc]

theorem AuxNs1505.AuxNs3792.iff_of_scheme_lem_14 {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left}
    {x y : ι → R}
    (h : c.AuxNs3792 P x) : c.AuxNs3792 P y ↔ ∃ a : Rˣ, y = a • x := by
  constructor
  · rintro ⟨j, h1, ⟨b, hb⟩, h3⟩
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := h.aux_sym_7565 c j
    obtain ⟨a, ha⟩ := aux_sym_5336.1 h1
    refine ⟨b * a⁻¹, funext fun i => ?_⟩
    rw [h3 i, Pi.smul_apply, aux_sym_5555 ⟨a, ha⟩ i, ← ha, ← hb, Units.smul_def, smul_eq_mul, Units.val_mul,
      mul_assoc, Units.inv_mul_cancel_left]
  · rintro ⟨a, rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := h
    refine ⟨j, h1, a.isUnit.mul h2, fun i => ?_⟩
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    rw [h3 i, mul_assoc]

theorem AuxNs1505.AuxNs3792.map {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R')
    {P : Spec (.of R) ⟶ X.left} {x : ι → R} (h : c.AuxNs3792 P x) :
    c.AuxNs3792 (schemeRingHomDef_28 ψ ≫ P) fun i => ψ (x i) := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := le_of_ring_hom_lem_13 h1 ψ
  exact ⟨j, aux_sym_5336, h2.map ψ, fun i => by rw [aux_sym_5555, ← map_mul, ← h3]⟩

theorem AuxNs1505.AuxNs3792.ext {R : Type} [CommRing R] {e : K →+* R}
    {P Q : schemeRingHomDef_17 e ⟶ X} {x : ι → R}
    (h : c.AuxNs3792 P.left x) (k : c.AuxNs3792 Q.left x) : P = Q := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := k.aux_sym_7565 c j
  refine Over.OverMorphism.ext (aux_eq_lem_480 (c.aux_sym_3151 j) h1 (aux_sym_5336.2 h2) fun s => ?_)
  obtain ⟨p, hp⟩ := c.gen j s
  rw [hp R e P h1, hp R e Q (aux_sym_5336.2 h2)]
  exact congrArg (eval₂ e · p) (funext fun i => h2.mul_left_cancel ((h3 i).symm.trans (aux_sym_5555 h2 i)))

theorem AuxNs1505.AuxNs3792.aux_sym_188 {F Ω : Type} [Field F] [Field Ω] (e : K →+* F)
    (ψ : F →+* Ω)
    {P : schemeRingHomDef_17 (ψ.comp e) ⟶ X} {x : ι → F} (h : c.AuxNs3792 P.left fun i => ψ (x i)) :
    ∃ Q : schemeRingHomDef_17 e ⟶ X, c.AuxNs3792 Q.left x ∧ schemeRingHomDef_28 ψ ≫ Q.left = P.left := by
  obtain ⟨j, h1, h2, h3⟩ := h
  have e1 : ∀ s, ∃ y, ψ y = schemeRingHomDef_30 h1 s := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine ⟨eval₂ e (fun i => x i / x j) p, ?_⟩
    rw [← aux_eq_lem_1789, hp Ω _ P h1, eval₂_comp_left]
    refine congrArg (eval₂ _ · p) (funext fun i => ?_)
    rw [Function.comp_apply, map_div₀, div_eq_iff h2.ne_zero, mul_comm]
    exact h3 i
  choose f hf using e1
  let φ : Γ(X.left, c.U j) →+* F :=
    { toFun := f
      map_one' := ψ.injective (by simp [hf])
      map_mul' a b := ψ.injective (by simp [hf])
      map_zero' := ψ.injective (by simp [hf])
      map_add' a b := ψ.injective (by simp [hf]) }
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := le_of_ring_hom_lem_11 (c.aux_sym_3151 j) φ
  have e2 : schemeRingHomDef_28 ψ ≫ schemeRingHomDef_28 φ ≫ (c.aux_sym_3151 j).fromSpec = P.left := by
    rw [← aux_eq_lem_7723 (c.aux_sym_3151 j) h1,
      show schemeRingHomDef_30 h1 = ψ.comp φ from RingHom.ext fun s => (hf s).symm,
      ← Category.assoc]
    exact congrArg (· ≫ _) (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)).symm
  refine ⟨Over.homMk (schemeRingHomDef_28 φ ≫ (c.aux_sym_3151 j).fromSpec) ?_, ⟨j, aux_sym_5336, ?_, fun i => ψ.injective ?_⟩,
    e2⟩
  · obtain ⟨g, hg⟩ := Spec.map_surjective ((schemeRingHomDef_28 φ ≫ (c.aux_sym_3151 j).fromSpec) ≫ X.hom)
    have aux_sym_7858 : Spec.map (g ≫ CommRingCat.ofHom ψ) = schemeRingHomDef_28 (ψ.comp e) := by
      rw [Spec.map_comp, hg, ← Category.assoc]
      exact (congrArg (· ≫ X.hom) e2).trans (Over.w P)
    have aux_sym_755 : g = CommRingCat.ofHom e := CommRingCat.hom_ext (RingHom.ext fun a =>
      ψ.injective (congrArg (fun f => f.hom a) (Spec.map_injective aux_sym_7858)))
    exact hg.symm.trans (congrArg Spec.map aux_sym_755)
  · exact Ne.isUnit fun m => h2.ne_zero (by simp [m])
  · refine (h3 i).trans ?_
    rw [map_mul, aux_eq_lem_1789 h1, ← hf]
    exact congrArg (fun a => ψ (x j) * ψ a) (aux_sym_5555 _).symm

theorem of_scheme_ring_hom_lem_5 {Ω : Type} [Field Ω] [IsAlgClosed Ω] (e : K →+* Ω)
    (T : Over (Spec (.of K)))
    [LocallyOfFiniteType T.hom] : schemeDef_22 (Set.range fun P : schemeRingHomDef_17 e ⟶ T => P.left) := by
  intro C V hC hV h
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  obtain ⟨x, h1, hx⟩ := nonempty_inter_closedPoints h (hC.isLocallyClosed.inter hV.isLocallyClosed)
  have : IsFinite (T.left.fromSpecResidueField x ≫ T.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.1 hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  obtain ⟨g, hg⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
  have i : g.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hg]
    infer_instance
  let _ := g.hom.toAlgebra
  let _ := e.toAlgebra
  have : Algebra.IsIntegral K (T.left.residueField x) := ⟨i⟩
  let l : T.left.residueField x →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨_, ⟨Over.homMk (schemeRingHomDef_28 l.toRingHom ≫ T.left.fromSpecResidueField x) ?_, rfl⟩, ?_⟩
  · rw [Category.assoc, ← hg]
    exact (Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext l.commutes)))
  · rintro _ ⟨y, rfl⟩
    change T.left.fromSpecResidueField x (schemeRingHomDef_28 l.toRingHom y) ∈ _
    rwa [Scheme.fromSpecResidueField_apply]

end aux_sym_4781.AuxNs5197

end

namespace aux_sym_4781.AuxNs5197

open CategoryTheory Matrix MvPolynomial

structure MvpolyEvalStruct3 {k G ι : Type} [Field k] (x : G → ι → k) : Prop where
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : k), x a = c • x b → a = b
  closed : ∀ y : ι → k, y ≠ 0 → (∀ p : MvPolynomial ι k,
    (∀ a (c : k), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : k), y = c • x a
  aux_sym_4779 : ∀ p q : MvPolynomial ι k, (∀ a (c : k), eval (c • x a) (p * q) = 0) →
    (∀ a (c : k), eval (c • x a) p = 0) ∨ ∀ a (c : k), eval (c • x a) q = 0

structure AuxNs6490 {k E ι : Type} [Field k] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (e : k →+* ℂ) (Λ : AddSubgroup E) (X : E → ι → ℂ) : Prop where
  diff : Differentiable ℂ X
  ne : ∀ z, X z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, X z = c • X w) ↔ z - w ∈ Λ
  aux_sym_8220 : ∀ z t (c : ℂ), fderiv ℂ X z t = c • X z → t = 0
  aux_sym_1588 : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → k), X z = c • fun i => e (y i)

def ringHomDef_39 {A k G ι : Type} [CommRing A] [Field k] [AddCommGroup G] (e : A →+* k)
    (x : G → ι → k) :
    Prop := AuxNs5606 e (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j)) fun a =>
      x (a.1 - a.2)

end aux_sym_4781.AuxNs5197

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5197

open CategoryTheory AlgebraicGeometry MvPolynomial Topology
variable {K : Type} [Field K]

structure AuxNs3679 (k : intermediateFieldDef_80) {G ι : Type} [MulAction (auxDef_8156 k) G]
    (x : G → ι → auxDef_6726) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : auxDef_6726), x a = c • x b → a = b
  smul : ∀ (g : auxDef_8156 k) a, ∃ c : auxDef_6726, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → auxDef_6726, y ≠ 0 → (∀ p : MvPolynomial ι auxDef_6726,
    (∀ a (c : auxDef_6726), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : auxDef_6726),
      y = c • x a
  aux_sym_4779 : ∀ p q : MvPolynomial ι auxDef_6726, (∀ a (c : auxDef_6726), eval (c • x a) (p * q) = 0) →
    (∀ a (c : auxDef_6726), eval (c • x a) p = 0) ∨ ∀ a (c : auxDef_6726), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure AuxNs1904 (e : auxDef_6726 →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι]
    (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  aux_sym_8220 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  aux_sym_1588 : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → auxDef_6726), f z = c • fun i => e (y i)

def complexDef_164 {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure AuxNs4450 (e : auxDef_6726 →+* ℂ) {k : intermediateFieldDef_80} (A : AuxNs4790 k) {ι : Type}
    (c : AuxNs1505 A.X ι)
    (Λ : AddSubgroup E) (f : E → ι →
      ℂ) (u : E →+ AuxNs5425 A (e.comp (algebraMap k auxDef_6726))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.AuxNs3792 (u z).schemeRingHomDef (f z)

end aux_sym_4781.AuxNs5197

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5197

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E']
  {e : auxDef_6726 →+* ℂ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    {Λ : AddSubgroup E}
  {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ} {K : intermediateFieldDef_80}

omit [Fintype ι] in
private theorem finset_prod_eq_of_complex_lem_2 (a : J → ι → ℂ) (x : J → ι) (j : J) (i : ι) :
    ∏ k, a k (Function.update x j i k) = a j i * ∏ k ∈ Finset.univ.erase j, a k (x k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [Fintype ι] in
theorem complex_prod_iff_lem_2 {a b : J → ι → ℂ} (ha : ∀ j, a j ≠ 0) :
    (∃ c : ℂ, (fun x : J → ι => ∏ j, a j (x j)) = c • fun x : J → ι => ∏ j, b j (x j)) ↔
      ∀ j, ∃ c : ℂ, a j = c • b j := by
  constructor
  · rintro ⟨c, hc⟩ j
    choose x hx using fun j => Function.ne_iff.1 (ha j)
    have A : ∏ k ∈ Finset.univ.erase j, a k (x k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx k
    refine ⟨c * (∏ k ∈ Finset.univ.erase j, b k (x k)) / ∏ k ∈ Finset.univ.erase j, a k (x k),
      funext fun i => ?_⟩
    have := congrFun hc (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul, finset_prod_eq_of_complex_lem_2] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff A, this]
    ring
  · intro h
    choose c hc using h
    exact ⟨∏ j, c j, funext fun x => by simp [hc, Finset.prod_mul_distrib]⟩

private theorem complex_deriv_mem_of_finset_lem_10 {α : Type} (s : Finset α) {g : α → E →
    ℂ} (h : ∀ a, Differentiable ℂ (g a)) :
    Differentiable ℂ fun z => ∏ a ∈ s, g a z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp only [Finset.prod_cons]; exact (h a).mul ih

theorem prod_lem_7 (h : AuxNs1904 e Λ f) :
    AuxNs1904 e (AddSubgroup.pi Set.univ fun _ : J => Λ)
    fun (z : J → E) (x : J → ι) => ∏ j, f (z j) (x j) := by
  have d : ∀ j i, Differentiable ℂ fun z : J → E => f (z j) i := fun j i =>
    (differentiable_pi.1 h.diff i).comp (differentiable_apply j)
  have aux_sym_5884 : Differentiable ℂ fun (z : J → E) (x : J → ι) => ∏ j, f (z j) (x j) :=
    differentiable_pi.2 fun x => complex_deriv_mem_of_finset_lem_10 _ fun j => d j _
  refine ⟨aux_sym_5884, fun z => ?_, fun z w => ?_, fun z t c k => ?_, ?_, fun z n hn hz => ?_⟩
  · choose x hx using fun j => Function.ne_iff.1 (h.ne (z j))
    exact Function.ne_iff.2 ⟨x, Finset.prod_ne_zero_iff.2 fun k _ => hx k⟩
  · rw [complex_prod_iff_lem_2 fun j => h.ne (z j)]
    simp [h.inj, AddSubgroup.mem_pi]
  · funext j
    choose x hx using fun j => Function.ne_iff.1 (h.ne (z j))
    have A : ∏ k ∈ Finset.univ.erase j, f (z k) (x k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have h_step_44952 := (complex_deriv_mem_of_finset_lem_10 (Finset.univ.erase j) (fun k =>
      d k (x k)) z).hasFDerivAt
    generalize fderiv ℂ (fun z : J → E => ∏ k ∈ Finset.univ.erase j, f (z k) (x k)) z = H at h_step_44952
    refine h.aux_sym_8220 (z j) (t j) (c - H t / ∏ k ∈ Finset.univ.erase j, f (z k) (x k)) (funext fun i =>
      ?_)
    have a := hasFDerivAt_pi'.1 (aux_sym_5884 z).hasFDerivAt (Function.update x j i)
    have b := ((hasFDerivAt_pi'.1 (h.diff (z j)).hasFDerivAt i).comp z
      (hasFDerivAt_apply (𝕜 := ℂ) j z)).fun_mul h_step_44952
    simp only [finset_prod_eq_of_complex_lem_2] at a
    have aux_sym_5336 := DFunLike.congr_fun (a.unique b) t
    have aux_sym_5555 := congrFun k (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul, finset_prod_eq_of_complex_lem_2] at aux_sym_5555
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, aux_sym_5555,
      add_apply, smul_apply, smul_eq_mul,
      Function.comp_apply] at aux_sym_5336
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -aux_sym_5336
  · obtain ⟨C, c1, c2⟩ := h.aux_sym_1588
    refine ⟨Set.pi Set.univ fun _ => C, isCompact_univ_pi fun _ => c1, fun z => ?_⟩
    choose w aux_sym_3055 aux_sym_2416 using fun j => c2 (z j)
    exact ⟨w, fun j _ => aux_sym_3055 j, fun j _ => aux_sym_2416 j⟩
  · choose c y hy using fun j => h.alg (z j) n hn (hz j trivial)
    exact ⟨∏ j, c j, fun x => ∏ j, y j (x j), funext fun x => by
      simp [hy, Finset.prod_mul_distrib]⟩

end aux_sym_4781.AuxNs5197

end
