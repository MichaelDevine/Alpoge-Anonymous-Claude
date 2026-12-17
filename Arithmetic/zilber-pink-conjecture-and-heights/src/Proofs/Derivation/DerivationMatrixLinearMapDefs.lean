import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrixDefs4
import Proofs.Matrix.MatrixDetLinearMapLe6

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace aux_sym_6671.aux_sym_7961
open Matrix Filter Topology Complex
open aux_sym_2962 (AuxStruct76 complexEventuallyNhdsDef_25)
open aux_sym_10665.P (aux_sym_10006 aux_sym_9876 aux_sym_8271 continuous_lem_21 aux_mem_lem_2071 aux_sym_9938 aux_sym_4150)

namespace AuxNs1543

structure aux_sym_10496 : Prop where
  it : aux_sym_2962.auxDef_4442
  aux_sym_4658 : aux_sym_2962.complexDef_624
  aux_sym_822 : aux_sym_2962.aux_sym_7375
  cn : aux_sym_10665.auxDef_10560
  aux_sym_6886 : aux_sym_10665.aux_sym_4958

variable (D : AuxStruct54)
def aux_sym_4713 : (aux_sym_3583 D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) where
  toFun f y := f y.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[irreducible] def R : Subalgebra ℂ (D.X → ℂ) := (aux_sym_10006 D).map (aux_sym_4713 D)
theorem aux_iff_lem_444 {F : D.X → ℂ} : F ∈ R D ↔ ∃ f ∈ aux_sym_10006 D, aux_sym_4713 D f = F := by unfold R; exact Subalgebra.mem_map
def aux_sym_10826 (p : D.X) : R D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (R D).val
variable {D}
theorem aux_eq_lem_7399 (p : D.X) (F : R D) : aux_sym_10826 D p F = F.1 p := rfl
def lift (F : R D) : aux_sym_3583 D.n ℝ → ℂ := ((aux_iff_lem_444 D).1 F.2).choose
theorem aux_sym_2630 (F : R D) : lift F ∈ D.aux_sym_4913 := ((aux_iff_lem_444 D).1 F.2).choose_spec.1
theorem aux_lem_280 (F : R D) (p : D.X) : lift F p.1 = F.1 p := congrFun ((aux_iff_lem_444 D).1 F.2).choose_spec.2 p
def mk (f : aux_sym_3583 D.n ℝ → ℂ) (m : f ∈ D.aux_sym_4913) : R D := ⟨aux_sym_4713 D f, (aux_iff_lem_444 D).2 ⟨f, m, rfl⟩⟩
theorem eq_of_complex_lem_4 (f : aux_sym_3583 D.n ℝ → ℂ) (m : f ∈ D.aux_sym_4913) (p : D.X) : (mk f m).1 p = f p.1 := rfl
theorem aux_eq_lem_15170 {F G : R D} (h : ∀ p : D.X, F.1 p = G.1 p) : F = G := Subtype.ext (funext h)

theorem aux_sym_5811 (h : aux_sym_10496) {F : aux_sym_3583 D.n ℝ → ℂ} (m : F ∈ D.aux_sym_4913) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : complexEventuallyNhdsDef_25 D F y :=
  (h.it D F).1.1 m.1 y hy
theorem aux_sym_4622 (h : aux_sym_10496) {F G : aux_sym_3583 D.n ℝ → ℂ} (m : F ∈ D.aux_sym_4913) (m' : G ∈ D.aux_sym_4913) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X)
    (e : F =ᶠ[𝓝[D.X] y] G) : ∀ x ∈ D.X, F x = G x :=
  (h.it D F).2.2 G _ (fun _ h' => ⟨h', self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun _ h' => ⟨aux_sym_5811 h m h', aux_sym_5811 h m' h'⟩) y hy e
theorem aux_lem_403 : (0 : aux_sym_3583 D.n ℝ → ℂ) ∈ D.aux_sym_4913 := (aux_sym_10006 D).zero_mem

theorem aux_eq_lem_6222 {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    (a + b) * (g * g') = f * g' + f' * g := by rw [← e, ← e']; ring
theorem aux_eq_lem_13482 {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    a * b * (g * g') = f * f' := by rw [← e, ← e']; ring
theorem aux_eq_lem_12213 {K : Type} [Field K] {f g f' g' aux_sym_3724 dg df' aux_sym_1464 : K} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (c : f' * g = f * g') (aux_sym_7769 : f' * dg + g * df' = f * aux_sym_1464 + g' * aux_sym_3724) :
    (df' * g' - f' * aux_sym_1464) / g' ^ 2 = (aux_sym_3724 * g - f * dg) / g ^ 2 := by
  rw [div_eq_div_iff (pow_ne_zero 2 hg') (pow_ne_zero 2 hg)]
  linear_combination (g * g') * aux_sym_7769 - (dg * g' + aux_sym_1464 * g) * c
theorem aux_lem_10654 {K : Type} [Field K] {f g f' g' aux_sym_3724 dg df' aux_sym_1464 : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * aux_sym_1464 + g' * aux_sym_3724 + (f' * dg + g * df')) * (g * g') - (f * g' + f' * g) * (g * aux_sym_1464 + g' * dg)) / (g * g') ^ 2 =
      (aux_sym_3724 * g - f * dg) / g ^ 2 + (df' * g' - f' * aux_sym_1464) / g' ^ 2 := by
  field_simp; ring
theorem aux_lem_32462 {K : Type} [Field K] {f g f' g' aux_sym_3724 dg df' aux_sym_1464 : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * df' + f' * aux_sym_3724) * (g * g') - (f * f') * (g * aux_sym_1464 + g' * dg)) / (g * g') ^ 2 =
      f / g * ((df' * g' - f' * aux_sym_1464) / g' ^ 2) + f' / g' * ((aux_sym_3724 * g - f * dg) / g ^ 2) := by
  field_simp; ring
theorem aux_lem_15538 {L : Type} [Field L] (k f g aux_sym_3724 dg : L) :
    (k * aux_sym_3724 * g - k * f * dg) / g ^ 2 = k * ((aux_sym_3724 * g - f * dg) / g ^ 2) := by ring
theorem aux_eq_lem_3891 {K : Type} [Field K] {a g x1 aux_sym_9368 h_step_39089 aux_sym_10206 aux_sym_10326 aux_sym_7297 : K} (hg : g ≠ 0)
    (e1 : a * h_step_39089 + g * x1 = aux_sym_10326) (e2 : a * aux_sym_10206 + g * aux_sym_9368 = aux_sym_7297) (h1 : h_step_39089 = aux_sym_10206) (h2 : aux_sym_10326 = aux_sym_7297) : x1 = aux_sym_9368 := by
  subst h1 h2; exact mul_left_cancel₀ hg (by linear_combination e1 - e2)

theorem aux_sym_94 (h : aux_sym_10496) : IsDomain (R D) := by
  have : Nonempty D.X := ⟨⟨_, aux_sym_4150⟩⟩
  have : NoZeroDivisors (R D) := ⟨fun {F G} e => by
    have e' : ∀ x ∈ D.X, lift F x * lift G x = 0 := fun x hx => by
      rw [aux_lem_280 F ⟨x, hx⟩, aux_lem_280 G ⟨x, hx⟩]; exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩
    have ev : (fun x => lift F x * lift G x) =ᶠ[𝓝[D.X] D.y₀] 0 := eventually_nhdsWithin_of_forall e'
    rcases (h.it D (lift F)).2.1 _ aux_sym_4150 (aux_sym_5811 h (aux_sym_2630 F) aux_sym_4150) |>.2.2 _ (aux_sym_5811 h (aux_sym_2630 G) aux_sym_4150) ev with a | a
    · left; exact aux_eq_lem_15170 fun p => (aux_lem_280 F p).symm.trans (aux_sym_4622 h (aux_sym_2630 F) aux_lem_403 aux_sym_4150 a _ p.2)
    · right; exact aux_eq_lem_15170 fun p => (aux_lem_280 G p).symm.trans (aux_sym_4622 h (aux_sym_2630 G) aux_lem_403 aux_sym_4150 a _ p.2)⟩
  exact NoZeroDivisors.to_isDomain _

section
variable [IsDomain (R D)]
variable (D) in
def M : Type := FractionRing (R D)
set_option maxHeartbeats 1000000 in
instance : Field (M D) := inferInstanceAs (Field (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra (R D) (M D) := inferInstanceAs (Algebra (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra ℂ (M D) := inferInstanceAs (Algebra ℂ (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsScalarTower ℂ (R D) (M D) := inferInstanceAs (IsScalarTower ℂ (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsFractionRing (R D) (M D) := inferInstanceAs (IsFractionRing (R D) (FractionRing (R D)))
abbrev ι : R D →+* M D := algebraMap (R D) (M D)
theorem aux_injective_lem_259 : Function.Injective (ι (D := D)) := IsFractionRing.injective (R D) (M D)
theorem aux_ne_zero_lem_883 {G : R D} (g : G ≠ 0) : ι G ≠ 0 := fun e => g (aux_injective_lem_259 (e.trans (map_zero _).symm))
theorem alg_hom_complex_eq_lem_19 (c : ℂ) : ι (algebraMap ℂ (R D) c) = algebraMap ℂ (M D) c := (IsScalarTower.algebraMap_apply ℂ (R D) (M D) c).symm

def aux_sym_96 (y : aux_sym_3583 D.n ℝ) (a : M D) (F G : R D) : Prop := ∃ hy : y ∈ D.X, aux_sym_10826 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F
open Classical in
def val (y : aux_sym_3583 D.n ℝ) (a : M D) : ℂ :=
  if h : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, aux_sym_10826 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧ z * aux_sym_10826 D ⟨y, hy⟩ G = aux_sym_10826 D ⟨y, hy⟩ F
  then h.choose else 0

theorem aux_sym_243 {a : M D} {F G F' G' : R D} (e : a * ι G = ι F) (e' : a * ι G' = ι F') : F * G' = F' * G :=
  aux_injective_lem_259 (by rw [map_mul, map_mul, ← e, ← e']; exact mul_right_comm _ _ _)

theorem aux_lem_585 {y : aux_sym_3583 D.n ℝ} {a : M D} {F G : R D} (r : aux_sym_96 y a F G) :
    val y a * aux_sym_10826 D ⟨y, r.1⟩ G = aux_sym_10826 D ⟨y, r.1⟩ F := by
  obtain ⟨hy, g, e⟩ := r
  have ex : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, aux_sym_10826 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧
      z * aux_sym_10826 D ⟨y, hy⟩ G = aux_sym_10826 D ⟨y, hy⟩ F :=
    ⟨aux_sym_10826 D ⟨y, hy⟩ F / aux_sym_10826 D ⟨y, hy⟩ G, F, G, hy, g, e, div_mul_cancel₀ _ g⟩
  have aux_sym_6589 : val y a = ex.choose := by unfold val; exact dif_pos ex
  obtain ⟨F', G', hy', g', e', z⟩ := ex.choose_spec
  rw [aux_sym_6589]
  have c := congrArg (aux_sym_10826 D ⟨y, hy⟩) (aux_sym_243 e e')
  simp only [map_mul] at c
  apply mul_right_cancel₀ g'
  rw [mul_right_comm, z, c]

theorem aux_lem_611 {y : aux_sym_3583 D.n ℝ} {a : M D} {F G : R D} (r : aux_sym_96 y a F G) :
    val y a = aux_sym_10826 D ⟨y, r.1⟩ F / aux_sym_10826 D ⟨y, r.1⟩ G := eq_div_of_mul_eq r.2.1 (aux_lem_585 r)

theorem aux_ne_zero_lem_369 (a : M D) : ∃ F G : R D, G ≠ 0 ∧ a * ι G = ι F := by
  obtain ⟨⟨F, G⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R D)) a
  exact ⟨F, G, nonZeroDivisors.ne_zero G.2, e⟩

theorem aux_lem_21447 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : aux_sym_96 y (1 : M D) 1 1 := ⟨hy, by simp, by simp⟩
theorem aux_lem_18978 {y : aux_sym_3583 D.n ℝ} {a b : M D} {F G F' G' : R D} (r : aux_sym_96 y a F G) (r' : aux_sym_96 y b F' G') :
    aux_sym_96 y (a * b) (F * F') (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_mul]; exact aux_eq_lem_13482 _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem aux_lem_10383 {y : aux_sym_3583 D.n ℝ} {a b : M D} {F G F' G' : R D} (r : aux_sym_96 y a F G) (r' : aux_sym_96 y b F' G') :
    aux_sym_96 y (a + b) (F * G' + F' * G) (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_add, map_mul, map_mul]; exact aux_eq_lem_6222 _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem alg_hom_complex_lem_5 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (c : ℂ) : aux_sym_96 y (algebraMap ℂ (M D) c) (algebraMap ℂ (R D) c) 1 :=
  ⟨hy, by simp, by rw [map_one, mul_one, alg_hom_complex_eq_lem_19]⟩
theorem aux_lem_32328 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (F : R D) : aux_sym_96 y (ι F) F 1 := ⟨hy, by simp, by simp⟩

variable (D) in
def AuxStruct4 (y : aux_sym_3583 D.n ℝ) : Subalgebra ℂ (M D) where
  carrier := {a | y ∈ D.X → ∃ F G, aux_sym_96 y a F G}
  mul_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, aux_lem_18978 r r'⟩
  add_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, aux_lem_10383 r r'⟩
  algebraMap_mem' := fun c hy => ⟨_, _, alg_hom_complex_lem_5 hy c⟩

theorem aux_lem_8092 {y : aux_sym_3583 D.n ℝ} {a : M D} {F G : R D} (r : aux_sym_96 y a F G) : a ∈ AuxStruct4 D y := fun _ => ⟨F, G, r⟩

def ε {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : AuxStruct4 D y →ₐ[ℂ] ℂ where
  toFun a := val y a
  map_one' := by
    have := aux_lem_585 (aux_lem_21447 (D := D) hy); simpa using this
  map_mul' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := aux_lem_585 (aux_lem_18978 r r'); have e1 := aux_lem_585 r; have e2 := aux_lem_585 r'
    simp only [map_mul] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 * b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  map_zero' := by
    have := aux_lem_585 (y := y) (a := (0 : M D)) (F := 0) (G := 1) ⟨hy, by simp, by simp⟩; simpa using this
  map_add' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := aux_lem_585 (aux_lem_10383 r r'); have e1 := aux_lem_585 r; have e2 := aux_lem_585 r'
    simp only [map_mul, map_add] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 + b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  commutes' c := by
    have := aux_lem_585 (alg_hom_complex_lem_5 (D := D) hy c); simpa using this
end

section
variable [IsDomain (R D)]
theorem aux_eq_lem_205 (c : ℂ) (F : R D) : ι (c • F) = algebraMap ℂ (M D) c * ι F := by
  rw [Algebra.smul_def, map_mul, alg_hom_complex_eq_lem_19]

def aux_sym_8004 (d : Derivation ℂ (R D) (R D)) (F G : R D) : M D := (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2

theorem eq_of_derivation_complex_lem_4 (d : Derivation ℂ (R D) (R D)) {a : M D} {F G F' G' : R D} (g : G ≠ 0) (g' : G' ≠ 0)
    (e : a * ι G = ι F) (e' : a * ι G' = ι F') : aux_sym_8004 d F' G' = aux_sym_8004 d F G := by
  have c0 := aux_sym_243 e' e
  have c : ι F' * ι G = ι F * ι G' := by rw [← map_mul, ← map_mul, c0]
  have l : F' * d G + G * d F' = F * d G' + G' * d F :=
    (d.leibniz F' G).symm.trans ((congrArg d c0).trans (d.leibniz F G'))
  have aux_sym_7769 : ι F' * ι (d G) + ι G * ι (d F') = ι F * ι (d G') + ι G' * ι (d F) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, l]
  exact aux_eq_lem_12213 (aux_ne_zero_lem_883 g) (aux_ne_zero_lem_883 g') c aux_sym_7769

def ext (d : Derivation ℂ (R D) (R D)) (a : M D) : M D :=
  aux_sym_8004 d (aux_ne_zero_lem_369 a).choose (aux_ne_zero_lem_369 a).choose_spec.choose

theorem aux_lem_10008 (d : Derivation ℂ (R D) (R D)) {a : M D} {F G : R D} (g : G ≠ 0) (e : a * ι G = ι F) :
    ext d a = (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2 :=
  eq_of_derivation_complex_lem_4 d g (aux_ne_zero_lem_369 a).choose_spec.choose_spec.1 e (aux_ne_zero_lem_369 a).choose_spec.choose_spec.2

theorem aux_eq_lem_9955 (d : Derivation ℂ (R D) (R D)) (F : R D) : ext d (ι F) = ι (d F) := by
  rw [aux_lem_10008 d (a := ι F) (F := F) (G := 1) one_ne_zero (by rw [map_one, mul_one]), Derivation.map_one_eq_zero]
  simp only [map_one, map_zero, mul_one, mul_zero, sub_zero, one_pow, div_one]

def aux_sym_1133 (d : Derivation ℂ (R D) (R D)) : Derivation ℂ (M D) (M D) :=
  Derivation.mk'
    { toFun := ext d
      map_add' := fun a b => by
        obtain ⟨F, G, g, e⟩ := aux_ne_zero_lem_369 a; obtain ⟨F', G', g', e'⟩ := aux_ne_zero_lem_369 b
        have r : (a + b) * ι (G * G') = ι (F * G' + F' * G) := by
          rw [map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring
        rw [aux_lem_10008 d (mul_ne_zero g g') r, aux_lem_10008 d g e, aux_lem_10008 d g' e']
        simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul]
        exact aux_lem_10654 (aux_ne_zero_lem_883 g) (aux_ne_zero_lem_883 g')
      map_smul' := fun c a => by
        obtain ⟨F, G, g, e⟩ := aux_ne_zero_lem_369 a
        have r : (c • a) * ι G = ι (c • F) := by rw [aux_eq_lem_205, smul_mul_assoc, e, Algebra.smul_def]
        rw [aux_lem_10008 d g r, aux_lem_10008 d g e, d.map_smul, aux_eq_lem_205, aux_eq_lem_205, RingHom.id_apply, Algebra.smul_def]
        exact aux_lem_15538 _ _ _ _ _ }
    fun a b => by
      obtain ⟨F, G, g, e⟩ := aux_ne_zero_lem_369 a; obtain ⟨F', G', g', e'⟩ := aux_ne_zero_lem_369 b
      have r : a * b * ι (G * G') = ι (F * F') := by
        rw [map_mul, map_mul, ← e, ← e']; ring
      change ext d (a * b) = a * ext d b + b * ext d a
      rw [aux_lem_10008 d (mul_ne_zero g g') r, aux_lem_10008 d g e, aux_lem_10008 d g' e']
      have aux_sym_10896 : a = ι F / ι G := eq_div_of_mul_eq (aux_ne_zero_lem_883 g) e
      have aux_sym_8738 : b = ι F' / ι G' := eq_div_of_mul_eq (aux_ne_zero_lem_883 g') e'
      rw [aux_sym_10896, aux_sym_8738]
      simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]
      exact aux_lem_32462 (aux_ne_zero_lem_883 g) (aux_ne_zero_lem_883 g')

theorem eq_of_derivation_complex_lem_5 (d : Derivation ℂ (R D) (R D)) (F : R D) : aux_sym_1133 d (ι F) = ι (d F) := aux_eq_lem_9955 d F

theorem eq_of_derivation_complex_lem_22 {d1 d2 : Derivation ℂ (M D) (M D)} (h : ∀ F : R D, d1 (ι F) = d2 (ι F)) : d1 = d2 := by
  ext a
  obtain ⟨F, G, g, e⟩ := aux_ne_zero_lem_369 a
  have e1 := congrArg d1 e; have e2 := congrArg d2 e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e1 e2
  exact aux_eq_lem_3891 (aux_ne_zero_lem_883 g) e1 e2 (h G) (h F)
end

section
variable (K : AuxStruct76 D)
def W (x : aux_sym_3583 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : Fin K.N → ℂ := K.A *ᵥ (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ x)
def aux_sym_4070 (f : aux_sym_3583 D.n ℝ → ℂ) : (Fin K.N → ℂ) → ℂ := fun u => f (K.pt u)
variable {K}
theorem aux_mem_lem_1159 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : K.cd y ∈ K.Ω := (K.bij.2 y hy).1
theorem eq_of_complex_lem_425 {f : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : aux_sym_4070 K f (K.cd y) = f y :=
  congrArg f (K.bij.2 y hy).2.1
theorem complex_deriv_lem_46 {f : aux_sym_3583 D.n ℝ → ℂ} (m : f ∈ D.aux_sym_4913) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) :
    DifferentiableAt ℂ (aux_sym_4070 K f) (K.cd y) :=
  ((aux_sym_8271 K.toAuxStruct68).1 m.1 _ (aux_mem_lem_1159 hy)).differentiableAt (K.op.1.mem_nhds (aux_mem_lem_1159 hy))
theorem nhds_of_complex_lem_12 {f g : aux_sym_3583 D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) :
    aux_sym_4070 K f =ᶠ[𝓝 (K.cd y)] aux_sym_4070 K g :=
  Filter.mem_of_superset (K.op.1.mem_nhds (aux_mem_lem_1159 hy)) fun u hu => e _ (K.bij.1 u hu).1
theorem complex_deriv_lem_99 {f : aux_sym_3583 D.n ℝ → ℂ} (m : f ∈ D.aux_sym_4913) (x : aux_sym_3583 D.n ℂ) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) :
    K.aux_sym_6987 0 x f y = fderiv ℂ (aux_sym_4070 K f) (K.cd y) (W K x y) := by
  have hd := (complex_deriv_lem_46 (K := K) m hy).hasFDerivAt
  have e : (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) = aux_sym_4070 K f ∘ Prod.snd := by
    funext p; simp [aux_sym_4070]
  show fderiv ℂ (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) (1, K.cd y) (K.V (0, x) (1, K.cd y)) = _
  rw [e, (HasFDerivAt.comp (1, K.cd y) hd hasFDerivAt_snd).fderiv]
  rfl

variable (K) in
def aux_sym_2682 (h : aux_sym_10496) (x : aux_sym_3583 D.n ℂ) (F : R D) : R D :=
  mk (K.aux_sym_6987 0 x (lift F)) ((h.aux_sym_4658 D K).2.2.2.1 0 x _ (aux_sym_2630 F))

theorem complex_deriv_eq_lem_59 (h : aux_sym_10496) (x : aux_sym_3583 D.n ℂ) (F : R D) {f : aux_sym_3583 D.n ℝ → ℂ} (m : f ∈ D.aux_sym_4913)
    (e : ∀ p : D.X, f p.1 = F.1 p) (p : D.X) :
    (aux_sym_2682 K h x F).1 p = fderiv ℂ (aux_sym_4070 K f) (K.cd p.1) (W K x p.1) := by
  show K.aux_sym_6987 0 x (lift F) p.1 = _
  rw [complex_deriv_lem_99 (aux_sym_2630 F) x p.2, (nhds_of_complex_lem_12 (K := K) (fun y hy => (aux_lem_280 F ⟨y, hy⟩).trans (e ⟨y, hy⟩).symm) p.2).fderiv_eq]

variable (K) in
def aux_sym_6630 (h : aux_sym_10496) (x : aux_sym_3583 D.n ℂ) : Derivation ℂ (R D) (R D) :=
  Derivation.mk'
    { toFun := aux_sym_2682 K h x
      map_add' := fun F G => aux_eq_lem_15170 fun p => by
        have m : lift F + lift G ∈ D.aux_sym_4913 := (aux_sym_10006 D).add_mem (aux_sym_2630 F) (aux_sym_2630 G)
        rw [complex_deriv_eq_lem_59 h x (F + G) m (fun q => show lift F q.1 + lift G q.1 = F.1 q + G.1 q by rw [aux_lem_280, aux_lem_280]) p]
        change _ = (aux_sym_2682 K h x F).1 p + (aux_sym_2682 K h x G).1 p
        rw [complex_deriv_eq_lem_59 h x F (aux_sym_2630 F) (aux_lem_280 F) p, complex_deriv_eq_lem_59 h x G (aux_sym_2630 G) (aux_lem_280 G) p]
        show fderiv ℂ (aux_sym_4070 K (lift F) + aux_sym_4070 K (lift G)) _ _ = _
        rw [((complex_deriv_lem_46 (aux_sym_2630 F) p.2).hasFDerivAt.add (complex_deriv_lem_46 (aux_sym_2630 G) p.2).hasFDerivAt).fderiv]; rfl
      map_smul' := fun c F => aux_eq_lem_15170 fun p => by
        have m : c • lift F ∈ D.aux_sym_4913 := (aux_sym_10006 D).smul_mem (aux_sym_2630 F) c
        rw [complex_deriv_eq_lem_59 h x (c • F) m (fun q => show c • lift F q.1 = c • F.1 q by rw [aux_lem_280]) p]
        change _ = c * (aux_sym_2682 K h x F).1 p
        rw [complex_deriv_eq_lem_59 h x F (aux_sym_2630 F) (aux_lem_280 F) p]
        show fderiv ℂ (c • aux_sym_4070 K (lift F)) _ _ = _
        rw [((complex_deriv_lem_46 (aux_sym_2630 F) p.2).hasFDerivAt.const_smul c).fderiv]; rfl }
    fun F G => aux_eq_lem_15170 fun p => by
      have m : lift F * lift G ∈ D.aux_sym_4913 := (aux_sym_10006 D).mul_mem (aux_sym_2630 F) (aux_sym_2630 G)
      change (aux_sym_2682 K h x (F * G)).1 p = F.1 p * (aux_sym_2682 K h x G).1 p + G.1 p * (aux_sym_2682 K h x F).1 p
      rw [complex_deriv_eq_lem_59 h x (F * G) m (fun q => show lift F q.1 * lift G q.1 = F.1 q * G.1 q by rw [aux_lem_280, aux_lem_280]) p,
        complex_deriv_eq_lem_59 h x F (aux_sym_2630 F) (aux_lem_280 F) p, complex_deriv_eq_lem_59 h x G (aux_sym_2630 G) (aux_lem_280 G) p]
      show fderiv ℂ (aux_sym_4070 K (lift F) * aux_sym_4070 K (lift G)) _ _ = _
      rw [((complex_deriv_lem_46 (aux_sym_2630 F) p.2).hasFDerivAt.mul (complex_deriv_lem_46 (aux_sym_2630 G) p.2).hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, eq_of_complex_lem_425 p.2, aux_lem_280]
end

section
variable [IsDomain (R D)] (K : AuxStruct76 D) (h : aux_sym_10496)
theorem complex_deriv_eq_lem_7 (x : aux_sym_3583 D.n ℂ) (F : R D) (p : D.X) :
    (aux_sym_6630 K h x F).1 p = fderiv ℂ (aux_sym_4070 K (lift F)) (K.cd p.1) (W K x p.1) := complex_deriv_eq_lem_59 h x F (aux_sym_2630 F) (aux_lem_280 F) p
theorem eq_of_complex_lem_893 (x z : aux_sym_3583 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : W K (x + z) y = W K x y + W K z y := by simp only [W, mulVec_add]
theorem eq_of_complex_lem_456 (c : ℂ) (x : aux_sym_3583 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : W K (c • x) y = c • W K x y := by simp only [W, mulVec_smul]

def auxDef_261 : aux_sym_3583 D.n ℂ →ₗ[ℂ] Derivation ℂ (M D) (M D) where
  toFun x := aux_sym_1133 (aux_sym_6630 K h x)
  map_add' x z := eq_of_derivation_complex_lem_22 fun F => by
    rw [Derivation.add_apply, eq_of_derivation_complex_lem_5, eq_of_derivation_complex_lem_5, eq_of_derivation_complex_lem_5, ← map_add]
    congr 1
    exact aux_eq_lem_15170 fun p => by
      change (aux_sym_6630 K h (x + z) F).1 p = (aux_sym_6630 K h x F).1 p + (aux_sym_6630 K h z F).1 p
      rw [complex_deriv_eq_lem_7, complex_deriv_eq_lem_7, complex_deriv_eq_lem_7, eq_of_complex_lem_893, map_add]
  map_smul' c x := eq_of_derivation_complex_lem_22 fun F => by
    rw [Derivation.smul_apply, eq_of_derivation_complex_lem_5, eq_of_derivation_complex_lem_5, RingHom.id_apply, Algebra.smul_def (A := M D), ← aux_eq_lem_205]
    congr 1
    exact aux_eq_lem_15170 fun p => by
      change (aux_sym_6630 K h (c • x) F).1 p = c * (aux_sym_6630 K h x F).1 p
      rw [complex_deriv_eq_lem_7, complex_deriv_eq_lem_7, eq_of_complex_lem_456, map_smul, smul_eq_mul]
theorem eq_of_complex_lem_776 (x : aux_sym_3583 D.n ℂ) (F : R D) : auxDef_261 K h x (ι F) = ι (aux_sym_6630 K h x F) := eq_of_derivation_complex_lem_5 _ F

theorem aux_mem_lem_1072 (q : Fin K.N) : (fun y => K.cd y q) ∈ D.aux_sym_4913 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 K.op.2.2.1
  refine ⟨⟨fun z => (K.A *ᵥ z) q, ?_, fun y hy => ?_⟩, C, 0, fun y hy => ?_⟩
  · show DifferentiableOn ℂ (fun z : Fin D.n → ℂ => ∑ j, K.A q j * z j) _
    fun_prop
  · show K.cd y q = (K.A *ᵥ D.co D.y₀ y) q
    rw [← (K.bij.2 y hy).2.2, mulVec_mulVec, K.aux_sym_1303.1, one_mulVec]
  · simpa using (norm_le_pi_norm (K.cd y) q).trans (hC _ (aux_mem_lem_1159 hy))
def aux_sym_10081 (q : Fin K.N) : R D := mk _ (aux_mem_lem_1072 K q)
end

section
variable [IsDomain (R D)] {K : AuxStruct76 D} (h : aux_sym_10496)
theorem aux_eq_lem_4597 {L : Type} [Field L] {u g : L} (hg : g ≠ 0) : u / g ^ 2 * (g * g) = u := by
  rw [← sq]; exact div_mul_cancel₀ u (pow_ne_zero 2 hg)
theorem aux_ne_zero_lem_664 {y : aux_sym_3583 D.n ℝ} {hy : y ∈ D.X} {G : R D} (g : aux_sym_10826 D ⟨y, hy⟩ G ≠ 0) : G ≠ 0 := by
  rintro rfl; exact g (map_zero _)

theorem aux_eq_lem_11213 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (q : Fin K.N) : ι (aux_sym_10081 K q) ∈ AuxStruct4 D y ∧ val y (ι (aux_sym_10081 K q)) = K.cd y q := by
  refine ⟨aux_lem_8092 (aux_lem_32328 hy _), ?_⟩
  rw [aux_lem_611 (aux_lem_32328 hy _), map_one, div_one]; rfl

theorem aux_ne_zero_lem_744 {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (a : M D) : ∃ b ∈ AuxStruct4 D y, b ≠ 0 ∧ b * a ∈ AuxStruct4 D y := by
  obtain ⟨F, G, g, e⟩ := aux_ne_zero_lem_369 a
  exact ⟨ι G, aux_lem_8092 (aux_lem_32328 hy G), aux_ne_zero_lem_883 g, by rw [mul_comm, e]; exact aux_lem_8092 (aux_lem_32328 hy F)⟩

theorem aux_lem_16098 {y : aux_sym_3583 D.n ℝ} {a : M D} {F G : R D} (r : aux_sym_96 y a F G) (n : val y a ≠ 0) : a⁻¹ ∈ AuxStruct4 D y := by
  rw [aux_lem_611 r] at n
  have aux_sym_1305 : aux_sym_10826 D ⟨y, r.1⟩ F ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at n)
  have a0 : a ≠ 0 := by
    rintro rfl
    have := r.2.2
    rw [zero_mul] at this
    exact aux_ne_zero_lem_664 aux_sym_1305 (aux_injective_lem_259 (this.symm.trans (map_zero _).symm))
  exact aux_lem_8092 ⟨r.1, aux_sym_1305, (congrArg (a⁻¹ * ·) r.2.2).symm.trans (inv_mul_cancel_left₀ a0 _)⟩

theorem of_complex_lem_890 (x : aux_sym_3583 D.n ℂ) {y : aux_sym_3583 D.n ℝ} {a : M D} {F G : R D} (r : aux_sym_96 y a F G) :
    aux_sym_96 y (auxDef_261 K h x a) (aux_sym_6630 K h x F * G - F * aux_sym_6630 K h x G) (G * G) := by
  refine ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r.2.1, ?_⟩
  change ext (aux_sym_6630 K h x) a * ι (G * G) = _
  rw [aux_lem_10008 _ (aux_ne_zero_lem_664 r.2.1) r.2.2, map_mul, map_sub, map_mul, map_mul]
  exact aux_eq_lem_4597 (aux_ne_zero_lem_883 (aux_ne_zero_lem_664 r.2.1))

theorem aux_eq_lem_15152 (K : AuxStruct76 D) {y : aux_sym_3583 D.n ℝ} {a : M D} {F G : R D} (r : aux_sym_96 y a F G) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ hx : x ∈ D.X, aux_sym_96 x a F G ∧ val x a = lift F x / lift G x := by
  have c := (continuous_lem_21 K.toAuxStruct68 (aux_sym_2630 G).1 y r.1).eventually_ne (by rw [aux_lem_280 G ⟨y, r.1⟩]; exact r.2.1)
  filter_upwards [c, self_mem_nhdsWithin] with x hx m
  have aux_sym_10513 : aux_sym_96 x a F G := ⟨m, by rw [aux_eq_lem_7399, ← aux_lem_280 G ⟨x, m⟩]; exact hx, r.2.2⟩
  exact ⟨m, aux_sym_10513, by rw [aux_lem_611 aux_sym_10513, aux_eq_lem_7399, aux_eq_lem_7399, ← aux_lem_280 F ⟨x, m⟩, ← aux_lem_280 G ⟨x, m⟩]⟩

theorem aux_lem_727 (h : aux_sym_10496) (K : AuxStruct76 D) {y : aux_sym_3583 D.n ℝ} {a : M D} {F G : R D} (r : aux_sym_96 y a F G) : complexEventuallyNhdsDef_25 D (val · a) y := by
  obtain ⟨φ, aux_sym_5420, ev⟩ := aux_sym_5811 h (aux_sym_2630 F) r.1
  obtain ⟨ψ, h_step_44612, aux_sym_6025⟩ := aux_sym_5811 h (aux_sym_2630 G) r.1
  have aux_sym_6713 : ψ (D.co D.y₀ y) ≠ 0 := by
    rw [← aux_sym_6025.self_of_nhdsWithin r.1, aux_lem_280 G ⟨y, r.1⟩]; exact r.2.1
  refine ⟨fun z => φ z / ψ z, aux_sym_5420.div h_step_44612 aux_sym_6713, ?_⟩
  filter_upwards [aux_eq_lem_15152 K r, ev, aux_sym_6025] with x ⟨_, _, e⟩ e1 e2
  rw [e, e1, e2]

theorem aux_eq_zero_lem_5 (h : aux_sym_10496) (K : AuxStruct76 D) {y : aux_sym_3583 D.n ℝ} {a : M D} {F G : R D} (r : aux_sym_96 y a F G)
    (z : (val · a) =ᶠ[𝓝[D.X] y] 0) : a = 0 := by
  have e : lift F =ᶠ[𝓝[D.X] y] 0 := by
    filter_upwards [aux_eq_lem_15152 K r, z] with x ⟨m, aux_sym_10513, e⟩ e'
    have g := aux_sym_10513.2.1
    rw [aux_eq_lem_7399, ← aux_lem_280 G ⟨x, m⟩] at g
    rw [e'] at e
    exact (div_eq_zero_iff.1 e.symm).resolve_right g
  have aux_sym_849 : F = 0 := aux_eq_lem_15170 fun p => (aux_lem_280 F p).symm.trans (aux_sym_4622 h (aux_sym_2630 F) aux_lem_403 r.1 e _ p.2)
  have := r.2.2
  rw [aux_sym_849, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (aux_ne_zero_lem_883 (aux_ne_zero_lem_664 r.2.1))
end

section
variable [IsDomain (R D)]
theorem ne_zero_of_complex_lem_98 (f g : aux_sym_3583 D.n ℝ → ℂ) (aux_sym_2417 : f ∈ D.aux_sym_4913) (aux_sym_9945 : g ∈ D.aux_sym_4913) :
    ∃ a : M D, ∀ y ∈ D.X, g y ≠ 0 → a ∈ AuxStruct4 D y ∧ val y a * g y = f y := by
  by_cases aux_sym_6713 : mk g aux_sym_9945 = 0
  · refine ⟨0, fun y hy n => absurd ?_ n⟩
    have := congrArg (fun F : R D => F.1 ⟨y, hy⟩) aux_sym_6713
    exact this
  · refine ⟨ι (mk f aux_sym_2417) / ι (mk g aux_sym_9945), fun y hy n => ?_⟩
    have r : aux_sym_96 y (ι (mk f aux_sym_2417) / ι (mk g aux_sym_9945)) (mk f aux_sym_2417) (mk g aux_sym_9945) := ⟨hy, n, div_mul_cancel₀ _ (aux_ne_zero_lem_883 aux_sym_6713)⟩
    exact ⟨aux_lem_8092 r, aux_lem_585 r⟩
end

section
variable {K : AuxStruct76 D}
theorem eq_of_complex_lem_272 {f g : aux_sym_3583 D.n ℝ → ℂ} (aux_sym_2417 : f ∈ D.aux_sym_4913) (aux_sym_9945 : g ∈ D.aux_sym_4913) (e : ∀ x ∈ D.X, f x = g x)
    (x : aux_sym_3583 D.n ℂ) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : K.aux_sym_6987 0 x f y = K.aux_sym_6987 0 x g y := by
  rw [complex_deriv_lem_99 aux_sym_2417 x hy, complex_deriv_lem_99 aux_sym_9945 x hy, (nhds_of_complex_lem_12 e hy).fderiv_eq]

theorem complex_eq_lem_174 (h : aux_sym_10496) {f : aux_sym_3583 D.n ℝ → ℂ} (m : f ∈ D.aux_sym_4913) (x z : aux_sym_3583 D.n ℂ) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) :
    K.aux_sym_6987 0 x (K.aux_sym_6987 0 z f) y - K.aux_sym_6987 0 z (K.aux_sym_6987 0 x f) y = -K.aux_sym_6987 0 (ad D.L ℂ x *ᵥ z) f y := by
  obtain ⟨-, hs⟩ := (h.aux_sym_4658 D K).2.2.2.2 y hy
  obtain ⟨aux_sym_5420, ev⟩ := (hs 1).2 0 f
  have H := aux_sym_5811 h m hy
  have a := (aux_sym_5420 one_ne_zero).1 H
  have e1 := ev H (0, z); have e2 := ev H (0, x)
  have aux_sym_1028 := (h.aux_sym_4658 D K).2.2.1 (0, x) (0, z) (1, K.cd y) (K.hat 0 f) a
  dsimp only at e1 e2 aux_sym_1028
  simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add] at e1 e2
  have aux_sym_5336 : aux_sym_2962.aux_sym_3308 K.V (0, x) (aux_sym_2962.aux_sym_3308 K.V (0, z) (K.hat 0 f)) (1, K.cd y) =
      aux_sym_2962.aux_sym_3308 K.V (0, x) (K.hat 0 (K.aux_sym_6987 0 z f)) (1, K.cd y) := by
    show fderiv ℂ (aux_sym_2962.aux_sym_3308 K.V (0, z) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.aux_sym_6987 0 z f)) _ _
    rw [e1.fderiv_eq]
  have aux_sym_5555 : aux_sym_2962.aux_sym_3308 K.V (0, z) (aux_sym_2962.aux_sym_3308 K.V (0, x) (K.hat 0 f)) (1, K.cd y) =
      aux_sym_2962.aux_sym_3308 K.V (0, z) (K.hat 0 (K.aux_sym_6987 0 x f)) (1, K.cd y) := by
    show fderiv ℂ (aux_sym_2962.aux_sym_3308 K.V (0, x) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.aux_sym_6987 0 x f)) _ _
    rw [e2.fderiv_eq]
  rw [aux_sym_5336, aux_sym_5555] at aux_sym_1028
  exact aux_sym_1028

variable [IsDomain (R D)]
theorem complex_eq_lem_697 (h : aux_sym_10496) (x z : aux_sym_3583 D.n ℂ) (F : R D) :
    aux_sym_6630 K h x (aux_sym_6630 K h z F) - aux_sym_6630 K h z (aux_sym_6630 K h x F) = -aux_sym_6630 K h (ad D.L ℂ x *ᵥ z) F := aux_eq_lem_15170 fun p => by
  have aux_sym_7331 : K.aux_sym_6987 0 z (lift F) ∈ D.aux_sym_4913 := (h.aux_sym_4658 D K).2.2.2.1 0 z _ (aux_sym_2630 F)
  have aux_sym_4537 : K.aux_sym_6987 0 x (lift F) ∈ D.aux_sym_4913 := (h.aux_sym_4658 D K).2.2.2.1 0 x _ (aux_sym_2630 F)
  change K.aux_sym_6987 0 x (lift (aux_sym_6630 K h z F)) p.1 - K.aux_sym_6987 0 z (lift (aux_sym_6630 K h x F)) p.1 = -K.aux_sym_6987 0 (ad D.L ℂ x *ᵥ z) (lift F) p.1
  rw [eq_of_complex_lem_272 (aux_sym_2630 _) aux_sym_7331 (fun q hq => aux_lem_280 (aux_sym_6630 K h z F) ⟨q, hq⟩) x p.2,
    eq_of_complex_lem_272 (aux_sym_2630 _) aux_sym_4537 (fun q hq => aux_lem_280 (aux_sym_6630 K h x F) ⟨q, hq⟩) z p.2]
  exact complex_eq_lem_174 h (aux_sym_2630 F) x z p.2

theorem complex_eq_lem_117 (h : aux_sym_10496) (x z : aux_sym_3583 D.n ℂ) (a : M D) :
    auxDef_261 K h x (auxDef_261 K h z a) - auxDef_261 K h z (auxDef_261 K h x a) = -auxDef_261 K h (ad D.L ℂ x *ᵥ z) a := by
  have : ⁅auxDef_261 K h x, auxDef_261 K h z⁆ = -auxDef_261 K h (ad D.L ℂ x *ᵥ z) := eq_of_derivation_complex_lem_22 fun F => by
    rw [Derivation.commutator_apply, eq_of_complex_lem_776, eq_of_complex_lem_776, eq_of_complex_lem_776, eq_of_complex_lem_776, Derivation.neg_apply, eq_of_complex_lem_776, ← map_sub, ← map_neg, complex_eq_lem_697]
  have := congrArg (· a) this
  simpa only [Derivation.commutator_apply, Derivation.neg_apply] using this
end
end AuxNs1543
end aux_sym_6671.aux_sym_7961
