import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix46
import Proofs.LinearMap.LinearMapComplexAnalytic2
import Proofs.MvPolynomial.MvpolyMatrixDet53
import Proofs.MvPolynomial.MvpolyMatrixDet14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.GL

noncomputable section

open Filter Topology aux_sym_2662.F

structure AuxStruct249 where
  n : ℕ
  aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)
  a : Fin n → Fin n
  aux_sym_1951 : Finset (Fin n)
  aux_sym_9233 : ∀ i, a (a i) = a i
  aux_sym_10051 : ∀ i, a i ∈ aux_sym_1951 → i ∈ aux_sym_1951

abbrev aux_sym_10343 (n : ℕ) : Type := Fin n × Fin 2 × Fin 2

abbrev matrixDef_255 (n : ℕ) : Type := Fin n → Matrix (Fin 2) (Fin 2) ℤ

abbrev AuxNs2351 (n : ℕ) : Type := ℕ → X n 0 → matrixDef_255 n

def toC {n : ℕ} (g : matrixDef_255 n) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => (g i).map (fun x : ℤ => (x : ℂ))

def toR {n : ℕ} (g : matrixDef_255 n) : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i => (g i).map (fun x : ℤ => (x : ℝ))

def aux_sym_9850 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : aux_sym_10343 n → ℂ :=
  fun e => G e.1 e.2.1 e.2.2

def complexDef_554 {n : ℕ} (g : matrixDef_255 n) : aux_sym_10343 n → ℂ := aux_sym_9850 (toC g)

def detComplexDef (D : AuxStruct249) (T : ℝ) (N : Fin D.n → ℕ) (g : matrixDef_255 D.n) (z : Fin D.n → ℂ) : Prop :=
  (∀ (i : Fin D.n) (r s : Fin 2), |((g i r s : ℤ) : ℝ)| ≤ T) ∧ (∀ i, (g i).det = (N i : ℤ)) ∧
    mvpolyMatrixDetDef_2 D.aux_sym_4881 D.a D.aux_sym_1951 (toR g) z

def aux_sym_4230 (T : ℕ → ℝ) : Prop := Tendsto T aux_sym_10496 atTop ∧ ∀ m, 1 ≤ T m

def AuxNs1625 (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n) : Prop :=
  aux_sym_7508 S (fun m x => detComplexDef D (T m) (N m) (g m x) x.1 ∧ ¬ AuxNs4853 D.aux_sym_4881 D.a D.aux_sym_1951 x.1)

def eventuallyDef_9 {n : ℕ} (S : AuxNs274 n 0) (g : AuxNs2351 n) : Prop :=
  ∀ᶠ m in aux_sym_10496, ∃ g₀ : matrixDef_255 n, ∀ x ∈ S m, g m x = g₀

def mvpolyComplexEventuallyDef_16 {n : ℕ} (δ : ℕ) (S : AuxNs274 n 0) (g : AuxNs2351 n) (J : Finset (aux_sym_10343 n)) : Prop :=
  ∀ᶠ m in aux_sym_10496, ∃ G : MvPolynomial (aux_sym_10343 n) ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (complexDef_554 (g m x)) G = 0

def auxDef_7677 {n : ℕ} (S : AuxNs274 n 0) (g : AuxNs2351 n) (J : Finset (aux_sym_10343 n)) : Prop := ∃ δ : ℕ, mvpolyComplexEventuallyDef_16 δ S g J

def finsetCardDef_87 {n : ℕ} (S : AuxNs274 n 0) (g : AuxNs2351 n) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset (aux_sym_10343 n), J.card = k + 1 → mvpolyComplexEventuallyDef_16 δ S g J

def mvpolyComplexCoeffDef_15 {n : ℕ} (j : aux_sym_10343 n) (G : MvPolynomial (aux_sym_10343 n) ℂ) : MvPolynomial (aux_sym_10343 n) ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

def auxDef_12713 : Prop :=
  (∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n),
    aux_sym_4230 T → AuxNs1625 D T N S g → aux_sym_6058 T S → False) → aux_sym_2662.mvpolyMatrixDetDef_6

def aux_sym_8380 (D : AuxStruct249) : Finset (Fin D.n) := Finset.univ.filter (fun i => D.a i = i ∧ i ∉ D.aux_sym_1951)

def auxDef_12234 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ((N.divisors.card : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ε

def auxDef_12186 : Prop :=
  tendstoEventuallyFilterDef → ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n),
    aux_sym_4230 T → AuxNs1625 D T N S g → aux_sym_6058 T S →
    ∃ (S' : AuxNs274 D.n 0) (Ti : Finset (Fin D.n)), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ Ti ⊆ aux_sym_8380 D ∧
      aux_sym_7508 S' (fun m x => ∀ i ∈ aux_sym_8380 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

def auxDef_6006 : Prop :=
  ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n)
    (Ti : Finset (Fin D.n)), aux_sym_4230 T → AuxNs1625 D T N S g → Ti ⊆ aux_sym_8380 D →
    aux_sym_7508 S (fun m x => ∀ i ∈ aux_sym_8380 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti)) →
    aux_sym_7508 S (fun m x => ∀ i : Fin D.n,
      (D.a i ∈ Ti → g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) ∧
      (D.a i ∉ Ti → ‖x.1 i‖ ≤ T m ^ 6))

def finsetDef_319 : Prop :=
  tendstoEventuallyFilterDef → tendstoEventuallyFilterDef_2 → auxDef_12234 → ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0)
    (g : AuxNs2351 D.n) (I : Finset (Fin D.n)), aux_sym_4230 T → AuxNs1625 D T N S g → aux_sym_6058 T S →
    aux_sym_7508 S (fun m x => ∀ i ∈ I, g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) →
    ∃ (S' : AuxNs274 D.n 0) (aux_sym_1895 aux_sym_4684 : ℕ → Fin D.n → ℤ), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧
      aux_sym_7508 S' (fun m x => ∀ i ∈ I, g m x i 0 0 = aux_sym_1895 m i ∧ g m x i 1 1 = aux_sym_4684 m i)

def aux_decl_607 (D : AuxStruct249) (T : ℕ → ℝ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n) (I : Finset (Fin D.n))
    (aux_sym_1895 aux_sym_4684 : ℕ → Fin D.n → ℤ) : Prop :=
  (∀ i, i ∈ I ↔ D.a i ∈ I) ∧ Disjoint I D.aux_sym_1951 ∧
    aux_sym_7508 S (fun m x => ∀ i : Fin D.n,
      (i ∈ I → g m x i 1 0 = 0 ∧ g m x i 0 0 = aux_sym_1895 m i ∧ g m x i 1 1 = aux_sym_4684 m i) ∧
      (i ∉ I → ‖x.1 i‖ ≤ T m ^ 6))

def eventuallySumDef {n : ℕ} (T : ℕ → ℝ) (S : AuxNs274 n 0) : Set (Fin n → ℚ) :=
  {μ | ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ c : ℝ, ∀ x ∈ S m,
    |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η}

def Loc {n : ℕ} (T : ℕ → ℝ) (S : AuxNs274 n 0) : Submodule ℚ (Fin n → ℚ) where
  carrier := eventuallySumDef T S
  zero_mem' := by
    intro η _
    refine ⟨0, Filter.Eventually.of_forall fun m => ⟨0, fun x _ => ?_⟩⟩
    simp
  add_mem' := by
    intro μ ν hμ hν η hη
    obtain ⟨C1, h1⟩ := hμ η hη
    obtain ⟨aux_sym_2246, h2⟩ := hν η hη
    refine ⟨C1 + aux_sym_2246, (h1.and h2).mono fun m hm => ?_⟩
    obtain ⟨⟨c1, hc1⟩, ⟨c2, aux_sym_514⟩⟩ := hm
    refine ⟨c1 + c2, fun x hx => ?_⟩
    have e : ∑ j, (((μ + ν) j : ℚ) : ℝ) * (x.1 j).im =
        (∑ j, (μ j : ℝ) * (x.1 j).im) + ∑ j, (ν j : ℝ) * (x.1 j).im := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Rat.cast_add, add_mul]
    have a1 := abs_le.mp (hc1 x hx)
    have a2 := abs_le.mp (aux_sym_514 x hx)
    have e2 : (C1 + aux_sym_2246) * T m ^ η = C1 * T m ^ η + aux_sym_2246 * T m ^ η := by ring
    rw [e, abs_le, e2]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  smul_mem' := by
    intro q μ hμ η hη
    obtain ⟨C, h⟩ := hμ η hη
    refine ⟨|(q : ℝ)| * C, h.mono fun m hm => ?_⟩
    obtain ⟨c, hc⟩ := hm
    refine ⟨(q : ℝ) * c, fun x hx => ?_⟩
    have e : ∑ j, (((q • μ) j : ℚ) : ℝ) * (x.1 j).im = (q : ℝ) * ∑ j, (μ j : ℝ) * (x.1 j).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
      ring
    rw [e, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc x hx) (abs_nonneg _)

def auxDef_7164 {n : ℕ} (T : ℕ → ℝ) (S : AuxNs274 n 0) : Prop :=
  ∀ S' : AuxNs274 n 0, AuxNs3941 S' S → aux_sym_6058 T S' → Loc T S' = Loc T S

def auxDef_11854 : Prop :=
  ∀ (n : ℕ) (T : ℕ → ℝ) (S : AuxNs274 n 0), aux_sym_6058 T S → ∃ S' : AuxNs274 n 0, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ auxDef_7164 T S'

theorem aux_lem_31047 {n : ℕ} {T : ℕ → ℝ} {S S' : AuxNs274 n 0} (h : auxDef_7164 T S) (hs : AuxNs3941 S' S)
    (hb : aux_sym_6058 T S') : auxDef_7164 T S' :=
  fun S'' hs' hb' => (h S'' (fun m => (hs' m).trans (hs m)) hb').trans (h S' hs hb).symm

def auxDef_4478 : Prop :=
  tendstoEventuallyFilterDef → ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n),
    aux_sym_4230 T → AuxNs1625 D T N S g → aux_sym_6058 T S → auxDef_7164 T S →
    ∃ S' : AuxNs274 D.n 0, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ ∀ j : Fin D.n,
      (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S → aux_sym_7508 S' (fun m x => aux_sym_5128 T m < (x.1 j).im)

def matrixDetComplexDef_11 (D : AuxStruct249) (G : Fin D.n → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin D.n → ℂ) : Prop :=
  aux_sym_3524 z ∈ mvpolyComplexFinsetDef_5 D.aux_sym_4881 ∧ ∀ i : Fin D.n, 0 < (z i).im ∧ (G i).det ≠ 0 ∧
    G i 0 0 * z (D.a i) + G i 0 1 = z i * (G i 1 0 * z (D.a i) + G i 1 1) ∧
    (i ∈ D.aux_sym_1951 → G i 1 0 ≠ 0)

structure AuxNs223 (D : AuxStruct249) where
  aux_sym_4937 : ℕ
  ℓ : ℕ
  aux_sym_4054 : ℕ
  aux_sym_2268 : ℕ
  emb : ℕ → X D.n 0 → X aux_sym_4937 ℓ
  aux_sym_3966 : ℕ → X aux_sym_4937 ℓ → Fin D.n → Matrix (Fin 2) (Fin 2) ℂ
  zeta : ℕ → X aux_sym_4937 ℓ → Fin D.n → ℂ
  f : Fin aux_sym_2268 → ℕ → X aux_sym_4937 ℓ → ℂ
  h : ℕ → X aux_sym_4937 ℓ →ₗ[ℂ] (Fin aux_sym_4054 → ℂ)
  eg : aux_sym_10343 D.n → Fin aux_sym_4937
  aux_sym_6713 : ℕ → aux_sym_10343 D.n → ℤ
  aux_sym_3340 : Fin ℓ → Fin D.n → ℚ

open Classical in
def AuxNs223.aux_sym_8053 {D : AuxStruct249} (aux_sym_2504 : AuxNs223 D) (S : AuxNs274 D.n 0) : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ :=
  fun m => (S m).image (aux_sym_2504.emb m)

open Classical in
def AuxNs223.pull {D : AuxStruct249} (aux_sym_2504 : AuxNs223 D) (S : AuxNs274 D.n 0) (S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ) : AuxNs274 D.n 0 :=
  fun m => (S m).filter (fun x => aux_sym_2504.emb m x ∈ S' m)

structure AuxNs223.Spec {D : AuxStruct249} (aux_sym_2504 : AuxNs223 D) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0)
    (g : AuxNs2351 D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) : Prop where
  inj : ∀ m, Set.InjOn (aux_sym_2504.emb m) (S m : Set (X D.n 0))
  base : Base T (aux_sym_2504.aux_sym_8053 S)
  fld_811 : ∀ i, complexDef_440 T (aux_sym_2504.aux_sym_8053 S) (aux_sym_2504.f i)
  fld_662 : ∀ i, aux_sym_7508 (aux_sym_2504.aux_sym_8053 S) (fun m x => aux_sym_2504.f i m x = 0)
  mvpoly_eval_fld_2 : ∀ e, ∃ i, ∀ m x, aux_sym_2504.f i m x = MvPolynomial.eval (aux_sym_9850 (aux_sym_2504.aux_sym_3966 m x)) (Pm e m)
  fld_887 : ∀ m, ∀ x ∈ S m, aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x) = toC (g m x)
  fld_2360 : ∀ m, ∀ x ∈ S m, aux_sym_2504.zeta m (aux_sym_2504.emb m x) = x.1
  fld_936 : Function.Injective aux_sym_2504.eg
  fld_787 : ∀ m x (e : aux_sym_10343 D.n),
    aux_sym_9850 (aux_sym_2504.aux_sym_3966 m x) e = (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (aux_sym_2504.eg e)
  linear_map_complex_fld : ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ (h_step_3633 : Fin D.n → ℂ) (aux_sym_1056 : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
    (∀ x, aux_sym_2504.zeta m x = h_step_3633 + aux_sym_1056 x) ∧ ∀ x, ‖aux_sym_1056 x‖ ≤ T m ^ C * ‖x‖
  aux_sym_7816 : ∀ m x, x.2 = fun i => ∑ j, ((aux_sym_2504.aux_sym_3340 i j : ℚ) : ℂ) * aux_sym_2504.zeta m x j
  aux_sym_9886 : aux_sym_2504.ℓ + Module.finrank ℚ Λ = D.n
  sum_fld_8 : ∀ κ : Fin aux_sym_2504.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • aux_sym_2504.aux_sym_3340 i) ∉ Λ
  fld_2504 : aux_sym_2504.aux_sym_4054 ≤ aux_sym_2504.ℓ
  eventually_fld_2 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ aux_sym_2504.aux_sym_8053 S m, ∀ x' ∈ aux_sym_2504.aux_sym_8053 S m, aux_sym_2504.h m x = aux_sym_2504.h m x'
  h_bound : aux_sym_2504.aux_sym_4054 = aux_sym_2504.ℓ → ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∀ x x' : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖aux_sym_2504.h m x - aux_sym_2504.h m x'‖)
  encode : ∀ᶠ m in aux_sym_10496, ∀ x₀ ∈ aux_sym_2504.aux_sym_8053 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, aux_sym_2504.f i m x = 0) →
    aux_sym_2504.h m x = aux_sym_2504.h m x₀ → matrixDetComplexDef_11 D (aux_sym_2504.aux_sym_3966 m x) (aux_sym_2504.zeta m x)
  aux_sym_2534 : ∀ᶠ m in aux_sym_10496, ∀ x₀ ∈ aux_sym_2504.aux_sym_8053 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, aux_sym_2504.f i m x = 0) →
    aux_sym_2504.h m x = aux_sym_2504.h m x₀ → aux_sym_2504.aux_sym_3966 m x = aux_sym_2504.aux_sym_3966 m x₀ → aux_sym_2504.zeta m x = aux_sym_2504.zeta m x₀ → x = x₀

def aux_sym_8878 : Prop :=
  tendstoEventuallyFilterDef → tendstoEventuallyFilterDef_2 → ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n)
    (I : Finset (Fin D.n)) (aux_sym_1895 aux_sym_4684 : ℕ → Fin D.n → ℤ),
    aux_sym_4230 T → AuxNs1625 D T N S g → aux_sym_6058 T S → aux_decl_607 D T S g I aux_sym_1895 aux_sym_4684 →
    (∀ j : Fin D.n, (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S →
      aux_sym_7508 S (fun m x => aux_sym_5128 T m < (x.1 j).im)) →
    ∀ (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, aux_sym_7508 S (fun m x => MvPolynomial.eval (complexDef_554 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : AuxNs274 D.n 0) (aux_sym_2504 : AuxNs223 D), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ aux_sym_2504.Spec T N S' g (Loc T S) Pm

def complexEventuallyNormDef_2 : Prop :=
  tendstoEventuallyFilterDef → tendstoEventuallyFilterDef_2 → ∀ (α : Type) (T : ℕ → ℝ), aux_sym_4230 T → ∀ (S : finsetDef_114 α) (k : ℕ)
    (φ : Fin k → ℕ → α → ℂ),
    (∀ i, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C * T m ^ η) →
    aux_sym_6058 T S → ∃ (S' : finsetDef_114 α) (x0 : ℕ → α) (η' : ℝ), AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ 0 < η' ∧
      (∀ᶠ m in aux_sym_10496, x0 m ∈ S' m) ∧ ∀ i, aux_sym_7508 S' (fun m x => ‖φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η'))

def linearMapComplexEventuallyDef : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), aux_sym_4230 T → ∀ S : AuxNs274 N ℓ, Base T S →
    ∀ (h_step_3633 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ),
      AnalyticOnNhd ℂ φ (Metric.ball 0 1) →
      ((κ' = 0 ∧ ∀ᶠ m in aux_sym_10496, ‖aux_sym_2758 (h_step_3633 m)‖ ≤ 1 / 2) ∨
        aux_sym_7508 S (fun m x => aux_sym_5128 T m < (h_step_3633 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) →
      complexDef_440 T S (fun m x => φ (aux_sym_2758 (h_step_3633 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i)))

def complexEventuallyNormDef : Prop :=
  ∀ (n ℓ : ℕ) (T : ℕ → ℝ), aux_sym_4230 T → ∀ (ε : ℕ → Fin n → Fin ℓ → ℚ) (d0 : ℕ), 1 ≤ d0 →
    (∀ m i l, ∃ z : ℤ, (d0 : ℚ) * ε m i l = z) →
    ∀ C : ℝ, (∀ᶠ m in aux_sym_10496, ∀ i l, |((ε m i l : ℚ) : ℝ)| ≤ C * T m) →
    ∃ (aux_sym_4054 : ℕ) (aux_sym_8671 : Fin aux_sym_4054 → Fin n) (ρ : ℕ → Fin n → Fin aux_sym_4054 → ℚ), aux_sym_4054 ≤ ℓ ∧
      (∀ᶠ m in aux_sym_10496, ∀ i, ε m i = ∑ k, ρ m i k • ε m (aux_sym_8671 k)) ∧
      (aux_sym_4054 = ℓ → ∃ C' : ℝ, ∀ᶠ m in aux_sym_10496, ∀ E : Fin ℓ → ℂ,
        ‖E‖ ≤ T m ^ C' * ‖fun k => ∑ l, ((ε m (aux_sym_8671 k) l : ℚ) : ℂ) * E l‖)

def submoduleLinIndepComplexDef : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℚ (Fin n → ℚ)),
    ∃ (s' ℓ : ℕ) (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
      (κ' : Fin n → Fin ℓ → ℚ),
      s' + ℓ = n ∧ LinearIndependent ℚ μ ∧ Submodule.span ℚ (Set.range μ) = Λ ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i) ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) ∈ Λ ↔ κ' j = 0) ∧
      (∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) ∧
      ∀ u : Fin s' → ℂ, Function.Injective fun h_step_10445 : (Fin s' → ℂ) × (Fin ℓ → ℂ) =>
        fun j => ∑ i, ((κ j i : ℚ) : ℂ) * (u i + h_step_10445.1 i) + ∑ i, ((κ' j i : ℚ) : ℂ) * h_step_10445.2 i

def auxDef_6021 : Prop :=
  complexEventuallyNormDef_2 → linearMapComplexEventuallyDef → complexEventuallyNormDef → submoduleLinIndepComplexDef → aux_sym_2662.F.auxDef_5500 → aux_sym_2662.F.auxDef_3733 → aux_sym_2662.F.complexTendstoFilterDef_2 → aux_sym_2662.F.tendstoFilterDef_2 → aux_sym_2662.F.complexDef_75 → aux_sym_8878

def mvpolySubmoduleComplexDef_7 : Prop :=
  ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) (aux_sym_2504 : AuxNs223 D),
    aux_sym_4230 T → aux_sym_2504.Spec T N S g Λ Pm →
    (aux_sym_6058 T S → aux_sym_6058 T (aux_sym_2504.aux_sym_8053 S)) ∧
    (∀ (k : ℕ) (h_step_42819 : Fin k → aux_sym_10343 D.n), aux_sym_7508 (aux_sym_2504.aux_sym_8053 S) (complexDef_378 T (aux_sym_2504.eg ∘ h_step_42819))) ∧
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → aux_sym_6058 T S' →
      AuxNs3941 (aux_sym_2504.pull S S') S ∧ aux_sym_6058 T (aux_sym_2504.pull S S')

def mvpolySubmoduleComplexDef_4 : Prop :=
  ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) (aux_sym_2504 : AuxNs223 D),
    aux_sym_4230 T → aux_sym_2504.Spec T N S g Λ Pm → ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → auxDef_2642 T S' →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (aux_sym_2504.pull S S')

def schemeMvpolySubmoduleDef : Prop :=
  ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) (aux_sym_2504 : AuxNs223 D),
    aux_sym_4230 T → aux_sym_2504.Spec T N S g Λ Pm → aux_sym_2504.aux_sym_4054 = aux_sym_2504.ℓ → 0 < aux_sym_2504.ℓ →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) →
    (∀ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ t0 : Fin aux_sym_2504.aux_sym_4937 → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (aux_sym_2504.pull S S')

def aux_sym_9010 : Prop :=
  ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) (aux_sym_2504 : AuxNs223 D),
    aux_sym_4230 T → aux_sym_2504.Spec T N S g Λ Pm → ∀ (k : ℕ) (h_step_42819 : Fin k → aux_sym_10343 D.n), Function.Injective h_step_42819 →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) →
    (∃ Dg : ℕ, ∀ᶠ m in aux_sym_10496, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (aux_sym_2504.eg (h_step_42819 i))) G = 0) →
    auxDef_7677 (aux_sym_2504.pull S S') g (Finset.univ.image h_step_42819)

def aux_sym_2249 : Prop :=
  ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) (aux_sym_2504 : AuxNs223 D),
    aux_sym_2504.Spec T N S g Λ Pm →
    ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∀ y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AnalyticAt ℂ y 0 → y 0 = aux_sym_2504.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧ aux_sym_2504.h m (y s) = aux_sym_2504.h m (aux_sym_2504.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_2504.zeta m (y s) = x.1) →
      (∀ e e' : aux_sym_10343 D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y s)) e, aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y s)) e'] H = 0) →
      AuxNs4853 D.aux_sym_4881 D.a D.aux_sym_1951 x.1

def schemeMvpolySubmoduleDef_2 : Prop :=
  ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) (aux_sym_2504 : AuxNs223 D),
    aux_sym_2504.Spec T N S g Λ Pm →
    ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∀ y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, ContinuousAt y 0 → y 0 = aux_sym_2504.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧ aux_sym_2504.h m (y s) = aux_sym_2504.h m (aux_sym_2504.emb m x) ∧
        aux_sym_2504.aux_sym_3966 m (y s) = aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x) ∧ aux_sym_2504.zeta m (y s) = aux_sym_2504.zeta m (aux_sym_2504.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = aux_sym_2504.emb m x

theorem aux_lem_23657 : schemeMvpolySubmoduleDef_2 := by
  intro D T N S g Λ Pm aux_sym_2504 hF
  filter_upwards [hF.aux_sym_2534] with m hm
  intro x hx y hy hy0 aux_sym_398
  have hx' : aux_sym_2504.emb m x ∈ aux_sym_2504.aux_sym_8053 S m := by
    unfold AuxNs223.aux_sym_8053
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (aux_sym_2504.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), aux_sym_398] with s hs1 aux_sym_4074
  exact hs1 aux_sym_4074.1 aux_sym_4074.2.1 aux_sym_4074.2.2.1 aux_sym_4074.2.2.2

def mvpolyIdealComplexDef_2 : Prop :=
  ∀ (n : ℕ) (aux_sym_9461 : Finset (aux_sym_10343 n)) (δ : ℕ), 1 ≤ δ → ∀ G : aux_sym_10343 n → MvPolynomial (aux_sym_10343 n) ℂ,
    (∀ j, j ∉ aux_sym_9461 → G j ≠ 0 ∧ (G j).vars ⊆ insert j aux_sym_9461 ∧ (G j).totalDegree ≤ δ) →
    ∀ Ps : Finset (Ideal (MvPolynomial (aux_sym_10343 n) ℂ)),
      (∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ aux_sym_9461 → G j ∈ P) ∧
        ∀ F : MvPolynomial (aux_sym_10343 n) ℂ, F.vars ⊆ aux_sym_9461 → F ∈ P → F = 0) →
      Ps.card ≤ δ ^ (4 * n)

theorem aux_lem_17098 (hC : aux_sym_2662.B.mvpolyComplexFinsetDef_10) : mvpolyIdealComplexDef_2 := by
  intro n aux_sym_9461 δ hδ G hG Ps hPs
  have hG' : ∀ j, j ∉ aux_sym_9461 → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑aux_sym_9461 : Set (aux_sym_10343 n))) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC (aux_sym_10343 n) aux_sym_9461 δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial (aux_sym_10343 n) ℂ))) ⊆ aux_sym_2662.B.mvpolyIdealComplexDef_11 aux_sym_9461 G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [aux_sym_2662.B.mvpolyIdealComplexDef_11, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  have hc : Fintype.card (aux_sym_10343 n) = 4 * n := by
    simp only [aux_sym_10343, Fintype.card_prod, Fintype.card_fin]
    ring
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial (aux_sym_10343 n) ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (aux_sym_2662.B.mvpolyIdealComplexDef_11 aux_sym_9461 G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card (aux_sym_10343 n) - aux_sym_9461.card) := hcard
    _ ≤ δ ^ (4 * n) := Nat.pow_le_pow_right hδ (by rw [hc]; exact Nat.sub_le _ _)

def mvpolyComplexEventuallyDef_7 {n : ℕ} (S : AuxNs274 n 0) (g : AuxNs2351 n) (Pm : aux_sym_10343 n → ℕ → MvPolynomial (aux_sym_10343 n) ℂ)
    (aux_sym_9461 : Finset (aux_sym_10343 n)) : Prop :=
  ∀ j, j ∉ aux_sym_9461 → ∀ᶠ m in aux_sym_10496, (Pm j m).vars ⊆ insert j aux_sym_9461 ∧
    ∀ x ∈ S m, MvPolynomial.eval (complexDef_554 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0

def linearMapComplexAnalyticDef_2 {N ℓ a h_step_35232 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
      (fun i => (y u).1 (J i)) = fun i => x.1 (J i)

def linearMapComplexAnalyticDef_5 {N ℓ a h_step_35232 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin h_step_35232 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
    ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
      (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

def aux_sym_10071 : Prop :=
  aux_sym_2249 → ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) (aux_sym_2504 : AuxNs223 D)
    (k : ℕ) (h_step_42819 : Fin k → aux_sym_10343 D.n),
    aux_sym_4230 T → AuxNs1625 D T N S g → aux_sym_2504.Spec T N S g Λ Pm → mvpolyComplexEventuallyDef_7 S g Pm (Finset.univ.image h_step_42819) →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → aux_sym_6058 T S' →
      aux_sym_7508 S' (linearMapComplexAnalyticDef_2 aux_sym_2504.f aux_sym_2504.h (aux_sym_2504.eg ∘ h_step_42819)) → False

def aux_sym_1732 : Prop :=
  mvpolyIdealComplexDef_2 → aux_sym_2249 → tendstoEventuallyFilterDef → ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0)
    (g : AuxNs2351 D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) (aux_sym_2504 : AuxNs223 D) (k : ℕ) (h_step_42819 : Fin k → aux_sym_10343 D.n)
    (δ : ℕ), 1 ≤ k → Function.Injective h_step_42819 → aux_sym_4230 T → AuxNs1625 D T N S g → aux_sym_2504.Spec T N S g Λ Pm →
    mvpolyComplexEventuallyDef_7 S g Pm (Finset.univ.image h_step_42819) → 1 ≤ δ → (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : AuxNs274 aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AuxNs3941 S' (aux_sym_2504.aux_sym_8053 S) → aux_sym_6058 T S' →
      aux_sym_7508 S' (linearMapComplexAnalyticDef_5 aux_sym_2504.f aux_sym_2504.h (aux_sym_2504.eg ∘ h_step_42819)) →
      ∃ (S'' : AuxNs274 D.n 0) (g' : AuxNs2351 D.n), AuxNs3941 S'' (aux_sym_2504.pull S S') ∧ aux_sym_6058 T S'' ∧
        AuxNs1625 D T N S'' g' ∧ eventuallyDef_9 S'' g'

def mvpolyComplexFinsetDef_7 : Prop :=
  tendstoEventuallyFilterDef → ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n)
    (k : ℕ) (aux_sym_9461 : Finset (aux_sym_10343 D.n)), aux_sym_4230 T → AuxNs1625 D T N S g → aux_sym_6058 T S → finsetCardDef_87 S g k →
    aux_sym_9461.card = k →
    ∃ S' : AuxNs274 D.n 0, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ (auxDef_7677 S' g aux_sym_9461 ∨
      ∃ (Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, aux_sym_7508 S' (fun m x => MvPolynomial.eval (complexDef_554 (g m x)) (Pm e m) = 0)) ∧
        mvpolyComplexEventuallyDef_7 S' g Pm aux_sym_9461)

def finsetCardDef_11 : Prop :=
  ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n) (k : ℕ)
    (aux_sym_9461 : Finset (aux_sym_10343 D.n)), aux_sym_4230 T → AuxNs1625 D T N S g → aux_sym_6058 T S → finsetCardDef_87 S g k → aux_sym_9461.card = k →
    ∃ S' : AuxNs274 D.n 0, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ 1 ≤ k ∧
      (auxDef_7677 S' g aux_sym_9461 ∨ ∃ g' : AuxNs2351 D.n, AuxNs1625 D T N S' g' ∧ eventuallyDef_9 S' g')

def auxDef_12412 : Prop :=
  aux_sym_2662.F.mvpolyComplexDerivDef_5 → mvpolyIdealComplexDef_2 → tendstoEventuallyFilterDef → tendstoEventuallyFilterDef_2 → auxDef_12234 → auxDef_12186 → auxDef_6006 → finsetDef_319 → auxDef_11854 → auxDef_4478 → aux_sym_8878 → mvpolySubmoduleComplexDef_7 →
    mvpolySubmoduleComplexDef_4 → aux_sym_2249 → aux_sym_10071 → aux_sym_1732 → mvpolyComplexFinsetDef_7 → aux_sym_9010 → schemeMvpolySubmoduleDef → finsetCardDef_11

theorem aux_lem_32891 {n : ℕ} (S : AuxNs274 n 0) (g : AuxNs2351 n) : finsetCardDef_87 S g (4 * n) := by
  refine ⟨1, le_rfl, fun J aux_sym_5952 => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  have h2 : Fintype.card (aux_sym_10343 n) = n * (2 * 2) := by simp [aux_sym_10343, Fintype.card_prod, Fintype.card_fin]
  omega

def auxDef_10463 : Prop := ∀ (n : ℕ) (S : AuxNs274 n 0) (g : AuxNs2351 n), eventuallyDef_9 S g → finsetCardDef_87 S g 0

theorem aux_lem_2903 : auxDef_10463 := by
  intro n S g hc
  refine ⟨1, le_rfl, fun J aux_sym_5952 => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using aux_sym_5952)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (complexDef_554 g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => complexDef_554 g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (complexDef_554 g₀ e) : MvPolynomial (aux_sym_10343 n) ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial (aux_sym_10343 n) ℂ).totalDegree
            (MvPolynomial.C (complexDef_554 g₀ e) : MvPolynomial (aux_sym_10343 n) ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def aux_sym_1764 : Prop :=
  finsetCardDef_11 → ∀ (D : AuxStruct249) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : AuxNs274 D.n 0) (g : AuxNs2351 D.n),
    aux_sym_4230 T → AuxNs1625 D T N S g → aux_sym_6058 T S → False

def AuxNs5739 : Prop :=
  aux_sym_2662.F.mvpolyComplexDerivDef_5 → mvpolyIdealComplexDef_2 → tendstoEventuallyFilterDef → tendstoEventuallyFilterDef_2 → auxDef_12713 → auxDef_12234 → auxDef_12186 → auxDef_6006 → finsetDef_319 → auxDef_11854 → auxDef_4478 → aux_sym_8878 →
    mvpolySubmoduleComplexDef_7 → mvpolySubmoduleComplexDef_4 → aux_sym_2249 → aux_sym_10071 → aux_sym_1732 → mvpolyComplexFinsetDef_7 → aux_sym_9010 → schemeMvpolySubmoduleDef → auxDef_12412 → aux_sym_1764 → aux_sym_2662.mvpolyMatrixDetDef_6

theorem aux_lem_6733 : aux_sym_2662.GL.AuxNs5739 := by
  intro aux_sym_8248 aux_sym_1654 pf pc st h_step_34035 h_step_45276 h_step_40444 h_step_48492 n1 aux_sym_1186 aux_sym_8244 h_step_44090 h_step_31526 aux_sym_10718 h_step_9181 h_step_45034 h_step_8500 h_step_39213 h_step_40377 li aux_sym_3490
  exact st (aux_sym_3490 (li aux_sym_8248 aux_sym_1654 pf pc h_step_34035 h_step_45276 h_step_40444 h_step_48492 n1 aux_sym_1186 aux_sym_8244 h_step_44090 h_step_31526 aux_sym_10718 h_step_9181 h_step_45034 h_step_8500 h_step_39213 h_step_40377))

end

end aux_sym_2662.GL
