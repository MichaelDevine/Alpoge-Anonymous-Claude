import Proofs.WittVector.WittNumberFieldMvpoly69
import Proofs.MvPolynomial.MvpolyPolyLinearMap9

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

abbrev auxDef_994 (r m : ℕ) : AuxNs4792 r → ℕ := fun _ => m + 1

def aux_decl_96 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def auxDef_7047 (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)) :
    aux_sym_3628 p (Fin 5) (AuxStruct4 K (auxDef_994 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m))) (aux_sym_3790 p (auxDef_994 r m) K) (ρ j)

end

section AuxNs5246
variable (K : Type) [Field K] (d r : ℕ)

def aux_sym_4367 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    MvPolynomial (AuxNs4792 r × Fin d) K :=
  aeval ![X (AuxNs4792.aux_sym_1845, i), X (AuxNs4792.aux_decl_84, i)] (h i)

def mvpolyDef_27 (c : K) (i : Fin d) : MvPolynomial (AuxNs4792 r × Fin d) K :=
  X (AuxNs4792.aux_sym_1180, i) * X (AuxNs4792.aux_sym_1845, i) + X (AuxNs4792.aux_sym_2686, i) * X (AuxNs4792.aux_decl_84, i) - C c

end AuxNs5246

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

def aux_sym_8158 (p : ℕ) {ι : Type} (dep : ι → ℕ) : aux_sym_384 dep → ℕ := fun v => p ^ v.1.2

def primeSumDef_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (x e : aux_sym_3628 p (Fin 2) S) : S :=
  ∑ I ∈ (aux_sym_1175 p (auxDef_2553 2 (m + 1)) K P).support.filter (fun I => aux_sym_377 p 1 I < 1),
    ev K (auxDef_2553 2 (m + 1)) x (D p K I P) * ev K (auxDef_2553 2 (m + 1)) e (monomial I 1)

def AuxNs1871 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ)
      (l T s : ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (N : ℕ), P ∈ wittSubmoduleIInfDef p K m θ R l T s →
    weightedHomogeneousComponent (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N P ∈ wittSubmoduleIInfDef p K m θ R l T s

def AuxNs3589 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S]
      [Algebra K S]
    (x : aux_sym_3628 p ι S) (c : S) (N : ℕ) (P : AuxStruct4 K dep), P.IsWeightedHomogeneous (aux_sym_8158 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def AuxNs3318 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (AuxStruct4 K dep)), ∃ w : WittVector p (AuxStruct4 K dep),
    WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ submoduleDef_45 p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : aux_sym_384 dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def AuxNs4905 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ),
      (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (AuxStruct4 K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ submoduleDef_45 p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ submoduleDef_45 p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ submoduleDef_45 p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ submoduleDef_45 p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ submoduleDef_45 p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : AuxStruct4 K dep) (lam : ℝ), 0 ≤ lam → c ∈ submoduleDef_45 p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ submoduleDef_45 p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* AuxStruct4 K dep) c).coeff j ∈ submoduleDef_45 p dep
        K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (aux_sym_3790 p dep K l).coeff j ∈ submoduleDef_45 p dep K ω (ω l * p ^ j / p ^ m)

def AuxNs3940 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : aux_sym_3628 p (Fin n) (AuxStruct4 K dep)) (Λ D' : ℝ) (Q : AuxStruct4 K (auxDef_2553 n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ submoduleDef_45 p _ K 1 D' →
    ev K (auxDef_2553 n (m + 1)) x Q ∈ submoduleDef_45 p dep K ω (Λ * D')

def AuxNs2962 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (x e : aux_sym_3628 p (Fin 2) (AuxStruct4 K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ submoduleDef_45 p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ submoduleDef_45 p _ K 1 D' → primeSumDef_3 p K m P x e ∈ submoduleDef_45 p dep K ω (Λ * D')

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

def AuxNs629 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ)
      (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (AuxNs4792 r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (AuxNs4792.aux_sym_1845, i) ^ δ i =
        aux_sym_4367 K d r h i * Q₁ + X (AuxNs4792.aux_sym_1845, i) ^ G * Q₂ + mvpolyDef_27 K d r c i * Q₃

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

def auxDef_2477 (q r s l m κ : ℕ) : ℕ := aux_decl_644 1 q r s l m κ / 16

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3940

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem aux_sym_3449 {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem sum_prod_mem_of_finset_lem_17 {σ : Type} (s : Finset σ) (f : σ → AuxStruct4 K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ submoduleDef_45 p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ submoduleDef_45 p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1507 (p := p) (ω := ω) (γ := 0) (Q := (0 : AuxStruct4 K dep)) (zero_mem _) 0
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact aux_sym_3570 (aux_mem_lem_1507 (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem aux_eq_lem_4662 {n m : ℕ} (v : aux_sym_384 (auxDef_2553 n (m + 1))) : aux_sym_3308 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_3308]
  simp only [auxDef_2553]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem sum_eq_lem_154 {n m : ℕ} (a : aux_sym_87 (auxDef_2553 n (m + 1))) :
    aux_sym_377 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, aux_eq_lem_4662]

end AuxNs3940

open AuxNs3940 in
theorem aux_lem_25417 : AuxNs3940 := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (aux_sym_3449 ?_ (sum_prod_mem_of_finset_lem_17 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * aux_sym_377 p 1 a := by
        rw [sum_eq_lem_154, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (aux_sym_6919.1 hQ a ha) hΛ

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs2962

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem aux_mem_lem_966 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans hγ

theorem finsupp_eq_lem_37 (m : ℕ) (v : aux_sym_384 (auxDef_2553 2 (m + 1))) (k : ℕ) :
    aux_sym_377 p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, aux_sym_3308]
  congr 1
  simp only [auxDef_2553, pow_succ]
  field_simp

theorem aux_mem_lem_2644 (m : ℕ) (x : aux_sym_3628 p (Fin 2) (AuxStruct4 K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p dep K ω (Λ * p ^ j / p ^ m))
    (a : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 2 (m + 1)) x (monomial a 1) ∈ submoduleDef_45 p dep K ω (Λ * aux_sym_377 p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, aux_sym_377, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have aux_sym_6589 : ev K (auxDef_2553 2 (m + 1)) x (X v) ∈ submoduleDef_45 p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := aux_sym_3570 (aux_mem_lem_1507 aux_sym_6589 k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [aux_lem_25787, finsupp_eq_lem_37]
    refine aux_mem_lem_966 (le_of_eq ?_) h
    ring

theorem aux_sym_911 (m : ℕ) (x : aux_sym_3628 p (Fin 2) (AuxStruct4 K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDef_45 p dep K ω (Λ * p ^ j / p ^ m))
    (Q : AuxStruct4 K (auxDef_2553 2 (m + 1)))
    (hQ : Q ∈ submoduleDef_45 p _ K 1 δ) : ev K (auxDef_2553 2 (m + 1)) x Q ∈ submoduleDef_45 p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (aux_mem_lem_966 (mul_le_mul_of_nonneg_left (aux_sym_6919.1 hQ a ha) hΛ) (aux_mem_lem_2644 m x Λ hx a))

end AuxNs2962

open AuxNs2962 in
theorem aux_lem_22027 : AuxNs2962 := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := aux_sym_3570
    (aux_sym_911 m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (aux_mem_lem_2196 I hP))
    (aux_sym_911 m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (aux_sym_6919.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end aux_sym_5167.AuxNs477.aux_sym_9507

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3589

variable (p : ℕ) [Fact p.Prime]

theorem witt_mvpoly_lem :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have aux_sym_7472 : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' aux_sym_7472]
  ring

theorem witt_mvpoly_lem_9 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ,
      WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i =>
          MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using witt_mvpoly_lem p

theorem witt_coeff_eq_lem_26 {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (witt_mvpoly_lem_9 p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h

theorem aeval_eq_of_mvpoly_lem_130 {σ K S : Type} [CommRing K] [CommRing S]
    [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring

end AuxNs3589

open AuxNs3589 in
theorem aux_lem_1860 : AuxNs3589 := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := aeval_eq_of_mvpoly_lem_130 (aux_sym_8158 p dep)
      (fun v : aux_sym_384 dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, aux_sym_8158] at h ⊢
  have hf : (fun v : aux_sym_384 dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => witt_coeff_eq_lem_26 p c (x v.1.1) v.1.2
  rw [hf]
  exact h

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs5599

theorem aux_mem_lem_212 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ}
    (hf : f.totalDegree ≤ n) :
    aux_sym_2528 p dep K f ∈ submoduleDef_45 p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine aux_sym_6919.2 fun b hb => ?_
  rw [aux_iff_lem_956.1 (mem_of_mvpoly_lem_114 (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

end AuxNs5599

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end
