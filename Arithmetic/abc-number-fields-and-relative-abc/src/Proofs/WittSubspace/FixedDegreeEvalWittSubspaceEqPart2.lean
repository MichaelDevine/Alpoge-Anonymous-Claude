import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2
import Proofs.WittSubspace.WittSubspaceNs42WittCoeffStruct
import Proofs.WittSubspace.WittSubspaceNs682FrameWittMvpolyPolyPart2
import Proofs.WittSubspace.WittSubspaceNs682FrameSubmoduleCoeffIffPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)

namespace WittSubspaceEvalNs8

section Eval
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {n : ℕ}

theorem witt_subspace_eq_lem_746 {R R' : Type} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
    (φ : R →ₐ[K] R') (z : ArtinGaloisNs1088 p ι R) (Q : CoreArithmeticNs16 K fun _ : ι => n) :
    φ (ev K (fun _ : ι => n) z Q) =
      ev K (fun _ : ι => n) (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

omit [Fact p.Prime] in
theorem combinatorics_graph_eq_of_supp_zmod_lem_2 {R : Type} [CommRing R] [Algebra K R] {z z' : ArtinGaloisNs1088 p ι R}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : CoreArithmeticNs16 K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  have e : (fun v : ConvexMeasureNs106 fun _ : ι => n => (z v.1.1).coeff v.1.2) =
      fun v => (z' v.1.1).coeff v.1.2 := funext fun v => h _ _ v.2
  simp only [ev, e]
end Eval

section h_step_hyp_36998
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem witt_coeff_iff_lem_8 {R : Type} [CommRing R] {a b : WittVector p R} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

theorem witt_eq_of_mvpoly_lem_6 {R R' α : Type} [CommRing R] [CommRing R']
    (f : WittVector p R →+* WittVector p R') {z z' : α → WittVector p R'}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p R)) :
    WittVector.truncate n (eval₂ f z P) = WittVector.truncate n (eval₂ f z' P) := by
  rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext l
  exact h l
end h_step_hyp_36998

section Grading
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ}

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_2188 {κ : Type} (I J : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    index p m Γ (I + J) = index p m Γ I + index p m Γ J := by
  simp only [index, map_add]

variable (p m Γ) in
def idealDef_16 (L : ℕ) (S κ : Type) [CommRing S] : Ideal (CoreArithmeticNs16 S fun _ : κ => m + 1) where
  carrier := {f | ∀ I, index p m Γ I < L → f.coeff I = 0}
  add_mem' := by
    intro f g hf hg I hI
    simp [hf I hI, hg I hI]
  zero_mem' := by
    intro I _
    simp
  smul_mem' := by
    classical
    intro c f hf I hI
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun mvpolyPolyAbsDef_78 hij => ?_
    have hle : index p m Γ mvpolyPolyAbsDef_78.2 ≤ index p m Γ I := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [← hij, witt_subspace_eq_lem_2188]
      omega
    rw [hf _ (lt_of_le_of_lt hle hI), mul_zero]

omit [Fact p.Prime] in
theorem coeff_iff_lem_58 {L : ℕ} {S κ : Type} [CommRing S] {f : CoreArithmeticNs16 S fun _ : κ => m + 1} :
    f ∈ idealDef_16 p m Γ L S κ ↔ ∀ I, index p m Γ I < L → f.coeff I = 0 :=
  Iff.rfl

def combinatoricsGraphDef_460 (K R : Type) [Field K] [AddCommGroup R] [Module K R] (n : ℤ) : Submodule K R :=
  if 0 ≤ n then ⊤ else ⊥

variable {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

theorem mono_iff_lem_4 {x : S} {n : ℤ} : x ∈ combinatoricsGraphDef_460 K S n ↔ (n < 0 → x = 0) := by
  by_cases h : 0 ≤ n
  · simp [combinatoricsGraphDef_460, h, not_lt.2 h]
  · simp [combinatoricsGraphDef_460, h, lt_of_not_ge h]

omit [Fact p.Prime] in
theorem mono_le_lem_6 : Monotone (combinatoricsGraphDef_460 K S) ∧ (1 : S) ∈ combinatoricsGraphDef_460 K S 0 ∧
    ∀ a b, combinatoricsGraphDef_460 K S a * combinatoricsGraphDef_460 K S b ≤ combinatoricsGraphDef_460 K S (a + b) := by
  refine ⟨fun a b hab => ?_, by simp [combinatoricsGraphDef_460], fun a b => ?_⟩
  · unfold combinatoricsGraphDef_460
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · unfold combinatoricsGraphDef_460
    split_ifs <;> simp_all [Submodule.bot_mul, Submodule.mul_bot]; omega

def primeDef_48 (p m Γ : ℕ) {κ : Type} (v : ConvexMeasureNs106 fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_1736 (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    Finsupp.weight (primeDef_48 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, primeDef_48, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rfl

variable (p m Γ K) in
def WittSubspaceEvalNs6 (γ : ℤ) (a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    combinatoricsGraphDef_460 K S (Finsupp.weight (primeDef_48 p m Γ) I - p ^ j * (γ - 2 * j))

theorem witt_prime_le_lem_2 (γ : ℤ) : WittSubspaceEvalNs6 p m Γ K γ
    (0 : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

omit [Fact p.Prime] in
theorem WittSubspaceEvalNs6.mono {γ γ' : ℤ} (h : γ' ≤ γ) {a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)}
    (ha : WittSubspaceEvalNs6 p m Γ K γ a) : WittSubspaceEvalNs6 p m Γ K γ' a := by
  intro j hj I
  have := ha j hj I
  rw [mono_iff_lem_4] at this ⊢
  intro hn
  refine this ?_
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [Fact p.Prime] in
theorem witt_subspace_le_lem_218 (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight (primeDef_48 p m Γ) I := by
  rw [witt_subspace_eq_lem_1736]
  exact Int.natCast_nonneg _

theorem witt_eq_lem_206 (s : WittVector p S) :
    WittSubspaceEvalNs6 p m Γ K 0 (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) s) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff, coeff_C, mono_iff_lem_4]
  intro hn
  split_ifs with hI
  · subst hI
    exfalso
    have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    simp only [map_zero] at hn
    nlinarith
  · rfl

theorem witt_eq_lem_188 : WittSubspaceEvalNs6 p m Γ K 0 (1 : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) := by
  simpa using witt_eq_lem_206 (p := p) (m := m) (Γ := Γ) (K := K) (κ := κ) (1 : WittVector p S)

omit [Fact p.Prime] in
theorem witt_coeff_eq_lem_106 (a : κ) : WittSubspaceEvalNs6 p m Γ K Γ (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  rw [mono_iff_lem_4]
  intro hn
  split_ifs with hI
  · exfalso
    subst hI
    have hw : Finsupp.weight (primeDef_48 p m Γ)
        (Finsupp.single (⟨(a, j), Nat.lt_succ_of_le hj⟩ : ConvexMeasureNs106 fun _ : κ => m + 1) 1) =
        primeDef_48 p m Γ (⟨(a, j), Nat.lt_succ_of_le hj⟩ : ConvexMeasureNs106 fun _ : κ => m + 1) := by
      rw [Finsupp.weight_apply]
      exact (Finsupp.sum_single_index (by simp)).trans (one_smul ℕ _)
    rw [hw] at hn
    simp only [primeDef_48] at hn
    have h0 : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    have h1 : (Γ : ℤ) - 2 * j ≤ ((Γ - 2 * j : ℕ) : ℤ) := by omega
    push_cast at hn
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · rfl
end Grading

section h_step_hyp_58016
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

theorem witt_eq_lem_142 (hSub : CoreArithmeticNs160) :
    (∀ γ (a b : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)), WittSubspaceEvalNs6 p m Γ K γ a →
      WittSubspaceEvalNs6 p m Γ K γ b → WittSubspaceEvalNs6 p m Γ K γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)), WittSubspaceEvalNs6 p m Γ K γ a →
      WittSubspaceEvalNs6 p m Γ K γ' b → WittSubspaceEvalNs6 p m Γ K (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := mono_le_lem_6 (K := K) (S := S)
  obtain ⟨matrix_linear_le_lem_250, mvpoly_poly_tot_deg_le_lem_206, -⟩ := hSub p m K S κ (combinatoricsGraphDef_460 K S) (primeDef_48 p m Γ) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (matrix_linear_le_lem_250 γ a b ha hb).1, mvpoly_poly_tot_deg_le_lem_206⟩

theorem sum_mem_of_witt_lem (hSub : CoreArithmeticNs160) {α : Type} (s : Finset α)
    (f : α → WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) (γ : ℤ)
    (h : ∀ i ∈ s, WittSubspaceEvalNs6 p m Γ K γ (f i)) : WittSubspaceEvalNs6 p m Γ K γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_prime_le_lem_2 γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (witt_eq_lem_142 hSub).1 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_prod_mem_of_witt_lem_6 (hSub : CoreArithmeticNs160) {α : Type} (s : Finset α)
    (f : α → WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) (γ : α → ℤ)
    (h : ∀ i ∈ s, WittSubspaceEvalNs6 p m Γ K (γ i) (f i)) :
    WittSubspaceEvalNs6 p m Γ K (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_eq_lem_188 (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (witt_eq_lem_142 hSub).2 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_subspace_prop_of_witt_lem_70 (hSub : CoreArithmeticNs160) {γ : ℤ} {a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)}
    (ha : WittSubspaceEvalNs6 p m Γ K γ a) (n : ℕ) : WittSubspaceEvalNs6 p m Γ K (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using witt_eq_lem_188 (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | succ n ih =>
    rw [pow_succ]
    have := (witt_eq_lem_142 hSub).2 _ _ _ _ ih ha
    convert this using 1
    push_cast
    ring

theorem witt_prop_of_mvpoly_lem_4 (hSub : CoreArithmeticNs160) {α : Type}
    (z : α → WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) (hz : ∀ l, WittSubspaceEvalNs6 p m Γ K Γ (z l))
    (P : MvPolynomial α (WittVector p S)) (D : ℕ) (hP : ∀ e ∈ P.support, D ≤ e.degree) :
    WittSubspaceEvalNs6 p m Γ K (D * Γ) (eval₂ (WittVector.map C) z P) := by
  classical
  rw [eval₂_eq]
  refine sum_mem_of_witt_lem hSub _ _ _ fun e he => ?_
  have h_abs_hyp_36 := (witt_eq_lem_142 hSub).2 _ _ _ _ (witt_eq_lem_206 (P.coeff e))
    (sum_prod_mem_of_witt_lem_6 hSub e.support (fun i => z i ^ e i) _ fun i _ =>
        witt_subspace_prop_of_witt_lem_70 hSub (hz i) (e i))
  refine h_abs_hyp_36.mono ?_
  have IsPolyCoeffNatDegLePred6 : (D : ℤ) ≤ ∑ i ∈ e.support, (e i : ℤ) := by
    have := hP e he
    rw [Finsupp.degree_apply] at this
    exact_mod_cast this
  rw [zero_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 (Int.natCast_nonneg Γ)

theorem witt_subspace_prop_of_witt_matrix_lem (hSub : CoreArithmeticNs160) {σ ν : Type} [Fintype κ]
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (l : σ ⊕ ν) :
    WittSubspaceEvalNs6 p m Γ K Γ (wittMvpolyPolyDef_24 p m v l) := by
  refine sum_mem_of_witt_lem hSub _ _ _ fun a _ => ?_
  simpa using (witt_eq_lem_142 hSub).2 _ _ _ _ (witt_eq_lem_206 (v l a)) (witt_coeff_eq_lem_106 a)
end h_step_hyp_58016

end WittSubspaceEvalNs8

open WittSubspaceEvalNs8 in
theorem witt_exists_lem_2 : WittSubspaceEvalNs8 := by
  intro _ hSub p _ m Γ θ k d K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v w I hΓ hk _ _ hg hI
  classical
  obtain ⟨r, hr⟩ : ∃ r : σ ⊕ ν → WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1), ∀ l, r l =
      eval₂ (WittVector.map C) (wittMvpolyPolyDef_24 p m v) (aeval (wittMvpolyPolyDef_8 p ρ x) (g l) - X l) :=
    ⟨_, fun _ => rfl⟩
  have hgy : ∀ l, eval₂ (WittVector.map C) (wittMvpolyDef_8 p m ρ x v) (g l) =
      wittMvpolyPolyDef_24 p m v l + r l := by
    intro l
    have e := eval₂Hom_bind₁ (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1))
      (wittMvpolyPolyDef_24 p m v) (wittMvpolyPolyDef_8 p ρ x) (g l)
    simp only [coe_eval₂Hom, ← aeval_eq_bind₁] at e
    rw [hr, eval₂_sub, eval₂_X, e]
    show _ = _ + (eval₂ _ (wittMvpolyDef_8 p m ρ x v) (g l) - _)
    abel
  have h_mem_hyp_1882 : ∀ l, ∀ j < m + 1, (r l).coeff j ∈ idealDef_16 p m Γ ((θ + 1) * p ^ m) S κ := by
    intro l j hj
    rw [coeff_iff_lem_58]
    intro I' hI'
    have hH := witt_prop_of_mvpoly_lem_4 (m := m) (Γ := Γ) (K := K) hSub (wittMvpolyPolyDef_24 p m v)
      (fun l => witt_subspace_prop_of_witt_matrix_lem hSub v l) (aeval (wittMvpolyPolyDef_8 p ρ x) (g l) - X l)
      ((θ + k + 1) * p ^ m + 1) (fun e he => (hg l).2.2.2 e he)
    have hm := hH j (Nat.lt_succ_iff.1 hj) I'
    rw [mono_iff_lem_4, witt_subspace_eq_lem_1736] at hm
    rw [hr]
    refine hm ?_
    have hP : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have primeZmodDef_58 : k ≤ k * p ^ m := Nat.le_mul_of_pos_right _ hP
    have h2 : ((θ + k + 1) * p ^ m + 1) * 2 ≤ ((θ + k + 1) * p ^ m + 1) * Γ :=
      Nat.mul_le_mul_left _ (by omega)
    have h0 := Nat.zero_le (θ * p ^ m)
    have h_eq_hyp_6070 : (θ + 1) * p ^ m + 2 * m ≤ ((θ + k + 1) * p ^ m + 1) * Γ := by nlinarith
    have hjm : (j : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have h_step_hyp_33912 : (((θ + 1) * p ^ m : ℕ) : ℤ) + 2 * m ≤
        (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ := by exact_mod_cast h_eq_hyp_6070
    have h_step_hyp_26126 : (index p m Γ I' : ℤ) < (((θ + 1) * p ^ m : ℕ) : ℤ) := by exact_mod_cast hI'
    have hD : (0 : ℤ) ≤ (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ - 2 * j := by
      have := Int.natCast_nonneg ((θ + 1) * p ^ m)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hpj hD]
  have hB : ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_8 p m ρ x v) (wittMvpolyDef_30 p m x g Q) =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + (wittMvpolyPolyDef_24 p m v l + r l))
        Q := by
    set ψ := (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_8 p m ρ x v)).restrictScalars K
      with hψ
    have h_step_hyp_14316 : ∀ s : S, ψ (C s) = C s := fun s => by
      simp [hψ, ev, algebraMap_eq]
    have h_witt_eq_hyp_4 : (WittVector.map (p := p) ψ.toRingHom).comp
        (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : σ ⊕ ν => m + 1)) =
          WittVector.map (p := p) (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) := by
      ext s n
      simp [WittVector.map_coeff, h_step_hyp_14316]
    rw [wittMvpolyDef_30, show (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_8 p m ρ x v))
      (ev K _ _ Q) = ψ (ev K _ _ Q) from rfl, witt_subspace_eq_lem_746]
    refine combinatorics_graph_eq_of_supp_zmod_lem_2 (fun l j hj => ?_) Q
    have e1 : WittVector.map ψ.toRingHom (WittVector.map C (x l)) =
        WittVector.map (p := p) (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) (x l) := by
      rw [← RingHom.comp_apply, h_witt_eq_hyp_4]
    have e2 : WittVector.truncate (m + 1) (eval₂ (WittVector.map C)
        (fun i => WittVector.map ψ.toRingHom (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S i)) (g l)) =
        WittVector.truncate (m + 1)
          (eval₂ (WittVector.map C) (wittMvpolyDef_8 p m ρ x v) (g l)) := by
      refine witt_eq_of_mvpoly_lem_6 _ (fun l' => ?_) _
      rw [witt_coeff_iff_lem_8]
      intro i hi
      simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk, hi, dite_true, hψ, ev,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars']
      exact aeval_X _ (⟨(l', i), hi⟩ : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1)
    rw [← hgy l]
    refine (witt_coeff_iff_lem_8 (n := m + 1)).1 ?_ j hj
    rw [map_add, map_add, map_add, coe_eval₂Hom, MvPolynomial.hom_eval₂, h_witt_eq_hyp_4, e1, e2]
  have hD : ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) +
      (wittMvpolyPolyDef_24 p m v l + r l)) Q - mvpolyPolyDerivDef_50 p m x v Q ∈ idealDef_16 p m Γ
          ((θ + 1) * p ^ m) S κ := by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk K, show mvpolyPolyDerivDef_50 p m x v Q =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + wittMvpolyPolyDef_24 p m v l) Q from rfl,
      witt_subspace_eq_lem_746, witt_subspace_eq_lem_746]
    refine combinatorics_graph_eq_of_supp_zmod_lem_2 (fun l j hj => ?_) Q
    refine (witt_coeff_iff_lem_8 (n := m + 1)).1 ?_ j hj
    rw [← add_assoc, map_add, map_add (WittVector.truncate (m + 1))]
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (Ideal.Quotient.mkₐ K
            (idealDef_16 p m Γ ((θ + 1) * p ^ m) S κ)).toRingHom
          (r l)) = WittVector.truncate (m + 1) 0 := by
      rw [witt_coeff_iff_lem_8]
      intro i hi
      simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem.2 (h_mem_hyp_1882 l i hi)]
    rw [h0, map_zero, add_zero]
  have hc := (coeff_iff_lem_58.1 hD) I hI
  rw [coeff_sub, sub_eq_zero] at hc
  rw [hB, hc]

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)
open WittSubspaceNs682

private theorem sum_eq_lem_1752 {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    ∑ l, absDef_436 p I l = Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_le_lem_290 {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) : 2 * ∑ k, absDef_436 p I k ≤ index p m Γ I := by
  rw [sum_eq_lem_1752, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem polynomial_rings_eq_lem_6544 : IsWittSubspaceEqPred434 := by
  intro val_fld_5846 hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [coeff_eq_of_mvpoly_poly_lem_176 ρ x v A I' I]
  refine witt_subspace_mem_of_witt_mvpoly_lem ρ x v A _ _ _ fun d hd => ⟨⟨sum_prop_of_witt_mvpoly_lem hSub hΓ ρ x v A I' I d hd,
    witt_subspace_prop_of_witt_mvpoly_lem_36 hSub ρ x v A I' I d hd⟩, witt_subspace_prop_of_witt_mvpoly_lem_86 val_fld_5846 hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := sum_prop_of_witt_mvpoly_lem hSub hΓ ρ x v A I' I d hd
  have h2 := witt_subspace_prop_of_witt_mvpoly_lem_36 hSub ρ x v A I' I d hd
  have h3 := sum_le_lem_290 (p := p) hΓ I
  have h4 := sum_le_lem_290 (p := p) hΓ I'
  rw [sum_eq_lem_1752] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => absDef_436 p I a)
  have core_arithmetic_eq_lem_23628 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI core_arithmetic_eq_lem_23628
  generalize k * p ^ m = C at core_arithmetic_eq_lem_23628 ⊢
  omega

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)

private lemma witt_subspace_eq_lem_1394 (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (core_arithmetic_eq_lem_17526 : (k : ℝ) < t) :
    IsConvexMeasureLePred100 p K n t k r = ⊥ := by
  have h : (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 t ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff] at h₁
    rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ deg_ne_lem p 1 a := h₁ ha
    have e₂ : deg_ne_lem p 1 a ≤ k := h₂ ha
    linarith
  rw [IsConvexMeasureLePred100, h, Submodule.map_bot]

private lemma coeff_eq_of_witt_mvpoly_lem_30 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) P).coeff 0) =
      (wittMvpolyPolyDef_6 p K x P).coeff 0 := by
  let f : MatrixLinearNs166 K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (wittMvpolyPolyDef_6 p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, threeSiteGhzOrWittVar, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem witt_subspace_eq_lem_2452 : IsWittMvpolyPolyEqZeroPred4 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x core_arithmetic_eq_lem_17526 hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [witt_subspace_eq_lem_1394 p (m + 1) _ (by exact_mod_cast core_arithmetic_eq_lem_17526), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have matrix_eq_zero_lem_168 : (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (matrixDetDerivDef ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := coeff_eq_of_witt_mvpoly_lem_30 p m x (matrixDetDerivDef ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ matrix_eq_zero_lem_168)

end Arithmetic2.FixedDegree

end
