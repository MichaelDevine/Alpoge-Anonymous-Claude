import Proofs.WittVector.WittMvpolyMatrix91
import Proofs.WittVector.WittMvpolyLocalization3
import Proofs.WittVector.WittMvpolyMatrix82
import Proofs.WittVector.WittMvpolyMatrix87

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)

namespace AuxNs4584

section Eval
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {n : ℕ}

theorem aux_lem_7174 {R R' : Type} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
    (φ : R →ₐ[K] R') (z : aux_sym_3628 p ι R) (Q : AuxStruct4 K fun _ : ι => n) :
    φ (ev K (fun _ : ι => n) z Q) =
      ev K (fun _ : ι => n) (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

omit [Fact p.Prime] in
theorem aux_eq_lem_8218 {R : Type} [CommRing R] [Algebra K R] {z z' : aux_sym_3628 p ι R}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : AuxStruct4 K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  have e : (fun v : aux_sym_384 fun _ : ι => n => (z v.1.1).coeff v.1.2) =
      fun v => (z' v.1.1).coeff v.1.2 := funext fun v => h _ _ v.2
  simp only [ev, e]
end Eval

section h_step_32686
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem witt_coeff_iff_lem_4 {R : Type} [CommRing R] {a b : WittVector p R} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

theorem witt_eval_eq_of_mvpoly_lem {R R' α : Type} [CommRing R] [CommRing R']
    (f : WittVector p R →+* WittVector p R') {z z' : α → WittVector p R'}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p R)) :
    WittVector.truncate n (eval₂ f z P) = WittVector.truncate n (eval₂ f z' P) := by
  rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext l
  exact h l
end h_step_32686

section Grading
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ}

omit [Fact p.Prime] in
theorem aux_eq_lem_10195 {κ : Type} (I J : aux_sym_87 fun _ : κ => m + 1) :
    index p m Γ (I + J) = index p m Γ I + index p m Γ J := by
  simp only [index, map_add]

variable (p m Γ) in
def idealFinsetDef (L : ℕ) (S κ : Type) [CommRing S] : Ideal (AuxStruct4 S fun _ : κ => m + 1) where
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
    refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
    have hle : index p m Γ aux_sym_9412.2 ≤ index p m Γ I := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [← hij, aux_eq_lem_10195]
      omega
    rw [hf _ (lt_of_le_of_lt hle hI), mul_zero]

omit [Fact p.Prime] in
theorem coeff_iff_lem_10 {L : ℕ} {S κ : Type} [CommRing S] {f : AuxStruct4 S fun _ : κ => m + 1} :
    f ∈ idealFinsetDef p m Γ L S κ ↔ ∀ I, index p m Γ I < L → f.coeff I = 0 :=
  Iff.rfl

def auxDef_8996 (K R : Type) [Field K] [AddCommGroup R] [Module K R] (n : ℤ) : Submodule K R :=
  if 0 ≤ n then ⊤ else ⊥

variable {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

theorem aux_sym_6596 {x : S} {n : ℤ} : x ∈ auxDef_8996 K S n ↔ (n < 0 → x = 0) := by
  by_cases h : 0 ≤ n
  · simp [auxDef_8996, h, not_lt.2 h]
  · simp [auxDef_8996, h, lt_of_not_ge h]

omit [Fact p.Prime] in
theorem aux_le_lem_161 : Monotone (auxDef_8996 K S) ∧ (1 : S) ∈ auxDef_8996 K S 0 ∧
    ∀ a b, auxDef_8996 K S a * auxDef_8996 K S b ≤ auxDef_8996 K S (a + b) := by
  refine ⟨fun a b hab => ?_, by simp [auxDef_8996], fun a b => ?_⟩
  · unfold auxDef_8996
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · unfold auxDef_8996
    split_ifs <;> simp_all [Submodule.bot_mul, Submodule.mul_bot]; omega

def auxDef_2409 (p m Γ : ℕ) {κ : Type} (v : aux_sym_384 fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

omit [Fact p.Prime] in
theorem finsupp_eq_lem_80 (I : aux_sym_87 fun _ : κ => m + 1) :
    Finsupp.weight (auxDef_2409 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, auxDef_2409, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rfl

variable (p m Γ K) in
def AuxNs2696 (γ : ℤ) (a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    auxDef_8996 K S (Finsupp.weight (auxDef_2409 p m Γ) I - p ^ j * (γ - 2 * j))

theorem witt_lem_14 (γ : ℤ) : AuxNs2696 p m Γ K γ
    (0 : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

omit [Fact p.Prime] in
theorem AuxNs2696.mono {γ γ' : ℤ} (h : γ' ≤ γ) {a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}
    (ha : AuxNs2696 p m Γ K γ a) : AuxNs2696 p m Γ K γ' a := by
  intro j hj I
  have := ha j hj I
  rw [aux_sym_6596] at this ⊢
  intro hn
  refine this ?_
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [Fact p.Prime] in
theorem finsupp_le_lem_7 (I : aux_sym_87 fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight (auxDef_2409 p m Γ) I := by
  rw [finsupp_eq_lem_80]
  exact Int.natCast_nonneg _

theorem witt_ring_hom_lem_25 (s : WittVector p S) :
    AuxNs2696 p m Γ K 0 (WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1) s) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff, coeff_C, aux_sym_6596]
  intro hn
  split_ifs with hI
  · subst hI
    exfalso
    have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    simp only [map_zero] at hn
    nlinarith
  · rfl

theorem witt_lem_50 : AuxNs2696 p m Γ K 0 (1 : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) := by
  simpa using witt_ring_hom_lem_25 (p := p) (m := m) (Γ := Γ) (K := K) (κ := κ) (1 : WittVector p S)

omit [Fact p.Prime] in
theorem aux_lem_28413 (a : κ) : AuxNs2696 p m Γ K Γ (aux_sym_3790 p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [aux_sym_3790, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  rw [aux_sym_6596]
  intro hn
  split_ifs with hI
  · exfalso
    subst hI
    have hw : Finsupp.weight (auxDef_2409 p m Γ)
        (Finsupp.single (⟨(a, j), Nat.lt_succ_of_le hj⟩ : aux_sym_384 fun _ : κ => m + 1) 1) =
        auxDef_2409 p m Γ (⟨(a, j), Nat.lt_succ_of_le hj⟩ : aux_sym_384 fun _ : κ => m + 1) := by
      rw [Finsupp.weight_apply]
      exact (Finsupp.sum_single_index (by simp)).trans (one_smul ℕ _)
    rw [hw] at hn
    simp only [auxDef_2409] at hn
    have h0 : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    have h1 : (Γ : ℤ) - 2 * j ≤ ((Γ - 2 * j : ℕ) : ℤ) := by omega
    push_cast at hn
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · rfl
end Grading

section h_step_51324
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

theorem witt_lem_34 (hSub : AuxNs312) :
    (∀ γ (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)), AuxNs2696 p m Γ K γ a →
      AuxNs2696 p m Γ K γ b → AuxNs2696 p m Γ K γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)), AuxNs2696 p m Γ K γ a →
      AuxNs2696 p m Γ K γ' b → AuxNs2696 p m Γ K (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := aux_le_lem_161 (K := K) (S := S)
  obtain ⟨aux_sym_1264, aux_sym_8200, -⟩ := hSub p m K S κ (auxDef_8996 K S) (auxDef_2409 p m Γ) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (aux_sym_1264 γ a b ha hb).1, aux_sym_8200⟩

theorem sum_mem_of_witt_finset_lem (hSub : AuxNs312) {α : Type} (s : Finset α)
    (f : α → WittVector p (AuxStruct4 S fun _ : κ => m + 1)) (γ : ℤ)
    (h : ∀ i ∈ s, AuxNs2696 p m Γ K γ (f i)) : AuxNs2696 p m Γ K γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_lem_14 γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (witt_lem_34 hSub).1 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_prod_mem_of_witt_lem_3 (hSub : AuxNs312) {α : Type} (s : Finset α)
    (f : α → WittVector p (AuxStruct4 S fun _ : κ => m + 1)) (γ : α → ℤ)
    (h : ∀ i ∈ s, AuxNs2696 p m Γ K (γ i) (f i)) :
    AuxNs2696 p m Γ K (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_lem_50 (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (witt_lem_34 hSub).2 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem of_witt_lem_39 (hSub : AuxNs312) {γ : ℤ} {a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)}
    (ha : AuxNs2696 p m Γ K γ a) (n : ℕ) : AuxNs2696 p m Γ K (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using witt_lem_50 (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | succ n ih =>
    rw [pow_succ]
    have := (witt_lem_34 hSub).2 _ _ _ _ ih ha
    convert this using 1
    push_cast
    ring

theorem witt_eval_of_mvpoly_lem_10 (hSub : AuxNs312) {α : Type}
    (z : α → WittVector p (AuxStruct4 S fun _ : κ => m + 1)) (hz : ∀ l, AuxNs2696 p m Γ K Γ (z l))
    (P : MvPolynomial α (WittVector p S)) (D : ℕ) (hP : ∀ e ∈ P.support, D ≤ e.degree) :
    AuxNs2696 p m Γ K (D * Γ) (eval₂ (WittVector.map C) z P) := by
  classical
  rw [eval₂_eq]
  refine sum_mem_of_witt_finset_lem hSub _ _ _ fun e he => ?_
  have h_step_12338 := (witt_lem_34 hSub).2 _ _ _ _ (witt_ring_hom_lem_25 (P.coeff e))
    (sum_prod_mem_of_witt_lem_3 hSub e.support (fun i => z i ^ e i) _ fun i _ =>
        of_witt_lem_39 hSub (hz i) (e i))
  refine h_step_12338.mono ?_
  have aux_sym_8921 : (D : ℤ) ≤ ∑ i ∈ e.support, (e i : ℤ) := by
    have := hP e he
    rw [Finsupp.degree_apply] at this
    exact_mod_cast this
  rw [zero_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right aux_sym_8921 (Int.natCast_nonneg Γ)

theorem of_witt_matrix_lem (hSub : AuxNs312) {σ ν : Type} [Fintype κ]
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (l : σ ⊕ ν) :
    AuxNs2696 p m Γ K Γ (wittMatrixSumDef p m v l) := by
  refine sum_mem_of_witt_finset_lem hSub _ _ _ fun a _ => ?_
  simpa using (witt_lem_34 hSub).2 _ _ _ _ (witt_ring_hom_lem_25 (v l a)) (aux_lem_28413 a)
end h_step_51324

end AuxNs4584

open AuxNs4584 in
theorem aux_lem_10527 : AuxNs4584 := by
  intro _ hSub p _ m Γ θ k d K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v w I hΓ hk _ _ hg hI
  classical
  obtain ⟨r, hr⟩ : ∃ r : σ ⊕ ν → WittVector p (AuxStruct4 S fun _ : κ => m + 1), ∀ l, r l =
      eval₂ (WittVector.map C) (wittMatrixSumDef p m v) (aeval (wittMvpolyAlgHomDef p ρ x) (g l) - X l) :=
    ⟨_, fun _ => rfl⟩
  have hgy : ∀ l, eval₂ (WittVector.map C) (wittMvpolyMatrixDef_3 p m ρ x v) (g l) =
      wittMatrixSumDef p m v l + r l := by
    intro l
    have e := eval₂Hom_bind₁ (WittVector.map (C : S →+* AuxStruct4 S fun _ : κ => m + 1))
      (wittMatrixSumDef p m v) (wittMvpolyAlgHomDef p ρ x) (g l)
    simp only [coe_eval₂Hom, ← aeval_eq_bind₁] at e
    rw [hr, eval₂_sub, eval₂_X, e]
    show _ = _ + (eval₂ _ (wittMvpolyMatrixDef_3 p m ρ x v) (g l) - _)
    abel
  have h_step_23810 : ∀ l, ∀ j < m + 1, (r l).coeff j ∈ idealFinsetDef p m Γ ((θ + 1) * p ^ m) S κ := by
    intro l j hj
    rw [coeff_iff_lem_10]
    intro I' hI'
    have hH := witt_eval_of_mvpoly_lem_10 (m := m) (Γ := Γ) (K := K) hSub (wittMatrixSumDef p m v)
      (fun l => of_witt_matrix_lem hSub v l) (aeval (wittMvpolyAlgHomDef p ρ x) (g l) - X l)
      ((θ + k + 1) * p ^ m + 1) (fun e he => (hg l).2.2.2 e he)
    have hm := hH j (Nat.lt_succ_iff.1 hj) I'
    rw [aux_sym_6596, finsupp_eq_lem_80] at hm
    rw [hr]
    refine hm ?_
    have hP : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have aux_sym_10693 : k ≤ k * p ^ m := Nat.le_mul_of_pos_right _ hP
    have h2 : ((θ + k + 1) * p ^ m + 1) * 2 ≤ ((θ + k + 1) * p ^ m + 1) * Γ :=
      Nat.mul_le_mul_left _ (by omega)
    have h0 := Nat.zero_le (θ * p ^ m)
    have h_step_34892 : (θ + 1) * p ^ m + 2 * m ≤ ((θ + k + 1) * p ^ m + 1) * Γ := by nlinarith
    have hjm : (j : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have h_step_29876 : (((θ + 1) * p ^ m : ℕ) : ℤ) + 2 * m ≤
        (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ := by exact_mod_cast h_step_34892
    have h_step_23094 : (index p m Γ I' : ℤ) < (((θ + 1) * p ^ m : ℕ) : ℤ) := by exact_mod_cast hI'
    have hD : (0 : ℤ) ≤ (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ - 2 * j := by
      have := Int.natCast_nonneg ((θ + 1) * p ^ m)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hpj hD]
  have hB : ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_3 p m ρ x v) (wittMvpolyEvalDef_7 p m x g Q) =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + (wittMatrixSumDef p m v l + r l))
        Q := by
    set ψ := (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_3 p m ρ x v)).restrictScalars K
      with hψ
    have h_step_12616 : ∀ s : S, ψ (C s) = C s := fun s => by
      simp [hψ, ev, algebraMap_eq]
    have h_step_20136 : (WittVector.map (p := p) ψ.toRingHom).comp
        (WittVector.map (C : S →+* AuxStruct4 S fun _ : σ ⊕ ν => m + 1)) =
          WittVector.map (p := p) (C : S →+* AuxStruct4 S fun _ : κ => m + 1) := by
      ext s n
      simp [WittVector.map_coeff, h_step_12616]
    rw [wittMvpolyEvalDef_7, show (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_3 p m ρ x v))
      (ev K _ _ Q) = ψ (ev K _ _ Q) from rfl, aux_lem_7174]
    refine aux_eq_lem_8218 (fun l j hj => ?_) Q
    have e1 : WittVector.map ψ.toRingHom (WittVector.map C (x l)) =
        WittVector.map (p := p) (C : S →+* AuxStruct4 S fun _ : κ => m + 1) (x l) := by
      rw [← RingHom.comp_apply, h_step_20136]
    have e2 : WittVector.truncate (m + 1) (eval₂ (WittVector.map C)
        (fun i => WittVector.map ψ.toRingHom (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S i)) (g l)) =
        WittVector.truncate (m + 1)
          (eval₂ (WittVector.map C) (wittMvpolyMatrixDef_3 p m ρ x v) (g l)) := by
      refine witt_eval_eq_of_mvpoly_lem _ (fun l' => ?_) _
      rw [witt_coeff_iff_lem_4]
      intro i hi
      simp only [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk, hi, dite_true, hψ, ev,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars']
      exact aeval_X _ (⟨(l', i), hi⟩ : aux_sym_384 fun _ : σ ⊕ ν => m + 1)
    rw [← hgy l]
    refine (witt_coeff_iff_lem_4 (n := m + 1)).1 ?_ j hj
    rw [map_add, map_add, map_add, coe_eval₂Hom, MvPolynomial.hom_eval₂, h_step_20136, e1, e2]
  have hD : ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) +
      (wittMatrixSumDef p m v l + r l)) Q - aux_sym_6637 p m x v Q ∈ idealFinsetDef p m Γ
          ((θ + 1) * p ^ m) S κ := by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk K, show aux_sym_6637 p m x v Q =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + wittMatrixSumDef p m v l) Q from rfl,
      aux_lem_7174, aux_lem_7174]
    refine aux_eq_lem_8218 (fun l j hj => ?_) Q
    refine (witt_coeff_iff_lem_4 (n := m + 1)).1 ?_ j hj
    rw [← add_assoc, map_add, map_add (WittVector.truncate (m + 1))]
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (Ideal.Quotient.mkₐ K
            (idealFinsetDef p m Γ ((θ + 1) * p ^ m) S κ)).toRingHom
          (r l)) = WittVector.truncate (m + 1) 0 := by
      rw [witt_coeff_iff_lem_4]
      intro i hi
      simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem.2 (h_step_23810 l i hi)]
    rw [h0, map_zero, add_zero]
  have hc := (coeff_iff_lem_10.1 hD) I hI
  rw [coeff_sub, sub_eq_zero] at hc
  rw [hB, hc]

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)
open AuxNs4026

private theorem sum_eq_lem_609 {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : aux_sym_87 fun _ : ι => m + 1) :
    ∑ l, aux_sym_8248 p I l = Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_le_lem_82 {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : aux_sym_87 fun _ : κ => m + 1) : 2 * ∑ k, aux_sym_8248 p I k ≤ index p m Γ I := by
  rw [sum_eq_lem_609, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem aux_lem_29306 : auxDef_3727 := by
  intro aux_sym_9614 hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [coeff_of_mvpoly_lem_12 ρ x v A I' I]
  refine i_sup_mem_of_witt_mvpoly_lem ρ x v A _ _ _ fun d hd => ⟨⟨aux_le_lem_3293 hSub hΓ ρ x v A I' I d hd,
    finsupp_sum_le_of_witt_lem hSub ρ x v A I' I d hd⟩, coeff_mem_lem_59 aux_sym_9614 hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := aux_le_lem_3293 hSub hΓ ρ x v A I' I d hd
  have h2 := finsupp_sum_le_of_witt_lem hSub ρ x v A I' I d hd
  have h3 := sum_le_lem_82 (p := p) hΓ I
  have h4 := sum_le_lem_82 (p := p) hΓ I'
  rw [sum_eq_lem_609] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => aux_sym_8248 p I a)
  have aux_sym_10106 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI aux_sym_10106
  generalize k * p ^ m = C at aux_sym_10106 ⊢
  omega

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)

private lemma aux_eq_lem_6553 (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (aux_sym_7550 : (k : ℝ) < t) :
    aux_sym_8070 p K n t k r = ⊥ := by
  have h : (submoduleDef_52 p (fun _ : κ => n) K 1 t ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [submoduleDef_52, mem_restrictSupport_iff] at h₁
    rw [submoduleDef_45, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ aux_sym_377 p 1 a := h₁ ha
    have e₂ : aux_sym_377 p 1 a ≤ k := h₂ ha
    linarith
  rw [aux_sym_8070, h, Submodule.map_bot]

private lemma coeff_of_witt_mvpoly_lem_4 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : aux_sym_3628 p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) P).coeff 0) =
      (wittMvpolyRingHomDef p K x P).coeff 0 := by
  let f : AuxNs536 K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (wittMvpolyRingHomDef p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, aux_sym_3790, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem aux_lem_22838 : wittMvpolyPrimeDef_55 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x aux_sym_7550 hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [aux_eq_lem_6553 p (m + 1) _ (by exact_mod_cast aux_sym_7550), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have aux_sym_5952 : (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) K) (aux_sym_343 ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := coeff_of_witt_mvpoly_lem_4 p m x (aux_sym_343 ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ aux_sym_5952)

end aux_sym_5167.AuxNs1036

end
