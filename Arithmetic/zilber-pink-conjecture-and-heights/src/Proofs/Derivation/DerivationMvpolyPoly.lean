import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs6063

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z MvPolynomial

noncomputable section

section Graded

variable {σ : Type}

def AuxStruct114 (A : Set σ) (g : σ → ℕ) (N : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  restrictSupport ℂ {s | (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N}

variable {A : Set σ} {g : σ → ℕ}

theorem aux_lem_27826 {N N' : ℕ} (h : N ≤ N') {p : MvPolynomial σ ℂ} (hp : p ∈ AuxStruct114 A g N) :
    p ∈ AuxStruct114 A g N' := by
  rw [AuxStruct114, mem_restrictSupport_iff] at hp ⊢
  intro s hs
  exact ⟨(hp hs).1, (hp hs).2.trans h⟩

theorem aux_lem_5703 {N N' : ℕ} {p q : MvPolynomial σ ℂ} (hp : p ∈ AuxStruct114 A g N) (hq : q ∈ AuxStruct114 A g N') :
    p * q ∈ AuxStruct114 A g (N + N') := by
  classical
  rw [AuxStruct114, mem_restrictSupport_iff] at hp hq ⊢
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hs)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp [(hp ha).1 x hx, (hq hb).1 x hx]
  · rw [map_add]
    exact Nat.add_le_add (hp ha).2 (hq hb).2

theorem mvpoly_complex_mem_lem_2 (c : ℂ) : (C c : MvPolynomial σ ℂ) ∈ AuxStruct114 A g 0 := by
  classical
  rw [AuxStruct114, mem_restrictSupport_iff]
  intro s hs
  rw [C_apply] at hs
  have := support_monomial_subset hs
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem mvpoly_complex_mem_lem_7 {x : σ} (hx : x ∈ A) : (X x : MvPolynomial σ ℂ) ∈ AuxStruct114 A g (g x) := by
  classical
  rw [AuxStruct114, mem_restrictSupport_iff]
  intro s hs
  rw [support_X, Finset.coe_singleton, Set.mem_singleton_iff] at hs
  subst hs
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hy hx
  · rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

theorem of_complex_lem_933 {N : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ AuxStruct114 A g N) (n : ℕ) :
    p ^ n ∈ AuxStruct114 A g (n * N) := by
  induction n with
  | zero => simpa using mvpoly_complex_mem_lem_2 (A := A) (g := g) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact aux_lem_5703 ih hp

theorem prod_mem_of_complex_finset_lem_9 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℂ) (a : ι → ℕ)
    (h : ∀ i ∈ t, f i ∈ AuxStruct114 A g (a i)) : (∏ i ∈ t, f i) ∈ AuxStruct114 A g (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using mvpoly_complex_mem_lem_2 (A := A) (g := g) 1
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact aux_lem_5703 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem aux_lem_30019 {τ : Type} {B : Set τ} {g' : τ → ℕ} {N N' : ℕ}
    (φ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (h : ∀ (s : σ →₀ ℕ) (c : ℂ), (∀ x, x ∉ A → s x = 0) → Finsupp.weight g s ≤ N →
      φ (monomial s c) ∈ AuxStruct114 B g' N') {p : MvPolynomial σ ℂ} (hp : p ∈ AuxStruct114 A g N) :
    φ p ∈ AuxStruct114 B g' N' := by
  rw [AuxStruct114, mem_restrictSupport_iff] at hp
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun s hs => h s _ (hp hs).1 (hp hs).2

theorem mvpoly_mem_of_complex_lem_2 {N : ℕ} (x : σ) {p : MvPolynomial σ ℂ} (hp : p ∈ AuxStruct114 A g N) :
    pderiv x p ∈ AuxStruct114 A g N := by
  classical
  refine aux_lem_30019 (B := A) (g' := g) (pderiv x).toLinearMap (fun s c hA hw => ?_) hp
  show pderiv x (monomial s c) ∈ _
  rw [pderiv_monomial, AuxStruct114, mem_restrictSupport_iff]
  intro t ht
  have ht' := support_monomial_subset ht
  rw [Finset.mem_singleton] at ht'
  subst ht'
  refine ⟨fun y hy => ?_, ?_⟩
  · simp [hA y hy]
  · refine le_trans ?_ hw
    have hle : s - Finsupp.single x 1 ≤ s := tsub_le_self
    have := congrArg (Finsupp.weight g) (add_tsub_cancel_of_le hle)
    rw [map_add] at this
    omega

theorem poly_aeval_mem_of_mvpoly_lem {N : ℕ} (P : Polynomial ℂ) {q : MvPolynomial σ ℂ} (hq : q ∈ AuxStruct114 A g 0) :
    Polynomial.aeval q P ∈ AuxStruct114 A g N := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact aux_lem_27826 (Nat.zero_le _) (by simpa using of_complex_lem_933 hq i)

theorem aux_iff_lem_517 {N : ℕ} {p : MvPolynomial σ ℂ} :
    p ∈ AuxStruct114 A g N ↔ ∀ s ∈ p.support, (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N := by
  rw [AuxStruct114, mem_restrictSupport_iff]
  rfl

end Graded

def finsetDef_435 (J : Finset (Fin 4)) : Set (Fin 8 ⊕ Fin 8) := {x | ∀ k, x = Sum.inl k → k ∈ aux_sym_10930 J}

def auxDef_11325 : Fin 8 ⊕ Fin 8 → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem mem_of_finset_lem_102 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.castAdd 4 i ∈ aux_sym_10930 J :=
  ⟨i, hi, Or.inl rfl⟩

theorem mem_of_finset_lem_25 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.natAdd 4 i ∈ aux_sym_10930 J :=
  ⟨i, hi, Or.inr rfl⟩

theorem mem_of_finset_lem_111 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : aux_sym_3776 i ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 1 :=
  mvpoly_complex_mem_lem_7 (g := auxDef_11325) (fun k hk => by cases hk; exact mem_of_finset_lem_102 hi)

theorem mem_of_finset_lem_83 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : aux_sym_2423 i ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 1 :=
  mvpoly_complex_mem_lem_7 (g := auxDef_11325) (fun k hk => by cases hk; exact mem_of_finset_lem_25 hi)

theorem mem_of_finset_lem_81 {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : aux_sym_4521 i ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N :=
  aux_lem_27826 (Nat.zero_le _) (mvpoly_complex_mem_lem_7 (g := auxDef_11325) (fun k hk => by cases hk))

theorem mem_of_finset_lem_91 {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : aux_sym_10625 i ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N :=
  aux_lem_27826 (Nat.zero_le _) (mvpoly_complex_mem_lem_7 (g := auxDef_11325) (fun k hk => by cases hk))

theorem mem_of_complex_finset_lem_8 (l : ℂ) {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) :
    aux_sym_8269 l i ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 3 := by
  have h1 : aux_sym_2423 i - aux_sym_10625 i ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 1 := Submodule.sub_mem _ (mem_of_finset_lem_83 hi) (mem_of_finset_lem_91 i)
  have h2 : aux_sym_3776 i - aux_sym_4521 i ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 1 := Submodule.sub_mem _ (mem_of_finset_lem_111 hi) (mem_of_finset_lem_81 i)
  have h3 : MvPolynomial.C (aux_decl_67 l) + aux_sym_3776 i + aux_sym_4521 i ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (aux_lem_27826 (Nat.zero_le _) (mvpoly_complex_mem_lem_2 _)) (mem_of_finset_lem_111 hi))
      (mem_of_finset_lem_81 i)
  have := aux_lem_5703 h3 (of_complex_lem_933 h2 2)
  exact Submodule.sub_mem _ (aux_lem_27826 (by norm_num) (of_complex_lem_933 h1 2)) this

theorem mem_of_mvpoly_complex_lem_3 (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ)
    (hF : ∀ i, F.degreeOf i < D) : aux_sym_25 l J D F ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 (12 * D) := by
  refine Submodule.sum_mem _ fun m hm => ?_
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (if i ∈ J then (aux_sym_3776 i - aux_sym_4521 i) ^ (2 * D - 2 * m i) * aux_sym_8269 l i ^ m i else aux_sym_4521 i ^ m i) ∈
        AuxStruct114 (finsetDef_435 J) auxDef_11325 (3 * D) := by
    intro i _
    have hmi : m i < D := lt_of_le_of_lt (monomial_le_degreeOf i hm) (hF i)
    split_ifs with hi
    · have h2 : aux_sym_3776 i - aux_sym_4521 i ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 1 := Submodule.sub_mem _ (mem_of_finset_lem_111 hi) (mem_of_finset_lem_81 i)
      refine aux_lem_27826 ?_ (aux_lem_5703 (of_complex_lem_933 h2 _) (of_complex_lem_933 (mem_of_complex_finset_lem_8 l hi) _))
      omega
    · exact aux_lem_27826 (Nat.zero_le _) (by simpa using of_complex_lem_933 (mem_of_finset_lem_81 (J := J) (N := 0) i) (m i))
  have := prod_mem_of_complex_finset_lem_9 Finset.univ _ (fun _ => 3 * D) hfac
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h12 : 4 * (3 * D) = 12 * D := by ring
  rw [h12] at this
  simpa using aux_lem_5703 (mvpoly_complex_mem_lem_2 (A := finsetDef_435 J) (g := auxDef_11325) (F.coeff m)) this

theorem mem_of_complex_finset_lem_10 {l : ℂ} (Λ : AuxNs420 l) {J : Finset (Fin 4)} {N : ℕ} (i : Fin 4) {q : mvpolyComplexDef_19}
    (hq : q ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N) : derivationMvpolyPolyDef Λ i q ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N := by
  simp only [derivationMvpolyPolyDef, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · rw [two_mul, add_mul]
    have := aux_lem_5703 (mem_of_finset_lem_91 (J := J) (N := 0) i) (mvpoly_mem_of_complex_lem_2 (Sum.inr (Fin.castAdd 4 i)) hq)
    rw [zero_add] at this
    exact Submodule.add_mem _ this this
  · have := aux_lem_5703 (poly_aeval_mem_of_mvpoly_lem (N := 0) (Polynomial.derivative (Λ.aux_sym_3081 i)) (mem_of_finset_lem_81 (J := J) (N := 0) i))
      (mvpoly_mem_of_complex_lem_2 (Sum.inr (Fin.natAdd 4 i)) hq)
    rwa [zero_add] at this

theorem mem_of_complex_finset_lem_13 {l : ℂ} (Λ : AuxNs420 l) {J : Finset (Fin 4)} {N : ℕ} (v : Fin 4 → ℂ) {q : mvpolyComplexDef_19}
    (hq : q ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N) : derivationComplexSumDef Λ v q ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N := by
  have key : ∀ t : Finset (Fin 4), (∑ i ∈ t, v i • derivationMvpolyPolyDef Λ i) q ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_of_complex_finset_lem_10 Λ j hq)) ih
  exact key Finset.univ

theorem mem_of_complex_finset_lem {l : ℂ} (Λ : AuxNs420 l) {J : Finset (Fin 4)} {N : ℕ} (κ : Fin 2 → ℕ) {q : mvpolyComplexDef_19}
    (hq : q ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N) : auxDef_1800 Λ κ q ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N := by
  have it : ∀ (v : Fin 4 → ℂ) (k : ℕ) (r : mvpolyComplexDef_19), r ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N →
      (⇑(derivationComplexSumDef Λ v))^[k] r ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N := by
    intro v k
    induction k with
    | zero => intro r hr; simpa using hr
    | succ k ih =>
      intro r hr
      rw [Function.iterate_succ_apply']
      exact mem_of_complex_finset_lem_13 Λ v (ih r hr)
  exact it _ _ _ (it _ _ _ hq)

theorem eq_of_complex_lem_85 (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inl k)) = X k := by
  simp [spec]

theorem eq_of_complex_lem_691 (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inr k)) = C (a k) := by
  simp [spec]

theorem mem_of_complex_finset_lem_11 {J : Finset (Fin 4)} {N : ℕ} (a : Fin 8 → ℂ) {q : mvpolyComplexDef_19}
    (hq : q ∈ AuxStruct114 (finsetDef_435 J) auxDef_11325 N) : spec a q ∈ AuxStruct114 (aux_sym_10930 J) (fun _ => 1) N := by
  classical
  refine aux_lem_30019 (spec a).toLinearMap (fun s c hA hw => ?_) hq
  show spec a (monomial s c) ∈ _
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hfac : ∀ x ∈ s.support, spec a (X x ^ s x) ∈ AuxStruct114 (aux_sym_10930 J) (fun _ => 1) (s x * auxDef_11325 x) := by
    intro x _
    rw [map_pow]
    rcases x with k | k
    · rw [eq_of_complex_lem_85]
      by_cases hk : k ∈ aux_sym_10930 J
      · have := of_complex_lem_933 (mvpoly_complex_mem_lem_7 (A := aux_sym_10930 J) (g := fun _ => 1) hk) (s (Sum.inl k))
        simpa only [auxDef_11325, Sum.elim_inl] using this
      · have h0 : s (Sum.inl k) = 0 := hA _ (fun h => hk (h k rfl))
        rw [h0, pow_zero, zero_mul]
        simpa using mvpoly_complex_mem_lem_2 (A := aux_sym_10930 J) (g := fun _ => 1) (1 : ℂ)
    · rw [eq_of_complex_lem_691]
      have := of_complex_lem_933 (mvpoly_complex_mem_lem_2 (A := aux_sym_10930 J) (g := fun _ => 1) (a k)) (s (Sum.inr k))
      simpa only [auxDef_11325, Sum.elim_inr, mul_zero] using this
  have := prod_mem_of_complex_finset_lem_9 s.support _ _ hfac
  have hw' : ∑ x ∈ s.support, s x * auxDef_11325 x = Finsupp.weight auxDef_11325 s := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hw'] at this
  have hC : spec a (C c) = C c := by rw [spec, aeval_C, algebraMap_eq]
  rw [hC]
  have h2 := aux_lem_5703 (mvpoly_complex_mem_lem_2 (A := aux_sym_10930 J) (g := fun _ => 1) c) this
  rw [zero_add] at h2
  exact aux_lem_27826 hw h2

theorem mvpoly_complex_le_of_finset_lem {J : Finset (Fin 4)} {N : ℕ} {b : aux_sym_7951} (hb : b ∈ AuxStruct114 (aux_sym_10930 J) (fun _ => 1) N) :
    b ∈ MvPolynomial.supported ℂ (aux_sym_10930 J) ∧ b.totalDegree ≤ N := by
  rw [aux_iff_lem_517] at hb
  constructor
  · rw [mem_supported]
    intro k hk
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hk
    obtain ⟨d, hd, aux_sym_5302⟩ := hk
    by_contra hn
    exact (Finsupp.mem_support_iff.mp aux_sym_5302) ((hb d hd).1 k hn)
  · rw [totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have := (hb d hd).2
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this

end

end aux_sym_8266.aux_sym_6392.AuxNs6063

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.Z aux_sym_8266.aux_sym_6392.AuxNs6063

theorem aux_lem_12092 : Z.mvpolyIdealComplexDef_16 := by
  intro l Λ F D n p J Γ p1 hF b hb
  obtain ⟨κ, z, _, _, rfl⟩ := hb
  exact mvpoly_complex_le_of_finset_lem (mem_of_complex_finset_lem_11 _ (mem_of_complex_finset_lem Λ κ (mem_of_mvpoly_complex_lem_3 l J D F hF)))

end aux_sym_8266.aux_sym_6392

