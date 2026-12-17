import Proofs.WittVector.WittMvpolySubmoduleMem23
import Proofs.WittVector.WittMvpolyRingHom30
import Proofs.NumberField.NumberFieldPlaceMvpolyEq36
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4
import Proofs.Prime.PrimeMod15
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomEq4

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_8528 (auxDef_4972 wittMvpolyRingHomDef aux_decl_258 coeffDef_10 coeffDef_44)

section AuxNs6835

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private def aux_sym_1010 {ι : Type} (hn : 0 < n) (l : ι) : aux_sym_384 fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
private theorem coeff_lem_32 {ι : Type} (hn : 0 < n) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => n) K l).coeff 0 = X (aux_sym_1010 hn l) := by
  simp [aux_sym_3790, hn, aux_sym_1010]

omit [Fact p.Prime] in
private theorem coeff_eq_lem_25 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : aux_sym_3628 p ι S) (l : ι) : ev K _ x ((aux_sym_3790 p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [coeff_lem_32 hn]
  exact aux_lem_23598 (K := K) x _

theorem aux_eq_lem_2330 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : aux_sym_3628 p ι S) (l : ι) : ev K _ x (auxDef_7583 p K n l) = wittRingHomDef_4 p n S (x l) := by
  rw [auxDef_7583, map_pow, coeff_eq_lem_25 hn, coeff_eq_of_witt_lem_25]

theorem aux_mem_lem_555 {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    auxDef_7583 p K n l ∈ submoduleDef_45 p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [auxDef_7583, coeff_lem_32 hn, X_pow_eq_monomial]
  refine aux_sym_6919.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [aux_sym_3308, aux_sym_1010, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem aux_mem_lem_1088 {ι : Type} (hn : 0 < n) (l : ι) :
    auxDef_7583 p K n l ∈ submoduleDef_45 p (fun _ : ι => n) K 1 1 :=
  aux_mem_lem_555 hn 1 l

theorem aux_mem_lem_2085 {ι : Type} {ω : ι → ℝ} {A : auxDef_4972 K n ι} {c t₀ : ℝ}
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ submoduleDef_85 p _ K 1 c) : A ∈ submoduleDef_45 p _ K ω (t₀ * c) := by
  refine AuxNs2845.aux_mem_lem_966 (ω' := fun _ => t₀) hω le_rfl
    (aux_sym_6919.2 fun a ha => le_of_eq ?_)
  rw [← aux_iff_lem_956.1 h a ha]
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem coeff_of_witt_mvpoly_lem_2 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (e : α → ι) (x : aux_sym_3628 p ι S) (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (wittMvpolyRingHomDef p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (wittMvpolyRingHomDef p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [wittMvpolyRingHomDef, WittVector.map_coeff]
    · simp [wittMvpolyRingHomDef, coeff_eq_lem_25 hn]
  exact DFunLike.congr_fun h F

theorem witt_alg_hom_of_mvpoly_lem_5 {γ α S : Type} [CommRing S] [Algebra K S]
    (c : γ → WittVector p K) (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    wittMvpolyRingHomDef p K x (specialize c F) =
      aux_sym_416 (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (wittMvpolyRingHomDef p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      aux_sym_416 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [wittMvpolyRingHomDef, aux_sym_416]
  exact DFunLike.congr_fun h F

theorem of_mvpoly_lem_300 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : aux_sym_3628 p ι S) (h : MvPolynomial ι K) :
    ev K _ x (aux_sym_2528 p (fun _ : ι => n) K h) = aeval (fun l => wittRingHomDef_4 p n S (x l)) h := by
  have : (ev K _ x).comp (aux_sym_2528 p (fun _ : ι => n) K) = aeval fun l => wittRingHomDef_4 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, aux_sym_2528, aeval_X, aeval_X]
    exact aux_eq_lem_2330 hn x l
  exact DFunLike.congr_fun this h

theorem coeff_mem_of_witt_mvpoly_lem_5 [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      submoduleDef_45 p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((wittRingHomDef_4 p n (auxDef_4972 K n α)).comp
          (WittVector.map (algebraMap K (auxDef_4972 K n α))))
        (fun a => auxDef_7583 p K n a) F := by
    rw [← coeff_eq_of_witt_lem_25, wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((wittRingHomDef_4 p n (auxDef_4972 K n α)).comp
      (WittVector.map (algebraMap K (auxDef_4972 K n α)))) (F.coeff a) =
        C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [coeff_eq_of_witt_lem_25, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (aux_sym_3449
    (aux_sym_4781.aux_sym_9450.prod_mem_lem_31 _ _ (fun l => (a l : ℝ) * 1)
      fun l _ => aux_mem_lem_1507 (aux_mem_lem_1088 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

end AuxNs6835

section Homogenize

variable {K : Type} [Field K] {σ : Type}

def aux_sym_45 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

private theorem le_of_mvpoly_lem_28 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ} (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem aux_sym_301 {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) : (aux_sym_45 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := le_of_mvpoly_lem_28 he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_eq_lem_106 {S : Type} [CommRing S] [Algebra K S] {e : ℕ}
    {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S)
    (hx : ∀ l, x (some l) = x none * t l) : aeval x (aux_sym_45 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [aux_sym_45, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := le_of_mvpoly_lem_28 he ha
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
    Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem ne_zero_of_mvpoly_lem_31 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    (h0 : h ≠ 0) : aux_sym_45 e h ≠ 0 := by
  intro H
  have := aeval_eq_lem_106 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
    (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm

end Homogenize

section System

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem of_witt_mvpoly_lem_8 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : auxDef_4972 K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : aux_sym_3628 p (α ⊕ β) S),
      (wittMvpolyRingHomDef p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyRingHomDef p K (x ∘ Sum.inl) den * x (.inr l) =
        wittMvpolyRingHomDef p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    coeffDef_44 p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have aux_sym_5060 : ∀ F, wittMvpolyRingHomDef p K (aux_sym_3628.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (wittMvpolyRingHomDef p K (x ∘ Sum.inl) F) := by
    intro F
    have : wittMvpolyRingHomDef p K (aux_sym_3628.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (wittMvpolyRingHomDef p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [wittMvpolyRingHomDef, WittVector.map_coeff]
      · simp [wittMvpolyRingHomDef, aux_sym_3628.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (aux_sym_3628.map (j : S →+* AlgebraicClosure S) x)
    (by rw [aux_sym_5060, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [aux_sym_5060, aux_sym_5060, ← hrel l, map_mul]; rfl)
  rw [← aux_eq_lem_16167] at key
  exact hj (by rw [key, map_zero])

theorem aux_eq_lem_7217 {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeff_ne_zero_of_witt_lem {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem aux_injective_lem_175 {σ ν φ : Type} :
    Function.Injective (aux_sym_758.aux_sym_167 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [aux_sym_758.aux_sym_167]

def aux_sym_7033 {ι ζ φ : Type} (s : Bool) (f : φ) :
    Option ζ → aux_sym_758 ι φ ⊕ optionDef_102 ζ φ
  | none => .inl (aux_sym_758.aux_decl_360 f s)
  | some i => .inr (some (f, s, i))

theorem aux_injective_lem_285 {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (aux_sym_7033 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [aux_sym_7033]

variable (p K n) {ι ζ φ : Type} [Fintype φ]

def sumDef_153 (j : Fin 4) (s : Bool) (R' : φ → auxDef_4972 K n (Option ζ)) :
    auxDef_4972 K n (aux_sym_758 ι φ ⊕ optionDef_102 ζ φ) :=
  ∑ f, auxDef_7583 p K n (.inl (.inr (.inl (f, j)))) * aux_decl_258 p K n (aux_sym_7033 s f) (R' f)

def optionDef_148 (R' : φ → auxDef_4972 K n (Option ζ)) :
    auxDef_4972 K n (aux_sym_758 ι φ ⊕ optionDef_102 ζ φ) :=
  auxDef_7583 p K n (.inl (.inr (.inr 1))) * sumDef_153 p K n 2 true R'

def optionDef_149 (R' : φ → auxDef_4972 K n (Option ζ)) :
    auxDef_4972 K n (aux_sym_758 ι φ ⊕ optionDef_102 ζ φ) :=
  sumDef_153 p K n 3 false R' + auxDef_7583 p K n (.inr none) * sumDef_153 p K n 2 true R'

def auxDef_1304 {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ aux_sym_758 (σ ⊕ ν) φ) ℤ) (A' : auxDef_4972 K n (Option σ)) :
    auxDef_4972 K n (aux_sym_758 (σ ⊕ ν) φ) :=
  (wittMvpolyRingHomDef p K (fun a => aux_sym_3790 p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    aux_decl_258 p K n aux_sym_758.aux_sym_167 A'

end System

theorem witt_mvpoly_ne_zero_of_poly_lem {γ σ ν ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ aux_sym_758 (σ ⊕ ν) φ) ℤ)
    (num : optionDef_102 ζ φ → MvPolynomial (Option γ ⊕ aux_sym_758 (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : AuxNs5676 𝒜 (n * k) e den cof num) :
    ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (aux_sym_1256.aux_sym_7932 p))
      (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)), (∀ g, c' (some g) = c' none * c g) →
      ∀ (m : ℕ) (Q A : Fin m → auxDef_4972 (aux_sym_1256.aux_sym_7932 p) n σ)
        (R : Fin m → φ → auxDef_4972 (aux_sym_1256.aux_sym_7932 p) n ζ) (h : MvPolynomial σ (aux_sym_1256.aux_sym_7932 p)),
        h ≠ 0 → h.totalDegree ≤ e → aux_sym_2528 p _ _ h = ∑ i, A i * Q i →
      (∀ i, A i ∈ submoduleDef_45 p _ _ 1 k ∧
        ∀ f, R i f ∈ submoduleDef_45 p _ _ 1 k ∧ 𝒜.auxDef_3387 p n c f (Q i) (R i f)) →
      ∀ (τ : aux_sym_758 (σ ⊕ ν) φ ⊕ optionDef_102 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (aux_sym_758.aux_decl_360 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
          ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ k', auxDef_2253 p _ n (specialize c' den) (fun l => specialize c' (num l))
        aux_sym_758.aux_sym_167 (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e
        k'' := by
  classical
  obtain ⟨h_step_25116, h_step_35305, -⟩ := number_field_mvpoly_le_lem_7 (Option γ) (aux_sym_758 (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + h_step_25116, fun p _ c' c hc m Q A R h h0 he h_step_36098 h_step_10155 τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, aux_sym_3375, h_step_45022⟩ := aux_lem_17406 p (aux_sym_1256.aux_sym_7932 p) n
  choose R' hR' using fun i f => h_step_45022 k (R i f) hn ((h_step_10155 i).2 f).1
  choose A' hA' using fun i => h_step_45022 k (A i) hn (h_step_10155 i).1
  have hk : ((n * k + 2 + h_step_25116 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have aux_sym_6804 : (0 : ℝ) ≤ h_step_25116 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_2555 : ∀ i f b, aux_decl_258 p _ n (aux_sym_7033 (ι := σ ⊕ ν) b f) (R' i f) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (aux_sym_3375 _ (aux_injective_lem_285 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact AuxNs2845.aux_mem_lem_382 (hR' i f).1)
  have h_step_39682 : ∀ i j b, sumDef_153 p (aux_sym_1256.aux_sym_7932 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_2555 i f b)
  have h_step_8181 : ∀ i f, aux_decl_258 p _ n (aux_sym_7033 (ι := σ ⊕ ν) true f) (R' i f) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (aux_sym_3375 _ (aux_injective_lem_285 true f)).1 τ _ _ (aux_mem_lem_2085 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_1256.aux_sym_7932 p) S]
      (x : aux_sym_3628 p (aux_sym_758 (σ ⊕ ν) φ ⊕ optionDef_102 ζ φ) S),
      (wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (aux_sym_1256.aux_sym_7932 p) _ x (optionDef_148 p _ n (R' i) -
        auxDef_7583 p _ n (.inl (.inr (.inr 0))) * optionDef_149 p _ n (R' i)) = 0) ∧
      ev (aux_sym_1256.aux_sym_7932 p) _ x (coeffDef_10 p _ n (β := optionDef_102 ζ φ) (specialize c' den) *
          aux_sym_2528 p _ _ (rename (fun s => Sum.inl (aux_sym_758.aux_sym_167 s)) (aux_sym_45 e h)) -
        ∑ i, aux_decl_258 p _ n Sum.inl (auxDef_1304 p _ n c' cof (A' i)) * optionDef_148 p _ n (R' i)) =
        0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
    simp only [witt_alg_hom_of_mvpoly_lem_5] at h0 hrel
    set cS : Option γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c' g)
    set cc : γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) S) (c g)
    have hden : IsUnit (aux_sym_416 cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨h_step_2604, h_step_7920⟩ := hN.exists_left_inv
    have h_step_53345 : h_step_2604 * x (.inl (.inl none)) = 1 := h_step_7920
    set t : σ ⊕ ν → WittVector p S := fun l => h_step_2604 * x (.inl (.inl (some l)))
    have h_step_35289 : ∀ g, cS (some g) = cS none * cc g := fun g => by
      simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_step_53345
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -aux_sym_416 cc t (𝒜.W.coeff 0) with h_step_22945
    have hΘ : mvpolyPolyEvalDef_8 cc t Θ 𝒜.W = 0 := by
      rw [mvpolyPolyEvalDef_8, 𝒜.monic.eq_X_add_C hW]
      simp [h_step_22945]
    obtain ⟨hunit, aux_sym_8526, h_step_17762⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_step_35289 ht hΘ
    obtain ⟨-, -, hD, hB, h_step_13830, -, -⟩ := hunit.1 hden
    obtain ⟨hz, aux_sym_4735⟩ := (h_step_17762 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz aux_sym_4735 aux_sym_8526 h_step_13830
    obtain ⟨h_step_20719, h_step_12262⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) =
        wittRingHomDef_4 p n S (h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) *
          ev (aux_sym_1256.aux_sym_7932 p) _
              (fun j => h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((h_step_10155 i).2 f).2 S t Θ _ _ (coeff_ne_zero_of_witt_lem hD) hΘ
        (fun j => aux_eq_lem_7217 h_step_12262 _) (aux_eq_lem_7217 h_step_12262 _)
    have h_step_22276 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (aux_sym_758.aux_decl_360 f b)) * (h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.z f j)) :=
            fun f b j => by
      linear_combination h_step_20719 * hz f b j - x (.inr (some (f, b, j))) * h_step_12262
    have h_step_37551 : ∀ i f b, ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_decl_258 p _ n (aux_sym_7033 b f) (R' i f)) =
        wittRingHomDef_4 p n S (x (.inl (aux_sym_758.aux_decl_360 f b))) ^ (n * k) *
          ev (aux_sym_1256.aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.z f j)) (R i f) :=
      fun i f b => by
      rw [(aux_sym_3375 _ (aux_injective_lem_285 b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ aux_sym_7033 b f) _ (coeff_ne_zero_of_witt_lem (h_step_13830 f b))
        (fun j => h_step_22276 f b j)
    have hd : wittRingHomDef_4 p n S h_step_20719 * wittRingHomDef_4 p n S (aux_sym_416 cc t 𝒜.D) = 1 := by
      rw [← map_mul, h_step_12262, map_one]
    have aux_sym_5369 : ∀ i f b, ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_decl_258 p _ n (aux_sym_7033 b f) (R' i f)) *
        wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) =
          wittRingHomDef_4 p n S (x (.inl (aux_sym_758.aux_decl_360 f b))) ^ (n * k) *
          wittRingHomDef_4 p n S (aux_sym_416 cc t 𝒜.D) * ev (aux_sym_1256.aux_sym_7932 p) _
              (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
      rw [h_step_37551, hQ i f, map_mul]
      linear_combination -(wittRingHomDef_4 p n S (x (.inl (aux_sym_758.aux_decl_360 f b))) ^ (n * k) *
        wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_decl_258 p _ n (aux_sym_7033 b f) (R' i f))) *
          ∏ f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) =
        wittRingHomDef_4 p n S (auxDef_8776 (n * k) (x ∘ Sum.inl) (aux_sym_416 cc t 𝒜.D)
          (fun f => mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) j b) *
          ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [auxDef_8776, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
        Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f'))) * aux_sym_5369 i f b
    have aux_sym_8200 : ∏ f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittRingHomDef_4 p n S)).ne_zero
    have h_step_8508 := congrArg (wittRingHomDef_4 p n S) aux_sym_4735
    have h_step_16967 := congrArg (wittRingHomDef_4 p n S) aux_sym_8526
    simp only [map_mul, map_add, map_pow, map_prod] at h_step_8508 h_step_16967
    have h_step_28025 : ∀ i (j : Fin 4) b,
        ev (aux_sym_1256.aux_sym_7932 p) _ x (sumDef_153 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_decl_258 p _ n (aux_sym_7033 b f) (R' i f)) :=
              fun i j b => by
      simp only [sumDef_153, map_sum, map_mul, aux_eq_lem_2330 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, optionDef_148, optionDef_149, map_mul, map_add, map_mul, h_step_28025, h_step_28025,
        aux_eq_lem_2330 hn, aux_eq_lem_2330 hn, aux_eq_lem_2330 hn]
      refine (mul_left_inj' aux_sym_8200).1 ?_
      rw [zero_mul]
      linear_combination wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        wittRingHomDef_4 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        wittRingHomDef_4 p n S (x (.inl (.inr (.inr 0)))) * wittRingHomDef_4 p n S (x (.inr none)) * hL i 2 true +
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) * h_step_8508
    ·
      have h_step_40096 : ev (aux_sym_1256.aux_sym_7932 p) _ x
          (coeffDef_10 p _ n (β := optionDef_102 ζ φ) (specialize c' den)) =
          wittRingHomDef_4 p n S (aux_sym_416 cS (x ∘ Sum.inl) den) := by
        rw [coeffDef_10, map_pow, coeff_of_witt_mvpoly_lem_2 hn Sum.inl,
            witt_alg_hom_of_mvpoly_lem_5]
        rfl
      have h_step_29025 := of_mvpoly_lem_300 (K := aux_sym_1256.aux_sym_7932 p) hn (fun l => t (.inl l)) h
      have h_step_15420 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : aux_sym_758 (σ ⊕ ν) φ ⊕ optionDef_102 ζ φ => n) x
          (aux_sym_2528 p _ _ (rename (fun s => Sum.inl (aux_sym_758.aux_sym_167 s)) (aux_sym_45 e h))) =
          wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ e *
            ∑ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) *
              ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [of_mvpoly_lem_300 hn, aeval_rename, aeval_eq_lem_106 he _ (fun l => wittRingHomDef_4 p n S (t (.inl l)))
          (fun l => by
            change wittRingHomDef_4 p n S (x (.inl (.inl (some (.inl l))))) =
              wittRingHomDef_4 p n S (x (.inl (.inl none))) * wittRingHomDef_4 p n S (t (.inl l))
            rw [ht', map_mul])]
        rw [← h_step_29025, h_step_36098, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (aux_sym_1256.aux_sym_7932 p) _ x
          (aux_decl_258 p _ n Sum.inl (auxDef_1304 p _ n c' cof (A' i))) =
          wittRingHomDef_4 p n S (aux_sym_416 cS (x ∘ Sum.inl) cof) *
            (wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(aux_sym_3375 _ Sum.inl_injective).2.2.1, auxDef_1304, map_mul, map_pow,
          coeff_of_witt_mvpoly_lem_2 hn (fun a => a), (aux_sym_3375 _ aux_injective_lem_175).2.2.1,
          witt_alg_hom_of_mvpoly_lem_5, (hA' i).2.2 S ((x ∘ Sum.inl) ∘ aux_sym_758.aux_sym_167)
            (fun l => t (.inl l)) (coeff_ne_zero_of_witt_lem hN) (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, h_step_40096, h_step_15420, map_sum]
      simp only [map_mul, hAv, optionDef_148, aux_eq_lem_2330 hn, h_step_28025]
      refine (mul_left_inj' aux_sym_8200).1 ?_
      rw [zero_mul]
      have hs : (∑ i, wittRingHomDef_4 p n S (aux_sym_416 cS (x ∘ Sum.inl) cof) *
            (wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i)) *
            (wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_decl_258 p _ n (aux_sym_7033 true f) (R' i f)))) *
            ∏ f, wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) =
          wittRingHomDef_4 p n S (aux_sym_416 cS (x ∘ Sum.inl) cof) * wittRingHomDef_4 p n S (x (.inl (.inl none))) ^
            (n * k) * wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) *
            wittRingHomDef_4 p n S (auxDef_8776 (n * k) (x ∘ Sum.inl) (aux_sym_416 cc t 𝒜.D)
              (fun f => mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) *
              ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (wittRingHomDef_4 p n S (aux_sym_416 cS (x ∘ Sum.inl) cof) *
          wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) *
          wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) *
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t (.inl l)) (Q i)) * h_step_16967 - hs
  refine ⟨m, fun i => optionDef_148 p _ n (R' i), fun i => optionDef_149 p _ n (R' i),
    fun i => auxDef_1304 p _ n c' cof (A' i), aux_sym_45 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    ne_zero_of_mvpoly_lem_31 he h0, aux_sym_301 he,
    of_witt_mvpoly_lem_8 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine aux_sym_3449 (aux_sym_3570 (aux_mem_lem_555 hn τ _) (Submodule.sum_mem _ fun f _ =>
      aux_sym_3570 (aux_sym_3449 (aux_mem_lem_555 hn τ _) (hτ f).2.1) (h_step_8181 i f))) (le_of_eq ?_)
    ring
  · exact aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_39682 i 2 true)) (by linarith)
  · exact add_mem (aux_sym_3449 (h_step_39682 i 3 false) (by linarith))
      (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_39682 i 2 true)) (by linarith))
  · refine aux_sym_3449 (aux_sym_3570 (coeff_mem_of_witt_mvpoly_lem_5 hn _)
      ((aux_sym_3375 _ aux_injective_lem_175).1 1 _ _ (by
        rw [Pi.one_comp]; exact AuxNs2845.aux_mem_lem_382 (hA' i).1))) ?_
    have := h_step_35305 (WittVector p (aux_sym_1256.aux_sym_7932 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ h_step_25116 := by exact_mod_cast this
    linarith
  · exact of_witt_mvpoly_lem_8 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end aux_sym_4781.aux_sym_5681.aux_sym_309
