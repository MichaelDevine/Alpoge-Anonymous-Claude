module
public import Proofs.WittVector.WittMvpolyMatrix23

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391.AuxNs6422
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.aux_sym_10678.AuxNs5246 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def finsuppDef_44 (p m : ℕ) {κ : Type} (a : aux_sym_87 fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 fun _ : κ => m + 1 => aux_sym_8158 p m v.1.2) a

def aux_sym_7595 (p m : ℕ) {μ ν : Type} (a : aux_sym_87 fun _ : μ ⊕ ν => m + 1) : ℕ :=
  Finsupp.weight
    (fun v : aux_sym_384 fun _ : μ ⊕ ν => m + 1 => Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1) a

def idealDef_72 (p m : ℕ) (μ ν Ω : Type) [Field Ω] (t d : ℕ) :
    Ideal (AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1) where
  carrier := {P | ∀ a ∈ P.support, d ≤ aux_sym_7595 p m a ∨ t ≤ finsuppDef_44 p m a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    rcases hP a' ha' with h | h
    · left
      exact h.trans (by unfold aux_sym_7595; rw [map_add]; exact Nat.le_add_left _ _)
    · right
      exact h.trans (by unfold finsuppDef_44; rw [map_add]; exact Nat.le_add_left _ _)

def idealDef_106 (p m : ℕ) (κ S : Type) [CommRing S] (t : ℕ) : Ideal (AuxStruct4 S fun _ : κ => m + 1) where
  carrier := {P | AuxNs4698 p m t P}
  zero_mem' := by simp [AuxNs4698]
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by rw [map_add]; exact Nat.le_add_left _ _)

def auxDef_11961 {μ ν : Type} (v : aux_sym_384 fun _ : μ => m + 1) : aux_sym_384 fun _ : μ ⊕ ν => m + 1 :=
  ⟨(.inl v.1.1, v.1.2), v.2⟩

def polyAlgHomAevalDef_17 (p m : ℕ) (μ ν Ω : Type) [Field Ω] :
    (AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1) →ₐ[Ω] Polynomial (AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1) :=
  aeval fun v =>
    Polynomial.X ^ Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1 * Polynomial.C (X v)

def wittMvpolyAlgHomDef_2 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p Ω) :=
  Sum.elim 0 fun i => (ρ i).map (WittVector.map (algebraMap K Ω))


omit [Fact p.Prime] in
theorem aux_iff_lem_1038 {μ ν Ω : Type} [Field Ω] {t d : ℕ}
    {P : AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1} :
    P ∈ idealDef_72 p m μ ν Ω t d ↔ ∀ a ∈ P.support, d ≤ aux_sym_7595 p m a ∨ t ≤ finsuppDef_44 p m a :=
  Iff.rfl

omit [Fact p.Prime] in
theorem aux_mem_lem_1880 {μ ν Ω : Type} [Field Ω] {t d e : ℕ} {P P' : AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1}
    (hP : P ∈ idealDef_72 p m μ ν Ω t d) (hP' : P' ∈ idealDef_72 p m μ ν Ω t e) :
    P * P' ∈ idealDef_72 p m μ ν Ω t (d + e) := by
  classical
  rw [aux_iff_lem_1038] at hP hP' ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
  have hr : aux_sym_7595 p m (b + c) = aux_sym_7595 p m b + aux_sym_7595 p m c := by
    simp only [aux_sym_7595, map_add]
  have hl : finsuppDef_44 p m (b + c) = finsuppDef_44 p m b + finsuppDef_44 p m c := by
    simp only [finsuppDef_44, map_add]
  rcases hP b hb with h1 | h1 <;> rcases hP' c hc with h2 | h2 <;>
    first | (left; omega) | (right; omega)

omit [Fact p.Prime] in
theorem aux_mem_lem_1778 {μ ν Ω : Type} [Field Ω] {t : ℕ} (P : AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1) :
    P ∈ idealDef_72 p m μ ν Ω t 0 :=
  aux_iff_lem_1038.mpr fun _ _ => Or.inl (Nat.zero_le _)

omit [Fact p.Prime] in
theorem aux_le_lem_8030 {μ ν Ω : Type} [Field Ω] {t d d' : ℕ} (h : d' ≤ d) :
    idealDef_72 p m μ ν Ω t d ≤ idealDef_72 p m μ ν Ω t d' := by
  intro P hP
  rw [aux_iff_lem_1038] at hP ⊢
  intro a ha
  rcases hP a ha with h1 | h1
  · exact Or.inl (h.trans h1)
  · exact Or.inr h1

omit [Fact p.Prime] in
theorem sum_eq_lem_757 {μ ν : Type} [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (a : aux_sym_87 fun _ : μ ⊕ ν => m + 1) : aux_sym_7595 p m a = ∑ k, aux_sym_8248 p a (.inr k) := by
  simp only [aux_sym_7595, aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases v with ⟨⟨l | k, j⟩, hj⟩
  · simp
  · simp

omit [Fact p.Prime] in
theorem aux_mem_lem_414 {μ ν Ω : Type} [Field Ω] {t d : ℕ} {P : AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1}
    (h : P ∈ idealDef_72 p m μ ν Ω t d) (e : ℕ) : P ^ e ∈ idealDef_72 p m μ ν Ω t (e * d) := by
  induction e with
  | zero => simpa using aux_mem_lem_1778 (p := p) (t := t) (1 : AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact aux_mem_lem_1880 ih h

omit [Fact p.Prime] in
theorem sum_prod_mem_lem_2 {μ ν ν' Ω : Type} [Field Ω] {t : ℕ}
    (g : (aux_sym_384 fun _ : ν' => m + 1) → AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ idealDef_72 p m μ ν Ω t (p ^ u.1.2)) (a : aux_sym_87 fun _ : ν' => m + 1) :
    a.prod (fun u e => g u ^ e) ∈ idealDef_72 p m μ ν Ω t (a.sum fun u e => e * p ^ u.1.2) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1778 (p := p) (t := t) (1 : AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1)
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact aux_mem_lem_1880 (aux_mem_lem_414 (hg u) _) ih

theorem aeval_mem_lem_22 {K μ ν ν' Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t θ : ℕ}
    (g : (aux_sym_384 fun _ : ν' => m + 1) → AuxStruct4 Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ idealDef_72 p m μ ν Ω t (p ^ u.1.2))
    {P : AuxStruct4 K fun _ : ν' => m + 1} (hP : P ∈ submoduleDef_52 p (fun _ : ν' => m + 1) K 1 θ) :
    aeval g P ∈ idealDef_72 p m μ ν Ω t (θ * p ^ m) := by
  classical
  unfold submoduleDef_52 at hP
  rw [mem_restrictSupport_iff] at hP
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (aux_le_lem_8030 ?_ (sum_prod_mem_lem_2 g hg a))
  have aux_sym_8921 : (θ : ℝ) ≤ aux_sym_377 p (1 : ν' → ℝ) a := hP (Finset.mem_coe.2 ha)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : aux_sym_377 p (1 : ν' → ℝ) a * (p : ℝ) ^ m = ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, aux_sym_3308, Pi.one_apply, one_mul, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  have h2 : (θ : ℝ) * (p : ℝ) ^ m ≤ ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right aux_sym_8921 (by positivity)
  exact_mod_cast h2


theorem eval_mem_of_mvpoly_ideal_lem {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B) (a h : ι → B)
    (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

theorem coeff_eq_of_witt_lem_4 {S : Type} [CommRing S] (a b : WittVector p S) (j : ℕ)
    (h : ∀ r ≤ j, a.coeff r = 0) : (a + b).coeff j = b.coeff j := by
  have ha : WittVector.truncate (j + 1) a = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h i (Nat.lt_succ_iff.mp i.2)
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (map_add (WittVector.truncate (p := p) (R := S) (j + 1)) a b)
  rw [ha, zero_add, WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  exact this

theorem coeff_eval_eq_of_witt_lem {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : aux_sym_3628 p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

theorem coeff_of_witt_mvpoly_lem {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : aux_sym_3628 p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) f).coeff j) =
      (wittMvpolyRingHomDef p K x f).coeff j := by
  set φ := aux_sym_4249.AuxNs4096.aux_sym_9450.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have aux_sym_5060 : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (AuxStruct4 K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((wittMvpolyRingHomDef p K (aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790 p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (wittMvpolyRingHomDef p K (aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790 p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [aux_sym_5167.aux_sym_10678.AuxNs243.wittMvpolyRingHomDef, coe_eval₂Hom]
  rw [eval₂_comp_left, aux_sym_5060]
  refine coeff_eval_eq_of_witt_lem _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3790,
    WittVector.coeff_mk]
  split
  · rw [hφ, aux_sym_4249.AuxNs4096.aux_sym_9450.ev]
    exact MvPolynomial.aeval_X _ _
  · omega


omit [Fact p.Prime] in
theorem aux_injective_lem_46 {μ ν : Type} : Function.Injective (auxDef_11961 (m := m) (μ := μ) (ν := ν)) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [auxDef_11961, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

omit [Fact p.Prime] in
theorem aux_lem_31468 {μ ν S : Type} [CommRing S] {t : ℕ} {P : AuxStruct4 S fun _ : μ => m + 1}
    (h : AuxNs4698 p m t P) : AuxNs4698 p m t (rename (auxDef_11961 (m := m) (ν := ν)) P) := by
  classical
  intro a ha
  rw [support_rename_of_injective aux_injective_lem_46, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simpa [Finsupp.weight_apply, auxDef_11961] using this

theorem aux_lem_30054 {ι μ ν S : Type} [CommRing S] [Fintype μ] [Fintype ν] (x : aux_sym_3628 p ι S)
    (J : ι → μ → S) (x₀ : aux_sym_3628 p ι (AuxStruct4 S fun _ : μ => m + 1)) (h : AuxNs403 p m x J x₀) :
    AuxNs403 p m x (fun l => Sum.elim (J l) (0 : ν → S))
      fun l => WittVector.map (rename (auxDef_11961 (m := m) (ν := ν))).toRingHom (x₀ l) := by
  intro v
  have aux_sym_6589 := aux_lem_31468 (ν := ν) (h v)
  have hC : WittVector.map (C : S →+* AuxStruct4 S fun _ : μ ⊕ ν => m + 1) (x v.1.1) =
      WittVector.map (rename (auxDef_11961 (m := m) (ν := ν))).toRingHom
        (WittVector.map C (x v.1.1)) := by
    ext n; simp [WittVector.map_coeff]
  rw [hC, ← map_sub, WittVector.map_coeff]
  convert aux_sym_6589 using 1
  rw [map_sub]
  congr 1
  simp only [aux_sym_378, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, C_0,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, Finset.sum_const_zero,
    add_zero, aeval_eq_bind₁, bind₁_X_right, map_sum, map_mul, map_pow, algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (rename_X (R := S) (auxDef_11961 (m := m) (ν := ν))
    (⟨(k, v.1.2), v.2⟩ : aux_sym_384 fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
theorem aux_lem_25961 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (v : aux_sym_384 fun _ : ι => m + 1) :
    aux_sym_378 p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
  unfold aux_sym_378
  exact aeval_X _ _

theorem aux_lem_15371 (h_step_14446 : sumDef_148) {ι κ S : Type} [CommRing S] [CharP S p] [Finite ι]
    [Fintype κ] (x : aux_sym_3628 p ι S) (J₀ J₁ : ι → κ → S) (x₁ y : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1))
    (h₁ : AuxNs403 p m x J₀ x₁) (h₂ : AuxNs403 p m 0 J₁ y) : AuxNs403 p m x (J₀ + J₁) (x₁ + y) := by
  classical
  have := Fintype.ofFinite ι
  have hz : AuxNs403 p m (Sum.elim x 0) (Sum.elim J₀ J₁) (Sum.elim x₁ y) := by
    rintro ⟨⟨l | l, j⟩, hj⟩
    · have := h₁ ⟨(l, j), hj⟩
      erw [aux_lem_25961] at this ⊢
      simpa using this
    · have := h₂ ⟨(l, j), hj⟩
      erw [aux_lem_25961] at this ⊢
      simpa using this
  have h := (h_step_14446 p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim J₀ J₁)).2 _ hz ι
    (fun l => X (.inl l) + X (.inr l))
  have e1 : (fun i => eval (Sum.elim x 0)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x := by
    funext i; simp
  have e2 : (fun i k => ∑ l, (eval (Sum.elim x 0) (pderiv l
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S)))).coeff 0 *
        Sum.elim J₀ J₁ l k) = J₀ + J₁ := by
    funext i k
    have hc : ∀ a : ι,
        (if i = a then (1 : WittVector p S) else 0).coeff 0 = if i = a then 1 else 0 :=
      fun a => by split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, Fintype.sum_sum_type, hc]
  have aux_sym_7858 : (fun i => eval₂ (WittVector.map C) (Sum.elim x₁ y)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x₁ + y := by
    funext i; simp
  rw [e1, e2, aux_sym_7858] at h
  exact h

theorem coeff_eq_of_witt_mvpoly_lem_7 {K ι κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype κ]
    (x : aux_sym_3628 p ι Ω) (J : ι → κ → Ω) (x' : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : κ => m + 1)) (h : AuxNs403 p m x J x')
    (f : MvPolynomial ι (WittVector p K)) :
    constantCoeff ((wittMvpolyRingHomDef p K x' f).coeff 0) = (wittMvpolyRingHomDef p K x f).coeff 0 := by
  have h0 : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
    intro l
    have hA := h ⟨(l, 0), Nat.succ_pos m⟩
    have hc : constantCoeff ((x' l - WittVector.map C (x l)).coeff 0 -
        aux_sym_378 p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) = 0 := by
      by_contra aux_sym_8036
      have := hA 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact aux_sym_8036)
      simp at this
    have hs : ∀ a b : WittVector p (AuxStruct4 Ω fun _ : κ => m + 1),
        (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := fun a b => by
      simpa [WittVector.constantCoeff_apply] using map_sub WittVector.constantCoeff a b
    erw [aux_lem_25961] at hc
    rw [hs] at hc
    simp only [WittVector.map_coeff, pow_zero, pow_one, map_sub, constantCoeff_C, map_sum,
      map_mul] at hc
    rw [Finset.sum_eq_zero (fun k _ => by erw [constantCoeff_X]; exact mul_zero _)] at hc
    rw [sub_zero] at hc
    exact sub_eq_zero.mp hc
  have aux_sym_5060 : (WittVector.map (p := p) (constantCoeff : (AuxStruct4 Ω fun _ : κ => m + 1) →+* Ω)).comp
      (WittVector.map (algebraMap K (AuxStruct4 Ω fun _ : κ => m + 1))) =
        WittVector.map (p := p) (algebraMap K Ω) := by
    ext a n
    simp [WittVector.map_coeff]
  calc constantCoeff ((wittMvpolyRingHomDef p K x' f).coeff 0)
      = (WittVector.map (p := p) (constantCoeff : (AuxStruct4 Ω fun _ : κ => m + 1) →+* Ω)
          (wittMvpolyRingHomDef p K x' f)).coeff 0 := by
        rw [WittVector.map_coeff]
    _ = (eval₂ (WittVector.map (algebraMap K Ω))
          (fun l => WittVector.map constantCoeff (x' l)) f).coeff 0 := by
        simp only [wittMvpolyRingHomDef, coe_eval₂Hom]
        rw [eval₂_comp_left, aux_sym_5060]
        rfl
    _ = (wittMvpolyRingHomDef p K x f).coeff 0 := by
        simp only [wittMvpolyRingHomDef, coe_eval₂Hom]
        refine coeff_eval_eq_of_witt_lem _ _ _ _ 0 fun l r hr => ?_
        obtain rfl := Nat.le_zero.mp hr
        rw [WittVector.map_coeff, h0]

end aux_sym_5167.V.AuxNs391.AuxNs6422
