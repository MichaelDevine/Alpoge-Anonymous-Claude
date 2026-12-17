import Proofs.WittVector.WittMvpolyMatrix61

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

variable {p : ℕ} {m : ℕ}

private lemma aux_lt_lem_776 [Fact p.Prime] {σ : Type} (v : aux_sym_384 fun _ : σ => m + 1) :
    0 < aux_sym_8158 p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)

private lemma aux_lem_2738 {σ S : Type} [CommRing S] {a b : ℕ} {P : AuxStruct4 S fun _ : σ => m + 1}
    (h : AuxNs4698 p m a P) (hb : b ≤ a) : AuxNs4698 p m b P :=
  fun d hd => hb.trans (h d hd)

private lemma aux_lem_11683 {σ S : Type} [CommRing S] {a : ℕ} {P R : AuxStruct4 S fun _ : σ => m + 1}
    (hP : AuxNs4698 p m a P) (hR : AuxNs4698 p m a R) : AuxNs4698 p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]

private lemma sum_mem_of_finset_lem_74 {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → AuxStruct4 S fun _ : σ => m + 1) (h : ∀ i ∈ s, AuxNs4698 p m a (P i)) :
    AuxNs4698 p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact aux_lem_11683 (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma aux_lem_14936 {σ S : Type} [CommRing S] {a b : ℕ} {P R : AuxStruct4 S fun _ : σ => m + 1}
    (hP : AuxNs4698 p m a P) (hR : AuxNs4698 p m b R) : AuxNs4698 p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)

private lemma finsupp_lem_35 {σ S : Type} [CommRing S] (d : aux_sym_87 fun _ : σ => m + 1) (r : S) :
    AuxNs4698 p m (Finsupp.weight (fun v => aux_sym_8158 p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]

private lemma aux_eq_zero_lem_302 {σ S : Type} [CommRing S] {w : ℕ} {P : AuxStruct4 S fun _ : σ => m + 1}
    (h : AuxNs4698 p m (w + 1) P) : aux_decl_365 p m w P = 0 := by
  ext d
  simp only [aux_decl_365, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp

private lemma aux_lem_22638 [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : AuxStruct4 S fun _ : σ => m + 1} (h : constantCoeff P = 0) : AuxNs4698 p m 1 P := by
  classical
  intro d hd
  have aux_sym_6653 : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.ne_iff.1 aux_sym_6653
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 aux_sym_6589
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • aux_sym_8158 p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero aux_sym_6589 (aux_lt_lem_776 v).ne')

private lemma aux_eq_zero_lem_297 {σ S : Type} [CommRing S] {P : AuxStruct4 S fun _ : σ => m + 1}
    (h : AuxNs4698 p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this

private lemma aux_lem_31468 {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (aux_sym_384 fun _ : σ => m + 1) → aux_sym_384 fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : AuxStruct4 S fun _ : σ => m + 1} (h : AuxNs4698 p m a P) : AuxNs4698 p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine sum_mem_of_finset_lem_74 _ _ fun d hd => ?_
  rw [rename_monomial]
  refine aux_lem_2738 (finsupp_lem_35 _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]

private lemma aux_lem_25961 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : aux_sym_384 fun _ : ι => m + 1) :
    aux_sym_378 p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : aux_sym_384 fun _ : κ => m + 1) :=
  aeval_X _ _

private lemma aux_lem_24556 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    aux_sym_378 p m J (C a : AuxStruct4 S fun _ : ι => m + 1) = C a := by
  unfold aux_sym_378
  rw [aeval_C, algebraMap_eq]

private lemma sum_lem_130 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : aux_sym_384 fun _ : ι => m + 1) :
    aux_sym_378 p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : aux_sym_384 fun _ : κ => m + 1)) := by
  rw [map_mul, aux_lem_24556, aux_lem_25961, Finset.mul_sum]
  rfl

private lemma aux_eq_lem_11487 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : AuxStruct4 S fun _ : ι => m + 1) :
    (aux_sym_378 p m A P).map f = aux_sym_378 p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aux_lem_24556, MvPolynomial.map_C, MvPolynomial.map_C, aux_lem_24556]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (aux_lem_25961 A v)).trans ?_).trans
      (congrArg (aux_sym_378 p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [aux_lem_25961, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))

private lemma sum_eq_lem_156 [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : AuxStruct4 S fun _ : ι => m + 1) :
    aux_sym_378 p m B (aux_sym_378 p m A P) = aux_sym_378 p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, aux_lem_25961, aux_lem_25961, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    sum_lem_130 B _ (⟨(k, v.1.2), v.2⟩ : aux_sym_384 fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private def auxDef_14112 {σ τ : Type} (v : aux_sym_384 fun _ : τ => m + 1) : aux_sym_384 fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩

private def aux_sym_3327 {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c

private lemma aux_lem_15371 [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (aux_sym_2217 : sumDef_148) {x : aux_sym_3628 p ι S} {A B : ι → κ → S}
    {y y' : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1)} (hy : AuxNs403 p m x A y) (hy' : AuxNs403 p m 0 B y') :
    AuxNs403 p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : AuxNs403 p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : aux_sym_378 p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : aux_sym_384 fun _ : ι ⊕ ι => m + 1)) =
          aux_sym_378 p m A (X (⟨(l, j), h⟩ : aux_sym_384 fun _ : ι => m + 1)) :=
        (aux_lem_25961 _ _).trans (aux_lem_25961 A ⟨(l, j), h⟩).symm
      change AuxNs4698 _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : aux_sym_378 p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : aux_sym_384 fun _ : ι ⊕ ι => m + 1)) =
          aux_sym_378 p m B (X (⟨(l, j), h⟩ : aux_sym_384 fun _ : ι => m + 1)) :=
        (aux_lem_25961 _ _).trans (aux_lem_25961 B ⟨(l, j), h⟩).symm
      change AuxNs4698 _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (aux_sym_2217 p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp

private lemma of_prime_lem_145 [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (aux_sym_2217 : sumDef_148) (x : aux_sym_3628 p ι S) :
    AuxNs403 p m x (fun _ _ => (0 : S)) (aux_sym_3628.map C x : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (aux_sym_2217 p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [aux_sym_3628.map]

private lemma eq_of_prime_lem_72 [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (aux_sym_2217 : sumDef_148) :
    AuxNs403 p m (0 : aux_sym_3628 p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => aux_sym_3790 p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (aux_sym_2217 p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]

private def algHomDef_240 (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (AuxStruct4 Ω fun _ : κ => m + 1) →ₐ[K] AuxStruct4 Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (auxDef_14112 (σ := ι) (m := m))).restrictScalars K

private lemma aux_lem_30054 [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : aux_sym_3628 p ι Ω} {J : ι → κ → Ω}
    {x' : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : κ => m + 1)}
    (h : AuxNs403 p m x J x') :
    AuxNs403 p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (aux_sym_3628.map ((algHomDef_240 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (AuxStruct4 Ω fun _ : κ => m + 1) →+* AuxStruct4 Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (algHomDef_240 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have h_step_13949 : ∀ w : aux_sym_384 fun _ : κ => m + 1, φ (X w) = X (auxDef_14112 w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (AuxStruct4 Ω fun _ : κ => m + 1) →+* AuxStruct4 Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (AuxStruct4 Ω fun _ : κ => m + 1) →+* AuxStruct4 Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : aux_sym_378 p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (aux_sym_378 p m J (X v)) := by
    refine (aux_lem_25961 _ _).trans (Eq.trans ?_ (congrArg φ (aux_lem_25961 J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : aux_sym_384 fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (h_step_13949 _))).symm
  change AuxNs4698 p m _ ((WittVector.map (φ : (AuxStruct4 Ω fun _ : κ => m + 1) →+* AuxStruct4 Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    aux_sym_378 p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact aux_lem_31468 (auxDef_14112 (σ := ι)) (fun _ => rfl) (h v)

private lemma eq_of_prime_lem_68 [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : aux_sym_3628 p ι Ω} {J : ι → κ → Ω} {x' : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : κ => m + 1)}
    (h : AuxNs403 p m x J x') (g : aux_sym_8528.auxDef_4972 K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (AuxStruct4 Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (AuxStruct4 Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have h_step_41970 : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (aux_eq_lem_16167 φ x' g).trans
    (congrArg (fun e : aux_sym_8528.auxDef_4972 K (m + 1) ι →ₐ[K] Ω => e g) (aux_eq_lem_8218 fun l => ?_))
  have hz : ∀ v : aux_sym_384 fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := aux_eq_zero_lem_297 (aux_lem_2738 (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [aux_lem_25961, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (h_step_41970 _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [aux_sym_3628.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩

private lemma aux_lem_6972 {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : aux_sym_8528.auxDef_4972 K (m + 1) ι) :
    ev K _ (fun l => aux_sym_3790 p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : aux_sym_384 fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : aux_sym_384 fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, aux_lem_23598]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : aux_sym_384 fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : aux_sym_384 fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm

private lemma ring_hom_eq_lem_88 [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : aux_sym_3628 p ι Ω) (g : aux_sym_8528.auxDef_4972 K (m + 1) ι) :
    ev K _ (aux_sym_3628.map (C : Ω →+* AuxStruct4 Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (aux_eq_lem_16167 (IsScalarTower.toAlgHom K Ω (AuxStruct4 Ω fun _ : σ => m + 1)) x g).symm

private lemma aux_lem_10760 [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : aux_sym_3628 p ι Ω) (Q : aux_sym_8528.auxDef_4972 K (m + 1) ι) (I : aux_sym_87 fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : aux_sym_87 fun _ : ι => m + 1,
      ev K _ (aux_sym_3790 p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (aux_lem_6972 (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [aux_decl_174 _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [ring_hom_eq_lem_88, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [aux_eq_lem_4613, MvPolynomial.notMem_support_iff.1 h, map_zero]

private lemma finsupp_lem_7 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : aux_sym_87 fun _ : ι => m + 1) :
    AuxNs4698 p m (Finsupp.weight (fun v => aux_sym_8158 p m v.1.2) I)
      (ev K _ (fun l => aux_sym_3790 p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [aux_lem_6972, MvPolynomial.map_monomial, map_one]
  exact aux_lem_31468 (p := p) (S := Ω)
    (fun v : aux_sym_384 fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : aux_sym_384 fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (finsupp_lem_35 (p := p) I (1 : Ω))

private lemma of_prime_lem_171 [Fact p.Prime] (aux_sym_2217 : sumDef_148) (aux_sym_9611 : primeDef_129) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : aux_sym_8528.auxDef_4972 K (m + 1) ι) (x : aux_sym_3628 p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : AuxNs4698 p m w (shift p m x Q)) (hS : auxDef_8789 p m K x J) :
    aux_sym_378 p m (aux_sym_3327 J) (aux_decl_365 p m w (shift p m x Q)) =
      aux_sym_378 p m (aux_sym_3327 (0 : ι → κ → Ω)) (aux_decl_365 p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', aux_sym_8385, aux_sym_8119⟩ := hS (w + 1)
  let η : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => aux_sym_3790 p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (algHomDef_240 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : ι ⊕ κ => m + 1) :=
    aux_sym_3628.map (φ : (AuxStruct4 Ω fun _ : κ => m + 1) →+* AuxStruct4 Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := eq_of_prime_lem_72 (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) aux_sym_2217
  have h1 : AuxNs403 p m x (aux_sym_3327 J) (xs + η) := by
    have aux_sym_5952 : aux_sym_3327 J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [aux_sym_3327]
    rw [aux_sym_5952]
    exact aux_lem_15371 aux_sym_2217 (aux_lem_30054 K aux_sym_8385) hη
  have h0 : AuxNs403 p m x (aux_sym_3327 0) (aux_sym_3628.map C x + η) := by
    have aux_sym_5952 : aux_sym_3327 (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [aux_sym_3327]
    rw [aux_sym_5952]
    exact aux_lem_15371 aux_sym_2217 (of_prime_lem_145 (κ := ι ⊕ κ) aux_sym_2217 x) hη
  rw [← (aux_sym_9611 p m K Ω ι (ι ⊕ κ) Q x (aux_sym_3327 J) (xs + η) w hA h1).2,
    ← (aux_sym_9611 p m K Ω ι (ι ⊕ κ) Q x (aux_sym_3327 0) (aux_sym_3628.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : AuxStruct4 Ω fun _ : ι ⊕ κ => m + 1,
      aux_decl_365 p m w a - aux_decl_365 p m w b = aux_decl_365 p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine aux_eq_zero_lem_302 ?_
  rw [aux_decl_174 xs η Q (Finset.Subset.refl _), aux_decl_174 (aux_sym_3628.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine sum_mem_of_finset_lem_74 _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := finsupp_lem_7 (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : aux_sym_8528.auxDef_4972 K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) :=
      fun g => (aux_eq_lem_16167 φ x' g).symm
  rw [hxs, ring_hom_eq_lem_88]
  by_cases hI : Finsupp.weight (fun v => aux_sym_8158 p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← aux_lem_10760]
      by_contra aux_sym_8036
      have := hA I (MvPolynomial.mem_support_iff.2 aux_sym_8036)
      omega
    rw [hc, map_zero, sub_zero]
    exact aux_lem_2738 (aux_lem_14936 (aux_lem_31468 (auxDef_14112 (σ := ι)) (fun _ => rfl) (aux_sym_8119 _ hc)) hM)
      (by omega)
  · have h_step_48525 : AuxNs4698 p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine aux_lem_22638 ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, eq_of_prime_lem_68 aux_sym_8385, sub_self]
    exact aux_lem_2738 (aux_lem_14936 h_step_48525 hM) (by omega)

theorem aux_lem_14671 : auxDef_6161 := by
  intro aux_sym_2217 aux_sym_9611 p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := of_prime_lem_171 aux_sym_2217 aux_sym_9611 Q x J w hA hS
  set P := aux_decl_365 p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      aux_sym_378 p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
              (P.map (algebraMap Ω Ω')) =
        aux_sym_378 p m (Sum.elim ν b) ((aux_sym_378 p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [aux_eq_lem_11487, sum_eq_lem_156]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (aux_sym_3327 J l c) * Sum.elim ν b c a := by
    funext l a
    simp [aux_sym_3327, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (aux_sym_3327 (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [aux_sym_3327, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc aux_sym_378 p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = aux_sym_378 p m (Sum.elim ν b) ((aux_sym_378 p m (aux_sym_3327 J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = aux_sym_378 p m (Sum.elim ν b) ((aux_sym_378 p m (aux_sym_3327 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = aux_sym_378 p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]

end aux_sym_4781.aux_sym_9190.AuxNs896
