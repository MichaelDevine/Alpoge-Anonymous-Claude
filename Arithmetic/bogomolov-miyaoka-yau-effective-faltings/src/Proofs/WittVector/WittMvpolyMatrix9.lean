module
public import Proofs.WittVector.WittMvpolyMatrix23

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)

variable {p : ℕ} {m : ℕ}

section AuxNs4698

private lemma aux_lem_26577 {ι S : Type} [CommRing S] (w : ℕ) :
    AuxNs4698 p m w (0 : AuxStruct4 S fun _ : ι => m + 1) := by
  intro a ha; simp at ha

private lemma aux_lem_2738 {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : AuxStruct4 S fun _ : ι => m + 1} (hP : AuxNs4698 p m w P) : AuxNs4698 p m w' P :=
  fun a ha => h.trans (hP a ha)

private lemma aux_lem_11683 {ι S : Type} [CommRing S] {w : ℕ} {P Q : AuxStruct4 S fun _ : ι => m + 1}
    (hP : AuxNs4698 p m w P) (hQ : AuxNs4698 p m w Q) : AuxNs4698 p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma aux_lem_21619 {ι S : Type} [CommRing S] {w : ℕ} {P : AuxStruct4 S fun _ : ι => m + 1}
    (hP : AuxNs4698 p m w P) : AuxNs4698 p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha

private lemma aux_lem_13332 {ι S : Type} [CommRing S] {w : ℕ} {P Q : AuxStruct4 S fun _ : ι => m + 1}
    (hP : AuxNs4698 p m w P) (hQ : AuxNs4698 p m w Q) : AuxNs4698 p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact aux_lem_11683 hP (aux_lem_21619 hQ)

private lemma aux_lem_14936 {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : AuxStruct4 S fun _ : ι => m + 1}
    (hP : AuxNs4698 p m w P) (hQ : AuxNs4698 p m w' Q) : AuxNs4698 p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma aux_lem_7222 {ι S : Type} [CommRing S] {w : ℕ} (P : AuxStruct4 S fun _ : ι => m + 1)
    {Q : AuxStruct4 S fun _ : ι => m + 1} (hQ : AuxNs4698 p m w Q) : AuxNs4698 p m w (P * Q) := by
  simpa using aux_lem_14936 (w := 0) (fun a _ => Nat.zero_le _) hQ

private lemma sum_mem_of_finset_lem_74 {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → AuxStruct4 S fun _ : ι => m + 1) (h : ∀ k ∈ s, AuxNs4698 p m w (f k)) :
    AuxNs4698 p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (AuxNs4698 p m w) (fun _ _ => aux_lem_11683) (aux_lem_26577 w) h

private lemma aux_lem_21870 {ι S : Type} [CommRing S] {w : ℕ} {P : AuxStruct4 S fun _ : ι => m + 1}
    (hP : AuxNs4698 p m w P) (k : ℕ) : AuxNs4698 p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact aux_lem_14936 ih hP

private lemma sum_prod_mem_of_finset_lem_12 {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → AuxStruct4 S fun _ : ι => m + 1) (h : ∀ k ∈ s, AuxNs4698 p m (w k) (f k)) :
    AuxNs4698 p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact aux_lem_14936 (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

private lemma sum_lem_8 {ι : Type} (a : aux_sym_384 (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => aux_sym_8158 p m v.1.2) a =
      ∑ v ∈ a.support, a v * aux_sym_8158 p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl

private lemma aux_lt_lem_776 [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < aux_sym_8158 p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)

private lemma aux_lem_17678 {ι S : Type} [CommRing S] (v : aux_sym_384 fun _ : ι => m + 1) :
    AuxNs4698 p m (aux_sym_8158 p m v.1.2) (X v : AuxStruct4 S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [sum_lem_8]

private lemma of_prime_lem_109 [Fact p.Prime] {ι S : Type} [CommRing S] {P : AuxStruct4 S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : AuxNs4698 p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr aux_sym_6589
  rw [sum_lem_8]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * aux_sym_8158 p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero aux_sym_6589 (aux_lt_lem_776 v.2).ne')

private lemma aux_lem_1979 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : aux_sym_384 fun _ : ι => m + 1) : AuxNs4698 p m (aux_sym_8158 p m v.1.2) (aux_sym_378 p m J (X v)) := by
  rw [aux_sym_378, aeval_X]
  exact sum_mem_of_finset_lem_74 _ _ fun k _ => aux_lem_7222 _ (aux_lem_17678 (S := S) ⟨(k, v.1.2), v.2⟩)

private lemma eval_of_ring_hom_lem_2 {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* AuxStruct4 S fun _ : ι => m + 1) (g : aux_sym_384 (fun _ : κ₁ => m + 1) → AuxStruct4 S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, AuxNs4698 p m (aux_sym_8158 p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : AuxStruct4 A fun _ : κ₁ => m + 1} (hP : AuxNs4698 p m w P) : AuxNs4698 p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine sum_mem_of_finset_lem_74 _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine aux_lem_7222 _ ?_
  have h_step_54001 := hP d hd
  have aux_sym_6653 : d ≠ 0 := by rintro rfl; simp at h_step_54001; omega
  obtain ⟨v0, aux_sym_10642⟩ := Finsupp.support_nonempty_iff.mpr aux_sym_6653
  rw [Finsupp.prod]
  refine aux_lem_2738 ?_ (sum_prod_mem_of_finset_lem_12 d.support (fun v => d v * (aux_sym_8158 p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => aux_lem_21870 (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp aux_sym_10642)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) aux_sym_10642)
  rw [sum_lem_8] at h_step_54001
  simp only [mul_add, Finset.sum_add_distrib]
  omega

end AuxNs4698

section Witt
variable [Fact p.Prime]

private lemma witt_eq_of_coeff_lem_9 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)

private lemma coeff_eq_of_witt_lem_26 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this

private lemma coeff_eq_of_witt_lem_34 {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply coeff_eq_of_witt_lem_26
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    witt_eq_of_coeff_lem_9 fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]

omit [Fact p.Prime] in
private lemma coeff_lem_88 {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (aux_sym_3790 p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [aux_sym_3790, WittVector.coeff_mk, show j ≤ m by omega]

private lemma coeff_eval_lem_4 {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl

end Witt

section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

omit [Fact p.Prime] in
private lemma aux_eq_zero_lem_297 {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : AuxStruct4 S fun _ : ι => m + 1} (h : AuxNs4698 p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega

private lemma coeff_of_witt_lem_3 (aux_sym_2217 : sumDef_148) {κ : Type} (s : ℕ)
    (a b : WittVector p (AuxStruct4 Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, AuxNs4698 p m (aux_sym_8158 p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, AuxNs4698 p m (aux_sym_8158 p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    AuxNs4698 p m (aux_sym_8158 p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := aux_sym_2217 p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* AuxStruct4 Ω fun _ : Fin 2 => m + 1)
      ((0 : aux_sym_3628 p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * aux_sym_3790 p (fun _ : Fin 2 => m + 1) Ω k) =
      aux_sym_3790 p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : AuxNs4698 p m (aux_sym_8158 p m j + 1)
      ((eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : aux_sym_3628 p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        aux_sym_378 p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : aux_sym_3628 p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : AuxNs4698 p m (aux_sym_8158 p m j + 1)
      ((aux_sym_3790 p (fun _ : Fin 2 => m + 1) Ω 0 + aux_sym_3790 p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : aux_sym_3628 p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [aux_sym_378]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : aux_sym_384 (fun _ : Fin 2 => m + 1) → AuxStruct4 Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, AuxNs4698 p m (aux_sym_8158 p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := eval_of_ring_hom_lem_2 C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (AuxStruct4 Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (aux_sym_3790 p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply witt_eq_of_coeff_lem_9
    intro i hi
    rw [WittVector.map_coeff, coeff_lem_88 k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((aux_sym_3790 p (fun _ : Fin 2 => m + 1) Ω 0 +
      aux_sym_3790 p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply coeff_eq_of_witt_lem_26
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring

omit [CharP Ω p] in
private lemma eval_lem_17 {ι κ : Type} (x : aux_sym_3628 p ι Ω)
    (x' : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [coeff_eval_lem_4, coeff_eval_lem_4, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]

omit [CharP Ω p] in
private lemma coeff_eq_lem_78 {ι κ : Type} [Fintype κ] {x : aux_sym_3628 p ι Ω} {J : ι → κ → Ω}
    {x' : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : κ => m + 1)} (h : AuxNs403 p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : AuxNs4698 p m (aux_sym_8158 p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - aux_sym_378 p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := aux_eq_zero_lem_297 (by omega) h0
  have e1 := aux_eq_zero_lem_297 (aux_lt_lem_776 (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (aux_lem_1979 (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0

private lemma aux_lem_92 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v aux_sym_6589
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun aux_sym_6589 i
    apply h v
    · intro l hl; have := hv' l; simpa [A, Matrix.mulVec, dotProduct, hl] using this
    · intro i hi; have := hv' i; simpa [A, Matrix.mulVec, dotProduct, hi, mul_comm] using this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using fun k : ι => hsurj (fun i => if i = k then (1 : F) else 0)
  refine ⟨fun l k => if k ∈ T then 0 else w k l, fun l k hk => by simp [hk],
    fun i hi k hk => ?_⟩
  have := congrFun (hw k) i
  simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi, hk] using this

end Newton

section Step
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

private lemma witt_coeff_le_of_mvpoly_lem (aux_sym_2217 : sumDef_148) {ι κ : Type} [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : aux_sym_3628 p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, AuxNs4661 (m + 1) (eval x (ρ i)) 0)
    (aux_sym_5952 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : κ => m + 1), AuxNs403 p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      AuxNs4698 p m (aux_sym_8158 p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := aux_sym_2217 p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : AuxNs4698 p m (aux_sym_8158 p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        aux_sym_378 p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have aux_sym_8385 : aux_sym_378 p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [aux_sym_378]
    refine (aeval_X _ _).trans ?_
    simp [aux_sym_5952 i hi, zero_pow hp0]
  rw [aux_sym_8385, sub_zero, coeff_eq_of_witt_lem_34] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]

private lemma aux_lem_16537 (aux_sym_2217 : sumDef_148) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : aux_sym_3628 p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (h_step_26114 : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : κ => m + 1)) (hx' : AuxNs403 p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      AuxNs4698 p m (aux_sym_8158 p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : κ => m + 1), AuxNs403 p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      AuxNs4698 p m (aux_sym_8158 p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (AuxStruct4 Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with h_step_41183
  have h_step_42058 : ∀ i ∉ T, ∀ j ≤ m, AuxNs4698 p m (aux_sym_8158 p m j + s) ((E i).coeff j) := hE
  set c : aux_sym_384 (fun _ : ι => m + 1) → AuxStruct4 Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have h_step_54585 : ∀ v, AuxNs4698 p m (aux_sym_8158 p m v.1.2 + s) (c v) := by
    intro v
    have aux_sym_6589 : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact aux_lem_26577 _
    · exact aux_lem_21619 (h_step_42058 _ h _ (by omega))
  have h_step_10045 : ∀ k j (hj1 : j < m + 1), AuxNs4698 p m (aux_sym_8158 p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => h_step_54585 _
  set σ : (AuxStruct4 (AuxStruct4 Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* AuxStruct4 Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have h_step_27709 : ∀ {w : ℕ} (_ : 0 < w) {P : AuxStruct4 (AuxStruct4 Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      AuxNs4698 p m w P → AuxNs4698 p m (w + s) (σ P) :=
    fun hw _ hP => eval_of_ring_hom_lem_2 (RingHom.id _) c s h_step_54585 hw hP
  have h_step_55888 : ∀ y : WittVector p (AuxStruct4 Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have h_step_44997 : ∀ (K : ι → ι → AuxStruct4 Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (aux_sym_378 p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [aux_sym_378]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → AuxStruct4 Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set aux_sym_1450 : ι → MvPolynomial ι (WittVector p (AuxStruct4 Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with h_step_49983
  obtain ⟨h3, hY⟩ := aux_sym_2217 p m (AuxStruct4 Ω fun _ : κ => m + 1) ι ι x' J'
  set aux_sym_9616 : aux_sym_3628 p ι (AuxStruct4 (AuxStruct4 Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      aux_sym_3790 p (fun _ : ι => m + 1) (AuxStruct4 Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → AuxStruct4 Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (aux_sym_1450 i))).coeff 0 * J' l k with hG
  have hY' : AuxNs403 p m (fun i => eval x' (aux_sym_1450 i)) G
      (fun i => eval₂ (WittVector.map C) aux_sym_9616 (aux_sym_1450 i)) := hY aux_sym_9616 h3 ι aux_sym_1450
  have hx0 := coeff_eq_lem_78 hx'
  refine ⟨fun l => WittVector.map σ (aux_sym_9616 l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        AuxNs4698 p m (aux_sym_8158 p m j + s) ((WittVector.map σ (aux_sym_9616 l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : AuxNs4698 p m (aux_sym_8158 p m j + 1)
          ((aux_sym_9616 l - WittVector.map C (x' l)).coeff j - aux_sym_378 p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (aux_sym_9616 l) - x' l).coeff j =
          σ ((aux_sym_9616 l - WittVector.map C (x' l)).coeff j - aux_sym_378 p m J' (X ⟨(l, j), hj1⟩)) +
            σ (aux_sym_378 p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, h_step_55888]
      rw [e1, h_step_44997]
      refine aux_lem_11683 (aux_lem_2738 (by omega) (h_step_27709 (by omega) h)) ?_
      exact sum_mem_of_finset_lem_74 _ _ fun k _ => aux_lem_7222 _ (h_step_10045 _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have h_step_32404 : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change AuxNs4698 p m (aux_sym_8158 p m j + 1)
      ((WittVector.map σ (aux_sym_9616 l) - WittVector.map C (x l)).coeff j -
        aux_sym_378 p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, AuxNs4698 p m (aux_sym_8158 p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : AuxNs4698 p m (aux_sym_8158 p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - aux_sym_378 p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : AuxNs4698 p m (aux_sym_8158 p m j) (aux_sym_378 p m J (X ⟨(l, j), hj2⟩)) := aux_lem_1979 J _
      simpa using aux_lem_11683 (aux_lem_2738 (by omega) h) h'
    have hsum := coeff_of_witt_lem_3 aux_sym_2217 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (aux_sym_9616 l) - x' l) ha (fun j hj => aux_lem_2738 (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (aux_sym_9616 l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (aux_sym_9616 l) - x' l) := by ring
    have h : AuxNs4698 p m (aux_sym_8158 p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - aux_sym_378 p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have aux_sym_7858 : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (aux_sym_9616 l) - x' l)).coeff j -
        aux_sym_378 p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (aux_sym_9616 l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (aux_sym_9616 l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - aux_sym_378 p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (aux_sym_9616 l) - x' l).coeff j := by ring
    rw [aux_sym_7858]
    exact aux_lem_11683 (aux_lem_11683 (by simpa using hsum) h) (aux_lem_2738 (by omega) (hδ l j hj))
  ·
    intro i hi
    have h_step_35653 : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* AuxStruct4 Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have aux_sym_1515 : eval₂ (WittVector.map C) (fun l => WittVector.map σ (aux_sym_9616 l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) aux_sym_9616 (aux_sym_1450 i)) := by
      rw [eval₂_comp_left, h_step_49983]
      simp only
      rw [eval₂_map, h_step_35653]
      rfl
    set Y := eval₂ (WittVector.map C) aux_sym_9616 (aux_sym_1450 i) with h_step_47949
    have h_step_53596 : eval x' (aux_sym_1450 i) = E i := by simp only [h_step_49983, h_step_41183]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (aux_sym_1450 i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [h_step_49983]
        rw [pderiv_map]
        exact eval_lem_17 x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, h_step_26114 _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), AuxNs4698 p m (aux_sym_8158 p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : AuxNs4698 p m (aux_sym_8158 p m j + 1)
          ((Y - WittVector.map C (eval x' (aux_sym_1450 i))).coeff j - aux_sym_378 p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [h_step_53596] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - aux_sym_378 p m G (X ⟨(i, j), hj1⟩)) +
            σ (aux_sym_378 p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, h_step_55888]
      have h_step_22058 : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have h_step_35130 : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases h_step_33949 : k ∈ T
          · simp [h_step_33949, hc]
          · simp [h_step_33949, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have h_step_29447 : AuxNs4698 p m (aux_sym_8158 p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine sum_mem_of_finset_lem_74 _ _ fun k _ => ?_
        have hn : AuxNs4698 p m 1 (G i k - C (constantCoeff (G i k))) := of_prime_lem_109 (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have aux_sym_5406 : AuxNs4698 p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact aux_lem_7222 _ hn
        exact aux_lem_2738 (by omega) (aux_lem_14936 aux_sym_5406 (h_step_10045 k j hj1))
      have aux_sym_7858 : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← h_step_35130, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [h_step_22058, add_mul]
      rw [e1, h_step_44997, aux_sym_7858]
      have hQ := aux_lem_2738
        (show aux_sym_8158 p m j + (s + 1) ≤ aux_sym_8158 p m j + 1 + s by omega) (h_step_27709 (by omega) h)
      convert aux_lem_11683 hQ h_step_29447 using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have h_step_8017 : ∀ j ≤ m, AuxNs4698 p m (aux_sym_8158 p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := aux_lem_13332 (aux_lem_2738 (by omega) (hd j (by omega))) (h_step_42058 i hi j hj)
      simpa using this
    have h_step_6688 := coeff_of_witt_lem_3 aux_sym_2217 s (E i) (WittVector.map σ Y - E i) (h_step_42058 i hi) h_step_8017 j hj
    rw [aux_sym_1515]
    have aux_sym_6595 : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [aux_sym_6595]
    convert aux_lem_11683 (aux_lem_2738 (by omega) h_step_6688) (hd j hj1) using 1
    ring

end Step

theorem aux_lem_31555 : auxDef_2939 := by
  intro aux_sym_2217 p _ m t Ω ι κ _ _ _ _ T ρ x J hz h_step_31211 aux_sym_5952
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, coeff_eval_lem_4, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, h_step_26114, hM⟩ := aux_lem_92 T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v h_step_37996 aux_sym_6589 => h_step_31211.2 v h_step_37996 fun i hi => by simpa only [hD] using aux_sym_6589 i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : aux_sym_3628 p ι (AuxStruct4 Ω fun _ : κ => m + 1), AuxNs403 p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, AuxNs4698 p m (aux_sym_8158 p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact witt_coeff_le_of_mvpoly_lem aux_sym_2217 T ρ x J hz aux_sym_5952
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact aux_lem_16537 aux_sym_2217 T ρ x J M h_step_26114 hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => aux_lem_2738 (by omega) (h2 i hi j hj)⟩

end aux_sym_5167.V.AuxNs391
