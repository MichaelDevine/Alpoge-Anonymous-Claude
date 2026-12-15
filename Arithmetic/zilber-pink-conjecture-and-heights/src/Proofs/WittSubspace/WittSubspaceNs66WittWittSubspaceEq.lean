module
public import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)

variable {p : ℕ} {m : ℕ}

section WittSubspaceWeightNs2

private lemma witt_subspace_eq_lem_2834 {ι S : Type} [CommRing S] (w : ℕ) :
    WittSubspaceWeightNs2 p m w (0 : CoreArithmeticNs16 S fun _ : ι => m + 1) := by
  intro a ha; simp at ha

private lemma witt_subspace_prop_lem_94 {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : CoreArithmeticNs16 S fun _ : ι => m + 1} (hP : WittSubspaceWeightNs2 p m w P) : WittSubspaceWeightNs2 p m w' P :=
  fun a ha => h.trans (hP a ha)

private lemma witt_subspace_prop_lem_338 {ι S : Type} [CommRing S] {w : ℕ} {P Q : CoreArithmeticNs16 S fun _ : ι => m + 1}
    (hP : WittSubspaceWeightNs2 p m w P) (hQ : WittSubspaceWeightNs2 p m w Q) : WittSubspaceWeightNs2 p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma witt_subspace_prop_lem_660 {ι S : Type} [CommRing S] {w : ℕ} {P : CoreArithmeticNs16 S fun _ : ι => m + 1}
    (hP : WittSubspaceWeightNs2 p m w P) : WittSubspaceWeightNs2 p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha

private lemma witt_subspace_prop_lem_392 {ι S : Type} [CommRing S] {w : ℕ} {P Q : CoreArithmeticNs16 S fun _ : ι => m + 1}
    (hP : WittSubspaceWeightNs2 p m w P) (hQ : WittSubspaceWeightNs2 p m w Q) : WittSubspaceWeightNs2 p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact witt_subspace_prop_lem_338 hP (witt_subspace_prop_lem_660 hQ)

private lemma witt_subspace_prop_lem_450 {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : CoreArithmeticNs16 S fun _ : ι => m + 1}
    (hP : WittSubspaceWeightNs2 p m w P) (hQ : WittSubspaceWeightNs2 p m w' Q) : WittSubspaceWeightNs2 p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma witt_subspace_prop_lem_216 {ι S : Type} [CommRing S] {w : ℕ} (P : CoreArithmeticNs16 S fun _ : ι => m + 1)
    {Q : CoreArithmeticNs16 S fun _ : ι => m + 1} (hQ : WittSubspaceWeightNs2 p m w Q) : WittSubspaceWeightNs2 p m w (P * Q) := by
  simpa using witt_subspace_prop_lem_450 (w := 0) (fun a _ => Nat.zero_le _) hQ

private lemma sum_mem_lem_2080 {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → CoreArithmeticNs16 S fun _ : ι => m + 1) (h : ∀ k ∈ s, WittSubspaceWeightNs2 p m w (f k)) :
    WittSubspaceWeightNs2 p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (WittSubspaceWeightNs2 p m w) (fun _ _ => witt_subspace_prop_lem_338) (witt_subspace_eq_lem_2834 w) h

private lemma witt_subspace_prop_lem_672 {ι S : Type} [CommRing S] {w : ℕ} {P : CoreArithmeticNs16 S fun _ : ι => m + 1}
    (hP : WittSubspaceWeightNs2 p m w P) (k : ℕ) : WittSubspaceWeightNs2 p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact witt_subspace_prop_lem_450 ih hP

private lemma sum_prod_mem_lem_48 {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → CoreArithmeticNs16 S fun _ : ι => m + 1) (h : ∀ k ∈ s, WittSubspaceWeightNs2 p m (w k) (f k)) :
    WittSubspaceWeightNs2 p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact witt_subspace_prop_lem_450 (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

private lemma sum_eq_lem_38 {ι : Type} (a : ConvexMeasureNs106 (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => primeDef_202 p m v.1.2) a =
      ∑ v ∈ a.support, a v * primeDef_202 p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl

private lemma prime_lt_lem_24 [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < primeDef_202 p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)

private lemma witt_subspace_eq_lem_1888 {ι S : Type} [CommRing S] (v : ConvexMeasureNs106 fun _ : ι => m + 1) :
    WittSubspaceWeightNs2 p m (primeDef_202 p m v.1.2) (X v : CoreArithmeticNs16 S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [sum_eq_lem_38]

private lemma witt_subspace_prop_of_prime_lem_60 [Fact p.Prime] {ι S : Type} [CommRing S] {P : CoreArithmeticNs16 S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : WittSubspaceWeightNs2 p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr core_arithmetic_eq_lem_15176
  rw [sum_eq_lem_38]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * primeDef_202 p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero core_arithmetic_eq_lem_15176 (prime_lt_lem_24 v.2).ne')

private lemma witt_subspace_prop_lem_66 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : ConvexMeasureNs106 fun _ : ι => m + 1) : WittSubspaceWeightNs2 p m (primeDef_202 p m v.1.2) (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X v)) := by
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, aeval_X]
  exact sum_mem_lem_2080 _ _ fun k _ => witt_subspace_prop_lem_216 _ (witt_subspace_eq_lem_1888 (S := S) ⟨(k, v.1.2), v.2⟩)

private lemma witt_subspace_prop_lem_462 {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* CoreArithmeticNs16 S fun _ : ι => m + 1) (g : ConvexMeasureNs106 (fun _ : κ₁ => m + 1) → CoreArithmeticNs16 S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, WittSubspaceWeightNs2 p m (primeDef_202 p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : CoreArithmeticNs16 A fun _ : κ₁ => m + 1} (hP : WittSubspaceWeightNs2 p m w P) : WittSubspaceWeightNs2 p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine sum_mem_lem_2080 _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine witt_subspace_prop_lem_216 _ ?_
  have h_deg_hyp_22 := hP d hd
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by rintro rfl; simp at h_deg_hyp_22; omega
  obtain ⟨v0, abs_sum_le_lem_246⟩ := Finsupp.support_nonempty_iff.mpr core_arithmetic_exists_lem_828
  rw [Finsupp.prod]
  refine witt_subspace_prop_lem_94 ?_ (sum_prod_mem_lem_48 d.support (fun v => d v * (primeDef_202 p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => witt_subspace_prop_lem_672 (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp abs_sum_le_lem_246)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) abs_sum_le_lem_246)
  rw [sum_eq_lem_38] at h_deg_hyp_22
  simp only [mul_add, Finset.sum_add_distrib]
  omega

end WittSubspaceWeightNs2

section Witt
variable [Fact p.Prime]

private lemma witt_eq_of_coeff_lem_18 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)

private lemma coeff_eq_of_witt_lem_60 {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this

private lemma coeff_eq_of_witt_lem_82 {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply coeff_eq_of_witt_lem_60
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    witt_eq_of_coeff_lem_18 fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]

omit [Fact p.Prime] in
private lemma witt_coeff_le_lem_6 {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [threeSiteGhzOrWittVar, WittVector.coeff_mk, show j ≤ m by omega]

private lemma witt_coeff_eq_of_poly_lem {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl

end Witt

section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

omit [Fact p.Prime] in
private lemma witt_subspace_eq_zero_lem_50 {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : CoreArithmeticNs16 S fun _ : ι => m + 1} (h : WittSubspaceWeightNs2 p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega

private lemma coeff_prop_of_witt_lem (matrixDef_200 : IsWittTeichmullerMvpolyEqPred) {κ : Type} (s : ℕ)
    (a b : WittVector p (CoreArithmeticNs16 Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, WittSubspaceWeightNs2 p m (primeDef_202 p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, WittSubspaceWeightNs2 p m (primeDef_202 p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    WittSubspaceWeightNs2 p m (primeDef_202 p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := matrixDef_200 p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* CoreArithmeticNs16 Ω fun _ : Fin 2 => m + 1)
      ((0 : ArtinGaloisNs1088 p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * threeSiteGhzOrWittVar p (fun _ : Fin 2 => m + 1) Ω k) =
      threeSiteGhzOrWittVar p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : WittSubspaceWeightNs2 p m (primeDef_202 p m j + 1)
      ((eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : ArtinGaloisNs1088 p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : ArtinGaloisNs1088 p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : WittSubspaceWeightNs2 p m (primeDef_202 p m j + 1)
      ((threeSiteGhzOrWittVar p (fun _ : Fin 2 => m + 1) Ω 0 + threeSiteGhzOrWittVar p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : ArtinGaloisNs1088 p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [matrix_linear_prop_of_mvpoly_poly_lem_16]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : ConvexMeasureNs106 (fun _ : Fin 2 => m + 1) → CoreArithmeticNs16 Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, WittSubspaceWeightNs2 p m (primeDef_202 p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := witt_subspace_prop_lem_462 C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (CoreArithmeticNs16 Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (threeSiteGhzOrWittVar p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply witt_eq_of_coeff_lem_18
    intro i hi
    rw [WittVector.map_coeff, witt_coeff_le_lem_6 k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((threeSiteGhzOrWittVar p (fun _ : Fin 2 => m + 1) Ω 0 +
      threeSiteGhzOrWittVar p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply coeff_eq_of_witt_lem_60
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring

omit [CharP Ω p] in
private lemma witt_coeff_eq_of_mvpoly_lem_8 {ι κ : Type} (x : ArtinGaloisNs1088 p ι Ω)
    (x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [witt_coeff_eq_of_poly_lem, witt_coeff_eq_of_poly_lem, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]

omit [CharP Ω p] in
private lemma coeff_eq_lem_406 {ι κ : Type} [Fintype κ] {x : ArtinGaloisNs1088 p ι Ω} {J : ι → κ → Ω}
    {x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : κ => m + 1)} (h : PolynomialRingsNs100 p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : WittSubspaceWeightNs2 p m (primeDef_202 p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := witt_subspace_eq_zero_lem_50 (by omega) h0
  have e1 := witt_subspace_eq_zero_lem_50 (prime_lt_lem_24 (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (witt_subspace_prop_lem_66 (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0

private lemma inj_exists_lem_2 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v core_arithmetic_eq_lem_15176
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun core_arithmetic_eq_lem_15176 i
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

private lemma witt_coeff_le_of_mvpoly_lem (matrixDef_200 : IsWittTeichmullerMvpolyEqPred) {ι κ : Type} [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : ArtinGaloisNs1088 p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, PolynomialRingsNs1582 (m + 1) (eval x (ρ i)) 0)
    (matrix_eq_zero_lem_168 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : κ => m + 1), PolynomialRingsNs100 p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      WittSubspaceWeightNs2 p m (primeDef_202 p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := matrixDef_200 p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : WittSubspaceWeightNs2 p m (primeDef_202 p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have matrixLinearDef_1242 : matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [matrix_linear_prop_of_mvpoly_poly_lem_16]
    refine (aeval_X _ _).trans ?_
    simp [matrix_eq_zero_lem_168 i hi, zero_pow hp0]
  rw [matrixLinearDef_1242, sub_zero, coeff_eq_of_witt_lem_82] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]

private lemma witt_subspace_prop_of_witt_lem_50 (matrixDef_200 : IsWittTeichmullerMvpolyEqPred) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : ArtinGaloisNs1088 p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (h_step_hyp_29554 : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : κ => m + 1)) (hx' : PolynomialRingsNs100 p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      WittSubspaceWeightNs2 p m (primeDef_202 p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : κ => m + 1), PolynomialRingsNs100 p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      WittSubspaceWeightNs2 p m (primeDef_202 p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (CoreArithmeticNs16 Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with h_step_hyp_46612
  have h_exp_le_hyp_114 : ∀ i ∉ T, ∀ j ≤ m, WittSubspaceWeightNs2 p m (primeDef_202 p m j + s) ((E i).coeff j) := hE
  set c : ConvexMeasureNs106 (fun _ : ι => m + 1) → CoreArithmeticNs16 Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have h_step_hyp_61688 : ∀ v, WittSubspaceWeightNs2 p m (primeDef_202 p m v.1.2 + s) (c v) := by
    intro v
    have core_arithmetic_eq_lem_15176 : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact witt_subspace_eq_lem_2834 _
    · exact witt_subspace_prop_lem_660 (h_exp_le_hyp_114 _ h _ (by omega))
  have h_step_hyp_11444 : ∀ k j (hj1 : j < m + 1), WittSubspaceWeightNs2 p m (primeDef_202 p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => h_step_hyp_61688 _
  set σ : (CoreArithmeticNs16 (CoreArithmeticNs16 Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* CoreArithmeticNs16 Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have h_step_hyp_31414 : ∀ {w : ℕ} (_ : 0 < w) {P : CoreArithmeticNs16 (CoreArithmeticNs16 Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      WittSubspaceWeightNs2 p m w P → WittSubspaceWeightNs2 p m (w + s) (σ P) :=
    fun hw _ hP => witt_subspace_prop_lem_462 (RingHom.id _) c s h_step_hyp_61688 hw hP
  have h_step_hyp_63108 : ∀ y : WittVector p (CoreArithmeticNs16 Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have h_step_hyp_50822 : ∀ (K : ι → ι → CoreArithmeticNs16 Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [matrix_linear_prop_of_mvpoly_poly_lem_16]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → CoreArithmeticNs16 Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set matrixLinearDef_204 : ι → MvPolynomial ι (WittVector p (CoreArithmeticNs16 Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with h_le_hyp_13792
  obtain ⟨h3, hY⟩ := matrixDef_200 p m (CoreArithmeticNs16 Ω fun _ : κ => m + 1) ι ι x' J'
  set core_arithmetic_le_lem_5916 : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (CoreArithmeticNs16 Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      threeSiteGhzOrWittVar p (fun _ : ι => m + 1) (CoreArithmeticNs16 Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → CoreArithmeticNs16 Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (matrixLinearDef_204 i))).coeff 0 * J' l k with hG
  have hY' : PolynomialRingsNs100 p m (fun i => eval x' (matrixLinearDef_204 i)) G
      (fun i => eval₂ (WittVector.map C) core_arithmetic_le_lem_5916 (matrixLinearDef_204 i)) := hY core_arithmetic_le_lem_5916 h3 ι matrixLinearDef_204
  have hx0 := coeff_eq_lem_406 hx'
  refine ⟨fun l => WittVector.map σ (core_arithmetic_le_lem_5916 l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        WittSubspaceWeightNs2 p m (primeDef_202 p m j + s) ((WittVector.map σ (core_arithmetic_le_lem_5916 l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : WittSubspaceWeightNs2 p m (primeDef_202 p m j + 1)
          ((core_arithmetic_le_lem_5916 l - WittVector.map C (x' l)).coeff j - matrix_linear_prop_of_mvpoly_poly_lem_16 p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (core_arithmetic_le_lem_5916 l) - x' l).coeff j =
          σ ((core_arithmetic_le_lem_5916 l - WittVector.map C (x' l)).coeff j - matrix_linear_prop_of_mvpoly_poly_lem_16 p m J' (X ⟨(l, j), hj1⟩)) +
            σ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, h_step_hyp_63108]
      rw [e1, h_step_hyp_50822]
      refine witt_subspace_prop_lem_338 (witt_subspace_prop_lem_94 (by omega) (h_step_hyp_31414 (by omega) h)) ?_
      exact sum_mem_lem_2080 _ _ fun k _ => witt_subspace_prop_lem_216 _ (h_step_hyp_11444 _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have h_lt_hyp_1314 : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change WittSubspaceWeightNs2 p m (primeDef_202 p m j + 1)
      ((WittVector.map σ (core_arithmetic_le_lem_5916 l) - WittVector.map C (x l)).coeff j -
        matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, WittSubspaceWeightNs2 p m (primeDef_202 p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : WittSubspaceWeightNs2 p m (primeDef_202 p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : WittSubspaceWeightNs2 p m (primeDef_202 p m j) (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X ⟨(l, j), hj2⟩)) := witt_subspace_prop_lem_66 J _
      simpa using witt_subspace_prop_lem_338 (witt_subspace_prop_lem_94 (by omega) h) h'
    have hsum := coeff_prop_of_witt_lem matrixDef_200 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (core_arithmetic_le_lem_5916 l) - x' l) ha (fun j hj => witt_subspace_prop_lem_94 (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (core_arithmetic_le_lem_5916 l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (core_arithmetic_le_lem_5916 l) - x' l) := by ring
    have h : WittSubspaceWeightNs2 p m (primeDef_202 p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have matrix_linear_eq_lem_9940 : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (core_arithmetic_le_lem_5916 l) - x' l)).coeff j -
        matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (core_arithmetic_le_lem_5916 l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (core_arithmetic_le_lem_5916 l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (core_arithmetic_le_lem_5916 l) - x' l).coeff j := by ring
    rw [matrix_linear_eq_lem_9940]
    exact witt_subspace_prop_lem_338 (witt_subspace_prop_lem_338 (by simpa using hsum) h) (witt_subspace_prop_lem_94 (by omega) (hδ l j hj))
  ·
    intro i hi
    have h_eq_hyp_6194 : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* CoreArithmeticNs16 Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have zmodDef_48 : eval₂ (WittVector.map C) (fun l => WittVector.map σ (core_arithmetic_le_lem_5916 l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) core_arithmetic_le_lem_5916 (matrixLinearDef_204 i)) := by
      rw [eval₂_comp_left, h_le_hyp_13792]
      simp only
      rw [eval₂_map, h_eq_hyp_6194]
      rfl
    set Y := eval₂ (WittVector.map C) core_arithmetic_le_lem_5916 (matrixLinearDef_204 i) with h_step_hyp_54166
    have h_lt_hyp_2190 : eval x' (matrixLinearDef_204 i) = E i := by simp only [h_le_hyp_13792, h_step_hyp_46612]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (matrixLinearDef_204 i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [h_le_hyp_13792]
        rw [pderiv_map]
        exact witt_coeff_eq_of_mvpoly_lem_8 x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, h_step_hyp_29554 _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), WittSubspaceWeightNs2 p m (primeDef_202 p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : WittSubspaceWeightNs2 p m (primeDef_202 p m j + 1)
          ((Y - WittVector.map C (eval x' (matrixLinearDef_204 i))).coeff j - matrix_linear_prop_of_mvpoly_poly_lem_16 p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [h_lt_hyp_2190] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - matrix_linear_prop_of_mvpoly_poly_lem_16 p m G (X ⟨(i, j), hj1⟩)) +
            σ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, h_step_hyp_63108]
      have h_le_hyp_6126 : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have h_eq_hyp_6100 : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases h_mem_hyp_2636 : k ∈ T
          · simp [h_mem_hyp_2636, hc]
          · simp [h_mem_hyp_2636, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have h_mem_hyp_2252 : WittSubspaceWeightNs2 p m (primeDef_202 p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine sum_mem_lem_2080 _ _ fun k _ => ?_
        have hn : WittSubspaceWeightNs2 p m 1 (G i k - C (constantCoeff (G i k))) := witt_subspace_prop_of_prime_lem_60 (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have deriv_coeff_nat_deg_le_lem_6 : WittSubspaceWeightNs2 p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact witt_subspace_prop_lem_216 _ hn
        exact witt_subspace_prop_lem_94 (by omega) (witt_subspace_prop_lem_450 deriv_coeff_nat_deg_le_lem_6 (h_step_hyp_11444 k j hj1))
      have matrix_linear_eq_lem_9940 : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← h_eq_hyp_6100, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [h_le_hyp_6126, add_mul]
      rw [e1, h_step_hyp_50822, matrix_linear_eq_lem_9940]
      have hQ := witt_subspace_prop_lem_94
        (show primeDef_202 p m j + (s + 1) ≤ primeDef_202 p m j + 1 + s by omega) (h_step_hyp_31414 (by omega) h)
      convert witt_subspace_prop_lem_338 hQ h_mem_hyp_2252 using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have h_sum_le_hyp_20 : ∀ j ≤ m, WittSubspaceWeightNs2 p m (primeDef_202 p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := witt_subspace_prop_lem_392 (witt_subspace_prop_lem_94 (by omega) (hd j (by omega))) (h_exp_le_hyp_114 i hi j hj)
      simpa using this
    have h_eq_hyp_1168 := coeff_prop_of_witt_lem matrixDef_200 s (E i) (WittVector.map σ Y - E i) (h_exp_le_hyp_114 i hi) h_sum_le_hyp_20 j hj
    rw [zmodDef_48]
    have matrix_linear_eq_lem_8308 : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [matrix_linear_eq_lem_8308]
    convert witt_subspace_prop_lem_338 (witt_subspace_prop_lem_94 (by omega) h_eq_hyp_1168) (hd j hj1) using 1
    ring

end Step

theorem witt_deriv_coeff_eq_lem : IsWittSubspaceEqPred348 := by
  intro matrixDef_200 p _ m t Ω ι κ _ _ _ _ T ρ x J hz h_step_hyp_35400 matrix_eq_zero_lem_168
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, witt_coeff_eq_of_poly_lem, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, h_step_hyp_29554, hM⟩ := inj_exists_lem_2 T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v h_step_hyp_43026 core_arithmetic_eq_lem_15176 => h_step_hyp_35400.2 v h_step_hyp_43026 fun i hi => by simpa only [hD] using core_arithmetic_eq_lem_15176 i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : κ => m + 1), PolynomialRingsNs100 p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, WittSubspaceWeightNs2 p m (primeDef_202 p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact witt_coeff_le_of_mvpoly_lem matrixDef_200 T ρ x J hz matrix_eq_zero_lem_168
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact witt_subspace_prop_of_witt_lem_50 matrixDef_200 T ρ x J M h_step_hyp_29554 hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => witt_subspace_prop_lem_94 (by omega) (h2 i hi j hj)⟩

end Arithmetic2.V.WittSubspaceNs66
