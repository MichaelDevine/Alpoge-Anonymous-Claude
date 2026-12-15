module
public import Proofs.MatrixLinear.SharpFormSize
public import Proofs.PolynomialRings.EffectiveFormMvpolyPolyProd

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506 (deriv_tot_deg_le_of_mvpoly_poly_lem_8 deriv_tot_deg_le_of_mvpoly_poly_lem_30 mvpoly_poly_eq_zero_lem_252 mvpoly_poly_supp_le_lem_90 mvpoly_poly_supp_le_lem_46
  mvpoly_poly_supp_eq_zero_lem_6)
open Fintype (card)

namespace PolynomialRingsNs926

theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem polynomial_rings_le_lem_1286 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

theorem mvpoly_poly_le_lem_82 (L : ℕ) : 2 ^ L + 1 ≤ size L :=
  Nat.lt_two_pow_self

theorem core_arithmetic_le_lem_6308 {σ : Type} {X a b : ℕ} (hX : 1 ≤ X) (hab : a ≤ b) {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs X a P) :
    ConvexMeasurePermNs X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right hX hab)⟩

theorem polynomial_rings_prop_lem_1226 {σ K : Type} [CommRing K] {X L L' : ℕ} (hX : 1 ≤ X) (hL : L ≤ L') {y : σ → K} {f : K}
    (h : Sized2 X L y f) : Sized2 X L' y f := by
  obtain ⟨P, hP, hs, core_arithmetic_eq_lem_15176⟩ := h
  exact ⟨P, hP, core_arithmetic_le_lem_6308 hX (polynomial_rings_le_lem_1326 hL) hs, core_arithmetic_eq_lem_15176⟩

theorem matrix_eq_lem_14 {σ : Type} (X b : ℕ) : ConvexMeasurePermNs X b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by rw [mvpoly_poly_eq_zero_lem_252]; exact Nat.zero_le _⟩

theorem mvpoly_poly_prop_lem_158 {σ : Type} {X b : ℕ} (hX : 1 ≤ X) (hb : 1 ≤ b) (i : σ) :
    ConvexMeasurePermNs X b (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).trans_le hb, ?_⟩
  rw [MvPolynomial.X, mvpoly_poly_supp_eq_zero_lem_6]
  exact Nat.one_le_pow _ _ (by omega)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_816 {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs X b P) {f : σ → τ}
    (hf : Function.Injective f) : ConvexMeasurePermNs X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : mvpolyPolySuppDef_48 (rename f P) = mvpolyPolySuppDef_48 P := by
    unfold mvpolyPolySuppDef_48
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

theorem coeff_prop_of_mvpoly_poly_lem_32 {α β : Type} {X b : ℕ} {P : MvPolynomial (α ⊕ β) ℤ} (hP : ConvexMeasurePermNs X b P)
    (m : α →₀ ℕ) : ConvexMeasurePermNs X b ((sumAlgEquiv ℤ α β P).coeff m) := by
  classical
  have hc : ∀ n, ((sumAlgEquiv ℤ α β P).coeff m).coeff n = P.coeff (m.sumElim n) := fun n =>
    coeff_coeff_sumAlgEquiv_apply_apply_apply ℤ α β P m n
  have hinj : Function.Injective fun n : β →₀ ℕ => m.sumElim n := fun n n' h => by
    ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
  have IsPolyCoeffNatDegLePred6 : ∀ n : β →₀ ℕ, (n.sum fun _ e => e) ≤ (m.sumElim n).sum fun _ e => e := fun n => by
    rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_left _ _
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · have hn' : m.sumElim n ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
    exact (IsPolyCoeffNatDegLePred6 n).trans ((le_totalDegree hn').trans hP.1)
  · refine le_trans ?_ hP.2
    unfold mvpolyPolySuppDef_48
    rw [Finset.sum_congr rfl fun n _ => by rw [hc n]]
    rw [← Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun x _ y _ hxy => hinj hxy]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun n hn => ?_)
    rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn

theorem polynomial_rings_prop_of_inj_lem_10 {σ τ K : Type} [CommRing K] {X L : ℕ} {z : σ → K} {w : τ → K} {φ : σ → τ}
    (hφ : Function.Injective φ) (hz : ∀ i, z i = w (φ i)) {f : K} (h : Sized2 X L z f) : Sized2 X L w f := by
  obtain ⟨P, hP, hs, core_arithmetic_eq_lem_15176⟩ := h
  have hinj : Function.Injective (Option.map φ) := Option.map_injective hφ
  refine ⟨rename (Option.map φ) P, fun h0 => hP (rename_injective _ hinj (by rw [h0, map_zero])),
    polynomial_rings_prop_of_mvpoly_poly_lem_816 hs hinj, ?_⟩
  have hc : (fun o : Option τ => o.elim f w) ∘ Option.map φ = fun o => o.elim f z := by
    funext o
    cases o <;> simp [hz]
  rw [aeval_rename, hc]
  exact core_arithmetic_eq_lem_15176

theorem polynomial_rings_prop_lem_818 {V β K : Type} [CommRing K] {X L : ℕ} (U : Finset V) (x : V → K) {g : β → V}
    (hU : ∀ v ∈ U, ∃ b, g b = v) {f : K} (h : Sized2 X L (fun t : U => x t) f) :
    Sized2 X L (x ∘ g) f := by
  refine polynomial_rings_prop_of_inj_lem_10 (φ := fun t : U => Classical.choose (hU t.1 t.2)) (fun t t' h_ne_hyp_304 => ?_)
    (fun t => ?_) h
  · have h1 := Classical.choose_spec (hU t.1 t.2)
    have h2 := Classical.choose_spec (hU t'.1 t'.2)
    exact Subtype.ext (h1.symm.trans ((congrArg g h_ne_hyp_304).trans h2))
  · simp only [Function.comp_apply, Classical.choose_spec (hU t.1 t.2)]

theorem polynomial_rings_prop_lem_1492 {α ι K S : Type} [Field K] [CommRing S] [Algebra S K] {X L : ℕ} {w : α → K}
    {y : ι → K} {f : K} (hw : AlgebraicIndependent S w) (lift : Option ι → S)
    (hlift : ∀ o, algebraMap S K (lift o) = o.elim f y) (h : Sized2 X L (Sum.elim w y) f) : Sized2 X L y f := by
  obtain ⟨P, hP, hs, core_arithmetic_eq_lem_15176⟩ := h
  set e : Option (α ⊕ ι) → α ⊕ Option ι := fun o => o.elim (Sum.inr none) (Sum.elim Sum.inl fun l => Sum.inr (some l))
  have he : Function.Injective e := by
    rintro (_ | a | l) (_ | a' | l') h <;> simp_all [e]
  set P₂ := sumAlgEquiv ℤ α (Option ι) (rename e P)
  have hP₂ : P₂ ≠ 0 := by
    simp only [P₂, ne_eq, EmbeddingLike.map_eq_zero_iff]
    intro h0
    exact hP (rename_injective _ he (by rw [h0, map_zero]))
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hP₂
  have key : ∀ R : MvPolynomial (α ⊕ Option ι) ℤ,
      aeval w (map (aeval lift).toRingHom (sumAlgEquiv ℤ α (Option ι) R)) =
        aeval (Sum.elim w fun o => algebraMap S K (lift o)) R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => rw [sumAlgEquiv_C_inl]; simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]
      rcases n with i | j
      · simp [sumAlgEquiv_X_inl]
      · simp [sumAlgEquiv_X_inr]
  have witt_subspace_eq_zero_lem_174 : map (aeval lift).toRingHom P₂ = 0 := by
    refine algebraicIndependent_iff_injective_aeval.mp hw ?_
    have hc : (Sum.elim w fun o => algebraMap S K (lift o)) ∘ e = fun o => o.elim f (Sum.elim w y) := by
      funext o
      rcases o with _ | a | l <;> simp [e, hlift]
    rw [key, map_zero, aeval_rename, hc]
    exact core_arithmetic_eq_lem_15176
  have zmodDef_48 : ∀ c : MvPolynomial (Option ι) ℤ, aeval (fun o => o.elim f y) c = algebraMap S K (aeval lift c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, hlift]
  refine ⟨P₂.coeff m, hm, coeff_prop_of_mvpoly_poly_lem_32 (polynomial_rings_prop_of_mvpoly_poly_lem_816 hs he) m, ?_⟩
  rw [zmodDef_48]
  have := congrArg (fun q => q.coeff m) witt_subspace_eq_zero_lem_174
  have h0 : aeval lift (P₂.coeff m) = 0 := by simpa [coeff_map] using this
  rw [h0, map_zero]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_44 {σ : Type} (i : σ) {X D : ℕ} {P : MvPolynomial σ ℤ} (hP : ConvexMeasurePermNs X D P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ D ∧ mvpolyPolySuppDef_48 ((pderiv i)^[k] P) ≤ D ^ k * X ^ D := by
  induction k with
  | zero => exact ⟨hP.1, by simpa using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ i).trans ih.1, (deriv_tot_deg_le_of_mvpoly_poly_lem_8 _ i).trans ?_⟩
    calc _ ≤ D * (D ^ k * X ^ D) := Nat.mul_le_mul ih.1 ih.2
      _ = D ^ (k + 1) * X ^ D := by ring

theorem polynomial_rings_le_lem_1388 {X L k : ℕ} (hX : 2 ≤ X) (hk : k ≤ size L) :
    size L ^ k * X ^ size L ≤ X ^ size (L + 1) := by
  have h1 : size L ^ k ≤ X ^ (2 ^ L * size L) :=
    calc size L ^ k ≤ size L ^ size L := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by simp [size])) hk
      _ = 2 ^ (2 ^ L * size L) := by rw [size, ← pow_mul]
      _ ≤ X ^ (2 ^ L * size L) := Nat.pow_le_pow_left hX _
  calc size L ^ k * X ^ size L ≤ X ^ (2 ^ L * size L) * X ^ size L := Nat.mul_le_mul_right _ h1
    _ = X ^ ((2 ^ L + 1) * size L) := by rw [← pow_add]; ring_nf
    _ ≤ X ^ size (L + 1) := by
      rw [polynomial_rings_le_lem_1286]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (mvpoly_poly_le_lem_82 L))

theorem mvpoly_poly_deriv_ne_zero_lem_2 {σ K : Type} [Field K] [CharZero K] {X L : ℕ} {T : σ → K} (hT : AlgebraicIndependent ℚ T) (hX : 2 ≤ X)
    {g : K} (h : Sized2 X L T g) : ∃ Q : MvPolynomial (Option σ) ℤ, ConvexMeasurePermNs X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim g T) Q = 0 ∧ aeval (fun o : Option σ => o.elim g T) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := h
  set q := PolynomialRingsNs10.ConvexMeasureNs18.mvpolyPolyProdDef T H with hq
  have hinj : Function.Injective (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_ne_zero_hyp_280)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : q.IsRoot g := by rw [Polynomial.IsRoot, hq, PolynomialRingsNs10.ConvexMeasureNs18.polynomial_rings_eq_of_mvpoly_poly_lem_446]; exact h_step_hyp_45232
  set m := q.rootMultiplicity g with h_step_hyp_22828
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos polynomial_rings_eq_lem_1442).mpr witt_subspace_prop_of_mvpoly_poly_lem_138
  have coeff_ne_zero_of_val_lem : (Polynomial.derivative^[m] q).eval g ≠ 0 := by
    rw [h_step_hyp_22828, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero g polynomial_rings_eq_lem_1442)
  have ideal_iff_lem_88 : m ≤ size L := by
    have IsPolyCoeffNatDegLePred6 : m ≤ q.natDegree := by
      by_contra h
      exact coeff_ne_zero_of_val_lem (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine IsPolyCoeffNatDegLePred6.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans h_step_hyp_60686.1
  have h_step_hyp_28920 : ∀ k, PolynomialRingsNs10.ConvexMeasureNs18.mvpolyPolyProdDef T ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', PolynomialRingsNs10.ConvexMeasureNs18.deriv_eq_of_mvpoly_poly_lem_198, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := deriv_tot_deg_le_of_mvpoly_poly_lem_44 none h_step_hyp_60686 (m - 1)
    refine ⟨h1.trans (polynomial_rings_le_lem_1326 (Nat.le_succ L)), h2.trans (polynomial_rings_le_lem_1388 hX (by omega))⟩
  · rw [← PolynomialRingsNs10.ConvexMeasureNs18.polynomial_rings_eq_of_mvpoly_poly_lem_446, h_step_hyp_28920]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← PolynomialRingsNs10.ConvexMeasureNs18.polynomial_rings_eq_of_mvpoly_poly_lem_446, h_step_hyp_28920, Nat.succ_eq_add_one, hsucc]
    exact coeff_ne_zero_of_val_lem

theorem deriv_eq_of_mvpoly_poly_lem_214 {σ K : Type} [Fintype σ] [Field K] [CharZero K] (d : Derivation ℚ K K) (z : σ → K)
    (Q : MvPolynomial σ ℤ) : d (aeval z Q) = ∑ i, aeval z (pderiv i Q) * d (z i) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ x, aeval z (pderiv x (p * X i)) = (if i = x then aeval z p else 0) + z i * aeval z (pderiv x p) := by
      intro x
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring

theorem deriv_eq_of_mvpoly_poly_lem_110 {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K] (D : σ → Derivation ℚ K K)
    {T : σ → K} (hD : ∀ i j, D i (T j) = if i = j then 1 else 0) {g : K} {Q : MvPolynomial (Option σ) ℤ}
    (hQ : aeval (fun o : Option σ => o.elim g T) Q = 0) (i : σ) :
    aeval (fun o : Option σ => o.elim g T) (pderiv (some i) Q) =
      -(aeval (fun o : Option σ => o.elim g T) (pderiv none Q) * D i g) := by
  have h := deriv_eq_of_mvpoly_poly_lem_214 (D i) (fun o : Option σ => o.elim g T) Q
  rw [hQ, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  linear_combination -h

theorem deriv_eq_zero_of_mvpoly_poly_lem_60 {σ V : Type} {φ : σ → V} {v : V} (core_arithmetic_eq_lem_15176 : v ∉ Set.range φ) (Q : MvPolynomial σ ℤ) :
    pderiv v (rename φ Q) = 0 := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have : φ i ≠ v := fun h => core_arithmetic_eq_lem_15176 ⟨i, h⟩
    simp [hp, pderiv_X, this]

theorem deriv_sum_eq_of_mvpoly_poly_lem_134 {σ V K : Type} [Fintype σ] [Fintype V] [CommRing K] {φ : σ → V}
    (hφ : Function.Injective φ) (c x : V → K) (Q : MvPolynomial σ ℤ) :
    ∑ v, c v * aeval x (pderiv v (rename φ Q)) = ∑ i, c (φ i) * aeval (x ∘ φ) (pderiv i Q) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun v core_arithmetic_eq_lem_15176 => ?_) (fun i => ?_)).symm
  · rw [deriv_eq_zero_of_mvpoly_poly_lem_60 core_arithmetic_eq_lem_15176, map_zero, mul_zero]
  · rw [pderiv_rename hφ, aeval_rename]


theorem polynomial_rings_le_lem_1748 {X : ℕ} (hX : 2 ≤ X) (L : ℕ) : 1 + X ^ size L ≤ X ^ size (L + 1) := by
  have h2 : 2 ≤ size L := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow))
  have h1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  calc 1 + X ^ size L ≤ X ^ size L * X := by nlinarith
    _ = X ^ (size L + 1) := (pow_succ _ _).symm
    _ ≤ X ^ size (L + 1) := Nat.pow_le_pow_right (by omega) (by rw [polynomial_rings_le_lem_1286]; nlinarith)

theorem polynomial_rings_le_lem_1932 (L : ℕ) : 1 ≤ size L := Nat.one_le_two_pow

theorem card_le_of_matrix_lem_2 {a s : ℕ} {ι : Type} [Fintype ι] (hsa : s ≤ a) (hι : card ι ≤ 2 ^ a) :
    card (Option (Fin s ⊕ ι)) ≤ 2 ^ (a + 2) := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  rw [pow_add]
  omega

def mvpolyPolyDerivDef_2 {s : ℕ} {ι : Type} (l : ι) (o : Option (Fin s)) : Option (Fin s ⊕ ι) := some (o.elim (Sum.inr l) Sum.inl)

theorem mvpoly_poly_inj_le_lem_10 {s : ℕ} {ι : Type} (l : ι) : Function.Injective (mvpolyPolyDerivDef_2 (s := s) l) := by
  rintro (_ | j) (_ | j') h <;> simp_all [mvpolyPolyDerivDef_2]

theorem deriv_sum_eq_of_mvpoly_poly_lem_44 {s : ℕ} {ι K : Type} [Fintype ι] [CommRing K] (l : ι) (c x : Option (Fin s ⊕ ι) → K)
    (Q : MvPolynomial (Option (Fin s)) ℤ) :
    ∑ v, c v * aeval x (pderiv v (rename (mvpolyPolyDerivDef_2 l) Q)) = c (some (Sum.inr l)) * aeval (x ∘ mvpolyPolyDerivDef_2 l) (pderiv none Q) +
      ∑ j, c (some (Sum.inl j)) * aeval (x ∘ mvpolyPolyDerivDef_2 l) (pderiv (some j) Q) := by
  rw [deriv_sum_eq_of_mvpoly_poly_lem_134 (mvpoly_poly_inj_le_lem_10 l), Fintype.sum_option]
  rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_706 (h_step_hyp_35400 : IsMvpolyPolyLePred82) {a X L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {T : Fin s → K} {y : ι → K} (hT : AlgebraicIndependent ℚ T) (hsa : s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X)
    (hι : card ι ≤ 2 ^ a) (hy : ∀ l, Sized2 X L T (y l)) (P : MvPolynomial ι ℤ) (hP : ConvexMeasurePermNs X (size L) P) :
    Sized2 X (L + sumDef_256 a 1) T (aeval y P) := by
  classical
  choose Q hQs h_ne_zero_hyp_604 h_step_hyp_9322 using fun l => mvpoly_poly_deriv_ne_zero_lem_2 hT hX (hy l)
  set x : Option (Fin s ⊕ ι) → K := fun v => v.elim (aeval y P) (Sum.elim T y)
  have hxe : ∀ l, x ∘ mvpolyPolyDerivDef_2 l = fun o => o.elim (y l) T := fun l => by
    funext o; cases o <;> rfl
  set ψ : ι → Option (Fin s ⊕ ι) := fun l => some (Sum.inr l)
  have hψ : Function.Injective ψ := fun l l' h => by simpa [ψ] using h
  set ρ : Option (Fin s ⊕ ι) → MvPolynomial (Option (Fin s ⊕ ι)) ℤ :=
    fun v => v.elim (MvPolynomial.X none - rename ψ P) (Sum.elim (fun _ => 0) fun l => rename (mvpolyPolyDerivDef_2 l) (Q l))
   
  set U : Finset (Option (Fin s ⊕ ι)) := Finset.univ.image fun j => some (Sum.inl j)
  have hρ : ∀ v, ConvexMeasurePermNs X (size (L + 1)) (ρ v) := by
    rintro (_ | j | l)
    · have hr := polynomial_rings_prop_of_mvpoly_poly_lem_816 hP hψ
      refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
      · rw [totalDegree_X]; exact polynomial_rings_le_lem_1932 _
      · exact hr.1.trans (polynomial_rings_le_lem_1326 (Nat.le_succ L))
      · show mvpolyPolySuppDef_48 (MvPolynomial.X none - rename ψ P) ≤ _
        rw [sub_eq_add_neg]
        refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
        rw [mvpoly_poly_supp_le_lem_90, MvPolynomial.X, mvpoly_poly_supp_eq_zero_lem_6]
        exact (Nat.add_le_add_left hr.2 _).trans (polynomial_rings_le_lem_1748 hX L)
    · exact matrix_eq_lem_14 _ _
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_816 (hQs l) (mvpoly_poly_inj_le_lem_10 l)
  have h_step_hyp_34730 : IsMvpolyPolyPropPred238 U ρ x := by
    refine ⟨fun v _ => ?_, fun c hc0 hc => ?_⟩
    · rcases v with _ | j | l
      · have h_step_hyp_36518 : x ∘ ψ = y := rfl
        show aeval x (MvPolynomial.X none - rename ψ P) = 0
        rw [map_sub, aeval_X, aeval_rename, h_step_hyp_36518]
        exact sub_self _
      · show aeval x 0 = 0
        exact map_zero _
      · show aeval x (rename (mvpolyPolyDerivDef_2 l) (Q l)) = 0
        rw [aeval_rename, hxe]
        exact h_ne_zero_hyp_604 l
    · have hinl : ∀ j, c (some (Sum.inl j)) = 0 := fun j =>
        hc0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hinr : ∀ l, c (some (Sum.inr l)) = 0 := by
        intro l
        have h := hc (some (Sum.inr l)) (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (rename (mvpolyPolyDerivDef_2 l) (Q l))) = 0 at h
        rw [deriv_sum_eq_of_mvpoly_poly_lem_44, hxe] at h
        simp only [hinl, zero_mul, Finset.sum_const_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (h_step_hyp_9322 l)
      have hnone : c none = 0 := by
        have h := hc none (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (MvPolynomial.X none - rename ψ P)) = 0 at h
        simp only [map_sub, mul_sub, Finset.sum_sub_distrib] at h
        rw [deriv_sum_eq_of_mvpoly_poly_lem_134 hψ] at h
        simp only [ψ, hinr, zero_mul, Finset.sum_const_zero, sub_zero, pderiv_X, Pi.single_apply] at h
        simpa using h
      funext v
      rcases v with _ | j | l
      · exact hnone
      · exact hinl j
      · exact hinr l
  have hS := h_step_hyp_35400 a X (L + 1) K (Option (Fin s ⊕ ι)) U ρ (MvPolynomial.X none) x (card_le_of_matrix_lem_2 hsa hι) (by omega) hX hρ
    (mvpoly_poly_prop_lem_158 (by omega) (polynomial_rings_le_lem_1932 _) none) h_step_hyp_34730
  rw [aeval_X] at hS
  have hS' := polynomial_rings_prop_lem_818 U x (g := fun j : Fin s => some (Sum.inl j))
    (fun v core_arithmetic_eq_lem_15176 => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp core_arithmetic_eq_lem_15176; exact ⟨j, rfl⟩) hS
  refine polynomial_rings_prop_lem_1226 (by omega) ?_ hS'
  simp only [sumDef_256, pow_one]
  omega

theorem polynomial_rings_prop_lem_1834 (h_step_hyp_15350 : AbelianHeightsStruct214) (h_step_hyp_15928 : MatrixLinearNs2526.PolynomialRingsStruct226) (h_step_hyp_35400 : IsMvpolyPolyLePred82) {a X L s : ℕ}
    {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K} {y : ι → K} (hT : IsTranscendenceBasis ℚ T)
    (hsa : s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, Sized2 X L T (y l)) {f : K}
    (hf : Sized2 X L T f) (hyi : AlgebraicIndependent ℚ y) (matrix_eq_lem_2288 : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f) :
    Sized2 X (L + sumDef_256 a 1) y f := by
  classical
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y ∪ Set.range T)) K :=
    AlgebraicIndependent.matroid_spanning_iff.mp
      ((AlgebraicIndependent.matroid_spanning_iff.mpr hT.isAlgebraic).superset Set.subset_union_right
        (Set.subset_univ _))
  obtain ⟨u, h_step_hyp_306, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (Set.range y)
    (Set.range y ∪ Set.range T) Set.subset_union_left hyi.to_subtype_range
  set B : Set (Fin s) := {j | T j ∈ u ∧ T j ∉ Set.range y}
  set w : B → K := fun b => T b
  have hginj : Function.Injective (Sum.elim w y) :=
    Function.Injective.sumElim (hT.1.injective.comp Subtype.val_injective) hyi.injective
      fun b l h => b.2.2 ⟨l, h.symm⟩
  have hrange : Set.range (Sum.elim w y) = u := by
    rw [Set.Sum.elim_range]
    ext z
    constructor
    · rintro (⟨b, rfl⟩ | ⟨l, rfl⟩)
      · exact b.2.1
      · exact h_step_hyp_306 ⟨l, rfl⟩
    · intro hz
      by_cases hzy : z ∈ Set.range y
      · exact Or.inr hzy
      · rcases hut hz with h | ⟨j, rfl⟩
        · exact absurd h hzy
        · exact Or.inl ⟨⟨j, hz, hzy⟩, rfl⟩
  have hbasis : IsTranscendenceBasis ℚ (Sum.elim w y) := (isTranscendenceBasis_subtype_range hginj).1 (hrange ▸ hu)
  have h_step_hyp_24332 : card B + card ι = s := by
    have h := hbasis.cardinalMk_eq hT
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin] at h
    exact_mod_cast h
  have h_step_hyp_40406 : card {j // j ∉ B} = card ι := by
    have h1 := Fintype.card_subtype_compl (p := (· ∈ B))
    have h2 : card {j // j ∈ B} = card B := Fintype.card_congr (Equiv.refl _)
    rw [Fintype.card_fin] at h1
    omega
  have e : {j // j ∉ B} ≃ ι := Fintype.equivOfCardEq h_step_hyp_40406
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  have hgbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (Sum.elim w y) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hbasis
  obtain ⟨D, -, hD⟩ := h_step_hyp_15350 K ⊥ s T hbot
  choose Q hQs h_ne_zero_hyp_604 h_step_hyp_9322 using fun l => mvpoly_poly_deriv_ne_zero_lem_2 hT.1 hX (hy l)
  obtain ⟨CoreArithmeticNs2378, h_step_hyp_3746, h_step_hyp_53176, h_step_hyp_37964⟩ := mvpoly_poly_deriv_ne_zero_lem_2 hT.1 hX hf
  set x : Option (Fin s ⊕ ι) → K := fun v => v.elim f (Sum.elim T y)
  have hxe : ∀ l, x ∘ mvpolyPolyDerivDef_2 l = fun o => o.elim (y l) T := fun l => by
    funext o; cases o <;> rfl
  have hφ : Function.Injective (Option.map (Sum.inl : Fin s → Fin s ⊕ ι)) := Option.map_injective Sum.inl_injective
  have hxf : x ∘ Option.map Sum.inl = fun o => o.elim f T := by
    funext o; cases o <;> rfl
  set ρ : Option (Fin s ⊕ ι) → MvPolynomial (Option (Fin s ⊕ ι)) ℤ := fun v => v.elim (rename (Option.map Sum.inl) CoreArithmeticNs2378)
    (Sum.elim (fun j => if h : j ∈ B then 0 else rename (mvpolyPolyDerivDef_2 (e ⟨j, h⟩)) (Q (e ⟨j, h⟩))) fun _ => 0)
  set U : Finset (Option (Fin s ⊕ ι)) :=
    Finset.univ.filter fun v => v.elim False (Sum.elim (fun j => j ∈ B) fun _ => True)
  have hρ : ∀ v, ConvexMeasurePermNs X (size (L + 1)) (ρ v) := by
    rintro (_ | j | l)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_816 h_step_hyp_3746 hφ
    · show ConvexMeasurePermNs X _ (if h : j ∈ B then 0 else _)
      split_ifs
      · exact matrix_eq_lem_14 _ _
      · exact polynomial_rings_prop_of_mvpoly_poly_lem_816 (hQs _) (mvpoly_poly_inj_le_lem_10 _)
    · exact matrix_eq_lem_14 _ _
  have h_step_hyp_1142 : ∀ j (hj : j ∉ B), ρ (some (Sum.inl j)) = rename (mvpolyPolyDerivDef_2 (e ⟨j, hj⟩)) (Q (e ⟨j, hj⟩)) := fun j hj => by
    simp [ρ, hj]
  have h_step_hyp_34730 : IsMvpolyPolyPropPred238 U ρ x := by
    refine ⟨fun v _ => ?_, fun c hc0 hc => ?_⟩
    · rcases v with _ | j | l
      · show aeval x (rename (Option.map Sum.inl) CoreArithmeticNs2378) = 0
        rw [aeval_rename, hxf]
        exact h_step_hyp_53176
      · by_cases hj : j ∈ B
        · simp [ρ, hj]
        · rw [h_step_hyp_1142 j hj, aeval_rename, hxe]
          exact h_ne_zero_hyp_604 _
      · show aeval x 0 = 0
        exact map_zero _
    · have hinr : ∀ l, c (some (Sum.inr l)) = 0 := fun l => hc0 _ (by simp [U])
      have h_mem_hyp_1890 : ∀ j ∈ B, c (some (Sum.inl j)) = 0 := fun j hj => hc0 _ (by simp [U, hj])
      have artin_galois_le_lem_3434 : ∀ l, ∑ j, c (some (Sum.inl j)) * D j (y l) = 0 := by
        intro l
        obtain ⟨⟨j, hj⟩, rfl⟩ := e.surjective l
        have h := hc (some (Sum.inl j)) (by simp [U, hj])
        rw [h_step_hyp_1142 j hj, deriv_sum_eq_of_mvpoly_poly_lem_44, hxe, hinr, zero_mul, zero_add] at h
        simp only [deriv_eq_of_mvpoly_poly_lem_110 D hD (h_ne_zero_hyp_604 _)] at h
        have h2 : -aeval (fun o : Option (Fin s) => o.elim (y (e ⟨j, hj⟩)) T) (pderiv none (Q (e ⟨j, hj⟩))) *
            ∑ j', c (some (Sum.inl j')) * D j' (y (e ⟨j, hj⟩)) = 0 := by
          rw [Finset.mul_sum, ← h]
          exact Finset.sum_congr rfl fun j' _ => by ring
        exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (h_step_hyp_9322 _))
      set d : Derivation ℚ K K := ∑ j, c (some (Sum.inl j)) • D j
      have hd : ∀ z, d z = ∑ j, c (some (Sum.inl j)) * D j z := fun z => by
        simp [d]
      have core_arithmetic_exists_lem_828 : d = 0 := by
        refine h_step_hyp_15928 K ⊥ K (B ⊕ ι) (Sum.elim w y) hgbot d (fun z hz => ?_) (fun i => ?_)
        · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
          exact d.map_algebraMap q
        · rcases i with b | l
          · show d (T b) = 0
            rw [hd]
            simp [hD, h_mem_hyp_1890 b.1 b.2]
          · exact (hd _).trans (artin_galois_le_lem_3434 l)
      have hinl : ∀ j, c (some (Sum.inl j)) = 0 := by
        intro j
        have h := hd (T j)
        rw [core_arithmetic_exists_lem_828] at h
        simp [hD] at h
        exact h.symm
      have hnone : c none = 0 := by
        have h := hc none (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (rename (Option.map Sum.inl) CoreArithmeticNs2378)) = 0 at h
        rw [deriv_sum_eq_of_mvpoly_poly_lem_134 hφ, Fintype.sum_option, hxf] at h
        simp only [Option.map_none, Option.map_some, hinl, zero_mul, Finset.sum_const_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h_step_hyp_37964
      funext v
      rcases v with _ | j | l
      · exact hnone
      · exact hinl j
      · exact hinr l
  have hS := h_step_hyp_35400 a X (L + 1) K (Option (Fin s ⊕ ι)) U ρ (MvPolynomial.X none) x (card_le_of_matrix_lem_2 hsa hι) (by omega) hX hρ
    (mvpoly_poly_prop_lem_158 (by omega) (polynomial_rings_le_lem_1932 _) none) h_step_hyp_34730
  rw [aeval_X] at hS
  have hS' := polynomial_rings_prop_lem_818 U x (g := Sum.elim (fun b : B => some (Sum.inl b.1)) fun l => some (Sum.inr l))
    (fun v core_arithmetic_eq_lem_15176 => by
      rcases v with _ | j | l
      · simp [U] at core_arithmetic_eq_lem_15176
      · exact ⟨Sum.inl ⟨j, by simpa [U] using core_arithmetic_eq_lem_15176⟩, rfl⟩
      · exact ⟨Sum.inr l, rfl⟩) hS
  have hxg : x ∘ Sum.elim (fun b : B => some (Sum.inl b.1)) (fun l => some (Sum.inr l)) = Sum.elim w y := by
    funext i; rcases i with b | l <;> rfl
  rw [hxg] at hS'
  set R := Algebra.adjoin ℚ (Set.range y)
  have h_step_hyp_28538 : AlgebraicIndependent R w := (AlgebraicIndependent.sumElim_iff.mp hbasis.1).2
  have : Algebra.IsAlgebraic R (Algebra.adjoin R {f}) :=
    (Subalgebra.isAlgebraic_iff _).mp (Algebra.isAlgebraic_adjoin_singleton_iff.mpr matrix_eq_lem_2288)
  have h_step_hyp_60128 : AlgebraicIndependent (Algebra.adjoin R {f}) w := h_step_hyp_28538.extendScalars _
  have hT' := polynomial_rings_prop_lem_1492 h_step_hyp_60128
    (fun o => o.elim ⟨f, Algebra.self_mem_adjoin_singleton R f⟩
      fun l => algebraMap R _ ⟨y l, Algebra.subset_adjoin ⟨l, rfl⟩⟩)
    (by rintro (_ | l) <;> rfl) hS'
  refine polynomial_rings_prop_lem_1226 (by omega) ?_ hT'
  simp only [sumDef_256, pow_one]
  omega

end PolynomialRingsNs926

theorem polynomial_rings_eq_lem_3578 : PolynomialRingsNs926 := by
  intro h_step_hyp_15350 h_step_hyp_15928 h_step_hyp_35400 a X L s K ι _ _ _ T y hT hsa h_lt_hyp_154 hX hι hy
  exact ⟨fun P hP => PolynomialRingsNs926.polynomial_rings_prop_of_mvpoly_poly_lem_706 h_step_hyp_35400 hT.1 hsa h_lt_hyp_154 hX hι hy P hP,
    fun f hf hyi matrix_eq_lem_2288 => PolynomialRingsNs926.polynomial_rings_prop_lem_1834 h_step_hyp_15350 h_step_hyp_15928 h_step_hyp_35400 hT hsa h_lt_hyp_154 hX hι hy hf hyi matrix_eq_lem_2288⟩

end Arithmetic2.V.SharpForm
