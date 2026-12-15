module
public import Proofs.PolynomialRings.PolynomialRingsNs70CutOutIn
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs70
open AbcStatement NumberField MvPolynomial Module
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs polynomial_rings_lt_lem_240 mvpolyPolySuppDef_48 sum_le_of_mvpoly_poly_lem_54 mvpoly_poly_le_lem_272 mvpoly_poly_supp_eq_zero_lem_6 polynomial_rings_le_lem_1352)

private theorem core_arithmetic_le_lem_6308 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs 2 a P) (hab : a ≤ b) :
    ConvexMeasurePermNs 2 b P :=
  (polynomial_rings_lt_lem_240 σ 2 a b P 0 le_rfl).1 h hab

private theorem deriv_eq_of_mvpoly_poly_lem_32 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs 2 b P) (l : List σ) :
    ConvexMeasurePermNs 2 (2 ^ l.length * b) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    have := (polynomial_rings_lt_lem_240 σ 2 0 (2 ^ l.length * b) _ 0 le_rfl).2.2.2.2.1 i ih
    simpa [List.foldr, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_816 {σ τ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs 2 b P) {f : σ → τ}
    (hf : Function.Injective f) : ConvexMeasurePermNs 2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : mvpolyPolySuppDef_48 (rename f P) = mvpolyPolySuppDef_48 P := by
    unfold mvpolyPolySuppDef_48
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

private theorem coeff_prop_of_mvpoly_poly_lem_32 {α β : Type} {b : ℕ} {P : MvPolynomial (α ⊕ β) ℤ} (hP : ConvexMeasurePermNs 2 b P)
    (m : α →₀ ℕ) : ConvexMeasurePermNs 2 b ((sumAlgEquiv ℤ α β P).coeff m) := by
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
  · have hn' : m.sumElim n ∈ P.support := by rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
    exact (IsPolyCoeffNatDegLePred6 n).trans ((le_totalDegree hn').trans hP.1)
  · refine le_trans ?_ hP.2
    unfold mvpolyPolySuppDef_48
    rw [Finset.sum_congr rfl fun n _ => by rw [hc n]]
    rw [← Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun x _ y _ hxy => hinj hxy]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun n hn => ?_)
    rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn

private theorem sum_prop_of_witt_mvpoly_lem {G G' : ℕ → ℕ} (hG : Lift G G') {g k b i : ℕ} (hk : k ≤ b) (hb : b ≤ G^[i] g)
    (hi : i ≤ 96) : 2 ^ k * b ≤ G' g := by
  have h1 : 2 ^ k ≤ G^[i + 1] g := (Nat.pow_le_pow_right (by norm_num) hk).trans (hG.1.core_arithmetic_le_lem_770 hb)
  have h2 : b ≤ G^[i + 1] g := hG.1.up hb (Nat.le_succ i)
  exact hG.le (hG.1.tensor_liouville_le_lem_8 h1 h2) (by omega)

private theorem mvpoly_poly_deriv_eq_lem_226 {α β F : Type} [CommRing F] (c : α → F) (i : β) (P : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) (pderiv (Sum.inr i) P) =
      pderiv i (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]

private theorem mvpoly_poly_deriv_eq_lem_142 {α β F : Type} [CommRing F] (c : α → F) (l : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
      l.foldr (fun i Q => pderiv i Q) (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldr]; rw [mvpoly_poly_deriv_eq_lem_226, ih]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_554 {α α' β β' F : Type} [CommRing F] (c : α' → F) (f : α → α') (g : β → β')
    (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α' ⊕ β' → MvPolynomial β' F) (rename (Sum.map f g) Q) =
      rename g (aeval (Sum.elim (fun a => C (c (f a))) X : α ⊕ β → MvPolynomial β F) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with a | b <;> simp [hp]

private theorem mvpoly_poly_eq_lem_1168 {α β F : Type} [Field F] (c : α → F) (t : β → F) (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval t (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) Q) = aeval (Sum.elim c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem mvpoly_poly_eq_lem_2226 {α β F : Type} [CommRing F] (c : α → F) (P : MvPolynomial (α ⊕ β) ℤ) :
    map (aeval c : MvPolynomial α ℤ →ₐ[ℤ] F).toRingHom (sumAlgEquiv ℤ β α (rename Sum.swap P)) =
      aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem tot_deg_le_of_mvpoly_poly_lem_124 {α β F : Type} [CommRing F] (f : α → MvPolynomial β F)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial α ℤ) : (aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simp only [mul_one]
  exact le_totalDegree hm

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_30 (h_eq_hyp_4572 : CutOutInWeight) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [DecidableEq σ] [Field F] [CharZero F] {S : MatrixLinearStateNs σ} {c : S.γ → F} {t : σ → F} (hS : S.PolynomialRingsNs10 g)
    (h_le_hyp_8720 : S.ArtinGaloisNs1958 c t) (H : MvPolynomial (S.U ⊕ S.T) ℤ) (h_step_hyp_60686 : Bounded2 g H) (h_eq_hyp_7448 : aeval (S.ncard_supp_eq_zero_of_lin_indep_lem c t) H = 0)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H ≠ 0) :
    ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G' g) ∧ S'.ArtinGaloisNs1958 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      S'.T.card < S.T.card := by
  set μ := aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H with h_step_hyp_50600
  obtain ⟨l, j, hl, hE⟩ := h_eq_hyp_4572 σ F F S.T (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) t μ h_le_hyp_8720.2
    (by rw [Algebra.algebraMap_self, map_id]; exact hμ) (by rw [h_step_hyp_50600, mvpoly_poly_eq_lem_1168]; exact h_eq_hyp_7448)
  have hl' : l.length ≤ g := hl.trans ((tot_deg_le_of_mvpoly_poly_lem_124 _ (fun i => by
    rcases i with a | b
    · simp
    · simp [totalDegree_X]) H).trans h_step_hyp_60686.1)
  have val_fld_2938 : g ≤ G^[1] g := hG.1.core_arithmetic_le_lem_262 1 g
  refine ⟨MatrixLinearStateNs.mk S.γ S.U S.H (S.T.erase j) (Function.update S.R j (rename (Sum.map Subtype.val Subtype.val)
      (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H))), c, ⟨?_, ?_, ?_⟩, ⟨h_le_hyp_8720.1, ?_⟩, fun j' => ⟨j', rfl⟩,
    Finset.card_erase_lt_of_mem j.2⟩
  · exact hS.1.trans (hG.le val_fld_2938 (by norm_num))
  · exact fun i => core_arithmetic_le_lem_6308 (hS.2.1 i) (hG.le val_fld_2938 (by norm_num))
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := deriv_eq_of_mvpoly_poly_lem_32 h_step_hyp_60686 (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine core_arithmetic_le_lem_6308 (polynomial_rings_prop_of_mvpoly_poly_lem_816 hd ?_) (sum_prop_of_witt_mvpoly_lem hG hl' val_fld_2938 (by norm_num))
      exact Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
    · simp only [Function.update_of_ne hi]
      exact core_arithmetic_le_lem_6308 (hS.2.2 i) (hG.le val_fld_2938 (by norm_num))
  · have h_eq_hyp_9734 : (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (Function.update S.R j
        (rename (Sum.map Subtype.val Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i) :
          MvPolynomial σ F)) = Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
            (rename Subtype.val (l.foldr (fun i P => pderiv i P) μ)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_554, mvpoly_poly_deriv_eq_lem_142]
      · simp only [Function.update_of_ne hi]
    exact h_eq_hyp_9734 ▸ hE

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_84 (h_eq_hyp_4572 : CutOutInWeight) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [Field F] [CharZero F] {S : MatrixLinearStateNs σ} {c : S.γ → F} {t : σ → F} (hS : S.PolynomialRingsNs10 g) (h_le_hyp_8720 : S.ArtinGaloisNs1958 c t)
    (H : MvPolynomial (S.U ⊕ S.T) ℤ) (h_ne_zero_hyp_280 : H ≠ 0) (h_step_hyp_60686 : Bounded2 g H)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H = 0) :
    ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G' g) ∧ S'.ArtinGaloisNs1958 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      S'.T = S.T ∧ S'.U.card < S.U.card := by
  classical
  have h_step_hyp_4904 : sumAlgEquiv ℤ S.T S.U (rename Sum.swap H) ≠ 0 := by
    have h1 := (rename_injective (R := ℤ) _ Sum.swap_leftInverse.injective).ne h_ne_zero_hyp_280
    rw [map_zero] at h1
    exact fun h => h1 ((sumAlgEquiv ℤ S.T S.U).injective (h.trans (map_zero _).symm))
  obtain ⟨α, hα⟩ := ne_zero_iff.mp h_step_hyp_4904
  set h := (sumAlgEquiv ℤ S.T S.U (rename Sum.swap H)).coeff α with h_step_hyp_50860
  have h_step_hyp_32836 : ConvexMeasurePermNs 2 g h :=
    coeff_prop_of_mvpoly_poly_lem_32 (polynomial_rings_prop_of_mvpoly_poly_lem_816 h_step_hyp_60686 Sum.swap_leftInverse.injective) α
  have zmodDef_48 : aeval (fun u : S.U => c u) h = 0 := by
    have := congrArg (fun p => p.coeff α) (mvpoly_poly_eq_lem_2226 (fun u : S.U => c u) H)
    rw [coeff_map, hμ] at this
    simpa using this
  obtain ⟨l, j, hl, hE⟩ := h_eq_hyp_4572 S.γ ℤ F S.U S.H c h h_le_hyp_8720.1
    (fun h0 => hα ((map_injective _ (RingHom.injective_int (algebraMap ℤ F))) (h0.trans (map_zero _).symm)))
    zmodDef_48
  have val_fld_2938 : g ≤ G^[1] g := hG.1.core_arithmetic_le_lem_262 1 g
  refine ⟨MatrixLinearStateNs.mk S.γ (S.U.erase j) (Function.update S.H j (rename Subtype.val (l.foldr (fun i P => pderiv i P) h)))
    S.T S.R, c, ⟨?_, ?_, ?_⟩, ⟨hE, h_le_hyp_8720.2⟩, fun j' => ⟨j', rfl⟩, rfl, Finset.card_erase_lt_of_mem j.2⟩
  · exact hS.1.trans (hG.le val_fld_2938 (by norm_num))
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      exact core_arithmetic_le_lem_6308 (polynomial_rings_prop_of_mvpoly_poly_lem_816 (deriv_eq_of_mvpoly_poly_lem_32 h_step_hyp_32836 l) Subtype.val_injective)
        (sum_prop_of_witt_mvpoly_lem hG (hl.trans h_step_hyp_32836.1) val_fld_2938 (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact core_arithmetic_le_lem_6308 (hS.2.1 i) (hG.le val_fld_2938 (by norm_num))
  · exact fun i => core_arithmetic_le_lem_6308 (hS.2.2 i) (hG.le val_fld_2938 (by norm_num))

private theorem abelian_heights_eq_of_mvpoly_poly_lem_58 {γ E F : Type} [Fintype γ] [Fintype E] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (h : IsMvpolyPolyPropPred238 U H c) (d : E → F) :
    IsMvpolyPolyPropPred238 (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) 0) (Sum.elim c d) := by
  classical
  refine ⟨fun i hi => ?_, fun v core_arithmetic_eq_lem_15176 hrel => ?_⟩
  · rcases i with j | e
    · simp only [Finset.inl_mem_disjSum] at hi
      simpa [aeval_rename] using h.1 j hi
    · simp at hi
  · have hw : (fun j => v (Sum.inl j)) = 0 := h.2 _ (fun l hl => core_arithmetic_eq_lem_15176 _ (by simpa using hl)) fun j hj => by
      have := hrel (Sum.inl j) (by simpa using hj)
      rw [Fintype.sum_sum_type] at this
      simpa [pderiv_rename Sum.inl_injective, aeval_rename, core_arithmetic_eq_lem_15176] using this
    funext l
    rcases l with j | e
    · exact congrFun hw j
    · exact core_arithmetic_eq_lem_15176 _ (by simp)

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_118 (h_eq_hyp_4572 : CutOutInWeight) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [DecidableEq σ] [Field F] [NumberField F] {S : MatrixLinearStateNs σ} {c : S.γ → F} {t : σ → F} (hσ : Fintype.card σ ≤ g)
    (hS : S.PolynomialRingsNs10 g) (h_le_hyp_8720 : S.ArtinGaloisNs1958 c t) (r : ℝ) (P : MvPolynomial S.T F) (hP0 : P ≠ 0) (h_eq_hyp_4996 : P.totalDegree ≤ g)
    (h_step_hyp_40060 : ∀ α, ht (P.coeff α) ≤ r) (h_step_hyp_29500 : eval (fun i : S.T => t i) P = 0) :
    ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G' g) ∧ S'.ArtinGaloisNs1958 c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
      S'.T.card < S.T.card := by
  classical
  let E := S.T → Fin (g + 1)
  let dec : E → S.T →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  let code : (S.T →₀ ℕ) → E := fun m i => ⟨min (m i) g, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hdc : ∀ m ∈ P.support, dec (code m) = m := fun m hm => by
    ext i
    simp only [dec, code, Finsupp.coe_equivFunOnFinite_symm]
    exact min_eq_left ((polynomial_rings_le_lem_1352 m i).trans ((le_totalDegree hm).trans h_eq_hyp_4996))
  let d : E → F := fun e => P.coeff (dec e)
  let ArtinGaloisNs1088 : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ :=
    ∑ m ∈ P.support, X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1)
  have h_step_hyp_17622 : aeval (Sum.elim (fun a => C (Sum.elim c d a)) X : (S.γ ⊕ E) ⊕ S.T → MvPolynomial S.T F) ArtinGaloisNs1088 = P := by
    conv_rhs => rw [P.as_sum]
    simp only [ArtinGaloisNs1088, map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [d, hdc m hm]
    simp [monomial_eq]
  have h_card_le_hyp_184 : Fintype.card E ≤ G^[2] g := by
    have h1 : Fintype.card E = (g + 1) ^ S.T.card := by simp [E]
    rw [h1]
    refine (Nat.pow_le_pow_right (Nat.succ_pos g) ((Finset.card_le_univ _).trans hσ)).trans ?_
    exact hG.1.artin_galois_le_of_nat_deg_lem (hG.1.artin_galois_le_lem_3310 1 g) (hG.1.core_arithmetic_le_lem_262 1 g)
  have hb₀ : Fintype.card E + (g + 1) ≤ G^[3] g :=
    hG.1.log_le_lem_14 h_card_le_hyp_184 (hG.1.up (hG.1.artin_galois_le_lem_3310 1 g) (by norm_num))
  have h_step_hyp_61456 : ConvexMeasurePermNs 2 (Fintype.card E + (g + 1)) ArtinGaloisNs1088 := by
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inr : S.T → (S.γ ⊕ E) ⊕ S.T) (monomial m (1 : ℤ))).trans
        ((Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.tot_deg_le_lem_126 m 1).trans ((le_totalDegree hm).trans h_eq_hyp_4996))
      rw [totalDegree_X]
      omega
    · refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
      have h_abs_hyp_36 : ∀ m : S.T →₀ ℕ, mvpolyPolySuppDef_48 (X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1) :
          MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ) ≤ 1 := fun m => by
        refine (mvpoly_poly_le_lem_272 _ _).trans ?_
        rw [rename_monomial, mvpoly_poly_supp_eq_zero_lem_6]
        have : mvpolyPolySuppDef_48 (X (Sum.inl (Sum.inr (code m))) : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ) = 1 :=
          mvpoly_poly_supp_eq_zero_lem_6 _ 1
        rw [this]; rfl
      refine (Finset.sum_le_sum fun m _ => h_abs_hyp_36 m).trans ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : P.support.card ≤ Fintype.card E := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card_of_injOn code (fun m _ => Finset.mem_univ _)
          fun m hm m' hm' h => by rw [← hdc m hm, ← hdc m' hm']; exact congrArg dec h
      exact hcard.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  obtain ⟨l, j, hl, hE⟩ := h_eq_hyp_4572 σ F F S.T (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) t P h_le_hyp_8720.2
    (by rw [Algebra.algebraMap_self, map_id]; exact hP0) (by rw [← coe_aeval_eq_eval] at h_step_hyp_29500; exact h_step_hyp_29500)
  have val_fld_2938 : g ≤ G^[1] g := hG.1.core_arithmetic_le_lem_262 1 g
  refine ⟨MatrixLinearStateNs.mk (S.γ ⊕ E) (S.U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (S.H j)) 0) (S.T.erase j)
    (Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
      (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) ArtinGaloisNs1088))), Sum.elim c d,
    ⟨?_, ?_, ?_⟩, ⟨abelian_heights_eq_of_mvpoly_poly_lem_58 h_le_hyp_8720.1 d, ?_⟩, ?_, Finset.card_erase_lt_of_mem j.2⟩
  · rw [Fintype.card_sum]
    exact hG.le (hG.1.log_le_lem_14 (hS.1.trans (hG.1.core_arithmetic_le_lem_262 2 g)) h_card_le_hyp_184) (by norm_num)
  · intro i
    rcases i with i | e
    · exact core_arithmetic_le_lem_6308 (polynomial_rings_prop_of_mvpoly_poly_lem_816 (hS.2.1 i) Sum.inl_injective) (hG.le val_fld_2938 (by norm_num))
    · simp [Bounded2]
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := deriv_eq_of_mvpoly_poly_lem_32 h_step_hyp_61456 (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine core_arithmetic_le_lem_6308 (polynomial_rings_prop_of_mvpoly_poly_lem_816 hd (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩))
        (sum_prop_of_witt_mvpoly_lem hG (hl.trans (h_eq_hyp_4996.trans (by omega))) hb₀ (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact core_arithmetic_le_lem_6308 (polynomial_rings_prop_of_mvpoly_poly_lem_816 (hS.2.2 i) (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩))
        (hG.le val_fld_2938 (by norm_num))
  · have h_eq_hyp_9734 : (fun i => (aeval (Sum.elim (fun j => C (Sum.elim c d j)) X) (Function.update
        (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
          (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) ArtinGaloisNs1088)) i) : MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
          (rename Subtype.val (l.foldr (fun i P => pderiv i P) P)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_554]
        simp only [id_eq]
        rw [mvpoly_poly_deriv_eq_lem_142, h_step_hyp_17622]
      · simp only [Function.update_of_ne hi]
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_554]
        simp
    exact h_eq_hyp_9734 ▸ hE
  · intro j'
    rcases j' with a | e
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (h_step_hyp_40060 _)

theorem polynomial_rings_eq_lem_4770 : IsPolynomialRingsEqPred994 := by
  intro h_eq_hyp_4572 G G' hG g σ F _ _ _ S c t hσ hS h_le_hyp_8720
  classical
  refine ⟨fun ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ => ?_, fun r ⟨P, hP0, h_eq_hyp_4996, h_step_hyp_40060, h_step_hyp_29500⟩ => polynomial_rings_exists_of_mvpoly_poly_lem_118 h_eq_hyp_4572 hG hσ hS h_le_hyp_8720 r P hP0 h_eq_hyp_4996 h_step_hyp_40060 h_step_hyp_29500⟩
  by_cases hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H = 0
  · obtain ⟨S', c', h1, h2, h3, h4, h5⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_84 h_eq_hyp_4572 hG hS h_le_hyp_8720 H h_ne_zero_hyp_280 h_step_hyp_60686 hμ
    exact ⟨S', c', h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · obtain ⟨S', c', h1, h2, h3, h4⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_30 h_eq_hyp_4572 hG hS h_le_hyp_8720 H h_step_hyp_60686 h_eq_hyp_7448 hμ
    exact ⟨S', c', h1, h2, h3, Or.inl h4⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs70
