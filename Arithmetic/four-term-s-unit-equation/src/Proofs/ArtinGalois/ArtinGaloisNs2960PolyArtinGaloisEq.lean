module
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNs2150

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial IntermediateField

namespace ArtinGaloisPolyNs

section Poly
variable {σ : Type}

theorem artin_galois_eq_zero_lem_148 (m : σ →₀ ℕ) (o : σ) : m o ≤ m.sum fun _ e => e := by
  classical
  by_cases h : m o = 0
  · rw [h]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem artin_galois_eq_lem_1954 (m : σ →₀ ℕ) (o : σ) :
    ((m + Finsupp.single o 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem coeff_ne_zero_of_mvpoly_poly_lem_6 {o : σ} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ (pderiv o p).support) :
    p.coeff (m + Finsupp.single o 1) ≠ 0 := by
  intro h0
  apply mem_support_iff.1 hm
  rw [coeff_pderiv, h0, zero_mul]

theorem deriv_supp_iff_of_mvpoly_poly_lem (o : σ) (p : MvPolynomial σ ℤ) : pderiv o p = 0 ↔ ∀ m ∈ p.support, m o = 0 := by
  classical
  constructor
  · intro h m hm
    by_contra hmo
    have hle : Finsupp.single o 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hmo)
    have hc : (pderiv o p).coeff (m - Finsupp.single o 1) = (0 : MvPolynomial σ ℤ).coeff (m - Finsupp.single o 1) := by
      rw [h]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
    have hpos : (((m - Finsupp.single o 1 : σ →₀ ℕ) o : ℕ) : ℤ) + 1 ≠ 0 := by positivity
    exact (mem_support_iff.1 hm) ((mul_eq_zero.1 (hc.trans (by simp))).resolve_right hpos)
  · intro h
    ext m
    have hz : p.coeff (m + Finsupp.single o 1) = 0 := by
      by_contra hc
      have h' := h _ (mem_support_iff.2 hc)
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h'
      omega
    rw [coeff_pderiv, hz, zero_mul]
    simp

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_28 (o : σ) (p : MvPolynomial σ ℤ) (h : pderiv o p ≠ 0) :
    (pderiv o p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv o p).support
    (Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)) (fun s => s.sum fun _ e => e)
  have hle := le_totalDegree (mem_support_iff.2 (coeff_ne_zero_of_mvpoly_poly_lem_6 hm))
  rw [artin_galois_eq_lem_1954] at hle
  rw [totalDegree, hmax]
  exact hle

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 (o : σ) (p : MvPolynomial σ ℤ) : (pderiv o p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv o p = 0
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · have := deriv_tot_deg_le_of_mvpoly_poly_lem_28 o p h
    omega

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_8 (o : σ) (p : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (pderiv o p) ≤ p.totalDegree * mvpolyPolySuppDef_48 p := by
  classical
  unfold mvpolyPolySuppDef_48
  calc ∑ m ∈ (pderiv o p).support, ((pderiv o p).coeff m).natAbs
      ≤ ∑ m ∈ (pderiv o p).support, p.totalDegree * (p.coeff (m + Finsupp.single o 1)).natAbs := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle := le_totalDegree (mem_support_iff.2 (coeff_ne_zero_of_mvpoly_poly_lem_6 hm))
        rw [artin_galois_eq_lem_1954] at hle
        have hmo := artin_galois_eq_zero_lem_148 m o
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        have habs : (((m o : ℕ) : ℤ) + 1).natAbs = m o + 1 := by
          have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ ((m o : ℕ) : ℤ) + 1 by positivity)
          omega
        rw [habs]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = p.totalDegree * ∑ m ∈ (pderiv o p).support, (p.coeff (m + Finsupp.single o 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ p.totalDegree * ∑ m ∈ p.support, (p.coeff m).natAbs := by
        refine Nat.mul_le_mul_left _ ?_
        have mvpoly_poly_coeff_eq_lem_106 := Finset.sum_map (pderiv o p).support (addRightEmbedding (Finsupp.single o 1))
          (fun m => (p.coeff m).natAbs)
        simp only [addRightEmbedding_apply] at mvpoly_poly_coeff_eq_lem_106
        rw [← mvpoly_poly_coeff_eq_lem_106]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        intro m' hm'
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
        exact mem_support_iff.2 (coeff_ne_zero_of_mvpoly_poly_lem_6 hm)

theorem mvpoly_poly_abs_le_lem {X : ℕ} (hX : 2 ≤ X) (c : ℕ) : c + 1 ≤ X ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    nlinarith

def IsMvpolyPolyDerivNeZeroPred2 (l : List σ) (p : MvPolynomial σ ℤ) : MvPolynomial σ ℤ := l.foldr (fun o q => pderiv o q) p

theorem tot_deg_le_of_mvpoly_poly_lem_16 (l : List σ) (p : MvPolynomial σ ℤ) (h : IsMvpolyPolyDerivNeZeroPred2 l p ≠ 0) :
    (IsMvpolyPolyDerivNeZeroPred2 l p).totalDegree + l.length ≤ p.totalDegree ∧
      mvpolyPolySuppDef_48 (IsMvpolyPolyDerivNeZeroPred2 l p) ≤ p.totalDegree ^ l.length * mvpolyPolySuppDef_48 p := by
  induction l with
  | nil => simp [IsMvpolyPolyDerivNeZeroPred2]
  | cons o l ih =>
    have h' : pderiv o (IsMvpolyPolyDerivNeZeroPred2 l p) ≠ 0 := h
    have hq : IsMvpolyPolyDerivNeZeroPred2 l p ≠ 0 := by
      intro h0
      apply h'
      rw [h0, map_zero]
    obtain ⟨h1, h2⟩ := ih hq
    have h3 := deriv_tot_deg_le_of_mvpoly_poly_lem_28 o _ h'
    have h4 := deriv_tot_deg_le_of_mvpoly_poly_lem_8 o (IsMvpolyPolyDerivNeZeroPred2 l p)
    refine ⟨?_, ?_⟩
    · show (pderiv o (IsMvpolyPolyDerivNeZeroPred2 l p)).totalDegree + (l.length + 1) ≤ _
      omega
    · show mvpolyPolySuppDef_48 (pderiv o (IsMvpolyPolyDerivNeZeroPred2 l p)) ≤ p.totalDegree ^ (l.length + 1) * mvpolyPolySuppDef_48 p
      calc mvpolyPolySuppDef_48 (pderiv o (IsMvpolyPolyDerivNeZeroPred2 l p)) ≤ (IsMvpolyPolyDerivNeZeroPred2 l p).totalDegree * mvpolyPolySuppDef_48 (IsMvpolyPolyDerivNeZeroPred2 l p) := h4
        _ ≤ p.totalDegree * (p.totalDegree ^ l.length * mvpolyPolySuppDef_48 p) := Nat.mul_le_mul (by omega) h2
        _ = p.totalDegree ^ (l.length + 1) * mvpolyPolySuppDef_48 p := by ring

theorem artin_galois_prop_of_mvpoly_poly_lem_332 {X c : ℕ} (hX : 2 ≤ X) {p : MvPolynomial σ ℤ} (hp : ConvexMeasurePermNs X c p) (l : List σ)
    (h : IsMvpolyPolyDerivNeZeroPred2 l p ≠ 0) : ConvexMeasurePermNs X (c * c + c) (IsMvpolyPolyDerivNeZeroPred2 l p) := by
  obtain ⟨h1, h2⟩ := tot_deg_le_of_mvpoly_poly_lem_16 l p h
  obtain ⟨hd, hn⟩ := hp
  have hlen : l.length ≤ c := by omega
  refine ⟨by nlinarith, ?_⟩
  have h_subset_hyp_160 := mvpoly_poly_abs_le_lem hX c
  calc mvpolyPolySuppDef_48 (IsMvpolyPolyDerivNeZeroPred2 l p) ≤ p.totalDegree ^ l.length * mvpolyPolySuppDef_48 p := h2
    _ ≤ (c + 1) ^ c * X ^ c := by
        refine Nat.mul_le_mul ?_ hn
        calc p.totalDegree ^ l.length ≤ (c + 1) ^ l.length := Nat.pow_le_pow_left (by omega) _
          _ ≤ (c + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos c) hlen
    _ ≤ (X ^ c) ^ c * X ^ c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h_subset_hyp_160 c)
    _ = X ^ (c * c + c) := by rw [← pow_mul, ← pow_add]

theorem supp_eq_zero_of_mvpoly_poly_lem (o : σ) (p : MvPolynomial σ ℤ) (hp : ∀ m ∈ p.support, m o = 0)
    (l : List σ) : ∀ m ∈ (IsMvpolyPolyDerivNeZeroPred2 l p).support, m o = 0 := by
  induction l with
  | nil => exact hp
  | cons o' l ih =>
    intro m hm
    have hm' : m ∈ (pderiv o' (IsMvpolyPolyDerivNeZeroPred2 l p)).support := hm
    have h := ih _ (mem_support_iff.2 (coeff_ne_zero_of_mvpoly_poly_lem_6 hm'))
    rw [Finsupp.add_apply] at h
    omega

theorem deriv_ne_zero_of_mvpoly_poly_lem_26 {R : Type} [CommRing R] (u : σ → R) (p : MvPolynomial σ ℤ) (hp : p ≠ 0)
    (hu : aeval u p = 0) : ∃ l : List σ, IsMvpolyPolyDerivNeZeroPred2 l p ≠ 0 ∧ aeval u (IsMvpolyPolyDerivNeZeroPred2 l p) = 0 ∧
      ∀ o, aeval u (pderiv o (IsMvpolyPolyDerivNeZeroPred2 l p)) = 0 → pderiv o (IsMvpolyPolyDerivNeZeroPred2 l p) = 0 := by
  classical
  have hex : ∃ n, ∃ l : List σ, IsMvpolyPolyDerivNeZeroPred2 l p ≠ 0 ∧ aeval u (IsMvpolyPolyDerivNeZeroPred2 l p) = 0 ∧
      (IsMvpolyPolyDerivNeZeroPred2 l p).totalDegree = n := ⟨_, [], hp, hu, rfl⟩
  obtain ⟨l, h_ne_zero_hyp_608, hlu, hln⟩ := Nat.find_spec hex
  refine ⟨l, h_ne_zero_hyp_608, hlu, fun o ho => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  have hlt := deriv_tot_deg_le_of_mvpoly_poly_lem_28 o _ coeff_ne_zero_of_val_lem
  exact Nat.find_min hex (m := (pderiv o (IsMvpolyPolyDerivNeZeroPred2 l p)).totalDegree) (by omega) ⟨o :: l, coeff_ne_zero_of_val_lem, ho, rfl⟩

end Poly

section Jacobian

theorem matrix_det_eq_zero_of_mvpoly_poly_lem (zmodDef_324 : CoreArithmeticRingNs) {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    {s : ℕ} (D : Fin s → Derivation ℤ K K) (u : ι → K) (e : Fin s → ι) (he : Function.Injective e)
    (Q : MvPolynomial ι ℤ) (hQ : Q ≠ 0) (h_step_hyp_42156 : aeval u Q = 0)
    (hout : ∀ o, o ∉ Set.range e → pderiv o Q = 0) :
    (Matrix.of fun a i => D i (u (e a))).det = 0 := by
  classical
  obtain ⟨l, h_ne_zero_hyp_608, hlu, artin_galois_exists_of_submodule_matrix_lem⟩ := deriv_ne_zero_of_mvpoly_poly_lem_26 u Q hQ h_step_hyp_42156
  have h_supp_mem_hyp_54 : ∀ o, o ∉ Set.range e → pderiv o (IsMvpolyPolyDerivNeZeroPred2 l Q) = 0 := fun o ho =>
    (deriv_supp_iff_of_mvpoly_poly_lem o _).2 (supp_eq_zero_of_mvpoly_poly_lem o Q ((deriv_supp_iff_of_mvpoly_poly_lem o Q).1 (hout o ho)) l)
  have core_arithmetic_eq_lem_7230 : ∃ a, aeval u (pderiv (e a) (IsMvpolyPolyDerivNeZeroPred2 l Q)) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hz : ∀ o, pderiv o (IsMvpolyPolyDerivNeZeroPred2 l Q) = 0 := by
      intro o
      by_cases ho : o ∈ Set.range e
      · obtain ⟨a, rfl⟩ := ho
        exact artin_galois_exists_of_submodule_matrix_lem _ (hno a)
      · exact h_supp_mem_hyp_54 o ho
    have hsupp : ∀ m ∈ (IsMvpolyPolyDerivNeZeroPred2 l Q).support, m = 0 := fun m hm =>
      Finsupp.ext fun o => (deriv_supp_iff_of_mvpoly_poly_lem o _).1 (hz o) m hm
    have hR : IsMvpolyPolyDerivNeZeroPred2 l Q = C ((IsMvpolyPolyDerivNeZeroPred2 l Q).coeff 0) := by
      rw [← totalDegree_eq_zero_iff_eq_C]
      apply Nat.eq_zero_of_le_zero
      rw [totalDegree]
      apply Finset.sup_le
      intro m hm
      rw [hsupp m hm]
      simp
    have hc0 : (IsMvpolyPolyDerivNeZeroPred2 l Q).coeff 0 ≠ 0 := fun h0 => h_ne_zero_hyp_608 (by rw [hR, h0, map_zero])
    apply hc0
    have h := hlu
    rw [hR, aeval_C, eq_intCast] at h
    exact_mod_cast h
  obtain ⟨a₀, ha₀⟩ := core_arithmetic_eq_lem_7230
  apply Matrix.exists_vecMul_eq_zero_iff.1
  refine ⟨fun a => aeval u (pderiv (e a) (IsMvpolyPolyDerivNeZeroPred2 l Q)), fun h => ha₀ (congrFun h a₀), ?_⟩
  funext i
  have h_step_hyp_41694 := zmodDef_324 K ι (D i) u (IsMvpolyPolyDerivNeZeroPred2 l Q)
  rw [hlu, map_zero] at h_step_hyp_41694
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  calc ∑ a, aeval u (pderiv (e a) (IsMvpolyPolyDerivNeZeroPred2 l Q)) * D i (u (e a))
      = ∑ o ∈ Finset.univ.image e, aeval u (pderiv o (IsMvpolyPolyDerivNeZeroPred2 l Q)) * D i (u o) :=
        by rw [Finset.sum_image fun a _ b _ h => he h]
    _ = ∑ o, aeval u (pderiv o (IsMvpolyPolyDerivNeZeroPred2 l Q)) * D i (u o) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_
        have hno : o ∉ Set.range e := fun ⟨a, ha⟩ => ho (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
        rw [h_supp_mem_hyp_54 o hno, map_zero, zero_mul]
    _ = 0 := h_step_hyp_41694.symm

theorem artin_galois_exists_of_mvpoly_poly_lem_48 (zmodDef_324 : CoreArithmeticRingNs) {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℤ K K) (v : Option (Fin s) → K) (j : Fin s)
    (h1 : (Matrix.of fun a i => D i (v (some a))).det ≠ 0)
    (h2 : (Matrix.of fun a i => D i (Function.update (fun i => v (some i)) j (v none) a)).det ≠ 0)
    {X c : ℕ} (hX : 2 ≤ X) (P₀ : MvPolynomial (Option (Fin s)) ℤ) (hP₀ : P₀ ≠ 0) (hs : ConvexMeasurePermNs X c P₀)
    (core_arithmetic_eq_lem_15176 : aeval v P₀ = 0) :
    ∃ P, ConvexMeasurePermNs X (c * c + c) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0 := by
  classical
  obtain ⟨l, h_ne_zero_hyp_608, hlv, artin_galois_exists_of_submodule_matrix_lem⟩ := deriv_ne_zero_of_mvpoly_poly_lem_26 v P₀ hP₀ core_arithmetic_eq_lem_15176
  refine ⟨_, artin_galois_prop_of_mvpoly_poly_lem_332 hX hs l h_ne_zero_hyp_608, hlv, fun h => h1 ?_, fun h => h2 ?_⟩
  · refine matrix_det_eq_zero_of_mvpoly_poly_lem zmodDef_324 D v some (Option.some_injective _) _ h_ne_zero_hyp_608 hlv fun o ho => ?_
    cases o with
    | none => exact artin_galois_exists_of_submodule_matrix_lem none h
    | some k => exact absurd ⟨k, rfl⟩ ho
  · let e : Fin s → Option (Fin s) := fun k => if k = j then none else some k
    have he : Function.Injective e := by
      intro k k' hk
      simp only [e] at hk
      split_ifs at hk with h₁ h₂ <;> simp_all
    have diff_det_eq_of_matrix_lem_6 := matrix_det_eq_zero_of_mvpoly_poly_lem zmodDef_324 D v e he _ h_ne_zero_hyp_608 hlv fun o ho => by
      cases o with
      | none => exact absurd ⟨j, by simp [e]⟩ ho
      | some k =>
        by_cases hk : k = j
        · subst hk
          exact artin_galois_exists_of_submodule_matrix_lem _ h
        · exact absurd ⟨k, by simp [e, hk]⟩ ho
    convert diff_det_eq_of_matrix_lem_6 using 3
    ext a i
    simp only [Matrix.of_apply, Function.update_apply, e]
    split_ifs <;> rfl

end Jacobian

end ArtinGaloisPolyNs

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
