module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open MvPolynomial IntermediateField

namespace AuxNs2154

section Poly
variable {σ : Type}

theorem sum_le_lem_76 (m : σ →₀ ℕ) (o : σ) : m o ≤ m.sum fun _ e => e := by
  classical
  by_cases h : m o = 0
  · rw [h]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem aux_eq_lem_3248 (m : σ →₀ ℕ) (o : σ) :
    ((m + Finsupp.single o 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem coeff_finsupp_ne_zero_of_mvpoly_lem_2 {o : σ} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ (pderiv o p).support) :
    p.coeff (m + Finsupp.single o 1) ≠ 0 := by
  intro h0
  apply mem_support_iff.1 hm
  rw [coeff_pderiv, h0, zero_mul]

theorem mvpoly_iff_lem_7 (o : σ) (p : MvPolynomial σ ℤ) : pderiv o p = 0 ↔ ∀ m ∈ p.support, m o = 0 := by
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

theorem mvpoly_le_lem_199 (o : σ) (p : MvPolynomial σ ℤ) (h : pderiv o p ≠ 0) :
    (pderiv o p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv o p).support
    (Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)) (fun s => s.sum fun _ e => e)
  have hle := le_totalDegree (mem_support_iff.2 (coeff_finsupp_ne_zero_of_mvpoly_lem_2 hm))
  rw [aux_eq_lem_3248] at hle
  rw [totalDegree, hmax]
  exact hle

theorem aux_sym_6705 (o : σ) (p : MvPolynomial σ ℤ) : (pderiv o p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv o p = 0
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · have := mvpoly_le_lem_199 o p h
    omega

theorem mvpoly_le_lem_128 (o : σ) (p : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (pderiv o p) ≤ p.totalDegree * mvpolyCoeffSumDef_18 p := by
  classical
  unfold mvpolyCoeffSumDef_18
  calc ∑ m ∈ (pderiv o p).support, ((pderiv o p).coeff m).natAbs
      ≤ ∑ m ∈ (pderiv o p).support, p.totalDegree * (p.coeff (m + Finsupp.single o 1)).natAbs := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle := le_totalDegree (mem_support_iff.2 (coeff_finsupp_ne_zero_of_mvpoly_lem_2 hm))
        rw [aux_eq_lem_3248] at hle
        have hmo := sum_le_lem_76 m o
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
        have aux_sym_5060 := Finset.sum_map (pderiv o p).support (addRightEmbedding (Finsupp.single o 1))
          (fun m => (p.coeff m).natAbs)
        simp only [addRightEmbedding_apply] at aux_sym_5060
        rw [← aux_sym_5060]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        intro m' hm'
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
        exact mem_support_iff.2 (coeff_finsupp_ne_zero_of_mvpoly_lem_2 hm)

theorem aux_le_lem_644 {X : ℕ} (hX : 2 ≤ X) (c : ℕ) : c + 1 ≤ X ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    nlinarith

def mvpolyListDef_4 (l : List σ) (p : MvPolynomial σ ℤ) : MvPolynomial σ ℤ := l.foldr (fun o q => pderiv o q) p

theorem mvpoly_le_of_list_lem (l : List σ) (p : MvPolynomial σ ℤ) (h : mvpolyListDef_4 l p ≠ 0) :
    (mvpolyListDef_4 l p).totalDegree + l.length ≤ p.totalDegree ∧
      mvpolyCoeffSumDef_18 (mvpolyListDef_4 l p) ≤ p.totalDegree ^ l.length * mvpolyCoeffSumDef_18 p := by
  induction l with
  | nil => simp [mvpolyListDef_4]
  | cons o l ih =>
    have h' : pderiv o (mvpolyListDef_4 l p) ≠ 0 := h
    have hq : mvpolyListDef_4 l p ≠ 0 := by
      intro h0
      apply h'
      rw [h0, map_zero]
    obtain ⟨h1, h2⟩ := ih hq
    have h3 := mvpoly_le_lem_199 o _ h'
    have h4 := mvpoly_le_lem_128 o (mvpolyListDef_4 l p)
    refine ⟨?_, ?_⟩
    · show (pderiv o (mvpolyListDef_4 l p)).totalDegree + (l.length + 1) ≤ _
      omega
    · show mvpolyCoeffSumDef_18 (pderiv o (mvpolyListDef_4 l p)) ≤ p.totalDegree ^ (l.length + 1) * mvpolyCoeffSumDef_18 p
      calc mvpolyCoeffSumDef_18 (pderiv o (mvpolyListDef_4 l p)) ≤ (mvpolyListDef_4 l p).totalDegree * mvpolyCoeffSumDef_18 (mvpolyListDef_4 l p) := h4
        _ ≤ p.totalDegree * (p.totalDegree ^ l.length * mvpolyCoeffSumDef_18 p) := Nat.mul_le_mul (by omega) h2
        _ = p.totalDegree ^ (l.length + 1) * mvpolyCoeffSumDef_18 p := by ring

theorem of_mvpoly_list_lem {X c : ℕ} (hX : 2 ≤ X) {p : MvPolynomial σ ℤ} (hp : aux_sym_270 X c p) (l : List σ)
    (h : mvpolyListDef_4 l p ≠ 0) : aux_sym_270 X (c * c + c) (mvpolyListDef_4 l p) := by
  obtain ⟨h1, h2⟩ := mvpoly_le_of_list_lem l p h
  obtain ⟨hd, hn⟩ := hp
  have hlen : l.length ≤ c := by omega
  refine ⟨by nlinarith, ?_⟩
  have h_step_31711 := aux_le_lem_644 hX c
  calc mvpolyCoeffSumDef_18 (mvpolyListDef_4 l p) ≤ p.totalDegree ^ l.length * mvpolyCoeffSumDef_18 p := h2
    _ ≤ (c + 1) ^ c * X ^ c := by
        refine Nat.mul_le_mul ?_ hn
        calc p.totalDegree ^ l.length ≤ (c + 1) ^ l.length := Nat.pow_le_pow_left (by omega) _
          _ ≤ (c + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos c) hlen
    _ ≤ (X ^ c) ^ c * X ^ c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h_step_31711 c)
    _ = X ^ (c * c + c) := by rw [← pow_mul, ← pow_add]

theorem eq_zero_of_mvpoly_list_lem (o : σ) (p : MvPolynomial σ ℤ) (hp : ∀ m ∈ p.support, m o = 0)
    (l : List σ) : ∀ m ∈ (mvpolyListDef_4 l p).support, m o = 0 := by
  induction l with
  | nil => exact hp
  | cons o' l ih =>
    intro m hm
    have hm' : m ∈ (pderiv o' (mvpolyListDef_4 l p)).support := hm
    have h := ih _ (mem_support_iff.2 (coeff_finsupp_ne_zero_of_mvpoly_lem_2 hm'))
    rw [Finsupp.add_apply] at h
    omega

theorem mvpoly_list_ne_zero_lem_4 {R : Type} [CommRing R] (u : σ → R) (p : MvPolynomial σ ℤ) (hp : p ≠ 0)
    (hu : aeval u p = 0) : ∃ l : List σ, mvpolyListDef_4 l p ≠ 0 ∧ aeval u (mvpolyListDef_4 l p) = 0 ∧
      ∀ o, aeval u (pderiv o (mvpolyListDef_4 l p)) = 0 → pderiv o (mvpolyListDef_4 l p) = 0 := by
  classical
  have hex : ∃ n, ∃ l : List σ, mvpolyListDef_4 l p ≠ 0 ∧ aeval u (mvpolyListDef_4 l p) = 0 ∧
      (mvpolyListDef_4 l p).totalDegree = n := ⟨_, [], hp, hu, rfl⟩
  obtain ⟨l, h_step_17229, hlu, hln⟩ := Nat.find_spec hex
  refine ⟨l, h_step_17229, hlu, fun o ho => ?_⟩
  by_contra aux_sym_8036
  have hlt := mvpoly_le_lem_199 o _ aux_sym_8036
  exact Nat.find_min hex (m := (pderiv o (mvpolyListDef_4 l p)).totalDegree) (by omega) ⟨o :: l, aux_sym_8036, ho, rfl⟩

end Poly

section Jacobian

theorem matrix_det_eq_zero_of_derivation_lem (aux_sym_8794 : AuxNs159) {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    {s : ℕ} (D : Fin s → Derivation ℤ K K) (u : ι → K) (e : Fin s → ι) (he : Function.Injective e)
    (Q : MvPolynomial ι ℤ) (hQ : Q ≠ 0) (h_step_37183 : aeval u Q = 0)
    (hout : ∀ o, o ∉ Set.range e → pderiv o Q = 0) :
    (Matrix.of fun a i => D i (u (e a))).det = 0 := by
  classical
  obtain ⟨l, h_step_17229, hlu, aux_sym_2099⟩ := mvpoly_list_ne_zero_lem_4 u Q hQ h_step_37183
  have h_step_31574 : ∀ o, o ∉ Set.range e → pderiv o (mvpolyListDef_4 l Q) = 0 := fun o ho =>
    (mvpoly_iff_lem_7 o _).2 (eq_zero_of_mvpoly_list_lem o Q ((mvpoly_iff_lem_7 o Q).1 (hout o ho)) l)
  have aux_sym_3246 : ∃ a, aeval u (pderiv (e a) (mvpolyListDef_4 l Q)) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hz : ∀ o, pderiv o (mvpolyListDef_4 l Q) = 0 := by
      intro o
      by_cases ho : o ∈ Set.range e
      · obtain ⟨a, rfl⟩ := ho
        exact aux_sym_2099 _ (hno a)
      · exact h_step_31574 o ho
    have hsupp : ∀ m ∈ (mvpolyListDef_4 l Q).support, m = 0 := fun m hm =>
      Finsupp.ext fun o => (mvpoly_iff_lem_7 o _).1 (hz o) m hm
    have hR : mvpolyListDef_4 l Q = C ((mvpolyListDef_4 l Q).coeff 0) := by
      rw [← totalDegree_eq_zero_iff_eq_C]
      apply Nat.eq_zero_of_le_zero
      rw [totalDegree]
      apply Finset.sup_le
      intro m hm
      rw [hsupp m hm]
      simp
    have hc0 : (mvpolyListDef_4 l Q).coeff 0 ≠ 0 := fun h0 => h_step_17229 (by rw [hR, h0, map_zero])
    apply hc0
    have h := hlu
    rw [hR, aeval_C, eq_intCast] at h
    exact_mod_cast h
  obtain ⟨a₀, ha₀⟩ := aux_sym_3246
  apply Matrix.exists_vecMul_eq_zero_iff.1
  refine ⟨fun a => aeval u (pderiv (e a) (mvpolyListDef_4 l Q)), fun h => ha₀ (congrFun h a₀), ?_⟩
  funext i
  have h_step_36781 := aux_sym_8794 K ι (D i) u (mvpolyListDef_4 l Q)
  rw [hlu, map_zero] at h_step_36781
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  calc ∑ a, aeval u (pderiv (e a) (mvpolyListDef_4 l Q)) * D i (u (e a))
      = ∑ o ∈ Finset.univ.image e, aeval u (pderiv o (mvpolyListDef_4 l Q)) * D i (u o) :=
        by rw [Finset.sum_image fun a _ b _ h => he h]
    _ = ∑ o, aeval u (pderiv o (mvpolyListDef_4 l Q)) * D i (u o) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_
        have hno : o ∉ Set.range e := fun ⟨a, ha⟩ => ho (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
        rw [h_step_31574 o hno, map_zero, zero_mul]
    _ = 0 := h_step_36781.symm

theorem mvpoly_aeval_ne_zero_of_derivation_lem_2 (aux_sym_8794 : AuxNs159) {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℤ K K) (v : Option (Fin s) → K) (j : Fin s)
    (h1 : (Matrix.of fun a i => D i (v (some a))).det ≠ 0)
    (h2 : (Matrix.of fun a i => D i (Function.update (fun i => v (some i)) j (v none) a)).det ≠ 0)
    {X c : ℕ} (hX : 2 ≤ X) (P₀ : MvPolynomial (Option (Fin s)) ℤ) (hP₀ : P₀ ≠ 0) (hs : aux_sym_270 X c P₀)
    (aux_sym_6589 : aeval v P₀ = 0) :
    ∃ P, aux_sym_270 X (c * c + c) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0 := by
  classical
  obtain ⟨l, h_step_17229, hlv, aux_sym_2099⟩ := mvpoly_list_ne_zero_lem_4 v P₀ hP₀ aux_sym_6589
  refine ⟨_, of_mvpoly_list_lem hX hs l h_step_17229, hlv, fun h => h1 ?_, fun h => h2 ?_⟩
  · refine matrix_det_eq_zero_of_derivation_lem aux_sym_8794 D v some (Option.some_injective _) _ h_step_17229 hlv fun o ho => ?_
    cases o with
    | none => exact aux_sym_2099 none h
    | some k => exact absurd ⟨k, rfl⟩ ho
  · let e : Fin s → Option (Fin s) := fun k => if k = j then none else some k
    have he : Function.Injective e := by
      intro k k' hk
      simp only [e] at hk
      split_ifs at hk with h₁ h₂ <;> simp_all
    have aux_sym_6395 := matrix_det_eq_zero_of_derivation_lem aux_sym_8794 D v e he _ h_step_17229 hlv fun o ho => by
      cases o with
      | none => exact absurd ⟨j, by simp [e]⟩ ho
      | some k =>
        by_cases hk : k = j
        · subst hk
          exact aux_sym_2099 _ h
        · exact absurd ⟨k, by simp [e, hk]⟩ ho
    convert aux_sym_6395 using 3
    ext a i
    simp only [Matrix.of_apply, Function.update_apply, e]
    split_ifs <;> rfl

end Jacobian

end AuxNs2154

end aux_sym_5167.aux_sym_10678.AuxNs6472
