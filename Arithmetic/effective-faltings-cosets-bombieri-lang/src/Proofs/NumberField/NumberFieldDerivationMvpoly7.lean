module
public import Proofs.NumberField.NumberFieldPlaceMvpoly6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs417
open AuxNs2565 aux_sym_4157 NumberField Height MvPolynomial Module

namespace AuxNs100

variable {K F : Type} [Field K] [Field F]

def AuxNs2277 (z : AuxStruct13 K F) (y : K) (y' : F) : Prop := ∃ h : y ∈ z.A, z.φ ⟨y, h⟩ = y'

variable {z : AuxStruct13 K F}

theorem AuxNs2277.aux_lem_528 (a : z.A) : AuxNs2277 z a (z.φ a) := ⟨a.2, rfl⟩

theorem AuxNs2277.aux_lem_611 {y : K} {y' : F} (h : AuxNs2277 z y y') : z.val y = y' := by
  obtain ⟨hy, rfl⟩ := h
  unfold AuxStruct13.val
  simp [hy]

theorem AuxNs2277.aux_lem_308 {y : K} {y' y'' : F} (h : AuxNs2277 z y y') (e : y' = y'') : AuxNs2277 z y y'' :=
  e ▸ h

theorem AuxNs2277.aux_eq_zero_lem_13 {y' : F} (h : AuxNs2277 z 0 y') : y' = 0 := by
  obtain ⟨h0, rfl⟩ := h
  have e : (⟨0, h0⟩ : z.A) = 0 := rfl
  rw [e, map_zero]

theorem AuxNs2277.add {a b : K} {a' b' : F} (ha : AuxNs2277 z a a') (hb : AuxNs2277 z b b') :
    AuxNs2277 z (a + b) (a' + b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.add_mem ha hb, map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem AuxNs2277.aux_sym_60 {a b : K} {a' b' : F} (ha : AuxNs2277 z a a') (hb : AuxNs2277 z b b') :
    AuxNs2277 z (a - b) (a' - b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.sub_mem ha hb, map_sub z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem AuxNs2277.mul {a b : K} {a' b' : F} (ha : AuxNs2277 z a a') (hb : AuxNs2277 z b b') :
    AuxNs2277 z (a * b) (a' * b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.mul_mem ha hb, map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem AuxNs2277.aux_lem_279 (n : ℤ) : AuxNs2277 z (n : K) (n : F) := by
  simpa using AuxNs2277.aux_lem_528 (z := z) (n : z.A)

theorem AuxNs2277.natCast (n : ℕ) : AuxNs2277 z (n : K) (n : F) := by
  simpa using AuxNs2277.aux_lem_528 (z := z) (n : z.A)

theorem AuxNs2277.aux_decl_130 {a : K} {a' : F} (ha : AuxNs2277 z a a') (hi : a⁻¹ ∈ z.A) : AuxNs2277 z a⁻¹ a'⁻¹ := by
  refine ⟨hi, ?_⟩
  obtain ⟨ha, rfl⟩ := ha
  by_cases h0 : a = 0
  · have e1 : (⟨a, ha⟩ : z.A) = 0 := Subtype.ext h0
    have e2 : (⟨a⁻¹, hi⟩ : z.A) = 0 := Subtype.ext (by simp [h0])
    rw [e1, e2, map_zero, inv_zero]
  · have e : (⟨a⁻¹, hi⟩ : z.A) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, e, map_one])

theorem AuxNs2277.aux_sym_39 {ι : Type} (s : Finset ι) {a : ι → K} {a' : ι → F} (h : ∀ i, AuxNs2277 z (a i) (a' i)) :
    AuxNs2277 z (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs2277.aux_lem_528 (z := z) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem AuxNs2277.det {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n K} {M' : Matrix n n F}
    (h : ∀ i j, AuxNs2277 z (M i j) (M' i j)) : AuxNs2277 z M.det M'.det := by
  choose hm aux_sym_6589 using h
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hm i j⟩
  have e1 : ((N.det : z.A) : K) = M.det := by
    rw [show ((N.det : z.A) : K) = z.A.subtype N.det from rfl, RingHom.map_det]
    congr 1
  have e2 : z.φ N.det = M'.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact aux_sym_6589 i j
  have h := AuxNs2277.aux_lem_528 (z := z) N.det
  rwa [e2, e1] at h

theorem AuxNs2277.aeval {ι : Type} {X : ι → K} {x : ι → F} (hX : ∀ l, AuxNs2277 z (X l) (x l))
    (p : MvPolynomial ι ℤ) : AuxNs2277 z (aeval X p) (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using AuxNs2277.aux_lem_279 (z := z) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (hX l)

theorem aeval_eq_of_derivation_lem_3 [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (Y : ι → K)
    (p : MvPolynomial ι ℤ) : D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) = aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) = Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl fun l _ => by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

theorem of_derivation_lem_70 [CharZero K] (D : Derivation ℚ K K) (c : ℕ) {p q : K} {p' q' dp dq : F} (hp : AuxNs2277 z p p')
    (hq : AuxNs2277 z q q') (h_step_42409 : q⁻¹ ∈ z.A) (aux_sym_4142 : AuxNs2277 z (D p) dp) (h_step_49406 : AuxNs2277 z (D q) dq)
    (hu : (p / q + c)⁻¹ ∈ z.A) :
    AuxNs2277 z (D (p / q + c) / (p / q + c)) ((dp * q' - p' * dq) / q' ^ 2 / (p' / q' + c)) := by
  have hu' : AuxNs2277 z (p / q + c) (p' / q' + c) := by
    simp only [div_eq_mul_inv]
    exact (hp.mul (hq.aux_decl_130 h_step_42409)).add (AuxNs2277.natCast c)
  have e : D (p / q + c) / (p / q + c) = q⁻¹ * q⁻¹ * (q * D p - p * D q) * (p / q + c)⁻¹ := by
    rw [map_add, D.leibniz_div, D.map_natCast, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  exact ((((hq.aux_decl_130 h_step_42409).mul (hq.aux_decl_130 h_step_42409)).mul ((hq.mul aux_sym_4142).aux_sym_60 (hp.mul h_step_49406))).mul (hu'.aux_decl_130 hu)).aux_lem_308
    (by ring)

theorem eq_of_mvpoly_aeval_lem_2 (S : System) {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.AuxNs327 x v) (s : S.σ)
    (w : S.σ ⊕ S.ν → F) (h1 : ∀ t, w (.inl t) = if s = t then 1 else 0)
    (h2 : ∀ i, ∑ l, w l * aeval x (pderiv l (S.ρ i)) = 0) : w = v s := by
  obtain ⟨-, aux_sym_6395, hv1, aux_sym_3543⟩ := hx
  set δ : S.ν → F := fun j => w (.inr j) - v s (.inr j) with hδ
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).mulVec δ = 0 := by
    funext i
    have e1 := h2 i
    have e2 := aux_sym_3543 s i
    rw [Fintype.sum_sum_type] at e1 e2
    simp only [h1] at e1
    simp only [hv1] at e2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hδ]
    rw [Finset.sum_congr rfl fun j _ => (by ring : aeval x (pderiv (.inr j) (S.ρ i)) * (w (.inr j) - v s (.inr j)) =
      w (.inr j) * aeval x (pderiv (.inr j) (S.ρ i)) - v s (.inr j) * aeval x (pderiv (.inr j) (S.ρ i))),
      Finset.sum_sub_distrib]
    linear_combination e1 - e2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 hmul
  funext l
  cases l with
  | inl t => rw [h1, hv1]
  | inr j => exact sub_eq_zero.1 (congrFun h0 j)

def aux_sym_313 {S : System} {lead : S.B → S.σ} (M : S.AuxNs400 lead) (k : S.Frame) (i : Fin M.P.n) : M.P.K :=
  S.aux_sym_8902 lead M.X k (M.free i)

end AuxNs100

open AuxNs100

theorem aux_lem_19439 : auxDef_1236 := by
  intro h_step_41594 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := h_step_41594 M.P
    {k : S.Frame // (∀ i, aux_sym_313 M k i ≠ 0) ∧ M.P.aux_sym_10671 (aux_sym_313 M k) ≠ 0} (fun k => aux_sym_313 M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aux_sym_1508 p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (aux_sym_313 M p.1 p.2)⁻¹), fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d (Set.mem_univ d)
  refine ⟨C, ?_⟩
  intro F _ _ hd x v z hx _ hG hq hX a b ha hb
  have h_step_12402 : ∀ l, AuxNs2277 z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have h_step_39502 : ∀ j l, M.P.aux_sym_1508 j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aux_sym_1508 p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (aux_sym_313 M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (aux_sym_313 M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have aux_sym_2511 : ∀ j l, AuxNs2277 z (M.P.aux_sym_1508 j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, h_step_39502 j l⟩) = v (M.free j).1 := by
      refine eq_of_mvpoly_aeval_lem_2 S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, h_step_39502 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, h_step_39502 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have aux_sym_6589 := AuxNs2277.aux_sym_39 Finset.univ fun l =>
          (AuxNs2277.aeval h_step_12402 (pderiv l (S.ρ i))).mul (AuxNs2277.aux_lem_528 (z := z) ⟨_, h_step_39502 j l⟩)
        rw [← aeval_eq_of_derivation_lem_3, M.zero i, map_zero] at aux_sym_6589
        rw [← aux_sym_6589.aux_eq_zero_lem_13]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨h_step_39502 j l, congrFun hw l⟩
  have hU : ∀ k i, AuxNs2277 z (aux_sym_313 M k i) (S.aux_sym_8902 lead x k (M.free i)) := by
    intro k i
    simp only [aux_sym_313, System.aux_sym_8902, div_eq_mul_inv]
    exact ((h_step_12402 _).mul ((h_step_12402 _).aux_decl_130 (hinv _))).add (AuxNs2277.natCast _)
  have aux_sym_5952 : ∀ k, AuxNs2277 z (M.P.aux_sym_10671 (aux_sym_313 M k)) (S.matrixDetDef_8 lead x v k) := by
    intro k
    have h := AuxNs2277.det (z := z) (M := Matrix.of fun i j => M.P.aux_sym_1508 j (aux_sym_313 M k i) / aux_sym_313 M k i)
      fun i j => of_derivation_lem_70 (M.P.aux_sym_1508 j) (k.2.2 (M.free i) : ℕ) (h_step_12402 _) (h_step_12402 _) (hinv _) (aux_sym_2511 j _)
        (aux_sym_2511 j _) (hUinv k i)
    refine h.aux_lem_308 ?_
    rw [System.matrixDetDef_8, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_step_47818 : ∀ k, (S.matrixDetDef_8 lead x v k ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x k t ≠ 0) →
      (∀ i, aux_sym_313 M k i ≠ 0) ∧ M.P.aux_sym_10671 (aux_sym_313 M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.aux_eq_zero_lem_13
    · have h := aux_sym_5952 k
      rw [h0] at h
      exact h.aux_eq_zero_lem_13
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_step_47818 _ (ha w)⟩) (fun w => ⟨b w, h_step_47818 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold aux_sym_5267
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(aux_sym_5952 (a w)).aux_lem_611]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.aux_sym_8902 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (aux_sym_313 M (b w) i)) ≠ 1 := by
      have aux_sym_6589 : ∀ i, z.val (aux_sym_313 M (b w) i) = S.aux_sym_8902 lead x (b w) (M.free i) := fun i => (hU (b w) i).aux_lem_611
      simp only [aux_sym_6589]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(aux_sym_5952 (b w)).aux_lem_611]
    by_cases h : ∃ t, w (S.aux_sym_8902 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end aux_sym_5167.V.AuxNs417
