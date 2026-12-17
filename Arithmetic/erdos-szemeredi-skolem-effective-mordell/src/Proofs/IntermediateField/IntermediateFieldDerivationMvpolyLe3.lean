module
public import Proofs.Derivation.DerivationMvpolyPoly27
public import Proofs.Derivation.DerivationMvpolyPoly6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4 (mvpoly_le_lem_128 aux_sym_6705 mvpoly_eq_zero_lem_60 eq_of_mvpoly_lem_133 le_of_mvpoly_lem_32
  aux_lem_10125)
open Fintype (card)

namespace AuxNs2816

theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem aux_eq_lem_10884 (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

theorem aux_le_lem_2369 (L : ℕ) : 2 ^ L + 1 ≤ size L :=
  Nat.lt_two_pow_self

theorem aux_lem_30828 {σ : Type} {X a b : ℕ} (hX : 1 ≤ X) (hab : a ≤ b) {P : MvPolynomial σ ℤ} (h : aux_sym_270 X a P) :
    aux_sym_270 X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right hX hab)⟩

theorem aux_lem_20031 {σ K : Type} [CommRing K] {X L L' : ℕ} (hX : 1 ≤ X) (hL : L ≤ L') {y : σ → K} {f : K}
    (h : AuxNs302 X L y f) : AuxNs302 X L' y f := by
  obtain ⟨P, hP, hs, aux_sym_6589⟩ := h
  exact ⟨P, hP, aux_lem_30828 hX (aux_sym_7553 hL) hs, aux_sym_6589⟩

theorem aux_lem_170 {σ : Type} (X b : ℕ) : aux_sym_270 X b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by rw [mvpoly_eq_zero_lem_60]; exact Nat.zero_le _⟩

theorem aux_lem_12292 {σ : Type} {X b : ℕ} (hX : 1 ≤ X) (hb : 1 ≤ b) (i : σ) :
    aux_sym_270 X b (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).trans_le hb, ?_⟩
  rw [MvPolynomial.X, aux_lem_10125]
  exact Nat.one_le_pow _ _ (by omega)

theorem of_mvpoly_lem_327 {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_270 X b P) {f : σ → τ}
    (hf : Function.Injective f) : aux_sym_270 X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
    unfold mvpolyCoeffSumDef_18
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

theorem coeff_of_mvpoly_lem_13 {α β : Type} {X b : ℕ} {P : MvPolynomial (α ⊕ β) ℤ} (hP : aux_sym_270 X b P)
    (m : α →₀ ℕ) : aux_sym_270 X b ((sumAlgEquiv ℤ α β P).coeff m) := by
  classical
  have hc : ∀ n, ((sumAlgEquiv ℤ α β P).coeff m).coeff n = P.coeff (m.sumElim n) := fun n =>
    coeff_coeff_sumAlgEquiv_apply_apply_apply ℤ α β P m n
  have hinj : Function.Injective fun n : β →₀ ℕ => m.sumElim n := fun n n' h => by
    ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
  have aux_sym_8921 : ∀ n : β →₀ ℕ, (n.sum fun _ e => e) ≤ (m.sumElim n).sum fun _ e => e := fun n => by
    rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_left _ _
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · have hn' : m.sumElim n ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
    exact (aux_sym_8921 n).trans ((le_totalDegree hn').trans hP.1)
  · refine le_trans ?_ hP.2
    unfold mvpolyCoeffSumDef_18
    rw [Finset.sum_congr rfl fun n _ => by rw [hc n]]
    rw [← Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun x _ y _ hxy => hinj hxy]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun n hn => ?_)
    rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn

theorem aux_lem_5517 {σ τ K : Type} [CommRing K] {X L : ℕ} {z : σ → K} {w : τ → K} {φ : σ → τ}
    (hφ : Function.Injective φ) (hz : ∀ i, z i = w (φ i)) {f : K} (h : AuxNs302 X L z f) : AuxNs302 X L w f := by
  obtain ⟨P, hP, hs, aux_sym_6589⟩ := h
  have hinj : Function.Injective (Option.map φ) := Option.map_injective hφ
  refine ⟨rename (Option.map φ) P, fun h0 => hP (rename_injective _ hinj (by rw [h0, map_zero])),
    of_mvpoly_lem_327 hs hinj, ?_⟩
  have hc : (fun o : Option τ => o.elim f w) ∘ Option.map φ = fun o => o.elim f z := by
    funext o
    cases o <;> simp [hz]
  rw [aeval_rename, hc]
  exact aux_sym_6589

theorem of_finset_lem_157 {V β K : Type} [CommRing K] {X L : ℕ} (U : Finset V) (x : V → K) {g : β → V}
    (hU : ∀ v ∈ U, ∃ b, g b = v) {f : K} (h : AuxNs302 X L (fun t : U => x t) f) :
    AuxNs302 X L (x ∘ g) f := by
  refine aux_lem_5517 (φ := fun t : U => Classical.choose (hU t.1 t.2)) (fun t t' h_step_36891 => ?_)
    (fun t => ?_) h
  · have h1 := Classical.choose_spec (hU t.1 t.2)
    have h2 := Classical.choose_spec (hU t'.1 t'.2)
    exact Subtype.ext (h1.symm.trans ((congrArg g h_step_36891).trans h2))
  · simp only [Function.comp_apply, Classical.choose_spec (hU t.1 t.2)]

theorem of_alg_hom_option_lem {α ι K S : Type} [Field K] [CommRing S] [Algebra S K] {X L : ℕ} {w : α → K}
    {y : ι → K} {f : K} (hw : AlgebraicIndependent S w) (lift : Option ι → S)
    (hlift : ∀ o, algebraMap S K (lift o) = o.elim f y) (h : AuxNs302 X L (Sum.elim w y) f) : AuxNs302 X L y f := by
  obtain ⟨P, hP, hs, aux_sym_6589⟩ := h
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
  have aux_sym_6647 : map (aeval lift).toRingHom P₂ = 0 := by
    refine algebraicIndependent_iff_injective_aeval.mp hw ?_
    have hc : (Sum.elim w fun o => algebraMap S K (lift o)) ∘ e = fun o => o.elim f (Sum.elim w y) := by
      funext o
      rcases o with _ | a | l <;> simp [e, hlift]
    rw [key, map_zero, aeval_rename, hc]
    exact aux_sym_6589
  have aux_sym_1515 : ∀ c : MvPolynomial (Option ι) ℤ, aeval (fun o => o.elim f y) c = algebraMap S K (aeval lift c) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, hlift]
  refine ⟨P₂.coeff m, hm, coeff_of_mvpoly_lem_13 (of_mvpoly_lem_327 hs he) m, ?_⟩
  rw [aux_sym_1515]
  have := congrArg (fun q => q.coeff m) aux_sym_6647
  have h0 : aeval lift (P₂.coeff m) = 0 := by simpa [coeff_map] using this
  rw [h0, map_zero]

theorem mvpoly_lem_287 {σ : Type} (i : σ) {X D : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_270 X D P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ D ∧ mvpolyCoeffSumDef_18 ((pderiv i)^[k] P) ≤ D ^ k * X ^ D := by
  induction k with
  | zero => exact ⟨hP.1, by simpa using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(aux_sym_6705 _ i).trans ih.1, (mvpoly_le_lem_128 _ i).trans ?_⟩
    calc _ ≤ D * (D ^ k * X ^ D) := Nat.mul_le_mul ih.1 ih.2
      _ = D ^ (k + 1) * X ^ D := by ring

theorem aux_le_lem_7569 {X L k : ℕ} (hX : 2 ≤ X) (hk : k ≤ size L) :
    size L ^ k * X ^ size L ≤ X ^ size (L + 1) := by
  have h1 : size L ^ k ≤ X ^ (2 ^ L * size L) :=
    calc size L ^ k ≤ size L ^ size L := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by simp [size])) hk
      _ = 2 ^ (2 ^ L * size L) := by rw [size, ← pow_mul]
      _ ≤ X ^ (2 ^ L * size L) := Nat.pow_le_pow_left hX _
  calc size L ^ k * X ^ size L ≤ X ^ (2 ^ L * size L) * X ^ size L := Nat.mul_le_mul_right _ h1
    _ = X ^ ((2 ^ L + 1) * size L) := by rw [← pow_add]; ring_nf
    _ ≤ X ^ size (L + 1) := by
      rw [aux_eq_lem_10884]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (aux_le_lem_2369 L))

theorem aux_sym_1058 {σ K : Type} [Field K] [CharZero K] {X L : ℕ} {T : σ → K} (hT : AlgebraicIndependent ℚ T) (hX : 2 ≤ X)
    {g : K} (h : AuxNs302 X L T g) : ∃ Q : MvPolynomial (Option σ) ℤ, aux_sym_270 X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim g T) Q = 0 ∧ aeval (fun o : Option σ => o.elim g T) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := h
  set q := AuxNs32.AuxNs46.aux_sym_131 T H with hq
  have hinj : Function.Injective (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have aux_sym_2439 : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr h_step_8519)
  have aux_sym_5102 : q.IsRoot g := by rw [Polynomial.IsRoot, hq, AuxNs32.AuxNs46.aeval_eval_eq_of_mvpoly_lem_24]; exact h_step_39941
  set m := q.rootMultiplicity g with h_step_20199
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos aux_sym_2439).mpr aux_sym_5102
  have aux_sym_8036 : (Polynomial.derivative^[m] q).eval g ≠ 0 := by
    rw [h_step_20199, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero g aux_sym_2439)
  have aux_sym_6613 : m ≤ size L := by
    have aux_sym_8921 : m ≤ q.natDegree := by
      by_contra h
      exact aux_sym_8036 (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine aux_sym_8921.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans h_step_53716.1
  have h_step_25556 : ∀ k, AuxNs32.AuxNs46.aux_sym_131 T ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', AuxNs32.AuxNs46.mvpoly_eq_lem_208, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := mvpoly_lem_287 none h_step_53716 (m - 1)
    refine ⟨h1.trans (aux_sym_7553 (Nat.le_succ L)), h2.trans (aux_le_lem_7569 hX (by omega))⟩
  · rw [← AuxNs32.AuxNs46.aeval_eval_eq_of_mvpoly_lem_24, h_step_25556]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← AuxNs32.AuxNs46.aeval_eval_eq_of_mvpoly_lem_24, h_step_25556, Nat.succ_eq_add_one, hsucc]
    exact aux_sym_8036

theorem aeval_eq_of_derivation_lem_3 {σ K : Type} [Fintype σ] [Field K] [CharZero K] (d : Derivation ℚ K K) (z : σ → K)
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

theorem mvpoly_option_of_derivation_lem {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K] (D : σ → Derivation ℚ K K)
    {T : σ → K} (hD : ∀ i j, D i (T j) = if i = j then 1 else 0) {g : K} {Q : MvPolynomial (Option σ) ℤ}
    (hQ : aeval (fun o : Option σ => o.elim g T) Q = 0) (i : σ) :
    aeval (fun o : Option σ => o.elim g T) (pderiv (some i) Q) =
      -(aeval (fun o : Option σ => o.elim g T) (pderiv none Q) * D i g) := by
  have h := aeval_eq_of_derivation_lem_3 (D i) (fun o : Option σ => o.elim g T) Q
  rw [hQ, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  linear_combination -h

theorem mvpoly_eq_zero_lem_74 {σ V : Type} {φ : σ → V} {v : V} (aux_sym_6589 : v ∉ Set.range φ) (Q : MvPolynomial σ ℤ) :
    pderiv v (rename φ Q) = 0 := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have : φ i ≠ v := fun h => aux_sym_6589 ⟨i, h⟩
    simp [hp, pderiv_X, this]

theorem mvpoly_sum_eq_lem_22 {σ V K : Type} [Fintype σ] [Fintype V] [CommRing K] {φ : σ → V}
    (hφ : Function.Injective φ) (c x : V → K) (Q : MvPolynomial σ ℤ) :
    ∑ v, c v * aeval x (pderiv v (rename φ Q)) = ∑ i, c (φ i) * aeval (x ∘ φ) (pderiv i Q) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun v aux_sym_6589 => ?_) (fun i => ?_)).symm
  · rw [mvpoly_eq_zero_lem_74 aux_sym_6589, map_zero, mul_zero]
  · rw [pderiv_rename hφ, aeval_rename]


theorem aux_le_lem_9564 {X : ℕ} (hX : 2 ≤ X) (L : ℕ) : 1 + X ^ size L ≤ X ^ size (L + 1) := by
  have h2 : 2 ≤ size L := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow))
  have h1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  calc 1 + X ^ size L ≤ X ^ size L * X := by nlinarith
    _ = X ^ (size L + 1) := (pow_succ _ _).symm
    _ ≤ X ^ size (L + 1) := Nat.pow_le_pow_right (by omega) (by rw [aux_eq_lem_10884]; nlinarith)

theorem aux_le_lem_10575 (L : ℕ) : 1 ≤ size L := Nat.one_le_two_pow

theorem aux_lem_451 {a s : ℕ} {ι : Type} [Fintype ι] (hsa : s ≤ a) (hι : card ι ≤ 2 ^ a) :
    card (Option (Fin s ⊕ ι)) ≤ 2 ^ (a + 2) := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  rw [pow_add]
  omega

def aux_sym_268 {s : ℕ} {ι : Type} (l : ι) (o : Option (Fin s)) : Option (Fin s ⊕ ι) := some (o.elim (Sum.inr l) Sum.inl)

theorem aux_injective_lem_351 {s : ℕ} {ι : Type} (l : ι) : Function.Injective (aux_sym_268 (s := s) l) := by
  rintro (_ | j) (_ | j') h <;> simp_all [aux_sym_268]

theorem mvpoly_aeval_eq_of_option_lem_4 {s : ℕ} {ι K : Type} [Fintype ι] [CommRing K] (l : ι) (c x : Option (Fin s ⊕ ι) → K)
    (Q : MvPolynomial (Option (Fin s)) ℤ) :
    ∑ v, c v * aeval x (pderiv v (rename (aux_sym_268 l) Q)) = c (some (Sum.inr l)) * aeval (x ∘ aux_sym_268 l) (pderiv none Q) +
      ∑ j, c (some (Sum.inl j)) * aeval (x ∘ aux_sym_268 l) (pderiv (some j) Q) := by
  rw [mvpoly_sum_eq_lem_22 (aux_injective_lem_351 l), Fintype.sum_option]
  rfl

theorem aeval_of_mvpoly_lem_60 (h_step_31211 : mvpolyFinsetCardDef_13) {a X L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {T : Fin s → K} {y : ι → K} (hT : AlgebraicIndependent ℚ T) (hsa : s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X)
    (hι : card ι ≤ 2 ^ a) (hy : ∀ l, AuxNs302 X L T (y l)) (P : MvPolynomial ι ℤ) (hP : aux_sym_270 X (size L) P) :
    AuxNs302 X (L + aux_sym_4185 a 1) T (aeval y P) := by
  classical
  choose Q hQs h_step_17208 h_step_8187 using fun l => aux_sym_1058 hT hX (hy l)
  set x : Option (Fin s ⊕ ι) → K := fun v => v.elim (aeval y P) (Sum.elim T y)
  have hxe : ∀ l, x ∘ aux_sym_268 l = fun o => o.elim (y l) T := fun l => by
    funext o; cases o <;> rfl
  set ψ : ι → Option (Fin s ⊕ ι) := fun l => some (Sum.inr l)
  have hψ : Function.Injective ψ := fun l l' h => by simpa [ψ] using h
  set ρ : Option (Fin s ⊕ ι) → MvPolynomial (Option (Fin s ⊕ ι)) ℤ :=
    fun v => v.elim (MvPolynomial.X none - rename ψ P) (Sum.elim (fun _ => 0) fun l => rename (aux_sym_268 l) (Q l))
   
  set U : Finset (Option (Fin s ⊕ ι)) := Finset.univ.image fun j => some (Sum.inl j)
  have hρ : ∀ v, aux_sym_270 X (size (L + 1)) (ρ v) := by
    rintro (_ | j | l)
    · have hr := of_mvpoly_lem_327 hP hψ
      refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
      · rw [totalDegree_X]; exact aux_le_lem_10575 _
      · exact hr.1.trans (aux_sym_7553 (Nat.le_succ L))
      · show mvpolyCoeffSumDef_18 (MvPolynomial.X none - rename ψ P) ≤ _
        rw [sub_eq_add_neg]
        refine (le_of_mvpoly_lem_32 _ _).trans ?_
        rw [eq_of_mvpoly_lem_133, MvPolynomial.X, aux_lem_10125]
        exact (Nat.add_le_add_left hr.2 _).trans (aux_le_lem_9564 hX L)
    · exact aux_lem_170 _ _
    · exact of_mvpoly_lem_327 (hQs l) (aux_injective_lem_351 l)
  have h_step_30606 : mvpolyFinsetAevalDef_14 U ρ x := by
    refine ⟨fun v _ => ?_, fun c hc0 hc => ?_⟩
    · rcases v with _ | j | l
      · have h_step_32227 : x ∘ ψ = y := rfl
        show aeval x (MvPolynomial.X none - rename ψ P) = 0
        rw [map_sub, aeval_X, aeval_rename, h_step_32227]
        exact sub_self _
      · show aeval x 0 = 0
        exact map_zero _
      · show aeval x (rename (aux_sym_268 l) (Q l)) = 0
        rw [aeval_rename, hxe]
        exact h_step_17208 l
    · have hinl : ∀ j, c (some (Sum.inl j)) = 0 := fun j =>
        hc0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hinr : ∀ l, c (some (Sum.inr l)) = 0 := by
        intro l
        have h := hc (some (Sum.inr l)) (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (rename (aux_sym_268 l) (Q l))) = 0 at h
        rw [mvpoly_aeval_eq_of_option_lem_4, hxe] at h
        simp only [hinl, zero_mul, Finset.sum_const_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (h_step_8187 l)
      have hnone : c none = 0 := by
        have h := hc none (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (MvPolynomial.X none - rename ψ P)) = 0 at h
        simp only [map_sub, mul_sub, Finset.sum_sub_distrib] at h
        rw [mvpoly_sum_eq_lem_22 hψ] at h
        simp only [ψ, hinr, zero_mul, Finset.sum_const_zero, sub_zero, pderiv_X, Pi.single_apply] at h
        simpa using h
      funext v
      rcases v with _ | j | l
      · exact hnone
      · exact hinl j
      · exact hinr l
  have hS := h_step_31211 a X (L + 1) K (Option (Fin s ⊕ ι)) U ρ (MvPolynomial.X none) x (aux_lem_451 hsa hι) (by omega) hX hρ
    (aux_lem_12292 (by omega) (aux_le_lem_10575 _) none) h_step_30606
  rw [aeval_X] at hS
  have hS' := of_finset_lem_157 U x (g := fun j : Fin s => some (Sum.inl j))
    (fun v aux_sym_6589 => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp aux_sym_6589; exact ⟨j, rfl⟩) hS
  refine aux_lem_20031 (by omega) ?_ hS'
  simp only [aux_sym_4185, pow_one]
  omega

theorem of_card_lem_95 (h_step_13557 : auxDef_12438) (h_step_14043 : AuxNs5957.intermediateFieldDerivationDef_13) (h_step_31211 : mvpolyFinsetCardDef_13) {a X L s : ℕ}
    {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K} {y : ι → K} (hT : IsTranscendenceBasis ℚ T)
    (hsa : s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, AuxNs302 X L T (y l)) {f : K}
    (hf : AuxNs302 X L T f) (hyi : AlgebraicIndependent ℚ y) (aux_sym_8343 : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f) :
    AuxNs302 X (L + aux_sym_4185 a 1) y f := by
  classical
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y ∪ Set.range T)) K :=
    AlgebraicIndependent.matroid_spanning_iff.mp
      ((AlgebraicIndependent.matroid_spanning_iff.mpr hT.isAlgebraic).superset Set.subset_union_right
        (Set.subset_univ _))
  obtain ⟨u, h_step_241, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (Set.range y)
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
      · exact h_step_241 ⟨l, rfl⟩
    · intro hz
      by_cases hzy : z ∈ Set.range y
      · exact Or.inr hzy
      · rcases hut hz with h | ⟨j, rfl⟩
        · exact absurd h hzy
        · exact Or.inl ⟨⟨j, hz, hzy⟩, rfl⟩
  have hbasis : IsTranscendenceBasis ℚ (Sum.elim w y) := (isTranscendenceBasis_subtype_range hginj).1 (hrange ▸ hu)
  have h_step_21567 : card B + card ι = s := by
    have h := hbasis.cardinalMk_eq hT
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin] at h
    exact_mod_cast h
  have h_step_35666 : card {j // j ∉ B} = card ι := by
    have h1 := Fintype.card_subtype_compl (p := (· ∈ B))
    have h2 : card {j // j ∈ B} = card B := Fintype.card_congr (Equiv.refl _)
    rw [Fintype.card_fin] at h1
    omega
  have e : {j // j ∉ B} ≃ ι := Fintype.equivOfCardEq h_step_35666
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  have hgbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (Sum.elim w y) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hbasis
  obtain ⟨D, -, hD⟩ := h_step_13557 K ⊥ s T hbot
  choose Q hQs h_step_17208 h_step_8187 using fun l => aux_sym_1058 hT.1 hX (hy l)
  obtain ⟨aux_sym_6353, h_step_3295, h_step_47074, h_step_33529⟩ := aux_sym_1058 hT.1 hX hf
  set x : Option (Fin s ⊕ ι) → K := fun v => v.elim f (Sum.elim T y)
  have hxe : ∀ l, x ∘ aux_sym_268 l = fun o => o.elim (y l) T := fun l => by
    funext o; cases o <;> rfl
  have hφ : Function.Injective (Option.map (Sum.inl : Fin s → Fin s ⊕ ι)) := Option.map_injective Sum.inl_injective
  have hxf : x ∘ Option.map Sum.inl = fun o => o.elim f T := by
    funext o; cases o <;> rfl
  set ρ : Option (Fin s ⊕ ι) → MvPolynomial (Option (Fin s ⊕ ι)) ℤ := fun v => v.elim (rename (Option.map Sum.inl) aux_sym_6353)
    (Sum.elim (fun j => if h : j ∈ B then 0 else rename (aux_sym_268 (e ⟨j, h⟩)) (Q (e ⟨j, h⟩))) fun _ => 0)
  set U : Finset (Option (Fin s ⊕ ι)) :=
    Finset.univ.filter fun v => v.elim False (Sum.elim (fun j => j ∈ B) fun _ => True)
  have hρ : ∀ v, aux_sym_270 X (size (L + 1)) (ρ v) := by
    rintro (_ | j | l)
    · exact of_mvpoly_lem_327 h_step_3295 hφ
    · show aux_sym_270 X _ (if h : j ∈ B then 0 else _)
      split_ifs
      · exact aux_lem_170 _ _
      · exact of_mvpoly_lem_327 (hQs _) (aux_injective_lem_351 _)
    · exact aux_lem_170 _ _
  have h_step_957 : ∀ j (hj : j ∉ B), ρ (some (Sum.inl j)) = rename (aux_sym_268 (e ⟨j, hj⟩)) (Q (e ⟨j, hj⟩)) := fun j hj => by
    simp [ρ, hj]
  have h_step_30606 : mvpolyFinsetAevalDef_14 U ρ x := by
    refine ⟨fun v _ => ?_, fun c hc0 hc => ?_⟩
    · rcases v with _ | j | l
      · show aeval x (rename (Option.map Sum.inl) aux_sym_6353) = 0
        rw [aeval_rename, hxf]
        exact h_step_47074
      · by_cases hj : j ∈ B
        · simp [ρ, hj]
        · rw [h_step_957 j hj, aeval_rename, hxe]
          exact h_step_17208 _
      · show aeval x 0 = 0
        exact map_zero _
    · have hinr : ∀ l, c (some (Sum.inr l)) = 0 := fun l => hc0 _ (by simp [U])
      have h_step_23872 : ∀ j ∈ B, c (some (Sum.inl j)) = 0 := fun j hj => hc0 _ (by simp [U, hj])
      have aux_sym_10077 : ∀ l, ∑ j, c (some (Sum.inl j)) * D j (y l) = 0 := by
        intro l
        obtain ⟨⟨j, hj⟩, rfl⟩ := e.surjective l
        have h := hc (some (Sum.inl j)) (by simp [U, hj])
        rw [h_step_957 j hj, mvpoly_aeval_eq_of_option_lem_4, hxe, hinr, zero_mul, zero_add] at h
        simp only [mvpoly_option_of_derivation_lem D hD (h_step_17208 _)] at h
        have h2 : -aeval (fun o : Option (Fin s) => o.elim (y (e ⟨j, hj⟩)) T) (pderiv none (Q (e ⟨j, hj⟩))) *
            ∑ j', c (some (Sum.inl j')) * D j' (y (e ⟨j, hj⟩)) = 0 := by
          rw [Finset.mul_sum, ← h]
          exact Finset.sum_congr rfl fun j' _ => by ring
        exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (h_step_8187 _))
      set d : Derivation ℚ K K := ∑ j, c (some (Sum.inl j)) • D j
      have hd : ∀ z, d z = ∑ j, c (some (Sum.inl j)) * D j z := fun z => by
        simp [d]
      have aux_sym_6653 : d = 0 := by
        refine h_step_14043 K ⊥ K (B ⊕ ι) (Sum.elim w y) hgbot d (fun z hz => ?_) (fun i => ?_)
        · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
          exact d.map_algebraMap q
        · rcases i with b | l
          · show d (T b) = 0
            rw [hd]
            simp [hD, h_step_23872 b.1 b.2]
          · exact (hd _).trans (aux_sym_10077 l)
      have hinl : ∀ j, c (some (Sum.inl j)) = 0 := by
        intro j
        have h := hd (T j)
        rw [aux_sym_6653] at h
        simp [hD] at h
        exact h.symm
      have hnone : c none = 0 := by
        have h := hc none (by simp [U])
        change ∑ v, c v * aeval x (pderiv v (rename (Option.map Sum.inl) aux_sym_6353)) = 0 at h
        rw [mvpoly_sum_eq_lem_22 hφ, Fintype.sum_option, hxf] at h
        simp only [Option.map_none, Option.map_some, hinl, zero_mul, Finset.sum_const_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h_step_33529
      funext v
      rcases v with _ | j | l
      · exact hnone
      · exact hinl j
      · exact hinr l
  have hS := h_step_31211 a X (L + 1) K (Option (Fin s ⊕ ι)) U ρ (MvPolynomial.X none) x (aux_lem_451 hsa hι) (by omega) hX hρ
    (aux_lem_12292 (by omega) (aux_le_lem_10575 _) none) h_step_30606
  rw [aeval_X] at hS
  have hS' := of_finset_lem_157 U x (g := Sum.elim (fun b : B => some (Sum.inl b.1)) fun l => some (Sum.inr l))
    (fun v aux_sym_6589 => by
      rcases v with _ | j | l
      · simp [U] at aux_sym_6589
      · exact ⟨Sum.inl ⟨j, by simpa [U] using aux_sym_6589⟩, rfl⟩
      · exact ⟨Sum.inr l, rfl⟩) hS
  have hxg : x ∘ Sum.elim (fun b : B => some (Sum.inl b.1)) (fun l => some (Sum.inr l)) = Sum.elim w y := by
    funext i; rcases i with b | l <;> rfl
  rw [hxg] at hS'
  set R := Algebra.adjoin ℚ (Set.range y)
  have h_step_25227 : AlgebraicIndependent R w := (AlgebraicIndependent.sumElim_iff.mp hbasis.1).2
  have : Algebra.IsAlgebraic R (Algebra.adjoin R {f}) :=
    (Subalgebra.isAlgebraic_iff _).mp (Algebra.isAlgebraic_adjoin_singleton_iff.mpr aux_sym_8343)
  have h_step_53232 : AlgebraicIndependent (Algebra.adjoin R {f}) w := h_step_25227.extendScalars _
  have hT' := of_alg_hom_option_lem h_step_53232
    (fun o => o.elim ⟨f, Algebra.self_mem_adjoin_singleton R f⟩
      fun l => algebraMap R _ ⟨y l, Algebra.subset_adjoin ⟨l, rfl⟩⟩)
    (by rintro (_ | l) <;> rfl) hS'
  refine aux_lem_20031 (by omega) ?_ hT'
  simp only [aux_sym_4185, pow_one]
  omega

end AuxNs2816

theorem aux_sym_5481 : AuxNs2816 := by
  intro h_step_13557 h_step_14043 h_step_31211 a X L s K ι _ _ _ T y hT hsa h_step_4123 hX hι hy
  exact ⟨fun P hP => AuxNs2816.aeval_of_mvpoly_lem_60 h_step_31211 hT.1 hsa h_step_4123 hX hι hy P hP,
    fun f hf hyi aux_sym_8343 => AuxNs2816.of_card_lem_95 h_step_13557 h_step_14043 h_step_31211 hT hsa h_step_4123 hX hι hy hf hyi aux_sym_8343⟩

end aux_sym_5167.V.AuxNs1303
