import Proofs.NumberField.NumberFieldMvpolyPoly117
import Proofs.NumberField.NumberFieldDerivationMvpoly56

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs5243

def mvpolyMatrixFinsetDef_3 {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem derivation_eq_lem_7 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (mvpolyMatrixFinsetDef_3 T q).det else 0 := by
  refine ⟨fun k => ∑ l, (mvpolyMatrixFinsetDef_3 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (mvpolyMatrixFinsetDef_3 T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (mvpolyMatrixFinsetDef_3 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [mvpolyMatrixFinsetDef_3, mul_comm] using h
  · simpa [mvpolyMatrixFinsetDef_3, mul_comm, hkj, Ne.symm hkj] using h

theorem det_aeval_ne_zero_lem {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : mvpolyFinsetAevalDef_14 T q x) :
    aeval x (mvpolyMatrixFinsetDef_3 T q).det ≠ 0 := by
  intro aux_sym_6395
  set M := (mvpolyMatrixFinsetDef_3 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← aux_sym_6395, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [AuxNs3157.AuxNs47.AuxNs1589.sum_eq_of_finset_lem_127 T _ fun l hl => by simp [w, hl]]
    have h_step_41242 := congrFun aux_sym_6589 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, mvpolyMatrixFinsetDef_3, Matrix.of_apply,
      Pi.zero_apply] at h_step_41242
    rw [← h_step_41242]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine aux_sym_10642 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

def aux_sym_2433 {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)

def mvpolyFinsetOptionDef_6 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, aux_sym_2433 T ρ h j ^ (β j : ℕ)

theorem card_option_of_mvpoly_lem_2 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, aux_sym_388 g (ρ i)) (hh : aux_sym_388 g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    aux_sym_388 (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (mvpolyFinsetOptionDef_6 T ρ h β) := by
  have hgen : ∀ j, aux_sym_388 g (aux_sym_2433 T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 hg (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226
        _)
  have := AuxNs3157.AuxNs210.AuxNs3435.prod_of_mvpoly_lem_2 Finset.univ
      (fun j => aux_sym_2433 T ρ h j ^ (β j : ℕ)) fun j _ =>
    AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 (hgen j) (β j : ℕ))
  simpa [mvpolyFinsetOptionDef_6] using this

theorem option_prod_eq_of_mvpoly_lem {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    AuxNs3157.AuxNs47.subst p (mvpolyFinsetOptionDef_6 T ρ h β) = ∏ j, Sum.elim
        (fun i : {i // i ∉ T} => AuxNs3157.AuxNs47.subst p (ρ i))
      (fun o : Option T => o.elim (AuxNs3157.AuxNs47.subst p h) fun t => X (t : ι))
          j ^ (β j : ℕ) := by
  simp only [AuxNs3157.AuxNs47.subst, mvpolyFinsetOptionDef_6, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [aux_sym_2433]

def aux_sym_282 {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)

theorem of_mvpoly_lem_424 {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, aux_sym_388 b (y β)) :
    aux_sym_388 (b + card J * D + card (J → Fin (D + 1))) (aux_sym_282 y) := by
  have h_step_16576 : ∀ β : J → Fin (D + 1), aux_sym_388 (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := AuxNs3157.AuxNs210.AuxNs3435.prod_of_mvpoly_lem_2 (σ := π ⊕ J) Finset.univ
        (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_9332 (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 (Sum.inr
            j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754
        (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (hy β) _) (h_step_16576 β)
  simpa [aux_sym_282] using this

theorem aeval_of_mvpoly_lem_51 {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    AuxNs3157.AuxNs47.subst p (aux_sym_282 y) =
        AuxNs3157.AuxNs47.AuxNs1589.mvpolySumDef_14 fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (AuxNs3157.AuxNs47.AuxNs1589.mvpolySumDef_14 _),
      AuxNs3157.AuxNs47.AuxNs1589.aeval_sum_eq_lem_7]
  simp only [aux_sym_282, map_sum, map_mul, map_prod, map_pow, AuxNs3157.AuxNs47.subst,
      aeval_rename, aeval_X,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)

def aux_sym_2044 {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))

def mvpolyCoeffDef_3 {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename aux_sym_2044 V)).coeff β

theorem mvpoly_alg_hom_eq_lem_41 {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) :
        MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename aux_sym_2044 V)) = sumAlgEquiv κ N O (AuxNs3157.AuxNs47.subst
          p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [AuxNs3157.AuxNs47.subst]
  | add P Q hP hQ =>
    simp only [AuxNs3157.AuxNs47.subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [AuxNs3157.AuxNs47.subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [aux_sym_2044]

theorem coeff_eq_of_mvpoly_lem_6 {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : AuxNs3157.AuxNs47.subst p (mvpolyCoeffDef_3 V β) = (sumAlgEquiv κ N O
        (AuxNs3157.AuxNs47.subst p V)).coeff β := by
  rw [← mvpoly_alg_hom_eq_lem_41, coeff_map]
  rfl

theorem aeval_eval_of_mvpoly_lem {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

theorem coeff_aeval_ne_zero_of_mvpoly_lem_3 {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : mvpolyFinsetAevalDef_14 T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (h_step_30850 : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have aux_sym_8036 : W' ≠ 0 := fun h => h_step_30850 ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, aux_sym_2099⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 aux_sym_8036)
  obtain ⟨aux_sym_10287, h_step_21353⟩ := derivation_eq_lem_7 T q
  have key := AuxNs3157.AuxNs210.AuxNs32.aux_lem_6784 (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (mvpolyMatrixFinsetDef_3 T q).det aux_sym_10287 (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (det_aeval_ne_zero_lem T q x hx) h_step_21353
    (by rw [hW', aeval_eval_of_mvpoly_lem]; exact hW)
        (fun β' hβ' => aux_sym_2099 β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key

theorem aux_lem_23 {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, h_step_19720⟩, aux_sym_6565⟩ := hS
  have aux_sym_5406 : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (h_step_19720 b)
  have aux_sym_6294 : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := aux_sym_5406 b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_step_39252 : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := aux_sym_5406 g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using aux_sym_5406 g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (aux_sym_5406 M L _ le_rfl (by nlinarith))
  have h_step_6722 : G M ≤ G (G M) := by have := aux_sym_6294 (G M); omega
  have h_step_41736 : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have aux_sym_7803 := hmono hg₁
    have := aux_sym_6294 (G (G M))
    change _ ≤ G (G (G M))
    omega
  have aux_sym_8526 : id ≤ G := fun b => by have := aux_sym_6294 b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le aux_sym_8526 (show 4 ≤ 9 by norm_num) g).trans (aux_sym_6565 g))

end AuxNs5243

open AuxNs5243 in
theorem aux_lem_26366 : auxDef_6250 := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have h_step_8417 : ∀ i, aux_sym_388 (g + 1) (ρ i) :=
      fun i => AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (Nat.le_succ g) (hρ i)
  have hh₀ : aux_sym_388 (g + 1) h := AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (Nat.le_succ g) hh
  have aux_sym_5952 : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have aux_sym_7917 : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), aux_sym_388 n (mvpolyFinsetOptionDef_6 T ρ h β) :=
      fun β => by
    simpa [aux_sym_5952] using card_option_of_mvpoly_lem_2 T ρ h (Nat.le_add_left 1 g) h_step_8417 hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (AuxNs3157.AuxNs47.AuxNs1589.mvpolyDef_73 (mvpolyFinsetOptionDef_6 T ρ h β)).coeff
        m with hA
  have h_step_22857 : ∀ m β, aeval p (A m β) = (AuxNs3157.AuxNs47.subst p (mvpolyFinsetOptionDef_6 T ρ h β)).coeff
      m :=
    fun m β => (AuxNs3157.AuxNs47.AuxNs1589.coeff_aeval_eq_of_mvpoly_lem _ _ _).symm
  have h_step_40890 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, aux_sym_5952]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι :=
          Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, h_step_24555⟩ := AuxNs3157.AuxNs47.AuxNs1589.aux_ne_zero_lem_853
      (fun β => AuxNs3157.AuxNs47.subst p (mvpolyFinsetOptionDef_6 T ρ h β)) n
    (fun β m i
        hi => by
          rw [AuxNs3157.AuxNs47.AuxNs1589.coeff_aeval_eq_of_mvpoly_lem,
              AuxNs3157.AuxNs47.AuxNs1589.coeff_eq_zero_of_mvpoly_lem_9 _ m i
                  ((aux_sym_7917 β).1.trans_lt hi),
                          map_zero])
    h_step_40890
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) h_step_24555
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_step_22857, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, h_step_17762⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (Nat.le_add_left _ _)
          (AuxNs3157.AuxNs47.AuxNs1589.coeff_of_mvpoly_lem_15 (aux_sym_7917 β) m)) hex
  have hsum : ∑ β, aeval p (y β) • AuxNs3157.AuxNs47.subst p (mvpolyFinsetOptionDef_6 T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← h_step_17762 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, h_step_22857, mul_comm]
  have h_step_30850 : AuxNs3157.AuxNs47.subst p (aux_sym_282 y) ≠ 0 := by
    rw [aeval_of_mvpoly_lem_51]
    exact AuxNs3157.AuxNs47.AuxNs1589.aux_ne_zero_lem_1163
        fun h0 => hβ₀ (congrFun h0 β₀)
  have h_step_53075 : aeval (Sum.elim (fun j : {i // i ∉ T} => AuxNs3157.AuxNs47.subst p (ρ j))
      fun o : Option T => o.elim (AuxNs3157.AuxNs47.subst p h) fun t =>
          X (t : ι)) (AuxNs3157.AuxNs47.subst p (aux_sym_282 y)) = 0 := by
    rw [aeval_of_mvpoly_lem_51, AuxNs3157.AuxNs47.AuxNs1589.aeval_sum_eq_lem_7, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [option_prod_eq_of_mvpoly_lem]
  obtain ⟨β, h_step_8519, h_step_10615⟩ := coeff_aeval_ne_zero_of_mvpoly_lem_3 T
      (fun i => AuxNs3157.AuxNs47.subst p (ρ i)) x _ hx _ h_step_30850 h_step_53075
  refine ⟨mvpolyCoeffDef_3 (aux_sym_282 y) β, ?_, ?_, ?_⟩
  · have aux_sym_2965 := aux_lem_23 hS hcard hD
    have hb := AuxNs3157.AuxNs210.AuxNs3435.coeff_of_mvpoly_lem_27
      (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (of_mvpoly_lem_424 y hyb) aux_sym_2044) β
    refine AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, aux_sym_5952] at aux_sym_2965 ⊢
    exact aux_sym_2965
  · rw [coeff_eq_of_mvpoly_lem_6]
    exact h_step_8519
  · have aux_sym_2202 :
      (fun o : Option T => o.elim (aeval x (AuxNs3157.AuxNs47.subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (AuxNs3157.AuxNs47.subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [coeff_eq_of_mvpoly_lem_6, aux_sym_2202]
    exact h_step_10615

end aux_sym_4781.aux_sym_9190.AuxNs896
