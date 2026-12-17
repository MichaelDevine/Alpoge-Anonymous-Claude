module
public import Proofs.NumberField.NumberFieldMvpolyFinrank48
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs279
open aux_sym_4157 NumberField MvPolynomial Module
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 aux_lem_28497 mvpolyCoeffSumDef_18 sum_le_of_mvpoly_finset_lem_16 le_of_mvpoly_lem_131 aux_lem_10125 sum_le_lem_311)

private theorem aux_lem_30828 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_270 2 a P) (hab : a ≤ b) :
    aux_sym_270 2 b P :=
  (aux_lem_28497 σ 2 a b P 0 le_rfl).1 h hab

private theorem mvpoly_of_list_lem {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_270 2 b P) (l : List σ) :
    aux_sym_270 2 (2 ^ l.length * b) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    have := (aux_lem_28497 σ 2 0 (2 ^ l.length * b) _ 0 le_rfl).2.2.2.2.1 i ih
    simpa [List.foldr, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this

private theorem of_mvpoly_lem_327 {σ τ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_270 2 b P) {f : σ → τ}
    (hf : Function.Injective f) : aux_sym_270 2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
    unfold mvpolyCoeffSumDef_18
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

private theorem coeff_of_mvpoly_lem_13 {α β : Type} {b : ℕ} {P : MvPolynomial (α ⊕ β) ℤ} (hP : aux_sym_270 2 b P)
    (m : α →₀ ℕ) : aux_sym_270 2 b ((sumAlgEquiv ℤ α β P).coeff m) := by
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
  · have hn' : m.sumElim n ∈ P.support := by rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
    exact (aux_sym_8921 n).trans ((le_totalDegree hn').trans hP.1)
  · refine le_trans ?_ hP.2
    unfold mvpolyCoeffSumDef_18
    rw [Finset.sum_congr rfl fun n _ => by rw [hc n]]
    rw [← Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun x _ y _ hxy => hinj hxy]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun n hn => ?_)
    rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn

private theorem aux_le_lem_3293 {G G' : ℕ → ℕ} (hG : Lift G G') {g k b i : ℕ} (hk : k ≤ b) (hb : b ≤ G^[i] g)
    (hi : i ≤ 96) : 2 ^ k * b ≤ G' g := by
  have h1 : 2 ^ k ≤ G^[i + 1] g := (Nat.pow_le_pow_right (by norm_num) hk).trans (hG.1.aux_sym_1341 hb)
  have h2 : b ≤ G^[i + 1] g := hG.1.up hb (Nat.le_succ i)
  exact hG.le (hG.1.aux_sym_351 h1 h2) (by omega)

private theorem mvpoly_aeval_lem_58 {α β F : Type} [CommRing F] (c : α → F) (i : β) (P : MvPolynomial (α ⊕ β) ℤ) :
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

private theorem mvpoly_aeval_of_list_lem_5 {α β F : Type} [CommRing F] (c : α → F) (l : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
      l.foldr (fun i Q => pderiv i Q) (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldr]; rw [mvpoly_aeval_lem_58, ih]

private theorem aeval_of_mvpoly_lem_37 {α α' β β' F : Type} [CommRing F] (c : α' → F) (f : α → α') (g : β → β')
    (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α' ⊕ β' → MvPolynomial β' F) (rename (Sum.map f g) Q) =
      rename g (aeval (Sum.elim (fun a => C (c (f a))) X : α ⊕ β → MvPolynomial β F) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with a | b <;> simp [hp]

private theorem aeval_of_mvpoly_lem_41 {α β F : Type} [Field F] (c : α → F) (t : β → F) (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval t (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) Q) = aeval (Sum.elim c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem mvpoly_alg_hom_lem_30 {α β F : Type} [CommRing F] (c : α → F) (P : MvPolynomial (α ⊕ β) ℤ) :
    map (aeval c : MvPolynomial α ℤ →ₐ[ℤ] F).toRingHom (sumAlgEquiv ℤ β α (rename Sum.swap P)) =
      aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem mvpoly_aeval_le_lem_16 {α β F : Type} [CommRing F] (f : α → MvPolynomial β F)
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

private theorem card_lt_of_mvpoly_aeval_lem (h_step_26491 : AuxNs200) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [DecidableEq σ] [Field F] [CharZero F] {S : AuxNs343 σ} {c : S.γ → F} {t : σ → F} (hS : S.AuxNs32 g)
    (h_step_31185 : S.aux_sym_6738 c t) (H : MvPolynomial (S.U ⊕ S.T) ℤ) (h_step_53716 : aux_sym_388 g H) (h_step_42719 : aeval (S.aux_decl_202 c t) H = 0)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H ≠ 0) :
    ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G' g) ∧ S'.aux_sym_6738 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      S'.T.card < S.T.card := by
  set μ := aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H with h_step_44800
  obtain ⟨l, j, hl, hE⟩ := h_step_26491 σ F F S.T (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) t μ h_step_31185.2
    (by rw [Algebra.algebraMap_self, map_id]; exact hμ) (by rw [h_step_44800, aeval_of_mvpoly_lem_41]; exact h_step_42719)
  have hl' : l.length ≤ g := hl.trans ((mvpoly_aeval_le_lem_16 _ (fun i => by
    rcases i with a | b
    · simp
    · simp [totalDegree_X]) H).trans h_step_53716.1)
  have aux_sym_4939 : g ≤ G^[1] g := hG.1.aux_sym_582 1 g
  refine ⟨AuxNs343.mk S.γ S.U S.H (S.T.erase j) (Function.update S.R j (rename (Sum.map Subtype.val Subtype.val)
      (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H))), c, ⟨?_, ?_, ?_⟩, ⟨h_step_31185.1, ?_⟩, fun j' => ⟨j', rfl⟩,
    Finset.card_erase_lt_of_mem j.2⟩
  · exact hS.1.trans (hG.le aux_sym_4939 (by norm_num))
  · exact fun i => aux_lem_30828 (hS.2.1 i) (hG.le aux_sym_4939 (by norm_num))
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := mvpoly_of_list_lem h_step_53716 (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine aux_lem_30828 (of_mvpoly_lem_327 hd ?_) (aux_le_lem_3293 hG hl' aux_sym_4939 (by norm_num))
      exact Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
    · simp only [Function.update_of_ne hi]
      exact aux_lem_30828 (hS.2.2 i) (hG.le aux_sym_4939 (by norm_num))
  · have h_step_55675 : (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (Function.update S.R j
        (rename (Sum.map Subtype.val Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i) :
          MvPolynomial σ F)) = Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
            (rename Subtype.val (l.foldr (fun i P => pderiv i P) μ)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [aeval_of_mvpoly_lem_37, mvpoly_aeval_of_list_lem_5]
      · simp only [Function.update_of_ne hi]
    exact h_step_55675 ▸ hE

private theorem card_lt_of_mvpoly_aeval_lem_2 (h_step_26491 : AuxNs200) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [Field F] [CharZero F] {S : AuxNs343 σ} {c : S.γ → F} {t : σ → F} (hS : S.AuxNs32 g) (h_step_31185 : S.aux_sym_6738 c t)
    (H : MvPolynomial (S.U ⊕ S.T) ℤ) (h_step_8519 : H ≠ 0) (h_step_53716 : aux_sym_388 g H)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H = 0) :
    ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G' g) ∧ S'.aux_sym_6738 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      S'.T = S.T ∧ S'.U.card < S.U.card := by
  classical
  have h_step_4308 : sumAlgEquiv ℤ S.T S.U (rename Sum.swap H) ≠ 0 := by
    have h1 := (rename_injective (R := ℤ) _ Sum.swap_leftInverse.injective).ne h_step_8519
    rw [map_zero] at h1
    exact fun h => h1 ((sumAlgEquiv ℤ S.T S.U).injective (h.trans (map_zero _).symm))
  obtain ⟨α, hα⟩ := ne_zero_iff.mp h_step_4308
  set h := (sumAlgEquiv ℤ S.T S.U (rename Sum.swap H)).coeff α with h_step_45035
  have h_step_28942 : aux_sym_270 2 g h :=
    coeff_of_mvpoly_lem_13 (of_mvpoly_lem_327 h_step_53716 Sum.swap_leftInverse.injective) α
  have aux_sym_1515 : aeval (fun u : S.U => c u) h = 0 := by
    have := congrArg (fun p => p.coeff α) (mvpoly_alg_hom_lem_30 (fun u : S.U => c u) H)
    rw [coeff_map, hμ] at this
    simpa using this
  obtain ⟨l, j, hl, hE⟩ := h_step_26491 S.γ ℤ F S.U S.H c h h_step_31185.1
    (fun h0 => hα ((map_injective _ (RingHom.injective_int (algebraMap ℤ F))) (h0.trans (map_zero _).symm)))
    aux_sym_1515
  have aux_sym_4939 : g ≤ G^[1] g := hG.1.aux_sym_582 1 g
  refine ⟨AuxNs343.mk S.γ (S.U.erase j) (Function.update S.H j (rename Subtype.val (l.foldr (fun i P => pderiv i P) h)))
    S.T S.R, c, ⟨?_, ?_, ?_⟩, ⟨hE, h_step_31185.2⟩, fun j' => ⟨j', rfl⟩, rfl, Finset.card_erase_lt_of_mem j.2⟩
  · exact hS.1.trans (hG.le aux_sym_4939 (by norm_num))
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      exact aux_lem_30828 (of_mvpoly_lem_327 (mvpoly_of_list_lem h_step_28942 l) Subtype.val_injective)
        (aux_le_lem_3293 hG (hl.trans h_step_28942.1) aux_sym_4939 (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact aux_lem_30828 (hS.2.1 i) (hG.le aux_sym_4939 (by norm_num))
  · exact fun i => aux_lem_30828 (hS.2.2 i) (hG.le aux_sym_4939 (by norm_num))

private theorem finset_of_mvpoly_lem_4 {γ E F : Type} [Fintype γ] [Fintype E] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (h : mvpolyFinsetAevalDef_14 U H c) (d : E → F) :
    mvpolyFinsetAevalDef_14 (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) 0) (Sum.elim c d) := by
  classical
  refine ⟨fun i hi => ?_, fun v aux_sym_6589 hrel => ?_⟩
  · rcases i with j | e
    · simp only [Finset.inl_mem_disjSum] at hi
      simpa [aeval_rename] using h.1 j hi
    · simp at hi
  · have hw : (fun j => v (Sum.inl j)) = 0 := h.2 _ (fun l hl => aux_sym_6589 _ (by simpa using hl)) fun j hj => by
      have := hrel (Sum.inl j) (by simpa using hj)
      rw [Fintype.sum_sum_type] at this
      simpa [pderiv_rename Sum.inl_injective, aeval_rename, aux_sym_6589] using this
    funext l
    rcases l with j | e
    · exact congrFun hw j
    · exact aux_sym_6589 _ (by simp)

private theorem card_le_of_number_field_mvpoly_lem (h_step_26491 : AuxNs200) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [DecidableEq σ] [Field F] [NumberField F] {S : AuxNs343 σ} {c : S.γ → F} {t : σ → F} (hσ : Fintype.card σ ≤ g)
    (hS : S.AuxNs32 g) (h_step_31185 : S.aux_sym_6738 c t) (r : ℝ) (P : MvPolynomial S.T F) (hP0 : P ≠ 0) (h_step_28935 : P.totalDegree ≤ g)
    (h_step_35345 : ∀ α, ht (P.coeff α) ≤ r) (h_step_26073 : eval (fun i : S.T => t i) P = 0) :
    ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G' g) ∧ S'.aux_sym_6738 c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
      S'.T.card < S.T.card := by
  classical
  let E := S.T → Fin (g + 1)
  let dec : E → S.T →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  let code : (S.T →₀ ℕ) → E := fun m i => ⟨min (m i) g, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hdc : ∀ m ∈ P.support, dec (code m) = m := fun m hm => by
    ext i
    simp only [dec, code, Finsupp.coe_equivFunOnFinite_symm]
    exact min_eq_left ((sum_le_lem_311 m i).trans ((le_totalDegree hm).trans h_step_28935))
  let d : E → F := fun e => P.coeff (dec e)
  let aux_sym_3628 : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ :=
    ∑ m ∈ P.support, X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1)
  have h_step_15531 : aeval (Sum.elim (fun a => C (Sum.elim c d a)) X : (S.γ ⊕ E) ⊕ S.T → MvPolynomial S.T F) aux_sym_3628 = P := by
    conv_rhs => rw [P.as_sum]
    simp only [aux_sym_3628, map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [d, hdc m hm]
    simp [monomial_eq]
  have h_step_23985 : Fintype.card E ≤ G^[2] g := by
    have h1 : Fintype.card E = (g + 1) ^ S.T.card := by simp [E]
    rw [h1]
    refine (Nat.pow_le_pow_right (Nat.succ_pos g) ((Finset.card_le_univ _).trans hσ)).trans ?_
    exact hG.1.aux_sym_32 (hG.1.aux_le_lem_9459 1 g) (hG.1.aux_sym_582 1 g)
  have hb₀ : Fintype.card E + (g + 1) ≤ G^[3] g :=
    hG.1.aux_sym_266 h_step_23985 (hG.1.up (hG.1.aux_le_lem_9459 1 g) (by norm_num))
  have h_step_54382 : aux_sym_270 2 (Fintype.card E + (g + 1)) aux_sym_3628 := by
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inr : S.T → (S.γ ⊕ E) ⊕ S.T) (monomial m (1 : ℤ))).trans
        ((aux_sym_5167.aux_sym_10678.AuxNs6472.mvpoly_sum_le_lem_13 m 1).trans ((le_totalDegree hm).trans h_step_28935))
      rw [totalDegree_X]
      omega
    · refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
      have h_step_12338 : ∀ m : S.T →₀ ℕ, mvpolyCoeffSumDef_18 (X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1) :
          MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ) ≤ 1 := fun m => by
        refine (le_of_mvpoly_lem_131 _ _).trans ?_
        rw [rename_monomial, aux_lem_10125]
        have : mvpolyCoeffSumDef_18 (X (Sum.inl (Sum.inr (code m))) : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ) = 1 :=
          aux_lem_10125 _ 1
        rw [this]; rfl
      refine (Finset.sum_le_sum fun m _ => h_step_12338 m).trans ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : P.support.card ≤ Fintype.card E := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card_of_injOn code (fun m _ => Finset.mem_univ _)
          fun m hm m' hm' h => by rw [← hdc m hm, ← hdc m' hm']; exact congrArg dec h
      exact hcard.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  obtain ⟨l, j, hl, hE⟩ := h_step_26491 σ F F S.T (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) t P h_step_31185.2
    (by rw [Algebra.algebraMap_self, map_id]; exact hP0) (by rw [← coe_aeval_eq_eval] at h_step_26073; exact h_step_26073)
  have aux_sym_4939 : g ≤ G^[1] g := hG.1.aux_sym_582 1 g
  refine ⟨AuxNs343.mk (S.γ ⊕ E) (S.U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (S.H j)) 0) (S.T.erase j)
    (Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
      (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) aux_sym_3628))), Sum.elim c d,
    ⟨?_, ?_, ?_⟩, ⟨finset_of_mvpoly_lem_4 h_step_31185.1 d, ?_⟩, ?_, Finset.card_erase_lt_of_mem j.2⟩
  · rw [Fintype.card_sum]
    exact hG.le (hG.1.aux_sym_266 (hS.1.trans (hG.1.aux_sym_582 2 g)) h_step_23985) (by norm_num)
  · intro i
    rcases i with i | e
    · exact aux_lem_30828 (of_mvpoly_lem_327 (hS.2.1 i) Sum.inl_injective) (hG.le aux_sym_4939 (by norm_num))
    · simp [aux_sym_388]
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := mvpoly_of_list_lem h_step_54382 (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine aux_lem_30828 (of_mvpoly_lem_327 hd (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩))
        (aux_le_lem_3293 hG (hl.trans (h_step_28935.trans (by omega))) hb₀ (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact aux_lem_30828 (of_mvpoly_lem_327 (hS.2.2 i) (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩))
        (hG.le aux_sym_4939 (by norm_num))
  · have h_step_55675 : (fun i => (aeval (Sum.elim (fun j => C (Sum.elim c d j)) X) (Function.update
        (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
          (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) aux_sym_3628)) i) : MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
          (rename Subtype.val (l.foldr (fun i P => pderiv i P) P)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [aeval_of_mvpoly_lem_37]
        simp only [id_eq]
        rw [mvpoly_aeval_of_list_lem_5, h_step_15531]
      · simp only [Function.update_of_ne hi]
        rw [aeval_of_mvpoly_lem_37]
        simp
    exact h_step_55675 ▸ hE
  · intro j'
    rcases j' with a | e
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (h_step_35345 _)

theorem aux_lem_21512 : auxDef_8546 := by
  intro h_step_26491 G G' hG g σ F _ _ _ S c t hσ hS h_step_31185
  classical
  refine ⟨fun ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ => ?_, fun r ⟨P, hP0, h_step_28935, h_step_35345, h_step_26073⟩ => card_le_of_number_field_mvpoly_lem h_step_26491 hG hσ hS h_step_31185 r P hP0 h_step_28935 h_step_35345 h_step_26073⟩
  by_cases hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H = 0
  · obtain ⟨S', c', h1, h2, h3, h4, h5⟩ := card_lt_of_mvpoly_aeval_lem_2 h_step_26491 hG hS h_step_31185 H h_step_8519 h_step_53716 hμ
    exact ⟨S', c', h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · obtain ⟨S', c', h1, h2, h3, h4⟩ := card_lt_of_mvpoly_aeval_lem h_step_26491 hG hS h_step_31185 H h_step_53716 h_step_42719 hμ
    exact ⟨S', c', h1, h2, h3, Or.inl h4⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs279
