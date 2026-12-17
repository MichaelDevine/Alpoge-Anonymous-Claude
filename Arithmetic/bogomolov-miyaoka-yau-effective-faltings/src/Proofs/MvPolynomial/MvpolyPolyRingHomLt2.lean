module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom26
public import Proofs.MvPolynomial.MvpolyPolyAlgHom29
public import Proofs.MvPolynomial.MvpolyPolyAlgHom31
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs1790
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aux_lem_33434 {b : ℕ} : ∀ {n : ℕ} {f g : Fin n → ℕ}, (∀ i, f i < b) → (∀ i, g i < b) →
    ∑ i, f i * b ^ (i : ℕ) = ∑ i, g i * b ^ (i : ℕ) → f = g
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | n + 1, f, g, hf, hg, h => by
    have e : ∀ u : Fin (n + 1) → ℕ, ∑ i, u i * b ^ (i : ℕ) = u 0 + b * ∑ i : Fin n, u i.succ * b ^ (i : ℕ) := by
      intro u
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    rw [e f, e g] at h
    have hb : 0 < b := (Nat.zero_le _).trans_lt (hf 0)
    have h0 : f 0 = g 0 := by
      have := congrArg (· % b) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using this
    have h1 := aux_lem_33434 (f := fun i => f i.succ) (g := fun i => g i.succ) (fun _ => hf _) (fun _ => hg _) (by
      have := congrArg (· / b) h
      simpa [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), Nat.div_eq_of_lt (hg 0)] using this)
    funext i
    exact Fin.cases h0 (fun j => congrFun h1 j) i

theorem sum_lt_lem_4 {b : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < b) → ∑ i, f i * b ^ (i : ℕ) < b ^ n
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun (i : Fin n) _ =>
      show f i.succ * b ^ ((i.succ : Fin (n + 1)) : ℕ) = b * (f i.succ * b ^ (i : ℕ)) by
        rw [Fin.val_succ, pow_succ]; ring, ← Finset.mul_sum]
    have h := sum_lt_lem_4 (f := fun i => f i.succ) fun _ => hf _
    have h0 := hf 0
    have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    rw [pow_succ, mul_comm (b ^ n)]
    simp only [Fin.val_zero, pow_zero, mul_one]
    nlinarith

variable {E σ : Type} [Field E] [Fintype σ] {s : ℕ}

def sumDef_186 (b : ℕ) (e : σ ≃ Fin s) (α : σ →₀ ℕ) (k : ℕ) : ℕ := ∑ j, α j * b ^ (e j : ℕ) + k * b ^ s

def aux_sym_2441 (b : ℕ) (e : σ ≃ Fin s) : Polynomial (MvPolynomial σ E) →+* Polynomial E :=
  Polynomial.eval₂RingHom (eval₂Hom Polynomial.C fun j => Polynomial.X ^ b ^ (e j : ℕ)) (Polynomial.X ^ b ^ s)

theorem sum_eq_lem_951 (b : ℕ) (e : σ ≃ Fin s) (α : σ →₀ ℕ) (k : ℕ) :
    sumDef_186 b e α k = ∑ i : Fin (s + 1), Fin.lastCases k (fun i => α (e.symm i)) i * b ^ (i : ℕ) := by
  rw [Fin.sum_univ_castSucc, sumDef_186, Fin.lastCases_last, Fin.val_last]
  simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
  congr 1
  rw [← e.sum_comp]
  simp

theorem aux_eq_lem_10990 {b : ℕ} (e : σ ≃ Fin s) {α β : σ →₀ ℕ} {k l : ℕ} (hα : ∀ j, α j < b) (hβ : ∀ j, β j < b)
    (hk : k < b) (hl : l < b) (h : sumDef_186 b e α k = sumDef_186 b e β l) : α = β ∧ k = l := by
  rw [sum_eq_lem_951, sum_eq_lem_951] at h
  have hd := aux_lem_33434 (b := b) (f := fun i : Fin (s + 1) => Fin.lastCases k (fun i => α (e.symm i)) i)
    (g := fun i : Fin (s + 1) => Fin.lastCases l (fun i => β (e.symm i)) i)
    (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hk, hα])
    (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hl, hβ]) h
  refine ⟨Finsupp.ext fun j => ?_, by simpa using congrFun hd (Fin.last s)⟩
  simpa using congrFun hd (e j).castSucc

theorem aux_lt_lem_299 {b : ℕ} (e : σ ≃ Fin s) {α : σ →₀ ℕ} (k : ℕ) (hα : ∀ j, α j < b) :
    sumDef_186 b e α k < (k + 1) * b ^ s := by
  have h : ∑ j, α j * b ^ (e j : ℕ) < b ^ s := by
    rw [← e.symm.sum_comp]
    simpa using sum_lt_lem_4 (f := fun i => α (e.symm i)) fun i => hα _
  rw [sumDef_186, add_mul, one_mul]
  omega

theorem poly_coeff_eq_of_mvpoly_lem (b : ℕ) (e : σ ≃ Fin s) (F : Polynomial (MvPolynomial σ E)) :
    aux_sym_2441 b e F = ∑ k ∈ F.support, ∑ α ∈ (F.coeff k).support,
      Polynomial.C ((F.coeff k).coeff α) * Polynomial.X ^ sumDef_186 b e α k := by
  rw [aux_sym_2441, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_eval₂Hom, eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_assoc, sumDef_186, pow_add]
  congr 1
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact mul_comm _ _

theorem coeff_sum_eq_of_mvpoly_lem_31 (b : ℕ) (e : σ ≃ Fin s) (F : Polynomial (MvPolynomial σ E)) (n : ℕ) :
    (aux_sym_2441 b e F).coeff n = ∑ k ∈ F.support, ∑ α ∈ (F.coeff k).support,
      if n = sumDef_186 b e α k then (F.coeff k).coeff α else 0 := by
  simp only [poly_coeff_eq_of_mvpoly_lem, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]

def mvpolyPolyCoeffDef_27 (b : ℕ) (F : Polynomial (MvPolynomial σ E)) : Prop :=
  F.natDegree < b ∧ ∀ k, ∀ α ∈ (F.coeff k).support, ∀ j, α j < b

theorem coeff_eq_of_mvpoly_poly_lem_7 {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : mvpolyPolyCoeffDef_27 b F)
    {k : ℕ} {α : σ →₀ ℕ} (h : (F.coeff k).coeff α ≠ 0) :
    (aux_sym_2441 b e F).coeff (sumDef_186 b e α k) = (F.coeff k).coeff α := by
  classical
  have hk : k ∈ F.support := Polynomial.mem_support_iff.2 fun h' => h (by simp [h'])
  have hα : α ∈ (F.coeff k).support := mem_support_iff.2 h
  have hlt : ∀ k' ∈ F.support, k' < b := fun k' hk' => (Polynomial.le_natDegree_of_mem_supp k' hk').trans_lt hF.1
  rw [coeff_sum_eq_of_mvpoly_lem_31, Finset.sum_eq_single_of_mem k hk, Finset.sum_eq_single_of_mem α hα, ite_eq_left rfl]
  · intro β hβ aux_sym_8036
    exact ite_eq_right fun h' => aux_sym_8036 (aux_eq_lem_10990 e (hF.2 k α hα) (hF.2 k β hβ) (hlt k hk) (hlt k hk) h').1.symm
  · intro k' hk' aux_sym_8036
    refine Finset.sum_eq_zero fun β hβ => ite_eq_right fun h' => aux_sym_8036 ?_
    exact (aux_eq_lem_10990 e (hF.2 k α hα) (hF.2 k' β hβ) (hlt k hk) (hlt k' hk') h').2.symm

omit [Fintype σ] in
theorem aux_sym_7248 {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : mvpolyPolyCoeffDef_27 b F)
    (n : ℕ) :
    (aux_sym_2441 b e F).coeff n = 0 ∨ ∃ k α, (aux_sym_2441 b e F).coeff n = (F.coeff k).coeff α := by
  classical
  let : Fintype σ := Fintype.ofEquiv _ e.symm
  by_cases h : ∃ k ∈ F.support, ∃ α ∈ (F.coeff k).support, n = sumDef_186 b e α k
  · obtain ⟨k, -, α, hα, rfl⟩ := h
    exact Or.inr ⟨k, α, coeff_eq_of_mvpoly_poly_lem_7 e hF (mem_support_iff.1 hα)⟩
  · push Not at h
    refine Or.inl ?_
    rw [coeff_sum_eq_of_mvpoly_lem_31]
    exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun α hα => ite_eq_right (h k hk α hα)

omit [Fintype σ] in
theorem poly_eq_of_mvpoly_lem_10 {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : F.Monic)
    (hb : mvpolyPolyCoeffDef_27 b F) : (aux_sym_2441 b e F).Monic ∧ (aux_sym_2441 b e F).natDegree = F.natDegree * b ^ s := by
  classical
  let : Fintype σ := Fintype.ofEquiv _ e.symm
  have h0 : sumDef_186 b e 0 F.natDegree = F.natDegree * b ^ s := by simp [sumDef_186]
  have h1 : (F.coeff F.natDegree).coeff 0 ≠ 0 := by simp [hF.coeff_natDegree]
  have htop : (aux_sym_2441 b e F).coeff (F.natDegree * b ^ s) = 1 := by
    rw [← h0, coeff_eq_of_mvpoly_poly_lem_7 e hb h1, hF.coeff_natDegree, AddMonoidAlgebra.coeff_one_zero]
  have hle : ∀ k ∈ F.support, ∀ α ∈ (F.coeff k).support, sumDef_186 b e α k ≤ F.natDegree * b ^ s := by
    intro k hk α hα
    rcases (Polynomial.le_natDegree_of_mem_supp k hk).lt_or_eq with aux_sym_5302 | rfl
    · exact (aux_lt_lem_299 e k (hb.2 k α hα)).le.trans (Nat.mul_le_mul_right _ aux_sym_5302)
    · rw [hF.coeff_natDegree, ← C_1, support_C, ite_eq_right one_ne_zero, Finset.mem_singleton] at hα
      rw [hα, h0]
  have aux_sym_8921 : (aux_sym_2441 b e F).natDegree = F.natDegree * b ^ s := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [htop]; exact one_ne_zero)
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [coeff_sum_eq_of_mvpoly_lem_31]
    exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun α hα =>
      ite_eq_right (by have := hle k hk α hα; omega)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, aux_sym_8921, htop], aux_sym_8921⟩

omit [Fintype σ] in
theorem mvpoly_le_of_poly_coeff_lem {F : Polynomial (MvPolynomial σ E)} {D : ℕ}
    (h : ∀ k ∈ F.support, k + (F.coeff k).totalDegree ≤ D) :
    ((optionEquivLeft E σ).symm F).totalDegree ≤ D := by
  conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  rw [map_mul, map_pow]
  refine (totalDegree_mul _ _).trans ?_
  have e1 : (optionEquivLeft E σ).symm (Polynomial.C (F.coeff k)) = rename some (F.coeff k) := by
    simp [optionEquivLeft]
  rw [e1, optionEquivLeft_symm_X, totalDegree_X_pow]
  have := totalDegree_rename_le some (F.coeff k)
  have := h k hk
  omega

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, AuxNs3511.aux_sym_6714 h hb, hH⟩

theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : aux_sym_9536 g y 0 :=
  ⟨X none, X_ne_zero _, AuxNs3511.aux_sym_6714 hg (AuxNs3511.mvpoly_lem_226 _), by simp⟩

theorem aux_lem_11974 (N j : ℕ) : aux_sym_388 (N + 2 ^ N) (esymm (Fin N) ℤ j) := by
  have h := AuxNs1070.sum_of_mvpoly_lem_2 (g := N) (Finset.powersetCard j (Finset.univ : Finset (Fin N)))
    (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin N) ℤ)) fun t _ =>
      AuxNs3511.aux_sym_6714 (by simpa using t.card_le_univ)
        (AuxNs3511.prod_of_mvpoly_lem_2 t (fun i => (X i : MvPolynomial (Fin N) ℤ)) fun i _ => AuxNs3511.mvpoly_lem_226 i)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  exact AuxNs3511.aux_sym_6714 (by have := Nat.choose_le_two_pow N j; omega) h

theorem mvpoly_poly_le_of_card_lem {G : ℕ → ℕ} (hG : AuxNs32.AuxNs263 G) (hG' : aux_sym_8606 G) (B : AuxNs1828) {E σ : Type} [Field E] [IsAlgClosed E]
    [Algebra E B.K] [Fintype σ] {m : ℕ} {P Q : Polynomial (MvPolynomial σ E)} (hP : P.Monic) (hQ : Q.Monic)
    (hPQ : P ∣ Q) (hτ : Fintype.card B.τ ≤ m) (hσ : Fintype.card σ ≤ m) (h_step_17269 : Q.natDegree ≤ m)
    (aux_sym_9943 : ∀ k, (Q.coeff k).totalDegree ≤ m)
    (hQs : ∀ k α, aux_sym_9536 m B.y (algebraMap E B.K ((Q.coeff k).coeff α))) :
    P.natDegree ≤ m ∧ (∀ k, (P.coeff k).totalDegree ≤ 2 * m) ∧
      ∀ k α, aux_sym_9536 (auxDef_5010 G m) B.y (algebraMap E B.K ((P.coeff k).coeff α)) := by
  classical
  have h_step_17208 : Q ≠ 0 := hQ.ne_zero
  have h_step_28935 : P.natDegree ≤ m := (Polynomial.natDegree_le_of_dvd hPQ h_step_17208).trans h_step_17269
  have hPc : ∀ k, (P.coeff k).totalDegree ≤ 2 * m := by
    have h_step_40429 : ((optionEquivLeft E σ).symm Q).totalDegree ≤ 2 * m :=
      mvpoly_le_of_poly_coeff_lem fun k hk => by
        have := Polynomial.le_natDegree_of_mem_supp k hk
        have := aux_sym_9943 k
        omega
    have hle := totalDegree_le_of_dvd_of_isDomain (map_dvd (optionEquivLeft E σ).symm hPQ)
      ((map_ne_zero_iff _ (optionEquivLeft E σ).symm.injective).2 h_step_17208)
    intro k
    have := totalDegree_coeff_optionEquivLeft_le E σ ((optionEquivLeft E σ).symm P) k
    rw [AlgEquiv.apply_symm_apply] at this
    omega
  refine ⟨h_step_28935, hPc, fun k α => ?_⟩
  set m' := (2 * m + 1) ^ (m + 1) with hm'
  have h_step_18440 : 2 * m + 1 ≤ m' := Nat.le_self_pow (by omega) _
  have h_step_29513 : mvpolyPolyCoeffDef_27 (2 * m + 1) P := ⟨by omega, fun k α hα j =>
    ((monomial_le_degreeOf j hα).trans (degreeOf_le_totalDegree _ _)).trans_lt (by have := hPc k; omega)⟩
  have h_step_53993 : mvpolyPolyCoeffDef_27 (2 * m + 1) Q := ⟨by omega, fun k α hα j =>
    ((monomial_le_degreeOf j hα).trans (degreeOf_le_totalDegree _ _)).trans_lt (by have := aux_sym_9943 k; omega)⟩
  set e := Fintype.equivFin σ
  obtain ⟨h_step_1237, h_step_43576⟩ := poly_eq_of_mvpoly_lem_10 e hP h_step_29513
  obtain ⟨h_step_30683, h_step_22423⟩ := poly_eq_of_mvpoly_lem_10 e hQ h_step_53993
  have aux_sym_5406 : ∀ d ≤ m, d * (2 * m + 1) ^ Fintype.card σ ≤ m' := fun d hd =>
    (Nat.mul_le_mul (hd.trans (by omega : m ≤ 2 * m + 1)) (Nat.pow_le_pow_right (by omega) hσ)).trans
      (le_of_eq (pow_succ' _ _).symm)
  have hPN : (aux_sym_2441 (2 * m + 1) e P).natDegree ≤ m' := h_step_43576 ▸ aux_sym_5406 _ h_step_28935
  have h_step_17581 : (aux_sym_2441 (2 * m + 1) e Q).natDegree ≤ m' := h_step_22423 ▸ aux_sym_5406 _ h_step_17269
  have hfb : 1 ≤ auxDef_5010 G m := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hG'.aux_sym_117 _))
  by_cases h0 : (P.coeff k).coeff α = 0
  · rw [h0, map_zero]
    exact aux_lem_19447 _ hfb
  have aux_sym_5102 : ∀ ρ ∈ (aux_sym_2441 (2 * m + 1) e P).roots,
      aux_sym_9536 (G (2 * m' + 2)) B.y (algebraMap E B.K ρ) := by
    intro ρ hρ
    refine aux_lem_26023 hG.2.2.2.2.2.2.2.2.1 B (R := (aux_sym_2441 (2 * m + 1) e Q).map (algebraMap E B.K))
      (h_step_30683.map _).ne_zero (Polynomial.natDegree_map_le.trans h_step_17581) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]
      rcases aux_sym_7248 e h_step_53993 i with h | ⟨k', α', h⟩
      · rw [h, map_zero]
        exact aux_lem_19447 _ (by omega)
      · rw [h]
        exact aux_sym_10705 (by omega) (hQs k' α')
    · have := ((Polynomial.mem_roots'.1 hρ).2.dvd (map_dvd (aux_sym_2441 (2 * m + 1) e) hPQ)).eq_zero
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, this, map_zero]
  have hn : sumDef_186 (2 * m + 1) e α k ≤ (aux_sym_2441 (2 * m + 1) e P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [coeff_eq_of_mvpoly_poly_lem_7 e h_step_29513 h0]; exact h0)
  rw [← coeff_eq_of_mvpoly_poly_lem_7 e h_step_29513 h0,
    Polynomial.coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree hn, h_step_1237.leadingCoeff, one_mul]
  set j := (aux_sym_2441 (2 * m + 1) e P).natDegree - sumDef_186 (2 * m + 1) e α k
  set l := (aux_sym_2441 (2 * m + 1) e P).roots.toList with hl
  have hlen : l.length ≤ m' := by rw [hl, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]; exact hPN
  let f : Fin l.length → B.K := fun i => algebraMap E B.K (l.get i)
  have hf : ∀ i, aux_sym_9536 (G (2 * m' + 2) + m') B.y (f i) := fun i =>
    aux_sym_10705 (by omega) (aux_sym_5102 _ (Multiset.mem_toList.1 (List.get_mem l i)))
  have hx : aeval f (C ((-1) ^ j) * esymm (Fin l.length) ℤ j) =
      algebraMap E B.K ((-1) ^ j * (aux_sym_2441 (2 * m + 1) e P).roots.esymm j) := by
    have hfl : f = algebraMap E B.K ∘ l.get := rfl
    simp only [map_mul, map_pow, map_neg, map_one]
    congr 1
    rw [hfl, MvPolynomial.aeval_algebraMap_apply, aeval_esymm_eq_multiset_esymm, Fin.univ_val_map,
      List.ofFn_get, hl, Multiset.coe_toList]
  have h2 : 2 ^ l.length ≤ G (2 * m' + 2) :=
    ((Nat.pow_le_pow_right (by norm_num) (by omega : l.length ≤ 2 * m' + 2 + 2)).trans
      (Nat.pow_le_pow_left (by omega) _)).trans (hG'.2 _)
  refine (hG.2.1 B _ (Fin l.length)).1 f _ hf ⟨C ((-1) ^ j) * esymm (Fin l.length) ℤ j, 1, ?_, ?_, by simp, ?_⟩
  · have hr : G (2 * m' + 2) = G (2 * (2 * m + 1) ^ (m + 1) + 2) := rfl
    exact AuxNs3511.aux_sym_6714 (by omega)
      (AuxNs1070.aux_lem_8754 (AuxNs3511.mvpoly_lem_66 (g := 0) _ (by simp)) (aux_lem_11974 l.length j))
  · simpa using AuxNs3511.mvpoly_lem_66 (σ := Fin l.length) (g := G (2 * m' + 2) + m') 1
      (by simpa using Nat.one_le_two_pow)
  · rw [map_one, one_mul, hx]

end AuxNs1790
end AuxNs3019.AuxNs3294
