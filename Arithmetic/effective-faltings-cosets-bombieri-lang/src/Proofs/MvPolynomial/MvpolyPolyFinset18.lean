module
public import Proofs.MvPolynomial.MvpolyPolyRingHom61
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2
public import Proofs.WittVector.WittGaloisNumberField

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs239.AuxNs1796
open aux_sym_4249 MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs5246 aux_sym_5167.aux_sym_10678.AuxNs6472

section Calculus
variable {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} {q q' : Polynomial (MvPolynomial σ ℤ)}

theorem aux_lem_27466 (h : aux_sym_388 a P) (hab : a ≤ b) : aux_sym_388 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

theorem mvpoly_lem_83 : aux_sym_388 a (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem aux_sym_413 : aux_sym_388 a (1 : MvPolynomial σ ℤ) := ⟨by simp, mvpoly_eq_lem_190.le.trans Nat.one_le_two_pow⟩

theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (aux_lem_10125 (Finsupp.single i 1) 1).le.trans (by norm_num)⟩

theorem aux_lem_8754 (h : aux_sym_388 a P) (h' : aux_sym_388 b Q) : aux_sym_388 (a + b) (P * Q) :=
  (aux_lem_28497 σ 2 a b P Q le_rfl).2.2.2.1 h h'

theorem aux_lem_9332 (h : aux_sym_388 a P) {k n : ℕ} (hk : k ≤ n) : aux_sym_388 (a * n) (P ^ k) := by
  refine aux_lem_27466 ?_ (Nat.mul_le_mul_left a hk)
  clear hk
  induction k with
  | zero => exact pow_zero P ▸ aux_sym_413
  | succ k ih => exact pow_succ P k ▸ aux_lem_8754 ih h

theorem prod_of_mvpoly_lem_2 {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i, aux_sym_388 a (f i)) {n : ℕ}
    (hn : t.card ≤ n) : aux_sym_388 (a * n) (∏ i ∈ t, f i) := by
  classical
  refine aux_lem_27466 ?_ (Nat.mul_le_mul_left a hn)
  clear hn
  induction t using Finset.induction_on with
  | empty => exact aux_sym_413
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add_one, add_comm]
    exact aux_lem_8754 (h i) ih

theorem aux_sym_10023 {τ : Type} (e : σ → τ) (h : aux_sym_388 a P) : aux_sym_388 (2 * a) (rename e P) := by
  rw [rename_eq_aeval]
  exact aux_lem_27466 ((aux_lem_28497 σ 2 a 1 P P le_rfl).2.2.2.2.2 τ (X ∘ e) h fun i => mvpoly_lem_226 (e i))
    (by omega)

theorem aux_lem_7283 (h : AuxNs4315 a q) (hab : a ≤ b) : AuxNs4315 b q :=
  ⟨h.1.trans hab, fun k => aux_lem_27466 (h.2 k) hab⟩

theorem poly_lem_107 (h : aux_sym_388 a P) : AuxNs4315 a (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [h, mvpoly_lem_83]

theorem mvpoly_poly_lem_37 : AuxNs4315 1 (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [aux_sym_413, mvpoly_lem_83]

theorem aux_lem_15297 (h : aux_sym_388 a P) (h' : AuxNs4315 b q) : AuxNs4315 (a + b) (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le P q).trans (h'.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]
    exact aux_lem_8754 h (h'.2 k)⟩

theorem aux_lem_18232 (h : AuxNs4315 a q) (h' : AuxNs4315 b q') : AuxNs4315 (2 * (a + b)) (q * q') := by
  have deg : (q * q').natDegree ≤ a + b := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1)
  refine ⟨deg.trans (by omega), fun k => ?_⟩
  by_cases hk : a + b < k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt hk)]
    exact mvpoly_lem_83
  have term : ∀ x : ℕ × ℕ, aux_sym_388 (a + b) (q.coeff x.1 * q'.coeff x.2) := fun x => aux_lem_8754 (h.2 _) (h'.2 _)
  rw [Polynomial.coeff_mul]
  refine ⟨totalDegree_finsetSum_le fun x _ => (term x).1.trans (by omega), (sum_le_of_mvpoly_finset_lem_16 _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 ^ (a + b)) fun x _ => (term x).2).trans ?_)⟩
  rw [Finset.Nat.card_antidiagonal, smul_eq_mul, two_mul (a + b), pow_add 2 (a + b) (a + b)]
  exact Nat.mul_le_mul_right _ ((Nat.succ_le_succ (not_lt.1 hk)).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))

theorem aux_lem_5247 (h : AuxNs4315 a q) (l : ℕ) : AuxNs4315 (4 ^ l * a) (q ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero q, ← Polynomial.C_1]
    exact poly_lem_107 aux_sym_413
  | succ l ih =>
    have ha : a ≤ 4 ^ l * a := Nat.le_mul_of_pos_left a (by positivity)
    rw [pow_succ q, pow_succ' 4, mul_assoc]
    exact aux_lem_7283 (aux_lem_18232 ih h) (by omega)

end Calculus

variable {γ Φ B : Type} [Fintype B] {s A : ℕ}

theorem aux_lem_12384 (𝓜 : AuxNs400 γ s Φ B) (l c W D₀ : ℕ) (aux_sym_4494 : AuxNs2085 B s A) :
    mvpolyPolyAlgHomDef_33 𝓜 l c W D₀ (polyDef_76 𝓜 A l c W D₀ aux_sym_4494) := by
  unfold mvpolyPolyAlgHomDef_33
  dsimp only
  refine ⟨fun f => by simp [polyDef_76], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [polyDef_76, mvpolyProdDef_6, map_mul, map_pow, map_prod, eq_of_mvpoly_lem_215, aux_eq_lem_2727, aux_eq_lem_3544,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (aux_sym_3563 κ x) (aux_lem_19513 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eq_of_mvpoly_lem_215, aux_eq_lem_2727, aux_eq_lem_3544] at h
    simp only [polyDef_76, Sum.elim_inl, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, eq_of_mvpoly_poly_lem_59, map_mul, aux_eq_lem_3544]
    linear_combination (x (.inr (f, true)) * aux_sym_7206 κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [polyDef_76, Sum.elim_inr, Sum.elim_inl, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, map_mul, aux_eq_lem_3544]
  · have he := f.aux_le_lem_3148 i
    have h := congrArg (aux_sym_3563 κ x) (aux_lem_19513 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.aux_decl_961 i + f.aux_decl_401)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eq_of_mvpoly_lem_215, aux_eq_lem_2727, aux_eq_lem_3544] at h
    simp only [polyDef_76, Sum.elim_inr, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, eq_of_mvpoly_poly_lem_44, eq_of_mvpoly_poly_lem_59, map_mul, map_pow, aux_eq_lem_2727]
    linear_combination (x (.inr (f, false)) ^ (f.aux_decl_961 i + f.aux_decl_401).toNat *
      aux_sym_7206 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.aux_le_lem_4225 l c W
    have h := congrArg (aux_sym_3563 κ x) (aux_lem_19513 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.sumDef_49 l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eq_of_mvpoly_lem_215, aux_eq_lem_2727, aux_eq_lem_3544] at h
    simp only [polyDef_76, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, eq_of_mvpoly_poly_lem_44, eq_of_mvpoly_poly_lem_59]
    linear_combination (aux_sym_7206 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.aux_sym_4184 f.1)) ^ l) * h
  · simp only [polyDef_76, Option.elim, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, map_mul, aux_eq_lem_2727]
  · have he := f.aux_le_lem_3148 i
    have h := congrArg (aux_sym_3563 κ x) (aux_lem_19513 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.aux_decl_961 i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eq_of_mvpoly_lem_215, aux_eq_lem_2727, aux_eq_lem_3544] at h
    simp only [polyDef_76, Option.elim, eq_of_mvpoly_poly_lem_9, poly_eq_of_mvpoly_lem_28, mvpoly_poly_eq_lem_99, eq_of_mvpoly_poly_lem_44, map_mul, map_pow, aux_eq_lem_2727]
    linear_combination (x (.inr (f, false)) ^ (-f.aux_decl_961 i).toNat * Ξ) * h

def auxDef_8890 (b n l E : ℕ) : ℕ := 2 * b * (l + 1) + 2 * E * n + 3 * E + 4 ^ l * (2 * b) + 1

theorem of_card_lem_50 {𝓜 : AuxNs400 γ s Φ B} {b n l c W D₀ E g : ℕ} (h : AuxNs4843 b 𝓜)
    (hn : Fintype.card (AuxNs2085 B s A) ≤ n) (hE : A + W + D₀ + 1 ≤ E) (hg : auxDef_8890 b n l E ≤ g)
    (aux_sym_4494 : AuxNs2085 B s A) : auxDef_5707 g (polyDef_76 𝓜 A l c W D₀ aux_sym_4494) := by
  classical
  obtain ⟨hdl, hW, h_step_16731, hmp, -⟩ := h
  have aux_sym_9758 : ∀ {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, AuxNs4315 b q →
      AuxNs4315 (2 * b) (q.map (mvpolyRingHomAlgHomDef_4 γ B s A)) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact aux_sym_10023 _ (hq.2 k)⟩
  have dl : aux_sym_388 (2 * b) (mvpolyRingHomAlgHomDef_4 γ B s A 𝓜.dl) := aux_sym_10023 _ hdl
  have u : ∀ f : AuxNs2085 B s A, aux_sym_388 1 (auxDef_1356 (γ := γ) f) := fun _ => mvpoly_lem_226 _
  have w : ∀ f : AuxNs2085 B s A, aux_sym_388 1 (mvpolyDef_42 (γ := γ) f) := fun _ => mvpoly_lem_226 _
  have aux_sym_6707 : ∀ f : AuxNs2085 B s A, aux_sym_388 (2 * E) ((auxDef_1356 (γ := γ) f * mvpolyDef_42 f) ^ (A + W + D₀ + 1)) := fun f =>
    aux_lem_9332 (aux_lem_8754 (u f) (w f)) hE
  have den : aux_sym_388 (2 * b * (l + 1) + 2 * E * n) (mvpolyProdDef_6 𝓜 A l (A + W + D₀ + 1)) :=
    aux_lem_8754 (aux_lem_9332 dl le_rfl) (prod_of_mvpoly_lem_2 _ aux_sym_6707 hn)
  have cof : ∀ f j x y, aux_sym_388 (2 * b * (l + 1) + 2 * E * n + 1 * E + 1 * E)
      (mvpolyDef_151 𝓜 A l (A + W + D₀ + 1) f j x y) := fun f j x y =>
    aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (aux_lem_9332 dl (Nat.sub_le _ _))
      (prod_of_mvpoly_lem_2 _ aux_sym_6707 ((Finset.card_le_univ _).trans hn))) (aux_lem_9332 (u f) ((Nat.sub_le _ _).trans hE)))
      (aux_lem_9332 (w f) ((Nat.sub_le _ _).trans hE))
  have hb : 2 * b ≤ 4 ^ l * (2 * b) := Nat.le_mul_of_pos_left _ (by positivity)
  rw [auxDef_8890] at hg
  generalize 2 * b * (l + 1) + 2 * E * n = Z at den cof hg
  refine ⟨aux_lem_27466 den (by omega), aux_lem_7283 (aux_sym_9758 hW) (by omega),
    fun f => aux_lem_7283 (aux_lem_15297 (cof _ _ _ _) (aux_lem_5247 (aux_sym_9758 (h_step_16731 _)) l)) (by omega),
    ?_, ?_, ?_, ?_⟩
  · rintro f (a | _ | i)
    · exact aux_lem_7283 (aux_lem_15297 (aux_lem_8754 (cof _ _ _ _) (w f)) (aux_sym_9758 (h_step_16731 a))) (by omega)
    · exact aux_lem_7283 (poly_lem_107 (aux_lem_8754 den (w f))) (by omega)
    · have he := f.aux_le_lem_3148 i
      have hε : f.aux_decl_401 ≤ 1 := by
        unfold AuxNs2085.aux_decl_401
        split_ifs <;> omega
      have hk : (f.aux_decl_961 i + f.aux_decl_401).toNat ≤ E := by omega
      exact aux_lem_7283 (aux_lem_15297 (aux_lem_8754 (cof _ _ _ _) (aux_lem_9332 (u f) hk)) (aux_sym_9758 (h_step_16731 _)))
        (by omega)
  · rintro f (_ | i)
    · exact ⟨Nat.zero_le _, fun _ => mvpoly_lem_83⟩
    · exact aux_lem_7283 (aux_sym_9758 (h_step_16731 _)) (by omega)
  · rintro f (_ | i)
    · exact aux_lem_7283 mvpoly_poly_lem_37 (by omega)
    · exact aux_lem_7283 (aux_sym_9758 (hmp _)) (by omega)
  · rintro f (_ | i)
    · exact aux_lem_7283 (poly_lem_107 (aux_lem_8754 den (u f))) (by omega)
    · have he := f.aux_le_lem_3148 i
      have hk : (-f.aux_decl_961 i).toNat ≤ E := by omega
      exact aux_lem_7283 (aux_lem_15297 (aux_lem_8754 (cof _ _ _ _) (aux_lem_9332 (u f) hk)) mvpoly_poly_lem_37)
        (by omega)

theorem card_le_lem_191 {b A' : ℕ} (hB : Fintype.card B ≤ b) (hs : s ≤ b) (hA : A ≤ A') :
    Fintype.card (AuxNs2085 B s A) ≤ b * (3 * (2 * A' + 1) ^ b) := by
  have card : Fintype.card (Set.Icc (-(A : ℤ)) A) ≤ 2 * A' + 1 := by
    have h := Int.card_fintype_Icc_of_le (a := -(A : ℤ)) (b := A) (by omega)
    omega
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul hB (Nat.mul_le_mul_left 3
    ((Nat.pow_le_pow_left card s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)))

end aux_sym_5167.aux_sym_10678.AuxNs239.AuxNs1796
