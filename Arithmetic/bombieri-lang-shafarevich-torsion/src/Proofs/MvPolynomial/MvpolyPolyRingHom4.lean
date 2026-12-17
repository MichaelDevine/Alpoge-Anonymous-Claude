module

public import Proofs.WittVector.WittMvpolyPoly35
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

public section

namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P 0).1 h hP

private theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : g ≤ g') (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => aux_sym_6714 h (hq.2 k)⟩

private theorem aux_sym_10023 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem aux_lem_16499 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 g (-P) :=
  (aux_lem_31905 σ σ g g P 0).2.2.2.2.1 hP

private theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem mvpoly_lem_226 {σ : Type} (l : σ) : aux_sym_388 1 (X l : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 0 0).2.2.1 l

private theorem mvpoly_lem_83 {σ : Type} (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.1

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private def finsetDef_291 {ι β : Type} [DecidableEq ι] {T : Finset ι} (i : ι) (b : β) (l : T) :
    β ⊕ T.erase i :=
  if h : l.1 = i then .inl b else .inr ⟨l.1, Finset.mem_erase.2 ⟨h, l.2⟩⟩

private theorem eq_of_finset_lem_237 {ι β F : Type} [DecidableEq ι] {T : Finset ι} {i : ι}
    (b : β) (t : ι → F) (v : β → F) (aux_sym_6589 : v b = t i) :
    Sum.elim v (fun l : T.erase i => t l) ∘ finsetDef_291 i b = fun l : T => t l := by
  funext l
  by_cases h : l.1 = i
  · simp [finsetDef_291, h, aux_sym_6589]
  · simp [finsetDef_291, h]

theorem aux_lem_9349 : auxDef_4231 := by
  intro G G' hGG' h_step_24698 h_step_51424 ι F _ _ _ g T i t x _ hti hx
  have h_step_53332 := aux_lem_6251 G hGG'.1
  have hlt : ∀ b, b < G b := h_step_53332.1
  set w : T.erase i → F := fun l => t l
  set u : T → F := fun l => t l
  obtain ⟨μ, h_step_34433, h_step_29192, h_step_19882, h_step_33373, -⟩ := h_step_51424 _ F g w (t i) hti
  obtain ⟨ν, h_step_37846, h_step_40247, h_step_51379, h_step_52667, -⟩ := h_step_51424 _ F g u x hx
  set a := ν.leadingCoeff
  have aux_sym_1977 : AuxNs4315 (G g) (Polynomial.X - Polynomial.C (rename (finsetDef_291 i ()) a)) := by
    refine ⟨by rw [Polynomial.natDegree_X_sub_C]; have := hlt g; omega, fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa using aux_lem_16499 (aux_sym_10023 (finsetDef_291 i ()) (h_step_37846.2 ν.natDegree))
    · simpa using aux_sym_413 (G g)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using mvpoly_lem_83 (G g)
  obtain ⟨χ, e, h_step_41878, h_step_31564, h_step_40132⟩ := h_step_24698 (T.erase i) Unit (G g) (fun _ => μ)
    (Polynomial.X - Polynomial.C (rename (finsetDef_291 i ()) a)) (by have := hlt g; simp; omega)
    (fun _ => ⟨h_step_34433, h_step_29192⟩) aux_sym_1977 (Polynomial.monic_X_sub_C _)
  have h_step_48452 : mvpolyPolyAlgHomDef_9 w (aeval u a) χ = 0 := by
    have hs : Sum.elim (fun _ : Unit => t i) w ∘ finsetDef_291 i () = u :=
      eq_of_finset_lem_237 () t _ rfl
    refine h_step_40132 F w (fun _ => t i) _ (fun _ => h_step_33373) ?_
    simp [mvpolyPolyAlgHomDef_9, aeval_rename, hs]
  have hua : aeval u a ≠ 0 := h_step_51379
  let _ : Invertible (aeval u a) := invertibleOfNonzero hua
  have h_step_28251 : AuxNs4833 (G (G g)) w (aeval u a)⁻¹ := by
    refine ⟨χ.reverse, ⟨(Polynomial.reverse_natDegree_le χ).trans h_step_41878.1, fun k => ?_⟩, ⟨0, ?_⟩, ?_⟩
    · rw [Polynomial.coeff_reverse]
      exact h_step_41878.2 _
    · simpa [Polynomial.coeff_zero_reverse, h_step_31564] using pow_ne_zero e h_step_19882
    · rw [← invOf_eq_inv]
      exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ χ).2 h_step_48452
  obtain ⟨ρ, h_step_46986, h_step_25798, h_step_33735, hρr, -⟩ := h_step_51424 _ F (G (G g)) w _ h_step_28251
  set h : Polynomial (MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := Polynomial.X ^ ν.natDegree +
    Polynomial.C (X (.inl 1)) * ν.eraseLead.map (rename (finsetDef_291 i (0 : Fin 2))).toRingHom
  have h_step_35702 : G g ≤ G (G (G g)) := (hlt _).le.trans (hlt _).le
  have h_step_3438 : h.natDegree ≤ ν.natDegree := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans ?_)
    exact (Polynomial.eraseLead_natDegree_le _).trans (Nat.sub_le _ _)
  have h_step_47644 : h.Monic := by
    refine (Polynomial.monic_X_pow _).add_of_left (Polynomial.degree_lt_degree ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt (Polynomial.natDegree_map_le.trans_lt ?_)
    rw [Polynomial.natDegree_X_pow]
    exact (Polynomial.eraseLead_natDegree_le _).trans_lt (Nat.sub_lt h_step_40247 one_pos)
  have h_step_28942 : AuxNs4315 (G (G (G g))) h := by
    refine ⟨h_step_3438.trans (h_step_37846.1.trans h_step_35702), fun k => ?_⟩
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.eraseLead_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hk : k = ν.natDegree
    · simpa [hk] using aux_sym_413 _
    · simp only [hk, ↓reduceIte, zero_add]
      have hle : 1 + G g ≤ G (G (G g)) := by
        have := hlt (G g)
        have := hlt (G (G g))
        omega
      have hX : aux_sym_388 1 (X (.inl 1) : MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := mvpoly_lem_226 _
      have hr := aux_sym_10023 (finsetDef_291 i (0 : Fin 2)) (h_step_37846.2 k)
      exact aux_sym_6714 hle (aux_lem_8754 hX hr)
  obtain ⟨χ', e', h_step_11578, h_step_22088, h_step_32228⟩ := h_step_24698 (T.erase i) (Fin 2) (G (G (G g))) ![μ, ρ] h
    (by have := hlt (G (G g)); have := hlt (G g); have := hlt g; simp; omega)
    (by simp [Fin.forall_fin_two, h_step_29192, h_step_25798, h_step_46986, of_mvpoly_poly_lem_7 h_step_35702 h_step_34433]) h_step_28942 h_step_47644
  have hxr : mvpolyPolyAlgHomDef_9 w x χ' = 0 := by
    refine h_step_32228 F w ![t i, (aeval u a)⁻¹] x (by simp [Fin.forall_fin_two, h_step_33373, hρr]) ?_
    have hs : Sum.elim ![t i, (aeval u a)⁻¹] w ∘ finsetDef_291 i (0 : Fin 2) = u :=
      eq_of_finset_lem_237 0 t _ rfl
    have hc : (aeval (R := ℤ) (Sum.elim ![t i, (aeval u a)⁻¹] w)).toRingHom.comp
        (rename (R := ℤ) (finsetDef_291 i (0 : Fin 2))).toRingHom = (aeval (R := ℤ) u).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, hs]
    have hν := h_step_52667
    rw [mvpolyPolyAlgHomDef_9, ← Polynomial.eraseLead_add_C_mul_X_pow ν] at hν
    simp only [mvpolyPolyAlgHomDef_9, h, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_map, hc] at hν ⊢
    rw [eq_neg_of_add_eq_zero_left hν]
    simp [a, hua]
  refine ⟨χ', of_mvpoly_poly_lem_7 ?_ h_step_11578, ⟨χ'.natDegree, ?_⟩, hxr⟩
  · exact (h_step_53332.2.2.2.1 4 99 g g (by norm_num) le_rfl).trans (hGG'.2 g)
  · simpa [h_step_22088, Fin.prod_univ_two] using pow_ne_zero e' (mul_ne_zero h_step_19882 h_step_33735)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
