import Proofs.MvPolynomial.MvpolyAlgHomCoprimeNe
import Proofs.MvPolynomial.MvpolySubmoduleLinearMap24
import Proofs.Prime.CoprimeFinsetCard

namespace aux_sym_5167.AuxNs6291.AuxNs4657

open aux_sym_5167.AuxNs6291 AuxNs486

theorem AuxNs486.lin_indep_lem_61 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (hL : AuxNs2638) (P : aux_sym_9762 k F) {ι : Type} [Fintype ι] (w : ι → F) (hw : ∀ i, w i ≠ 0)
    (hinj : Function.Injective fun i => P.aux_sym_61 (w i)) : LinearIndependent k w := by
  classical
  have hM := hL.aux_sym_7194
  have hC := hL.fld_124
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  obtain ⟨aux_sym_7635, hi1⟩ := aux_sym_8036
  have hs : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨aux_sym_7635, by simpa using hi1⟩
  obtain ⟨i0, aux_sym_8999, aux_sym_2099⟩ := (Finset.univ.filter fun i => g i ≠ 0).exists_min_image
    (fun i => P.aux_sym_61 (w i)) hs
  have hg0 : g i0 ≠ 0 := by simpa using aux_sym_8999
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => g i • w i) (Finset.mem_univ i0)
  rw [hg] at hsplit
  have h_step_12352 : P.aux_decl_218 (P.aux_sym_61 (w i0) + 1) (∑ i ∈ Finset.univ.erase i0, g i • w i) := by
    refine P.sum_mem_of_finset_lem_38 hL.aux_sym_3120 _ _ _ fun i hi => ?_
    by_cases hgi : g i = 0
    · exact Or.inl (by simp [hgi])
    · right
      rw [Algebra.smul_def, P.alg_hom_eq_lem_51 hM hC hgi]
      have h1 := aux_sym_2099 i (by simpa using hgi)
      have h2 : P.aux_sym_61 (w i) ≠ P.aux_sym_61 (w i0) := fun h => (Finset.mem_erase.mp hi).1 (hinj h)
      omega
  have e : g i0 • w i0 = -(∑ i ∈ Finset.univ.erase i0, g i • w i) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hneg := P.aux_sym_7075 hM h_step_12352
  rw [← e] at hneg
  rcases hneg with h | h
  · exact smul_ne_zero hg0 (hw i0) h
  · rw [Algebra.smul_def, P.alg_hom_eq_lem_51 hM hC hg0] at h
    omega

theorem aux_lem_29162 : auxDef_12899 := by
  unfold auxDef_12899 auxDef_12600
  intro hL k F _ _ _ _ a b c x y P ha hb hab hIs Z aux_sym_5944
  classical
  have hM := hL.aux_sym_7194
  have hA := hL.aux_sym_3120
  have hC := hL.fld_124
  have hxa : P.aux_sym_61 x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.aux_sym_61 y < 0 := by rw [hIs.pole.2]; omega
  have hx0 : x ≠ 0 := fun h => by rw [h, P.aux_sym_210] at hxa; exact lt_irrefl _ hxa
  have hy0 : y ≠ 0 := fun h => by rw [h, P.aux_sym_210] at hyb; exact lt_irrefl _ hyb
  have h_step_38524 : ∀ (p : Fin 2 → k) (Q : aux_sym_9762 k F), (∀ i, Q.aux_decl_218 1 (![x, y] i - algebraMap k F (p i))) →
      Q ≠ P := by
    rintro p Q hQ rfl
    exact aux_lem_12774 Q hxa (of_alg_hom_lem_109 hL Q zero_le_one (by simpa using hQ 0))
  have h_step_44515 : ∀ (p q : Fin 2 → k) (Q : aux_sym_9762 k F),
      (∀ i, Q.aux_decl_218 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ i, Q.aux_decl_218 1 (![x, y] i - algebraMap k F (q i))) → p = q := by
    intro p q Q hp hq
    funext i
    have h := Q.aux_sym_3675 hM hA (hq i) (hp i)
    have e : ![x, y] i - algebraMap k F (q i) - (![x, y] i - algebraMap k F (p i)) =
        algebraMap k F (p i - q i) := by rw [map_sub]; ring
    rw [e] at h
    exact sub_eq_zero.mp (Q.eq_zero_of_alg_hom_lem_28 hC h)
  have hloc := fun p (hp : p ∈ Z) => mvpoly_linear_map_eq_zero_lem hL P ![x, y] p
    (alg_hom_eq_of_coprime_lem hL ha hb hab hIs p (aux_sym_5944 p hp)) (fun Q hQ => h_step_38524 p Q hQ)
  choose! S τ h_step_42453 hτ aux_sym_6910 using hloc
  set h_step_44978 := Z.biUnion S with h_step_47099
  have h_step_32314 : P ∉ h_step_44978 := by
    intro h
    obtain ⟨p, hp, hPp⟩ := Finset.mem_biUnion.mp h
    exact h_step_38524 p P (h_step_42453 p hp P hPp) rfl
  have happ := fun p => hL.fld_2416 k F h_step_44978 P
    (fun Q => if Q ∈ S p then τ p Q else 0) (fun _ => 2) h_step_32314
  choose hf hf1 hf2 using happ
  have hdisj : ∀ p ∈ Z, ∀ q ∈ Z, ∀ Q ∈ S p, Q ∈ S q → p = q := fun p hp q hq Q hQp hQq =>
    h_step_44515 p q Q (h_step_42453 p hp Q hQp) (h_step_42453 q hq Q hQq)
  have h_step_32159 : ∀ p ∈ Z, ∀ Q : aux_sym_9762 k F, Q ≠ P → Q.aux_decl_218 0 (hf p) := by
    intro p hp Q hQ
    by_cases h_step_22712 : Q ∈ h_step_44978
    · have h1 := hf1 p Q h_step_22712
      have ht : Q.aux_decl_218 0 (if Q ∈ S p then τ p Q else 0) := by
        split_ifs with h
        · exact hτ p hp Q h
        · exact Or.inl rfl
      have e : hf p = (hf p - if Q ∈ S p then τ p Q else 0) + if Q ∈ S p then τ p Q else 0 := by
        ring
      rw [e]
      exact hA k F Q 0 _ _ (Q.aux_lem_27824 (by norm_num) h1) ht
    · exact hf2 p Q h_step_22712 hQ
  set t := b + 2 * aux_sym_2928 k F + ∑ p ∈ Z, (P.aux_sym_61 (hf p)).natAbs with ht
  set E : AuxNs84 k F := Finsupp.single P ((a * t : ℕ) : ℤ) with h_step_41183
  have hE : ∀ Q, Q ≠ P → E Q = 0 := fun Q hQ => by
    simp [h_step_41183, Ne.symm hQ]
  have h_step_11403 : E P = ((a * t : ℕ) : ℤ) := by rw [h_step_41183, Finsupp.single_eq_same]
  have aux_sym_8921 : E.aux_sym_377 = ((a * t : ℕ) : ℤ) := by
    rw [h_step_41183, AuxNs84.aux_sym_377, Finsupp.sum_single_index rfl]
  have h_step_8779 : ∀ h : F, (∀ Q, Q ≠ P → Q.aux_decl_218 0 h) → P.aux_decl_218 (-((a * t : ℕ) : ℤ)) h → h ∈ aux_sym_2217 k E := by
    intro h h1 h2
    rw [hL.aux_sym_3971 k F E h]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ, h_step_11403]; exact h2
    · rw [hE Q hQ, neg_zero]; exact h1 Q hQ
  have aux_sym_7163 : t ≤ a * t := Nat.le_mul_of_pos_left t (by omega)
  have h_step_52393 : ∀ i j : ℕ, P.aux_sym_61 (x ^ i * y ^ j) = -((a * i + b * j : ℕ) : ℤ) := by
    intro i j
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (pow_ne_zero _ hy0), P.aux_lem_108 hM hx0,
      P.aux_lem_108 hM hy0, hIs.pole.1, hIs.pole.2]
    push_cast
    ring
  have h_step_38326 : ∀ m ∈ aux_decl_961 a b t, x ^ m.1 * y ^ m.2 ∈ aux_sym_2217 k E := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm).2
    refine h_step_8779 _ (fun Q hQ => ?_) (Or.inr ?_)
    · have e : x ^ m.1 * y ^ m.2 = MvPolynomial.aeval ![x, y]
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1 * MvPolynomial.X 1 ^ m.2) := by simp
      rw [e]
      refine aeval_lem_66 hL Q ![x, y] (fun i => ?_) _
      fin_cases i
      · exact (hIs.reg Q hQ).1
      · exact (hIs.reg Q hQ).2
    · rw [h_step_52393]
      have : a * m.1 + b * m.2 ≤ a * t := hm'
      omega
  have h_step_44428 : ∀ p ∈ Z, hf p ∈ aux_sym_2217 k E := by
    intro p hp
    refine h_step_8779 _ (h_step_32159 p hp) ?_
    by_cases h0 : hf p = 0
    · exact Or.inl h0
    · right
      have h1 : (P.aux_sym_61 (hf p)).natAbs ≤ t := by
        rw [ht]
        have := Finset.single_le_sum (f := fun p => (P.aux_sym_61 (hf p)).natAbs)
          (fun _ _ => Nat.zero_le _) hp
        omega
      omega
  let w : (aux_decl_961 a b t) ⊕ Z → aux_sym_2217 k E := fun i => match i with
    | Sum.inl m => ⟨x ^ m.1.1 * y ^ m.1.2, h_step_38326 m.1 m.2⟩
    | Sum.inr p => ⟨hf p.1, h_step_44428 p.1 p.2⟩
  have h_step_7707 : LinearIndependent k fun m : aux_decl_961 a b t => x ^ m.1.1 * y ^ m.1.2 := by
    refine lin_indep_lem_61 hL P _ (fun m => mul_ne_zero (pow_ne_zero _ hx0)
      (pow_ne_zero _ hy0)) ?_
    rintro ⟨⟨i, j⟩, hm⟩ ⟨⟨i', j'⟩, hm'⟩ h
    simp only [h_step_52393, neg_inj, Nat.cast_inj] at h
    have hj := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
    have hj' := (Finset.mem_product.mp (Finset.mem_filter.mp hm').1).2
    obtain ⟨h1, h2⟩ := eq_of_coprime_lem_6 hab (Finset.mem_range.mp hj) (Finset.mem_range.mp hj') h
    subst h1 h2
    rfl
  have hind : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hβ : ∀ q : Z, g (Sum.inr q) = 0 := by
      intro q
      obtain ⟨lam, hk, hz, ho⟩ := aux_sym_6910 q.1 q.2 E hE
      have h := congrArg lam hg
      rw [map_add, map_sum, map_sum, map_zero] at h
      have h1 : ∑ m : aux_decl_961 a b t, lam (g (Sum.inl m) • w (Sum.inl m)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [map_smul, hk _ ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1.1 * MvPolynomial.X 1 ^ m.1.2,
          by simp [w]⟩,
          smul_zero]
      have h2 : ∑ p : Z, lam (g (Sum.inr p) • w (Sum.inr p)) = g (Sum.inr q) := by
        rw [Finset.sum_eq_single q]
        · rw [map_smul, ho _ fun Q hQ => ?_, smul_eq_mul, mul_one]
          have := hf1 q.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQ] using this
        · intro p _ hpq
          rw [map_smul, hz _ fun Q hQ => ?_, smul_zero]
          have hQp : Q ∉ S p.1 := fun h' => hpq (Subtype.ext (hdisj p.1 p.2 q.1 q.2 Q h' hQ))
          have := hf1 p.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQp] using this
        · simp
      rw [h1, h2, zero_add] at h
      exact h
    have hα : ∀ m : aux_decl_961 a b t, g (Sum.inl m) = 0 := by
      have h0 : ∑ m : aux_decl_961 a b t, g (Sum.inl m) • (x ^ m.1.1 * y ^ m.1.2) = 0 := by
        have h := congrArg (fun u : aux_sym_2217 k E => (u : F)) hg
        simpa [hβ, w] using h
      exact Fintype.linearIndependent_iff.mp h_step_7707 _ h0
    rintro (m | q)
    · exact hα m
    · exact hβ q
  have := hL.fld_1753 k F E
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hcard
  have h_step_12771 := hL.fld_1690 k F E (by rw [aux_sym_8921]; push_cast; omega)
  rw [aux_sym_8921] at h_step_12771
  have h_step_40890 := card_eq_of_coprime_lem_2 (a := a) (b := b) (t := t) (by omega) (by omega) hab (by omega)
  generalize (a - 1) * (b - 1) = D at h_step_40890 ⊢
  generalize a * t = n at h_step_40890 h_step_12771 hcard ⊢
  omega

end aux_sym_5167.AuxNs6291.AuxNs4657
