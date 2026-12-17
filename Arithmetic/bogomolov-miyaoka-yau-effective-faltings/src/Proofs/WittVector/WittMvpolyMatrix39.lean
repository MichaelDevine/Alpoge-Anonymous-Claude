import Proofs.WittVector.WittMvpolySubmodule66

noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs5881

section AuxNs5246
variable {K : Type} [Field K]

lemma of_mvpoly_lem_267 {σ : Type} {m n : ℕ} {g q : MvPolynomial σ K} (hg : g.IsHomogeneous m) (hg0 : g ≠ 0)
    (h : (g * q).IsHomogeneous (m + n)) : q.IsHomogeneous n := by
  have key : ∀ k, homogeneousComponent (m + k) (g * q) = g * homogeneousComponent k q := by
    intro k
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [Finset.mul_sum, map_sum]
    have h_step_12338 : ∀ j ∈ Finset.range (q.totalDegree + 1),
        homogeneousComponent (m + k) (g * homogeneousComponent j q) =
          if k = j then g * homogeneousComponent k q else 0 := by
      intro j _
      rw [homogeneousComponent_of_mem (hg.mul (homogeneousComponent_isHomogeneous j q))]
      by_cases hjk : k = j
      · subst hjk; simp
      · rw [if_neg (by omega), if_neg hjk]
    rw [Finset.sum_congr rfl h_step_12338, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero k q (by simp at hk; omega), mul_zero]
  intro d hd
  have aux_sym_8921 : d.degree = (Finsupp.weight 1) d := by rw [Finsupp.degree_eq_weight_one]; rfl
  rw [← aux_sym_8921]
  by_contra aux_sym_8036
  have h1 : homogeneousComponent d.degree q = 0 := by
    have h0 : g * homogeneousComponent d.degree q = 0 := by
      rw [← key, homogeneousComponent_of_mem h, if_neg (by omega)]
    exact (mul_eq_zero.mp h0).resolve_left hg0
  have h2 := congrArg (fun P => P.coeff d) h1
  simp only [MvPolynomial.coeff_homogeneousComponent, if_pos rfl] at h2
  exact hd (by simpa using h2)

lemma of_mvpoly_lem_416 {n : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous n)
    {g : Fin 2 → MvPolynomial (Fin 2) K} (hg : ∀ i, (g i).IsHomogeneous 1) : (bind₁ g P).IsHomogeneous n := by
  have h := hP.aeval g hg
  rw [one_mul] at h
  exact h

lemma mvpoly_lem_17 : ∀ i, (![X 1, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_X K 0

lemma aux_lem_25077 : ∀ i, (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).sub (isHomogeneous_X K 1)

variable {S : Type} [CommRing S] [Algebra K S]

lemma aeval_eq_of_mvpoly_lem_104 (x y : S) (P : MvPolynomial (Fin 2) K) : aeval ![x, y] (bind₁ ![X 1, X 0] P) = aeval ![y, x] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0] i : MvPolynomial (Fin 2) K)) = ![y, x] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

lemma aeval_eq_of_mvpoly_lem_228 (x y : S) (P : MvPolynomial (Fin 2) K) :
    aeval ![x, y] (bind₁ ![X 1, X 0 - X 1] P) = aeval ![y, x - y] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K)) = ![y, x - y] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

end AuxNs5246

end AuxNs5881

open AuxNs5881 in
theorem aux_lem_16254 : AuxNs2236 := by
  intro hSC h_step_20790 p _ hp
  obtain ⟨h_step_49203, h_step_53332⟩ := hSC p hp
  obtain ⟨B, A, c, hc, hBA, aux_sym_6395⟩ := h_step_20790 p hp
  choose Q hQ using fun i => (hBA i).2
  have h_step_34589 : (X 0 + X 1 : MvPolynomial (Fin 2) (aux_sym_7932 p)) ^ p = X 0 ^ p + X 1 ^ p := add_pow_char _ _ _
  refine ⟨fun i => ![B i, -bind₁ ![X 1, X 0] (B i), -bind₁ ![X 1, X 0 - X 1] (B i)],
    fun i => ![A i, bind₁ ![X 1, X 0] (A i), bind₁ ![X 1, X 0 - X 1] (Q i)], ?_, ?_, ?_⟩
  · intro i v
    obtain ⟨δ, hB, hA, h1, h2⟩ := (hBA i).1
    have hsum : (X 0 + X 1 : MvPolynomial (Fin 2) (aux_sym_7932 p)).IsHomogeneous 1 :=
      (isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)
    have hg : ((X 0 + X 1 : MvPolynomial (Fin 2) (aux_sym_7932 p)) ^ p).IsHomogeneous p := by
      have h := hsum.pow p
      rwa [one_mul] at h
    have hg0 : (X 0 + X 1 : MvPolynomial (Fin 2) (aux_sym_7932 p)) ^ p ≠ 0 := by
      apply pow_ne_zero
      intro h
      have h' := congrArg (eval ![1, 0]) h
      simp at h'
    have h_step_14648 : (Q i).IsHomogeneous δ := by
      refine of_mvpoly_lem_267 hg hg0 ?_
      rw [← hQ i]
      have h3 := (isHomogeneous_X_pow (R := aux_sym_7932 p) (1 : Fin 2) p).mul hA
      have h4 := hB.mul h_step_49203
      rw [add_comm δ p] at h4
      exact h3.sub h4
    fin_cases v
    · exact ⟨δ, hB, hA, h1, h2⟩
    · exact ⟨δ, (of_mvpoly_lem_416 hB mvpoly_lem_17).neg, of_mvpoly_lem_416 hA mvpoly_lem_17, h1, h2⟩
    · exact ⟨δ, (of_mvpoly_lem_416 hB aux_lem_25077).neg, of_mvpoly_lem_416 h_step_14648 aux_lem_25077, h1, h2⟩
  · intro S _ _ a b i v
    fin_cases v
    · rfl
    · change aux_sym_172 (-bind₁ ![X 1, X 0] (B i)) (bind₁ ![X 1, X 0] (A i)) b a = aux_sym_172 (B i) (A i) a b
      simp only [aux_sym_172, aux_sym_7010, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aeval_eq_of_mvpoly_lem_104]
      ring
    · change aux_sym_172 (-bind₁ ![X 1, X 0 - X 1] (B i)) (bind₁ ![X 1, X 0 - X 1] (Q i)) (a + b) a =
        aux_sym_172 (B i) (A i) a b
      have aux_sym_1264 := ((h_step_53332 S a b).1)
      have hF : (a.coeff 0 + b.coeff 0) ^ p = a.coeff 0 ^ p + b.coeff 0 ^ p := by
        have h := congrArg (aeval ![a.coeff 0, b.coeff 0]) h_step_34589
        simpa using h
      have h_step_40344 := congrArg (aeval ![a.coeff 0, b.coeff 0]) (hQ i)
      simp only [map_sub, map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] at h_step_40344
      simp only [aux_sym_172, aux_sym_7010, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aeval_eq_of_mvpoly_lem_228,
        WittVector.add_coeff_zero, add_sub_cancel_left, aux_sym_1264]
      linear_combination (-(aeval ![a.coeff 0, b.coeff 0] (B i)) * a.coeff 1) * hF - a.coeff 0 ^ p * h_step_40344
  · intro a b hu
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    have ha : IsUnit a := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
    have hb : IsUnit b := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have hab : IsUnit (a + b) := isUnit_of_mul_isUnit_right hu
    have ha0 : a.coeff 0 ≠ 0 := (ha.map (WittVector.constantCoeff (p := p) (R := aux_sym_7932 p))).ne_zero
    have aux_sym_989 : b.coeff 0 ≠ 0 := (hb.map (WittVector.constantCoeff (p := p) (R := aux_sym_7932 p))).ne_zero
    have h_step_6154 : a.coeff 0 + b.coeff 0 ≠ 0 := by
      have h := (hab.map (WittVector.constantCoeff (p := p) (R := aux_sym_7932 p))).ne_zero
      rwa [WittVector.constantCoeff_apply, WittVector.add_coeff_zero] at h
    have e0 := aux_sym_8036 0
    have e1 := aux_sym_8036 1
    simp only [aux_sym_172, Matrix.cons_val_zero] at e0 e1
    have h_step_37899 := congrArg (aeval ![a.coeff 0, b.coeff 0]) aux_sym_6395
    simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Algebra.algebraMap_self, RingHom.id_apply] at h_step_37899
    have hz : a.coeff 0 ^ p * b.coeff 0 ^ p * c * (a.coeff 0 + b.coeff 0) ^ p = 0 := by
      linear_combination (aeval ![a.coeff 0, b.coeff 0] (B 1)) * e0 - (aeval ![a.coeff 0, b.coeff 0] (B 0)) * e1 -
        (a.coeff 0 ^ p * b.coeff 0 ^ p) * h_step_37899
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ aux_sym_989)) hc) (pow_ne_zero _ h_step_6154) hz

end aux_sym_5167.Flat.AuxNs21
