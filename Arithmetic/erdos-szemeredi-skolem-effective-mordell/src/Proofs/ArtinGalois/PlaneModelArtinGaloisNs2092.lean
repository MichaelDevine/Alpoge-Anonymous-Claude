import Proofs.ArtinGalois.PlaneModelMatrix494

noncomputable section
namespace Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero D

variable {R : Type} [CommRing R]

private def ArtinGaloisNs2092 (d : ℕ) (p : R[X][X]) (e : ℤ) : Prop :=
  ∀ b, p.coeff b ≠ 0 → ((p.coeff b).natDegree : ℤ) + d * b ≤ e

private lemma ArtinGaloisNs2092.mono {d : ℕ} {p : R[X][X]} {e e' : ℤ} (h : ArtinGaloisNs2092 d p e) (he : e ≤ e') :
    ArtinGaloisNs2092 d p e' := fun b hb => (h b hb).trans he

private lemma artin_galois_eq_lem_7130 (d : ℕ) (e : ℤ) : ArtinGaloisNs2092 d (0 : R[X][X]) e := fun b hb => by
  simp at hb

private lemma ArtinGaloisNs2092.add {d : ℕ} {p q : R[X][X]} {e : ℤ} (hp : ArtinGaloisNs2092 d p e) (hq : ArtinGaloisNs2092 d q e) :
    ArtinGaloisNs2092 d (p + q) e := by
  intro b hb
  rw [coeff_add] at hb ⊢
  by_cases h1 : p.coeff b = 0
  · rw [h1, zero_add] at hb ⊢
    exact hq b hb
  by_cases h2 : q.coeff b = 0
  · rw [h2, add_zero] at hb ⊢
    exact hp b hb
  have h_eq_hyp_8490 := hp b h1
  have h2' := hq b h2
  rcases le_max_iff.mp (natDegree_add_le (p.coeff b) (q.coeff b)) with h | h
  · have : ((p.coeff b + q.coeff b).natDegree : ℤ) ≤ (p.coeff b).natDegree := by exact_mod_cast h
    linarith
  · have : ((p.coeff b + q.coeff b).natDegree : ℤ) ≤ (q.coeff b).natDegree := by exact_mod_cast h
    linarith

private lemma ArtinGaloisNs2092.mvpoly_poly_eq_lem_14 {d : ℕ} {p : R[X][X]} {e : ℤ} (hp : ArtinGaloisNs2092 d p e) : ArtinGaloisNs2092 d (-p) e := by
  intro b hb
  rw [coeff_neg, neg_ne_zero] at hb
  rw [coeff_neg, natDegree_neg]
  exact hp b hb

private lemma ArtinGaloisNs2092.core_arithmetic_prop_lem_12 {d : ℕ} {p q : R[X][X]} {e : ℤ} (hp : ArtinGaloisNs2092 d p e) (hq : ArtinGaloisNs2092 d q e) :
    ArtinGaloisNs2092 d (p - q) e := by
  rw [sub_eq_add_neg]
  exact hp.add hq.mvpoly_poly_eq_lem_14

private lemma nat_deg_sum_le_lem_8 {ι : Type*} (s : Finset ι) (f : ι → R[X]) (n : ℤ) (h0 : 0 ≤ n)
    (h : ∀ i ∈ s, ((f i).natDegree : ℤ) ≤ n) : ((∑ i ∈ s, f i).natDegree : ℤ) ≤ n := by
  have := natDegree_sum_le_of_forall_le s f (n := n.toNat) fun i hi => by
    have := h i hi
    omega
  omega

private lemma ArtinGaloisNs2092.mul {d : ℕ} {p q : R[X][X]} {e f : ℤ} (hp : ArtinGaloisNs2092 d p e) (hq : ArtinGaloisNs2092 d q f) :
    ArtinGaloisNs2092 d (p * q) (e + f) := by
  intro b hb
  rw [coeff_mul] at hb ⊢
  obtain ⟨x, hx, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hxb := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hx1 := hp _ (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)
  have hx2 := hq _ (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)
  have hdx : (d : ℤ) * b = d * x.1 + d * x.2 := by rw [← hxb]; push_cast; ring
  have hpos : 0 ≤ e + f - d * b := by
    have := (p.coeff x.1).natDegree.cast_nonneg (α := ℤ)
    have := (q.coeff x.2).natDegree.cast_nonneg (α := ℤ)
    linarith
  have key := nat_deg_sum_le_lem_8 (Finset.HasAntidiagonal.antidiagonal b)
    (fun y : ℕ × ℕ => p.coeff y.1 * q.coeff y.2) (e + f - d * b) hpos fun y hy => by
    have hyb := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    by_cases h : p.coeff y.1 * q.coeff y.2 = 0
    · rw [h, natDegree_zero]
      exact_mod_cast hpos
    · have hy1 := hp _ (left_ne_zero_of_mul h)
      have hy2 := hq _ (right_ne_zero_of_mul h)
      have hdy : (d : ℤ) * b = d * y.1 + d * y.2 := by rw [← hyb]; push_cast; ring
      have hm : ((p.coeff y.1 * q.coeff y.2).natDegree : ℤ) ≤
          (p.coeff y.1).natDegree + (q.coeff y.2).natDegree := by
        exact_mod_cast natDegree_mul_le
      linarith
  linarith

private lemma artin_galois_prop_of_nat_deg_lem_12 (d : ℕ) (c : R[X]) (e : ℤ) (h : c ≠ 0 → (c.natDegree : ℤ) ≤ e) :
    ArtinGaloisNs2092 d (C c) e := by
  intro b hb
  rw [coeff_C] at hb ⊢
  split_ifs at hb ⊢ with polynomial_rings_eq_lem_496
  · subst polynomial_rings_eq_lem_496
    simpa using h hb
  · exact absurd rfl hb

private lemma coeff_eq_lem_438 (d n : ℕ) : ArtinGaloisNs2092 d ((X : R[X][X]) ^ n) (d * n) := by
  intro b hb
  rw [coeff_X_pow] at hb ⊢
  split_ifs at hb ⊢ with core_arithmetic_prop_lem_3428
  · subst core_arithmetic_prop_lem_3428
    simp
  · exact absurd rfl hb

private lemma artin_galois_eq_lem_6152 (d : ℕ) : ArtinGaloisNs2092 d (X : R[X][X]) d := by
  simpa using coeff_eq_lem_438 (R := R) d 1

private lemma sum_mem_lem_1848 {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (e : ℤ)
    (h : ∀ i ∈ s, ArtinGaloisNs2092 d (f i) e) : ArtinGaloisNs2092 d (∑ i ∈ s, f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using artin_galois_eq_lem_7130 d e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma sum_prod_mem_lem_150 {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (e : ι → ℤ)
    (h : ∀ i ∈ s, ArtinGaloisNs2092 d (f i) (e i)) : ArtinGaloisNs2092 d (∏ i ∈ s, f i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using coeff_eq_lem_438 (R := R) d 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma ArtinGaloisNs2092.tot_deg_eq_of_mvpoly_poly_lem {d : ℕ} {p : R[X][X]} {e : ℤ} (hp : ArtinGaloisNs2092 d p e) (u : ℤˣ) :
    ArtinGaloisNs2092 d (u • p) e := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hp
  · simpa using hp.mvpoly_poly_eq_lem_14

private lemma nat_deg_prop_of_coeff_lem_2 {g : R[X][X]} {δ : ℕ}
    (h_step_hyp_46626 : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)) : ArtinGaloisNs2092 δ g (δ * g.natDegree) := by
  intro i hi
  have core_arithmetic_prop_lem_2620 : i ≤ g.natDegree := le_natDegree_of_ne_zero hi
  have h := h_step_hyp_46626 i
  have : ((δ * (g.natDegree - i) : ℕ) : ℤ) = δ * g.natDegree - δ * i := by
    push_cast [Nat.cast_sub core_arithmetic_prop_lem_2620]
    ring
  have h' : ((g.coeff i).natDegree : ℤ) ≤ ((δ * (g.natDegree - i) : ℕ) : ℤ) := by exact_mod_cast h
  linarith

private lemma ArtinGaloisNs2092.artin_galois_prop_of_nat_deg_lem_18 {g q : R[X][X]} (hg : g.Monic) {δ : ℕ} {E : ℤ}
    (h_mem_hyp_906 : ArtinGaloisNs2092 δ g (δ * g.natDegree)) (hq : ArtinGaloisNs2092 δ q E) (h_dvd_hyp_110 : q.natDegree ≤ g.natDegree) :
    ArtinGaloisNs2092 δ (q %ₘ g) E := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) hb
  set c := q.coeff g.natDegree
  have IsPolyCoeffNatDegLePred6 : degree (q - C c * g) < degree g := by
    rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
    intro n hn
    have hn' : g.natDegree ≤ n := by exact_mod_cast hn
    rw [coeff_sub, coeff_C_mul]
    rcases hn'.eq_or_lt with h | h
    · subst h
      rw [hg.coeff_natDegree, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (h_dvd_hyp_110.trans_lt h), coeff_eq_zero_of_natDegree_lt h, mul_zero,
        sub_zero]
  have hr : q %ₘ g = q - C c * g := by
    have h1 : (q - C c * g) %ₘ g = q - C c * g := (modByMonic_eq_self_iff hg).2 IsPolyCoeffNatDegLePred6
    have h2 : (q - C c * g) %ₘ g = q %ₘ g := modByMonic_eq_of_dvd_sub hg ⟨-C c, by ring⟩
    rw [← h2, h1]
  rw [hr]
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul, sub_zero]
    exact hq
  refine hq.core_arithmetic_prop_lem_12 ?_
  have := hq _ hc
  exact ((artin_galois_prop_of_nat_deg_lem_12 δ c c.natDegree fun _ => le_rfl).mul h_mem_hyp_906).mono (by linarith)

private lemma artin_galois_prop_of_nat_deg_lem_10 {g : R[X][X]} (hg : g.Monic) {δ : ℕ}
    (h_mem_hyp_906 : ArtinGaloisNs2092 δ g (δ * g.natDegree)) (b : ℕ) : ArtinGaloisNs2092 δ ((X : R[X][X]) ^ b %ₘ g) (δ * b) := by
  induction b with
  | zero =>
    exact ArtinGaloisNs2092.artin_galois_prop_of_nat_deg_lem_18 hg h_mem_hyp_906 (coeff_eq_lem_438 δ 0) (by simp)
  | succ b ih =>
    have hdvd : (X : R[X][X]) ^ (b + 1) %ₘ g = (X * (X ^ b %ₘ g)) %ₘ g := by
      refine modByMonic_eq_of_dvd_sub hg ⟨X * (X ^ b /ₘ g), ?_⟩
      linear_combination (-X) * modByMonic_add_div ((X : R[X][X]) ^ b) g
    rw [hdvd]
    have hN : (X * (X ^ b %ₘ g)).natDegree ≤ g.natDegree := by
      by_cases g1 : g = 1
      · simp [g1]
      have hlt := natDegree_modByMonic_lt ((X : R[X][X]) ^ b) hg g1
      have := natDegree_mul_le (p := (X : R[X][X])) (q := X ^ b %ₘ g)
      have := natDegree_X_le (R := R[X])
      omega
    exact ArtinGaloisNs2092.artin_galois_prop_of_nat_deg_lem_18 hg h_mem_hyp_906
      (((artin_galois_eq_lem_6152 δ).mul ih).mono (by push_cast; ring_nf; rfl)) hN

private lemma ArtinGaloisNs2092.matrix_linear_prop_of_nat_deg_lem {g p : R[X][X]} (hg : g.Monic) {δ : ℕ} {E : ℤ}
    (h_mem_hyp_906 : ArtinGaloisNs2092 δ g (δ * g.natDegree)) (hp : ArtinGaloisNs2092 δ p E) : ArtinGaloisNs2092 δ (p %ₘ g) E := by
  have hsum : p %ₘ g = ∑ i ∈ p.support, C (p.coeff i) * ((X : R[X][X]) ^ i %ₘ g) := by
    change modByMonicHom g p = _
    conv_lhs => rw [← p.sum_C_mul_X_pow_eq]
    rw [Polynomial.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C_mul', map_smul, modByMonicHom_apply, ← C_mul']
  rw [hsum]
  refine sum_mem_lem_1848 _ _ _ fun i _ => ?_
  by_cases hc : p.coeff i = 0
  · rw [hc, C_0, zero_mul]
    exact artin_galois_eq_lem_7130 δ E
  have := hp i hc
  exact ((artin_galois_prop_of_nat_deg_lem_12 δ _ _ fun _ => le_rfl).mul (artin_galois_prop_of_nat_deg_lem_10 hg h_mem_hyp_906 i)).mono this

private lemma card_prop_of_matrix_nat_deg_lem_2 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) (s : ℕ)
    (w : n → ℤ) (hM : ∀ l k, M l k ≠ 0 → ((M l k).natDegree : ℤ) + w l ≤ s + w k) :
    ArtinGaloisNs2092 s M.charpoly (s * Fintype.card n) := by
  have hentry : ∀ l k, ArtinGaloisNs2092 s (Matrix.charmatrix M l k) (s + w k - w l) := by
    intro l k
    by_cases hlk : l = k
    · subst hlk
      rw [Matrix.charmatrix_apply_eq]
      refine ((artin_galois_eq_lem_6152 s).mono (by simp)).core_arithmetic_prop_lem_12 (artin_galois_prop_of_nat_deg_lem_12 s _ _ fun h => ?_)
      have := hM l l h
      linarith
    · rw [Matrix.charmatrix_apply_ne _ _ _ hlk]
      refine (artin_galois_prop_of_nat_deg_lem_12 s _ _ fun h => ?_).mvpoly_poly_eq_lem_14
      have := hM l k h
      linarith
  rw [Matrix.charpoly, Matrix.det_apply]
  refine sum_mem_lem_1848 _ _ _ fun σ _ => ?_
  refine ((sum_prod_mem_lem_150 _ _ _ fun i _ => hentry (σ i) i).mono (le_of_eq ?_)).tot_deg_eq_of_mvpoly_poly_lem _
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ w]
  simp [Finset.card_univ, mul_comm]

theorem coeff_nat_deg_le_lem_40 (g A : R[X][X]) (hg : g.Monic) (δ m : ℕ)
    (h_step_hyp_46626 : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)) (hA : A.natDegree ≤ m)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ m) (j : ℕ) :
    ((matrixDef_494 g A hg).coeff j).natDegree ≤ (m + δ * m) * (g.natDegree - j) := by
  have h_mem_hyp_906 := nat_deg_prop_of_coeff_lem_2 h_step_hyp_46626
  have h_le_hyp_7178 : ArtinGaloisNs2092 δ A (m + δ * m) := by
    intro i hi
    have h1 : i ≤ m := (le_natDegree_of_ne_zero hi).trans hA
    have h2 := hA' i
    have : (δ : ℤ) * i ≤ δ * m := by exact_mod_cast Nat.mul_le_mul_left δ h1
    have : ((A.coeff i).natDegree : ℤ) ≤ m := by exact_mod_cast h2
    linarith
  have hentry : ∀ l k : Fin (AdjoinRoot.powerBasis' hg).dim,
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A) l k =
        ((A * X ^ (k : ℕ)) %ₘ g).coeff l := by
    intro l k
    rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      ← AdjoinRoot.mk_X]
    beta_reduce
    rw [← map_pow, ← map_mul]
    exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg _ l).trans (by rw [AdjoinRoot.modByMonicHom_mk])
  have hW := card_prop_of_matrix_nat_deg_lem_2
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)) (m + δ * m)
    (fun l => (δ : ℤ) * (l : ℕ)) fun l k h => by
      rw [hentry] at h ⊢
      have := ArtinGaloisNs2092.matrix_linear_prop_of_nat_deg_lem hg h_mem_hyp_906 (h_le_hyp_7178.mul (coeff_eq_lem_438 δ k)) l h
      push_cast
      linarith
  rw [Fintype.card_fin] at hW
  replace hW : ArtinGaloisNs2092 (m + δ * m) (matrixDef_494 g A hg) ((m + δ * m : ℕ) * g.natDegree) := hW
  by_cases hc : (matrixDef_494 g A hg).coeff j = 0
  · simp [hc]
  have key := hW j hc
  set wt := m + δ * m
  rcases le_total j g.natDegree with hj | hj
  · have : ((wt * (g.natDegree - j) : ℕ) : ℤ) = wt * g.natDegree - wt * j := by
      push_cast [Nat.cast_sub hj]
      ring
    have : (((matrixDef_494 g A hg).coeff j).natDegree : ℤ) ≤ ((wt * (g.natDegree - j) : ℕ) : ℤ) := by
      linarith
    exact_mod_cast this
  · rw [Nat.sub_eq_zero_of_le hj, mul_zero]
    have : (wt : ℤ) * g.natDegree ≤ wt * j := by exact_mod_cast Nat.mul_le_mul_left wt hj
    have : (((matrixDef_494 g A hg).coeff j).natDegree : ℤ) ≤ 0 := by linarith
    exact_mod_cast this

end Arithmetic2.PlaneModel
