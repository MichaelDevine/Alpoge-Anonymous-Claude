module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom7
public import Proofs.MvPolynomial.MvpolyPolyFinset3
public import Proofs.MvPolynomial.MvpolyPolyRingHom23
public import Proofs.Matrix.MatrixDetRingHom20
public import Proofs.MvPolynomial.MvpolyPolyMatrix9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
namespace MvpolyPolyNs36
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.MvpolyPolyNs72 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5223
open Fintype (card)

section AuxNs6858
variable {τ : Type} {w : ℕ}

def mvpolyPolyDef_13 (w e : ℕ) (F : Polynomial (MvPolynomial τ ℤ)) : Prop := AuxNs302 (w ^ e) (w ^ e) F

private theorem aux_le_lem_10521 (hw : 4 ≤ w) (e : ℕ) : 4 * w ^ e ≤ w ^ (e + 1) := by
  rw [pow_succ, mul_comm 4]
  exact Nat.mul_le_mul_left _ hw

private theorem aux_le_lem_4759 (hw : 4 ≤ w) (e : ℕ) : 1 ≤ w ^ e := Nat.one_le_pow _ _ (by omega)

theorem of_mvpoly_poly_lem_22 (hw : 4 ≤ w) {e e' : ℕ} (h : e ≤ e') {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : mvpolyPolyDef_13 w e F) : mvpolyPolyDef_13 w e' F :=
  aux_lem_20031 hF (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)

theorem of_mvpoly_poly_lem_50 {e d b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : AuxNs302 d b F)
    (hd : d ≤ w ^ e) (hb : b ≤ w ^ e) : mvpolyPolyDef_13 w e F :=
  aux_lem_20031 hF hd hb

theorem of_mvpoly_poly_lem_58 (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : mvpolyPolyDef_13 w e F)
    (hG : mvpolyPolyDef_13 w e G) : mvpolyPolyDef_13 w (e + 1) (F + G) := by
  have h4 := aux_le_lem_10521 hw e
  have h1 := aux_le_lem_4759 hw e
  exact aux_lem_20031 (of_mvpoly_lem_207 hF hG) (by omega) (by omega)

theorem of_mvpoly_poly_lem_23 (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : mvpolyPolyDef_13 w e F)
    (hG : mvpolyPolyDef_13 w e G) : mvpolyPolyDef_13 w (e + 1) (F * G) := by
  have h4 := aux_le_lem_10521 hw e
  have h1 := aux_le_lem_4759 hw e
  exact aux_lem_20031 (of_mvpoly_lem_353 hF hG) (by omega) (by omega)

theorem of_mvpoly_poly_lem_70 (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : auxDef_4963 (w ^ e) (w ^ e) k F) (hk : k ≤ w) : mvpolyPolyDef_13 w (e + 3) F := by
  have h1 := aux_le_lem_4759 hw e
  have aux_sym_7858 : w ^ (e + 3) = w * (w * (w * w ^ e)) := by ring
  have h_step_54914 := Nat.mul_le_mul_right (w ^ e) hk
  have h_step_3140 := Nat.mul_le_mul_right (w * w ^ e) hw
  have hA : w ^ e ≤ w * w ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hB : w * w ^ e ≤ w * (w * w ^ e) := Nat.le_mul_of_pos_left _ (by omega)
  refine aux_lem_20031 hF ?_ ?_
  · rw [aux_sym_7858]
    exact h_step_54914.trans (hB.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [aux_sym_7858]
    refine Nat.mul_le_mul hk ?_
    nlinarith

theorem of_mvpoly_poly_lem_13 (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : mvpolyPolyDef_13 w e F)
    (hk : k ≤ w) : mvpolyPolyDef_13 w (e + 3) (F ^ k) := by
  have h := of_mvpoly_lem_337 (mvpoly_lem_202 (τ := τ) (w ^ e) (w ^ e)) hF k
  rw [zero_add, one_mul] at h
  exact of_mvpoly_poly_lem_70 hw h hk

theorem sum_mem_of_mvpoly_poly_lem {ι : Type} (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (u : Finset ι)
    (f : ι → Polynomial (MvPolynomial τ ℤ)) (hu : u.card ≤ 2 ^ (w ^ 2)) (hf : ∀ i ∈ u, mvpolyPolyDef_13 w e (f i)) :
    mvpolyPolyDef_13 w (e + 1) (∑ i ∈ u, f i) := by
  have h := sum_mem_of_mvpoly_finset_lem_6 u (fun _ => (1 : ℤ)) (e := w ^ 2) (by simpa using hu) f hf
  simp only [one_smul] at h
  have h2 : w ^ 2 ≤ w ^ e := Nat.pow_le_pow_right (by omega) he
  have h4 := aux_le_lem_10521 hw e
  exact aux_lem_20031 h (by omega) (by omega)

private theorem aux_le_lem_6660 (hw : 4 ≤ w) {k : ℕ} (hk : k ≤ w) : k.factorial ≤ 2 ^ (w ^ 2) :=
  calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ w ^ w := (Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk)
    _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left Nat.lt_two_pow_self.le w
    _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]

theorem det_of_mvpoly_poly_lem {κ : Type} [Fintype κ] [DecidableEq κ] (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (hκ : card κ ≤ w)
    (M : Matrix κ κ (Polynomial (MvPolynomial τ ℤ))) (hM : ∀ i j, mvpolyPolyDef_13 w e (M i j)) :
    mvpolyPolyDef_13 w (e + 4) M.det := by
  rw [Matrix.det_apply]
  have h_step_12338 : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), AuxNs302 (w ^ (e + 3)) (w ^ (e + 3)) (∏ i, M (p i) i) := by
    intro p _
    have h := sum_prod_mem_of_mvpoly_lem_11 (fun i => M (p i) i) (fun i => hM (p i) i) (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact of_mvpoly_poly_lem_70 hw h hκ
  have hc : ∑ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), ((Equiv.Perm.sign p : ℤˣ) : ℤ).natAbs ≤ 2 ^ (w ^ 2) := by
    simp only [Int.isUnit_iff_natAbs_eq.mp (Units.isUnit _), Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_perm]
    exact aux_le_lem_6660 hw hκ
  have h := sum_mem_of_mvpoly_finset_lem_6 Finset.univ (fun p => ((Equiv.Perm.sign p : ℤˣ) : ℤ)) hc _ h_step_12338
  simp only [Units.smul_def]
  have h2 : w ^ 2 ≤ w ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := aux_le_lem_10521 hw (e + 3)
  rw [show e + 3 + 1 = e + 4 by ring] at h3
  exact aux_lem_20031 h (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)

end AuxNs6858

section AuxNs1229
variable {γ σ ι : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))

def aux_sym_9082 (l : σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  ∏ l' ∈ Finset.univ.erase l, AuxNs3913.lift Sum.inl (𝒮.A l')

def aux_decl_84 : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  AuxNs3913.lift Sum.inl (Polynomial.derivative 𝒮.W) * AuxNs3913.lift Sum.inl 𝒮.B * ∏ l, AuxNs3913.lift Sum.inl (𝒮.A l)

def mvpolyPolyDef_11 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  AuxNs3913.mvpolyDef_26 𝒮 Sum.inl Z l * aux_sym_9082 𝒮 l

def mvpolyDef_298 (j : Fin s) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ := Sum.elim 0 (Pi.single j 1)

def mvpolyPolyMatrixDef_7 (I : Fin s → σ ⊕ Fin r) : Matrix (Fin s) (Fin s) (Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :=
  Matrix.of fun j i => mvpolyPolyDef_11 𝒮 (mvpolyDef_298 j) (I i)

def mvpolyPolyDetDef_3 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  (MatrixDetNs24.matrixDef_311 (mvpolyPolyMatrixDef_7 𝒮 I) (fun i => mvpolyPolyDef_11 𝒮 Z (I i)) (fun j => mvpolyPolyDef_11 𝒮 (mvpolyDef_298 j) l)
    (mvpolyPolyDef_11 𝒮 Z l)).det

variable {K : Type} [Field K] (p : γ ⊕ ι → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
private theorem poly_ring_hom_eq_of_mvpoly_lem_2 (F : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 p t θ F = Polynomial.eval₂RingHom (aux_sym_636 p t) θ F := rfl

omit [Fintype γ] [DecidableEq σ] in
theorem poly_prod_eq_lem_3 : mvpolyPolyEvalDef_14 p t θ (aux_decl_84 (ι := ι) 𝒮) = mvpolyPolyEvalDef_14 (p ∘ Sum.inl) t θ (Polynomial.derivative 𝒮.W) *
    mvpolyPolyEvalDef_14 (p ∘ Sum.inl) t θ 𝒮.B * ∏ l, mvpolyPolyEvalDef_14 (p ∘ Sum.inl) t θ (𝒮.A l) := by
  simp only [aux_decl_84, poly_ring_hom_eq_of_mvpoly_lem_2, map_mul, map_prod]
  simp only [← poly_ring_hom_eq_of_mvpoly_lem_2, AuxNs3913.of_mvpoly_poly_lem_97]

theorem of_mvpoly_lem_19 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (h : mvpolyPolyEvalDef_14 p t θ (aux_decl_84 (ι := ι) 𝒮) ≠ 0) :
    mvpolyPolyEvalDef_14 p t θ (mvpolyPolyDef_11 𝒮 Z l) =
      𝒮.auxDef_7086 (p ∘ Sum.inl) t θ (fun k => aux_sym_636 p t (Z k)) l * mvpolyPolyEvalDef_14 p t θ (aux_decl_84 (ι := ι) 𝒮) := by
  rw [poly_prod_eq_lem_3] at h ⊢
  have hW := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hA : ∀ l, mvpolyPolyEvalDef_14 (p ∘ Sum.inl) t θ (𝒮.A l) ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) l (Finset.mem_univ l)
  have hc : mvpolyPolyEvalDef_14 p t θ (aux_sym_9082 (ι := ι) 𝒮 l) =
      ∏ l' ∈ Finset.univ.erase l, mvpolyPolyEvalDef_14 (p ∘ Sum.inl) t θ (𝒮.A l') := by
    simp only [aux_sym_9082, poly_ring_hom_eq_of_mvpoly_lem_2, map_prod]
    simp only [← poly_ring_hom_eq_of_mvpoly_lem_2, AuxNs3913.of_mvpoly_poly_lem_97]
  rw [mvpolyPolyDef_11, poly_ring_hom_eq_of_mvpoly_lem_2, map_mul, ← poly_ring_hom_eq_of_mvpoly_lem_2, ← poly_ring_hom_eq_of_mvpoly_lem_2, hc,
    AuxNs3913.eq_of_mvpoly_lem_287 𝒮 Sum.inl p t θ Z l hW (hA l) hB,
    ← Finset.mul_prod_erase Finset.univ (fun l => mvpolyPolyEvalDef_14 (p ∘ Sum.inl) t θ (𝒮.A l)) (Finset.mem_univ l)]
  ring

omit [Fintype γ] in
theorem aux_eq_lem_4712 (j : Fin s) : (fun k => aux_sym_636 p t (mvpolyDef_298 (ι := ι) j k)) = Sum.elim (0 : γ → K) (Pi.single j 1) := by
  funext k
  rcases k with k | k
  · simp [mvpolyDef_298]
  · by_cases h : k = j
    · subst h; simp [mvpolyDef_298]
    · simp [mvpolyDef_298, h]

theorem eq_of_matrix_lem_594 {R : Type} [CommRing R] {m : ℕ} (x : R) (M : Matrix (Fin m) (Fin m) R) (a c : Fin m → R) (α : R) :
    MatrixDetNs24.matrixDef_311 (x • M) (x • a) (x • c) (x * α) = x • MatrixDetNs24.matrixDef_311 M a c α := by
  ext (i | i) (j | j) <;> simp [MatrixDetNs24.matrixDef_311]

theorem det_eq_lem_52 (I : Fin s → σ ⊕ Fin r) (h : mvpolyPolyEvalDef_14 p t θ (aux_decl_84 (ι := ι) 𝒮) ≠ 0) :
    mvpolyPolyEvalDef_14 p t θ (mvpolyPolyMatrixDef_7 (ι := ι) 𝒮 I).det = mvpolyPolyEvalDef_14 p t θ (aux_decl_84 (ι := ι) 𝒮) ^ s * 𝒮.aux_sym_14 (p ∘ Sum.inl) t θ I := by
  rw [poly_ring_hom_eq_of_mvpoly_lem_2, RingHom.map_det]
  have hM : (Polynomial.eval₂RingHom (aux_sym_636 p t) θ).mapMatrix (mvpolyPolyMatrixDef_7 (ι := ι) 𝒮 I) =
      mvpolyPolyEvalDef_14 p t θ (aux_decl_84 (ι := ι) 𝒮) •
        Matrix.of fun j i => 𝒮.auxDef_7086 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i) := by
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mvpolyPolyMatrixDef_7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← poly_ring_hom_eq_of_mvpoly_lem_2, of_mvpoly_lem_19 𝒮 p t θ _ _ h, aux_eq_lem_4712]
    ring
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  rfl

theorem matrix_det_eq_of_mvpoly_lem_3 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r)
    (l : σ ⊕ Fin r) (h : mvpolyPolyEvalDef_14 p t θ (aux_decl_84 (ι := ι) 𝒮) ≠ 0) :
    mvpolyPolyEvalDef_14 p t θ (mvpolyPolyDetDef_3 𝒮 Z I l) = mvpolyPolyEvalDef_14 p t θ (aux_decl_84 (ι := ι) 𝒮) ^ (s + 1) *
      (MatrixDetNs24.matrixDef_311 (Matrix.of fun j i => 𝒮.auxDef_7086 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (fun i => 𝒮.auxDef_7086 (p ∘ Sum.inl) t θ (fun k => aux_sym_636 p t (Z k)) (I i))
        (fun j => 𝒮.auxDef_7086 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (𝒮.auxDef_7086 (p ∘ Sum.inl) t θ (fun k => aux_sym_636 p t (Z k)) l)).det := by
  rw [mvpolyPolyDetDef_3, poly_ring_hom_eq_of_mvpoly_lem_2, MatrixDetNs24.det_eq_of_matrix_ring_hom_lem]
  set x := mvpolyPolyEvalDef_14 p t θ (aux_decl_84 (ι := ι) 𝒮)
  have e : MatrixDetNs24.matrixDef_311 ((mvpolyPolyMatrixDef_7 (ι := ι) 𝒮 I).map (Polynomial.eval₂RingHom (aux_sym_636 p t) θ))
      ((Polynomial.eval₂RingHom (aux_sym_636 p t) θ) ∘ fun i => mvpolyPolyDef_11 𝒮 Z (I i))
      ((Polynomial.eval₂RingHom (aux_sym_636 p t) θ) ∘ fun j => mvpolyPolyDef_11 𝒮 (mvpolyDef_298 j) l)
      ((Polynomial.eval₂RingHom (aux_sym_636 p t) θ) (mvpolyPolyDef_11 𝒮 Z l)) =
      MatrixDetNs24.matrixDef_311 (x • Matrix.of fun j i => 𝒮.auxDef_7086 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (x • fun i => 𝒮.auxDef_7086 (p ∘ Sum.inl) t θ (fun k => aux_sym_636 p t (Z k)) (I i))
        (x • fun j => 𝒮.auxDef_7086 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (x * 𝒮.auxDef_7086 (p ∘ Sum.inl) t θ (fun k => aux_sym_636 p t (Z k)) l) := by
    congr 1
    · ext j i
      simp only [Matrix.map_apply, mvpolyPolyMatrixDef_7, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← poly_ring_hom_eq_of_mvpoly_lem_2,
        of_mvpoly_lem_19 𝒮 p t θ _ _ h, aux_eq_lem_4712, x]
      ring
    · funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← poly_ring_hom_eq_of_mvpoly_lem_2,
        of_mvpoly_lem_19 𝒮 p t θ _ _ h, x]
      ring
    · funext j
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← poly_ring_hom_eq_of_mvpoly_lem_2,
        of_mvpoly_lem_19 𝒮 p t θ _ _ h, aux_eq_lem_4712, x]
      ring
    · rw [← poly_ring_hom_eq_of_mvpoly_lem_2, of_mvpoly_lem_19 𝒮 p t θ _ _ h]
      ring
  rw [e, eq_of_matrix_lem_594, Matrix.det_smul]
  simp

omit [Fintype γ] [DecidableEq σ] in
theorem aux_iff_lem_851 (c : γ → K) (l : σ ⊕ Fin r) (hW : mvpolyPolyEvalDef_14 c t θ 𝒮.W = 0) :
    𝒮.AuxNs315 c t θ ↔ mvpolyPolyEvalDef_14 c t θ (Polynomial.derivative 𝒮.W) * mvpolyPolyEvalDef_14 c t θ 𝒮.B *
      ∏ l, mvpolyPolyEvalDef_14 c t θ (𝒮.A l) ≠ 0 := by
  simp only [AuxNs1544.AuxNs315, AuxNs1544.aux_sym_271, hW, true_and, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (h2 l).2⟩, fun l => (h2 l).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun l => ⟨h3 l, h2⟩⟩

end AuxNs1229

section Values
variable {S S' V : Type} [Field S] [Field S'] [Algebra S S'] [Fintype V] [DecidableEq V]

theorem alg_hom_finset_lem {n : ℕ} (Y : (V → Fin (n + 1)) → S) (x : V → S') (m : S') (hm : m ≠ 0) :
    m ^ n * aeval (fun v => x v / m) (∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      monomial (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) (Y μ)) =
    ∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      algebraMap S S' (Y μ) * ((∏ v, x v ^ (μ v : ℕ)) * m ^ (n - ∑ v, (μ v : ℕ))) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ' : ∑ v, (μ v : ℕ) ≤ n := (Finset.mem_filter.mp hμ).2
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hm hμ']
  field_simp

end Values

theorem sum_lem_139 {K : Type} [Field K] {n : ℕ} (N d m : K) (hd : d ≠ 0) (q : Fin n → K) :
    N ^ n * m ^ n + ∑ k : Fin n, m ^ n * q k * N ^ (k : ℕ) * d ^ (n - k) =
      d ^ n * m ^ n * ((N / d) ^ n + ∑ k : Fin n, q k * (N / d) ^ (k : ℕ)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [div_pow]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : d ^ n = d ^ (k : ℕ) * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' k.2.le]
    rw [e, div_pow]
    field_simp

section Main
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))

def aux_sym_3978 (n : ℕ) (b : Fin (card σ)) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ cardDef_95 γ σ s r n) ⊕ Fin s) ℤ :=
  Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0

def mvpolyPolyDetDef_4 {n : ℕ} (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) :
    Polynomial (MvPolynomial ((γ ⊕ cardDef_95 γ σ s r n) ⊕ Fin s) ℤ) :=
  ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m)))))) *
      ((∏ I', (mvpolyPolyMatrixDef_7 𝒮 I').det ^ (m I' : ℕ)) * (mvpolyPolyMatrixDef_7 𝒮 I).det ^ (n - ∑ I', (m I' : ℕ)))

def mvpolyPolyDetDef_2 (n : ℕ) (I : Fin s → σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ cardDef_95 γ σ s r n) ⊕ Fin s) ℤ) :=
  aux_decl_84 𝒮 * (mvpolyPolyMatrixDef_7 𝒮 I).det

def mvpolyPolyDetDef (n : ℕ) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ cardDef_95 γ σ s r n) ⊕ Fin s) ℤ) :=
  mvpolyPolyDetDef_3 𝒮 (aux_sym_3978 n b) I l ^ n * (mvpolyPolyMatrixDef_7 𝒮 I).det ^ n +
    ∑ k : Fin n, mvpolyPolyDetDef_4 𝒮 b I l k * mvpolyPolyDetDef_3 𝒮 (aux_sym_3978 n b) I l ^ (k : ℕ) * mvpolyPolyDetDef_2 𝒮 n I ^ (n - k)

variable {n : ℕ} {S S' : Type} [Field S] [Field S'] [Algebra S S'] (c : γ → S) (u : cardDef_95 γ σ s r n → S)
  (t : Fin s → S') (ϑ : S')

theorem det_alg_hom_of_card_lem (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hΔ : mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (aux_decl_84 (ι := cardDef_95 γ σ s r n) 𝒮) ≠ 0)
    (aux_sym_2099 : 𝒮.aux_sym_14 (algebraMap S S' ∘ c) t ϑ I ≠ 0) (y : Fin s → S')
    (hy : ∀ j, 𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) y) (I j) = 0) :
    mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyDetDef 𝒮 n b I l) =
      mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyDetDef_2 𝒮 n I) ^ n *
        mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I).det ^ n *
      (𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) y) l ^ n +
        ∑ k, aeval (fun I' => 𝒮.aux_sym_14 (algebraMap S S' ∘ c) t ϑ I' / 𝒮.aux_sym_14 (algebraMap S S' ∘ c) t ϑ I)
          (mvpolyFinsetCardDef_3 u b I l k) * 𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) y) l ^ (k : ℕ)) := by
  set p := algebraMap S S' ∘ Sum.elim c u with hp
  have hpc : p ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  set Δ := mvpolyPolyEvalDef_14 p t ϑ (aux_decl_84 (ι := cardDef_95 γ σ s r n) 𝒮) with h_step_54219
  have hmm : ∀ I', mvpolyPolyEvalDef_14 p t ϑ (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I').det =
      Δ ^ s * 𝒮.aux_sym_14 (algebraMap S S' ∘ c) t ϑ I' := fun I' => det_eq_lem_52 𝒮 p t ϑ I' hΔ
  set aux_sym_6346 := mvpolyPolyEvalDef_14 p t ϑ (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I).det with h_step_54783
  have h_step_24723 : aux_sym_6346 ≠ 0 := by rw [h_step_54783, hmm]; exact mul_ne_zero (pow_ne_zero _ hΔ) aux_sym_2099
  have hdir : (fun k => aux_sym_636 p t (aux_sym_3978 (s := s) (r := r) n b k)) = Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) 0 := by
    funext k
    rcases k with k | k <;> simp [aux_sym_3978, aux_sym_636, p, aux_sym_4468]
  have hN := matrix_det_eq_of_mvpoly_lem_3 𝒮 p t ϑ (aux_sym_3978 n b) I l hΔ
  rw [hdir, hpc] at hN
  have hy' : ∀ j, 𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) 0) (I j) +
      ∑ j', y j' * 𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j' 1)) (I j) = 0 := fun j => by
    rw [← AuxNs3913.sum_lem_232]
    exact hy j
  have aux_sym_7917 := MatrixDetNs24.det_sum_eq_of_matrix_lem_14 (Matrix.of fun j i =>
    𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) aux_sym_2099
    (fun i => 𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) 0) (I i))
    (fun j => 𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) l)
    (𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) 0) l) y hy'
  have hx : mvpolyPolyEvalDef_14 p t ϑ (mvpolyPolyDetDef_3 𝒮 (aux_sym_3978 n b) I l) / (Δ * aux_sym_6346) =
      𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) y) l := by
    rw [hN, ← aux_sym_7917, h_step_54783, hmm, AuxNs3913.sum_lem_232 𝒮 (algebraMap S S' ∘ c) t ϑ (algebraMap S S' ∘ aux_sym_4468 u b) y l]
    have hm' : (Matrix.of fun j i =>
        𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det ≠ 0 := aux_sym_2099
    field_simp
    simp only [AuxNs1544.aux_sym_14, ← h_step_54219]
    ring
  have hD : mvpolyPolyEvalDef_14 p t ϑ (mvpolyPolyDetDef_2 𝒮 n I) = Δ * aux_sym_6346 := Polynomial.eval₂_mul _ _
  have hH : ∀ k : Fin n, mvpolyPolyEvalDef_14 p t ϑ (mvpolyPolyDetDef_4 𝒮 b I l k) =
      aux_sym_6346 ^ n * aeval (fun I' => 𝒮.aux_sym_14 (algebraMap S S' ∘ c) t ϑ I' / 𝒮.aux_sym_14 (algebraMap S S' ∘ c) t ϑ I)
        (mvpolyFinsetCardDef_3 u b I l k) := by
    intro k
    have h_step_28292 : (fun I' => 𝒮.aux_sym_14 (algebraMap S S' ∘ c) t ϑ I' / 𝒮.aux_sym_14 (algebraMap S S' ∘ c) t ϑ I) =
        fun I' => mvpolyPolyEvalDef_14 p t ϑ (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I').det / aux_sym_6346 := by
      funext I'
      rw [h_step_54783, hmm, hmm, mul_div_mul_left _ _ (pow_ne_zero _ hΔ)]
    rw [h_step_28292, show mvpolyFinsetCardDef_3 u b I l k = ∑ m ∈ Finset.univ.filter
      (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
        monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m)))) from rfl,
      alg_hom_finset_lem (fun m => u (.inr (.inl (b, I, l, k, m))))
        (fun I' => mvpolyPolyEvalDef_14 p t ϑ (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I').det) aux_sym_6346 h_step_24723]
    simp only [mvpolyPolyDetDef_4, poly_ring_hom_eq_of_mvpoly_lem_2, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp [aux_sym_636, p]
  rw [poly_ring_hom_eq_of_mvpoly_lem_2, mvpolyPolyDetDef]
  simp only [map_add, map_mul, map_pow, map_sum, ← poly_ring_hom_eq_of_mvpoly_lem_2, hH, hD]
  rw [sum_lem_139 _ _ _ (mul_ne_zero hΔ h_step_24723), hx]

end Main

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) {w g : ℕ}

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem of_mvpoly_poly_lem_42 {ι : Type} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : AuxNs302 g (g + g) h)
    (hg : g + g ≤ w ^ 2) : mvpolyPolyDef_13 w 2 (AuxNs3913.lift (π := γ ⊕ ι) (s := s) Sum.inl h) :=
  of_mvpoly_poly_lem_50 (AuxNs3913.of_mvpoly_poly_lem_95 Sum.inl_injective hh) (by omega) hg

omit [Fintype γ] in
theorem of_card_lem_90 {ι : Type} (hw : 4 ≤ w) (hA : ∀ l, AuxNs302 g g (𝒮.A l)) (hg : g + g ≤ w ^ 2)
    (hι : card (σ ⊕ Fin r) ≤ w) (l : σ ⊕ Fin r) : mvpolyPolyDef_13 w 5 (aux_sym_9082 (ι := ι) 𝒮 l) := by
  have h := sum_prod_mem_of_mvpoly_lem_11 (fun l' => AuxNs3913.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l'))
    (fun l' => of_mvpoly_poly_lem_42 (aux_lem_20031 (hA l') le_rfl (by omega)) hg) (fun _ => 1) (Finset.univ.erase l)
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact of_mvpoly_poly_lem_70 hw h ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hι))

omit [Fintype γ] [DecidableEq σ] in
theorem of_card_lem_87 {ι : Type} (hw : 4 ≤ w) (hW : AuxNs302 g g 𝒮.W) (hB : AuxNs302 g g 𝒮.B)
    (hA : ∀ l, AuxNs302 g g (𝒮.A l)) (hg : g + g ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w) :
    mvpolyPolyDef_13 w 6 (aux_decl_84 (ι := ι) 𝒮) := by
  have hW' := of_mvpoly_poly_lem_42 (ι := ι) (of_mvpoly_lem_257 hW) hg
  have hB' := of_mvpoly_poly_lem_42 (ι := ι) (aux_lem_20031 hB le_rfl (by omega)) hg
  have h := sum_prod_mem_of_mvpoly_lem_11 (fun l => AuxNs3913.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l))
    (fun l => of_mvpoly_poly_lem_42 (aux_lem_20031 (hA l) le_rfl (by omega)) hg) (fun _ => 1) Finset.univ
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact of_mvpoly_poly_lem_23 hw (of_mvpoly_poly_lem_22 hw (by norm_num) (of_mvpoly_poly_lem_23 hw hW' hB')) (of_mvpoly_poly_lem_70 hw h hι)

theorem of_mvpoly_card_lem_15 {ι : Type} (hw : 4 ≤ w) (hW : AuxNs302 g g 𝒮.W) (hB : AuxNs302 g g 𝒮.B)
    (hA : ∀ l, AuxNs302 g g (𝒮.A l)) (hg : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w)
    (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (aux_sym_5944 : ∀ k, aux_sym_388 (g + 1) (Z k)) (l : σ ⊕ Fin r) :
    mvpolyPolyDef_13 w 6 (mvpolyPolyDef_11 𝒮 Z l) := by
  have h := AuxNs3913.card_of_mvpoly_lem_2 𝒮 Sum.inl_injective aux_sym_5944 (aux_lem_20031 hW (by omega) (by omega))
    (aux_lem_20031 hB (by omega) (by omega)) l (aux_lem_20031 (hA l) (by omega) (by omega))
  have h2 : mvpolyPolyDef_13 w 2 (AuxNs3913.mvpolyDef_26 𝒮 Sum.inl Z l) := of_mvpoly_poly_lem_50 h (by omega) hg
  exact of_mvpoly_poly_lem_23 hw (of_mvpoly_poly_lem_22 hw (by norm_num) h2) (of_card_lem_90 𝒮 hw hA (by omega) hι l)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem of_mvpoly_poly_lem_19 {τ : Type} {m e : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial τ ℤ)))
    (a c : Fin m → Polynomial (MvPolynomial τ ℤ)) (α : Polynomial (MvPolynomial τ ℤ))
    (hM : ∀ i j, mvpolyPolyDef_13 w e (M i j)) (ha : ∀ i, mvpolyPolyDef_13 w e (a i)) (hc : ∀ j, mvpolyPolyDef_13 w e (c j))
    (hα : mvpolyPolyDef_13 w e α) : ∀ i j, mvpolyPolyDef_13 w e (MatrixDetNs24.matrixDef_311 M a c α i j) := by
  rintro (i | i) (j | j)
  · exact hM i j
  · exact hc i
  · exact ha j
  · exact hα

omit [Fintype γ] in
theorem aux_lem_14713 {ι : Type} (j : Fin s) (k : γ ⊕ Fin s) :
    aux_sym_388 (g + 1) (mvpolyDef_298 (γ := γ) (ι := ι) j k) := by
  rcases k with k | k
  · exact of_mvpoly_lem_82 (AuxNs3435.mvpoly_lem_83 0) (Nat.zero_le _)
  · by_cases h : k = j
    · subst h
      simpa [mvpolyDef_298] using of_mvpoly_lem_82 (aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302.AuxNs5083.aux_sym_413) (Nat.zero_le (g + 1))
    · simpa [mvpolyDef_298, h] using AuxNs3435.mvpoly_lem_83 (σ := (γ ⊕ ι) ⊕ Fin s) (g + 1)

omit [Fintype γ] [DecidableEq σ] in
theorem of_card_lem_100 {n : ℕ} (b : Fin (card σ)) (k : γ ⊕ Fin s) :
    aux_sym_388 (g + 1) (aux_sym_3978 (s := s) (r := r) n b k) := by
  rcases k with k | k
  · exact of_mvpoly_lem_82 (AuxNs3435.mvpoly_lem_226 _) (by omega)
  · exact AuxNs3435.mvpoly_lem_83 _

theorem of_det_card_lem_2 {n : ℕ} (hw : 4 ≤ w)
    (aux_sym_6395 : ∀ I', mvpolyPolyDef_13 w 10 (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I').det) (hn : n ≤ w)
    (hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2)) (b : Fin (card σ))
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) : mvpolyPolyDef_13 w 15 (mvpolyPolyDetDef_4 𝒮 b I l k) := by
  refine sum_mem_of_mvpoly_poly_lem hw (by norm_num) _ _
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]; exact hcard)) fun m hm => ?_
  have hm' := (Finset.mem_filter.mp hm).2
  have h := of_mvpoly_lem_337 (sum_prod_mem_of_mvpoly_lem_11 (fun I' => (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I').det) aux_sym_6395
    (fun I' => (m I' : ℕ)) Finset.univ) (aux_sym_6395 I) (n - ∑ I', (m I' : ℕ))
  rw [Nat.add_sub_cancel' hm'] at h
  have hC : mvpolyPolyDef_13 w 13 (Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m))))) :
      MvPolynomial ((γ ⊕ cardDef_95 γ σ s r n) ⊕ Fin s) ℤ)) :=
    of_mvpoly_poly_lem_50 (of_mvpoly_lem_200 (AuxNs3435.mvpoly_lem_226 _)) (Nat.zero_le _) (aux_le_lem_4759 hw 13)
  exact of_mvpoly_poly_lem_23 hw hC (of_mvpoly_poly_lem_70 hw h hn)

theorem of_det_card_lem {n : ℕ} (hw : 4 ≤ w) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hN : mvpolyPolyDef_13 w 10 (mvpolyPolyDetDef_3 𝒮 (aux_sym_3978 (s := s) (r := r) n b) I l))
    (hm : mvpolyPolyDef_13 w 10 (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I).det)
    (hH : ∀ k : Fin n, mvpolyPolyDef_13 w 15 (mvpolyPolyDetDef_4 𝒮 b I l k)) (hD : mvpolyPolyDef_13 w 11 (mvpolyPolyDetDef_2 𝒮 n I)) (hn : n ≤ w) :
    mvpolyPolyDef_13 w 19 (mvpolyPolyDetDef 𝒮 n b I l) := by
  unfold mvpolyPolyDetDef
  have h1 := of_mvpoly_poly_lem_23 hw (of_mvpoly_poly_lem_13 hw hN hn) (of_mvpoly_poly_lem_13 hw hm hn)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      mvpolyPolyDef_13 w 17 (mvpolyPolyDetDef_4 𝒮 b I l k * mvpolyPolyDetDef_3 𝒮 (aux_sym_3978 n b) I l ^ (k : ℕ) * mvpolyPolyDetDef_2 𝒮 n I ^ (n - k)) := by
    intro k _
    exact of_mvpoly_poly_lem_23 hw (of_mvpoly_poly_lem_23 hw (hH k)
      (of_mvpoly_poly_lem_22 hw (by norm_num) (of_mvpoly_poly_lem_13 hw hN (k.2.le.trans hn))))
      (of_mvpoly_poly_lem_22 hw (by norm_num) (of_mvpoly_poly_lem_13 hw hD ((Nat.sub_le _ _).trans hn)))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 2 ^ (w ^ 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) w)))
  exact of_mvpoly_poly_lem_58 hw (of_mvpoly_poly_lem_22 hw (by norm_num) h1) (sum_mem_of_mvpoly_poly_lem hw (by norm_num) _ _ hcard h2)

end Bounds

end MvpolyPolyNs36

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.MvpolyPolyNs72 MvpolyPolyNs36
open Fintype (card)

theorem aux_lem_2556 : mvpolyPolyAlgHomDef_2 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b I l
  set w := a + g + 4 with h_step_21501
  have hw : 4 ≤ w := by omega
  have hσ : 0 < card σ := Fin.pos b
  have hN : card σ + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hι : card (σ ⊕ Fin r) ≤ w := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_step_12413 : s ≤ w := by omega
  have h_step_36821 : n ≤ w := by omega
  have hγ : card γ ≤ g := hS.1
  have hg2 : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2 := by nlinarith
  have hV : card (Fin s → σ ⊕ Fin r) ≤ w := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc (card σ + r) ^ s ≤ (card σ + r + 1) ^ (card σ + 1) :=
          (Nat.pow_le_pow_left (Nat.le_succ _) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ w := by omega
  have hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ (2 ^ w) ^ w :=
          (Nat.pow_le_pow_left ((by omega : n + 1 ≤ w).trans Nat.lt_two_pow_self.le) _).trans
            (Nat.pow_le_pow_right (Nat.one_le_two_pow) hV)
      _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]
  have hfin : w ^ 19 ≤ G g := by
    have hf := hG.2 g
    unfold aux_sym_6031 at hf
    calc w ^ 19 ≤ ((a + g + 2) ^ 2) ^ 19 := Nat.pow_le_pow_left (by nlinarith) 19
      _ = (a + g + 2) ^ 38 := by rw [← pow_mul]
      _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ G g := hf
  have hW : AuxNs302 g g 𝒮.W := hS.2.1
  have hB : AuxNs302 g g 𝒮.B := hS.2.2.1
  have hA : ∀ l, AuxNs302 g g (𝒮.A l) := hS.2.2.2.1
  have h_step_43856 := of_card_lem_87 (ι := cardDef_95 γ σ s r n) 𝒮 hw hW hB hA (by omega) hι
  have hT : ∀ j l', mvpolyPolyDef_13 w 6 (mvpolyPolyDef_11 𝒮 (mvpolyDef_298 (ι := cardDef_95 γ σ s r n) j) l') := fun j l' =>
    of_mvpoly_card_lem_15 𝒮 hw hW hB hA hg2 hι _ (fun k => aux_lem_14713 j k) l'
  have hL : ∀ l', mvpolyPolyDef_13 w 6 (mvpolyPolyDef_11 𝒮 (aux_sym_3978 (s := s) (r := r) n b) l') := fun l' =>
    of_mvpoly_card_lem_15 𝒮 hw hW hB hA hg2 hι _ (fun k => of_card_lem_100 (r := r) b k) l'
  have aux_sym_6395 : ∀ I', mvpolyPolyDef_13 w 10 (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I').det := fun I' =>
    det_of_mvpoly_poly_lem hw (by norm_num) (by rw [Fintype.card_fin]; exact h_step_12413) _ fun j i => hT j (I' i)
  have h_step_16038 : mvpolyPolyDef_13 w 10 (mvpolyPolyDetDef_3 𝒮 (aux_sym_3978 (s := s) (r := r) n b) I l) :=
    det_of_mvpoly_poly_lem hw (by norm_num) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega) _
      (of_mvpoly_poly_lem_19 _ _ _ _ (fun j i => hT j (I i)) (fun i => hL (I i)) (fun j => hT j l) (hL l))
  have hDs : mvpolyPolyDef_13 w 11 (mvpolyPolyDetDef_2 𝒮 n I) :=
    of_mvpoly_poly_lem_23 hw (of_mvpoly_poly_lem_22 hw (by norm_num) h_step_43856) (aux_sym_6395 I)
  have hPs := of_det_card_lem 𝒮 hw b I l h_step_16038 (aux_sym_6395 I) (of_det_card_lem_2 𝒮 hw aux_sym_6395 h_step_36821 hcard b I l) hDs h_step_36821
  refine ⟨mvpolyPolyDetDef_2 𝒮 n I, mvpolyPolyDetDef 𝒮 n b I l, ?_, ?_, ?_⟩
  · have h_step_11541 : w ^ 11 ≤ w ^ 19 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact aux_lem_20031 hDs (h_step_11541.trans hfin) (h_step_11541.trans hfin)
  · exact aux_lem_20031 hPs hfin hfin
  intro S _ S' _ _ c u t ϑ
  dsimp only
  have hpc : (algebraMap S S' ∘ Sum.elim c u) ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  have h_step_9684 : mvpolyPolyEvalDef_14 (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → (𝒮.AuxNs315 (algebraMap S S' ∘ c) t ϑ ↔
      mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (aux_decl_84 (ι := cardDef_95 γ σ s r n) 𝒮) ≠ 0) := fun h_step_30850 => by
    rw [poly_prod_eq_lem_3, hpc]
    exact aux_iff_lem_851 𝒮 t ϑ _ l h_step_30850
  have h_step_38058 : mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyDetDef_2 𝒮 n I) =
      mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (aux_decl_84 (ι := cardDef_95 γ σ s r n) 𝒮) *
        mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I).det :=
    Polynomial.eval₂_mul _ _
  constructor
  · intro h_step_47743 h_step_30850 hD
    rw [h_step_38058] at hD
    have hΔ := left_ne_zero_of_mul hD
    have h_step_24723 := right_ne_zero_of_mul hD
    rw [det_eq_lem_52 𝒮 _ t ϑ I hΔ] at h_step_24723
    have aux_sym_2099 : 𝒮.aux_sym_14 (algebraMap S S' ∘ c) t ϑ I ≠ 0 := right_ne_zero_of_mul h_step_24723
    have hreg := (h_step_9684 h_step_30850).mpr hΔ
    obtain ⟨y, hy⟩ := MatrixDetNs24.aux_lem_3257 (Matrix.of fun j i =>
      𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) aux_sym_2099
      (fun i => 𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) 0) (I i))
    have aux_sym_6589 : ∀ j, 𝒮.auxDef_7086 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) y) (I j) = 0 :=
      fun j => by rw [AuxNs3913.sum_lem_232]; exact hy j
    rw [det_alg_hom_of_card_lem 𝒮 c u t ϑ b I l hΔ aux_sym_2099 y aux_sym_6589, h_step_47743 hreg y aux_sym_2099 aux_sym_6589, mul_zero]
  · intro h_step_29563 hreg y aux_sym_2099 aux_sym_6589
    have hΔ := (h_step_9684 hreg.1).mp hreg
    have hm0 : mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyMatrixDef_7 (ι := cardDef_95 γ σ s r n) 𝒮 I).det ≠ 0 := by
      rw [det_eq_lem_52 𝒮 _ t ϑ I hΔ]
      exact mul_ne_zero (pow_ne_zero _ hΔ) aux_sym_2099
    have hP := h_step_29563 hreg.1 (by rw [h_step_38058]; exact mul_ne_zero hΔ hm0)
    rw [det_alg_hom_of_card_lem 𝒮 c u t ϑ b I l hΔ aux_sym_2099 y aux_sym_6589] at hP
    refine (mul_eq_zero.mp hP).resolve_left ?_
    rw [h_step_38058]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hΔ hm0)) (pow_ne_zero _ hm0)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
