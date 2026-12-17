import Proofs.MvPolynomial.MvpolyMatrixDetEqZero9
import Proofs.MvPolynomial.MvpolyMatrixDet230

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823.aux_sym_10149
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000 aux_sym_6671.L aux_sym_4729.M.AuxNs4118
open aux_sym_4729 (aux_sym_1701 AuxStruct114 aux_sym_8270)
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 AuxNs104)
variable {D : AuxStruct54} {c : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {p d d' R j : ℕ} {v : aux_sym_360 p} {g a : aux_sym_5046 D.n ℚ} {F : ℕ → ℕ}

theorem aux_lem_9894 (aux_sym_1168 : aux_sym_4729.M.aux_sym_10087 F) (h : aux_sym_4729.M.aux_sym_3305 D c 𝔱 R) : ∃ (E E' : aux_sym_5046 D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ (∀ i j, aux_sym_1701 (F R) (E i j)) ∧
    (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ aux_decl_427 D.L (aux_sym_135 c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : aux_sym_360 p) δ, aux_sym_6522 v c 𝔱 δ → ∃ l : _ → ℂ, aux_decl_38 δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨e, al, k⟩ := aux_sym_1168 D c 𝔱 R h
  have b := h.2.1
  clear h
  let E : aux_sym_5046 D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : aux_sym_5046 D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ aux_decl_427 D.L (aux_sym_135 c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • aux_sym_135 c) (Submodule.smul_mem _ _ (aux_lem_3956.2 fun φ =>
      aux_lem_33201.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [aux_sym_8511, ← aux_decl_427] at h
    have u := congrArg (· *ᵥ e i) (aux_sym_3044 b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w aux_sym_3055 aux_sym_2416 using wt
  refine ⟨E, _, w, i, fun i j => al j i, aux_sym_3055, dg _ _ aux_sym_2416, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  choose l h' using fun i => (k i).2 _ (aux_lem_11211 h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (aux_decl_38 δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (aux_eq_lem_2452 δ _).symm.trans (congrArg aux_sym_135 ((eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [aux_sym_8511]; exact aux_sym_2416 i) (h' i)⟩
theorem of_det_prime_lem (ch : N.aux_sym_8136) (m : c ∈ D.X) (hp : p.Prime) (hj : aux_sym_10430 D D d' a) (h : aux_sym_10430 D D d g) (r : AuxNs133 (aux_sym_3135 v) (D.pm c))
    (i : aux_sym_5750 (aux_sym_3135 v) (Complex.I • aux_sym_135 c)) (aux_sym_5026 : AuxNs133 (aux_sym_3135 v) (aux_decl_38 a)) (aux_sym_5923 : AuxNs133 (aux_sym_3135 v) (aux_decl_38 g⁻¹))
    (o : v.V.valuation (D.pm c * aux_decl_38 g⁻¹ * aux_decl_38 a * D.pm c + (1 - D.pm c) * aux_decl_38 g⁻¹ * aux_decl_38 a * (1 - D.pm c)).det = 1) :
    aux_sym_5750 (aux_sym_3135 v) (aux_sym_6817 c (a⁻¹ * g)) := by
  obtain ⟨b, -, e, -⟩ := aux_sym_3431 ch m (aux_lem_5129 (aux_lem_33225 hj) h)
  rw [Matrix.mul_inv_rev, aux_eq_lem_11144 hj, aux_eq_lem_12289, ← mul_assoc] at e
  exact solve hp ((r.mul aux_sym_5923).mul aux_sym_5026) (((AuxNs133.aux_sym_62.aux_sym_60 r).mul aux_sym_5923).mul aux_sym_5026) r i b e o.not_lt
open MvPolynomial in
theorem mvpoly_complex_le_of_matrix_lem {k : ℕ} (t : ℂ) (q a : aux_sym_5046 D.n ℂ) (Ξ : Matrix (Fin D.n) (Fin k) ℂ) :
    (aux_sym_7815 D.L (C t) (q.map C) (a.map C) (Ξ.map C *ᵥ X) : MvPolynomial (Fin k) ℂ).totalDegree ≤ 2 * D.n := by
  have u : aux_sym_3340 1 (ad D.L _ (-(Ξ.map C *ᵥ X : _ → MvPolynomial (Fin k) ℂ))) := of_mvpoly_complex_lem_50 fun i => neg_mem
    (show ∑ l, C (Ξ i l) * X l ∈ _ from sum_mem fun l _ => by rw [C_mul']; exact Submodule.smul_mem _ _ (aux_mem_lem_1690 l))
  have z := fun q : aux_sym_5046 D.n ℂ => aux_sym_3340.c (ι := Fin k) (k := 0) q
  have := ((((z q).mul ((aux_sym_3340.aux_sym_62.add u.up).add ((u.mul u).aux_sym_10448 t))).mul (z a)).mul (z q)).add
    (((aux_sym_3340.aux_sym_62.aux_sym_60 (z q)).mul (z a)).mul (aux_sym_3340.aux_sym_62.aux_sym_60 (z q))).up
  rw [← pow_two] at this
  simpa only [aux_sym_7815, zero_add, add_zero, Fintype.card_fin] using aux_sym_2988 this.det
def aux_sym_1601 (F : ℕ → ℕ) (R j : ℕ) {l m : Type} (M : Matrix l m ℂ) : Prop := ∀ a b, aux_sym_1701 (F^[j] R) (M a b)
section
variable (aux_sym_8744 : AuxStruct114 F) (B : aux_sym_4729.aux_sym_6058 R) {l m n : Type} {M M' : Matrix l m ℂ}
include aux_sym_8744
theorem aux_lem_28344 {j' : ℕ} (h : j ≤ j' := by omega) : F^[j] R ≤ F^[j'] R := Function.monotone_iterate_of_id_le aux_sym_8744.aux_sym_3 h R
theorem aux_sym_1601.up (h : aux_sym_1601 F R j M) {j' : ℕ} (e : j ≤ j' := by omega) : aux_sym_1601 F R j' M := fun a b => (h a b).up (aux_lem_28344 aux_sym_8744 e)
include B
theorem aux_sym_8675 (j : ℕ) : 65536 ≤ F^[j] R := le_trans B (aux_lem_28344 (j := 0) aux_sym_8744)
theorem aux_sym_1601.add (h : aux_sym_1601 F R j M) (k : aux_sym_1601 F R j M') : aux_sym_1601 F R (j + 1) (M + M') := fun a b =>
  (aux_sym_4729.M.aux_sym_5847 (aux_sym_8675 aux_sym_8744 B j) (h a b) (k a b)).up (aux_sym_8744.aux_sym_7235.trans_eq (Function.iterate_succ_apply' F j R).symm)
theorem aux_sym_1601.aux_sym_60 (h : aux_sym_1601 F R j M) (k : aux_sym_1601 F R j M') : aux_sym_1601 F R (j + 1) (M - M') := fun a b =>
  (aux_sym_8744.aux_lem_13541 (h a b) (k a b) (aux_sym_8675 aux_sym_8744 B j)).up (Function.iterate_succ_apply' F j R).ge
variable [Fintype m] [DecidableEq m] (cd : Fintype.card m ≤ R)
omit [Fintype m] in
theorem aux_sym_1601.aux_sym_62 : aux_sym_1601 F R j (1 : Matrix m m ℂ) := fun a b => by
  rw [one_apply]; split_ifs
  exacts [by simpa using aux_sym_4729.M.aux_lem_15005 (K := ℂ) (aux_sym_8675 aux_sym_8744 B j) (c := 1) le_rfl, by simpa using aux_sym_4729.M.aux_lem_15005 (K := ℂ) (aux_sym_8675 aux_sym_8744 B j) (c := 0) zero_le_one]
include cd
theorem aux_sym_1601.mul {N : Matrix m n ℂ} (h : aux_sym_1601 F R j M) (k : aux_sym_1601 F R j N) : aux_sym_1601 F R (j + 1) (M * N) := fun a b =>
  (aux_sym_8744.of_matrix_lem_197 h k (cd.trans (aux_lem_28344 (j := 0) aux_sym_8744)) (aux_sym_8675 aux_sym_8744 B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem aux_sym_1601.aux_decl_130 {E E' : Matrix m m ℂ} (h : aux_sym_1601 F R j E) (e : E' * E = 1) : aux_sym_1601 F R (j + 1) E' := fun a b =>
  (aux_sym_8744.aux_lem_18589 h e (cd.trans (aux_lem_28344 (j := 0) aux_sym_8744)) (aux_sym_8675 aux_sym_8744 B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem aux_sym_1601.det {E : Matrix m m ℂ} (h : aux_sym_1601 F R j E) : aux_sym_1701 (F^[j + 1] R) E.det :=
  (aux_sym_8744.det_lem_27 h (cd.trans (aux_lem_28344 (j := 0) aux_sym_8744)) (aux_sym_8675 aux_sym_8744 B j)).up (Function.iterate_succ_apply' F j R).ge
end
theorem of_complex_lem_487 (aux_sym_8744 : AuxStruct114 F) (B : aux_sym_4729.aux_sym_6058 R) (n : D.n ≤ R) {q a : aux_sym_5046 D.n ℂ} (h : aux_sym_1601 F R 3 q) (k : aux_sym_1601 F R 2 a) (t : ℂ) :
    aux_sym_1701 (F^[8] R) (aux_sym_7815 D.L t q a 0) := by
  have cd : Fintype.card (Fin D.n) ≤ R := by simpa using n
  have r := (aux_sym_1601.aux_sym_62 aux_sym_8744 B).aux_sym_60 aux_sym_8744 B h
  simpa [aux_sym_7815, aux_eq_zero_lem_1359] using (((((h.up aux_sym_8744).mul aux_sym_8744 B cd (k.up aux_sym_8744)).mul aux_sym_8744 B cd (h.up aux_sym_8744)).add aux_sym_8744 B
    ((r.mul aux_sym_8744 B cd (k.up aux_sym_8744)).mul aux_sym_8744 B cd (r.up aux_sym_8744))).det aux_sym_8744 B cd :)
open MvPolynomial IsLocalRing in
theorem aux_lem_4356 (ch : N.aux_sym_8136) (t1 : primeComplexDef_19) (aux_sym_8744 : AuxStruct114 F) (tor : aux_sym_4729.M.auxDef_11570 F) (aux_sym_1168 : aux_sym_4729.M.aux_sym_10087 F) (ce : aux_sym_4729.M.auxDef_8050 F) (aux_sym_3939 : aux_sym_4729.M.AuxNs3461 F) :
    aux_sym_4729.M.finsetCardDef_5 (aux_sym_8270 F) := fun D c 𝔱 M R z ⟨M0, aux_sym_7414, aux_sym_2561⟩ => by
  classical
  have b := z.2.1
  have m : c ∈ D.X := b.1.1
  have aux_sym_9577 := z.1.1
  have nR : D.n ≤ R := z.1.2.1.1
  have cn : Fintype.card (Fin D.n) ≤ R := by simpa using nR
  obtain ⟨E, E', w, i, h_step_43461, aux_sym_3055, e, hδ⟩ := aux_lem_9894 aux_sym_1168 z
  replace h_step_43461 : aux_sym_1601 F R 1 E := h_step_43461
  have h_step_4581 := h_step_43461.aux_decl_130 aux_sym_8744 aux_sym_9577 cn i
  obtain ⟨k, ε, aux_sym_5284, f⟩ := aux_sym_111 i aux_sym_3055 e m
  have qq : aux_sym_1601 F R 3 (D.pm c) := f ▸ aux_sym_1601.mul aux_sym_8744 aux_sym_9577 (by simpa using (aux_sym_5284.trans ((Nat.div_le_self _ 2).trans (rank_le_width _))).trans nR)
    (fun _ _ => h_step_43461.up aux_sym_8744 (j' := 2) (by decide) _ _) fun _ _ => h_step_4581 _ _
  obtain ⟨s₀, s1, s2, aux_sym_7098⟩ := ce D c 𝔱 R z
  let J := {x // x ∈ s₀}
  let a : J → {α // ∃ d, aux_sym_10430 D D d α} := fun j => ⟨j.1, (s2 _ j.2).2⟩
  have aux_sym_4055 : ∀ j, aux_sym_1601 F R 1 (aux_decl_38 (a j).1) := fun j x y => aux_sym_4729.M.aux_lem_24355 ((s2 _ j.2).1 x y)
  have h_step_20636 := fun j => (aux_sym_4055 j).aux_decl_130 aux_sym_8744 aux_sym_9577 cn (aux_eq_lem_10626 (a j).2.choose_spec)
  have aux_sym_6682 : ∀ {S : Subring ℂ}, AuxNs133 S E → AuxNs133 S E' → AuxNs133 S (E.submatrix id ε) ∧ AuxNs133 S (E'.submatrix ε id) ∧ AuxNs133 S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ AuxNs133.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => aux_sym_7815 D.L (C 2⁻¹) ((D.pm c).map C) ((aux_decl_38 (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = aux_sym_7815 D.L 2⁻¹ (D.pm c) (aux_decl_38 (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [aux_eq_lem_12347]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  refine aux_sym_4729.M.of_prime_lem_42 (P := fun p v => ∀ j P, aux_sym_4729.M.AuxStruct50 (F^[j] R) P → j ≤ 99 → P p v)
    (fun p hp t V l l' s j P h k => aux_sym_4729.M.aux_lem_32775 h (aux_sym_8744.aux_sym_4537 j k) p hp t V l l' s) (fun p v hp U δ ty => ?_) le_rfl
  have T := U 1 _ (tor D c 𝔱 M R z M0 aux_sym_2561) (by decide)
  have U' := U 1 _ (aux_sym_4729.M.aux_lem_19645 aux_sym_7098) (by decide)
  have aux_sym_7269 : M + Fintype.card J * (Finset.univ.sup fun j => (Q j).totalDegree) < p := by
    have aux_sym_10729 : aux_sym_4729.aux_sym_6058 (F R) := aux_sym_8675 aux_sym_8744 aux_sym_9577 1
    exact U 2 _ (aux_sym_4729.M.aux_lem_32775 (aux_sym_4729.M.aux_lt_lem_747 _) ((aux_sym_4729.AuxNs4961.ad aux_sym_10729 (aux_sym_4729.AuxNs4961.aux_sym_151 (aux_sym_2561.trans (aux_sym_8744.aux_sym_3 R))) (aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_10729 (aux_sym_4729.AuxNs4961.aux_sym_151 (by simpa [J] using s1))
      ((Finset.sup_le fun j _ => mvpoly_complex_le_of_matrix_lem _ _ _ _).trans (aux_sym_4729.AuxNs4961.aux_sym_255 (j := 0) aux_sym_10729 (aux_sym_4729.K.P.aux_sym_105 aux_sym_10729) (nR.trans (aux_sym_8744.aux_sym_3 R)))))).trans aux_sym_8744.aux_sym_7235)) (by decide)
  have aux_sym_8374 : ∀ {x : ℂ}, aux_sym_1701 (F^[2] R) x → x ∈ aux_sym_3135 v := fun h => U 3 _ (aux_sym_4729.M.aux_lem_32775 (aux_sym_3939.aux_mem_lem_2650 h (aux_sym_8675 aux_sym_8744 aux_sym_9577 2))
    (max_le (aux_lem_28344 aux_sym_8744) (Function.iterate_succ_apply' F 2 R).ge)) (by decide)
  have aux_sym_3392 : AuxNs133 (aux_sym_3135 v) E := fun x y => aux_sym_8374 (h_step_43461.up aux_sym_8744 (by decide) x y)
  have h_step_17443 : AuxNs133 (aux_sym_3135 v) E' := fun x y => aux_sym_8374 (h_step_4581 x y)
  have aux_sym_2058 : aux_sym_5750 (aux_sym_3135 v) (Complex.I • aux_sym_135 c) := fun x => aux_sym_8374 ((aux_sym_8744.aux_lem_31527 (aux_sym_4729.K.P.aux_lem_32291 aux_sym_9577 1 (by decide) (by simp)) (aux_lem_19932 z.2.2.1 x) aux_sym_9577).up
    (aux_lem_28344 (j := 1) aux_sym_8744))
  have r2 : (2 : ℂ)⁻¹ ∈ aux_sym_3135 v := aux_sym_8374 (aux_sym_4729.K.P.aux_lem_32291 (aux_sym_8675 aux_sym_8744 aux_sym_9577 2) 16 le_rfl (by norm_num))
  have aux_sym_5026 : ∀ j, (AuxNs133 (aux_sym_3135 v) (aux_decl_38 (a j).1) ∧ AuxNs133 (aux_sym_3135 v) (aux_decl_38 (a j).1⁻¹)) ∧ v.V.valuation (aux_sym_7815 D.L 2⁻¹ (D.pm c) (aux_decl_38 (a j).1⁻¹) 0) = 1 := fun j =>
    ⟨⟨fun x y => aux_sym_8374 ((aux_sym_4055 j).up aux_sym_8744 (by decide) x y), fun x y => aux_sym_8374 (h_step_20636 j x y)⟩,
      U 8 _ (aux_sym_4729.M.aux_eq_lem_12777 (of_complex_lem_487 aux_sym_8744 aux_sym_9577 nR qq (h_step_20636 j) _) (aux_sym_3431 ch m (a j).2.choose_spec).2.2.2) (by decide)⟩
  obtain ⟨h_step_23743, h_step_20628, aux_sym_816⟩ := aux_sym_6682 aux_sym_3392 h_step_17443
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, aux_sym_4428⟩ := conj i aux_sym_3055 e hp (aux_sym_3392.le aux_le_lem_4959) (h_step_17443.le aux_le_lem_4959) hk fl ul
  have := Nat.le_of_dvd M0 aux_sym_7414
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, aux_lem_3587 one_pos, aux_lem_3587 one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := aux_iff_lem_2089.1 hk
    exact aux_iff_lem_2089.2 ⟨hp.pos, h1, h2, h3, aux_lem_2171 hp hk c1, aux_lem_2171 hp (aux_lem_33225 hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, aux_lem_7013 aux_sym_7414 t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := aux_sym_6144 (v := v) hp
  have cm : ∀ {x}, x ∈ aux_sym_3135 v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, aux_le_lem_4959 h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    mem_of_subring_lem_21 (cm r2) (fun _ _ => cm (aux_sym_816 _ _)) (fun _ _ => cm ((aux_sym_5026 j).1.2 _ _)) (AuxNs133.aux_sym_317 (fun _ _ => cm (h_step_23743 _ _)) fun x => ⟨X x, map_X ..⟩)
  have aux_sym_10871 : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (aux_sym_7815 D.L 2⁻¹ (D.pm c) (aux_decl_38 (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, aux_lem_21176, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := aux_decl_297 (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (aux_sym_10871 j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (aux_sym_5026 j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → aux_sym_5046 D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, aux_sym_10430 D D d (a' o)) ∧ AuxNs133 (aux_sym_3135 v) (aux_decl_38 (a' o)) ∧ AuxNs133 (aux_sym_3135 v) (aux_decl_38 (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, aux_lem_3587 one_pos⟩, of_prime_coprime_lem_5 hp p.coprime_one_left (aux_lem_3587 one_pos), of_prime_coprime_lem_5 hp p.coprime_one_left (aux_lem_33225 (aux_lem_3587 one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, aux_lem_33225 h⟩, (aux_sym_5026 j).1.2, (aux_eq_lem_11144 h).symm ▸ (aux_sym_5026 j).1.1⟩
  let u := fun {ξ} (x : aux_sym_5750 (aux_sym_3135 v) ξ) y => (⟨_, aux_le_lem_4959 (h_step_20628.aux_sym_317 x y)⟩ : v.V)
  let AuxStruct245 := fun β (z : Option J × _) => β ∈ aux_sym_6570.aux_decl_241 D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ aux_sym_10430 D D d η ∧ aux_sym_10430 D D d η' ∧ β * η = η' * δ ∧
    ∃ x : aux_sym_5750 (aux_sym_3135 v) (aux_sym_6817 c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ aux_sym_6570.aux_decl_241 D p M δ, ∃ z ∈ Z, AuxStruct245 β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have aux_sym_2634 := fun {ξ} (x : aux_sym_5750 (aux_sym_3135 v) ξ) => aux_sym_619 (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := h_step_20628.aux_sym_317 x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, aux_lem_21176]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (aux_sym_10448 t' v.lt)
    by_cases x : aux_sym_5750 (aux_sym_3135 v) (aux_sym_6817 c (1 * η'))
    · exact ⟨_, (aux_sym_2634 x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ : ∃ j, aux_sym_5750 (aux_sym_3135 v) (aux_sym_6817 c ((a j).1⁻¹ * η')) := by
      obtain ⟨b, u, y⟩ := U' d η' o h'
      exact ⟨⟨b, u⟩, of_det_prime_lem ch m hp (s2 b u).2.choose_spec h' aux_sym_816 aux_sym_2058 (aux_sym_5026 ⟨b, u⟩).1.1 (of_prime_coprime_lem_5 hp o (aux_lem_33225 h')) y⟩
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (aux_sym_2634 y).2 j ((aux_sym_10871 j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ aux_sym_6817 c ((a j).1⁻¹ * η') = _ from (aux_sym_3431 ch m (aux_lem_5129 r h')).1] at n
    exact (one_mul η').symm ▸ aux_sym_90 ch m hp h' r aux_sym_816 aux_sym_2058 r2 (aux_sym_5026 j).1.2 y n
  have B : ∀ β β' z, AuxStruct245 β z → AuxStruct245 β' z → AuxNs133 v.V.toSubring (aux_decl_38 (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, h_step_2610⟩ := ha z.1
    choose t t1 t2 using fun n => eq_of_prime_lem_123 hp (sub_mem (h_step_20628.aux_sym_317 x' n) (h_step_20628.aux_sym_317 x n)) ((aux_lem_21176 (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := aux_sym_1626 ch m (aux_lem_5129 r g) (aux_lem_5129 r g') hk (aux_le_lem_4959 r2) aux_sym_4428 (by
      rw [Matrix.mul_inv_rev, aux_eq_lem_12289]; exact ((of_prime_coprime_lem_5 hp o (aux_lem_33225 g)).mul h_step_2610).le aux_le_lem_4959) (aux_eq_lem_12289 .. ▸ (r1.mul (of_prime_coprime_lem_5 hp o' g')).le aux_le_lem_4959)
      (fun n => aux_le_lem_4959 (x n)) (fun n => aux_le_lem_4959 (x' n)) (by
        rw [neg_add_eq_sub, ← (aux_sym_3431 ch m (aux_lem_5129 r g)).1, ← (aux_sym_3431 ch m (aux_lem_5129 r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.aux_sym_317 ((h_step_23743.le aux_le_lem_4959).aux_sym_317 t1))
    have := (((of_prime_coprime_lem_5 hp o h).le aux_le_lem_4959).mul this).mul ((of_prime_coprime_lem_5 hp o' (aux_lem_33225 h')).le aux_le_lem_4959)
    rwa [← aux_eq_lem_12289, ← aux_eq_lem_12289, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), aux_eq_lem_14076 r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, aux_eq_lem_8832 h, one_mul, mul_assoc, mul_assoc,
      aux_eq_lem_8832 h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, AuxStruct245 β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (aux_sym_7014.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos aux_sym_5284)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, aux_lem_24660 hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (aux_lem_4045 r.1.2.1 (aux_lem_5075 hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end aux_sym_6671.aux_sym_9823.aux_sym_10149
