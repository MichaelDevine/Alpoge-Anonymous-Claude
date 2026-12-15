import Proofs.CoreArithmetic.ArtinGaloisNs780ArtinGaloisLe

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2938
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem poly_supp_coeff_le_lem_10 {t : F} {w v : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) (h : v.IsEquiv w) : v ∈ PolynomialRingsNs106 K t := by
  refine ⟨fun c c' => (h _ _).trans (hw.1 c c'), fun P => ?_⟩
  have hle : ∀ n ∈ P.support, v (ι (P.coeff n)) ≤ v (Polynomial.aeval t P) := fun n hn =>
    (h _ _).2 ((hw.2 P).symm ▸ Finset.le_sup (f := fun n => w (ι (P.coeff n))) hn)
  refine le_antisymm ?_ (Finset.sup_le hle)
  rcases P.support.eq_empty_or_nonempty with e | ne
  · rw [Polynomial.support_eq_empty.1 e]; simp
  · obtain ⟨n, hn, e⟩ := Finset.exists_mem_eq_sup _ ne fun n => w (ι (P.coeff n))
    have : v (Polynomial.aeval t P) = v (ι (P.coeff n)) := by
      have e' : w (Polynomial.aeval t P) = w (ι (P.coeff n)) := (hw.2 P).trans e
      exact le_antisymm ((h _ _).2 e'.le) ((h _ _).2 e'.ge)
    rw [this]; exact Finset.le_sup (f := fun n => v (ι (P.coeff n))) hn

variable {D : Derivation K F F} {base : Set F} {sum_eq_lem_2612 : (F → F) → Set F}

def IsAbsMemPred56 (C : Complex 2 K F D base sum_eq_lem_2612) (t : F) (x : C.V) : Prop := (C.S x).polynomial_rings_lt_lem_158 ∈ PolynomialRingsNs106 K t

inductive CoreArithmeticNs24 (C : Complex 2 K F D base sum_eq_lem_2612) (t : F) : (Σ x, (C.S x).Dir) → (Σ x, (C.S x).Dir) → Prop
  | edge {e e'} : C.Edge e e' → CoreArithmeticNs24 C t e e'
  | coreArithmeticDef_2112 {z : C.V} (d d' : (C.S z).Dir) : ¬ IsAbsMemPred56 C t z → CoreArithmeticNs24 C t ⟨z, d⟩ ⟨z, d'⟩

variable (C : Complex 2 K F D base sum_eq_lem_2612) (t : F)

def CoreArithmeticNs3820 (e e' : Σ x : {x // IsAbsMemPred56 C t x}, (C.S x.1).Dir) : Prop :=
  Relation.TransGen (CoreArithmeticNs24 C t) ⟨e.1.1, e.2⟩ ⟨e'.1.1, e'.2⟩

theorem combinatorics_graph_exists_lem_162 {x y : C.V} (h : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y) :
    Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨d, d', e⟩ := hab
    exact (Relation.ReflTransGen.single ⟨d', d, C.symm _ _ e⟩).trans ih

theorem combinatorics_graph_exists_lem_290 (x y : C.V) : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y :=
  (combinatorics_graph_exists_lem_162 C (C.conn x)).trans (C.conn y)

theorem coreArithmeticDef_120 (x0 : {x // IsAbsMemPred56 C t x}) (z : C.V)
    (hz : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x0.1 z) :
    (∃ h : IsAbsMemPred56 C t z, Relation.ReflTransGen (fun y z => ∃ d d', CoreArithmeticNs3820 C t ⟨y, d⟩ ⟨z, d'⟩) x0 ⟨z, h⟩) ∨
    (¬ IsAbsMemPred56 C t z ∧ ∃ v : {x // IsAbsMemPred56 C t x}, Relation.ReflTransGen (fun y z => ∃ d d', CoreArithmeticNs3820 C t ⟨y, d⟩ ⟨z, d'⟩) x0 v ∧
      ∃ val_iff_lem_160, ∀ d, Relation.TransGen (CoreArithmeticNs24 C t) ⟨v.1, val_iff_lem_160⟩ ⟨z, d⟩) := by
  induction hz with
  | refl => exact Or.inl ⟨x0.2, Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨e1, e2, he⟩ := hyz
    rcases ih with ⟨hy, r⟩ | ⟨hy, v, r, val_iff_lem_160, p⟩
    · by_cases hz : IsAbsMemPred56 C t z
      · exact Or.inl ⟨hz, r.tail ⟨e1, e2, Relation.TransGen.single (CoreArithmeticNs24.edge he)⟩⟩
      · exact Or.inr ⟨hz, ⟨y, hy⟩, r, e1, fun d =>
          (Relation.TransGen.single (CoreArithmeticNs24.edge he)).tail (CoreArithmeticNs24.coreArithmeticDef_2112 e2 d hz)⟩
    · by_cases hz : IsAbsMemPred56 C t z
      · exact Or.inl ⟨hz, r.tail ⟨val_iff_lem_160, e2, (p e1).tail (CoreArithmeticNs24.edge he)⟩⟩
      · exact Or.inr ⟨hz, v, r, val_iff_lem_160, fun d => ((p e1).tail (CoreArithmeticNs24.edge he)).tail (CoreArithmeticNs24.coreArithmeticDef_2112 e2 d hz)⟩

variable {C t}
def matrixDef_10 (hc : ∀ x, LevelSeven.IsCoreArithmeticExistsPred284 (C.S x) ∅) (hcov : ∀ w ∈ PolynomialRingsNs106 K t, ∃ x, (C.S x).polynomial_rings_lt_lem_158.IsEquiv w)
    (x0 : {x // IsAbsMemPred56 C t x}) : Frame D t where
  V := {x // IsAbsMemPred56 C t x}
  finite := by haveI := C.finite; infer_instance
  root := x0
  S x := C.S x.1
  matrix_linear_dvd_of_ideal_prime_lem x := x.2
  combinatorics_graph_eq_lem_462 w hw := by
    obtain ⟨x, hx⟩ := hcov w hw
    exact ⟨⟨x, poly_supp_coeff_le_lem_10 hw hx⟩, hx⟩
  prop_fld_2232 x := hc x.1
  Adj := CoreArithmeticNs3820 C t
  conn x := by
    rcases coreArithmeticDef_120 C t x0 x.1 (combinatorics_graph_exists_lem_290 C _ _) with ⟨h, r⟩ | ⟨h, -⟩
    · exact r
    · exact absurd x.2 h

section matrix_linear_dvd_of_ideal_prime_lem
variable [IsUltrametricDist K] [IsAlgClosed K]

theorem matrixDef_726 (x : K) : NormedField.toAbsoluteValue K x = ‖x‖ := rfl

theorem mvpoly_poly_coeff_eq_lem_178 (r : K) :
    (Polynomial.X - Polynomial.C r).gaussNorm (NormedField.toAbsoluteValue K) 1 = max 1 ‖r‖ := by
  have c0 : (Polynomial.X - Polynomial.C r).coeff 0 = -r := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  have c1 : (Polynomial.X - Polynomial.C r).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero]
  have c2 : ∀ i, (Polynomial.X - Polynomial.C r).coeff (i + 2) = 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega), sub_zero]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · unfold Polynomial.gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i _ => ?_
      match i with
      | 0 => rw [c0, matrixDef_726, norm_neg, pow_zero, mul_one]; exact le_max_right _ _
      | 1 => rw [c1, matrixDef_726, norm_one, one_pow, mul_one]; exact le_max_left _ _
      | i + 2 => rw [c2 i, matrixDef_726, norm_zero, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_left _ _)
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 1)
    rwa [c1, matrixDef_726, norm_one, one_pow, mul_one] at this
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 0)
    rwa [c0, matrixDef_726, norm_neg, pow_zero, mul_one] at this

theorem norm_eq_lem_36 (w : Valuation F Γ) (hN : FinPlaceDetStruct K w) {t : F} (h1 : w t = 1) (hs : ∀ c : K, ¬ w (t - ι c) < 1)
    (r : K) : ∃ m : K, ‖m‖ = max 1 ‖r‖ ∧ w (t - ι r) = w (ι m) := by
  by_cases hr : ‖r‖ ≤ 1
  · refine ⟨1, by simp [max_eq_left hr], ?_⟩
    rw [map_one, map_one]
    refine le_antisymm ((w.map_sub _ _).trans (max_le h1.le ?_)) (not_lt.1 (hs r))
    simpa using (hN r 1).2 (by simpa using hr)
  · push_neg at hr
    refine ⟨r, (max_eq_right hr.le).symm, w.map_sub_eq_of_lt_right ?_⟩
    rw [h1]
    have : ¬ w (ι r) ≤ w (ι 1) := fun h => (not_le.2 hr) (by simpa using (hN r 1).1 h)
    simpa using lt_of_not_ge this

theorem poly_norm_eq_lem (w : Valuation F Γ) (hN : FinPlaceDetStruct K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) (P : Polynomial K) :
    ∃ m : K, ‖m‖ = P.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧ w (Polynomial.aeval t P) = w (ι m) := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm : ∀ P Q : Polynomial K, (P * Q).gaussNorm (NormedField.toAbsoluteValue K) 1 =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 * Q.gaussNorm (NormedField.toAbsoluteValue K) 1 :=
    fun P Q => Polynomial.gaussNorm_mul (c := 1) (hna := hna) (hc := one_pos) (p := P) (q := Q)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Multiset K, ∃ m : K,
      ‖m‖ = (s.map fun a => Polynomial.X - Polynomial.C a).prod.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧
      w (Polynomial.aeval t (s.map fun a => Polynomial.X - Polynomial.C a).prod) = w (ι m) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [Multiset.map_zero, Multiset.prod_zero, ← map_one Polynomial.C, Polynomial.gaussNorm_C, matrixDef_726]
    | cons r s ih =>
      obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := ih
      obtain ⟨m', h_le_hyp_4530, h_eq_hyp_7292⟩ := norm_eq_lem_36 w hN h1 hs r
      refine ⟨m' * m, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hm, mvpoly_poly_coeff_eq_lem_178, norm_mul, h_le_hyp_4530, hm1]
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [matrix_linear_eq_zero_lem_508, h_eq_hyp_7292]
  obtain ⟨m, h_eq_hyp_8490, h2'⟩ := mvpoly_poly_tot_deg_le_lem_206 P.roots
  have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨P.leadingCoeff * m, ?_, ?_⟩
  · conv_rhs => rw [← e]
    rw [hm, Polynomial.gaussNorm_C, matrixDef_726, norm_mul, h_eq_hyp_8490]
  · conv_lhs => rw [← e]
    simp only [map_mul, Polynomial.aeval_C]
    rw [h2']

theorem witt_subspace_prop_lem_326 (w : Valuation F Γ) (hN : FinPlaceDetStruct K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) : w ∈ PolynomialRingsNs106 K t := by
  refine ⟨hN, fun P => ?_⟩
  obtain ⟨m, hm, e⟩ := poly_norm_eq_lem w hN h1 hs P
  rw [e]
  refine le_antisymm ?_ (Finset.sup_le fun n _ => (hN _ _).2 ?_)
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P)
    rw [matrixDef_726, one_pow, mul_one] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, norm_zero] at hi
      rw [hi, norm_eq_zero] at hm
      simp [hm]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun n => w (ι (P.coeff n)))
        (Polynomial.mem_support_iff.2 h0))
      exact le_antisymm ((hN _ _).2 (by rw [hm, hi])) ((hN _ _).2 (by rw [hm, hi]))
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P) (hc := zero_le_one) (i := n)
    rw [matrixDef_726, one_pow, mul_one] at this
    rw [hm]; exact this
end matrix_linear_dvd_of_ideal_prime_lem

theorem combinatorics_graph_le_lem_3192 {S : CoreArithmeticNs212 2 K F D} (d : S.Dir) {g : F} (h : S.polynomial_rings_lt_lem_158 g ≤ 1) (ho : IsPolynomialRingsIffPred48 (S.w d g) = 0) :
    S.w d g ≤ 1 := by
  by_cases matrixLinearDef_936 : g = 0
  · simp [matrixLinearDef_936]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 matrixLinearDef_936
  have hx0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 matrixLinearDef_936
  rw [artin_galois_le_of_val_lem hx0 one_ne_zero] at h
  rw [artin_galois_le_of_val_lem hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.prop_fld_810 g] at h'⟩

theorem core_arithmetic_eq_lem_140 (S : CoreArithmeticNs212 2 K F D) {t : F} (mvpoly_poly_submodule_exists_lem_6 : ¬ (S.polynomial_rings_lt_lem_158 t = 1 ∧ ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (t - ι c) < 1)) :
    (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 t) 1 with h | h | h
  · exact Or.inl fun d => (core_arithmetic_lt_lem_446 (S := S) d h).le
  · push_neg at mvpoly_poly_submodule_exists_lem_6
    obtain ⟨c, hc⟩ := mvpoly_poly_submodule_exists_lem_6 h
    left; intro d
    have hc1 : S.polynomial_rings_lt_lem_158 (ι c) ≤ 1 := by
      have := S.polynomial_rings_lt_lem_158.map_sub t (t - ι c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - ι c) (ι c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (core_arithmetic_lt_lem_446 (S := S) d hc).le (combinatorics_graph_le_lem_3192 d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using core_arithmetic_lt_lem_164 (S := S) d (show S.polynomial_rings_lt_lem_158 1 < S.polynomial_rings_lt_lem_158 t by simpa using h)

theorem mvpolyPolyDef_276 (C : Complex 2 K F D base sum_eq_lem_2612) (core : Core C) {t : F} (h1 : (1 : F) ∈ base) (val_prod_le_lem_4 : t ∈ base)
    (hT : ∀ δ, t ∈ sum_eq_lem_2612 δ) (hD : D t ≠ 0) :
    ∃ x, (C.S x).polynomial_rings_lt_lem_158 t = 1 ∧ ∀ c : K, ¬ (C.S x).polynomial_rings_lt_lem_158 (t - ι c) < 1 := by
  by_contra hno
  push_neg at hno
  have sg : ∀ x, (∀ d, (C.S x).w d t ≤ 1) ∨ ∀ d, 1 < (C.S x).w d t := fun x =>
    core_arithmetic_eq_lem_140 (C.S x) fun ⟨a, b⟩ => by obtain ⟨c, hc⟩ := hno x a; exact b c hc
  have t0 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  obtain ⟨x, d, hx⟩ := core.full t val_prod_le_lem_4 1 h1 (by rwa [div_one])
  obtain ⟨x', d', hx'⟩ := core.full 1 h1 t val_prod_le_lem_4 (by
    intro h
    have := D.leibniz t (1 / t)
    rw [mul_one_div_cancel t0, D.map_one_eq_zero, h, smul_zero, zero_add, smul_eq_mul] at this
    exact hD (by simpa [t0] using this.symm))
  rw [map_one] at hx hx'
  have key : ∀ z, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x z →
      ∀ d, (C.S z).w d t ≤ 1 := by
    intro z hz
    induction hz with
    | refl => exact (sg x).resolve_right fun h => lt_asymm hx (h d)
    | @tail y z _ hyz ih =>
      obtain ⟨e1, e2, he⟩ := hyz
      obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
      have := (hl t (hT _)).2.2
      exact (sg z).resolve_right fun h => not_le.2 (h e2) (this.1 (ih e1))
  exact not_lt.2 (key x' (combinatorics_graph_exists_lem_290 C _ _) d') hx'

theorem combinatorics_graph_exists_lem_354 [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base sum_eq_lem_2612) (core : Core C)
    (hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) {t : F} (h1 : (1 : F) ∈ base) (val_prod_le_lem_4 : t ∈ base) (hT : ∀ δ, t ∈ sum_eq_lem_2612 δ)
    (hD : D t ≠ 0) : ∃ x, IsAbsMemPred56 C t x := by
  obtain ⟨x, a, b⟩ := mvpolyPolyDef_276 C core h1 val_prod_le_lem_4 hT hD
  exact ⟨x, witt_subspace_prop_lem_326 _ (hN x) a b⟩

end Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2938
