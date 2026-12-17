import Proofs.Valuation.ValuationDerivationLocalRingIff

noncomputable section
namespace aux_sym_5167.AuxNs1900.aux_sym_7915
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem mem_of_valuation_lem {t : F} {w v : Valuation F Γ} (hw : w ∈ AuxNs417 K t) (h : v.IsEquiv w) : v ∈ AuxNs417 K t := by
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

variable {D : Derivation K F F} {base : Set F} {aux_sym_10853 : (F → F) → Set F}

def complexDef_615 (C : Complex 2 K F D base aux_sym_10853) (t : F) (x : C.V) : Prop := (C.S x).aux_sym_6643 ∈ AuxNs417 K t

inductive AuxNs57 (C : Complex 2 K F D base aux_sym_10853) (t : F) : (Σ x, (C.S x).Dir) → (Σ x, (C.S x).Dir) → Prop
  | edge {e e'} : C.Edge e e' → AuxNs57 C t e e'
  | aux_sym_7863 {z : C.V} (d d' : (C.S z).Dir) : ¬ complexDef_615 C t z → AuxNs57 C t ⟨z, d⟩ ⟨z, d'⟩

variable (C : Complex 2 K F D base aux_sym_10853) (t : F)

def aux_sym_10509 (e e' : Σ x : {x // complexDef_615 C t x}, (C.S x.1).Dir) : Prop :=
  Relation.TransGen (AuxNs57 C t) ⟨e.1.1, e.2⟩ ⟨e'.1.1, e'.2⟩

theorem aux_exists_lem_204 {x y : C.V} (h : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y) :
    Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨d, d', e⟩ := hab
    exact (Relation.ReflTransGen.single ⟨d', d, C.symm _ _ e⟩).trans ih

theorem aux_sym_6605 (x y : C.V) : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y :=
  (aux_exists_lem_204 C (C.conn x)).trans (C.conn y)

theorem aux_sym_427 (x0 : {x // complexDef_615 C t x}) (z : C.V)
    (hz : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x0.1 z) :
    (∃ h : complexDef_615 C t z, Relation.ReflTransGen (fun y z => ∃ d d', aux_sym_10509 C t ⟨y, d⟩ ⟨z, d'⟩) x0 ⟨z, h⟩) ∨
    (¬ complexDef_615 C t z ∧ ∃ v : {x // complexDef_615 C t x}, Relation.ReflTransGen (fun y z => ∃ d d', aux_sym_10509 C t ⟨y, d⟩ ⟨z, d'⟩) x0 v ∧
      ∃ aux_sym_3308, ∀ d, Relation.TransGen (AuxNs57 C t) ⟨v.1, aux_sym_3308⟩ ⟨z, d⟩) := by
  induction hz with
  | refl => exact Or.inl ⟨x0.2, Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨e1, e2, he⟩ := hyz
    rcases ih with ⟨hy, r⟩ | ⟨hy, v, r, aux_sym_3308, p⟩
    · by_cases hz : complexDef_615 C t z
      · exact Or.inl ⟨hz, r.tail ⟨e1, e2, Relation.TransGen.single (AuxNs57.edge he)⟩⟩
      · exact Or.inr ⟨hz, ⟨y, hy⟩, r, e1, fun d =>
          (Relation.TransGen.single (AuxNs57.edge he)).tail (AuxNs57.aux_sym_7863 e2 d hz)⟩
    · by_cases hz : complexDef_615 C t z
      · exact Or.inl ⟨hz, r.tail ⟨aux_sym_3308, e2, (p e1).tail (AuxNs57.edge he)⟩⟩
      · exact Or.inr ⟨hz, v, r, aux_sym_3308, fun d => ((p e1).tail (AuxNs57.edge he)).tail (AuxNs57.aux_sym_7863 e2 d hz)⟩

variable {C t}
def aux_sym_288 (hc : ∀ x, aux_sym_6426.auxDef_7427 (C.S x) ∅) (hcov : ∀ w ∈ AuxNs417 K t, ∃ x, (C.S x).aux_sym_6643.IsEquiv w)
    (x0 : {x // complexDef_615 C t x}) : Frame D t where
  V := {x // complexDef_615 C t x}
  finite := by haveI := C.finite; infer_instance
  root := x0
  S x := C.S x.1
  aux_sym_3533 x := x.2
  aux_sym_1139 w hw := by
    obtain ⟨x, hx⟩ := hcov w hw
    exact ⟨⟨x, mem_of_valuation_lem hw hx⟩, hx⟩
  fld_2792 x := hc x.1
  Adj := aux_sym_10509 C t
  conn x := by
    rcases aux_sym_427 C t x0 x.1 (aux_sym_6605 C _ _) with ⟨h, r⟩ | ⟨h, -⟩
    · exact r
    · exact absurd x.2 h

section aux_sym_3533
variable [IsUltrametricDist K] [IsAlgClosed K]

theorem aux_sym_8261 (x : K) : NormedField.toAbsoluteValue K x = ‖x‖ := rfl

theorem aux_eq_lem_12581 (r : K) :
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
      | 0 => rw [c0, aux_sym_8261, norm_neg, pow_zero, mul_one]; exact le_max_right _ _
      | 1 => rw [c1, aux_sym_8261, norm_one, one_pow, mul_one]; exact le_max_left _ _
      | i + 2 => rw [c2 i, aux_sym_8261, norm_zero, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_left _ _)
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 1)
    rwa [c1, aux_sym_8261, norm_one, one_pow, mul_one] at this
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 0)
    rwa [c0, aux_sym_8261, norm_neg, pow_zero, mul_one] at this

theorem norm_eq_of_valuation_lem (w : Valuation F Γ) (hN : norm_aux K w) {t : F} (h1 : w t = 1) (hs : ∀ c : K, ¬ w (t - ι c) < 1)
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

theorem poly_norm_eq_of_valuation_lem_2 (w : Valuation F Γ) (hN : norm_aux K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) (P : Polynomial K) :
    ∃ m : K, ‖m‖ = P.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧ w (Polynomial.aeval t P) = w (ι m) := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm : ∀ P Q : Polynomial K, (P * Q).gaussNorm (NormedField.toAbsoluteValue K) 1 =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 * Q.gaussNorm (NormedField.toAbsoluteValue K) 1 :=
    fun P Q => Polynomial.gaussNorm_mul (c := 1) (hna := hna) (hc := one_pos) (p := P) (q := Q)
  have aux_sym_8200 : ∀ s : Multiset K, ∃ m : K,
      ‖m‖ = (s.map fun a => Polynomial.X - Polynomial.C a).prod.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧
      w (Polynomial.aeval t (s.map fun a => Polynomial.X - Polynomial.C a).prod) = w (ι m) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [Multiset.map_zero, Multiset.prod_zero, ← map_one Polynomial.C, Polynomial.gaussNorm_C, aux_sym_8261]
    | cons r s ih =>
      obtain ⟨m, hm1, aux_sym_3668⟩ := ih
      obtain ⟨m', h_step_16459, h_step_41796⟩ := norm_eq_of_valuation_lem w hN h1 hs r
      refine ⟨m' * m, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hm, aux_eq_lem_12581, norm_mul, h_step_16459, hm1]
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [aux_sym_3668, h_step_41796]
  obtain ⟨m, h_step_48525, h2'⟩ := aux_sym_8200 P.roots
  have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨P.leadingCoeff * m, ?_, ?_⟩
  · conv_rhs => rw [← e]
    rw [hm, Polynomial.gaussNorm_C, aux_sym_8261, norm_mul, h_step_48525]
  · conv_lhs => rw [← e]
    simp only [map_mul, Polynomial.aeval_C]
    rw [h2']

theorem aux_lem_11373 (w : Valuation F Γ) (hN : norm_aux K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) : w ∈ AuxNs417 K t := by
  refine ⟨hN, fun P => ?_⟩
  obtain ⟨m, hm, e⟩ := poly_norm_eq_of_valuation_lem_2 w hN h1 hs P
  rw [e]
  refine le_antisymm ?_ (Finset.sup_le fun n _ => (hN _ _).2 ?_)
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P)
    rw [aux_sym_8261, one_pow, mul_one] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, norm_zero] at hi
      rw [hi, norm_eq_zero] at hm
      simp [hm]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun n => w (ι (P.coeff n)))
        (Polynomial.mem_support_iff.2 h0))
      exact le_antisymm ((hN _ _).2 (by rw [hm, hi])) ((hN _ _).2 (by rw [hm, hi]))
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P) (hc := zero_le_one) (i := n)
    rw [aux_sym_8261, one_pow, mul_one] at this
    rw [hm]; exact this
end aux_sym_3533

theorem aux_le_lem_10680 {S : aux_sym_348 2 K F D} (d : S.Dir) {g : F} (h : S.aux_sym_6643 g ≤ 1) (ho : aux_sym_9748 (S.w d g) = 0) :
    S.w d g ≤ 1 := by
  by_cases aux_sym_6713 : g = 0
  · simp [aux_sym_6713]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_6713
  have hx0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_6713
  rw [aux_sym_2097 hx0 one_ne_zero] at h
  rw [aux_sym_2097 hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.aux_sym_4058 g] at h'⟩

theorem aux_sym_194 (S : aux_sym_348 2 K F D) {t : F} (aux_sym_2720 : ¬ (S.aux_sym_6643 t = 1 ∧ ∀ c : K, ¬ S.aux_sym_6643 (t - ι c) < 1)) :
    (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.aux_sym_6643 t) 1 with h | h | h
  · exact Or.inl fun d => (aux_lt_lem_684 (S := S) d h).le
  · push_neg at aux_sym_2720
    obtain ⟨c, hc⟩ := aux_sym_2720 h
    left; intro d
    have hc1 : S.aux_sym_6643 (ι c) ≤ 1 := by
      have := S.aux_sym_6643.map_sub t (t - ι c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - ι c) (ι c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (aux_lt_lem_684 (S := S) d hc).le (aux_le_lem_10680 d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using aux_lt_lem_290 (S := S) d (show S.aux_sym_6643 1 < S.aux_sym_6643 t by simpa using h)

theorem aux_sym_2069 (C : Complex 2 K F D base aux_sym_10853) (core : Core C) {t : F} (h1 : (1 : F) ∈ base) (aux_sym_8993 : t ∈ base)
    (hT : ∀ δ, t ∈ aux_sym_10853 δ) (hD : D t ≠ 0) :
    ∃ x, (C.S x).aux_sym_6643 t = 1 ∧ ∀ c : K, ¬ (C.S x).aux_sym_6643 (t - ι c) < 1 := by
  by_contra hno
  push_neg at hno
  have sg : ∀ x, (∀ d, (C.S x).w d t ≤ 1) ∨ ∀ d, 1 < (C.S x).w d t := fun x =>
    aux_sym_194 (C.S x) fun ⟨a, b⟩ => by obtain ⟨c, hc⟩ := hno x a; exact b c hc
  have t0 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  obtain ⟨x, d, hx⟩ := core.full t aux_sym_8993 1 h1 (by rwa [div_one])
  obtain ⟨x', d', hx'⟩ := core.full 1 h1 t aux_sym_8993 (by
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
  exact not_lt.2 (key x' (aux_sym_6605 C _ _) d') hx'

theorem exists_of_complex_lem_34 [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base aux_sym_10853) (core : Core C)
    (hN : ∀ x, norm_aux K (C.S x).aux_sym_6643) {t : F} (h1 : (1 : F) ∈ base) (aux_sym_8993 : t ∈ base) (hT : ∀ δ, t ∈ aux_sym_10853 δ)
    (hD : D t ≠ 0) : ∃ x, complexDef_615 C t x := by
  obtain ⟨x, a, b⟩ := aux_sym_2069 C core h1 aux_sym_8993 hT hD
  exact ⟨x, aux_lem_11373 _ (hN x) a b⟩

end aux_sym_5167.AuxNs1900.aux_sym_7915
