module
public import Proofs.NumberField.NumberFieldValuationDerivation2

@[expose] public section

namespace aux_sym_5167.AuxNs416.AuxNs1916
open Finset

variable {R Γ : Type} [CommRing R] [LinearOrderedCommGroupWithZero Γ] {v : Valuation R Γ} {r : ℕ}

theorem prod_lt_of_finset_lem_4 {ι : Type} (s : Finset ι) {a b : ι → R} {γ : ι → Γ} (ha : ∀ i, v (a i) ≤ γ i)
    (hab : ∀ i, v (b i - a i) < γ i) : v (∏ i ∈ s, b i - ∏ i ∈ s, a i) < ∏ i ∈ s, γ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hγ : ∀ i, 0 < γ i := fun i => zero_le.trans_lt (hab i)
    have hb : v (b j) ≤ γ j := by simpa using v.map_add_le (hab j).le (ha j)
    have hp : v (∏ i ∈ s, a i) ≤ ∏ i ∈ s, γ i := by
      rw [map_prod]; exact prod_le_prod' fun i _ => ha i
    rw [prod_insert hj, prod_insert hj, prod_insert hj, show b j * ∏ i ∈ s, b i - a j * ∏ i ∈ s, a i =
      b j * (∏ i ∈ s, b i - ∏ i ∈ s, a i) + (b j - a j) * ∏ i ∈ s, a i by ring]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul_left hb _).trans_lt (mul_lt_mul_of_pos_left ih (hγ j))
    · exact (mul_le_mul_right hp _).trans_lt (mul_lt_mul_of_pos_right (hab j) (zero_le.trans_lt ih))

theorem det_prod_lt_of_matrix_lem (aux_sym_6589 : ∀ a, v a ≤ 1) {A B : Matrix (Fin r) (Fin r) R} {γ : Fin r → Γ} (hA : ∀ m i, v (A m i) ≤ γ m)
    (hAB : ∀ m i, v (B m i - A m i) < γ m) : v (B.det - A.det) < ∏ m, γ m := by
  rw [← Matrix.det_transpose A, ← Matrix.det_transpose B, Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib]
  have key := fun σ : Equiv.Perm (Fin r) => prod_lt_of_finset_lem_4 univ (fun m => hA m (σ m)) fun m => hAB m (σ m)
  refine v.map_sum_lt (zero_le.trans_lt (key 1)).ne' fun σ _ => ?_
  rw [← mul_sub, map_mul]
  exact (mul_le_of_le_one_left' (aux_sym_6589 _)).trans_lt (key σ)

theorem aux_lem_3207 (aux_sym_6589 : ∀ a, v a ≤ 1) {S : Fin r → Set (Fin r → R)} {W : Matrix (Fin r) (Fin r) R}
    (hW : ∀ m, W m ∈ Submodule.span R (S m)) (h₀ : v W.det ≠ 0) :
    ∃ g : Matrix (Fin r) (Fin r) R, (∀ m, g m ∈ S m) ∧ v W.det ≤ v g.det := by
  choose n c g hg using fun m => Submodule.mem_span_set'.1 (hW m)
  by_contra! hlt
  have e : W.det = ∑ p : ∀ m, Fin (n m), (∏ m, c m (p m)) * Matrix.det (Matrix.of fun m => (g m (p m) : Fin r → R)) := by
    have f := (Matrix.detRowAlternating (n := Fin r) (R := R)).toMultilinearMap.map_sum fun m j => c m j • (g m j).1
    simp only [hg, MultilinearMap.map_smul_univ] at f
    exact f
  refine lt_irrefl (v W.det) (e ▸ v.map_sum_lt (e ▸ h₀) fun p _ => ?_)
  rw [map_mul, ← e]
  exact (mul_le_of_le_one_left' (aux_sym_6589 _)).trans_lt (hlt _ fun m => (g m (p m)).2)

theorem sum_prod_eq_of_derivation_lem_5 (d : Derivation ℤ R R) (z : Fin r → R) (A : Finset (Fin r)) :
    d (∏ i ∈ A, z i) = ∑ i ∈ A, (∏ a ∈ A.erase i, z a) * d (z i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert j A hj ih =>
    rw [prod_insert hj, sum_insert hj, erase_insert hj, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, add_comm,
      mul_sum]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [erase_insert_of_ne (by rintro rfl; exact hj hi), prod_insert fun h => hj (mem_of_mem_erase h), mul_assoc]

variable (z : Fin r → R)

def auxDef_10763 (m : ℕ) : Ideal R := Ideal.span {x | ∃ A : Finset (Fin r), m ≤ A.card ∧ x = ∏ i ∈ A, z i}

def prodDef (m : ℕ) : R := ∏ i ∈ univ.filter fun i : Fin r => i.val < m, z i

variable {z}

theorem aux_eq_lem_9567 (m : Fin r) : prodDef z (m + 1) = z m * prodDef z m := by
  rw [prodDef, prodDef, ← prod_insert (by simp)]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

theorem mem_of_derivation_lem_21 (d : Derivation ℤ R R) {m : ℕ} {a : R} (ha : a ∈ auxDef_10763 z (m + 1)) :
    d a ∈ auxDef_10763 z m := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    rw [sum_prod_eq_of_derivation_lem_5]
    refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨A.erase i, ?_, rfl⟩)
    rw [card_erase_of_mem hi]
    omega
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul c a ha ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _
      (Ideal.span_mono (by rintro _ ⟨A, hA, e⟩; exact ⟨A, by omega, e⟩) ha))

theorem aux_le_lem_1650 (aux_sym_6589 : ∀ a, v a ≤ 1) (anti : Antitone fun i => v (z i)) {m : ℕ} {a : R} (ha : a ∈ auxDef_10763 z m) :
    v a ≤ v (prodDef z m) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    induction m generalizing A with
    | zero => simpa [prodDef, -map_prod] using aux_sym_6589 _
    | succ m ih =>
      obtain ⟨i, hi, hm⟩ : ∃ i ∈ A, m ≤ i.val := by
        by_contra! hlt
        have := card_le_card_of_injOn (s := A) (t := range m) Fin.val (fun i hi => by simpa using hlt i hi)
          Fin.val_injective.injOn
        rw [card_range] at this
        omega
      rw [aux_eq_lem_9567 ⟨m, hm.trans_lt i.2⟩, ← mul_prod_erase _ _ hi, map_mul, map_mul]
      exact mul_le_mul' (anti hm) (ih _ (by rw [card_erase_of_mem hi]; omega))
  | zero => simp
  | add _ _ _ _ ha hb => exact v.map_add_le ha hb
  | smul c a _ ih => rw [smul_eq_mul, map_mul]; exact (mul_le_of_le_one_left' (aux_sym_6589 _)).trans ih

theorem prod_eq_of_derivation_finset_lem {D : Derivation ℤ R R} {i : Fin r} (hD : ∀ a, D (z a) = if a = i then 1 else 0)
    (A : Finset (Fin r)) : z i * D (∏ a ∈ A, z a) = if i ∈ A then ∏ a ∈ A, z a else 0 := by
  rw [sum_prod_eq_of_derivation_lem_5]
  simp only [hD, mul_ite, mul_one, mul_zero, sum_ite_eq']
  split_ifs with hi
  · exact mul_prod_erase _ _ hi
  · rfl

variable (δ : Fin r → Derivation ℤ R R) (h : R)

def aux_sym_4798 (e : ℕ) : Set R := {g | ∃ L : List (Fin r), L.length ≤ e ∧ g = listDef_78 δ L h}

variable {δ h}

theorem aux_sym_1985 (hh : Associated h (∏ i, z i)) (L : List (Fin r)) {m : ℕ} (hm : m + L.length ≤ r) :
    listDef_78 δ L h ∈ auxDef_10763 z m := by
  induction L generalizing m with
  | nil =>
    obtain ⟨u, rfl⟩ := hh.symm
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨univ, by simpa using hm, rfl⟩)
  | cons l L ih => exact mem_of_derivation_lem_21 (δ l) (ih (by rw [List.length_cons] at hm; omega))

theorem aux_mem_lem_2719 (l : Fin r) {e : ℕ} {a : R} (ha : a ∈ Ideal.span (aux_sym_4798 δ h e)) :
    δ l a ∈ Ideal.span (aux_sym_4798 δ h (e + 1)) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    exact Ideal.subset_span ⟨l :: L, by simpa using hL, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul c a ha ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _
      (Ideal.span_mono (by rintro _ ⟨L, hL, e⟩; exact ⟨L, by omega, e⟩) ha))

theorem list_prod_ne_zero_lem (aux_sym_6589 : ∀ a, v a ≤ 1) (hz : ∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) (anti : Antitone fun i => v (z i))
    (hM : IsUnit (aux_sym_211 δ z)) (hh : Associated h (∏ i, z i)) : ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (aux_sym_211 δ fun m => listDef_78 δ (L m) h) ≠ 0 ∧
      ∏ m, v (listDef_78 δ (L m) h) ≤ v h * v (aux_sym_211 δ fun m => listDef_78 δ (L m) h) := by
  obtain ⟨N, hN⟩ : ∃ N, (Matrix.of fun i l => δ l (z i)) * N = 1 := ⟨_, Matrix.mul_nonsing_inv _ hM⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin r → Derivation ℤ R R, ∀ i a, D i a = ∑ l, δ l a * N l i :=
    ⟨fun i => ∑ l, N l i • δ l, fun i a => by
      simpa [mul_comm] using congrFun (map_sum Derivation.coeFnAddMonoidHom (fun l => N l i • δ l) univ) a⟩
  have dual : ∀ i a, D i (z a) = if a = i then 1 else 0 := fun i a => by
    rw [hD]; exact (congrFun₂ hN a i).trans Matrix.one_apply
  have pos : ∀ m, 0 < v (prodDef z m) := fun m => by
    rw [prodDef, map_prod]; exact zero_lt_iff.2 (prod_ne_zero_iff.2 fun i _ => (hz i).1)
  have gen : ∀ e m, m + e = r → prodDef z m ∈ Ideal.span (aux_sym_4798 δ h e) := fun e => by
    induction e with
    | zero =>
      rintro m rfl
      obtain ⟨u, hu⟩ := hh
      rw [prodDef, filter_true_of_mem fun i _ => i.2, ← hu]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨[], le_rfl, rfl⟩)
    | succ e ih =>
      intro m hm
      have hm' : m < r := by omega
      have : D ⟨m, hm'⟩ (prodDef z (m + 1)) = prodDef z m := by
        rw [aux_eq_lem_9567 ⟨m, hm'⟩, Derivation.leibniz, dual, smul_eq_mul, prodDef, prod_eq_of_derivation_finset_lem (dual _)]
        simp
      rw [← this, hD]
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (aux_mem_lem_2719 l (ih _ (by omega)))
  have aux_sym_6674 : ∀ e m, m + e = r → ∀ a ∈ Ideal.span (aux_sym_4798 δ h e),
      ∃ w ∈ Submodule.span R ((fun g i => z i * D i g) '' aux_sym_4798 δ h e), ∀ i, v (w i - z i * D i a) < v (prodDef z m) := by
    intro e m hm a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, fun i => by simpa using pos m⟩
    | zero => exact ⟨0, zero_mem _, fun i => by simpa using pos m⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨w, hw, ha⟩, w', hw', hb⟩ := And.intro ha hb
      refine ⟨w + w', add_mem hw hw', fun i => ?_⟩
      rw [show (w + w') i - z i * D i (a + b) = (w i - z i * D i a) + (w' i - z i * D i b) by simp; ring]
      exact v.map_add_lt (ha i) (hb i)
    | smul c a ha ih =>
      obtain ⟨w, hw, ih⟩ := ih
      have small : v a ≤ v (prodDef z m) := aux_le_lem_1650 aux_sym_6589 anti
        (Ideal.span_le.2 (by rintro _ ⟨L, hL, rfl⟩; exact aux_sym_1985 hh L (by omega)) ha)
      refine ⟨c • w, Submodule.smul_mem _ _ hw, fun i => ?_⟩
      rw [show (c • w) i - z i * D i (c • a) = c * (w i - z i * D i a) + -D i c * (a * z i) by simp; ring]
      refine v.map_add_lt ?_ ?_ <;> rw [map_mul] <;> refine (mul_le_of_le_one_left' (aux_sym_6589 _)).trans_lt ?_
      · exact ih i
      · rw [map_mul]
        exact (mul_le_mul_left small _).trans_lt (mul_lt_of_lt_one_right (pos m) (hz i).2)
  choose W hW close using fun m : Fin r => aux_sym_6674 (r - (m + 1)) (m + 1) (by omega) _ (gen _ (m + 1) (by omega))
  let T : Matrix (Fin r) (Fin r) R := Matrix.of fun m i => z i * D i (prodDef z (m + 1))
  have hT : ∀ m i, T m i = if i ≤ m then prodDef z (m + 1) else 0 := fun m i => by
    simp [T, prodDef, prod_eq_of_derivation_finset_lem (dual i), Nat.lt_succ_iff]
  have h_step_49241 : v T.det = ∏ m : Fin r, v (prodDef z (m + 1)) := by
    rw [Matrix.det_of_lowerTriangular T fun m i hi => by rw [hT, if_neg (by simpa using hi)], map_prod]
    simp [hT]
  have aux_sym_11030 : v (Matrix.of W).det = ∏ m : Fin r, v (prodDef z (m + 1)) := by
    rw [← h_step_49241]
    refine v.map_eq_of_sub_lt (h_step_49241 ▸ det_prod_lt_of_matrix_lem aux_sym_6589 (fun m i => ?_) close)
    rw [hT]
    split_ifs <;> simp
  have ne : v (Matrix.of W).det ≠ 0 := aux_sym_11030 ▸ prod_ne_zero_iff.2 fun m _ => (pos _).ne'
  obtain ⟨g, hg, le⟩ := aux_lem_3207 aux_sym_6589 (W := Matrix.of W) hW ne
  choose a ha hg using hg
  choose L hL ha using ha
  have e : g = (Matrix.of fun m l => δ l (listDef_78 δ (L m) h)) * N * Matrix.diagonal z := by
    ext m i
    rw [Matrix.mul_diagonal, Matrix.mul_apply, ← hg m, ha m, mul_comm]
    simp only [hD, Matrix.of_apply]
  have top : v g.det ≤ v h * v (aux_sym_211 δ fun m => listDef_78 δ (L m) h) := by
    obtain ⟨u, hu⟩ := hh
    rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← hu, map_mul, map_mul, map_mul, mul_comm]
    exact mul_le_mul' (mul_le_of_le_one_right' (aux_sym_6589 _)) (mul_le_of_le_one_right' (aux_sym_6589 _))
  refine ⟨L, fun m => by have := hL m; omega, fun h₀ => ne (le_zero_iff.1 (by simpa [h₀] using le.trans top)), ?_⟩
  refine le_trans ?_ (le.trans top)
  rw [aux_sym_11030]
  exact prod_le_prod' fun m _ => aux_le_lem_1650 aux_sym_6589 anti (aux_sym_1985 hh _ (by have := hL m; omega))

end aux_sym_5167.AuxNs416.AuxNs1916

namespace aux_sym_5167.AuxNs416

theorem aux_lem_2458 : AuxNs1916 := by
  intro R Γ _ _ v r δ z h aux_sym_6589 hz hM hh
  let σ := Tuple.sort fun i => OrderDual.toDual (v (z i))
  refine AuxNs1916.list_prod_ne_zero_lem (z := z ∘ σ) aux_sym_6589 (fun i => hz _)
    (fun i j hij => Tuple.monotone_sort (fun i => OrderDual.toDual (v (z i))) hij) ?_ ?_
  · rw [aux_sym_211, show (Matrix.of fun i j => δ j ((z ∘ σ) i)) = (Matrix.of fun i j => δ j (z i)).submatrix σ id from rfl,
      Matrix.det_permute]
    exact ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom R)).mul hM
  · rwa [show ∏ i, (z ∘ σ) i = ∏ i, z i from Equiv.prod_comp σ z]

end aux_sym_5167.AuxNs416
