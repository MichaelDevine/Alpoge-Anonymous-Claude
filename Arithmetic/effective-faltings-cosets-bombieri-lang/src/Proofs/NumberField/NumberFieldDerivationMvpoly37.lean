module
public import Proofs.NumberField.NumberFieldPlaceMvpoly45
public import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

abbrev aux_sym_4135 (ι : Type) (T : Finset ι) (r : ℕ) : Type :=
  {i : ι // i ∉ T} ⊕ (Fin (r + 1) × Fin (r + 1) × Bool)

def finsetDef_23 (T : Finset ι) (r : ℕ) (i : ι) : T ⊕ aux_sym_4135 ι T r :=
  if h : i ∈ T then .inl ⟨i, h⟩ else .inr (.inl ⟨i, h⟩)

def finsetDef_149 (T : Finset ι) {r : ℕ} (b l : Fin (r + 1)) (β : Bool) : T ⊕ aux_sym_4135 ι T r :=
  .inr (.inr (b, l, β))

open Classical in
def aux_sym_6379 (T : Finset ι) (aux_sym_6104 : ι → MvPolynomial ι ℤ) {r : ℕ} (aux_sym_10735 : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) : aux_sym_4135 ι T r → MvPolynomial (T ⊕ aux_sym_4135 ι T r) ℤ
  | .inl i => rename (finsetDef_23 T r) (aux_sym_6104 i)
  | .inr (b, l, false) => if z b = 0 then X (finsetDef_149 T b l false) else
      X (finsetDef_23 T r (aux_sym_10735 b)) * X (finsetDef_149 T b l false) - X (finsetDef_23 T r (aux_sym_10735 l))
  | .inr (b, l, true) => X (finsetDef_149 T b l true) - 1 - X (finsetDef_149 T b l false)

def finsetDef_188 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) : T ⊕ aux_sym_4135 ι T r → F
  | .inl t => x t
  | .inr (.inl i) => x i
  | .inr (.inr (b, l, false)) => z l / z b
  | .inr (.inr (b, l, true)) => 1 + z l / z b

def finsetDef_362 (T : Finset ι) {r : ℕ} (v : T → ι → F) (aux_sym_10735 : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (s : T) : T ⊕ aux_sym_4135 ι T r → F
  | .inl t => if s = t then 1 else 0
  | .inr (.inl i) => v s i
  | .inr (.inr (b, l, _)) => (v s (aux_sym_10735 l) - z l / z b * v s (aux_sym_10735 b)) / z b

omit [Fintype ι] in
private theorem eq_of_finset_lem_171 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F)
    (i : ι) : finsetDef_188 T x z (finsetDef_23 T r i) = x i := by
  unfold finsetDef_23; split_ifs <;> rfl

omit [Fintype ι] in
private theorem eq_of_finset_lem_83 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) :
    finsetDef_188 T x z ∘ finsetDef_23 T r = x :=
  funext (eq_of_finset_lem_171 T x z)

omit [Fintype ι] in
private theorem injective_of_finset_lem_8 (T : Finset ι) (r : ℕ) : Function.Injective (finsetDef_23 T r) := by
  intro i j h
  unfold finsetDef_23 at h
  split_ifs at h <;> simp_all

omit [Fintype ι] in
private theorem ne_of_finset_lem_5 (T : Finset ι) (r : ℕ) (i : ι)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) : finsetDef_23 T r i ≠ .inr (.inr k) := by
  unfold finsetDef_23; split_ifs <;> simp

omit [Fintype ι] in
private theorem eq_of_finset_lem_438 (T : Finset ι) (r : ℕ) (t : T) : finsetDef_23 T r (t : ι) = .inl t := by
  simp [finsetDef_23, t.2]

omit [Fintype ι] in
private theorem eq_of_finset_lem_18 (T : Finset ι) (r : ℕ) (i : {i : ι // i ∉ T}) :
    finsetDef_23 T r (i : ι) = .inr (.inl i) := by
  simp [finsetDef_23, i.2]

omit [Fintype ι] in
private theorem eq_of_finset_lem_232 (T : Finset ι) {r : ℕ} (v : T → ι → F) (aux_sym_10735 : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0) (s : T) (i : ι) :
    finsetDef_362 T v aux_sym_10735 z s (finsetDef_23 T r i) = v s i := by
  unfold finsetDef_23
  split_ifs with h
  · exact (hv1 s ⟨i, h⟩).symm
  · rfl

private theorem mvpoly_eq_zero_lem_64 {σ τ : Type} (f : σ → τ) (k : τ) (hk : ∀ i, f i ≠ k)
    (p : MvPolynomial σ ℤ) : pderiv k (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a h => simp [Derivation.leibniz, h, hk a]

private theorem mvpoly_aeval_eq_lem_77 {σ : Type} [DecidableEq σ] (y : σ → F) (j k : σ) :
    aeval y (pderiv j (X k : MvPolynomial σ ℤ)) = if k = j then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp

omit [Fintype ι] in
private theorem mvpoly_aeval_of_finset_lem_3 (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (t : T) :
    aeval (finsetDef_188 T x z) (pderiv (.inl t) (rename (finsetDef_23 T r) P)) =
      aeval x (pderiv (t : ι) P) := by
  rw [← eq_of_finset_lem_438 T r t, pderiv_rename (injective_of_finset_lem_8 T r), aeval_rename, eq_of_finset_lem_83]

omit [Fintype ι] in
private theorem mvpoly_aeval_of_finset_lem_2 (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (k : {i : ι // i ∉ T}) :
    aeval (finsetDef_188 T x z) (pderiv (.inr (.inl k)) (rename (finsetDef_23 T r) P)) =
      aeval x (pderiv (k : ι) P) := by
  rw [← eq_of_finset_lem_18 T r k, pderiv_rename (injective_of_finset_lem_8 T r), aeval_rename,
    eq_of_finset_lem_83]

omit [Fintype ι] in
private theorem mvpoly_eq_zero_of_finset_lem_4 (T : Finset ι) {r : ℕ} (P : MvPolynomial ι ℤ)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) :
    pderiv (.inr (.inr k)) (rename (finsetDef_23 T r) P) = 0 :=
  mvpoly_eq_zero_lem_64 _ _ (fun i => ne_of_finset_lem_5 T r i k) P

theorem of_mvpoly_finset_lem_10 (T : Finset ι) (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : mvpolyFinsetAevalDef_14 T aux_sym_6104 x) {r : ℕ} (aux_sym_10735 : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (hxc : ∀ l, x (aux_sym_10735 l) = z l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (aux_sym_6589 : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (aux_sym_6104 i)) = 0) :
    aux_sym_5167.V.aux_sym_7037.AuxNs332 (aux_sym_6379 T aux_sym_6104 aux_sym_10735 z) (finsetDef_188 T x z) (finsetDef_362 T v aux_sym_10735 z) := by
  have hcomp := eq_of_finset_lem_83 T (r := r) x z
  refine ⟨?_, ?_, fun s t => rfl, ?_⟩
  · rintro (i | ⟨b, l, _ | _⟩)
    · simp [aux_sym_6379, aeval_rename, hcomp, hx.1 i i.2]
    · by_cases hb : z b = 0
      · simp [aux_sym_6379, hb, finsetDef_149, finsetDef_188]
      · simp only [aux_sym_6379, hb, ↓reduceIte, map_sub, map_mul, aeval_X, eq_of_finset_lem_171, hxc,
          finsetDef_149]
        change z b * (z l / z b) - z l = 0
        rw [mul_div_cancel₀ _ hb, sub_self]
    · simp [aux_sym_6379, finsetDef_149, finsetDef_188]
  · intro aux_sym_6395
    obtain ⟨u, hu, h_step_19339⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr aux_sym_6395
    apply hu
    have aux_sym_10077 : ∀ j,
        ∑ k, aeval (finsetDef_188 T x z) (pderiv (.inr k) (aux_sym_6379 T aux_sym_6104 aux_sym_10735 z j)) * u k = 0 :=
      fun j => by simpa [Matrix.mulVec, dotProduct] using congrFun h_step_19339 j
    have aux_sym_6193 : ∀ i, u (.inl i) = 0 := by
      have hw := hx.2 (fun l => if h : l ∈ T then 0 else u (.inl ⟨l, h⟩))
        (fun l hl => by simp [hl])
        (fun i hi => by
          have h := aux_sym_10077 (.inl ⟨i, hi⟩)
          rw [Fintype.sum_sum_type] at h
          simp only [aux_sym_6379, mvpoly_aeval_of_finset_lem_2, mvpoly_eq_zero_of_finset_lem_4, map_zero, zero_mul,
            Finset.sum_const_zero, add_zero] at h
          rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
            Finset.sum_eq_zero (fun k _ => by simp [k.2]), zero_add, ← h]
          exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => by simp [k.2, mul_comm])
      intro i
      simpa [i.2] using congrFun hw i
    have hquot : ∀ b l, u (.inr (b, l, false)) = 0 := by
      intro b l
      have h := aux_sym_10077 (.inr (b, l, false))
      rw [Fintype.sum_sum_type] at h
      by_cases hb : z b = 0
      · simpa [aux_sym_6379, hb, finsetDef_149, -pderiv_X, mvpoly_aeval_eq_lem_77, aux_sym_6193] using h
      · simpa [aux_sym_6379, hb, finsetDef_149, -pderiv_X, mvpoly_aeval_eq_lem_77, Derivation.leibniz, aux_sym_6193,
          ne_of_finset_lem_5, eq_of_finset_lem_171, hxc] using h
    have hshift : ∀ b l, u (.inr (b, l, true)) = 0 := by
      intro b l
      have h := aux_sym_10077 (.inr (b, l, true))
      rw [Fintype.sum_sum_type] at h
      simpa [aux_sym_6379, finsetDef_149, -pderiv_X, mvpoly_aeval_eq_lem_77, aux_sym_6193, hquot, Finset.sum_sub_distrib,
        sub_mul] using h
    funext j
    rcases j with i | ⟨b, l, _ | _⟩
    · exact aux_sym_6193 i
    · exact hquot b l
    · exact hshift b l
  · intro s j
    rcases j with i | ⟨b, l, _ | _⟩
    · simp only [aux_sym_6379]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [mvpoly_aeval_of_finset_lem_3, mvpoly_aeval_of_finset_lem_2, mvpoly_eq_zero_of_finset_lem_4, map_zero,
        mul_zero, Finset.sum_const_zero, add_zero]
      have h := aux_sym_6589 s i i.2
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h
      rw [← h]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun t _ => ?_
        rw [hv1]
        rfl
      · exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => rfl
    · by_cases hb : z b = 0
      · simp [aux_sym_6379, hb, finsetDef_149, -pderiv_X, mvpoly_aeval_eq_lem_77, finsetDef_362]
      · simp only [aux_sym_6379, hb, ↓reduceIte, finsetDef_149, map_sub, Derivation.leibniz, smul_eq_mul,
          map_add, map_mul, aeval_X, eq_of_finset_lem_171, hxc, mvpoly_aeval_eq_lem_77, mul_ite, mul_one,
          mul_zero, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, eq_of_finset_lem_232 T v aux_sym_10735 z hv1]
        change (v s (aux_sym_10735 l) - z l / z b * v s (aux_sym_10735 b)) / z b * z b + v s (aux_sym_10735 b) * (z l / z b) -
          v s (aux_sym_10735 l) = 0
        field_simp
        ring
    · simp [aux_sym_6379, finsetDef_149, -pderiv_X, mvpoly_aeval_eq_lem_77, finsetDef_362, mul_sub,
        Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem of_mvpoly_finset_lem_21 (T : Finset ι) (aux_sym_6104 : ι → MvPolynomial ι ℤ) {m : ℕ}
    (hm : ∀ i ∉ T, aux_sym_388 m (aux_sym_6104 i)) {r : ℕ} (aux_sym_10735 : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (j : aux_sym_4135 ι T r) : aux_sym_388 (m + 3) (aux_sym_6379 T aux_sym_6104 aux_sym_10735 z j) := by
  rcases j with i | ⟨b, l, _ | _⟩
  · exact ((hm i i.2).rename _).mono (by omega)
  · by_cases hb : z b = 0
    · simp only [aux_sym_6379, hb, ↓reduceIte]
      exact (mvpoly_lem_226 _).mono (by omega)
    · simp only [aux_sym_6379, hb, ↓reduceIte]
      exact (((mvpoly_lem_226 _).mul (mvpoly_lem_226 _)).aux_sym_60 ((mvpoly_lem_226 _).mono (by norm_num))).mono
        (by omega)
  · exact (((mvpoly_lem_226 _).aux_sym_60 (aux_sym_413 1)).aux_sym_60 ((mvpoly_lem_226 _).mono (by norm_num))).mono
      (by omega)

theorem card_eq_lem_34 (T : Finset ι) (r : ℕ) :
    Fintype.card (T ⊕ aux_sym_4135 ι T r) = Fintype.card ι + 2 * (r + 1) ^ 2 := by
  have hT := Finset.card_le_univ T
  have hr : (r + 1) * ((r + 1) * 2) = 2 * (r + 1) ^ 2 := by ring
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_subtype_compl]
  omega

end AuxNs3019.AuxNs4389.AuxNs5524
