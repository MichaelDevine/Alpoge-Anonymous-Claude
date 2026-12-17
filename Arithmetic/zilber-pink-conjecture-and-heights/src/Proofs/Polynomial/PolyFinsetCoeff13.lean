module

public import Proofs.Polynomial.PolyFilterLog5

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

set_option linter.unusedSectionVars false

def polySumProdDef (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    Polynomial ℚ :=
  ∑ z : ∀ v, Y v, (∏ v, (A v (x v) (z v)).map (Int.castRingHom ℚ)) * Polynomial.C (T z)

theorem poly_coeff_iff_lem_3 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} : AuxNs6087 A e S T ↔
      ∀ x, ∃ q : Polynomial ℚ, polySumProdDef A T x = Polynomial.X ^ e * q ∧ q.coeff 0 = S x := by
  change (∀ x, ∀ i ≤ e, (polySumProdDef A T x).coeff i = if i = e then S x else 0) ↔ _
  refine forall_congr' fun x => ⟨fun h => ?_, fun ⟨q, hq, h0⟩ i hi => ?_⟩
  · obtain ⟨q, hq⟩ := Polynomial.X_pow_dvd_iff.2 fun d (hd : d < e) => by
      simpa [hd.ne] using h d hd.le
    exact ⟨q, hq, by simpa [hq, Polynomial.coeff_X_pow_mul'] using h e le_rfl⟩
  rw [hq, Polynomial.coeff_X_pow_mul']
  rcases hi.lt_or_eq with hi | rfl
  · simp [hi.ne, not_le.2 hi]
  · simp [h0]

theorem AuxNs6087.of_poly_lem_90 {A : ∀ v, X v → Y v → Polynomial ℤ}
    {B : ∀ v, X v → Z v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (h : AuxNs6087 A e S T) (hB : ∀ x, polySumProdDef B U x = polySumProdDef A T x) :
    AuxNs6087 B e S U :=
  fun x i hi => (congrArg (Polynomial.coeff · i) (hB x)).trans (h x i hi)

theorem AuxNs6087.aux_sym_356 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : AuxNs6087 A e S T) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  exact h0 (funext fun x => by simpa using (h x e le_rfl).symm)

theorem prod_of_poly_lem (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (n : ℕ)
    (x : ∀ v, Fin n → X v) :
    polySumProdDef (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (aux_sym_9569 n T) x =
      ∏ i, polySumProdDef A T fun v => x v i := by
  simp only [polySumProdDef]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun (v : V) (_ : Fin n) => Y v) _ _ fun z => ?_
  simp only [Polynomial.map_prod, aux_sym_9569, map_prod, prod_mul_distrib]
  rw [prod_comm]
  rfl

theorem AuxNs6087.aux_sym_9569 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : AuxNs6087 A e S T) (n : ℕ) :
    AuxNs6087 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (e * n)
      (aux_sym_9569 n S) (aux_sym_9569 n T) := by
  choose q hq h0 using poly_coeff_iff_lem_3.1 h
  refine poly_coeff_iff_lem_3.2 fun x => ⟨∏ i, q fun v => x v i, ?_, ?_⟩
  · simp only [prod_of_poly_lem, hq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      pow_mul]
  · simp [Polynomial.coeff_zero_prod, h0, aux_sym_4249.aux_sym_9569]

def AuxNs5760 (S : (∀ v, X v) → ℚ) (ws : (∀ v, X v) → ℝ) (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) :
    Prop :=
  ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), AuxNs6087 A e S T ∧
    ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z

namespace AuxNs5760
variable {S : (∀ v, X v) → ℚ} {ws : (∀ v, X v) → ℝ} {T : (∀ v, Y v) → ℚ} {wt : (∀ v, Y v) → ℝ}

theorem aux_lem_27286 (A : ∀ v, X v → Y v → ℤ) (h : ∀ x, S x = aux_decl_727 (fun v a b => (A v a b : ℚ)) T x)
    (hw : ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z) : AuxNs5760 S ws T wt := by
  refine ⟨fun v a b => Polynomial.C (A v a b), 0, poly_coeff_iff_lem_3.2 fun x => ⟨_, (one_mul _).symm, ?_⟩,
    fun x z hz hA => hw x z hz fun v => by simpa using hA v⟩
  simp [polySumProdDef, h, aux_decl_727, Polynomial.coeff_zero_prod]

theorem aux_sym_169 (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) : AuxNs5760 T wt T wt := by
  classical
  refine aux_lem_27286 (fun v a b => if a = b then 1 else 0) (fun x => ?_) fun x z _ hA => ?_
  · simp [aux_decl_727, Fintype.prod_boole, ← funext_iff]
  · obtain rfl : x = z := funext fun v => by simpa using hA v
    exact le_rfl

theorem aux_sym_9569 (h : AuxNs5760 S ws T wt) (n : ℕ) :
    AuxNs5760 (aux_sym_9569 n S) (fun x => ∑ i, ws fun v => x v i) (aux_sym_9569 n T) fun z => ∑ i, wt fun v => z v i := by
  obtain ⟨A, e, hL, hw⟩ := h
  exact ⟨_, e * n, hL.aux_sym_9569 n, fun x z hz hA => sum_le_sum fun i _ =>
    hw _ _ (prod_ne_zero_iff.1 hz i (mem_univ _)) fun v => prod_ne_zero_iff.1 (hA v) i (mem_univ _)⟩

theorem aux_sym_254 (h : AuxNs5760 S ws T wt) (f : ∀ v, Z v → X v) (p : ∀ v, Z v → Prop)
    {R : (∀ v, Z v) → ℚ} {wr : (∀ v, Z v) → ℝ}
    (hR : ∀ x, (∀ v, p v (x v)) → R x = S fun v => f v (x v))
    (h_step_12408 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hr : ∀ x, (∀ v, p v (x v)) → wr x ≤ ws fun v => f v (x v)) : AuxNs5760 R wr T wt := by
  classical
  obtain ⟨A, e, hL, hw⟩ := h
  choose q hq h0 using poly_coeff_iff_lem_3.1 hL
  refine ⟨fun v c b => if p v c then A v (f v c) b else 0, e, poly_coeff_iff_lem_3.2 fun x => ?_,
    fun x z hz hB => ?_⟩
  · by_cases hx : ∀ v, p v (x v)
    · exact ⟨q fun v => f v (x v), by rw [← hq]; simp [polySumProdDef, hx], by rw [h0, hR x hx]⟩
    refine ⟨0, ?_, by simp [h_step_12408 x hx]⟩
    obtain ⟨v, aux_sym_6589⟩ := not_forall.1 hx
    rw [mul_zero]
    exact sum_eq_zero fun z _ => by rw [prod_eq_zero (mem_univ v) (by simp [aux_sym_6589]), zero_mul]
  have hx : ∀ v, p v (x v) := fun v => by_contra fun aux_sym_6589 => hB v (by simp [aux_sym_6589])
  exact (hr x hx).trans (hw _ z hz fun v => by simpa [hx v] using hB v)

theorem rename (h : AuxNs5760 S ws T wt) (e : ∀ v, Z v ≃ Y v) {U : (∀ v, Z v) → ℚ}
    {aux_sym_4892 : (∀ v, Z v) → ℝ} (hU : ∀ z, U z = T fun v => e v (z v))
    (hu : ∀ z, (wt fun v => e v (z v)) ≤ aux_sym_4892 z) : AuxNs5760 S ws U aux_sym_4892 := by
  obtain ⟨A, k, hL, hw⟩ := h
  refine ⟨fun v a b => A v a (e v b), k, hL.of_poly_lem_90 fun x => ?_, fun x z hz hA =>
    (hw x _ (by rwa [← hU]) hA).trans (hu z)⟩
  exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun z => by rw [hU]; rfl

theorem aux_sym_23 {w : ℝ} (h : AuxNs5760 S (fun _ => w) T wt) {U : (∀ v, Y v) → ℚ}
    (hU : ∀ z, w ≤ wt z → U z = T z) (h_step_23455 : ∀ z, wt z < w → U z = 0) :
    ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), AuxNs6087 A e S U := by
  obtain ⟨A, k, hL, hw⟩ := h
  refine ⟨A, k, hL.of_poly_lem_90 fun x => sum_congr rfl fun z _ => ?_⟩
  rcases le_or_gt w (wt z) with hz | hz
  · rw [hU z hz]
  by_cases hT : T z = 0
  · simp [h_step_23455 z hz, hT]
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, A v (x v) (z v) = 0 := by
    by_contra! hA; exact (hw x z hT hA).not_gt hz
  have : ∏ u, (A u (x u) (z u)).map (Int.castRingHom ℚ) = 0 :=
    prod_eq_zero (mem_univ v) (by simp [aux_sym_6589])
  simp [h_step_23455 z hz, this]

end AuxNs5760
end aux_sym_4249.AuxNs65
