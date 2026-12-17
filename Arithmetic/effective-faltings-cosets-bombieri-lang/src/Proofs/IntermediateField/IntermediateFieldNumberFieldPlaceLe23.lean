module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_4157 NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private theorem aux_sym_5016 (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le (aux_sym_5016 hG) hij b')

private theorem aux_le_lem_7166 {G' : ℕ → ℕ} (h : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) :
    G^[k] b ≤ G' b :=
  (aux_le_lem_5421 h.1 hk le_rfl).trans (h.2 b)

private theorem aux_le_lem_2290 (hG : aux_sym_8606 G) {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    x + y ≤ G m := by
  have : x + y ≤ (m + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m))

private theorem aux_le_lem_6911 (hG : aux_sym_8606 G) (g : ℕ) : g * g + g ≤ G g := by
  have : g * g + g ≤ (g + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g))

private theorem aux_le_lem_5350 (hG : aux_sym_8606 G) {g a b : ℕ} (ha : a ≤ g) (hb : b ≤ g) :
    a + b ^ a ≤ G g := by
  have h1 : b ^ a ≤ (g + 2) ^ g :=
    (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) ha)
  have h2 : a ≤ (g + 2) ^ g :=
    (ha.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) g)
  calc a + b ^ a ≤ 2 * (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (g + 2) ^ (g + 2) := by ring
    _ ≤ G g := hG.2 g

end Bounds

section AuxNs6858

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ} (h : g ≤ g')
    (ha : aux_sym_9536 g y a) : aux_sym_9536 g' y a :=
  let ⟨H, h0, hb, hz⟩ := ha
  ⟨H, h0, aux_sym_6714 h hb, hz⟩

private theorem aux_lem_20031 {g g' : ℕ} (h : g ≤ g') {X : AuxStruct16} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hs : AuxNs302 g X y c w) :
    AuxNs302 g' X y c w :=
  ⟨hs.indep, hs.base, hs.top, hs.card_le.trans h, fun j => aux_sym_10705 h (hs.size.1 j),
    fun l => aux_sym_10705 h (hs.size.2.1 l), fun i => aux_sym_10705 h (hs.size.2.2 i)⟩

private theorem aux_lem_9164 {τ κ K F : Type} [CommRing K] [CommRing F] {w : τ → K} {w' : τ → F}
    (h : AuxNs3351 w w') (f : κ → τ) : AuxNs3351 (w ∘ f) (w' ∘ f) := fun P hP => by
  rw [← aeval_rename] at hP ⊢
  exact h _ hP

private theorem aeval_of_mvpoly_lem_11 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval x P) = aeval (f ∘ x) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (f := x) f.toIntAlgHom) P

private theorem matrix_det_lem_9 {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → R) :
    (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det =
      aeval x (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det := by
  rw [AlgHom.map_det]
  rfl

end AuxNs6858

section Point
variable {K F : Type} [Field K] [Field F]

private lemma aux_sym_6400 (z : AuxStruct13 K F) {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold AuxStruct13.val
  simp [ha]

private lemma aux_sym_290 (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma aux_lem_319 (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem z.A)]
  exact map_one z.φ

private lemma aux_eq_lem_60 (z : AuxStruct13 K F) (m : ℤ) : z.val (m : K) = m := by
  rw [aux_sym_6400 z (intCast_mem z.A m)]
  have : (⟨(m : K), intCast_mem z.A m⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma aux_lem_530 (z : AuxStruct13 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [aux_sym_6400 z (add_mem ha hb), aux_sym_6400 z ha, aux_sym_6400 z hb, ← map_add]
  rfl

private lemma aux_lem_585 (z : AuxStruct13 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [aux_sym_6400 z (mul_mem ha hb), aux_sym_6400 z ha, aux_sym_6400 z hb, ← map_mul]
  rfl

private lemma aux_sym_63 (z : AuxStruct13 K F) {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [aux_sym_290]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← aux_lem_585 z ha ha', mul_inv_cancel₀ h0, aux_lem_319]

private lemma sum_lem_4 (z : AuxStruct13 K F) {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_290, zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [aux_lem_530 z (hf a) ih.1, ih.2]⟩

private lemma aux_sym_10227 (z : AuxStruct13 K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A)
    (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A m, aux_eq_lem_60 z m⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [aux_lem_530 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (hw i), by rw [aux_lem_585 z hp.1 (hw i), hp.2]⟩

private lemma det_eq_of_matrix_lem_29 (z : AuxStruct13 K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hd : M.det = (N.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  refine ⟨hd ▸ N.det.2, ?_⟩
  rw [hd, aux_sym_6400 z N.det.2, RingHom.map_det]
  congr 1
  ext i j
  simp [N, aux_sym_6400 z (hM i j)]

end Point

private theorem log_lt_of_number_field_lem (F : Type) [Field F] [NumberField F] :
    0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a :=
  div_nonneg (zero_le_logHeight₁ a) (Nat.cast_nonneg _)

section Tangent
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

private theorem of_mvpoly_ring_hom_lem_21 {K L : Type} [Field K] [Field L] (f : K →+* L)
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} {v : σ → σ ⊕ ν → K} (h : AuxNs332 ρ x v) :
    AuxNs332 ρ (f ∘ x) fun s l => f (v s l) := by
  obtain ⟨h0, aux_sym_6395, h_step_35907, hsum⟩ := h
  refine ⟨fun i => by rw [← aeval_of_mvpoly_lem_11, h0, map_zero], ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [matrix_det_lem_9, ← aeval_of_mvpoly_lem_11, ← matrix_det_lem_9]
    exact (map_ne_zero f).2 aux_sym_6395
  · beta_reduce
    rw [h_step_35907]
    split_ifs <;> simp
  · simp_rw [← aeval_of_mvpoly_lem_11, ← map_mul, ← map_sum, hsum, map_zero]

variable {K F : Type} [Field K] [Field F]

private theorem of_mvpoly_lem_294 (z : AuxStruct13 K F) {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x' : σ ⊕ ν → K}
    {v' : σ → σ ⊕ ν → K} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (hx : ∀ l, x' l ∈ z.A)
    (aux_sym_6589 : ∀ s l, v' s l ∈ z.A) (hxv : ∀ l, z.val (x' l) = x l) (ht' : AuxNs332 ρ x' v')
    (ht : AuxNs332 ρ x v) :
    AuxNs332 ρ x fun s l => z.val (v' s l) := by
  have hx' : (fun l => z.val (x' l)) = x := funext hxv
  refine ⟨ht.1, ht.2.1, fun s t => ?_, fun s i => ?_⟩
  · beta_reduce
    rw [ht'.2.2.1]
    split_ifs
    exacts [aux_lem_319 z, aux_sym_290 z]
  · have hP : ∀ l, aeval x' (pderiv l (ρ i)) ∈ z.A ∧
        z.val (aeval x' (pderiv l (ρ i))) = aeval x (pderiv l (ρ i)) := fun l => by
      rw [← hx']
      exact aux_sym_10227 z x' hx _
    have hs := sum_lem_4 z Finset.univ (fun l => v' s l * aeval x' (pderiv l (ρ i)))
      fun l => mul_mem (aux_sym_6589 s l) (hP l).1
    rw [ht'.2.2.2 s i, aux_sym_290] at hs
    rw [hs.2]
    exact Finset.sum_congr rfl fun l _ => by rw [aux_lem_585 z (aux_sym_6589 s l) (hP l).1, (hP l).2]

private theorem aux_eq_lem_4201 (z : AuxStruct13 K F) {ι : Type} {x' : ι → K} {v' : σ → ι → K} {x : ι → F}
    {v : σ → ι → F} (hx : ∀ l, x' l ∈ z.A) (hinv : ∀ l, (x' l)⁻¹ ∈ z.A) (aux_sym_6589 : ∀ s l, v' s l ∈ z.A)
    (hxv : ∀ l, z.val (x' l) = x l) (h_step_51869 : ∀ s l, z.val (v' s l) = v s l) (I : σ → ι) :
    z.val (matrixDetDef_2 x' v' I) = matrixDetDef_2 x v I := by
  have hM : ∀ s t, (Matrix.of fun s t => v' s (I t) / x' (I t)) s t ∈ z.A := fun s t => by
    simp only [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (aux_sym_6589 _ _) (hinv _)
  rw [matrixDetDef_2, (det_eq_of_matrix_lem_29 z _ hM).2, matrixDetDef_2]
  congr 1
  ext s t
  simp only [Matrix.map_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [aux_lem_585 z (aux_sym_6589 _ _) (hinv _), aux_sym_63 z (hx _) (hinv _), hxv, h_step_51869]

end Tangent

theorem aux_lem_21387 : auxDef_3836 := by
  intro basis G G' hL aux_sym_8186 quot fib point small g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v
    c aux_sym_6589 hat h_step_38176 hdisc hc
  classical
  have hG := hL.1
  obtain ⟨aux_sym_5779, aux_sym_1762, dependent, -, -, -, -, -, norm, -⟩ := aux_sym_8186
  obtain ⟨X, c', x', T, hT, aux_sym_2965, hspec, aux_sym_6647⟩ := fib g σ ν F ρ S x v c hcard hρ hS aux_sym_6589 hat
  let E : AuxNs1828 := { K := X.K, τ := S.U ⊕ S.T, y := S.aux_decl_202 c' (x' ∘ .inl), indep := aux_sym_2965.indep }
  have hσ : card σ ≤ g := by
    have := Fintype.card_sum (α := σ) (β := ν)
    omega
  have h_step_1462 : ∀ l, aux_sym_9536 (G g) E.y (x' l) := aux_sym_2965.size.2.1
  have h_step_24792 := aux_sym_2965.card_le
  have h_step_47354 : g ≤ G g := aux_sym_5016 hG g
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · left
    obtain ⟨H, h_step_8519, h_step_53716, h_step_21811⟩ :=
      dependent E (G g) σ (x' ∘ .inl) ⟨by simp only [E]; omega, by omega, fun s => h_step_1462 _⟩ hind
    exact ⟨H, h_step_8519, aux_sym_6714 (aux_le_lem_7166 hL (k := 2) (by norm_num) g) h_step_53716,
      aux_lem_9164 hspec (Sum.inr ∘ Sum.inl) H h_step_21811⟩
  let K₀ := gen x'
  let x'' : σ ⊕ ν → K₀ := fun l => ⟨x' l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  let ι : K₀ →+* X.K := algebraMap K₀ X.K
  have htop : gen x'' = ⊤ := K₀.lift_injective (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl)
  have hsx : AuxNs3351 x' x := aux_lem_9164 hspec Sum.inr
  have h_step_42726 : (Matrix.of fun i j => aeval x'' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h0
    apply aux_sym_6589.2.1
    rw [matrix_det_lem_9] at h0 ⊢
    refine hsx _ ?_
    have := congrArg ι h0
    rwa [aeval_of_mvpoly_lem_11, map_zero] at this
  obtain ⟨aux_sym_1508, htan⟩ := basis σ ν K₀ ρ x'' htop
    (fun i => ι.injective (by rw [aeval_of_mvpoly_lem_11, map_zero]; exact aux_sym_6647 i)) h_step_42726
    (AlgebraicIndependent.of_comp K₀.val hind)
  have h_step_9515 : ι ∘ x'' = x' := funext fun l => rfl
  let v' : σ → σ ⊕ ν → X.K := fun s l => ι (aux_sym_1508 s (x'' l))
  have h_step_48908 : AuxNs332 ρ x' v' := h_step_9515 ▸ of_mvpoly_ring_hom_lem_21 ι htan
  obtain ⟨-, h_step_508, h_step_33973⟩ := quot g σ ν X.K ρ x' v' hcard hρ h_step_48908
  have h_step_38426 : ∀ s l, aux_sym_9536 (G (G g)) E.y (v' s l) :=
    fun s l => (aux_sym_1762 E (G g) (σ ⊕ ν)).1 x' _ h_step_1462 (h_step_508 s l)
  have h_step_2628 : ∀ I, aux_sym_9536 (G (G g)) E.y (matrixDetDef_2 x' v' I) :=
    fun I => (aux_sym_1762 E (G g) (σ ⊕ ν)).1 x' _ h_step_1462 (h_step_33973 I)
  have h_step_39003 : ∀ l, aux_sym_9536 (G (G g)) E.y (x' l)⁻¹ :=
    fun l => (aux_sym_5779 E (G g) _ _ (h_step_1462 l) (h_step_1462 l)).2.2.2.1
  let B := {I : σ → σ ⊕ ν // matrixDetDef_2 x' v' I ≠ 0}
  let e := Fintype.equivFin σ
  let aux_sym_4505 := aux_sym_1508.reindex e
  let u : B → Fin (card σ) → K₀ := fun β i => x'' (β.1 (e.symm i))
  have h_step_4656 : ∀ β : B, ι (aux_sym_7846 aux_sym_4505 (u β)) = matrixDetDef_2 x' v' β.1 := by
    intro β
    rw [aux_sym_7846, matrixDetDef_2, RingHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext a i
    simp [aux_sym_4505, u, v', x'', ι, Basis.reindex_apply, map_div₀]
  have hB : card σ + card B ≤ G (G g) := by
    have h1 : card B ≤ card (σ ⊕ ν) ^ card σ :=
      (Fintype.card_subtype_le _).trans Fintype.card_fun.le
    have h2 := aux_le_lem_5350 hG hσ hcard
    have h3 := aux_sym_5016 hG (G g)
    omega
  have hFG : (⊤ : IntermediateField ℚ K₀).FG := by
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  obtain ⟨𝒢, h𝒢, h_step_41736⟩ := small (G (G g)) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) E.y c' x'
    (aux_lem_20031 (aux_sym_5016 hG _) aux_sym_2965) K₀ hFG ι (card σ) aux_sym_4505 (fun i => x'' (.inl (T i)))
    (funext hT) B u hB
    (fun a i => aux_sym_10705 (aux_sym_5016 hG _) (h_step_1462 _))
    fun a => ⟨fun h0 => a.2 (by rw [← h_step_4656, h0, map_zero]), by rw [h_step_4656]; exact h_step_2628 _⟩
  let 𝒢' : Finset X.K := 𝒢 ∪ Finset.univ.image (fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪
    Finset.univ.image fun l => (x' l)⁻¹
  have h1 : G g ≤ G (G g) := aux_sym_5016 hG _
  have h2 : G (G g) ≤ G (G (G g)) := aux_sym_5016 hG _
  have h3 : G (G (G g)) ≤ G (G (G (G g))) := aux_sym_5016 hG _
  have h_step_44751 : AuxNs1384 (G (G (G (G g)))) E.y 𝒢' := by
    refine ⟨?_, fun f hf => ?_⟩
    · have aux_sym_5336 := Finset.card_union_le (𝒢 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
        (Finset.univ.image fun l => (x' l)⁻¹)
      have aux_sym_5555 := Finset.card_union_le 𝒢 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      have aux_sym_3657 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν))))
        (f := fun p => v' p.1 p.2)
      have aux_sym_9236 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
      simp only [Finset.card_univ, Fintype.card_prod] at aux_sym_3657 aux_sym_9236
      have aux_sym_4183 := Nat.mul_le_mul hσ hcard
      have aux_sym_7150 := aux_le_lem_6911 hG g
      have aux_sym_9378 : 𝒢'.card ≤ G (G (G g)) + G (G (G g)) := by linarith [h𝒢.1]
      exact aux_sym_9378.trans (aux_le_lem_2290 hG le_rfl le_rfl)
    · simp only [𝒢', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
      · exact aux_sym_10705 h3 (h𝒢.2 f hf)
      · exact aux_sym_10705 (h2.trans h3) (h_step_38426 _ _)
      · exact aux_sym_10705 (h2.trans h3) (h_step_39003 _)
  have aux_sym_9871 : E.AuxStruct302 (G (G (G (G g)))) (Sum.elim c' x') := by
    refine ⟨by simp only [E]; omega, by simp only [Fintype.card_sum] at h_step_24792 ⊢; omega, ?_⟩
    rintro (j | l)
    · exact aux_sym_10705 (h1.trans (h2.trans h3)) (aux_sym_2965.size.1 j)
    · exact aux_sym_10705 (h1.trans (h2.trans h3)) (h_step_1462 l)
  obtain ⟨h, h_step_28942, aux_sym_8602, aux_sym_2202⟩ := point E _ (S.γ ⊕ (σ ⊕ ν)) (Sum.elim c' x') 𝒢' aux_sym_9871 aux_sym_2965.top h_step_44751
  by_cases hh : aeval (Sum.elim c x) h = 0
  ·
    right; left
    let aux_sym_2464 : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hTm : Sum.elim c' x' ∘ aux_sym_2464 = E.y := by
      funext j
      rcases j with j | j <;> rfl
    have hw : ∀ l, aux_sym_9536 (G (G (G (G (G g))))) E.y (Sum.elim c' x' l) := by
      have h4 := aux_sym_5016 hG (G (G (G (G g))))
      rintro (j | l)
      · exact aux_sym_10705 (h1.trans (h2.trans (h3.trans h4))) (aux_sym_2965.size.1 j)
      · exact aux_sym_10705 (h1.trans (h2.trans (h3.trans h4))) (h_step_1462 l)
    obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := norm E _ _ (Sum.elim c' x') aux_sym_2464 h hTm hw h_step_28942 aux_sym_8602
    refine ⟨H, h_step_8519, aux_sym_6714 (aux_le_lem_7166 hL (k := 6) (by norm_num) g) h_step_53716, ?_⟩
    have h_step_31574 : Sum.elim c x ∘ aux_sym_2464 = S.aux_decl_202 c (x ∘ .inl) := by
      funext j
      rcases j with j | j <;> rfl
    rw [← h_step_31574]
    exact hH F (Sum.elim c x) hspec hh
  obtain ⟨z, h_step_50332, hzw⟩ := aux_sym_2202 F (Sum.elim c x) hspec hh
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hzw (.inr l)).1
  have hxv : ∀ l, z.val (x' l) = x l := fun l => (hzw (.inr l)).2
  have h_step_8070 : ∀ j, z.val (c' j) = c j := fun j => (hzw (.inl j)).2
  have h_step_3190 : ∀ s l, v' s l ∈ z.A := fun s l => h_step_50332 _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s, l)))))
  have h_step_55331 : ∀ l, (x' l)⁻¹ ∈ z.A :=
    fun l => h_step_50332 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have h_step_51869 : ∀ s l, z.val (v' s l) = v s l := fun s l => congrFun (congrFun
    ((quot g σ ν F ρ x v hcard hρ aux_sym_6589).1 _ (of_mvpoly_lem_294 z hxA h_step_3190 hxv h_step_48908 aux_sym_6589)) s) l
  have h_step_9721 : ∀ I, z.val (matrixDetDef_2 x' v' I) = matrixDetDef_2 x v I :=
    aux_eq_lem_4201 z hxA h_step_55331 h_step_3190 hxv h_step_51869
  obtain ⟨a, b, ha, hb, hlt⟩ := h_step_38176
  have h_step_33645 : ∀ I, matrixDetDef_2 x v I ≠ 0 → matrixDetDef_2 x' v' I ≠ 0 :=
    fun I hI h0 => hI (by rw [← h_step_9721, h0, aux_sym_290])
  let a' : InfinitePlace F → B := fun w => ⟨a w, h_step_33645 _ (ha w)⟩
  let b' : FinitePlace F → B := fun w => ⟨b w, h_step_33645 _ (hb w)⟩
  have hframe :
      aux_sym_5267 (fun β => z.val (ι (aux_sym_7846 aux_sym_4505 (u β)))) (fun β i => z.val (ι (u β i))) a' b' =
      aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b := by
    have aux_sym_5336 : ∀ β : B, z.val (ι (aux_sym_7846 aux_sym_4505 (u β))) = matrixDetDef_2 x v β.1 :=
      fun β => by rw [h_step_4656, h_step_9721]
    have aux_sym_5555 : ∀ (β : B) (w : FinitePlace F),
        (∃ i, w (z.val (ι (u β i))) ≠ 1) ↔ ∃ s, w (x (β.1 s)) ≠ 1 := fun β w => by
      change (∃ i, w (z.val (x' (β.1 (e.symm i)))) ≠ 1) ↔ _
      simp only [hxv]
      exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨s, hs⟩ => ⟨e s, by simpa using hs⟩⟩
    simp only [aux_sym_5267, aux_sym_5336, a', b']
    refine congrArg (fun t => _ + t) (finsum_congr fun w => ?_)
    by_cases hw : ∃ s, w (x (b w s)) ≠ 1
    · rw [ite_eq_left ((aux_sym_5555 (b' w) w).2 hw), ite_eq_left hw]
    · rw [ite_eq_right (mt (aux_sym_5555 (b' w) w).1 hw), ite_eq_right hw]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_step_11957 : (finrank ℚ F : ℝ) * ∑ l, ht (x l) = ∑ l, logHeight₁ (x l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [ht]; field_simp
  have hxJ : ∀ l, ht (x l) ≤ ∑ l, ht (x l) :=
    fun l => Finset.single_le_sum (fun l _ => aux_sym_6339 (x l)) (Finset.mem_univ l)
  generalize ∑ l, ht (x l) = J at hdisc hc h_step_11957 hxJ ⊢
  have hfr : (finrank ℚ F : ℝ) * J ≤ ((G (G g) : ℕ) + 1 : ℝ) *
      aux_sym_5267 (fun β => z.val (ι (aux_sym_7846 aux_sym_4505 (u β)))) (fun β i => z.val (ι (u β i))) a' b' := by
    rw [hframe, h_step_11957]
    have aux_sym_5336 : (0 : ℝ) ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
    have aux_sym_5555 : (g : ℝ) + 1 ≤ (G (G g) : ℕ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (h_step_47354.trans h1) 1
    have aux_sym_3657 : ∑ l, logHeight₁ (x l) <
        ((g : ℝ) + 1) * aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity)] at hlt
      exact hlt
    have aux_sym_9236 : 0 ≤ aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith
  have hr0 : 0 < r := by
    by_contra hneg
    push Not at hneg
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have h_step_2695 : G (G (G g) + g') ≤ G' g' := by
    have aux_sym_5336 : G (G g) ≤ G (G g') := aux_le_lem_5421 hG (i := 2) le_rfl (by omega)
    have aux_sym_5555 : g' ≤ G (G g') := aux_le_lem_5421 hG (i := 0) (j := 2) (by norm_num) le_rfl
    exact (hG.1 (aux_le_lem_2290 hG aux_sym_5336 aux_sym_5555)).trans (aux_le_lem_7166 hL (k := 4) (by norm_num) g')
  have h_step_2583 : (G (G (G g) + g') : ℝ) ≤ G' g' := by exact_mod_cast h_step_2695
  obtain ⟨H, h_step_8519, h_step_22732, h_step_3871, h_step_21811⟩ := h_step_41736 F (G (G g) + g') r (by omega)
    (by push_cast; nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]) z J
    (fun f hf => h_step_50332 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    ((mul_le_mul_of_nonneg_right h_step_2583 (log_lt_of_number_field_lem F).le).trans hdisc)
    (fun j => by rw [h_step_8070]; exact (mul_le_mul_of_nonneg_right h_step_2583 (aux_sym_6339 _)).trans (hc j))
    (fun l => by rw [hxv]; exact hxJ l)
    a' b' hfr
  right; right
  refine ⟨rename T H, fun h0 => h_step_8519 (rename_injective _ T.injective (by rw [h0, map_zero])),
    (totalDegree_rename_le T H).trans
      (h_step_22732.trans (aux_le_lem_7166 hL (k := 3) (by norm_num) g)),
    fun α => ?_, ?_⟩
  · obtain ⟨β, rfl⟩ : ∃ β, Finsupp.mapDomain T β = α := ⟨Finsupp.mapDomain T.symm α, by
      rw [← Finsupp.mapDomain_comp, T.self_comp_symm, Finsupp.mapDomain_id]⟩
    rw [coeff_rename_mapDomain T T.injective]
    exact h_step_3871 β
  · rw [eval_rename]
    convert h_step_21811 using 3
    funext i
    simp [hT, hxv]

end aux_sym_5167.V.aux_sym_7037.Field
