import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12
import Proofs.MvPolynomial.MvpolyMatrixDetEqZero5
import Proofs.MvPolynomial.MvpolyMatrixDetEq40
import Proofs.MvPolynomial.MvpolyCardAevalLe
import Proofs.MvPolynomial.MvpolyCardAevalLe2
import Proofs.MvPolynomial.MvpolyMatrixDet167
import Proofs.MvPolynomial.MvpolyRingHomFinsetEq3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix39

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open NumberField Height MvPolynomial Module aux_sym_5167.V
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 Lift aux_sym_388 aux_sym_6190 aux_sym_9536 AuxNs3351 AuxNs332 matrixDetDef_2 AuxNs343 mvpolyCardDef_13 AuxNs1828)
open aux_sym_5167.V.aux_sym_7037.Field (AuxNs302 AuxNs1384)
open aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57 (aux_lem_6580 aux_lem_20849 aux_lem_32634 aux_sym_6244 aux_lem_6017 aux_lem_1401
  aux_lem_32366)
open Fintype (card)

private theorem aux_lem_6966 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aux_lem_8610 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, aux_lem_6966 hb hg, hx⟩

private theorem aux_lem_33075 {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : aux_sym_6190 e t)
    (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_lem_6966 hb he, hz⟩

private theorem of_number_field_lem_14 {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : mvpolyDef_257 e r t) (he : e ≤ e') : mvpolyDef_257 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

private theorem aux_lem_20220 {g g' : ℕ} {X : AuxStruct16} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (h : AuxNs302 g X y c w) (hg : g ≤ g') : AuxNs302 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => aux_lem_8610 (h.size.1 j) hg,
    fun l => aux_lem_8610 (h.size.2.1 l) hg, fun i => aux_lem_8610 (h.size.2.2 i) hg⟩

private theorem aux_le_lem_5224 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b * b + 2 * b ≤ G b := by
  calc b * b + 2 * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((by omega : G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (aux_le_lem_5224 hG _))

private theorem aux_sym_3857 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (aux_sym_582 hG k b'))

private theorem aux_le_lem_6721 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (aux_sym_3857 hL.1 hi le_rfl).trans (hL.2 b)

private theorem aux_le_lem_449 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (k b : ℕ) : 2 * G^[k] b ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (by omega : 2 * G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (aux_le_lem_5224 hG _)

private theorem aux_le_lem_7775 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g : ℕ} {σ ν : Type} [Fintype σ] [DecidableEq σ]
    [Fintype ν] (B : Type) [Fintype B] (hB : card B ≤ card (σ → σ ⊕ ν)) (hg : card (σ ⊕ ν) ≤ g) :
    card σ + card B ≤ G g := by
  have hs : card σ ≤ g := by rw [Fintype.card_sum] at hg; omega
  have hP : card B ≤ (g + 2) ^ g := by
    refine hB.trans ?_
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  calc card σ + card B ≤ g + (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := by
      have h2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
      rw [h2]
      nlinarith [Nat.mul_le_mul_right g h1]
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hG.2 g

private theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a : K} (h : a ∈ z.A) :
    z.val a = z.φ ⟨a, h⟩ := by
  simp [AuxStruct13.val, h]

private theorem aux_ne_zero_lem_961 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : matrixDetDef_2 x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  exact h (Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0])

private theorem aux_lem_10297 {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : AuxStruct13 K F)
    {x' : ι → K} {v' : σ → ι → K} {x : ι → F} {v : σ → ι → F} {I : σ → ι}
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (aux_sym_6589 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l)
    (hinv : ∀ t, (x' (I t))⁻¹ ∈ z.A) (aux_sym_8036 : matrixDetDef_2 x v I ≠ 0) :
    matrixDetDef_2 x' v' I ≠ 0 ∧ z.val (matrixDetDef_2 x' v' I) = matrixDetDef_2 x v I := by
  let M : Matrix σ σ z.A := Matrix.of fun s t => ⟨v' s (I t) * (x' (I t))⁻¹, z.A.mul_mem (aux_sym_6589 s (I t)).1 (hinv t)⟩
  have aux_sym_6395 : matrixDetDef_2 x' v' I = (M.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    unfold matrixDetDef_2
    congr 1
    ext s t
    simp [M, div_eq_mul_inv]
  have h_step_34415 : ∀ t, z.φ ⟨(x' (I t))⁻¹, hinv t⟩ = (x (I t))⁻¹ := by
    intro t
    have h0 : x' (I t) ≠ 0 := by
      intro h0
      have := (hx (I t)).2
      rw [h0, aux_sym_6400 z z.A.zero_mem] at this
      exact aux_ne_zero_lem_961 aux_sym_8036 t (by rw [← this]; exact map_zero z.φ)
    apply eq_inv_of_mul_eq_one_right
    rw [← (hx (I t)).2, aux_sym_6400 z (hx (I t)).1, ← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have aux_sym_1515 : z.val (matrixDetDef_2 x' v' I) = matrixDetDef_2 x v I := by
    rw [aux_sym_6395, aux_sym_6400 z M.det.2, RingHom.map_det]
    unfold matrixDetDef_2
    congr 1
    ext s t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
    rw [show (⟨v' s (I t) * (x' (I t))⁻¹, _⟩ : z.A) = ⟨v' s (I t), (aux_sym_6589 s (I t)).1⟩ * ⟨(x' (I t))⁻¹, hinv t⟩ from rfl,
      map_mul, h_step_34415, ← aux_sym_6400 z (aux_sym_6589 s (I t)).1, (aux_sym_6589 s (I t)).2, div_eq_mul_inv]
  refine ⟨fun h0 => aux_sym_8036 ?_, aux_sym_1515⟩
  rw [← aux_sym_1515, h0, aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

private theorem eq_of_number_field_place_lem_12 {F B B' ι ι' : Type} [Field F] [NumberField F] {j : B → F} {u : B → ι → F}
    {a : InfinitePlace F → B} {b : FinitePlace F → B} {j' : B' → F} {u' : B' → ι' → F} {a' : InfinitePlace F → B'}
    {b' : FinitePlace F → B'} (ha : ∀ w, j (a w) = j' (a' w)) (hb : ∀ w, j (b w) = j' (b' w))
    (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    aux_sym_5267 j u a b = aux_sym_5267 j' u' a' b' := by
  unfold aux_sym_5267
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha]
  · refine finsum_congr fun w => ?_
    rw [hb]
    congr 1
    classical
    exact if_congr (hu w) rfl rfl

private theorem of_number_field_lem_25 {α β F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} (E : α ≃ β)
    {t : β → F} (h : mvpolyDef_257 e r (t ∘ E)) : mvpolyDef_257 e r t := by
  obtain ⟨H, hH, aux_sym_8921, h_step_43670, aux_sym_398⟩ := h
  refine ⟨rename E H, ?_, (totalDegree_rename_le _ _).trans aux_sym_8921, fun d => ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ E.injective (h0.trans (map_zero _).symm))
  · have hd : (d.mapDomain E.symm).mapDomain E = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← hd, coeff_rename_mapDomain _ E.injective]
    exact h_step_43670 _
  · rw [eval_rename]
    exact aux_sym_398

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)


private theorem aux_lem_1919 {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : AuxNs3351 (Sum.elim c' x') (Sum.elim c x)) : AuxNs3351 x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

private theorem aux_lem_21641 (h_step_43054 : numberFieldFinrankLogDef_28) (G : ℕ → ℕ) (hG : aux_sym_8606 G) (hL : aux_sym_7037.AuxNs32.AuxNs263 G)
    (hSR : intermediateFieldNumberFieldDerivationDef_4 G) (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (S : AuxNs343 σ) (X : AuxStruct16) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (aux_sym_1097 : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (aux_sym_1508 : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ) (hcard : card (σ ⊕ ν) ≤ g) (hT : ∀ i, X.T i = x' (.inl (aux_sym_1097 i)))
    (hS : AuxNs302 (G g) X (S.aux_decl_202 c' (x' ∘ .inl)) c' x')
    (aux_sym_6589 : ∀ s l, aux_sym_9536 (G^[5] g) (S.aux_decl_202 c' (x' ∘ .inl)) (v' s l))
    (aux_sym_5952 : ∀ I, aux_sym_9536 (G^[5] g) (S.aux_decl_202 c' (x' ∘ .inl)) (matrixDetDef_2 x' v' I))
    (hfg : (⊤ : IntermediateField ℚ K₀).FG) (hx₀ : ι ∘ x₀ = x')
    (hfr : ∀ I : σ → σ ⊕ ν, ι (aux_sym_7846 aux_sym_1508 (x₀ ∘ I ∘ e)) = matrixDetDef_2 x' v' I) :
    ∃ 𝒢 : Finset X.K, AuxNs1384 (G^[30] g) (S.aux_decl_202 c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
        ∀ (z : AuxStruct13 X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → aux_sym_7037.numberFieldDef_210 g x v → auxDef_26 (G^[60] g') F ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          mvpolyDef_257 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i) := by
  classical
  have h_step_8262 : G g ≤ G^[5] g := by simpa using aux_sym_3857 hG (show 1 ≤ 5 by norm_num) (le_refl g)
  have hx' : ∀ l, x' l = ι (x₀ l) := fun l => (congrFun hx₀ l).symm
  let B := {I : σ → σ ⊕ ν // matrixDetDef_2 x' v' I ≠ 0}
  let u : B → Fin (card σ) → K₀ := fun I => x₀ ∘ I.1 ∘ e
  have h_step_35909 : ∀ a i, ι (u a i) = x' (a.1 (e i)) := fun a i => (hx' _).symm
  have h_step_51232 : ∀ a, ι (aux_sym_7846 aux_sym_1508 (u a)) = matrixDetDef_2 x' v' a.1 := fun a => hfr a.1
  have hT₀ : X.T = ι ∘ fun i => x₀ (.inl (aux_sym_1097 i)) := funext fun i => by simp [hT, hx']
  have hnB : card σ + card B ≤ G^[5] g :=
    (aux_le_lem_7775 hG B (Fintype.card_subtype_le _) hcard).trans h_step_8262
  obtain ⟨h_step_48657, h_step_1512, hrel⟩ := hSR (G^[5] g) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) (S.aux_decl_202 c' (x' ∘ .inl)) c' x'
    (aux_lem_20220 hS h_step_8262) K₀ hfg ι (card σ) aux_sym_1508 (fun i => x₀ (.inl (aux_sym_1097 i))) hT₀ B u hnB
    (fun a i => by rw [h_step_35909]; exact aux_lem_8610 (hS.size.2.1 _) h_step_8262)
    (fun a => ⟨fun h0 => a.2 (by rw [← h_step_51232, h0, map_zero]), by rw [h_step_51232]; exact aux_sym_5952 a.1⟩)
  let E : AuxNs1828 := { K := X.K, τ := S.U ⊕ S.T, y := S.aux_decl_202 c' (x' ∘ .inl), indep := hS.indep }
  have h_step_39003 : ∀ l, aux_sym_9536 (G^[6] g) (S.aux_decl_202 c' (x' ∘ .inl)) (x' l)⁻¹ := by
    intro l
    have h := (hL.1 E (G g) (x' l) (x' l) (hS.size.2.1 l) (hS.size.2.1 l)).2.2.2.1
    exact aux_lem_8610 h (by simpa using aux_sym_3857 hG (show 2 ≤ 6 by norm_num) (le_refl g))
  refine ⟨h_step_48657 ∪ (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪ Finset.univ.image fun l => (x' l)⁻¹,
    ⟨?_, ?_⟩, fun s l => ?_, ?_⟩
  · have hs : card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
    have h1 := Finset.card_union_le (h_step_48657 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      (Finset.univ.image fun l => (x' l)⁻¹)
    have h2 := Finset.card_union_le h_step_48657 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν)))) (f := fun p => v' p.1 p.2)
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
    rw [Finset.card_univ, Fintype.card_prod] at h3
    rw [Finset.card_univ] at h4
    have h5 : card σ * card (σ ⊕ ν) + card (σ ⊕ ν) ≤ g * g + 2 * g :=
      by nlinarith [Nat.mul_le_mul hs hcard]
    have aux_sym_10106 : g * g + 2 * g ≤ G^[6] g :=
      (aux_le_lem_5224 hG g).trans (by  simpa using aux_sym_3857 hG (show 1 ≤ 6 by norm_num) (le_refl g))
    have h7 : h_step_48657.card ≤ G^[6] g := by
      have := h_step_1512.1
      rwa [← Function.iterate_succ_apply' G 5] at this
    have h_step_21241 : 2 * G^[6] g ≤ G^[7] g := aux_le_lem_449 hG 6 g
    have h_step_256 : G^[7] g ≤ G^[30] g := aux_sym_3857 hG (by norm_num) le_rfl
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
    · have := h_step_1512.2 f hf
      rw [← Function.iterate_succ_apply' G 5] at this
      exact aux_lem_8610 this (aux_sym_3857 hG (by norm_num) le_rfl)
    · exact aux_lem_8610 (aux_sym_6589 p.1 p.2) (aux_sym_3857 hG (by norm_num) le_rfl)
    · exact aux_lem_8610 (h_step_39003 l) (aux_sym_3857 hG (by norm_num) le_rfl)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))
  intro F _ _ g' r hg' hr z x v c h𝒢 hx hc h_step_51869 h_step_1174 hdisc hcj
  obtain ⟨a₀, b₀, ha₀, hb₀, hlt⟩ := h_step_1174
  have h_step_20343 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l := fun s l =>
    ⟨h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))),
      h_step_51869 s l⟩
  have hinv : ∀ l, (x' l)⁻¹ ∈ z.A := fun l =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have key : ∀ I, matrixDetDef_2 x v I ≠ 0 → matrixDetDef_2 x' v' I ≠ 0 ∧ z.val (matrixDetDef_2 x' v' I) = matrixDetDef_2 x v I :=
    fun I hI => aux_lem_10297 z hx h_step_20343 (fun t => hinv _) hI
  let a : InfinitePlace F → B := fun w => ⟨a₀ w, (key _ (ha₀ w)).1⟩
  let b : FinitePlace F → B := fun w => ⟨b₀ w, (key _ (hb₀ w)).1⟩
  set J := ∑ l, ht (x l) with h_step_5234
  have aux_sym_6822 : aux_sym_5267 (fun β => z.val (ι (aux_sym_7846 aux_sym_1508 (u β)))) (fun β i => z.val (ι (u β i))) a b =
      aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a₀ b₀ := by
    refine eq_of_number_field_place_lem_12 (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · rw [h_step_51232]; exact (key _ (ha₀ w)).2
    · rw [h_step_51232]; exact (key _ (hb₀ w)).2
    · simp only [h_step_35909, (hx _).2]
      exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨s, h⟩ => ⟨e.symm s, by simpa using h⟩⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL₁ : (finrank ℚ F : ℝ) * J = ∑ l, logHeight₁ (x l) := by
    rw [h_step_5234, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
  have h_step_10675 : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have h_step_11169 : (g : ℝ) ≤ G^[5] g := by exact_mod_cast aux_sym_582 hG 5 g
  have hineq : ∀ fs : ℝ, (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < fs →
      (finrank ℚ F : ℝ) * J ≤ ((G^[5] g : ℕ) + 1 : ℝ) * fs := by
    intro fs h_step_1247
    have hg1 : (0 : ℝ) < g + 1 := by positivity
    have hpos : 0 < fs := lt_of_le_of_lt (by positivity) h_step_1247
    rw [hL₁]
    have : ∑ l, logHeight₁ (x l) < (g + 1) * fs := by
      rw [one_div, inv_mul_lt_iff₀ hg1] at h_step_1247
      exact h_step_1247
    nlinarith
  have h_step_2089 : 0 ≤ J := Finset.sum_nonneg fun l _ => aux_sym_6339 _
  have h_step_54435 : 0 < r := by
    by_contra h
    replace h := not_lt.mp h
    have : (g' : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_52734 : (G (G^[6] g') : ℝ) ≤ G^[60] g' := by
    rw [← Function.iterate_succ_apply' G 6]
    exact_mod_cast aux_sym_3857 hG (by norm_num) le_rfl
  have h_step_49645 := hrel F (G^[6] g') r ?_ ?_ z J (fun f hf => h𝒢 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    (((h_step_43054 F).2.1 _ _ (by exact_mod_cast h_step_52734)).trans hdisc)
    (fun j => by rw [(hc j).2]; exact (mul_le_mul_of_nonneg_right h_step_52734 (aux_sym_6339 _)).trans (hcj j))
    (fun l => by rw [(hx l).2]; exact Finset.single_le_sum (fun i _ => aux_sym_6339 (x i)) (Finset.mem_univ l))
    a b (by rw [aux_sym_6822]; exact_mod_cast hineq _ hlt)
  · have h_step_17829 : (fun i => z.val (X.T i)) = (fun i : S.T => x (.inl i)) ∘ aux_sym_1097 :=
      funext fun i => by rw [hT]; exact (hx _).2
    rw [h_step_17829, ← Function.iterate_succ_apply' G 5] at h_step_49645
    obtain ⟨H, hH, aux_sym_8921, h_step_43670, aux_sym_398⟩ := of_number_field_lem_25 aux_sym_1097 h_step_49645
    exact ⟨H, hH, aux_sym_8921.trans (aux_sym_3857 hG (by norm_num) le_rfl), h_step_43670, aux_sym_398⟩
  · exact aux_sym_3857 hG (by norm_num) hg'
  · have h1 : (g' : ℝ) ≤ G^[6] g' := by exact_mod_cast aux_sym_582 hG 6 g'
    nlinarith


theorem aux_lem_21387 : auxDef_3836 := by
  intro h_step_43054 h_step_39657 G G' hL h_step_4500 h_step_4604 h_step_14129 h_step_42658 hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT h_step_31185 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', aux_sym_1097, h_step_1663, h_step_40194, hSp, h_step_22640⟩ := h_step_14129 g σ ν F ρ S x v c hcard hρ hS hT h_step_31185
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (aux_lem_33075 (aux_lem_32634 G hG h_step_4500 g σ ν F S X c' x' c x h_step_40194 hSp hind)
      (aux_le_lem_6721 hL (by norm_num) g))
  obtain ⟨v', hT', hv', aux_sym_5952⟩ := aux_lem_6017 G hG h_step_4500 h_step_4604 g σ ν ρ S X c' x' hcard hρ h_step_40194 h_step_22640
    (aux_lem_20849 σ ν X.K F ρ x' x (aux_lem_1919 hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, aux_sym_1508, x₀, e, hFG, h_step_9515, h_step_4656⟩ := aux_lem_32366 aux_lem_6580 h_step_39657 σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, h_step_34634, h_step_53804, hrel⟩ :=
    aux_lem_21641 h_step_43054 G hG h_step_4500 hSR g σ ν S X c' x' v' aux_sym_1097 K₀ ι aux_sym_1508 x₀ e hcard h_step_1663 h_step_40194 hv' aux_sym_5952 hFG h_step_9515 h_step_4656
  rcases aux_sym_6244 G hG h_step_4500 h_step_42658 g σ ν S X c' x' 𝒢 h_step_40194 h_step_34634 F c x hSp with hE | ⟨z, h_step_50332, aux_sym_1439, hzx⟩
  · exact .inr (.inl (aux_lem_33075 hE (aux_le_lem_6721 hL (by norm_num) g)))
  have aux_sym_1515 := aux_lem_1401 aux_lem_6580 σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => h_step_50332 _ (h_step_53804 s l)
  have hle : G^[60] g' ≤ G' g' := aux_le_lem_6721 hL (by norm_num) g'
  refine .inr (.inr (of_number_field_lem_14 (hrel F g' r hg' hr z x v c h_step_50332 hzx aux_sym_1439 aux_sym_1515 hV ?_ ?_)
    (aux_le_lem_6721 hL (by norm_num) g)))
  · exact ((h_step_43054 F).2.1 _ _ hle).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (aux_sym_6339 _)).trans (hc j)

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
