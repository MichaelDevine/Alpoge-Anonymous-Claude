module
public import Proofs.NumberField.NumberFieldDerivationMvpolyDefs
public import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4994.AuxNs409
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : AuxNs409 r p γ K)

def aux_decl_644 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[40] g

abbrev auxDef_4064 : Type := Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1))

open Classical in
def aux_sym_2469 (aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Finset K :=
  Finset.univ.image X.W ∪ Finset.univ.image (fun i => (X.W i)⁻¹) ∪
    Finset.univ.image (fun β : X.auxDef_4064 => aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 β.1 β.2.1 β.2.2)) ∪
    Finset.univ.image X.f ∪ {(X.f none)⁻¹}

def aux_decl_58 (hX : X.AuxNs327 g) (aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin ((X.aux_sym_352 hX aux_sym_1508).n + 1) → (X.aux_sym_352 hX aux_sym_1508).K :=
  Fin.cons 1 fun i => Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none)
    ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

section Helpers
variable {X} {G : ℕ → ℕ}

private abbrev auxDef_4941 (hX : X.AuxNs327 g) : AuxNs1828 := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩

private theorem aux_eq_lem_12141 (a : X.U ⊕ X.T) : X.v a = X.W (Sum.map Subtype.val Subtype.val a) := by
  cases a <;> rfl

private theorem card_le_lem_185 (hX : X.AuxNs327 g) : Fintype.card (X.U ⊕ X.T) ≤ g := by
  have h1 := hX.card_le
  have h2 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

private theorem card_le_lem_176 (hX : X.AuxNs327 g) : Fintype.card X.T ≤ g := by
  have h1 := hX.card_le
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_coe]
  omega

private theorem card_le_lem_104 (hX : X.AuxNs327 g) : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
  have := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem aux_lem_1772 (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) {x : K}
    (h : aux_sym_9536 (G^[i] g) X.v x) : aux_sym_9536 (G^[j] g) X.v x :=
  aux_sym_9536.mono (hG.aux_sym_3857 hij le_rfl) h

private theorem aux_lem_4448 (hG : aux_sym_8606 G) (hX : X.AuxNs327 g) (k : ℕ) (i : γ ⊕ Fin (r + 1)) :
    aux_sym_9536 (G^[k] g) X.v (X.W i) :=
  aux_lem_1772 hG (Nat.zero_le k) (hX.size i)

private theorem aux_lem_27905 (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    aux_sym_9536 (G^[1] g) X.v (m : K) :=
  (hL.1 (auxDef_4941 hX) g _ _ (hX.size (.inr X.o)) (hX.size (.inr X.o))).2.2.2.2.2 m hm

private theorem aux_lem_20994 (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) {x : K} (hx : x = 0 ∨ x = 1) :
    aux_sym_9536 (G^[1] g) X.v x := by
  rcases hx with rfl | rfl
  · simpa using aux_lem_27905 hL hX 0 (by simp)
  · simpa using aux_lem_27905 hL hX 1 (by simpa using Nat.one_le_two_pow)

private theorem aux_lem_3511 (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) {k : ℕ} {x y : K}
    (hx : aux_sym_9536 (G^[k] g) X.v x) (hy : aux_sym_9536 (G^[k] g) X.v y) :
    aux_sym_9536 (G^[k + 1] g) X.v (x + y) ∧ aux_sym_9536 (G^[k + 1] g) X.v (x * y) ∧
      aux_sym_9536 (G^[k + 1] g) X.v x⁻¹ := by
  obtain ⟨h1, h2, -, h4, -⟩ := hL.1 (auxDef_4941 hX) _ x y hx hy
  rw [Function.iterate_succ_apply']
  exact ⟨h1, h2, h4⟩

private theorem det_of_matrix_card_lem_2 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) {ι : Type} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (M : Matrix ι ι K) (hc : Fintype.card ι ≤ g)
    (hM : ∀ i j, aux_sym_9536 (G^[k] g) X.v (M i j)) : aux_sym_9536 (G^[k + 1] g) X.v M.det := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (auxDef_4941 hX) _ ι).2 M (hc.trans (hG.aux_sym_582 k g)) hM

private theorem aux_lem_29808 (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) {ι : Type} {k : ℕ} (w : ι → K) {x : K}
    (hw : ∀ l, aux_sym_9536 (G^[k] g) X.v (w l)) (hx : AuxNs6360 (G^[k] g) w x) :
    aux_sym_9536 (G^[k + 1] g) X.v x := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (auxDef_4941 hX) _ ι).1 w x hw hx

private theorem aux_lem_23960 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) (D : Derivation ℚ K K)
    (hD : ∀ a, D (X.v a) = 0 ∨ D (X.v a) = 1) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : aux_sym_9536 (G^[k] g) X.v x) : aux_sym_9536 (G^[k + 1] g) X.v (D x) := by
  have hg : g ≤ G^[k] g := hG.aux_sym_582 k g
  have aux_sym_9871 : (auxDef_4941 hX).AuxStruct302 (G^[k] g) fun a => D ((auxDef_4941 hX).y a) :=
    ⟨(card_le_lem_185 hX).trans hg, (card_le_lem_185 hX).trans hg,
      fun a => aux_lem_1772 hG hk (aux_lem_20994 hL hX (hD a))⟩
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.2.2.2.1 (auxDef_4941 hX) _ D x aux_sym_9871 hx

private theorem aux_lem_11302 (hX : X.AuxNs327 g) (t : X.T) (a : X.U ⊕ X.T) : X.D t (X.v a) = 0 ∨ X.D t (X.v a) = 1 := by
  rcases a with j | t'
  · exact Or.inl ((hX.dual t).1 j)
  · change X.D t (X.auxDef_261 t') = 0 ∨ X.D t (X.auxDef_261 t') = 1
    rw [(hX.dual t).2 t']
    split_ifs <;> simp

private theorem of_derivation_lem_207 (hX : X.AuxNs327 g) {aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (aux_sym_2511 : X.auxDef_13547 aux_sym_1508)
    (a c : X.U ⊕ X.T) : aux_sym_1508 a (X.v c) = 0 ∨ aux_sym_1508 a (X.v c) = 1 := by
  rcases a with j | t
  · rw [aux_sym_2511.1 j c]
    split_ifs <;> simp
  · rw [aux_sym_2511.2 t]
    exact aux_lem_11302 hX t c

private theorem aux_lem_755 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) (b l : Fin (r + 1)) :
    aux_sym_9536 (G^[2] g) X.v (X.aux_sym_177 b l) := by
  have hb : aux_sym_9536 (G^[1] g) X.v (X.W (.inr b))⁻¹ :=
    (aux_lem_3511 hL hX (aux_lem_4448 hG hX 0 (.inr b)) (aux_lem_4448 hG hX 0 (.inr b))).2.2
  rw [aux_sym_177, div_eq_mul_inv]
  exact (aux_lem_3511 hL hX (aux_lem_4448 hG hX 1 (.inr l)) hb).2.1

private theorem aux_lem_15820 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : aux_sym_9536 (G^[3] g) X.v (X.aux_sym_2394 b ε l) := by
  have h1 : aux_sym_9536 (G^[2] g) X.v 1 :=
    aux_lem_1772 hG (show 1 ≤ 2 by norm_num) (aux_lem_20994 hL hX (Or.inr rfl))
  unfold aux_sym_2394
  split_ifs
  · exact (aux_lem_3511 hL hX h1 (aux_lem_755 hG hL hX b l)).1
  · exact aux_lem_1772 hG (show 2 ≤ 3 by norm_num) (aux_lem_755 hG hL hX b l)

private theorem aux_lem_28020 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    aux_sym_9536 (G^[3] g) X.v (X.aux_sym_288 b ε φ a) := by
  rcases a with j | t
  · exact aux_lem_4448 hG hX 3 _
  · exact aux_lem_15820 hG hL hX b ε _

private theorem of_derivation_lem_275 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g)
    {aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (aux_sym_2511 : X.auxDef_13547 aux_sym_1508) {inst : DecidableEq (X.U ⊕ X.T)}
    (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    aux_sym_9536 (G^[6] g) X.v (aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 b ε φ)) := by
  have h_step_1308 : ∀ a i, aux_sym_9536 (G^[5] g) X.v (aux_sym_1508 a (X.aux_sym_288 b ε φ i) / X.aux_sym_288 b ε φ i) := by
    intro a i
    have hu := aux_lem_28020 hG hL hX b ε φ i
    have hd := aux_lem_23960 hG hL hX (aux_sym_1508 a) (of_derivation_lem_207 hX aux_sym_2511 a) (show 1 ≤ 3 by norm_num) hu
    have hi := (aux_lem_3511 hL hX hu hu).2.2
    rw [div_eq_mul_inv]
    exact (aux_lem_3511 hL hX hd hi).2.1
  unfold aux_sym_5167.V.aux_sym_7846
  exact det_of_matrix_card_lem_2 hG hL hX _ (card_le_lem_185 hX) fun a i => h_step_1308 a i

private theorem aux_lem_12807 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) (i : Fin p) (t : X.T) :
    aux_sym_9536 (G^[3] g) X.v (X.aux_decl_88 i t) := by
  have hD : ∀ l, aux_sym_9536 (G^[2] g) X.v (X.D t (X.auxDef_261 l)) := fun l =>
    aux_lem_23960 hG hL hX (X.D t) (aux_lem_11302 hX t) le_rfl (aux_lem_4448 hG hX 1 (.inr l))
  refine aux_lem_29808 (k := 2) hL hX (Sum.elim X.W fun l => X.D t (X.auxDef_261 l)) ?_ ?_
  · rintro (j | l)
    · exact aux_lem_4448 hG hX 2 j
    · exact hD l
  refine ⟨∑ l, rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l), 1, ?_, aux_sym_413 _, by simp, ?_⟩
  · have hb : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), aux_sym_388 (g + 1)
        (rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l) :
          MvPolynomial ((γ ⊕ Fin (r + 1)) ⊕ Fin (r + 1)) ℤ) :=
      fun l _ => ((hX.bounded i X.o l).rename Sum.inl).mul (mvpoly_lem_226 _)
    refine (aux_sym_388.aux_sym_39 _ _ hb).mono ?_
    have h1 := hX.card_le
    have h2 : g + g ≤ G^[1] g := hG.aux_sym_266 (i := 0) le_rfl le_rfl
    have h3 : 1 ≤ G^[1] g := by have := hG.aux_sym_582 1 g; omega
    have h4 : g + g + 1 ≤ G^[2] g := hG.aux_sym_266 (i := 1) h2 h3
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · simp [aux_decl_88, aeval_rename, map_sum]

private theorem of_option_lem_23 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) (s : Option X.T) :
    aux_sym_9536 (G^[4] g) X.v (X.f s) :=
  det_of_matrix_card_lem_2 hG hL hX _ (card_le_lem_176 hX) fun t t' => aux_lem_12807 hG hL hX _ _

private theorem of_card_lem_59 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g)
    (b : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1)) : aux_sym_9536 (G^[1] g) X.v (X.aux_sym_313 b) := by
  induction b using Fin.cases with
  | zero => exact aux_lem_20994 hL hX (Or.inr (by simp [AuxNs6077.cardDef_55]))
  | succ b =>
    show aux_sym_9536 _ _ (AuxNs6077.cardDef_55 X.W b.succ)
    rw [AuxNs6077.cardDef_55, Fin.cons_succ]
    unfold AuxNs6077.auxDef_271
    split_ifs
    · exact aux_lem_20994 hL hX (Or.inr rfl)
    · exact aux_lem_4448 hG hX 1 _

private theorem aux_lem_1963 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : aux_sym_9536 (G^[k] g) X.v x) : AuxNs6360 (G^[k + 1] g) X.aux_sym_313 x := by
  have hlt : g < G^[1] g := hG.aux_sym_117 g
  have h_step_28776 : G^[1] g ≤ G^[k] g := hG.aux_sym_3857 hk le_rfl
  have aux_sym_9871 : (auxDef_4941 hX).AuxStruct302 (G^[k] g) X.aux_sym_313 :=
    ⟨(card_le_lem_185 hX).trans (hG.aux_sym_582 k g), by have := card_le_lem_104 hX; simp only [Fintype.card_fin]; omega,
      fun b => aux_lem_1772 hG hk (of_card_lem_59 hG hL hX b)⟩
  have htop : IntermediateField.adjoin ℚ (Set.range X.aux_sym_313) = ⊤ :=
    (AuxNs6077.intermediate_field_eq_lem_36 X.W).trans hX.aux_sym_6354
  have hmem : x ∈ gen X.aux_sym_313 := by
    show x ∈ IntermediateField.adjoin ℚ (Set.range X.aux_sym_313)
    rw [htop]
    exact IntermediateField.mem_top
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.1 (auxDef_4941 hX) _ _ X.aux_sym_313 x aux_sym_9871 hx hmem

private theorem aux_eq_lem_10151 (hX : X.AuxNs327 g) (a : X.U ⊕ X.T) : X.aux_sym_313 (X.index a) = X.v a := by
  have h0 : X.v a ≠ 0 := hX.indep.ne_zero a
  rw [aux_eq_lem_12141] at h0 ⊢
  simp [index, AuxNs6077.cardDef_55, AuxNs6077.auxDef_271, h0]

private theorem aux_lem_27749 {τ τ' : Type} (e : τ ≃ τ') {y : τ → K} {x : K} {m : ℕ}
    (h : aux_sym_9536 m y x) : aux_sym_9536 m (y ∘ e.symm) x := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => h_step_8519 ?_, h_step_53716.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.injective) (by rw [h0, map_zero])
  · have hc : (fun o : Option τ' => o.elim x (y ∘ e.symm)) ∘ Option.map e = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hc]
    exact hH

private theorem card_le_lem_112 (hG : aux_sym_8606 G) (hX : X.AuxNs327 g) : Fintype.card X.auxDef_4064 ≤ G^[3] g := by
  have h1 := hX.card_le
  have hT : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  have hg : 1 ≤ g := by omega
  have hr : r + 1 ≤ g := by omega
  have hgg : g ^ g ≤ G^[1] g := hG.aux_sym_32 (i := 0) le_rfl le_rfl
  have aux_sym_5406 : (r + 1) ^ X.T.card ≤ G^[1] g :=
    (Nat.pow_le_pow_left hr _).trans ((Nat.pow_le_pow_right hg (hT.trans hr)).trans hgg)
  have h2g : 2 ^ g ≤ G^[1] g := hG.aux_sym_1341 (i := 0) le_rfl
  have htwo : 2 ^ (r + 1) ≤ G^[1] g := (Nat.pow_le_pow_right (by norm_num) hr).trans h2g
  have aux_sym_8200 : 2 ^ (r + 1) * (r + 1) ^ X.T.card ≤ G^[2] g := hG.aux_sym_351 htwo aux_sym_5406
  have aux_sym_4352 : r + 1 ≤ G^[2] g := hr.trans (hG.aux_sym_582 2 g)
  have hc : Fintype.card X.auxDef_4064 = (r + 1) * (2 ^ (r + 1) * (r + 1) ^ X.T.card) := by
    simp [auxDef_4064, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hc]
  exact hG.aux_sym_351 aux_sym_4352 aux_sym_8200

private theorem finset_card_le_lem_4 {α ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {inst : DecidableEq α} (f₁ : ι₁ → α) (f₂ : ι₂ → α) (f₃ : ι₃ → α) (f₄ : ι₄ → α) (e : α) :
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄ ∪ {e}).card ≤
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ + 1 := by
  have c1 := Finset.card_union_le
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄) {e}
  have c2 := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃)
    (Finset.univ.image f₄)
  have aux_sym_10146 := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂) (Finset.univ.image f₃)
  have aux_sym_10046 := Finset.card_union_le (Finset.univ.image f₁) (Finset.univ.image f₂)
  have d1 := Finset.card_image_le (s := Finset.univ) (f := f₁)
  have d2 := Finset.card_image_le (s := Finset.univ) (f := f₂)
  have d3 := Finset.card_image_le (s := Finset.univ) (f := f₃)
  have aux_sym_5663 := Finset.card_image_le (s := Finset.univ) (f := f₄)
  simp only [Finset.card_singleton, Finset.card_univ] at c1 d1 d2 d3 aux_sym_5663
  omega

end Helpers

variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hX : X.AuxNs327 g)
  {aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (aux_sym_2511 : X.auxDef_13547 aux_sym_1508)
include hG hL hX aux_sym_2511

theorem aux_lem_19171 : Field.AuxNs1384 (aux_decl_644 G g) X.v (X.aux_sym_2469 aux_sym_1508) := by
  have h_step_31637 : ∀ {k}, k ≤ 40 → G^[k] g ≤ aux_decl_644 G g := fun hk => hG.aux_sym_3857 hk le_rfl
  refine And.intro ?_ fun x hx => aux_sym_9536.mono (h_step_31637 (show 6 ≤ 40 by norm_num)) ?_
  · have hF := card_le_lem_112 hG hX
    have hV := card_le_lem_104 hX
    have hT := card_le_lem_176 hX
    have hg3 : g + 1 ≤ G^[3] g := by have : g < G^[1] g := hG.aux_sym_117 g; have := hG.aux_sym_3857 (show 1 ≤ 3 by norm_num) (le_refl g); omega
    have h5 : 5 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.aux_le_lem_4309 g) (show 2 ≤ 3 by norm_num))
    have hm : 5 * G^[3] g ≤ G^[4] g := hG.aux_sym_351 h5 le_rfl
    have hc : (X.aux_sym_2469 aux_sym_1508).card ≤ Fintype.card (γ ⊕ Fin (r + 1)) + Fintype.card (γ ⊕ Fin (r + 1)) +
        Fintype.card X.auxDef_4064 + Fintype.card (Option X.T) + 1 := finset_card_le_lem_4 X.W (fun i => (X.W i)⁻¹)
      (fun β : X.auxDef_4064 => aux_sym_5167.V.aux_sym_7846 (fun a => aux_sym_1508 a) (X.aux_sym_288 β.1 β.2.1 β.2.2)) X.f (X.f none)⁻¹
    simp only [Fintype.card_option] at hc
    refine hc.trans (le_trans ?_ (h_step_31637 (show 4 ≤ 40 by norm_num)))
    omega
  · simp only [aux_sym_2469, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, rfl⟩) | ⟨s, rfl⟩) | rfl
    · exact aux_lem_4448 hG hX 6 i
    · exact aux_lem_1772 hG (show 1 ≤ 6 by norm_num)
        (aux_lem_3511 hL hX (aux_lem_4448 hG hX 0 i) (aux_lem_4448 hG hX 0 i)).2.2
    · exact of_derivation_lem_275 hG hL hX aux_sym_2511 _ _ _
    · exact aux_lem_1772 hG (show 4 ≤ 6 by norm_num) (of_option_lem_23 hG hL hX s)
    · exact aux_lem_1772 hG (show 5 ≤ 6 by norm_num)
        (aux_lem_3511 hL hX (of_option_lem_23 hG hL hX none) (of_option_lem_23 hG hL hX none)).2.2

theorem aux_lem_10655 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1))
    (i : Fin (X.aux_sym_352 hX aux_sym_1508).n) : AuxNs6360 (aux_decl_644 G g) (X.aux_sym_352 hX aux_sym_1508).x (X.auxDef_6562 hX aux_sym_1508 b ε φ i) :=
  AuxNs6360.mono (hG.aux_sym_3857 (show 4 ≤ 40 by norm_num) le_rfl)
    (aux_lem_1963 hG hL hX (show 1 ≤ 3 by norm_num) (aux_lem_28020 hG hL hX b ε φ _))

theorem aux_lem_25910 : auxDef_4018 (aux_decl_644 G g) (X.aux_sym_352 hX aux_sym_1508) (X.auxDef_812 hX aux_sym_1508) := by
  have hx : (X.aux_sym_352 hX aux_sym_1508).x ∘ X.auxDef_812 hX aux_sym_1508 = X.v ∘ (Fintype.equivFin (X.U ⊕ X.T)).symm :=
    funext fun i => aux_eq_lem_10151 hX _
  have h_step_26937 : G^[1] g ≤ aux_decl_644 G g := hG.aux_sym_3857 (show 1 ≤ 40 by norm_num) le_rfl
  refine And.intro ?_ (And.intro ?_ (And.intro (fun b => ?_) fun _ => aux_sym_413 _))
  · show Fintype.card (γ ⊕ Fin (r + 1)) + 1 ≤ aux_decl_644 G g
    have := card_le_lem_104 hX
    have : g < G^[1] g := hG.aux_sym_117 g
    omega
  · rw [hx]
    exact hX.indep.comp _ (Fintype.equivFin _).symm.injective
  · rw [hx]
    exact aux_lem_27749 _ (aux_sym_9536.mono h_step_26937 (of_card_lem_59 hG hL hX b))

theorem aux_lem_11542 (i : Fin ((X.aux_sym_352 hX aux_sym_1508).n + 1)) :
    AuxNs6360 (aux_decl_644 G g) (X.aux_sym_352 hX aux_sym_1508).x (X.aux_decl_58 hX aux_sym_1508 i / X.aux_decl_58 hX aux_sym_1508 0) := by
  have h0 : X.aux_decl_58 hX aux_sym_1508 0 = 1 := by simp [aux_decl_58]
  rw [h0, div_one]
  refine AuxNs6360.mono (hG.aux_sym_3857 (show 7 ≤ 40 by norm_num) le_rfl)
    (aux_lem_1963 hG hL hX (show 1 ≤ 6 by norm_num) ?_)
  induction i using Fin.cases with
  | zero => exact aux_lem_1772 hG (show 1 ≤ 6 by norm_num) (aux_lem_20994 hL hX (Or.inr h0))
  | succ i =>
    simp only [aux_decl_58, Fin.cons_succ]
    generalize (Fintype.equivFin (X.U ⊕ X.T)).symm i = a
    rcases a with j | s
    · exact aux_lem_4448 hG hX 6 _
    · show aux_sym_9536 _ _ (X.f (some s) / X.f none)
      have hi := (aux_lem_3511 hL hX (of_option_lem_23 hG hL hX none) (of_option_lem_23 hG hL hX none)).2.2
      rw [div_eq_mul_inv]
      exact (aux_lem_3511 hL hX (aux_lem_1772 hG (show 4 ≤ 5 by norm_num) (of_option_lem_23 hG hL hX (some s))) hi).2.1

theorem card_le_lem_59 : Fintype.card X.auxDef_4064 ≤ aux_decl_644 G g :=
  (card_le_lem_112 hG hX).trans (hG.aux_sym_3857 (show 3 ≤ 40 by norm_num) le_rfl)

end AuxNs3019.AuxNs3294.AuxNs4994.AuxNs409
