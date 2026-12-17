import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly130

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs6086

open MvPolynomial V.aux_sym_956

abbrev auxDef_282 : Type := (ℕ × AuxNs44 × List AuxNs44 × List AuxNs44) × ℕ

def trunc (N : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ := if i < N + 1 then x i else 0

def AuxStruct121 (a : auxDef_282) (x : ℕ → ℂ) : Prop :=
  (a.1.2.1.val fun _ => x 0) = 0 ∧ (∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0) ∧
    (∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0) ∧ x (a.2 + 1) = 1

theorem aux_lem_23198 (hDL : RingHomComplexComputableStruct) (h_step_43054 : MatrixDetComputableStruct) : AuxNs344 AuxStruct121 := by
  have hb : ComputablePred fun p : (auxDef_282 × AuxNs44) × ℕ => p.2 < p.1.1.1.1 + 1 :=
    lt_of_computable_lem_5 Computable.snd
      (Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have aux_sym_6778 : aux_sym_170 fun (p : (auxDef_282 × AuxNs44) × ℕ) x => trunc p.1.1.1.1 x p.2 :=
    aux_lem_3520 (h_step_43054.ite hb (h_step_43054.var Computable.snd) (h_step_43054.int (f := fun _ => (0 : ℤ)) (Computable.const 0)))
      fun p x => by simp [trunc]
  have aux_sym_6589 : aux_sym_170 fun (q : auxDef_282 × AuxNs44) x => q.2.val (trunc q.1.1.1 x) :=
    aux_lem_3520 (h_step_43054.val (c := Prod.snd) Computable.snd aux_sym_6778) fun q x => rfl
  have h0 := h_step_43054.eq aux_sym_6589 (h_step_43054.int (f := fun _ => (0 : ℤ)) (Computable.const 0))
  have hG : AuxNs344 fun (a : auxDef_282) x => ∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0 :=
    of_complex_lem_615 (hDL.all h0.1 (l := fun a : auxDef_282 => a.1.2.2.1)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hH : AuxNs344 fun (a : auxDef_282) x => ∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0 :=
    of_complex_lem_615 (hDL.any h0.2 (l := fun a : auxDef_282 => a.1.2.2.2)
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hw : AuxNs344 fun (a : auxDef_282) x => (a.1.2.1.val fun _ => x 0) = 0 :=
    of_complex_lem_615 (h_step_43054.eq (h_step_43054.val (c := fun a : auxDef_282 => a.1.2.1)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (h_step_43054.var (f := fun _ : auxDef_282 × ℕ => 0) (Computable.const 0)))
      (h_step_43054.int (f := fun _ : auxDef_282 => (0 : ℤ)) (Computable.const 0))).1 fun a x => by simp
  have h1 : AuxNs344 fun (a : auxDef_282) x => x (a.2 + 1) = 1 :=
    of_complex_lem_615 (h_step_43054.eq (h_step_43054.var (f := fun a : auxDef_282 => a.2 + 1) (Computable.succ.comp Computable.snd))
      (h_step_43054.int (f := fun _ : auxDef_282 => (1 : ℤ)) (Computable.const 1))).1 fun a x => by simp
  exact of_complex_lem_615 (hDL.and hw (hDL.and hG (hDL.and hH h1))) fun a x => Iff.rfl

variable {N : ℕ} {w : AuxNs44} {G H : List AuxNs44} {θ : ℂ}

theorem eq_of_complex_lem_378 {x : ℕ → ℂ} : trunc N x = aux_sym_283 (x 0) (fun j : Fin N => x (j + 1)) := by
  funext i
  cases i with
  | zero => simp [trunc]
  | succ j =>
    rw [aux_lt_lem_300, trunc]
    by_cases h : j < N
    · simp [h]
    · simp [h]

def aux_decl_80 (θ : ℂ) (N : ℕ) (c : AuxNs44) : MvPolynomial (Fin N) (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
  c.val (aux_sym_283 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X)

theorem aeval_lem_67 (c : AuxNs44) (z : Fin N → ℂ) : aeval z (aux_decl_80 θ N c) = c.val (aux_sym_283 θ z) := by
  have h := aux_eq_lem_13763 (aeval z).toRingHom (aux_sym_283 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X) c
  have e : (aeval z).toRingHom ∘ aux_sym_283 (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X = aux_sym_283 θ z := by
    funext i
    rw [Function.comp_apply, aux_eq_lem_221 _ (map_zero _)]
    congr 1
    · simp
    · funext j; simp
  rw [aux_decl_80, ← e, ← h]
  rfl

theorem sum_lem_207 (c : AuxNs44) (z : Fin N → ℂ) : c.val (aux_sym_283 θ z) =
    ∑ a ∈ Finset.range ((aux_decl_80 θ N c).totalDegree + 1), aeval z (homogeneousComponent a (aux_decl_80 θ N c)) := by
  rw [← aeval_lem_67, ← map_sum, sum_homogeneousComponent]

theorem aeval_eq_zero_of_complex_lem_2 (hG : ∀ c : ℂ, ∀ y ∈ zerosOf_2 θ N G, c • y ∈ zerosOf_2 θ N G) {c : AuxNs44} (hc : c ∈ G)
    {z : Fin N → ℂ} (hz : z ∈ zerosOf_2 θ N G) (a : ℕ) : aeval z (homogeneousComponent a (aux_decl_80 θ N c)) = 0 :=
  aeval_eq_zero_of_mvpoly_lem (fun s => by rw [aeval_lem_67]; exact hG s z hz c hc) a

theorem of_poly_complex_lem_30 (h_step_52494 : numberFieldRingHomDef_3) (hPG : intermediateFieldNumberFieldMvpolyDef_22)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ zerosOf_2 θ N G, c • y ∈ zerosOf_2 θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ zerosOf_2 θ N H, c • y ∈ zerosOf_2 θ N H)
    (hyp : AuxNs5459.HyperbolicModuloInternal (zerosOf_2 θ N G \ {0}) (zerosOf_2 θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : AuxStruct121 ((N, w, G, H), b) x) (hx0 : x 0 = θ) : AuxNs1889 (aux_decl_864 (N + 1) x) := by
  set y : Fin N → ℂ := fun j => x (j + 1) with hy
  have aux_sym_6778 : trunc N x = aux_sym_283 θ y := by rw [eq_of_complex_lem_378, hx0]
  obtain ⟨-, h_step_50430, ⟨c, h_step_39626, h_step_52055⟩, hxb⟩ := hx
  dsimp only at h_step_50430 h_step_52055 h_step_39626
  rw [aux_sym_6778] at h_step_50430 h_step_52055
  have hint : IsIntegral ℚ θ :=
    (show IsAlgebraic ℚ θ from ⟨_, hw.ne_zero, by rw [aeval_eq_lem_17]; exact hθ⟩).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) := ⟨⟩
  have h_step_55440 : y ∈ zerosOf_2 θ N G := h_step_50430
  obtain ⟨e, he⟩ : ∃ e, aeval y (homogeneousComponent e (aux_decl_80 θ N c)) ≠ 0 := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    exact h_step_52055 (by rw [sum_lem_207]; exact Finset.sum_eq_zero fun a _ => aux_sym_8036 a)
  have hgen := hPG (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) N (zerosOf_2 θ N G \ {0}) (zerosOf_2 θ N H) y ⟨b, hb⟩ e
    (homogeneousComponent e (aux_decl_80 θ N c)) hyp hxb (fun z h_step_18726 hz => ⟨fun c' hc' => by
      show c'.val (aux_sym_283 θ z) = 0
      rw [sum_lem_207]
      exact Finset.sum_eq_zero fun a _ =>
        hz a _ (homogeneousComponent_isHomogeneous a _) (aeval_eq_zero_of_complex_lem_2 hG hc' h_step_55440 a), h_step_18726⟩)
    (homogeneousComponent_isHomogeneous e _) (fun z hz => aeval_eq_zero_of_complex_lem_2 hH h_step_39626 hz e) he
  have h_step_5657 : x '' Set.Iio (N + 1) = {θ} ∪ Set.range y := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl hx0
      | succ j => exact Or.inr ⟨⟨j, by have := Set.mem_Iio.mp hi; omega⟩, rfl⟩
    · rintro (h | ⟨j, rfl⟩)
      · exact ⟨0, Set.mem_Iio.mpr (Nat.succ_pos N), hx0.trans (Set.mem_singleton_iff.mp h).symm⟩
      · exact ⟨j + 1, Set.mem_Iio.mpr (by omega), rfl⟩
  have e1 : (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (Set.range y)).restrictScalars ℚ =
      aux_decl_864 (N + 1) x := by
    rw [IntermediateField.adjoin_adjoin_left, aux_decl_864, h_step_5657]
  exact h_step_52494.2 _ _ (IntermediateField.equivOfEq e1).toRingEquiv hgen

theorem of_poly_complex_lem_11 (h_step_52494 : numberFieldRingHomDef_3) (hPG : intermediateFieldNumberFieldMvpolyDef_22) (hDL : RingHomComplexComputableStruct) (h_step_43054 : MatrixDetComputableStruct)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ zerosOf_2 θ N G, c • y ∈ zerosOf_2 θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ zerosOf_2 θ N H, c • y ∈ zerosOf_2 θ N H)
    (hyp : AuxNs5459.HyperbolicModuloInternal (zerosOf_2 θ N G \ {0}) (zerosOf_2 θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : AuxStruct121 ((N, w, G, H), b) x) : AuxNs1889 (aux_decl_864 (N + 1) x) := by
  obtain ⟨σ, hσ⟩ := aux_lem_28708 hw (by rw [aeval_eq_lem_17]; exact hx.1) (by rw [aeval_eq_lem_17]; exact hθ)
  have hx' : AuxStruct121 ((N, w, G, H), b) (σ.toRingHom ∘ x) := (hDL.map (aux_lem_23198 hDL h_step_43054)) _ x σ.toRingHom hx
  have key := of_poly_complex_lem_30 h_step_52494 hPG hw hθ hG hH hyp hb hx' (by simp [hσ])
  have e : aux_decl_864 (N + 1) (σ.toRingHom ∘ x) = (aux_decl_864 (N + 1) x).map σ.toRingHom.toRatAlgHom := by
    simp only [aux_decl_864, IntermediateField.adjoin_map, Set.image_comp]
    rfl
  exact h_step_52494.2 _ _ ((IntermediateField.equivOfEq e).trans
    (IntermediateField.equivMap (aux_decl_864 (N + 1) x) σ.toRingHom.toRatAlgHom).symm).toRingEquiv key

end aux_sym_5167.AuxNs5782.AuxNs6086
