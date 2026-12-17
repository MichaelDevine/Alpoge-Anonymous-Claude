module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_4157 NumberField Height MvPolynomial Module

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private lemma aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma aux_le_lem_6326 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (Function.monotone_iterate_of_id_le (aux_sym_5016 hL.1) (by norm_num : 2 ≤ 99) b).trans (hL.2 b)

private lemma aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma aux_sym_10227 {ι K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_step_20475 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_step_20475 P : K) = aeval w P := comp_aeval_apply h_step_20475 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_step_20475 P) = aeval (fun l ↦ z.φ (h_step_20475 l)) P :=
    comp_aeval_apply h_step_20475 z.φ.toIntAlgHom P
  have aux_sym_6589 : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [AuxStruct13.val]
  refine ⟨h1 ▸ (aeval h_step_20475 P).2, ?_⟩
  rw [← h1, aux_sym_6589, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (aux_sym_6589 (h_step_20475 l)).symm)

private lemma aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [AuxStruct13.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma aux_lem_319 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  simp only [AuxStruct13.val, one_mem, dite_true, ← map_one z.φ]
  rfl

theorem aux_lem_5308 : AuxNs6318 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw h_step_24276 h_step_24194
  have hq : ∀ f ∈ S, AuxNs6360 (G g) w f := fun f hf ↦
    hS.2.2.2.2.1 E g ι w f hw (h_step_24276.2 f hf) (h_step_24194 f hf)
  choose a b ha hb aux_sym_989 hab using hq
  let d : S → E.K := fun f ↦ (aeval w (b f.1 f.2))⁻¹
  refine ⟨Finset.univ.image w ∪ S.attach.image d, ⟨?_, ?_⟩, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.univ) (f := w)
    have h2 := Finset.card_image_le (s := S.attach) (f := d)
    rw [Finset.card_univ] at h1
    rw [Finset.card_attach] at h2
    have h3 : g + g ≤ (g + 2) ^ (g + 2) :=
      calc g + g ≤ (g + 2) ^ 2 := by nlinarith
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hL.1.2 g
    have h5 := aux_sym_5016 hL.1 (G g)
    have aux_sym_10106 := aux_le_lem_6326 hL g
    have h7 := hw.2.1
    have h_step_21241 := h_step_24276.1
    omega
  · have hg : g ≤ G' g := (aux_sym_5016 hL.1 g).trans ((aux_sym_5016 hL.1 _).trans (aux_le_lem_6326 hL g))
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach]
    rintro x (⟨l, rfl⟩ | ⟨f, rfl⟩)
    · exact aux_sym_10705 hg (hw.2.2 l)
    · refine aux_sym_10705 (aux_le_lem_6326 hL g) ((hS.2.1 E (G g) ι).1 w (d f)
        (fun l ↦ aux_sym_10705 (aux_sym_5016 hL.1 g) (hw.2.2 l)) ⟨1, b f.1 f.2, aux_sym_413 _,
          hb f.1 f.2, aux_sym_989 f.1 f.2, ?_⟩)
      rw [mul_inv_cancel₀ (aux_sym_989 f.1 f.2), map_one]
  · intro F _ _ z hz f hf
    have h_step_3140 : ∀ l, w l ∈ z.A := fun l ↦
      hz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ l)))
    have h_step_8017 : d ⟨f, hf⟩ ∈ z.A :=
      hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_attach S ⟨f, hf⟩)))
    obtain ⟨h_step_43564, hav⟩ := aux_sym_10227 z w h_step_3140 (a f hf)
    obtain ⟨h_step_11398, hbv⟩ := aux_sym_10227 z w h_step_3140 (b f hf)
    have hfeq : f = aeval w (a f hf) * d ⟨f, hf⟩ :=
      (eq_mul_inv_iff_mul_eq₀ (aux_sym_989 f hf)).2 (by rw [mul_comm]; exact hab f hf)
    have hfA : f ∈ z.A := hfeq ▸ mul_mem h_step_43564 h_step_8017
    have aux_sym_8036 : aeval (fun l ↦ z.val (w l)) (b f hf) ≠ 0 := by
      intro h0
      have h := aux_lem_585 z h_step_11398 h_step_8017
      rw [mul_inv_cancel₀ (aux_sym_989 f hf), aux_lem_319, hbv, h0, zero_mul] at h
      exact one_ne_zero h
    have hquot : AuxNs6360 (G g) (fun l ↦ z.val (w l)) (z.val f) :=
      ⟨a f hf, b f hf, ha f hf, hb f hf, aux_sym_8036, by rw [← hbv, ← hav, ← aux_lem_585 z h_step_11398 hfA, hab f hf]⟩
    refine (hQ (G g) F ι _ _ hquot).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact_mod_cast aux_le_lem_6326 hL g
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ ↦ aux_sym_6339 _)

end aux_sym_5167.V.aux_sym_7037.Field
