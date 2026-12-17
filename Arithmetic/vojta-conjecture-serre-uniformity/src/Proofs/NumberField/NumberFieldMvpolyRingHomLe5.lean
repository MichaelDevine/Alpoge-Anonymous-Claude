module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_4157 NumberField Height MvPolynomial Module

namespace AuxNs6318

theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem aux_le_lem_10033 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 3 * b ≤ G b := by
  have h1 : 3 * b ≤ (b + 2) ^ 2 := by nlinarith
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 b))

theorem aux_le_lem_7166 {G G' : ℕ → ℕ} (hL : Lift G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) : G^[n] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (aux_sym_5016 hL.1) hn b).trans (hL.2 b)

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨aux_sym_8921, hsum⟩, aux_sym_398⟩ := hx
  exact ⟨H, hH, ⟨aux_sym_8921.trans hg, hsum.trans (Nat.pow_le_pow_right (by omega) hg)⟩, aux_sym_398⟩

theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp [MvPolynomial.support_one, Nat.one_le_two_pow]

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem aeval_of_mvpoly_lem_11 {ι A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : ι → A)
    (p : MvPolynomial ι ℤ) : φ (aeval v p) = aeval (fun l => φ (v l)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem aux_sym_6400 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [aux_sym_5167.V.AuxStruct13.val, hx]

theorem aux_lem_585 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hx', aux_sym_6400 z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

theorem aux_sym_10227 {ι K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {w : ι → K} (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  let v : ι → z.A := fun l => ⟨w l, hw l⟩
  have he : aeval w p = z.A.subtype (aeval v p) := by
    rw [aeval_of_mvpoly_lem_11]
    rfl
  refine ⟨he ▸ (aeval v p).2, ?_⟩
  have aux_sym_6589 : (fun l => z.val (w l)) = fun l => z.φ (v l) := funext fun l => aux_sym_6400 z (hw l)
  rw [aux_sym_6589, ← aeval_of_mvpoly_lem_11, aux_sym_6400 z (he ▸ (aeval v p).2)]
  congr 1
  exact Subtype.ext he

end AuxNs6318

open AuxNs6318 in
theorem aux_lem_5308 : AuxNs6318 := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw h_step_24276 hgen
  obtain ⟨h_step_29340, h_step_44439, hwa⟩ := hw
  have hq : ∀ f ∈ S, AuxNs6360 (G g) w f := fun f hf =>
    hS.2.2.2.2.1 E g ι w f ⟨h_step_29340, h_step_44439, hwa⟩ (h_step_24276.2 f hf) (hgen f hf)
  choose! num den hnd using hq
  have h_step_47354 : g ≤ G g := aux_sym_5016 hL.1 g
  have aux_sym_4939 : G g ≤ G' g := aux_le_lem_7166 hL (n := 1) (by omega) g
  have aux_sym_7803 : G (G g) ≤ G' g := aux_le_lem_7166 hL (n := 2) (by omega) g
  refine ⟨S ∪ Finset.univ.image w ∪ S.image fun f => (aeval w (den f))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · have h1 := Finset.card_union_le (S ∪ Finset.univ.image w) (S.image fun f => (aeval w (den f))⁻¹)
    have h2 := Finset.card_union_le S (Finset.univ.image w)
    have h3 : (Finset.univ.image w).card ≤ g := Finset.card_image_le.trans (by simpa using h_step_44439)
    have h4 : (S.image fun f => (aeval w (den f))⁻¹).card ≤ g := Finset.card_image_le.trans h_step_24276.1
    have h5 := aux_le_lem_10033 hL.1 g
    have aux_sym_10106 := h_step_24276.1
    omega
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (hx | ⟨l, rfl⟩) | ⟨f, hf, rfl⟩
    · exact aux_sym_10705 (h_step_47354.trans aux_sym_4939) (h_step_24276.2 x hx)
    · exact aux_sym_10705 (h_step_47354.trans aux_sym_4939) (hwa l)
    · obtain ⟨-, hb, aux_sym_8036, -⟩ := hnd f hf
      refine aux_sym_10705 aux_sym_7803 ((hS.2.1 E (G g) ι).1 w _ (fun l => aux_sym_10705 h_step_47354 (hwa l)) ?_)
      exact ⟨1, den f, aux_sym_413 _, hb, aux_sym_8036, by rw [map_one, mul_inv_cancel₀ aux_sym_8036]⟩
  · intro F _ _ z hz f hf
    have h_step_3140 : ∀ l, w l ∈ z.A := fun l => hz _ (by simp)
    have hfA : f ∈ z.A := hz _ (by simp [hf])
    have h_step_2835 : (aeval w (den f))⁻¹ ∈ z.A := hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
    obtain ⟨ha, hb, aux_sym_8036, heq⟩ := hnd f hf
    obtain ⟨h_step_11398, hbv⟩ := aux_sym_10227 z h_step_3140 (den f)
    obtain ⟨-, hav⟩ := aux_sym_10227 z h_step_3140 (num f)
    have aux_sym_3753 : z.val (aeval w (den f)) * z.val (aeval w (den f))⁻¹ = 1 := by
      rw [← aux_lem_585 z h_step_11398 h_step_2835, mul_inv_cancel₀ aux_sym_8036, aux_sym_6400 z z.A.one_mem]
      exact map_one z.φ
    have hne' : aeval (fun l => z.val (w l)) (den f) ≠ 0 := hbv ▸ left_ne_zero_of_mul_eq_one aux_sym_3753
    have heq' : aeval (fun l => z.val (w l)) (den f) * z.val f = aeval (fun l => z.val (w l)) (num f) := by
      rw [← hbv, ← hav, ← aux_lem_585 z h_step_11398 hfA, heq]
    have h_step_43670 := hQ (G g) F ι (fun l => z.val (w l)) (z.val f) ⟨num f, den f, ha, hb, hne', heq'⟩
    have hsum : 0 ≤ 1 + ∑ l, ht (z.val (w l)) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => aux_sym_6339 _)
    exact h_step_43670.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_7803) hsum)

end aux_sym_5167.V.aux_sym_7037.Field
