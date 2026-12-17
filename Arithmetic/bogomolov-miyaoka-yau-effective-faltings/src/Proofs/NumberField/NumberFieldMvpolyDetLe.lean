import Proofs.NumberField.NumberFieldMvpolySubfield
import Proofs.NumberField.NumberFieldMvpolyLog6

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_10705)

private theorem aux_sym_6339 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_lem_32119 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : AuxNs32.AuxNs2804 G) : AuxNs32.AuxNs2804 G' := by
  intro E g x y hx hy
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩ := hG E g x y hx hy
  exact ⟨aux_sym_10705 (h g) h1, aux_sym_10705 (h g) h2, aux_sym_10705 (h g) h3, aux_sym_10705 (h g) h4,
    fun i => aux_sym_10705 (h g) (h5 i), fun m hm => aux_sym_10705 (h g) (aux_sym_10106 m hm)⟩

private theorem aux_lem_29477 {a : ℕ} {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z : Fin n → K} (hG : matrix_det_aux a G z) : matrix_det_aux a G' z where
  quot := by
    intro g ι _ w x h1 h2 h3
    exact aux_sym_10705 (h g) (hG.quot g ι w x h1 h2 h3)
  base := by
    intro g ι _ y x h1 h2 h3 h4
    exact aux_sym_10705 (h g) (hG.base g ι y x h1 h2 h3 h4)
  det := by
    intro g M hM
    exact aux_sym_10705 (h g) (hG.det g M hM)
  deriv := by
    intro g D x h1 h2
    exact aux_sym_10705 (h g) (hG.deriv g D x h1 h2)

private theorem aux_lem_7066 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : AuxNs5666.AuxNs1919 G) :
    AuxNs5666.AuxNs1919 G' := by
  intro g F τ _ _ _ w x R hR hk hx
  refine (hG g F τ w x R hR hk hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => aux_sym_6339 (w l))

private theorem aux_lem_33399 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : numberFieldSumDef_3 G) : numberFieldSumDef_3 G' := by
  intro g F ι _ _ _ w x hx
  refine (hG g F ι w x hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => aux_sym_6339 (w l))

private theorem aux_mono_lem_15 (a : ℕ) : Monotone (aux_sym_1741 a) := fun b b' h => by
  unfold aux_sym_1741
  exact Nat.pow_le_pow_left (by omega) _

private theorem aux_le_lem_5992 (a b : ℕ) {k : ℕ} (hk : k ≤ 2 ^ (10 ^ 5 * (a + 1))) : (b + 2) ^ k ≤ aux_sym_1741 a b := by
  unfold aux_sym_1741
  exact Nat.pow_le_pow_right (by omega) hk

private theorem aux_sym_1341 (a : ℕ) {m : ℕ} (hm : m ≤ 100 * (a + 1)) : 2 ^ m ≤ 2 ^ (10 ^ 5 * (a + 1)) :=
  Nat.pow_le_pow_right (by norm_num) (hm.trans (Nat.mul_le_mul_right _ (by norm_num)))

private theorem aux_le_lem_4905 (a b : ℕ) : b ≤ aux_sym_1741 a b :=
  (Nat.le_add_right b 2).trans (by simpa using aux_le_lem_5992 a b (k := 1) Nat.one_le_two_pow)

private theorem aux_le_lem_212 (a : ℕ) {i : ℕ} (hi : 0 < i) (b : ℕ) : aux_sym_1741 a b ≤ (aux_sym_1741 a)^[i] b := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le (fun x => aux_le_lem_4905 a x) j (aux_sym_1741 a b)

private theorem aux_le_lem_6921 (a b : ℕ) : (a + b + 2) ^ 4 ≤ aux_sym_1741 a b := by
  have e0 : a + b + 2 ≤ (a + 1) * (b + 2) := by nlinarith
  have e1 : (a + 1) * (b + 2) ≤ 2 ^ a * (b + 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have e2 : 2 ^ a * (b + 2) ≤ (b + 2) ^ (a + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) a)
  have aux_sym_7858 : (a + 1) * 4 ≤ 2 ^ (10 ^ 5 * (a + 1)) := by
    have f1 : (a + 1) * 4 ≤ 2 ^ (a + 1) * 4 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have f2 : 2 ^ (a + 1) * 4 = 2 ^ (a + 3) := by ring
    exact f1.trans (f2.le.trans (aux_sym_1341 a (by omega)))
  calc (a + b + 2) ^ 4 ≤ ((b + 2) ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left (e0.trans (e1.trans e2)) 4
    _ = (b + 2) ^ ((a + 1) * 4) := by rw [← pow_mul]
    _ ≤ aux_sym_1741 a b := aux_le_lem_5992 a b aux_sym_7858

private theorem aux_le_lem_6294 (a b : ℕ) : (b + 2) ^ 200 ≤ aux_sym_1741 a b :=
  aux_le_lem_5992 a b ((by norm_num : 200 ≤ 2 ^ 8).trans (aux_sym_1341 a (by omega)))

private theorem aux_le_lem_4212 (hF : AuxNs391.auxDef_8382) (a b : ℕ) : (AuxNs391.aux_sym_6031 0)^[9] b ≤ aux_sym_1741 a b := by
  have h := (hF 0).2.1 9 b
  rw [Nat.zero_add, Nat.zero_add] at h
  refine h.trans (aux_le_lem_5992 a b ?_)
  calc 11 ^ (2 * 9) ≤ (2 ^ 4) ^ (2 * 9) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (4 * (2 * 9)) := by rw [← pow_mul]
    _ ≤ 2 ^ (10 ^ 5 * (a + 1)) := aux_sym_1341 a (by omega)

theorem aux_lem_22277 : AuxNs5494.auxDef_9493 := by
  intro hF h_step_32240 h_step_52494 hR hQ a i hi
  have hle := aux_le_lem_212 a hi
  refine ⟨(aux_mono_lem_15 a).iterate i, fun b => (aux_le_lem_6921 a b).trans (hle b),
    aux_lem_32119 (fun g => (aux_le_lem_6294 a g).trans (hle g)) h_step_32240, ?_,
    aux_lem_7066 (fun g => (aux_le_lem_4212 hF a g).trans (hle g)) hR,
    aux_lem_33399 (fun g => (aux_le_lem_4212 hF a g).trans (hle g)) hQ⟩
  intro K _ _ n z hz hn
  exact aux_lem_29477 hle (h_step_52494 a K n z hz hn)

end aux_sym_5167.AuxNs5494
