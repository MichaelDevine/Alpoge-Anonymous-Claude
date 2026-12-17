module

public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurableMeasureMatrix17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_142.MeasureMatrixNs13

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142
open aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem aux_eq_lem_9643 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : aux_sym_8814 (0 : R) Z = Z := by
  funext i
  simp only [aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem zmod_of_prime_lem_4 {p : ℕ} (hp : p.Prime) (n : ℕ) {j k : ℕ} (hkj : k ≤ j) (h_step_3961 : j < p) :
    IsUnit ((j.choose k : ℕ) : ZMod (p ^ n)) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have hc : j.choose k ∣ j.factorial :=
    ⟨k.factorial * (j - k).factorial, by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkj]⟩
  have := (Nat.Prime.dvd_factorial hp).1 (hd.trans hc)
  omega

def auxDef_7315 (r k m : ℕ) (R : Type*) [CommRing R] : (Unit × Fin (r + 1) → R) →+ (Fin (m + 1) → R) :=
  AddMonoidHom.mk' (fun x => aux_sym_305.aux_sym_60 r k m (fun l => x ((), l))) (fun a b => by
    funext i
    simp only [aux_sym_305.aux_sym_60, Pi.add_apply]
    split_ifs <;> ring)

theorem zmod_surjective_of_prime_lem {p : ℕ} (hp : p.Prime) (n : ℕ) {r k m : ℕ} (aux_sym_1068 : m + k = r) (hrp : r < p) :
    Function.Surjective (auxDef_7315 r k m (ZMod (p ^ n))) := by
  intro t
  let t' : Fin (r + 1) → ZMod (p ^ n) := fun j =>
    if h : k ≤ (j : ℕ) ∧ (j : ℕ) - k ≤ m then t ⟨(j : ℕ) - k, by omega⟩ else 0
  refine ⟨fun x => Ring.inverse (((x.2 : ℕ).choose k : ℕ) : ZMod (p ^ n)) * t' x.2, ?_⟩
  funext l
  have hl := l.isLt
  simp only [auxDef_7315, AddMonoidHom.mk'_apply, aux_sym_305.aux_sym_60]
  rw [dif_pos (by omega : (l : ℕ) + k ≤ r)]
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (zmod_of_prime_lem_4 (j := (l : ℕ) + k) (k := k) hp n (by omega) (by omega)), one_mul]
  simp only [t']
  rw [dif_pos ⟨by first | omega | simp, by first | omega | (simp; omega)⟩]
  congr 1
  ext
  simp

theorem of_zmod_prime_lem_13 {w : aux_sym_9833.AuxNs1686} {n r m k : ℕ} (aux_sym_1068 : m + k = r) {P : Nat.Primes} [Fact (P : ℕ).Prime]
    (h7 : 7 ≤ (P : ℕ)) (h_step_29253 : r < (P : ℕ)) {a : aux_decl_584 m} (ha : auxDef_3059 n a)
    {y : (aux_sym_1797 → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ : ℝ}
    (h : distDef_23 δ (aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n a) y) :
    distDef_23 δ (zmodDef_54 (w := w) n (aux_sym_305.aux_decl_837 r k a) P) fun E => y fun o i => aux_sym_305.aux_sym_60 r k m (fun l => E o ((), l)) i := by
  unfold distDef_23 at h ⊢
  intro E E' h_step_40091
  have hP : (P : ℕ).Prime := P.prop
  obtain ⟨hE, -, -⟩ := aux_sym_3104.1 h_step_40091
  let aux_sym_4181 : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+
      (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    AddMonoidHom.mk' (fun x => x.1 + x.2) (fun a b => by simp only [Prod.fst_add, Prod.snd_add]; abel)
  have h_step_53213 : Function.Surjective aux_sym_4181 := fun x => ⟨(x, 0), by simp [aux_sym_4181]⟩
  have hsum : AuxNs2909 (fun ω => E ω + E' ω) := AuxNs2909.comp h_step_40091 (aux_lem_30302 aux_sym_4181 h_step_53213)
  let aux_sym_1384 : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => f ((), i), invFun := fun g x => g x.2,
      left_inv := fun f => by funext x; rfl, right_inv := fun g => rfl }
  have key : ∀ F : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), AuxNs2909 F →
      zmodDef_54 (w := w) n (aux_sym_305.aux_decl_837 r k a) P F =
        aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n a (fun o => aux_sym_305.aux_sym_60 r k m (fun l => F o ((), l))) := by
    intro F hF
    have hF' : AuxNs2909 (fun o (i : Fin (r + 1)) => F o ((), i)) := aux_lem_17925 hF aux_sym_1384
    have ht := aux_sym_305.eq_of_zmod_lem_374 (w.sys P h7) h_step_29253 aux_sym_1068 ha hF' 0
    simp only [zmodDef_34, Int.cast_zero, aux_eq_lem_9643] at ht
    rw [zmodDef_54, dif_pos h7]
    exact ht
  have e1 : zmodDef_54 (w := w) n (aux_sym_305.aux_decl_837 r k a) P (fun ω => E ω + E' ω) =
      aux_sym_9833.Cone.aux_decl_413 (w.sys P h7) n a (fun o => aux_sym_305.aux_sym_60 r k m (fun l => E o ((), l)) +
        aux_sym_305.aux_sym_60 r k m (fun l => E' o ((), l))) := by
    rw [key _ hsum]
    congr 1
    funext o
    exact map_add (auxDef_7315 r k m (ZMod ((P : ℕ) ^ n))) (E o) (E' o)
  rw [e1, key _ hE]
  have h_step_16059 : AuxNs2909 (aux_sym_352 (fun o => aux_sym_305.aux_sym_60 r k m (fun l => E o ((), l)))
      (fun o => aux_sym_305.aux_sym_60 r k m (fun l => E' o ((), l)))) := by
    have hs := zmod_surjective_of_prime_lem hP n aux_sym_1068 h_step_29253
    have := AuxNs2909.comp h_step_40091 (aux_lem_30302 ((auxDef_7315 r k m (ZMod ((P : ℕ) ^ n))).prodMap
      (auxDef_7315 r k m (ZMod ((P : ℕ) ^ n)))) (by rw [AddMonoidHom.coe_prodMap]; exact hs.prodMap hs))
    exact this
  exact h _ _ h_step_16059

end aux_sym_10207.aux_sym_142.MeasureMatrixNs13
