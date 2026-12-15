module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.TensorLiouvilleNs90

private theorem artin_galois_ne_zero_of_inj_lem {α : Type*} {f : α → α} (hf : Function.Injective f)
    {S : Set α} (hS : S.Finite) (mvpoly_poly_coeff_eq_lem_106 : Set.MapsTo f S S) {a : α} (ha : a ∈ S) :
    ∃ j : ℕ, j ≠ 0 ∧ f^[j] a = a := by
  obtain ⟨i, j, hij, h⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => f^[n] a)
    (fun n => mvpoly_poly_coeff_eq_lem_106.iterate n ha)
  refine ⟨j - i, by omega, hf.iterate i ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
  exact h.symm

private theorem artin_galois_ne_zero_lem_18 {α : Type*} [DecidableEq α] (f : α → α) (T : Finset α)
    (hT : ∀ x ∈ T, ∃ j : ℕ, j ≠ 0 ∧ f^[j] x = x) : ∃ J : ℕ, J ≠ 0 ∧ ∀ x ∈ T, f^[J] x = x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a T _ ih =>
    obtain ⟨j, hj, h_ne_hyp_46⟩ := hT a (Finset.mem_insert_self a T)
    obtain ⟨J, matrix_eq_zero_lem_168, val_fld_6232⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
    refine ⟨j * J, mul_ne_zero hj matrix_eq_zero_lem_168, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Function.IsPeriodicPt.mul_const (f := f) h_ne_hyp_46 J
    · exact Function.IsPeriodicPt.const_mul (f := f) (val_fld_6232 x hx) j

private theorem artin_galois_eq_lem_16 {L : Type*} [Field L] (s : L ≃+* L) (n : ℕ) :
    (⇑s)^[n] = ⇑((s : L →+* L) ^ n) := by
  rw [RingHom.coe_pow]; rfl

private def artinGaloisDef_1274 {L : Type*} [Field L] (s : L ≃+* L) : Subfield L where
  carrier := {c | ∃ J : ℕ, J ≠ 0 ∧ (⇑s)^[J] c = c}
  zero_mem' := ⟨1, one_ne_zero, map_zero s⟩
  one_mem' := ⟨1, one_ne_zero, map_one s⟩
  add_mem' := by
    rintro c d ⟨i, hi, hc⟩ ⟨j, hj, hd⟩
    have h1 : (⇑s)^[i * j] c = c := Function.IsPeriodicPt.mul_const (f := ⇑s) hc j
    have h2 : (⇑s)^[i * j] d = d := Function.IsPeriodicPt.const_mul (f := ⇑s) hd i
    refine ⟨i * j, mul_ne_zero hi hj, ?_⟩
    simp only [artin_galois_eq_lem_16] at h1 h2 ⊢
    rw [map_add, h1, h2]
  mul_mem' := by
    rintro c d ⟨i, hi, hc⟩ ⟨j, hj, hd⟩
    have h1 : (⇑s)^[i * j] c = c := Function.IsPeriodicPt.mul_const (f := ⇑s) hc j
    have h2 : (⇑s)^[i * j] d = d := Function.IsPeriodicPt.const_mul (f := ⇑s) hd i
    refine ⟨i * j, mul_ne_zero hi hj, ?_⟩
    simp only [artin_galois_eq_lem_16] at h1 h2 ⊢
    rw [map_mul, h1, h2]
  neg_mem' := by
    rintro c ⟨i, hi, hc⟩
    refine ⟨i, hi, ?_⟩
    simp only [artin_galois_eq_lem_16] at hc ⊢
    rw [map_neg, hc]
  inv_mem' := by
    rintro c ⟨i, hi, hc⟩
    refine ⟨i, hi, ?_⟩
    simp only [artin_galois_eq_lem_16] at hc ⊢
    rw [map_inv₀, hc]

private theorem artin_galois_ne_zero_lem_684 {L : Type*} [Field L] (s : L ≃+* L) (c : L) :
    c ∈ artinGaloisDef_1274 s ↔ ∃ J : ℕ, J ≠ 0 ∧ (⇑s)^[J] c = c := Iff.rfl

private theorem artin_galois_ne_zero_of_poly_coeff_lem {L : Type*} [Field L] (s : L ≃+* L) (q : Polynomial L)
    (hq : q ≠ 0) (hcoeff : ∀ n, ∃ j : ℕ, j ≠ 0 ∧ (⇑s)^[j] (q.coeff n) = q.coeff n) {z : L}
    (hz : q.IsRoot z) : ∃ j : ℕ, j ≠ 0 ∧ (⇑s)^[j] z = z := by
  classical
  obtain ⟨J, matrix_eq_zero_lem_168, h_le_hyp_14648⟩ := artin_galois_ne_zero_lem_18 (⇑s) (q.support.image q.coeff)
    (fun c hc => by obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hc; exact hcoeff n)
  have hqt : q.map ((s : L →+* L) ^ J) = q := by
    ext n
    rw [Polynomial.coeff_map]
    by_cases hn : n ∈ q.support
    · rw [← artin_galois_eq_lem_16]; exact h_le_hyp_14648 _ (Finset.mem_image_of_mem _ hn)
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
  have hmaps : Set.MapsTo ((s : L →+* L) ^ J) (q.roots.toFinset : Set L) (q.roots.toFinset : Set L) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def] at hx ⊢
    rw [← hqt, Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]
  obtain ⟨m, hm, h_norm_sum_le_hyp_2⟩ := artin_galois_ne_zero_of_inj_lem (RingHom.injective _) (Finset.finite_toSet _) hmaps
    (a := z) (by simpa [Polynomial.mem_roots hq] using hz)
  refine ⟨J * m, mul_ne_zero matrix_eq_zero_lem_168 hm, ?_⟩
  rw [Function.iterate_mul, artin_galois_eq_lem_16]
  exact h_norm_sum_le_hyp_2

theorem artin_galois_ne_zero_lem_44 {E L : Type} [Field E] [Field L] [Algebra E L] (σ : E ≃+* E)
    (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σ^[j] a = a) (s : L ≃+* L)
    (hs : ∀ a, s (algebraMap E L a) = algebraMap E L (σ a)) (Y : Finset L) {j : ℕ} (hj : j ≠ 0)
    (hY : ∀ y ∈ Y, s^[j] y = y) (Z : Finset L)
    (IsConvexMeasureExistsPred82 : ∀ z ∈ Z, IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) z) :
    ∃ J : ℕ, J ≠ 0 ∧ ∀ z ∈ Z, s^[J] z = z := by
  classical
  have h_step_hyp_38330 : Function.Semiconj (algebraMap E L) σ s := fun x => (hs x).symm
  let K : IntermediateField E L := (artinGaloisDef_1274 s).toIntermediateField (fun a => by
    obtain ⟨i, hi, ha⟩ := hσ a
    refine (artin_galois_ne_zero_lem_684 s _).mpr ⟨i, hi, ?_⟩
    rw [← h_step_hyp_38330.iterate_right i a, ha])
  have h_step_hyp_24142 : IntermediateField.adjoin E (Y : Set L) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (fun y hy => (artin_galois_ne_zero_lem_684 s y).mpr ⟨j, hj, hY y hy⟩)
  refine artin_galois_ne_zero_lem_18 _ Z (fun z hz => ?_)
  obtain ⟨p, hp0, hpz⟩ := IsConvexMeasureExistsPred82 z hz
  refine artin_galois_ne_zero_of_poly_coeff_lem s (p.map (algebraMap _ L))
    (Polynomial.map_ne_zero hp0) (fun n => ?_) ?_
  · rw [Polynomial.coeff_map]
    exact (artin_galois_ne_zero_lem_684 s _).mp (h_step_hyp_24142 (p.coeff n).2)
  · rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpz

theorem artin_galois_ne_zero_lem_62 {k E : Type} [Field k] [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
    (σ : E ≃ₐ[k] E) (a : E) : ∃ j : ℕ, j ≠ 0 ∧ σ^[j] a = a := by
  have ha : IsIntegral k a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine artin_galois_ne_zero_of_inj_lem σ.injective ((minpoly k a).rootSet_finite E) ?_ ?_
  · intro x hx
    rw [Polynomial.mem_rootSet] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [show σ x = (σ : E →ₐ[k] E) x from rfl, Polynomial.aeval_algHom_apply, hx.2, map_zero]
  · rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero ha, minpoly.aeval k a⟩

end Corollaries.LogCotangent.TensorLiouvilleNs90
