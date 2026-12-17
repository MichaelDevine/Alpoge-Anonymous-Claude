import Proofs.Measure.MeasurableMeasureIntegrable23
import Proofs.Matrix.MatrixDetLinearMapEq

set_option autoImplicit false

noncomputable section

open Complex
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701
namespace AuxNs222
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)

theorem aux_sym_294 {P : V → Prop} (h0 : P G.aux_sym_9180) (z : P 0) (ad : ∀ u v, P u → P v → P (u + v)) (aux_sym_10448 : ∀ (c : ℂ) u, P u → P (c • u))
    (he : ∀ ξ u, P u → P (G.e ξ u)) (u : V) : P u :=
  (G.cyc ⟨⟨⟨{u | P u}, fun {a b} => ad a b⟩, z⟩, fun c {a} => aux_sym_10448 c a⟩ h0 he).ge Submodule.mem_top

theorem aux_decl_218 (A : E n →L[ℝ] E n) (ξ : E n →L[ℝ] ℂ) (u : V) : G.Γ A (G.e ξ u) = G.e (ξ ∘L A) (G.Γ A u) :=
  DFunLike.congr_fun (G.fld_249 A ξ) u

theorem aux_sym_1889 (ξ : E n →L[ℝ] ℂ) (X : E n) (u : V) : G.i X (G.e ξ u) = ξ X • u - G.e ξ (G.i X u) :=
  eq_sub_of_add_eq' (DFunLike.congr_fun (G.aux_sym_1143 ξ X) u)

theorem aux_sym_2758 (ξ ζ : E n →L[ℝ] ℂ) (u : V) : G.e ξ (G.e ζ u) = -G.e ζ (G.e ξ u) :=
  eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (G.aux_sym_2758 ξ ζ) u)

theorem ext {S T : V →L[ℂ] V} (h0 : S G.aux_sym_9180 = T G.aux_sym_9180) (he : ∀ ξ u, S u = T u → S (G.e ξ u) = T (G.e ξ u)) : S = T :=
  ContinuousLinearMap.ext (aux_sym_294 G (P := fun u => S u = T u) h0 ((map_zero S).trans (map_zero T).symm)
    (fun u v (a : S u = T u) (b : S v = T v) => show S (u + v) = T (u + v) by rw [map_add, map_add, a, b])
    (fun c u (a : S u = T u) => show S (c • u) = T (c • u) by rw [map_smul, map_smul, a]) he)

theorem aux_decl_248 (A : E n →L[ℝ] E n) (X : E n) : G.Γ A * G.i (A X) = G.i X * G.Γ A := by
  refine ext G ?_ fun ξ u h => ?_
  · rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, G.fld_1771, G.fld_1982, G.fld_1982, map_zero]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [aux_sym_1889, map_sub, map_smul, aux_decl_218, aux_decl_218, aux_sym_1889, h]
    rfl

def aux_sym_197 {m : ℕ} (ξ : Fin m → E n →L[ℝ] ℂ) : V := (List.ofFn fun j => G.e (ξ j)).prod G.aux_sym_9180

theorem aux_eq_lem_9029 (ξ : Fin 0 → E n →L[ℝ] ℂ) : aux_sym_197 G ξ = G.aux_sym_9180 := by
  rw [aux_sym_197, List.ofFn_zero]
  rfl

theorem eq_of_complex_lem_1016 {m : ℕ} (ξ : Fin (m + 1) → E n →L[ℝ] ℂ) : aux_sym_197 G ξ = G.e (ξ 0) (aux_sym_197 G fun j => ξ j.succ) := by
  rw [aux_sym_197, List.ofFn_succ]
  rfl

theorem aux_eq_lem_12347 (A : E n →L[ℝ] E n) (m : ℕ) : ∀ ξ : Fin m → E n →L[ℝ] ℂ, G.Γ A (aux_sym_197 G ξ) = aux_sym_197 G fun j => ξ j ∘L A := by
  induction m with
  | zero => exact fun ξ => by rw [aux_eq_lem_9029, aux_eq_lem_9029, G.fld_1771]
  | succ m ih => exact fun ξ => by rw [eq_of_complex_lem_1016, eq_of_complex_lem_1016, aux_decl_218, ih]

theorem det_eq_of_matrix_complex_lem_19 {m : ℕ} (ξ ζ : Fin m → E n →L[ℝ] ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (h : ∀ j, ζ j = ∑ k, C j k • ξ k) :
    aux_sym_197 G ζ = C.det • aux_sym_197 G ξ := by
  rw [show ζ = _ from funext h]
  exact DFunLike.congr_fun (aux_sym_144 G.e.toLinearMap (fun x => (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1
    ((two_smul ℂ _).trans (G.aux_sym_2758 x x))) ξ C) G.aux_sym_9180

theorem submodule_complex_eq_lem_4 (u : V) : u ∈ Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = aux_sym_197 G ξ} := by
  refine (G.cyc (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = aux_sym_197 G ξ})
    (Submodule.subset_span ⟨0, 0, (aux_eq_lem_9029 G _).symm⟩) fun ζ v aux_sym_6589 => ?_).ge Submodule.mem_top
  have le : Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = aux_sym_197 G ξ} ≤
      (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = aux_sym_197 G ξ}).comap (G.e ζ).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨m, ξ, rfl⟩
      exact Submodule.subset_span ⟨m + 1, Fin.cons ζ ξ, (eq_of_complex_lem_1016 G (Fin.cons ζ ξ)).symm⟩)
  exact le aux_sym_6589

theorem aux_sym_9180 (A : E n →L[ℝ] E n) (v : V) : G.q G.aux_sym_9180 (G.Γ A v) = (A.det : ℝ) * G.q G.aux_sym_9180 v := by
  obtain ⟨m, X, η, h1, h2, h3⟩ := aux_decl_343 (E n)
  have num : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), ∑ k, G.e (η k) (G.i (X k) (aux_sym_197 G ξ)) = (r : ℂ) • aux_sym_197 G ξ := fun r => by
    induction r with
    | zero => exact fun ξ => by simp [aux_eq_lem_9029, G.fld_1982]
    | succ r ih =>
      intro ξ
      have a : ∀ u, ∑ k, ξ 0 (X k) • G.e (η k) u = G.e (ξ 0) u := fun u => by
        conv_rhs => rw [h2 (ξ 0)]
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      rw [eq_of_complex_lem_1016]
      simp only [aux_sym_1889, map_sub, map_smul, fun k => aux_sym_2758 G (η k) (ξ 0), sub_neg_eq_add, Finset.sum_add_distrib]
      rw [a, ← map_sum, ih, map_smul, Nat.cast_succ, add_smul, one_smul, add_comm]
  have low : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), r ≠ m → G.q G.aux_sym_9180 (aux_sym_197 G ξ) = 0 := fun r ξ ne => by
    have a := congrArg (G.q G.aux_sym_9180) (num r ξ)
    have b : ∀ k u, G.q G.aux_sym_9180 (G.e (η k) (G.i (X k) u)) = G.q G.aux_sym_9180 u := fun k u => by
      have c := G.aux_sym_2212 (X k) G.aux_sym_9180 (G.e (η k) u)
      rw [G.fld_1982, map_zero, ContinuousLinearMap.zero_apply, aux_sym_1889, h1, one_smul, map_sub] at c
      exact (sub_eq_zero.1 c.symm).symm
    simp only [map_sum, b, map_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at a
    exact (mul_eq_mul_right_iff.1 a).resolve_left fun e => ne (Nat.cast_injective e).symm
  refine LinearMap.eqOn_span (f := (G.q G.aux_sym_9180).toLinearMap ∘ₗ (G.Γ A).toLinearMap)
    (g := ((A.det : ℝ) : ℂ) • (G.q G.aux_sym_9180).toLinearMap) ?_ (submodule_complex_eq_lem_4 G v)
  rintro _ ⟨r, ξ, rfl⟩
  change G.q G.aux_sym_9180 (G.Γ A (aux_sym_197 G ξ)) = (A.det : ℝ) * G.q G.aux_sym_9180 (aux_sym_197 G ξ)
  rw [aux_eq_lem_12347]
  by_cases e : r = m
  · subst e
    rw [det_eq_of_matrix_complex_lem_19 G η _ (Matrix.of fun j k => ξ j (A (X k))) fun j => h2 _, det_eq_of_matrix_complex_lem_19 G η ξ (Matrix.of fun j k => ξ j (X k)) fun j => h2 _,
      h3, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  · rw [low r _ e, low r _ e, mul_zero]

theorem aux_sym_352 (A : E n →L[ℝ] E n) (u : V) : ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v := by
  refine aux_sym_294 G (P := fun u => ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) (fun v => ?_) (fun v => ?_)
    (fun u u' a b v => ?_) (fun c u a v => ?_) (fun ξ u a v => ?_) u
  · rw [G.fld_1771, aux_sym_9180]
  · simp
  · simp only [map_add, ContinuousLinearMap.add_apply, a v, b v, mul_add]
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, a, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  · rw [aux_decl_218, G.aux_sym_8398, G.aux_sym_8398, ← a, aux_decl_218]
    rfl

end AuxNs222

open AuxNs222 in
theorem aux_lem_7129 : detComplexNormDef → detNormDef := by
  intro aux_sym_5243 n V _ _ _ G
  refine ⟨ext G (G.fld_1771 _) fun ξ u h => ?_, fun A B => ext G ?_ fun ξ u h => ?_, aux_lem_163 _ fun u => ?_, aux_decl_248 G, aux_sym_352 G,
    fun A hA => ⟨(aux_eq_lem_12347 G A n aux_sym_9322).trans (det_eq_of_matrix_complex_lem_19 G aux_sym_9322 _ _ fun j => ContinuousLinearMap.ext fun w => ?_), ((aux_sym_5243 n).1 A hA).1,
      fun w => ?_, fun B g _ => (((aux_sym_5243 n).1 A hA).2.2.2.2.2 g).1 B⟩⟩
  · rw [aux_decl_218, h]
    rfl
  · rw [ContinuousLinearMap.mul_apply, G.fld_1771, G.fld_1771, G.fld_1771]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [aux_decl_218, aux_decl_218, aux_decl_218, h]
    rfl
  · refine aux_sym_294 G (P := fun u => ContDiff ℝ ∞ fun A => G.Γ A u) ?_ ?_ (fun u v a b => ?_) (fun c u a => ?_) (fun ξ u a => ?_) u
    · simp only [G.fld_1771]
      exact contDiff_const
    · simp only [map_zero]
      exact contDiff_const
    · simp only [map_add]
      exact a.add b
    · simp only [map_smul]
      exact a.const_smul c
    · simp only [aux_decl_218]
      exact aux_sym_302 G.e ξ _ a
  · rw [ContinuousLinearMap.comp_apply, ((aux_sym_5243 n).1 A hA).2.1, ContinuousLinearMap.sum_apply]
    rfl
  · rw [AuxNs3443.aux_sym_1850, AuxNs3443.aux_sym_1850, ← hA, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, aux_decl_248, aux_decl_248]

end aux_sym_7646.aux_sym_8701
