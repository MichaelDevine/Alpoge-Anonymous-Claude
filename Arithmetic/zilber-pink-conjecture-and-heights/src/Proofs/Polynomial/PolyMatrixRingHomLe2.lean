import Proofs.Derivation.DerivationMvpolyPoly75
import Proofs.Derivation.DerivationPolyMatrixDefs
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169

set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_3305
open Polynomial aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_67 aux_sym_6671.aux_sym_10665.P
open AuxNs6498 (aux_sym_79 aux_decl_38 aux_sym_3395)
open G (aux_decl_241 mk aux_sym_6249 aux_mem_lem_1173 eq_of_complex_lem_899)

variable {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) (m : T.aux_sym_6412) {F F' : T.X → ℂ} {j : ℕ} {y : aux_sym_3583 D.n ℝ}

theorem aux_sym_6938 {f : ℕ → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i, f i ∈ D.aux_sym_4913) (s : Finset ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ∑ i ∈ s, ‖f i y‖ + 1 ≤ C * (1 + ‖y‖) ^ k := by
  choose C k b using fun i => (h i).2
  refine ⟨∑ i ∈ s, |C i| + 1, ∑ i ∈ s, k i, fun y hy => ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun i hi => (b i y hy).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (aux_sym_10665.P.aux_sym_95 y)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (aux_sym_10665.P.aux_sym_95 y))

theorem aux_mem_lem_2199 (x : T.X) : o.pr x ∈ D.X :=
  o.im.1.le ⟨x, rfl⟩

theorem aux_decl_456 (x : T.X) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) :=
  (o.im.2 _ _).1 (o.sc _ (aux_mem_lem_2199 o x)).1

theorem aux_eq_lem_10879 (a : aux_sym_10576 j F) (b : aux_sym_10576 j F') (e : ∀ y ∈ D.X, F (o.sec y) = F' (o.sec y)) (x : T.X) : F x = F' x := by
  obtain ⟨s, k⟩ := aux_decl_456 o x
  rw [k, a, b, e _ (aux_mem_lem_2199 o x)]

theorem aux_lem_12516 (a : aux_sym_10576 j F) (g : T.G) : aux_sym_10576 j fun x => F (g • x) := fun s x => by
  simp only [T.aux_sym_1126]; exact a s _

theorem aux_sym_9615 (g : T.G) : D.Hom D (o.mat g) :=
  ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1

theorem aux_decl_3 (a : aux_sym_10576 j F) (g : T.G) (h : y ∈ D.X) : D.aux_sym_9256 (aux_decl_38 (o.mat g)) y ^ (T.k * j) ≠ 0 ∧
    F (o.sec (aux_sym_79 (o.mat g) y)) = D.aux_sym_9256 (aux_decl_38 (o.mat g)) y ^ (T.k * j) * F (g • o.sec y) := by
  obtain ⟨s, e, k⟩ := (o.sc y h).2 g
  rw [e, a, pow_mul, ← k]
  exact ⟨pow_ne_zero _ s.ne_zero, rfl⟩

theorem aux_decl_299 {γ : aux_sym_5527 D.n} {g : T.G} (e : o.mat g = aux_sym_3395 γ.1) : aux_decl_38 (o.mat g) = aux_sym_10665.aux_sym_364 D γ ∧ ∀ y, aux_sym_79 (o.mat g) y = aux_sym_47 γ y :=
  e ▸ ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, congrFun (aux_sym_122.aux_eq_lem_9447 γ)⟩

def aux_sym_10544 (x : T.X) : (aux_decl_241 D)[X] →ₐ[ℂ] ℂ := aevalTower (G.ev ⟨_, aux_mem_lem_2199 o x⟩) (aux_decl_456 o x).choose.1
include m

theorem ring_hom_complex_eq_lem_25 (s : ℂˣ) (h : y ∈ D.X) (P : (aux_decl_241 D)[X]) : aux_sym_10544 o (s • o.sec y) P = P.eval₂ (G.ev ⟨y, h⟩ : aux_decl_241 D →+* ℂ) s.1 := by
  have e : o.pr (s • o.sec y) = y := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm.trans (o.sc y h).1
  obtain ⟨I, n, -⟩ := m.aux_sym_8220 (o.sec y)
  have k := congrArg (T.ev · (m.z (I 0))) ((aux_decl_456 o (s • o.sec y)).choose_spec.trans (congrArg (_ • o.sec ·) e))
  exact congrArg₂ (fun (a : D.X) b => P.eval₂ (G.ev a : aux_decl_241 D →+* ℂ) b) (Subtype.ext e) (mul_right_cancel₀
    (left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n)) (by simpa only [m.aux_sym_7014 (I 0) _ (o.sec y), pow_one] using k.symm))

theorem aux_eq_lem_8803 (a : aux_decl_241 D) : aux_sym_10576 j (aux_sym_10544 o · (monomial j a)) ∧ ∀ y (h : y ∈ D.X), aux_sym_10544 o (o.sec y) (monomial j a) = a.1 ⟨y, h⟩ := by
  refine ⟨fun s x => ?_, fun y h => ?_⟩
  · obtain ⟨t, k⟩ := aux_decl_456 o x
    rw [k, smul_smul]
    simp only [ring_hom_complex_eq_lem_25 o m _ (aux_mem_lem_2199 o x), eval₂_monomial, Units.val_mul]
    ring
  · have := ring_hom_complex_eq_lem_25 o m 1 h (monomial j a)
    rwa [one_smul, eval₂_monomial, Units.val_one, one_pow, mul_one] at this

theorem mono (a : aux_sym_10576 j F) (b : (fun y => F (o.sec y)) ∈ D.aux_sym_4913) : ∃ P, ∀ x, aux_sym_10544 o x P = F x :=
  ⟨_, aux_eq_lem_10879 o (aux_eq_lem_8803 o m (mk b)).1 a (aux_eq_lem_8803 o m (mk b)).2⟩

theorem aux_mem_lem_582 (P : (aux_decl_241 D)[X]) : (fun y => aux_sym_10544 o (o.sec y) P) ∈ D.aux_sym_4913 :=
  aux_sym_9876 (aux_mem_lem_1173 (P.eval 1)) fun y h => by
    have := ring_hom_complex_eq_lem_25 o m 1 h P
    rw [one_smul, Units.val_one, eval₂_at_one] at this
    exact this.trans (eq_of_complex_lem_899 _ h).symm

theorem aux_eq_lem_7740 (P Q : (aux_decl_241 D)[X]) (e : ∀ x, aux_sym_10544 o x P = aux_sym_10544 o x Q) : P = Q :=
  Polynomial.ext fun n => Subtype.ext (funext fun y => by
    have := eq_of_infinite_eval_eq (P.map (G.ev y : aux_decl_241 D →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans (((ring_hom_complex_eq_lem_25 o m (.mk0 s z) y.2 P).symm.trans ((e _).trans
        (ring_hom_complex_eq_lem_25 o m (.mk0 s z) y.2 Q))).trans (eval_map _ _).symm))
    exact (coeff_map _ n).symm.trans ((congrArg (coeff · n) this).trans (coeff_map _ n)))

theorem aux_decl_62 (f : T.R) : ∃ P, ∀ x, aux_sym_10544 o x P = T.ev x f := by
  obtain ⟨N, g, a, rfl⟩ := T.aux_sym_8744 f
  choose P e using fun j => (T.aux_sym_10587 (g j)).elim fun A k => ((o.op A).1 k.1).elim fun M t => mono o m (a j)
    ((o.aux_sym_4243 M j (fun y => T.ev (o.sec y) (g j)) t.1).2 ⟨1, 1, fun _ => g j, fun _ => ⟨a j, fun b γ u v => k.2 b (t.2 b γ u v)⟩,
      fun y _ => by simp⟩).1
  exact ⟨∑ j ∈ Finset.range N, P j, fun x => by simp [e]⟩

variable (Y : G.aux_sym_10496) {C : D.AuxNs171} {M : ℕ} (p : 0 < M) (i : Is o 1 C M m)
include Y in
theorem aux_sym_8472 (g : T.G) (P : (aux_decl_241 D)[X]) : ∃ Q, ∀ x, aux_sym_10544 o x Q = aux_sym_10544 o (g⁻¹ • x) P := by
  obtain ⟨c, -⟩ := Y.aux_sym_1771 D
  induction P using Polynomial.induction_on' with
  | add _ _ a b => exact ⟨a.choose + b.choose, fun x => by rw [map_add, map_add, a.choose_spec, b.choose_spec]⟩
  | monomial j a =>
    refine mono o m (aux_lem_12516 (aux_eq_lem_8803 o m a).1 g⁻¹) (aux_sym_9876 (G.mem_of_complex_lem_159 c c Y.hc Y.ce (aux_sym_9615 o g⁻¹) (mul_mem (S := Subalgebra ℂ _)
      (s := aux_sym_10006 D) (pow_mem (mem_of_complex_lem_2 Y.cn (aux_decl_38 (o.mat g))) (T.k * j)) (aux_mem_lem_582 o m (monomial j a)))) fun y h => ?_)
    have := (aux_decl_3 o (aux_lem_12516 (aux_eq_lem_8803 o m (j := j) a).1 g⁻¹) g (y := aux_sym_79 (o.mat g⁻¹) y) ((aux_sym_9615 o g⁻¹).2 y h)).2
    rw [← G.aux_lem_12298, ← map_mul, mul_inv_cancel, map_one, G.aux_lem_7875] at this
    simp only [inv_smul_smul] at this
    exact this

include i

theorem aux_iff_lem_1279 (g : T.G) : g ∈ m.Γ ↔ ∃ γ ∈ D.aux_sym_5807 M, o.mat g = aux_sym_3395 γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using i.aux_sym_5807 g

include p in
theorem aux_sym_21 (a : aux_sym_10576 j F) (b : (fun y => F (o.sec y)) ∈ D.aux_sym_4913) (k : ∀ g ∈ m.Γ, ∀ x, F (g • x) = F x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, F x = ∑ i, c i * T.ev x (b i) := by
  obtain ⟨l, c, g, g1, g2⟩ := (o.aux_sym_4243 M j _ p).1 ⟨b, fun γ u y h => by
    obtain ⟨g, e⟩ := (o.inj.2 (aux_sym_3395 γ.1)).2 (G.AuxNs5709.aux_decl_212 (β := aux_sym_3395 γ⁻¹.1) ⟨(G.aux_lem_10051 u).2.2, (G.aux_lem_10051 (inv_mem u)).2.2,
      by rw [← G.aux_eq_lem_7136, inv_mul_cancel]; exact L.aux_eq_lem_9070, by rw [← G.aux_eq_lem_7136, mul_inv_cancel]; exact L.aux_eq_lem_9070⟩)
    have := (aux_decl_3 o a g h).2
    rwa [(aux_decl_299 o e).1, (aux_decl_299 o e).2, k g ((aux_iff_lem_1279 o m i g).2 ⟨γ, u, e⟩)] at this⟩
  exact ⟨l, c, g, aux_eq_lem_10879 o a (fun s x => by simp only [fun i => (g1 i).1 s x, Finset.mul_sum, mul_left_comm]) g2⟩

include Y in
theorem aux_sym_6886 {A : Subgroup T.G} (l : A ≤ m.Γ) (x : T.X) {g : T.G} (u : g ∈ m.Γ) (n : g ∉ A) :
    ∃ P, (∀ a ∈ A, ∀ y, aux_sym_10544 o (a • y) P = aux_sym_10544 o y P) ∧ aux_sym_10544 o (g • x) P ≠ aux_sym_10544 o x P := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (aux_sym_5527 D.n), ∀ γ, γ ∈ Λ ↔ γ ∈ D.aux_sym_5807 M ∧ ∃ a ∈ A, o.mat a = aux_sym_3395 γ.1 :=
    ⟨D.aux_sym_5807 M ⊓ (A.map o.mat.toHomUnits).comap (Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom), fun γ =>
      and_congr_right' (exists_congr fun a => and_congr_right' Units.ext_iff)⟩
  obtain ⟨b, -, s⟩ := Y.aux_sym_6886 D Λ fun γ h => aux_sym_2902.aux_sym_10111 (one_dvd M) ((hΛ γ).1 h).1
  obtain ⟨f, q, f1, aux_sym_1305⟩ := s _ (aux_mem_lem_2199 o (g • x)) {o.pr x} (Set.singleton_subset_iff.2 (aux_mem_lem_2199 o x)) (Set.finite_singleton _) (by
    rintro ⟨γ, h, _, rfl, e⟩
    obtain ⟨-, a, v, w⟩ := (hΛ γ).1 h
    obtain ⟨t, k⟩ := (o.im.2 _ _).1 (e.trans (((aux_decl_299 o w).2 _).symm.trans (o.eqv a x).symm))
    exact n (inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem u) (l v)) x t (by rw [mul_smul, k, T.aux_sym_1126, inv_smul_smul])) ▸ v))
  obtain ⟨w, -, r, -⟩ := id q
  obtain ⟨e1, e2⟩ := aux_eq_lem_8803 o m (j := w) (mk (b q) ^ T.k)
  replace e2 : ∀ y ∈ D.X, aux_sym_10544 o (o.sec y) (monomial w (mk (b q) ^ T.k)) = f y ^ T.k := e2
  have v : ∀ x, aux_sym_10544 o x (monomial w (mk (b q) ^ T.k)) = 0 ↔ f (o.pr x) = 0 := fun x => by
    obtain ⟨t, k⟩ := aux_decl_456 o x
    rw [show aux_sym_10544 o x _ = t.1 ^ w * f (o.pr x) ^ T.k from
      ((congrArg (aux_sym_10544 o · _) k).trans (e1 t _)).trans (congrArg _ (e2 _ (aux_mem_lem_2199 o x)))]
    simp [T.kpos.ne']
  refine ⟨_, fun a h => aux_eq_lem_10879 o (aux_lem_12516 e1 a) e1 fun y t => ?_, fun z => f1 ((v _).1 (z.trans ((v x).2 (aux_sym_1305 _ rfl))))⟩
  obtain ⟨γ, c, e⟩ := (aux_iff_lem_1279 o m i a).1 (l h)
  obtain ⟨z, k⟩ := aux_decl_3 o e1 a t
  refine mul_left_cancel₀ z (k.symm.trans ?_)
  rw [e2 (aux_sym_79 (o.mat a) y) ((aux_sym_9615 o a).2 y t), e2 y t, (aux_decl_299 o e).1, (aux_decl_299 o e).2, r γ ((hΛ γ).2 ⟨c, a, h, e⟩) y t]
  ring

def aux_decl_42 (aux_sym_4077 : complexEventuallyNhdsDef_7) : aux_sym_7695 m where
  H := (aux_decl_241 D)[X]
  dom := have := G.aux_sym_94 Y (D := D); inferInstance
  aux_sym_2804 := have := G.aux_sym_94 Y (D := D); have := G.aux_sym_2804 (Y.aux_sym_1771 D).choose Y aux_sym_4077; inferInstance
  ev := aux_sym_10544 o
  inj := aux_eq_lem_7740 o m
  aux_sym_8744 P := ⟨_, _, fun j => (aux_eq_lem_8803 o m (P.coeff j)).1, P.as_sum_range⟩
  inc := aux_decl_62 o m
  aux_sym_8472 := aux_sym_8472 o m Y
  full _ P a := aux_sym_21 o m p i a (aux_mem_lem_582 o m P)
  aux_sym_6886 _ l x _ := aux_sym_6886 o m Y i l x

omit o m p i in
theorem aux_lem_23068 (Y : G.aux_sym_10496) (aux_sym_4077 : complexEventuallyNhdsDef_7) : polyRingHomComplexDef_4 := fun D C M T o m p _ i => by
  obtain ⟨h, e1, e2⟩ : ∃ h : aux_sym_7695 m, (∀ P, (fun y => h.ev (o.sec y) P) ∈ D.aux_sym_4913) ∧
      ∀ j F, aux_sym_10576 j F → (fun y => F (o.sec y)) ∈ D.aux_sym_4913 → ∃ P, ∀ x, h.ev x P = F x :=
    ⟨aux_decl_42 o m Y p i aux_sym_4077, aux_mem_lem_582 o m, fun _ _ => mono o m⟩
  refine ⟨h.aux_sym_8248, h.aux_sym_5355, h.ext, h.aux_decl_336 o.can.1, fun j F a => ⟨fun ⟨f, e⟩ => ⟨(aux_sym_9876 (e1 f.1) fun y _ => (e _).symm).1,
    _, monic_X_sub_C f, fun y => by simp [e]⟩, fun ⟨b, P, p1, p2⟩ => ?_⟩⟩
  obtain ⟨c, k, g⟩ := aux_sym_6938 (fun l => e1 (P.coeff l).1) (Finset.range P.natDegree)
  obtain ⟨Q, q⟩ := e2 j F a ⟨b, c, k, fun y t => by
    have := G.aux_sym_196 (p1.map (h.aux_sym_8248.ev (o.sec y) : h.aux_sym_8248.R →+* ℂ)) (a := F (o.sec y)) (b := 1)
      (by rw [scaleRoots_one, eval_map]; exact p2 _)
    rw [p1.natDegree_map, norm_one, mul_one, Finset.sum_congr rfl fun l _ => congrArg norm (coeff_map _ l)] at this
    exact this.trans (g y t)⟩
  exact ⟨⟨Q, isIntegral_trans (A := h.aux_sym_8586) _ ⟨P, p1, h.inj _ _ fun x => (hom_eval₂ (R := h.aux_sym_8586) P _ (h.ev x : h.H →+* ℂ) Q).trans
    (((congrArg (P.eval₂ _) (q x)).trans (p2 x)).trans (map_zero _).symm)⟩⟩, q⟩

end aux_sym_6671.aux_sym_3000.aux_sym_3305
