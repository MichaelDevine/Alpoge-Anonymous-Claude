import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq60
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Matrix.MatrixTraceComplexDefs
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq38

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.C.AuxNs5027
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P aux_sym_4729.K aux_sym_4729.AuxNs924 aux_sym_4729.K.P
open aux_sym_4702 (aux_sym_6157 AuxNs895 aux_sym_4014)
open AuxNs6498 (AuxNs38 aux_decl_38)
open M (aux_sym_6799 aux_sym_67 complexDef_498 aux_sym_5458 AuxStruct27 auxDef_4192 complexDef_352)
variable {s : Sc} {i j k R R' N n : ℕ} {α β γ σ : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] [AuxNs165 ℂ γ] [Fintype σ] {a : α} {u : β} {c : ℂ}
theorem complex_lem_202 (h : aux_sym_9152 ℂ R a u) (l : R ≤ R') : aux_sym_9152 ℂ R' a u := fun x => (h x).imp fun _ p => ⟨aux_sym_2248 p.1 l, p.2⟩
theorem complex_lem_80 (h : aux_sym_9152 ℂ (s.aux_sym_326 i) a u) (l : i ≤ j := by omega) : aux_sym_9152 ℂ (s.aux_sym_326 j) a u := complex_lem_202 h (s.up l)
theorem complex_lem_97 {f : σ → β} (h : ∀ i, aux_sym_9152 ℂ R a (f i)) : aux_sym_9152 ℂ R a f := fun x => h x.1 x.2
theorem complex_lem_215 {v : γ} (h : aux_sym_9152 ℂ R a u) (h' : aux_sym_9152 ℂ R a v) : aux_sym_9152 ℂ R a (u, v) := Sum.rec h h'
theorem complex_lem_121 {G : aux_sym_5046 N ℂ} (h : ∀ i j, aux_sym_9152 ℂ R a (G i j)) : aux_sym_9152 ℂ R a G := fun x => h x.1 x.2.1 x.2.2

variable (r1 : complexDef_498 s.F) (a2 : ∀ x, A 2 x ≤ s.F x)
include r1
theorem aux_decl_224 (φ : β → ℂ → ℂ) [h : aux_sym_360 ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : aux_sym_9152 ℂ (s.aux_sym_326 k) a u) (e : φ u c = 0)
    (o : ∃ t, φ u t ≠ 0) (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) a c := by
  have h' := h.up (l.trans l')
  have c1 := (aux_sym_2733.aux_sym_73 h'.c).le
  rw [s.aux_decl_289]
  exact r1 α β _ (s.aux_sym_8675 k) (aux_sym_2733.aux_sym_73 c1).le (aux_sym_2733.r c1).le a u c hu (aux_lem_9572 h'.h e o)
theorem aux_sym_2167 (φ : β → ℂ) [h : aux_sym_360 ℂ s (fun p : (α × β) × ℂ => p.2 - φ p.1.2) j] (hu : aux_sym_9152 ℂ (s.aux_sym_326 k) a u)
    (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) a (φ u) :=
  aux_decl_224 r1 (fun u t => t - φ u) (h := h) hu (sub_self _) ⟨φ u + 1, by simp⟩ l l'
theorem aux_sym_3308 [aux_sym_2733 s (aux_decl_368 ℂ α) 1] [aux_sym_2733 s n 1] {x y z w : ℂ} (o : x * (y * z) ^ n = w) (i : y * z ≠ 0) (hy : aux_sym_9152 ℂ (s.aux_sym_326 k) a y) (hz : aux_sym_9152 ℂ (s.aux_sym_326 k) a z)
    (l : 20 ≤ k) : (aux_sym_9152 ℂ (s.aux_sym_326 k) a w → aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) a x) ∧ (aux_sym_9152 ℂ (s.aux_sym_326 k) a x → aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) a w) := by
  have e : (x + 1) * (y * z) ^ n - w ≠ 0 := by rw [add_mul, o, one_mul, add_sub_cancel_left]; exact pow_ne_zero _ i
  refine ⟨fun h => aux_decl_224 r1 (fun (u : ℂ × ℂ × ℂ) t => t * (u.2.1 * u.2.2) ^ n - u.1) (complex_lem_215 h (complex_lem_215 hy hz)) (sub_eq_zero.2 o) ⟨x + 1, e⟩,
    fun h => ?_⟩
  have := aux_sym_2167 r1 (fun u : ℂ × ℂ × ℂ => u.1 * (u.2.1 * u.2.2) ^ n) (complex_lem_215 h (complex_lem_215 hy hz))
  rw [← o]
  exact this
include a2
theorem fin (S : β → ℂ → Prop) [h : aux_sym_7622 auxDef_12410 s (fun _ (p : (α × β) × ℂ) => S p.1.2 p.2) j] (hu : aux_sym_9152 ℂ (s.aux_sym_326 k) a u) (e : S u c)
    (o : {t | S u t}.Countable) (l : j ≤ k := by decide) : aux_sym_9152 ℂ (s.aux_sym_326 (k + 2)) a c := by
  have h' := h.up l
  have c1 := (aux_sym_2733.aux_sym_73 h'.c).le
  have w := ((AuxNs366.aux_lem_6471 (α × β) ℂ _ (s.aux_sym_8675 k) c1 (aux_sym_2733.r h'.c).le _ h'.h () (a, u) c e).2 o).1
  have c2 := c1.trans (s.up (j := k + 1))
  rw [s.aux_decl_289]
  exact r1 α β _ (s.aux_sym_8675 _) (aux_sym_2733.aux_sym_73 c2).le (aux_sym_2733.r c2).le a u c (complex_lem_80 hu) (complex_lem_202 w ((a2 _).trans (s.aux_decl_289 k).ge))
variable [aux_sym_5171 auxDef_12410 s] [aux_sym_2733 s (aux_decl_368 ℂ α) 1] [aux_sym_2733 s N 0]
theorem aux_sym_3958 {G Y : aux_sym_5046 N ℂ} {r v : aux_sym_3583 N ℂ} (e : r ᵥ* G = v) (y : G * Y = 1) (hG : ∀ i j, aux_sym_9152 ℂ (s.aux_sym_326 30) a (G i j))
    (aux_sym_6589 : ∀ i, aux_sym_9152 ℂ (s.aux_sym_326 30) a (v i)) (i : Fin N) : aux_sym_9152 ℂ (s.aux_sym_326 32) a (r i) :=
  fin r1 a2 (fun (u : aux_sym_5046 N ℂ × aux_sym_3583 N ℂ) t => ∃ r : aux_sym_3583 N ℂ, r ᵥ* u.1 = u.2 ∧ r i = t) (complex_lem_215 (complex_lem_121 hG) (complex_lem_97 aux_sym_6589)) ⟨r, e, rfl⟩
    ((Set.countable_singleton (r i)).mono fun t ⟨r', e', q⟩ => q.symm.trans (congrFun (by
      rw [← vecMul_one r', ← vecMul_one r, ← y, ← vecMul_vecMul, ← vecMul_vecMul, e]
      exact congrArg (· ᵥ* Y) e') i))
theorem val {L : MatrixSumStruct N} [aux_sym_9112 s L 0] [aux_sym_2733 s R 0] {Q : MvPolynomial (Fin N) ℤ} (q : aux_sym_1601 R Q) (o : 1 ≤ R) {cc : Fin N → aux_sym_5046 N ℂ} {G g : aux_sym_5046 N ℂ}
    (𝒟 : Finset (aux_sym_5046 N ℚ)) (d : ∀ h, Lie.AuxNs120 L h → ∃ δ ∈ 𝒟, ∃ k, aux_sym_6682 (Int.castRingHom ℂ) k Q = MvPolynomial.map (Int.castRingHom ℂ) Q ∧
      h = k * aux_decl_38 δ) (aux_sym_9835 : IsUnit g) (aux_sym_8265 : ∀ x, g * aux_decl_296 cc x = ad L ℂ (g *ᵥ x) * g) (hc : ∀ j i k, aux_sym_9152 ℂ (s.aux_sym_326 60) a (cc j i k))
    (hG : ∀ i j, aux_sym_9152 ℂ (s.aux_sym_326 60) a (G i j)) (e) : aux_sym_9152 ℂ (s.aux_sym_326 62) a ((aux_sym_6682 (Int.castRingHom ℂ) (g * G) Q).coeff e) := by
  have dg := coeff_eq_of_mvpoly_lem_9 ((mvpoly_le_lem_84 (Int.castRingHom ℂ) (g * G) Q).trans q.1)
  have u := (isUnit_iff_isUnit_det _).1 aux_sym_9835
  by_cases m : e ∈ Set.range (aux_sym_1403 : aux_sym_5412 (Fin N) R → _)
  · obtain ⟨m, rfl⟩ := m
    have p : AuxNs30 R (MvPolynomial.map (Int.castRingHom ℂ) Q) := ⟨(Finset.sup_mono (support_map_subset _ Q)).trans q.1,
      fun m => by rw [MvPolynomial.coeff_map]; exact aux_lem_17504 (q.2 m) o⟩
    have := aux_sym_360.aux_sym_1783 (s := s) p
    refine fin r1 a2 (fun (u : (Fin N → aux_sym_5046 N ℂ) × aux_sym_5046 N ℂ) t => ∃ (g : aux_sym_5046 N ℂ) (f : aux_sym_5412 (Fin N) R → ℂ), (IsUnit g.det ∧
      ∀ x : aux_sym_3583 N ℂ, g * ∑ i, x i • u.1 i = ad L ℂ (g *ᵥ x) * g) ∧ (∀ x : aux_sym_3583 N ℂ, eval x (aux_sym_9551 f) =
        eval ((g * u.2) *ᵥ x) (MvPolynomial.map (Int.castRingHom ℂ) Q)) ∧ f m = t) (complex_lem_215 (complex_lem_97 fun j => complex_lem_121 (hc j)) (complex_lem_121 hG))
      ⟨g, _, ⟨u, aux_sym_8265⟩, fun x => (congrArg _ dg).trans (eval_eq_of_complex_lem_7 _ _ _ x), rfl⟩
      ((𝒟.finite_toSet.image fun δ => (aux_sym_6682 (Int.castRingHom ℂ) (aux_decl_38 δ * g * G) Q).coeff (aux_sym_1403 m)).countable.mono ?_)
    rintro _ ⟨g', f, ⟨u', l'⟩, e, rfl⟩
    obtain ⟨δ, p, k, w, t⟩ := d (g' * g⁻¹) ⟨((isUnit_iff_isUnit_det _).2 u').mul (isUnit_nonsing_inv_iff.2 aux_sym_9835), aux_sym_10745 u aux_sym_8265 l'⟩
    refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff (aux_sym_1403 m)) ?_) (coeff_eq_lem_174 f m)⟩
    refine Eq.trans ?_ (MvPolynomial.funext fun x => (eval_eq_of_complex_lem_7 _ (g' * G) Q x).trans (e x).symm)
    show _ = aux_sym_6682 _ _ _
    rw [← nonsing_inv_mul_cancel_right _ g' u, t, mul_assoc k, mul_assoc k, aux_eq_lem_12757 _ k, w, eq_of_ring_hom_lem_52]
  · rw [show (aux_sym_6682 (Int.castRingHom ℂ) (g * G) Q).coeff e = 0 from (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff e) dg.symm).trans (coeff_eq_zero_lem_10 _ m)]
    exact complex_lem_80 (aux_decl_224 r1 (fun (_ : aux_sym_5046 N ℂ) t => t) (complex_lem_121 hG) rfl ⟨1, one_ne_zero⟩)
omit a2 [aux_sym_5171 auxDef_12410 s] in
theorem aux_sym_2134 [aux_sym_2733 s n 0] {B : Type} [CommRing B] {P : aux_sym_6279 B N n} (ok : P.AuxNs149) (ε : B →+* ℂ) {w : Fin N → List (Fin n)} {b : Fin N → Fin n}
    (bs : ∀ i, (w i).length ≤ 2 ∧ P.aux_sym_3864 (w i) (b i) = Pi.single i 1) (hd : ∀ k i x, aux_sym_9152 ℂ (s.aux_sym_326 k) a (ε x) → aux_sym_9152 ℂ (s.aux_sym_326 (k + 1)) a (ε (P.d i x)))
    (hj : ∀ u e i, u.length ≤ 3 → aux_sym_9152 ℂ (s.aux_sym_326 32) a (ε (P.aux_sym_3864 u e i)))
    (aux_sym_5555 : ∀ b j k, (P.l b ᵥ* P.c j) k = ∑ i, (P.l i k * P.aux_sym_3864 [i] b j - P.l i j * P.aux_sym_3864 [i] b k)) :
    (∀ i j k, aux_sym_9152 ℂ (s.aux_sym_326 32) a (ε (P.Γ i j k))) ∧ ∀ j i k, aux_sym_9152 ℂ (s.aux_sym_326 37) a (ε (P.c j i k)) := by
  have g : ∀ i j k, aux_sym_9152 ℂ (s.aux_sym_326 32) a (ε (P.Γ i j k)) := fun i j k => by
    have := hj (i :: w j) (b j) k (Nat.succ_le_succ (bs j).1)
    rwa [show P.aux_sym_3864 (i :: w j) (b j) k = P.d i (P.aux_sym_3864 (w j) (b j) k) + (P.aux_sym_3864 (w j) (b j) ᵥ* P.Γ i) k from rfl, (bs j).2, single_one_vecMul,
      Pi.single_apply, apply_ite (P.d i), Derivation.map_one_eq_zero, map_zero, ite_self, zero_add] at this
  have t : ∀ u e j k, aux_sym_9152 ℂ (s.aux_sym_326 (33 + 2 * u.length)) a (ε ((P.aux_sym_3864 u e ᵥ* P.c j) k)) := fun u e => by
    induction u with
    | nil =>
      intro j k
      have := aux_sym_2167 r1 (fun u : (aux_sym_3583 n ℂ × aux_sym_3583 n ℂ) × aux_sym_3583 n ℂ × aux_sym_3583 n ℂ => ∑ i, (u.1.1 i * u.1.2 i - u.2.1 i * u.2.2 i))
        (complex_lem_215 (complex_lem_215 (complex_lem_97 fun i => hj [] i k (by simp)) (complex_lem_97 fun i => hj [i] e j (by simp)))
          (complex_lem_215 (complex_lem_97 fun i => hj [] i j (by simp)) (complex_lem_97 fun i => hj [i] e k (by simp))))
      rw [show P.aux_sym_3864 [] e = P.l e from rfl, aux_sym_5555]
      simp only [map_sum, map_sub, map_mul]
      exact this
    | cons i u ih =>
      intro j k
      have := aux_sym_2167 r1 (k := 33 + 2 * u.length + 1) (fun u : ℂ × (aux_sym_3583 N ℂ × aux_sym_3583 N ℂ) × aux_sym_3583 N ℂ × aux_sym_3583 N ℂ =>
        u.1 + (∑ p, u.2.1.1 p * u.2.1.2 p + ∑ p, u.2.2.1 p * u.2.2.2 p)) (complex_lem_215 (hd _ i _ (ih j k))
          (complex_lem_215 (complex_lem_215 (complex_lem_97 fun p => complex_lem_80 (ih j p)) (complex_lem_97 fun p => complex_lem_80 (g i p k)))
            (complex_lem_215 (complex_lem_97 fun p => complex_lem_80 (g i p j)) (complex_lem_97 fun p => complex_lem_80 (ih p k)))))
      rw [show P.aux_sym_3864 (i :: u) e = P.d i ∘ P.aux_sym_3864 u e + P.aux_sym_3864 u e ᵥ* P.Γ i from rfl, aux_sym_302 _ _ _ _ j k (ok.aux_sym_1508 i j)]
      simp only [map_add, map_sum, map_mul]
      exact this
  refine ⟨g, fun j i k => ?_⟩
  have := t (w i) (b i) j k
  have l := (bs i).1
  rw [(bs i).2, single_one_vecMul] at this
  exact complex_lem_80 this
end aux_sym_4729.C.AuxNs5027
