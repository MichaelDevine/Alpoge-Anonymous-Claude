import Proofs.Matrix.MatrixIdealLocalRing14
import Proofs.Matrix.MatrixLinearMapIdealEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs4163
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_5566 (G AuxStruct242 aux_sym_8465)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : aux_sym_5046 n A}

theorem aux_sym_8686 (γ : aux_sym_5566.AuxStruct77 H A) {S} {y : aux_sym_3583 n A} (h : ∀ a, -H.wt a ∉ S → (aux_sym_9261 H.L A *ᵥ y) a = 0) : y ∈ aux_sym_5566.submoduleDef_96 H A S := by
  obtain ⟨v, a, b, -⟩ := aux_sym_5566.aux_mem_lem_1090 (H := H) S y
  have : aux_sym_9261 H.L A *ᵥ (v - y) = 0 := funext fun i => by
    by_cases e : -H.wt i ∈ S
    · exact aux_sym_5566.aux_sym_4640 b (not_not.2 e)
    · rw [mulVec_sub, Pi.sub_apply, aux_sym_5566.aux_sym_4640 a e, h i e, sub_zero]; rfl
  have : v - y = 0 := by rw [← one_mulVec (v - y), ← nonsing_inv_mul _ γ.aux_sym_9261, ← mulVec_mulVec, this, mulVec_zero]
  exact sub_eq_zero.1 this ▸ a
theorem aux_sym_8755 (u : IsUnit (aux_sym_9261 H.L A).det) : ∑ i, ad H.L A ((aux_sym_9261 H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = 1 := by
  have d : ∀ i x, ((aux_sym_9261 H.L A)⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ aux_sym_9261 H.L A *ᵥ x = x i := fun i x => by
    rw [L.aux_eq_lem_3627, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, dotProduct_single, mul_one]
  have : aux_sym_9261 H.L A * ∑ i, ad H.L A ((aux_sym_9261 H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = aux_sym_9261 H.L A := L.aux_lem_10768 fun x y => by
    rw [L.trace_eq_lem_82, ← mulVec_mulVec, sum_mulVec, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, ← neg_neg (x ⬝ᵥ _), ← L.aux_eq_lem_8861, L.aux_eq_lem_10312 _ x, L.aux_eq_lem_10312 _ y, mulVec_neg, neg_dotProduct, dotProduct_neg,
      neg_neg, L.aux_eq_lem_8861, neg_neg, d, mulVec_mulVec, mulVec_single_one]; rfl
  rw [← nonsing_inv_mul_cancel_left _ (∑ i, _) u, this, nonsing_inv_mul _ u]
theorem aux_sym_7449 (γ : aux_sym_5566.AuxStruct77 H A) (q : A →+* B) (s : Function.Surjective q) (sq : ∀ x ∈ RingHom.ker q, ∀ y ∈ RingHom.ker q, x * y = 0)
    {h : aux_sym_5046 n B} (a : auxDef_3608 H Λ h) : ∃ g, auxDef_3608 H Λ g ∧ g.map q = h := by
  classical
  have un : ∀ g : aux_sym_5046 n A, g.map q = h → IsUnit g.det := fun g e => by
    obtain ⟨y, hy⟩ := (det_lem_27 a).exists_right_inv
    obtain ⟨y, rfl⟩ := s y
    have : g.det * y - 1 ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_sub, map_mul, q.map_det, RingHom.mapMatrix_apply, e, hy, map_one, sub_self]
    exact .of_mul_eq_one (y * (2 - g.det * y)) (by linear_combination -sq _ this _ this)
  choose t ht using s
  let g : aux_sym_5046 n A := of fun i j => if H.wt i - H.wt j ∈ Λ then t (h i j) else 0
  have e : g.map q = h := Matrix.ext fun i j => by
    by_cases z : H.wt i - H.wt j ∈ Λ
    · exact (congrArg q (if_pos z)).trans (ht _)
    · exact (congrArg q (if_neg z)).trans ((map_zero q).trans (aux_iff_lem_1332.2 a.2 i j z).symm)
  have sg : g ∈ AuxStruct242 H A Λ := fun i j z => if_neg z
  have hI : ∀ x, (ad H.L A (g *ᵥ x) * g - g * ad H.L A x).map q = 0 := fun x => by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_mul, Matrix.map_mul, ← aux_eq_lem_10227, ← aux_eq_lem_10227, ← aux_eq_lem_1058, e, a.1.2, sub_self]
  have N := aux_sym_962 (L.aux_sym_5248 H.L A) L.aux_eq_lem_10312 L.aux_sym_211 (aux_sym_8755 γ.aux_sym_9261) (fun y => by
      rw [← L.aux_eq_lem_15803, ← mul_nonsing_inv_cancel_right _ (ad H.L A y)ᵀ γ.aux_sym_9261, L.aux_eq_lem_351, neg_mul, mul_neg, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ γ.aux_sym_9261])
    sq (mul_nonsing_inv _ (un g e)) (fun x i j => congrFun₂ (hI x) i j) rfl
  simp only [← L.aux_eq_lem_15803] at N
  refine (fun {f : aux_sym_5046 n A} (N : L.aux_sym_10576 H.L f) (s : f ∈ AuxStruct242 H A Λ) (e' : f.map q = h) =>
    (⟨f, ⟨⟨(isUnit_iff_isUnit_det _).2 (un _ e'), N⟩, aux_iff_lem_1332.1 s⟩, e'⟩ : ∃ g, auxDef_3608 H Λ g ∧ g.map q = h)) N
      (sub_mem sg (sum_mem fun i _ => ?_)) ?_
  · have s1 := aux_sym_5566.aux_mem_lem_393 (H := H) (R := A) (S := {H.wt i}) rfl
    refine aux_sym_5566.aux_mem_lem_1909 (S := {v | v + H.wt i ∈ Λ}) (S' := {v | v - H.wt i ∈ Λ})
      (aux_sym_5566.aux_sym_3170 (aux_sym_5566.aux_sym_3569 sg (aux_sym_8686 γ (S := {-H.wt i}) fun b z => ?_) ?_)) (sub_mem (aux_sym_5566.aux_mem_lem_1909 (S := {v | v - H.wt i ∈ Λ})
        (aux_sym_5566.aux_sym_3170 (aux_sym_5566.aux_sym_3569 sg s1 ?_)) sg fun v x w y => ?_) (aux_sym_5566.aux_mem_lem_1909 sg (aux_sym_5566.aux_sym_3170 s1) ?_)) fun v x w y => ?_
    · rw [mulVec_mulVec, mul_nonsing_inv _ γ.aux_sym_9261, one_mulVec]; exact Pi.single_eq_of_ne (fun f => z (by rw [f]; rfl)) _
    · rintro v x _ rfl; simpa using x
    · rintro v x _ rfl; simpa using x
    · have := Λ.add_mem x y; rwa [sub_add_eq_add_sub] at this
    · rintro v x _ rfl; simpa using x
    · exact Set.mem_of_eq_of_mem (show v + w = v + H.wt i + (w - H.wt i) by abel) (Λ.add_mem x y)
  · rw [Matrix.map_sub _ (map_sub q), e, sub_eq_self, ← RingHom.mapMatrix_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [RingHom.mapMatrix_apply, Matrix.map_mul, hI, mul_zero]

theorem aux_iff_lem_1207 : aux_sym_7783 p k g g' ↔ g.map (mk (span {(p : A) ^ k})) = g'.map (mk (span {(p : A) ^ k})) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem aux_lem_3528 : aux_sym_7783 p k g g' ↔ ∃ X, g = g' + (p : A) ^ k • X := ⟨fun h => by
    choose X hX using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of X, eq_add_of_sub_eq' (Matrix.ext hX)⟩,
  fun ⟨X, e⟩ i j => Ideal.mem_span_singleton.2 ⟨X i j, congrFun₂ (sub_eq_of_eq_add' e) i j⟩⟩
theorem aux_lem_22314 : aux_sym_7783 p k g g := aux_iff_lem_1207.2 rfl
theorem aux_lem_28225 (h : aux_sym_7783 p k g g') : aux_sym_7783 p k g' g := aux_iff_lem_1207.2 (aux_iff_lem_1207.1 h).symm
theorem aux_lem_28918 (h : aux_sym_7783 p k g g') (h' : aux_sym_7783 p k g' g'') : aux_sym_7783 p k g g'' := aux_iff_lem_1207.2 ((aux_iff_lem_1207.1 h).trans (aux_iff_lem_1207.1 h'))
theorem aux_lem_31598 {f f' : aux_sym_5046 n A} (h : aux_sym_7783 p k g g') (h' : aux_sym_7783 p k f f') : aux_sym_7783 p k (g * f) (g' * f') :=
  aux_iff_lem_1207.2 (by rw [Matrix.map_mul, Matrix.map_mul, aux_iff_lem_1207.1 h, aux_iff_lem_1207.1 h'])
theorem aux_lem_19316 {j : ℕ} (e : j ≤ k) (h : aux_sym_7783 p k g g') : aux_sym_7783 p j g g' := fun a b =>
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e) (h a b)
theorem aux_lem_25242 (h : aux_sym_7783 p k g g') (f : A →+* B) : aux_sym_7783 p k (g.map f) (g'.map f) := fun i j => Ideal.mem_span_singleton.2 (by
  simpa using map_dvd f (Ideal.mem_span_singleton.1 (h i j)))
theorem aux_lem_10675 : aux_sym_7783 p 0 g g' := fun _ _ => Ideal.mem_span_singleton.2 (by simp)
theorem of_det_lem_5 {f : aux_sym_5046 n A} (u : IsUnit f.det) (h : aux_sym_7783 p k (g * f) (g' * f)) : aux_sym_7783 p k g g' := by
  simpa only [mul_nonsing_inv_cancel_right _ _ u] using aux_lem_31598 h (aux_lem_22314 (g := f⁻¹))
theorem eq_of_ring_hom_lem_192 (h : aux_sym_7783 p (k + 1) g g') {f : A →+* B} (e : (p : B) = 0) : g.map f = g'.map f := Matrix.ext fun i j =>
  sub_eq_zero.1 (by simpa [e] using aux_lem_25242 h f i j)
theorem aux_decl_381 (P : AuxNs4262 p A) {x : A} (h : ∀ j, mk (span {(p : A) ^ j}) x = 0) : x = 0 :=
  aux_sym_5200.aux_lem_465 P.2 fun j => Ideal.span_singleton_pow (p : A) j ▸ Ideal.Quotient.eq_zero_iff_mem.1 (h j)
theorem aux_lem_11361 (P : AuxNs4262 p A) {x : A} (h : IsUnit (mk (span {(p : A) ^ (k + 1)}) x)) : IsUnit x :=
  haveI := isLocalHom_of_le_jacobson_bot (span {(p : A) ^ (k + 1)})
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ (aux_sym_211 P) _ k.succ_pos))
  (isUnit_map_iff _ x).1 h
theorem aux_lem_24219 (P : AuxNs4262 p A) (h : ∀ j, auxDef_3608 H Λ (g.map (mk (span {(p : A) ^ j})))) : auxDef_3608 H Λ g :=
  ⟨⟨(isUnit_iff_isUnit_det _).2 (aux_lem_11361 (k := 0) P (by rw [RingHom.map_det]; exact det_lem_27 (h 1))), fun x => Matrix.ext fun a b =>
    sub_eq_zero.1 (aux_decl_381 P fun j => by
      have := (h j).1.2 (mk _ ∘ x)
      rw [aux_eq_lem_1058, aux_eq_lem_10227, aux_eq_lem_10227, ← Matrix.map_mul, ← Matrix.map_mul] at this
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ this a b)))⟩,
   aux_iff_lem_1332.1 fun a b z => aux_decl_381 P fun j => aux_iff_lem_1332.2 (h j).2 a b z⟩
theorem aux_exists_lem_354 (γ : aux_sym_8465 H A) (P : AuxNs4262 p A) (a : auxDef_3608 H Λ (g.map (mk (span {(p : A) ^ (k + 1)})))) :
    ∃ g', auxDef_3608 H Λ g' ∧ aux_sym_7783 p (k + 1) g' g := by
  have le : ∀ {i j : ℕ}, i ≤ j → span {(p : A) ^ j} ≤ span {(p : A) ^ i} := fun e =>
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e)
  let X := fun j => {f : aux_sym_5046 n A // auxDef_3608 H Λ (f.map (mk (span {(p : A) ^ (k + 1 + j)})))}
  have st : ∀ j (f : X j), ∃ f' : X (j + 1), aux_sym_7783 p (k + 1 + j) f'.1 f.1 := fun j f => by
    obtain ⟨y, hy, e⟩ := aux_sym_7449 (γ.map (mk _)).toAuxStruct77 (Ideal.Quotient.factor (le (k + 1 + j).le_succ))
      (Ideal.Quotient.factor_surjective _) (fun x hx y hy => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine (map_mul _ x y).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (j := k + 1 + j + (k + 1 + j)) (by omega) ?_))
        rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]
        exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 hx) (Ideal.Quotient.eq_zero_iff_mem.1 hy)) f.2
    choose t ht using fun a b => Ideal.Quotient.mk_surjective (y a b)
    obtain rfl : (of t).map (mk _) = y := Matrix.ext ht
    exact ⟨⟨of t, hy⟩, aux_iff_lem_1207.2 e⟩
  choose F hF using st
  let s : ∀ j, X j := Nat.rec ⟨g, a⟩ F
  have hs : ∀ j, aux_sym_7783 p (k + 1 + j) (s (j + 1)).1 (s j).1 := fun j => hF j _
  choose t ht using fun a b => aux_sym_5200.aux_mem_lem_33 P.2 (fun j => (s j).1 a b) fun j =>
    Ideal.span_singleton_pow (p : A) j ▸ aux_lem_19316 (by omega) (aux_lem_28225 (hs j)) a b
  have ht' : ∀ j, aux_sym_7783 p j (of t) (s j).1 := fun j => aux_lem_28225 fun a b => Ideal.span_singleton_pow (p : A) j ▸ ht a b j
  have h0 : ∀ j, aux_sym_7783 p (k + 1) (s j).1 g := Nat.rec aux_lem_22314 fun j h => aux_lem_28918 (aux_lem_19316 (by omega) (hs j)) h
  exact ⟨of t, aux_lem_24219 P fun j => aux_iff_lem_1207.1 (ht' j) ▸ of_ring_hom_lem_48 (s j).2 (Ideal.Quotient.factor (le (by omega))), 
    aux_lem_28918 (ht' (k + 1)) (h0 (k + 1))⟩

theorem aux_sym_4101 : auxDef_6595 := fun _ _ _ σ => let ⟨c, c0, aux_sym_9587⟩ := σ.aux_sym_9587
  ⟨c, c0, fun _ _ _ hp hc _ A _ _ k P aux_sym_5270 => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_5270.ne'
    exact aux_exists_lem_354 (aux_sym_9587 c le_rfl A (of_prime_lem_152 hp hc (aux_sym_211 P))).1 P⟩

end aux_sym_6671.aux_sym_6390.AuxNs4163
