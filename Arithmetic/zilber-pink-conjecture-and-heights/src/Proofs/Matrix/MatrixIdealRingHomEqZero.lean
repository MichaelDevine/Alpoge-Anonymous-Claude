import Proofs.Matrix.MatrixDetIdealMem
import Proofs.Derivation.DerivationMvpolyPoly61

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
variable {T : Type} [CommRing T] {i : A →+* B} {φ : A →+* A} {ψ : B →+* B} {χ : T →+* T}

theorem pm (f : A →+* B) : aux_sym_6695 p A ≤ (aux_sym_6695 p B).comap f := (Ideal.span_singleton_le_iff_mem _).2 (by
  rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
theorem aux_sym_874 (z : (p : B) = 0) (f : A →+* B) : ∀ a ∈ aux_sym_6695 p A, f a = 0 := fun a g => by simpa [aux_sym_6695, z] using pm f g
theorem ring_hom_lem_20 : AuxNs2954 p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem of_ring_hom_lem_223 {i' : B →+* T} (h : AuxNs2954 p i) (h' : AuxNs2954 p i') : AuxNs2954 p (i'.comp i) :=
  let ⟨f, a, b⟩ := h; let ⟨f', a', b'⟩ := h'
  ⟨f'.comp f, RingHom.Etale.stableUnderComposition f f' a a', by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, b', RingHom.comp_assoc]⟩
theorem aux_sym_202 (l : Lift p φ) (i : A →+* B) (x) : mk (aux_sym_6695 p B) (i (φ x)) = mk _ (i x) ^ p := by
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub]; exact pm i (l x)
theorem eq_of_ring_hom_prime_lem_4 (el : aux_sym_8539) (hp : p.Prime) (P : AuxNs4262 p B) (e : AuxNs2954 p i) (Q : AuxNs4262 p T) {z z' : B →+* T} (h : z.comp i = z'.comp i)
    (h' : (mk (aux_sym_6695 p T)).comp z = (mk _).comp z') : z = z' :=
  (el p _ _ T i hp P e _ Q.2 (Ideal.mem_span_singleton_self _) (z'.comp i) ((mk _).comp z') rfl).unique ⟨h', h⟩ ⟨rfl, rfl⟩
theorem eq_of_ring_hom_prime_lem_5 (el : aux_sym_8539) (hp : p.Prime) (P : AuxNs4262 p B) (e : AuxNs2954 p i) (Q : AuxNs4262 p T) (l : Lift p ψ) (l' : Lift p χ)
    (c : ψ.comp i = i.comp φ) {z : B →+* T} (c' : χ.comp (z.comp i) = (z.comp i).comp φ) : χ.comp z = z.comp ψ :=
  eq_of_ring_hom_prime_lem_4 el hp P e Q (c'.trans (congrArg z.comp c).symm)
    (RingHom.ext fun x => (aux_sym_202 l' (RingHom.id T) (z x)).trans (aux_sym_202 l z x).symm)
theorem eq_of_prime_lem_139 (el : aux_sym_8539) (hp : p.Prime) (P : AuxNs4262 p B) (e : AuxNs2954 p i) (l : Lift p φ) : ∃ ψ, Lift p ψ ∧ ψ.comp i = i.comp φ :=
  let ⟨ψ, ⟨a, b⟩, _⟩ := el p _ _ B i hp P e _ P.2 (Ideal.mem_span_singleton_self _) (i.comp φ) ((aux_sym_1707 hp aux_eq_zero_lem_1527).comp (mk _))
    (RingHom.ext fun x => (aux_sym_202 l i x).symm)
  ⟨ψ, fun x => Ideal.Quotient.eq.1 ((DFunLike.congr_fun a x).trans (map_pow (mk _) x p).symm), b⟩
theorem up (ex : aux_sym_9697) (P : AuxNs4262 p A) {f : A ⧸ aux_sym_6695 p A →+* T} (e : f.Etale) (aux_sym_4494 : f.Finite) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
    (q : B →+* T) (r : T →+* B ⧸ aux_sym_6695 p B), AuxNs4262 p B ∧ AuxNs2954 p i ∧ i.Finite ∧ Function.Surjective q ∧ q.comp i = f.comp (mk _) ∧
      r.comp q = mk _ := by
  obtain ⟨B, _, i, q, Q, s, k, c⟩ := ex p A T f P.1 e
  let E : (B ⧸ aux_sym_6695 p B) ≃+* T := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  have aux_sym_816 : E.symm.toRingHom.comp q = mk _ := RingHom.ext fun x => E.symm_apply_apply (mk _ x)
  have t : (E.symm.toRingHom.comp f).comp (mk _) = (mk _).comp i := by rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, aux_sym_816]
  exact ⟨B, _, i, q, _, Q, ⟨_, RingHom.Etale.stableUnderComposition _ _ e (.of_bijective E.symm.bijective), t⟩, of_ring_hom_lem_17 i P.2 Q.2
    (t ▸ ((RingHom.Finite.of_surjective _ E.symm.surjective).comp aux_sym_4494).comp (.of_surjective _ Ideal.Quotient.mk_surjective)), s, c, aux_sym_816⟩

structure aux_sym_5109 (p : ℕ) (H : AuxNs4060 n l) (Λ : aux_sym_5566.AuxStruct24 l) (φ : A →+* A) (u : aux_sym_5046 n A) (j k : ℕ) (i : A →+* B) (ψ : B →+* B) (h : aux_sym_5046 n B) :
    Prop where
  pad : AuxNs4262 p B
  aux_sym_4369 : AuxNs2954 p i
  fin : i.Finite
  aux_sym_4565 : Lift p ψ
  aux_sym_1126 : ψ.comp i = i.comp φ
  aut : auxDef_3608 H Λ h
  one : aux_sym_7783 p j h 1
  eq : aux_sym_7783 p k (h.map ψ * u.map i) h
  aux_sym_625 : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 →
    ∃ f' : B →+* F, f'.comp i = f ∧ h.map f' ∈ G H ⊤ (⊤ : Subring F)
  un : ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε, AuxNs4262 p T → Lift p χ → χ.comp y = y.comp φ → auxDef_3608 H Λ ε → aux_sym_7783 p j ε 1 →
    aux_sym_7783 p k (ε.map χ * u.map y) ε → ∃! z : B →+* T, z.comp i = y ∧ aux_sym_7783 p k (h.map z) ε
theorem aux_eq_lem_13814 (f : A →+* B) : (1 : aux_sym_5046 n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem aux_sym_5109.comp (el : aux_sym_8539) (hp : p.Prime) {u h u' h'} {i' : B →+* T} (a : aux_sym_5109 p H Λ φ u 0 k i ψ h) (b : aux_sym_5109 p H Λ ψ u' k (k + 1) i' χ h')
    (e : u' * h = h.map ψ * u.map i) : aux_sym_5109 p H Λ φ u 0 (k + 1) (i'.comp i) χ (h' * h.map i') := by
  have t : ∀ {S : Type} [CommRing S] {χ : S →+* S} {z : B →+* S} (ε : aux_sym_5046 n S), χ.comp z = z.comp ψ →
      (ε * h.map z).map χ * u.map (z.comp i) = ε.map χ * u'.map z * h.map z := fun {S} _ χ z ε c => by
    have : (h.map z).map χ = (h.map ψ).map z := Matrix.ext fun _ _ => DFunLike.congr_fun c _
    rw [Matrix.map_mul, mul_assoc, mul_assoc, ← Matrix.map_mul (f := z), e, Matrix.map_mul, this]; rfl
  refine ⟨b.pad, of_ring_hom_lem_223 a.aux_sym_4369 b.aux_sym_4369, b.fin.comp a.fin, b.aux_sym_4565, (congrArg (·.comp i) b.aux_sym_1126).trans (congrArg i'.comp a.aux_sym_1126),
    aux_lem_31527 b.aut (of_ring_hom_lem_48 a.aut _), aux_lem_10675, t h' b.aux_sym_1126 ▸ aux_lem_31598 b.eq aux_lem_22314, fun F _ _ f z => ?_, fun S _ χ y ε P l c v _ w => ?_⟩
  · obtain ⟨f, rfl, x⟩ := a.aux_sym_625 F f z
    obtain ⟨f, rfl, x'⟩ := b.aux_sym_625 F f z
    exact ⟨f, rfl, by rw [Matrix.map_mul]; exact mul_mem x' x⟩
  obtain ⟨z, ⟨rfl, aux_sym_619⟩, aux_sym_9717⟩ := a.un S χ y ε P l c v aux_lem_10675 (aux_lem_19316 k.le_succ w)
  have c' := eq_of_ring_hom_prime_lem_5 el hp a.pad a.aux_sym_4369 P a.aux_sym_4565 l a.aux_sym_1126 c
  have az := of_ring_hom_lem_48 a.aut z
  obtain ⟨ε, v', rfl⟩ : ∃ ε', auxDef_3608 H Λ ε' ∧ ε' * h.map z = ε := ⟨_, aux_lem_31527 v (aux_lem_28887 az), nonsing_inv_mul_cancel_right _ _ (det_lem_27 az)⟩
  rw [t ε c'] at w
  obtain ⟨z', ⟨aux_sym_2778, y2⟩, aux_sym_7049⟩ := b.un S χ z ε P l c' v' (of_det_lem_5 (det_lem_27 az) (by rw [one_mul]; exact aux_lem_28225 aux_sym_619)) (of_det_lem_5 (det_lem_27 az) w)
  refine ⟨z', ⟨congrArg (·.comp i) aux_sym_2778, by rw [Matrix.map_mul]; exact aux_lem_31598 y2 (aux_sym_2778 ▸ aux_lem_22314)⟩, fun h_step_48239 ⟨x1, aux_sym_9368⟩ => ?_⟩
  rw [Matrix.map_mul] at aux_sym_9368
  have o := aux_lem_31598 (aux_lem_25242 b.one h_step_48239) (aux_lem_22314 (g := (h.map i').map h_step_48239))
  rw [aux_eq_lem_13814, one_mul] at o
  obtain rfl : h_step_48239.comp i' = z := aux_sym_9717 _ ⟨x1, aux_lem_28918 (aux_lem_28225 o) (aux_lem_19316 k.le_succ aux_sym_9368)⟩
  exact aux_sym_7049 _ ⟨rfl, of_det_lem_5 (det_lem_27 az) aux_sym_9368⟩

def aux_sym_4960 (p k c : ℕ) (v : aux_sym_5046 n A) : aux_sym_5046 n A := (c : A) • 1 + (p : A) ^ k • v
theorem eq_of_ring_hom_lem_263 (v : aux_sym_5046 n A) (f : A →+* B) : (aux_sym_4960 p k c v).map f = aux_sym_4960 p k c (v.map f) := Matrix.ext fun a b => by
  simp [aux_sym_4960, one_apply, apply_ite f]
theorem aux_iff_lem_1176 (r : IsRegular (p : A)) : aux_sym_7783 p (k + 1) (aux_sym_4960 p k c g) (aux_sym_4960 p k c g') ↔ g.map (mk (aux_sym_6695 p A)) = g'.map (mk _) := by
  refine (forall₂_congr fun a b => ?_).trans Matrix.ext_iff
  rw [aux_sym_4960, aux_sym_4960, add_sub_add_left_eq_sub, ← smul_sub]
  exact (aux_iff_lem_885 r).trans Ideal.Quotient.eq.symm
theorem rel (ex : aux_sym_9697) (el : aux_sym_8539) (hp : p.Prime) (γ : aux_sym_8465 H A) (P : AuxNs4262 p A) (l : Lift p φ) {ι : Type} [Finite ι]
    (e : ∀ (T : Type) [CommRing T], aux_sym_5046 n T → ι → aux_sym_5046 n T)
    (nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (f : T →+* T') v s, e T' (v.map f) s = (e T v s).map f)
    {u u₀ u₁ w : aux_sym_5046 n A} (aux_sym_10153 : u₀ * u₁ = 1)
    (st : ∀ (T : Type) [CommRing T] (y : A →+* T) v, (p : T) = 0 → (∀ s, e T v s = 0) → ∀ s, e T (v * u₀.map y + w.map y) s = 0)
    (ms : ∀ (T : Type) [CommRing T] (y : A →+* T) v, aux_sym_7783 p (k + 1) (aux_sym_4960 p k c v * u.map y) (aux_sym_4960 p k c (v * u₀.map y + w.map y)))
    (xa : ∀ (T : Type) [CommRing T] (v : aux_sym_5046 n T), aux_sym_8465 H T → AuxNs4262 p T →
      (auxDef_3608 H Λ ((aux_sym_4960 p k c v).map (mk (span {(p : T) ^ (k + 1)}))) ↔ ∀ s, e _ (v.map (mk (aux_sym_6695 p T))) s = 0))
    (one : ∀ (T : Type) [CommRing T], aux_sym_7783 p k 1 ((c : T) • (1 : aux_sym_5046 n T)))
    (aux_sym_625 : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 → ∃ v, (∀ s, e F v s = 0) ∧
      v.map (· ^ p) * u₀.map f + w.map f = v ∧ aux_sym_4960 p k c v ∈ G H ⊤ (⊤ : Subring F)) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : aux_sym_5046 n B), aux_sym_5109 p H Λ φ u k (k + 1) i ψ h := by
  obtain ⟨B₀, _, f, h₀, aux_sym_4369, aux_sym_4494, x0, e0, un⟩ := aux_lem_17006 hp aux_eq_zero_lem_1527 e nat (u := u₀.map (mk _)) (u' := u₁.map (mk _)) (w := w.map (mk _))
    (by rw [← Matrix.map_mul, aux_sym_10153, aux_eq_lem_13814]) fun T _ y v => st T (y.comp (mk _)) v (eq_zero_of_ring_hom_lem_11 aux_eq_zero_lem_1527 y)
  obtain ⟨B, _, i, q, r, Q, et', h_step_45513, sq, aux_sym_2212, aux_sym_816⟩ := up ex P aux_sym_4369 aux_sym_4494
  obtain ⟨ψ, h_step_54460, h_step_27512⟩ := eq_of_prime_lem_139 el hp Q et' l
  obtain ⟨v, rfl⟩ : ∃ v : aux_sym_5046 n B, v.map q = h₀ := by
    choose t ht using fun a b => sq (h₀ a b)
    exact ⟨of t, Matrix.ext ht⟩
  have aux_sym_10744 : v.map (mk (aux_sym_6695 p B)) = (v.map q).map r := by rw [← aux_sym_816]; rfl
  obtain ⟨h, aux_sym_9766, hh⟩ := aux_exists_lem_354 (γ.map i) Q ((xa B v (γ.map i) Q).2 fun s => by rw [aux_sym_10744, nat, x0, Matrix.map_zero _ (map_zero _)])
  have aux_sym_2730 : ∀ {T : Type} [CommRing T] {χ : T →+* T} (y : A →+* T) {ε x : aux_sym_5046 n T}, AuxNs4262 p T → Lift p χ → aux_sym_7783 p (k + 1) ε (aux_sym_4960 p k c x) →
      (aux_sym_7783 p (k + 1) (ε.map χ * u.map y) ε ↔ (x.map (mk (aux_sym_6695 p T))).map (· ^ p) * u₀.map ((mk _).comp y) + w.map ((mk _).comp y) =
        x.map (mk _)) := fun {T} _ χ y ε x P l a => by
    have b := aux_lem_28918 (aux_lem_31598 (eq_of_ring_hom_lem_263 x χ ▸ aux_lem_25242 a χ) aux_lem_22314) (ms T y _)
    have : (x.map χ).map (mk (aux_sym_6695 p T)) = (x.map (mk (aux_sym_6695 p T))).map (· ^ p) := Matrix.ext fun _ _ => aux_sym_202 l (RingHom.id T) _
    rw [aux_iff_lem_1207, aux_iff_lem_1207.1 b, aux_iff_lem_1207.1 a, ← aux_iff_lem_1207, aux_iff_lem_1176 P.1, Matrix.map_add _ (map_add _), Matrix.map_mul, this]; rfl
  refine ⟨B, _, i, ψ, h, Q, et', h_step_45513, h_step_54460, h_step_27512, aux_sym_9766, aux_lem_28918 (aux_lem_19316 k.le_succ hh) (aux_lem_28918 (aux_lem_3528.2 ⟨v, rfl⟩) (aux_lem_28225 (one B))),
    (aux_sym_2730 i Q h_step_54460 hh).2 ?_, fun F _ _ y z => ?_, fun T _ χ y ε Q' l' _ a o b => ?_⟩
  · have := aux_eq_lem_6078 (u := u₀) (w := w) (y := f.comp (mk _)) e0 r
    rwa [← aux_sym_2212, ← RingHom.comp_assoc, aux_sym_816, ← aux_sym_10744] at this
  · obtain ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ := aux_sym_625 F y z
    obtain ⟨s, ⟨s1, s2⟩, -⟩ := un F (Ideal.Quotient.lift _ y (aux_sym_874 z y)) x x1 aux_sym_9368
    exact ⟨s.comp q, by rw [RingHom.comp_assoc, aux_sym_2212, ← RingHom.comp_assoc, s1]; rfl,
      by rw [eq_of_ring_hom_lem_192 hh z, eq_of_ring_hom_lem_263]; exact (congrArg (aux_sym_4960 p k c) s2).symm ▸ aux_sym_9616⟩
  obtain ⟨x, rfl⟩ : ∃ x, ε = aux_sym_4960 p k c x := aux_lem_3528.1 (aux_lem_28918 o (one T))
  obtain ⟨s, ⟨s1, s2⟩, aux_sym_6786⟩ := un _ (Ideal.quotientMap _ y (pm y)) _ ((xa T x (γ.map y) Q').1 (of_ring_hom_lem_48 a _)) ((aux_sym_2730 y Q' l' aux_lem_22314).1 b)
  obtain ⟨z, ⟨aux_sym_7014, aux_sym_619⟩, aux_sym_9717⟩ := el p _ _ T i hp Q et' _ Q'.2 (Ideal.mem_span_singleton_self _) y (s.comp q)
    (by rw [RingHom.comp_assoc, aux_sym_2212, ← RingHom.comp_assoc, s1]; rfl)
  have t : ∀ z : B →+* T, aux_sym_7783 p (k + 1) (h.map z) (aux_sym_4960 p k c x) ↔ v.map ((mk (aux_sym_6695 p T)).comp z) = x.map (mk _) := fun z => by
    rw [aux_iff_lem_1207, aux_iff_lem_1207.1 (aux_lem_25242 hh z), ← aux_iff_lem_1207, eq_of_ring_hom_lem_263, aux_iff_lem_1176 Q'.1]; rfl
  refine ⟨z, ⟨aux_sym_619, (t z).2 (by rw [aux_sym_7014]; exact s2)⟩, fun z' ⟨aux_sym_2778, y2⟩ => aux_sym_9717 _ ⟨?_, aux_sym_2778⟩⟩
  have m : ((Ideal.quotientMap _ z' (pm z')).comp r).comp q = (mk (aux_sym_6695 p T)).comp z' := by rw [RingHom.comp_assoc, aux_sym_816]; rfl
  rw [← m, aux_sym_6786 ((Ideal.quotientMap _ z' (pm z')).comp r) ⟨Ideal.Quotient.ringHom_ext ?_, (congrArg (fun f : B →+* _ => v.map f) m).trans ((t z').1 y2)⟩]
  rw [RingHom.comp_assoc, ← aux_sym_2212, ← RingHom.comp_assoc, m, RingHom.comp_assoc, aux_sym_2778]; rfl

end aux_sym_6671.aux_sym_6390.AuxNs4163
