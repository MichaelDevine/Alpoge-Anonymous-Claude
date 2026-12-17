import Proofs.Matrix.MatrixDetIdeal13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix
open aux_sym_7836 (AuxNs4060)
variable {n l p N M : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : aux_sym_5046 n A} {Z : aux_sym_3583 n A} {φ : A →+* A}

theorem aux_sym_6874 {I J : Ideal A} (h : ∀ a ∈ I, (p : A) * φ a ∈ J) (P : aux_sym_5046 n A) {v v' : aux_sym_3583 n A} (e : ∀ i, v i - v' i ∈ I) :
    Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v)) = Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v')) := funext fun i =>
  Ideal.Quotient.eq.2 (by
    have := h _ (sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (P i j) (e j))
    simp only [mul_sub, Finset.sum_sub_distrib, map_sub] at this
    exact this)

namespace AuxStruct77
variable (E : AuxStruct77 H μ A)
include E
theorem aux_lem_18806 (a : aux_sym_1456 p H μ Λ G) : aux_sym_10408 p H Λ 1 G := by
  obtain ⟨g, a, rfl⟩ := a
  exact aux_lem_9223 (N := 1) ⟨fun x => (pow_one (p : A)).symm ▸ E.aux_eq_lem_7882 x, ⟨_, E.aux_eq_lem_639⟩, aux_lem_25459 (H := H) (S := Λ) Λ.zero_mem _⟩ (aux_lem_9638 a)
theorem aux_lem_16377 (a : aux_sym_1456 p H μ Λ G) (N : ℕ) : aux_sym_10408 p H Λ N (aux_decl_495 φ G N) := by
  induction N with
  | zero => exact aux_lem_9638 aux_lem_28096
  | succ N ih => exact aux_lem_9223 (of_ring_hom_lem_14 ih φ) (E.aux_lem_18806 a)
theorem ring_hom_lem_5 (a : Pair p H μ Λ φ N G G' Γ) : Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (aux_sym_7757 φ G Γ N) :=
  ⟨⟨a.wn.1, of_ring_hom_lem_53 a.wn.2 _⟩, two_mul N ▸ aux_lem_9223 (of_ring_hom_lem_14 a.up _) (E.aux_lem_16377 a.wn.1 N),
    aux_sym_828 (G' := G.map (φ ^ N : A →+* A)) (ring_hom_eq_lem_66 N).symm (aux_decl_902 a.aux_sym_1126 _ ((pow_succ' φ N).symm.trans (pow_succ φ N)))⟩
theorem aux_lem_31126 (r : IsRegular (p : A)) (a : aux_sym_10408 p H Λ N Γ) (b : AuxNs6441 H (-μ) Γ) : AuxNs1402 H μ Λ (Γ *ᵥ E.h - (p : A) ^ N • E.h) := by
  have s : aux_sym_8288 H Λ E.h := fun i h => by rw [show H.wt i = 0 from E.aux_lem_11758 i h]; exact Λ.zero_mem
  have := E.aux_sym_8367 (S := {s | s ⬝ᵥ μ < 0}) ((aux_iff_lem_1697.1 b).aux_lem_114 _ (aux_sym_5810 r a) (k := ad H.L A (Γ *ᵥ E.h - (p : A) ^ N • E.h))
    (fun i j z => by
      rw [L.aux_sym_6328, L.aux_sym_8511, sub_mul, ← a.1, E.aux_eq_lem_6403, smul_mul_assoc, ← smul_sub, aux_sym_6867, Matrix.smul_apply, Matrix.sub_apply,
        mul_diagonal, diagonal_mul] at z
      have h1 : H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ := fun e => z (by rw [e, mul_comm, sub_self, smul_zero])
      have h2 := mt (b i j) fun e => z (by simp [e])
      simp only [Set.mem_setOf, sub_dotProduct, dotProduct_neg] at h2 ⊢
      omega) fun s a t (b : 0 ≤ t ⬝ᵥ (-μ)) => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega)
  refine fun i z => ⟨?_, (sub_eq_add_neg (Γ *ᵥ E.h) _ ▸ (aux_sym_5458.aux_sym_192 (H := H) (S := Λ) a.2.2 s fun _ s _ t => Λ.add_mem s t).add
    (s.smul _).aux_sym_191 :) i z⟩
  have : H.wt i ⬝ᵥ μ < 0 := this i z
  have := abs_le.1 (E.w i)
  omega
theorem aux_lem_7469 (a : auxDef_3608 H Λ g) (b : AuxNs6441 H (-μ) g) (z : AuxNs1402 H μ Λ Z) : AuxNs1402 H μ Λ (g *ᵥ Z) := fun i e => by
  have : H.wt i ⬝ᵥ μ ≤ -1 := (aux_iff_lem_1697.1 b).aux_sym_192 (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ ≤ -1}) (fun i e => (z i e).1)
    (fun s (a : 0 ≤ s ⬝ᵥ (-μ)) t b => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega) i e
  have := abs_le.1 (E.w i)
  exact ⟨by omega, aux_sym_5458.aux_sym_192 (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 (fun i e => (z i e).2) (fun _ s _ t => Λ.add_mem s t) i e⟩
theorem aux_sym_302 (r : IsRegular (p : A)) (a : auxDef_3608 H Λ g) (b : AuxNs6441 H (-μ) g) : ∃ Y, AuxNs1402 H μ Λ Y ∧ ∀ (c : A) Z, AuxNs1402 H μ Λ Z →
    (aux_sym_2935 p H μ A * g) *ᵥ (c • E.h + Z) = (c * p) • E.h + (p : A) ^ 2 • (c • Y + g *ᵥ Z) := by
  have y := E.aux_lem_31126 r (aux_lem_9638 a) b
  have d : ∀ (s : ℤ) (x : aux_sym_3583 n A), aux_sym_8288 H {v | v ⬝ᵥ μ = s} x → aux_sym_2935 p H μ A *ᵥ x = (p : A) ^ (1 - s).toNat • x := fun s x h =>
    funext fun i => by
      by_cases z : x i = 0
      · simp [aux_sym_2935, mulVec_diagonal, z]
      · rw [aux_sym_2935, mulVec_diagonal, show H.wt i ⬝ᵥ μ = s from h i z]; rfl
  rw [pow_zero, one_smul] at y
  refine ⟨_, y, fun c Z z => ?_⟩
  have e1 : aux_sym_2935 p H μ A *ᵥ E.h = (p : A) ^ 1 • E.h := d 0 _ fun i e => (congrArg (· ⬝ᵥ μ) (E.aux_lem_11758 i e)).trans (zero_dotProduct μ)
  have e2 : aux_sym_2935 p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (y i e).1
  have aux_sym_7858 : aux_sym_2935 p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (E.aux_lem_7469 a b z i e).1
  rw [mulVec_sub, e1] at e2
  rw [← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, aux_sym_7858, eq_add_of_sub_eq e2]
  module
theorem aux_sym_156 (P : AuxNs4262 p A) (φ : A →+* A) (a : aux_sym_1456 p H μ Λ G) (u : IsUnit (aux_decl_814 H μ G)) : ∃ k g, auxDef_3608 H Λ k ∧ AuxNs6441 H μ k ∧
    auxDef_3608 H Λ g ∧ AuxNs6441 H (-μ) g ∧ AuxNs4985 φ G (aux_sym_2935 p H μ A * g) k := by
  classical
  obtain ⟨g, a, rfl⟩ := a
  have := P.2
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ : ∃ Q : aux_sym_5046 n A, (∀ v, AuxNs1402 H (-μ) Λ (Q *ᵥ v)) ∧ ∀ v, AuxNs1402 H (-μ) Λ v → Q *ᵥ v = v :=
    ⟨diagonal fun i => if H.wt i ⬝ᵥ (-μ) = -1 ∧ H.wt i ∈ Λ then 1 else 0, fun v i e => by_contra fun c => e (by
      rw [mulVec_diagonal, ite_eq_right c, zero_mul]), fun v h => funext fun i => by
      by_cases z : v i = 0
      · rw [mulVec_diagonal, z, mul_zero]
      · rw [mulVec_diagonal, ite_eq_left (h i z), one_mul]⟩
  have lo : ∀ v, AuxNs1402 H (-μ) Λ (φ ∘ (Q *ᵥ v)) := fun v => aux_sym_8288.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (aux_sym_1323 v) φ
  have aux_sym_1524 : ∀ v, auxDef_3608 H Λ (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g) := fun v =>
    aux_lem_31527 (E.aux_sym_191.aux_lem_4144 (aux_sym_8288.smul (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (lo v) _)) a
  have un : ∀ v, IsUnit (aux_decl_406 H (-μ) (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g)) := fun v =>
    E.aux_sym_191.of_ideal_lem_83 (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : A)})) (by
      rw [Matrix.map_mul, E.aux_eq_lem_8174, show Ideal.Quotient.mk _ ∘ ((p : A) • φ ∘ (Q *ᵥ v)) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), aux_eq_lem_5043, one_mul, ← aux_lem_25242]
      exact ((isUnit_iff_isUnit_det _).2 (det_eq_lem_82 (g := g) ▸ u)).map (RingHom.mapMatrix _))
  choose T hT using fun v => (E.aux_sym_191.aux_sym_7269 (aux_sym_1524 v) (un v)).exists
  obtain ⟨v, e, -⟩ := aux_sym_35 (Ideal.span {(p : A)}) (fun v => -T v) fun k v v' h i => by
    have m := fun v => And.intro (aux_sym_8288.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
      (aux_decl_667 (hT v).2 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
    have b := (E.aux_sym_191.map (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1)))).aux_sym_7269 (of_ring_hom_lem_48 (aux_sym_1524 v') _)
      (of_ring_hom_lem_51 (un v') (Ideal.Quotient.mk _))
    simp only [Matrix.map_mul, E.aux_eq_lem_8174] at m b
    have m1 := m v
    rw [aux_sym_6874 (fun a h => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
      rw [pow_succ']
      exact mul_dvd_mul_left _ (by simpa using map_dvd φ h)) Q h] at m1
    exact neg_sub_neg (T v i) (T v' i) ▸ Ideal.Quotient.eq.1 (congrFun (b.unique (m v') m1) i)
  have z : AuxNs1402 H (-μ) Λ v := e ▸ aux_sym_8288.aux_sym_191 (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1
  have t := hT v
  have aux_sym_1524 := aux_sym_1524 v
  have lo := lo v
  rw [neg_eq_iff_eq_neg.1 e] at t
  rw [aux_sym_1492 v z] at t aux_sym_1524 lo
  have s : aux_sym_5458 H (aux_sym_233 μ) (ad H.L A v) := aux_sym_8288.ad fun i e => show 0 ≤ _ ⬝ᵥ μ by
    have := (z i e).1
    rw [dotProduct_neg] at this; omega
  refine ⟨ex H v, _, E.aux_sym_191.aux_lem_4144 z, aux_iff_lem_1697.2 (((aux_lem_25459 (aux_sym_233 μ).zero_mem _).add s).add (aux_sym_5458.smul (sq (ad H.L A v) ▸
    s.mul s fun _ s _ t => (aux_sym_233 μ).add_mem s t) _)), aux_lem_31527 aux_sym_1524 (E.aux_sym_191.aux_lem_4144 t.1), t.2, ?_⟩
  rw [AuxNs4985, mul_assoc, mul_assoc, E.aux_sym_191.aux_eq_lem_14751 z, mul_one, E.aux_eq_lem_8174, ← mul_assoc, ← mul_assoc, E.aux_eq_lem_7915 lo]
theorem aux_decl_171 (P : AuxNs4262 p A) (a : auxDef_3608 H Λ g') (b : AuxNs6441 H (-μ) g) (b' : AuxNs6441 H (-μ) g')
    (c : AuxNs4985 φ (aux_sym_2935 p H μ A * g) (aux_sym_2935 p H μ A * g') Γ) (u : IsUnit g.det) : AuxNs6441 H (-μ) Γ := by
  have := P.2
  have e : aux_sym_2935 p H μ A * (g' * Γ * g⁻¹) = Γ.map φ * aux_sym_2935 p H μ A := by
    rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
  have k : ∀ k i j, H.wt i ⬝ᵥ (-μ) < H.wt j ⬝ᵥ (-μ) → (p : A) ^ k ∣ Γ i j := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : AuxNs6441 H (-μ) ((g' * Γ * g⁻¹).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ (k + 1)}))) := fun i j h => by
        have e := congrFun₂ e i j
        have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
        obtain ⟨w, hw⟩ := ih i j h
        rw [dotProduct_neg, dotProduct_neg] at h
        obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + (d + 1) :=
          ⟨(H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ - 1).toNat, by omega⟩
        rw [aux_sym_2935, diagonal_mul, mul_diagonal, hd, pow_add, mul_left_comm, map_apply, hw, map_mul, map_pow, map_natCast] at e
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨φ w * p ^ d, ((P.1.pow _).left e).trans (by ring)⟩)
      have := aux_sym_3805 (aux_sym_3805 (aux_decl_667 (aux_lem_100 b' (det_lem_27 a)) (Ideal.Quotient.mk _)) this) (aux_decl_667 b (Ideal.Quotient.mk _))
      rw [← Matrix.map_mul, ← Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
        nonsing_inv_mul_cancel_left _ _ (det_lem_27 a)] at this
      exact fun i j h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (this i j h))
  exact fun i j h => IsHausdorff.haus (I := Ideal.span {(p : A)}) inferInstance _ fun m => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact k m i j h
theorem left {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : auxDef_3608 H Λ k) (b : AuxNs6441 H μ k) (z : AuxNs1402 H μ Λ Z)
    (h : AuxNs6441 H μ (ex H (π • Z) * (k * Γ))) : ∃ Y, AuxNs1402 H μ Λ Y ∧ AuxNs6441 H μ (ex H (π • Y) * Γ) := by
  have x := aux_lem_31527 (E.aux_lem_4144 (aux_sym_8288.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)) a
  obtain ⟨Y, ⟨y, e⟩, -⟩ := E.exists_of_ideal_lem r j x fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.aux_eq_lem_8174, show Ideal.Quotient.mk _ ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), aux_eq_lem_5043, one_mul]
    exact aux_decl_667 b _ : AuxNs6441 H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  have y' := aux_sym_8288.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y π
  refine ⟨-Y, aux_sym_8288.aux_sym_191 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y, ?_⟩
  have := aux_sym_3805 (aux_lem_100 e (det_lem_27 (aux_lem_31527 x (E.aux_lem_4144 y')))) h
  rwa [Matrix.mul_inv_rev, ← mul_assoc (ex H _) k, mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_lem_27 x),
    inv_eq_left_inv (E.aux_eq_lem_14751 y'), ← smul_neg] at this
end AuxStruct77

theorem aux_sym_4114 (aux_sym_6886 : powerSeriesIdealRingHomDef) : ringHomDef_157 := of_ideal_prime_lem_8 fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.ring_hom_lem_5 a, fun k _ h => ⟨of_det_lem_7 h (aux_sym_5810 P.1 a.up), (aux_sym_3805 · h)⟩, ?_⟩
  rintro m ψ _ aux_sym_3778 _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, aux_sym_7858, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, aux_sym_9003⟩, ⟨a2, aux_sym_6212⟩, ⟨a3, aux_sym_2337⟩, aux_sym_6438, aux_sym_4882⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := aux_eq_lem_12943 P.1 e
  have o : ∀ M : aux_sym_5046 n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : aux_sym_4890 m A →+* A) = M := fun M => rfl
  have aux_sym_755 := aux_decl_902 a.aux_sym_1126 MvPowerSeries.C (RingHom.ext w.2.2.2)
  have aux_sym_6595 := congrArg (·.map ψ) e2
  have aux_sym_8197 := congrArg (·.map MvPowerSeries.constantCoeff) aux_sym_7858
  simp only [AuxNs4985, Matrix.map_mul, eq_of_ring_hom_lem_222, o, aux_sym_6212, aux_sym_4882, mul_one] at aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197
  refine ⟨⟨⟨⟨_, aux_lem_31527 (aux_lem_31527 (aux_lem_28887 (of_ring_hom_lem_48 a3 ψ)) (of_ring_hom_lem_48 b _)) a1, rfl⟩, _, aux_lem_31527 (aux_lem_31527 (of_ring_hom_lem_48 b' MvPowerSeries.C) a2) (aux_lem_28887 aux_sym_6438), ?_⟩,
    by simpa using aux_lem_9223 (aux_lem_9638 (p := p) aux_sym_6438) (of_ring_hom_lem_14 a.up _), ?_⟩, ?_, aux_sym_8197, by rw [Matrix.map_mul, aux_sym_4882, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← aux_sym_7858, mul_nonsing_inv_cancel_right _ _ (det_lem_27 aux_sym_6438)]
  · rw [AuxNs4985, ← mul_assoc, aux_sym_7858, mul_assoc, e1, ← mul_assoc, aux_sym_755, Matrix.map_mul, ← mul_assoc _ (aux_sym_2935 p H μ _) (_ * α), mul_assoc (β'.map ψ),
      aux_sym_6595, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← aux_sym_2337]
      exact Matrix.ext fun i j => DFunLike.congr_fun (eq_of_ring_hom_lem_23 aux_sym_6886 hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_222, aux_lem_25977 (det_lem_27 (of_ring_hom_lem_48 a3 ψ)), this, inv_one, one_mul, o, aux_sym_9003, mul_one]
theorem aux_sym_61 : ringHomDef_155 := of_ideal_prime_lem_8 fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, aux_sym_5336, aux_sym_5555, g1, g2, c⟩ := E.aux_sym_156 P φ a.wn.1 u
  obtain ⟨k', g', k1', aux_sym_1630, aux_sym_5354, h_step_54695, c'⟩ := E.aux_sym_156 P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', aux_sym_5354, rfl⟩, aux_lem_6271 k1' a.up (aux_lem_28887 aux_sym_5336),
    aux_sym_828 (aux_sym_7539 c (det_lem_27 aux_sym_5336)) (aux_sym_828 a.aux_sym_1126 c')⟩
  have e0 : aux_sym_7757 φ (aux_sym_2935 p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * aux_sym_7757 φ G Γ N := by
    rw [aux_sym_7757, aux_sym_7757, mul_assoc, ring_hom_eq_lem_82 c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (det_lem_27 aux_sym_5336),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, AuxNs1402 H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.aux_lem_31126 P.1 b.up (E.aux_decl_171 P aux_sym_5354 g2 h_step_54695 b.aux_sym_1126 (det_lem_27 g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.aux_sym_302 P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.aux_sym_302 P.1 aux_sym_5354 h_step_54695
  have e := congrArg (· *ᵥ E.h) b.aux_sym_1126
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.aux_sym_5682 φ E, aux_eq_lem_1058, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => aux_sym_27 l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, AuxNs1402 H μ Λ X ∧ aux_decl_495 φ (aux_sym_2935 p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [aux_decl_495, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, aux_sym_2778, y⟩ := E.aux_sym_302 P.1 (of_ring_hom_lem_48 aux_sym_5354 (φ ^ j)) (aux_decl_667 h_step_54695 _)
      refine ⟨_, aux_sym_8288.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (aux_sym_8288.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) aux_sym_2778 ((p : B) ^ d)) (E.aux_lem_7469 (of_ring_hom_lem_48 aux_sym_5354 (φ ^ j)) (aux_decl_667 h_step_54695 _) x), ?_⟩
      rw [ring_hom_eq_lem_66, ← mulVec_mulVec, e, Matrix.map_mul, eq_of_ring_hom_lem_222, y _ _ (aux_sym_8288.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := aux_sym_8288.aux_sym_191 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := aux_sym_8288.smul x' (p : B)
  rw [mulVec_mulVec, ring_hom_eq_lem_82 b.aux_sym_1126, ← aux_sym_7757] at e
  have U := (aux_lem_9223 (aux_lem_9638 (E.aux_lem_4144 x'')) (E.ring_hom_lem_5 b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.aux_eq_lem_10024 x'', E.aux_lem_1198 x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.aux_sym_8511, smul_mul_assoc, E.aux_eq_lem_6403] at U
  refine E.left P.1 (aux_sym_211 P) (of_ring_hom_lem_48 k1' (φ ^ N)) (aux_decl_667 aux_sym_1630 _) x' ?_
  rw [← e0, ← mul_assoc]
  refine aux_sym_3805 (fun i j h => ?_) aux_sym_5555
  have := congrFun₂ (aux_eq_lem_12856 (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, aux_sym_6438⟩ := abs_le.1 (E.w j)
  rw [aux_sym_6867, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * aux_sym_7757 φ _ Δ N : aux_sym_5046 n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.aux_sym_105
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2

end aux_sym_6671.aux_sym_4504.aux_sym_6424
