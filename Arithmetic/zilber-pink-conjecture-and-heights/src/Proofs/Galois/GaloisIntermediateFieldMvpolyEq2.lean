import Proofs.Galois.GaloisIntermediateFieldFinrankMem
import Proofs.Matrix.MatrixDetRingHomEq29
import Proofs.MvPolynomial.MvpolyMatrixSubmodule81
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq7

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_7188.aux_sym_9152
open Matrix MvPolynomial Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_10278.aux_sym_7733
open aux_sym_6671.aux_sym_7103.P (iff_of_complex_lem_70)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4014 AuxNs39)
open W (aux_sym_816 aux_sym_53 AuxNs79 aux_sym_4529 auxDef_4220)
variable {D D' : AuxStruct54} {C : D.AuxNs171} {C' : D'.AuxNs171} {M M' r r' q L : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} {z' : aux_sym_3583 D'.n ℝ → Fin r' → ℂ}
  {σ : ℂ ≃+* ℂ} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ}

variable (C M z) in
structure Eqv : Prop where
  pos : 0 < M ∧ 3 ∣ M
  ne : ∀ y ∈ D.X, z y ≠ 0
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, aux_sym_5591 (z y) (z y') → ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_47 γ y
  eqv : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ aux_sym_4014, σ a = a) → ∀ y y', AuxNs39 D.X (C.θ M) σ y y' → aux_sym_5591 (fun i => σ (z y i)) (z y')
theorem aux_eq_lem_9446 (s : ∀ a ∈ aux_sym_4014, σ a = a) (p : 0 < M) (d : 3 ∣ M) : σ (C.ζ M) = C.ζ M := s _ (iff_of_complex_lem_70.2 (C.base M p d).2)
theorem aux_sym_8248 {κ : Type} [Fintype κ] {u u' : κ → ℂ} (h : aux_sym_5591 (fun i => σ (u i)) u') : ∃ t : ℂ, t ≠ 0 ∧ ∀ n (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n → eval u' Q = t ^ n * σ (eval u (map σ.symm.toRingHom Q)) := by
  obtain ⟨t, t0, rfl⟩ := h
  refine ⟨t, t0, fun n Q h => (aux_sym_4804.aux_lem_5346 h _ _).trans (congrArg _ (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := eval fun i => σ (u i))
    (g := σ.toRingHom.comp ((eval u).comp (map σ.symm.toRingHom))) (fun a => by simp) fun i => by simp) Q))⟩
theorem aux_lem_19064 (aux_sym_1028 : complexDef_243) (aux_sym_1771 : aux_sym_298.auxDef_11976) {w Δ : ℕ} (E : AuxNs79 D M w z Δ) (Z : aux_sym_4529 D M w (C.θ M) z) : Eqv C M z := by
  obtain ⟨-, p, d, -⟩ := E.pos
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨⟨β, hβ⟩, -⟩ := aux_sym_1028 D
  have aux_sym_5690 : ∀ y ∈ D.X, z y ≠ 0 := fun y hy n => let ⟨J, aux_sym_5952⟩ := E.aux_sym_8220 β hβ y hy
    aux_sym_5952 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  refine ⟨⟨p, d⟩, aux_sym_5690, E.sep, fun σ s y y' h => ?_⟩
  obtain ⟨-, -, e, P, p1, ⟨x₀, x0, a, n0⟩, p2⟩ := Z
  obtain ⟨k, aux_sym_5270, wt⟩ := (C.base M p d).1.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_5270.ne'
  choose R r1 r2 using fun i j => (wt w _).1 ((by ring : w + w * k = (k + 1) * w) ▸ aux_lem_6664 (E.aux_sym_4243 i) (aux_sym_7250 (E.aux_sym_4243 j) k))
  have aux_sym_8277 : ∀ {n} {Q : MvPolynomial _ ℂ}, Q.IsHomogeneous n → D.AuxStruct153 M ((k + 1) * n) fun x => eval (C.θ M x) Q :=
    fun h => (wt _ _).2 ⟨_, h, fun _ _ => rfl⟩
  have pf : ∀ i, map σ.symm.toRingHom (P i) = P i := fun i => MvPolynomial.ext _ _ fun μ =>
    (coeff_map _ _ _).trans (σ.symm_apply_eq.2 (s _ (iff_of_complex_lem_70.2 ((p1 i).2 μ))).symm)
  obtain ⟨j, n⟩ := Function.ne_iff.1 (aux_sym_5690 y' h.2.1)
  refine aux_sym_4935 (fun o => aux_sym_5690 y h.1 (_root_.funext fun i => σ.map_eq_zero_iff.1 (congrFun o i))) (aux_sym_5690 y' h.2.1) fun i l => ?_
  have key := congrArg σ (aux_sym_10829 c (aux_lem_6664 (E.aux_sym_4243 i) (aux_sym_8277 ((r1 l j).map σ.symm.toRingHom))).1.1
    (aux_lem_6664 (E.aux_sym_4243 l) (aux_sym_8277 ((r1 i j).map σ.symm.toRingHom))).1.1 (aux_sym_8277 (p1 a).1).1.1 (fun x hx => mul_eq_mul_right_iff.2
      (or_iff_not_imp_right.2 fun n1 => ?_)) ⟨x₀, x0, n0⟩ y h.1)
  · obtain ⟨t, t0, ht⟩ := aux_sym_8248 h.2.2
    have a1 := (r2 l j y' h.2.1).trans (ht _ _ (r1 l j))
    have a2 := (r2 i j y' h.2.1).trans (ht _ _ (r1 i j))
    rw [map_mul, map_mul] at key
    exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (z y i) * a1 - σ (z y l) * a2 + t ^ w * key)
  obtain ⟨e1, e2⟩ := C.ex M σ p d (aux_eq_lem_9446 s p d)
  obtain ⟨x', u, m, g⟩ := e1 x hx
  obtain ⟨-, hx', h'⟩ := e2 _ _ _ m g
  obtain ⟨t, t0, ht⟩ := aux_sym_8248 h'
  obtain ⟨v, aux_sym_6589⟩ := p2 x hx
  obtain ⟨v', hv'⟩ := p2 x' hx'
  have b : ∀ i, v' * z x' i = t ^ e * (σ v * σ (z x i)) := fun i => (congrFun hv' i).symm.trans ((ht _ _ (p1 i).1).trans (by
    rw [pf, ← map_mul]; exact congrArg (fun o => t ^ e * σ o) (congrFun aux_sym_6589 i)))
  have v0 : σ v ≠ 0 := σ.map_ne_zero_iff.2 (left_ne_zero_of_mul ((congrFun aux_sym_6589 a).symm.trans_ne n1))
  have a1 := (r2 l j x' hx').trans (ht _ _ (r1 l j))
  have a2 := (r2 i j x' hx').trans (ht _ _ (r1 i j))
  have a3 : σ (z x i) * z x' l = σ (z x l) * z x' i := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero e t0) v0) (by
    linear_combination z x' i * b l - z x' l * b i)
  refine σ.injective (mul_left_cancel₀ (pow_ne_zero w t0) ?_)
  rw [map_mul, map_mul]
  linear_combination σ (z x l) * a2 - σ (z x i) * a1 + z x' j ^ k * a3

variable (fn : auxDef_5492) (b : aux_sym_10649 D D' α α' q) (E : Eqv C M z) (E' : Eqv C' M' z') (h_step_43083 : 0 < L) (d : M ∣ L) (d' : q * M' ∣ L)
include fn b E E' h_step_43083 d d'
theorem both (s : ∀ a ∈ aux_sym_4014, σ a = a) {y y' u} (m : C.AuxNs1714 σ y y' u) (g : aux_sym_2711 L (u L) 1) :
    aux_sym_5591 (fun i => σ (z y i)) (z y') ∧ aux_sym_5591 (fun i => σ (z' (aux_sym_816 α y) i)) (z' (aux_sym_816 α y')) :=
  ⟨E.eqv σ s _ _ ((C.ex M σ E.pos.1 E.pos.2 (aux_eq_lem_9446 s E.pos.1 E.pos.2)).2 _ _ _ m
    (aux_lem_30736 ((C.wf _ _ _ _ m).2.2.2.1 M L h_step_43083 d) (aux_sym_9260 d g))),
      E'.eqv σ s _ _ (move fn b C' E'.pos.1 E'.pos.2 h_step_43083 d' (aux_eq_lem_9446 s E'.pos.1 E'.pos.2) m g)⟩
theorem aux_lem_25898 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (c2 : F.aux_sym_2246) {y} (hy : y ∈ D.X) : ∃ K : IntermediateField (aux_sym_53 (z y)) ℂ, FiniteDimensional (aux_sym_53 (z y)) K ∧
    IsGalois (aux_sym_53 (z y)) K ∧ finrank (aux_sym_53 (z y)) K ∣ Nat.card (aux_sym_5046 D.n (ZMod L))ˣ ∧ aux_sym_53 (z' (aux_sym_816 α y)) ≤ K.toSubfield := by
  have : NeZero L := ⟨h_step_43083.ne'⟩
  have := (aux_lem_451 D.n (L := L)).1
  have d3 := E.pos.2.trans d
  have s : ∀ σ : ℂ ≃ₐ[aux_sym_53 (z y)] ℂ, ∀ a ∈ aux_sym_4014, σ.toRingEquiv a = a := fun σ a h => σ.commutes ⟨a, (le_sup_left : aux_sym_4014 ≤ aux_sym_53 (z y)) h⟩
  have ex : ∀ σ : ℂ ≃ₐ[aux_sym_53 (z y)] ℂ, ∃ v, C.AuxNs1714 σ.toRingEquiv y y v := fun σ => by
    obtain ⟨y', u, m, g⟩ := (C.ex L _ h_step_43083 d3 (aux_eq_lem_9446 (s σ) h_step_43083 d3)).1 y hy
    obtain ⟨t, -, ht⟩ := (both fn b E E' h_step_43083 d d' (s σ) m g).1
    obtain ⟨j, n⟩ := Function.ne_iff.1 (E.ne y hy)
    have hy' := (C.wf _ _ _ _ m).2.1
    have k : ∀ i, z y' i = t * (z y i / z y j * σ (z y j)) := fun i => (congrFun ht i).trans (congrArg (t * ·) (by
      rw [← show σ (z y i / z y j) = z y i / z y j from σ.commutes ⟨_, (le_sup_right : _ ≤ aux_sym_53 (z y))
        (Subfield.subset_closure ⟨(i, j), rfl⟩)⟩, ← map_mul, div_mul_cancel₀ _ n]
      rfl))
    obtain ⟨γ, g1, rfl⟩ := E.sep y hy y' hy' (aux_sym_4935 (E.ne y hy) (E.ne y' hy') fun i l => by rw [k i, k l]; ring)
    have := ((aux_lem_419 D (auxDef_13783 C) _ _ _ _ m).2.2.1 γ⁻¹ (inv_mem (aux_sym_10111 E.pos.2 g1))).1
    rw [aux_sym_3653] at this
    exact ⟨_, this⟩
  choose v aux_sym_6589 using ex
  have un : ∀ {σ u u'}, C.AuxNs1714 σ y y u → C.AuxNs1714 σ y y u' → aux_sym_2711 L (u' L) (u L) := fun {σ u u'} m m' => by
    obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (auxDef_13783 C).aux_sym_192 m (one_mem _) (by rw [aux_sym_10665.P.aux_sym_324]; exact m')
    obtain rfl := aux_sym_2962.AuxNs5054.aux_decl_202 c2 aux_sym_8407 hy aux_sym_6691.symm
    simpa only [Units.val_one, mul_one, one_mul] using aux_sym_5404 L h_step_43083
  let f : (ℂ ≃ₐ[aux_sym_53 (z y)] ℂ) →* aux_sym_5046 D.n (ZMod L) := ⟨⟨fun σ => (Int.castRingHom (ZMod L)).mapMatrix (v σ L), by
    have m := (auxDef_13783 C).one' hy (one_mem _)
    rw [aux_sym_10665.P.aux_sym_324] at m
    exact (aux_iff_lem_417.1 (un m (aux_sym_6589 1))).trans (map_one _)⟩, fun σ τ => (aux_iff_lem_417.1 (un (C.mul _ _ _ _ _ _ _ (aux_sym_6589 τ) (aux_sym_6589 σ)) (aux_sym_6589 (σ * τ)))).trans (map_mul _ _ _)⟩
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_sym_7952 a2 (of_complex_lem_299 (z y)) f.toHomUnits
  refine ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657, sup_le (fun a h => aux_sym_9236 a fun σ _ => s σ a h) (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p =>
    aux_sym_9236 _ fun σ o => ?_))⟩
  obtain ⟨t, t0, ht⟩ := (both fn b E E' h_step_43083 d d' (s σ) (aux_sym_6589 σ) (aux_iff_lem_417.2 ((congrArg Units.val o).trans (map_one _).symm))).2
  exact (map_div₀ σ _ _).trans ((mul_div_mul_left _ _ t0).symm.trans (congrArg₂ (· / ·) (congrFun ht p.1) (congrFun ht p.2)).symm)

omit fn b E E' h_step_43083 d d' in
theorem aux_sym_138 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (c2 : F.aux_sym_2246) (aux_sym_1771 : aux_sym_298.auxDef_11976) : auxDef_3149 := fun aux_sym_1028 _ _ fn _ S D D' r r' M M' w w' z z' Δ N aux_sym_3759 E E' Z Z' => by
  replace E := aux_lem_19064 aux_sym_1028 aux_sym_1771 E Z
  replace E' := aux_lem_19064 aux_sym_1028 aux_sym_1771 E' Z'
  have aux_sym_5270 : ∀ D : AuxStruct54, 0 < (aux_sym_9261 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (det_ne_zero_lem_7 (R := ℚ) D.mem)))
  have h_step_43083 := mul_pos (mul_pos (mul_pos (mul_pos (pow_pos aux_sym_3759 2) (aux_sym_5270 D)) (aux_sym_5270 D')) E.pos.1) E'.pos.1
  obtain ⟨L, hL⟩ : ∃ L, L = N ^ 2 * (aux_sym_9261 D.L ℤ).det.natAbs * (aux_sym_9261 D'.L ℤ).det.natAbs * M * M' := ⟨_, rfl⟩
  have d1 : N ^ 2 * (aux_sym_9261 D'.L ℤ).det.natAbs * M ∣ L := ⟨(aux_sym_9261 D.L ℤ).det.natAbs * M', by rw [hL]; ring⟩
  have d2 : N ^ 2 * (aux_sym_9261 D'.L ℤ).det.natAbs * M' ∣ L := ⟨(aux_sym_9261 D.L ℤ).det.natAbs * M, by rw [hL]; ring⟩
  have d3 := (dvd_mul_left _ _).trans d1
  have aux_sym_5663 := (dvd_mul_left _ _).trans d2
  have aux_sym_6133 := E.pos.2.trans d3
  rw [← hL] at h_step_43083 ⊢
  have : NeZero L := ⟨h_step_43083.ne'⟩
  have := (aux_lem_451 D.n (L := L)).1
  refine ⟨_, Nat.card_pos, (aux_lem_451 D.n).2, fun α I aux_sym_9054 => ?_⟩
  obtain ⟨α', b⟩ := det_exists_lem_2 I aux_sym_9054
  have aux_sym_4629 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ aux_sym_4014, σ a = a) → ∀ y ∈ D'.X, ∃ y' ∈ D'.X, ∃ t : ℂ, t ≠ 0 ∧ ∀ i j,
      z (aux_sym_816 α y') i * z' y' j = t * σ (z (aux_sym_816 α y) i * z' y j) := fun σ s y hy => by
    obtain ⟨y', u, m, g⟩ := ((S.C D').ex L σ h_step_43083 aux_sym_6133 (aux_eq_lem_9446 s h_step_43083 aux_sym_6133)).1 y hy
    obtain ⟨⟨t, t0, ht⟩, t', t1, ht'⟩ := both fn b E' E h_step_43083 aux_sym_5663 d1 s m g
    exact ⟨y', ((S.C D').wf _ _ _ _ m).2.1, t' * t, mul_ne_zero t1 t0, fun i j => by rw [ht, ht', map_mul, mul_mul_mul_comm t']; rfl⟩
  refine ⟨⟨dq _ _ _ _ aux_sym_4014 aux_lem_22399.to_subtype fun σ s y hy => ?_, fun y hy _ => ?_⟩, dq _ _ _ _ aux_sym_4014 aux_lem_22399.to_subtype fun σ s y hy => ?_,
    fun y hy _ => ?_⟩
  · obtain ⟨y', h, t, t0, ht⟩ := aux_sym_4629 σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => ht p.1 p.2⟩
  · rw [congrArg (fun n => Nat.card (aux_sym_5046 n (ZMod L))ˣ) I.2.1.symm]
    exact aux_lem_25898 fn b E' E h_step_43083 aux_sym_5663 d1 a2 c2 hy
  · obtain ⟨y', h, t, t0, ht⟩ := aux_sym_4629 σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => (mul_comm _ _).trans ((ht p.2 p.1).trans (congrArg (fun o => t * σ o) (mul_comm _ _)))⟩
  · have := aux_lem_25898 fn b.symm E E' h_step_43083 d3 d2 a2 c2 (y := aux_sym_816 α y) (b.hom.1.2 y hy)
    rw [← aux_eq_lem_8987, b.inv.2, aux_eq_lem_5061] at this
    exact this

end aux_sym_6671.aux_sym_7188.aux_sym_9152
