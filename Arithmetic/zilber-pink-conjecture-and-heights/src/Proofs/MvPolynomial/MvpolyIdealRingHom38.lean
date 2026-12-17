import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom25
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe25
import Proofs.MvPolynomial.MvpolyPolyComplex28
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6148.AuxNs2388
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial aux_sym_4729.aux_sym_6412 AuxNs6332
open K (aux_sym_2733 aux_sym_360 aux_sym_7622 aux_sym_10768 aux_sym_10488 aux_sym_5)
theorem complex_of_mvpoly_lem_5 {κ μ : Type} [Fintype κ] [Fintype μ] {b : ℕ} {a : μ → MvPolynomial κ ℂ} (h : ∀ m, AuxNs30 b (a m)) : aux_sym_7951 ℂ b (AuxNs283 a) := fun j =>
  ⟨rename (·, ()) (a j.1), AuxNs924.of_mvpoly_lem_49 (Prod.mk_left_injective ()) (h _), fun y => (eval_rename (·, ()) (fun j => y j.1) _).symm⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem aux_sym_7769 (aux_sym_3597 : K.auxDef_12621) {κ : Type} [Fintype κ] {r l b : ℕ} (B : aux_sym_6058 b) (c : Fintype.card κ ≤ b) (r1 : r ≤ b) (l1 : l ≤ b)
    {a : Fin r × Fin r → MvPolynomial κ ℂ} (h : ∀ m, AuxNs30 b (a m)) {Y : (κ → ℂ) → Prop} (d : aux_sym_7604 b Y) {𝒢 : Set (MvPolynomial κ ℂ)}
    (g : ∀ P ∈ 𝒢, AuxNs30 b P) : aux_sym_7604 (A 30 b) fun p : Unit × (Fin r → ℂ) => ∃ u, Y u ∧ (∀ (s : ℂ) (P : 𝒢), AuxNs283 (fun _ : Unit => P.1) (s • u) = 0) ∧
      ∃ s : ℂ, ¬s = 0 ∧ AuxNs283 a u = s • fun m : Fin r × Fin r => p.2 m.1 * p.2 m.2 ^ l := by
  have := aux_sym_3597.aux_sym_10768 B
  have : aux_sym_2733 (aux_sym_10768 B) (Fintype.card κ) 0 := ⟨c⟩
  have : aux_sym_2733 (aux_sym_10768 B) r 0 := ⟨r1⟩
  have : aux_sym_2733 (aux_sym_10768 B) l 0 := ⟨l1⟩
  have := (aux_sym_360.aux_decl_157 (s := aux_sym_10768 B) (complex_of_mvpoly_lem_5 h)).comp
  have := fun P : 𝒢 => (aux_sym_360.aux_decl_157 (s := aux_sym_10768 B) (complex_of_mvpoly_lem_5 (a := fun _ : Unit => P.1) fun _ => g _ P.2)).comp
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 B) d).comp
  exact aux_sym_10488 (aux_sym_10768 B) 30

theorem aux_lem_25504 (aux_sym_3597 : K.auxDef_12621) (aux_sym_407 : K.auxDef_9569) (fl : K.auxDef_9620) (aux_sym_1298 : K.ringHomComplexNormDef) : cardDef_23 := by
  rintro D κ _ r θ θ' Θ k l a b _ h B c r1 l1 pa d ⟨𝒢, g, rfl⟩
  have I := ((aux_sym_407 Unit (Fin r) _ _ () ((aux_sym_10768 B).aux_sym_8675 30) (aux_sym_5 (aux_sym_10768 B) _ 30) ((Fintype.card_fin r).trans_le (r1.trans (AuxNs924.aux_le_lem_2368 30 b)))
    (aux_sym_7769 aux_sym_3597 B c r1 l1 pa d g)).2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  have e : {x : Fin r → ℂ | ∃ u, u ∈ aux_sym_10149 D.X θ ∧ (∀ (s : ℂ) (P : 𝒢), AuxNs283 (fun _ : Unit => P.1) (s • u) = 0) ∧
      ∃ s : ℂ, ¬s = 0 ∧ AuxNs283 a u = s • fun m : Fin r × Fin r => x m.1 * x m.2 ^ l} =
      aux_sym_10149 {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0} Θ := Set.ext fun x => by
    constructor
    · rintro ⟨_, ⟨y, u, t, t0, rfl⟩, z, s, s0, e⟩
      obtain ⟨s', s1, e'⟩ := h.par y u
      obtain ⟨j, n⟩ := Function.ne_iff.1 (h.inv y u).1
      have q : ∀ i, s * (x i * x j ^ l) = t ^ k * (s' * (Θ y i * Θ y j ^ l)) := fun i =>
        (congrFun e (i, j)).symm.trans ((aux_sym_2832.aux_lem_5346 (h.hom.2 _) t _).trans (congrArg _ (congrFun e' (i, j))))
      have w : t ^ k * s' * Θ y j ^ l ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ t0) s1) (pow_ne_zero _ n)
      have v : s * x j ^ l ≠ 0 := fun v => mul_ne_zero w n (by linear_combination x j * v - q j)
      refine ⟨y, ⟨u, fun P m s => ?_⟩, _, div_ne_zero w v, funext fun i => ?_⟩
      · have := congrFun (z (s / t) ⟨P, m⟩) ()
        rwa [smul_smul, div_mul_cancel₀ _ t0] at this
      · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v]
        linear_combination q i
    · rintro ⟨y, ⟨u, z⟩, t, t0, rfl⟩
      obtain ⟨s', s1, e'⟩ := h.par y u
      refine ⟨_, ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩, fun s P => funext fun _ => z _ P.2 s, s' / t ^ (l + 1),
        div_ne_zero s1 (pow_ne_zero _ t0), e'.trans (funext fun m => ?_)⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  replace I := (congrArg (fun Z => vanishingIdeal ℂ Z = Ideal.span {f ∈ vanishingIdeal ℂ Z | AuxNs30 ((aux_sym_10768 B).aux_sym_326 39) f}) e).mp I
  obtain ⟨-, -, η, a1, -, -, a3, -⟩ := fl _ {z | aux_sym_1701 ((aux_sym_10768 B).aux_sym_326 39) z} ((aux_sym_10768 B).aux_sym_8675 39) fun _ h => h
  have aux_sym_1009 := fun G : MvPolynomial (Fin r) ℂ => aux_sym_1009 (c := (aux_sym_10768 B).aux_sym_326 40) (G := G) aux_sym_1298 a3 (aux_sym_5 (aux_sym_10768 B) _ 60) (aux_sym_5 (aux_sym_10768 B) _ 60)
  refine ⟨η, aux_sym_8209 (AuxNs924.aux_sym_8505 a1 ((aux_sym_10768 B).up (i := 40) (j := 60))), {H | aux_sym_1601 (A 60 b) H ∧ ∀ x ∈ aux_sym_10149 {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ,
    eval (s • θ y) P = 0} Θ, aeval (fun o => o.elim η x) H = 0}, fun _ h => h.1, Set.ext fun y => and_congr_right fun u =>
      ⟨fun z H m x v => m.2 x ?_, fun z G m s => ?_⟩⟩
  · rw [h.cone y u] at v
    obtain ⟨_, rfl, v⟩ := v
    exact ⟨_, ⟨u, z⟩, v⟩
  have g2 : vanishingIdeal ℂ (aux_sym_10149 {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0} Θ) ≤ RingHom.ker (eval (Θ y)) :=
    I.trans_le (Ideal.span_le.2 fun f v => let ⟨H, s, e⟩ := aux_sym_1009 f v.2
      (e _).1 (z H ⟨s, fun x w => (e x).2 (v.1 x w)⟩ _ ((h.cone y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩)))
  obtain ⟨-, t, j, P, p1, p2, aux_sym_838⟩ := h.inv y u
  refine one_smul ℂ (s • θ y) ▸ (aux_sym_215 G _).2 (fun n o => ?_) 1 one_ne_zero
  have v := homogeneousComponent_isHomogeneous n G
  have z' : ∀ x ∈ {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}, eval (θ x) (homogeneousComponent n G) = 0 :=
    fun x u => (aux_sym_215 G _).1 (fun s _ => u.2 G m s) n o
  generalize homogeneousComponent n G = G at v z'
  have key : ∀ x ∈ D.X, eval (Θ x) (P t) ≠ 0 → (eval (Θ x) (bind₁ P G) = 0 ↔ eval (θ x) G = 0) := fun x u z => by
    have z' := (aux_sym_838 x u).2 z
    rw [aux_sym_2832.eval_eq_lem_132, show (fun i => eval (Θ x) (P i)) = (eval (Θ x) (P t) / θ x t) • θ x from funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff z', mul_comm, ← (aux_sym_838 x u).1 i, mul_comm], aux_sym_2832.aux_lem_5346 v]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero z z'))
  have : eval (Θ y) (bind₁ P G * P t) = 0 := g2 (by
    rintro _ ⟨x, u, s, -, rfl⟩
    exact (aux_sym_2832.aux_lem_5346 ((v.aeval P p1).mul (p1 t)) s _).trans (mul_eq_zero_of_right _ ((map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun z => (key x u.1 z).2 (z' x u))))))
  exact (aux_sym_2832.aux_lem_5346 v s _).trans (mul_eq_zero_of_right _
    ((key y u p2).1 ((mul_eq_zero.1 ((map_mul _ _ _).symm.trans this)).resolve_right p2)))
end aux_sym_4729.AuxNs6148.AuxNs2388
