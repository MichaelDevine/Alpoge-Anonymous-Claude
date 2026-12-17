import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom12
import Proofs.MvPolynomial.MvpolyPolyFinrank11
import Proofs.Scheme.SchemeMvpolyPolyEqZero
import Proofs.Scheme.SchemeIntermediateFieldMvpolyEqZero
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq3
import Proofs.MvPolynomial.MvpolyRingHomComplex2
import Proofs.Scheme.SchemeMvpolyFinrankNeZero
import Proofs.Galois.GaloisRingHomPrimeEq

set_option linter.unusedSectionVars false
namespace aux_sym_4240.aux_sym_2264

open MvPolynomial AuxNs1944 AuxNs372 aux_sym_1701
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {e : aux_sym_4014 →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : AuxStruct297}

theorem exists_of_complex_lem_6 (h : AuxNs104 e Λ f) {g : RingAut aux_sym_4014} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, complexDef_472 f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', complexDef_472 f σ z w ∧ complexDef_472 f σ z' w' ∧ complexDef_472 f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, complexDef_558 f σ φ := by
  have ex : ∀ z, ∃ w, complexDef_472 f σ z w := fun z => h.aux_decl_184 (fun n => ne_zero_of_complex_lem_57 h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have aux_sym_4629 : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.aux_lem_168 (AuxNs4086.aux_decl_22 (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← aux_sym_4629, hc, eval_eq_of_mvpoly_ring_hom_lem_22 e hp, k, mul_zero, map_zero])
      rw [aux_sym_4629, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, complexDef_472 f σ (z 0) (w 0) → complexDef_472 f σ (z 1) (w 1) →
      complexDef_472 (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine exists_of_complex_lem_25 h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, aux_sym_6589⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := of_complex_lem_645 (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (iff_of_complex_lem_21 h aux_sym_6589).2
    ((iff_of_complex_lem_21 (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) aux_sym_6589 b)).1 k 0 trivial)

theorem aux_lem_29013 (h : AuxNs104 e Λ f) {Q : Type} [AddCommGroup Q] {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (aux_sym_1139 : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : AuxNs181 K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : AuxNs181 K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      complexDef_472 f σ (r a) (r a')) :
    ∃ (A : AuxNs4256 K) (c u : _) (π : Q ⧸ L →+ AuxStruct92 A), AuxNs6098 e A c Λ f u ∧
      (∀ a : Q, aux_sym_3628.map A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.aux_lem_16956 K fun σ s => by
    obtain ⟨g₀, h₀⟩ := AuxNs2092.eq_of_ring_hom_lem_184 e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : AuxNs181 K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine exists_of_complex_lem_6 h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := aux_sym_1139 z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := aux_sym_1139 w n n0 m
      obtain ⟨b', rfl⟩ := aux_sym_1139 w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.aux_sym_3431 (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ AuxStruct92 A := .mk' j fun a b => aux_lem_462 A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have aux_sym_3336 : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (aux_lem_462 A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (aux_sym_3336 a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y => aux_lem_462 A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((aux_sym_3336 a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (aux_sym_3628.map A e rfl P)
    obtain ⟨a, rfl⟩ := aux_sym_1139 z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, aux_lem_462 A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := AuxNs2092.aux_lem_131 e g.1
    rw [← q]
    exact (hj a').trans ((k.aux_sym_7594 s (hj a) _).2 (co g σ s a a' q.symm)).symm

end aux_sym_4240.aux_sym_2264
