import Proofs.NumberField.NumberFieldDerivationMvpoly66
import Proofs.MvPolynomial.MvpolyPolyIdealIff3
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z.AuxNs6209
open MvPolynomial aux_sym_6671.Z aux_sym_4729.AuxNs924
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958 Indep)

variable {σ τ κ : Type} {η y : κ → ℂ} {S : Subring (ℂ × ℂ)} {D D' : ℕ} {B B' : ℝ} {f : MvPolynomial σ ℤ}
theorem aux_sym_5721 (g : aux_sym_7260 aux_sym_4014 S) (h : ∀ j, (η j, y j) ∈ S) : y ∈ aux_sym_3093 η := fun _ u =>
  Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) y)).2 (fun P v => g.1 _ (v.2.subst (motive := fun a => (a, _) ∈ S)
    (aux_sym_8744 (RingHom.id ℂ) h P fun m => g.2 _ (v.1 m)))) u
theorem aux_sym_9587 {η y : σ → ℂ} (h : ∀ j, (η j, y j) ∈ S) (P : MvPolynomial σ ℤ) : (aeval η P, aeval y P) ∈ S :=
  aux_sym_8744 (algebraMap ℤ ℂ) h P fun m => intCast_mem S (P.coeff m)
theorem aux_lem_9291 (h : aux_sym_4958 f D B) (d : D ≤ D') (b : B ≤ B') (p : 0 ≤ B') : aux_sym_4958 f D' B' := fun t ρ r u =>
  (h t ρ r u).trans (mul_le_mul b (pow_le_pow_right₀ r d) (by positivity) p)
theorem aux_lem_27216 (h : aux_sym_4958 f D B) (e : σ → τ) : aux_sym_4958 (rename e f) D B := fun t ρ r u => by
  rw [aeval_rename]; exact h _ ρ r fun i => u _
theorem aux_le_lem_10133 (n : ℕ) : aux_sym_3620.aux_sym_8248 3 n ≤ A 1 n := by
  have p : ∀ a b, a ≤ b → 2 ^ a ≤ aux_sym_9569 b := fun a b h => aux_sym_32 (by omega) (by omega)
  have := add_add_one_le_ack (4 + 1) n
  exact (p _ _ (p _ _ (p n n le_rfl))).trans ((aux_le_lem_1168 3 n).trans (((ack_mono_right 4 (by omega)).trans (ack_succ_succ 4 n).ge).trans
    (ack_succ_right_le_ack_succ_left 5 n)))

theorem aux_sym_8571 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (dep : AuxNs893.H.auxDef_5346) : auxDef_13442 := by
  classical
  intro κ _ x f R g al hf
  obtain ⟨i, hi, I, p, m⟩ := dep κ ℂ x ∅ ∅ f R g subset_rfl fun n => (aux_le_lem_10133 n).trans (hf n)
  let e := I.equivFin
  obtain ⟨t, ht⟩ := (aux_sym_1524 aux_sym_4014 ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 I.card
  have aux_sym_10624 : ∀ j, x j ∈ aux_sym_4014 := fun j => mem_algebraicClosure_iff.2 (al j)
  obtain ⟨S, G, s, H⟩ := gen aux_sym_4014 (ht.comp e e.injective) fun i => ⟨x i, aux_sym_10624 i⟩
  have o : ∀ {a b}, (a, b) ∈ S → ∀ P : MvPolynomial (Option I) ℤ, (aeval (fun o : Option I => o.elim a (t ∘ e)) P,
      aeval (fun o : Option I => o.elim b fun i => x i) P) ∈ S := fun u => aux_sym_9587 (Option.forall.2 ⟨u, s⟩)
  have v : ∀ (P : MvPolynomial (Option I) ℤ) a, ((optionEquivLeft ℤ I P).map (aeval (R := ℤ) (t ∘ e)).toRingHom).eval a =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [Polynomial.eval_map, (opt _ a P).1]
    exact congrArg (fun w => aeval (fun o : Option I => o.elim a w) P) (funext (aeval_X _))
  choose η r1 r2 using fun j => H ((optionEquivLeft ℤ I (p j)).map (aeval (R := ℤ) (t ∘ e)).toRingHom) _ (aux_sym_10624 j) _
    (by rw [v, ← (m.root j).1]; exact o (G.2 _ (aux_sym_10624 j)) _)
    (by rw [Polynomial.derivative_map, (opt (RingHom.id _) 0 _).2, v]; exact o (G.2 _ (aux_sym_10624 j)) _) (m.root j).2
  simp only [v] at r1
  have q : η ∘ (fun a => (e.symm a).1) = t := funext fun a => by simpa [m.bas, sub_eq_zero] using r1 (e.symm a)
  have w : ∀ (P : MvPolynomial (Option I) ℤ) a, aeval (fun o : Option _ => o.elim a t) (rename (Option.map e) P) =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [aeval_rename]; exact congrArg (aeval · P) (funext (Option.forall.2 ⟨rfl, fun _ => rfl⟩))
  have l : aux_sym_3620.aux_sym_8248 1 (f^[i] R) ≤ A 1 (f^[i] R) := (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le).trans (aux_le_lem_10133 _)
  refine ⟨i, hi, _, fun a => (e.symm a).1, η, ⟨q ▸ ht.restrictScalars (algebraMap ℚ aux_sym_4014).injective, fun j => q ▸
    ⟨rename (Option.map e) (p j), aux_lem_9291 (aux_lem_27216 (m.sz j) _) l (pow_le_pow_right₀ one_le_two l) (by positivity), (w _ _).trans (r1 j),
      fun z => (m.root j).2 (G.1 _ ?_)⟩⟩, aux_sym_5721 G r2, fun P u z => rename_injective _ e.symm.injective
        ((m.ind _ (aux_lem_27216 u _) ((aeval_rename _ _ _).trans z)).trans (map_zero _).symm)⟩
  rw [show pderiv none (rename (Option.map e) (p j)) = _ from pderiv_rename (Option.map_injective e.injective) none _, w] at z
  exact z ▸ o (r2 j) _

theorem aux_sym_4680 (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (p2 : aux_sym_9078.aux_sym_3096.aux_sym_3199) : auxDef_6252 := by
  rintro s κ _ η _ R g n ⟨aux_sym_5436, eq⟩ ι _ π I rfl x hx ind
  obtain ⟨S, G, h, H⟩ := spec aux_sym_4014 (ξ := η ∘ π) (x := x) fun P u => (aeval_map_algebraMap ℂ x P).symm.trans (hx _ (Ideal.subset_span
    ⟨fun m => coeff_map (algebraMap aux_sym_4014 ℂ) P m ▸ (P.coeff m).2, (aeval_map_algebraMap ℂ _ P).trans u⟩))
  have c : Fintype.card (Fin s) ≤ R := (Fintype.card_le_of_injective _ aux_sym_5436.injective.of_comp).trans n
  let ψ : MvPolynomial (Fin s) ℤ →+* MvPolynomial ι aux_sym_4014 := eval₂Hom (Int.castRingHom _) (X ∘ I)
  suffices k : ∀ j, ∃ y, (η j, y) ∈ S by
    choose y hy using k
    exact ⟨y, aux_sym_5721 G hy, funext fun i => sub_eq_zero.1 (G.1 _ (by simpa using sub_mem (hy (π i)) (h i)))⟩
  · intro j
    obtain ⟨Q, a, b, d⟩ := eq j
    obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
    refine H (η j) (ψ (optionEquivLeft ℤ _ Q).leadingCoeff) (fun z => d ?_) ?_
    · rw [(map_eq_zero_iff _ (optionEquivLeft ℤ _).injective).1 (Polynomial.leadingCoeff_eq_zero.1 (ind _ (aux_lem_9291 (p2 _ _ R (2 ^ R)
        ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => (optionEquivLeft_coeff_coeff ℤ Q _ μ).symm.subst (motive := fun a : ℤ => |(a : ℝ)| ≤ _) (a2 _))
        (aux_le_lem_5047 (k := 0) g) ?_ (by positivity)) ((RingHom.congr_fun (ringHom_ext (f := (aeval (R := ℤ) (x ∘ I)).toRingHom)
          (g := (aeval (R := aux_sym_4014) x).toRingHom.comp ψ) (by simp) (by simp [ψ])) _).trans z))), map_zero, map_zero]
      exact_mod_cast ((aux_sym_351 (aux_sym_32 (a := R + 1) (b := Fintype.card (Fin s)) (x := R) (by omega) (by omega))
        (aux_sym_32 (a := 2) (b := R) (by omega) (by omega))).trans (aux_le_lem_5047 (k := 2) g)).trans Nat.lt_two_pow_self.le
    obtain ⟨P, m, e⟩ := ((aeval (R := aux_sym_4014) (η ∘ π)).toRingHom.comp ψ).isIntegralElem_leadingCoeff_mul (optionEquivLeft ℤ _ Q) (η j)
      ((opt _ _ Q).1.trans (by simpa [ψ, Function.comp_def] using b))
    exact ⟨P.map ψ, m.map ψ, (Polynomial.eval₂_map _ _ _).trans e⟩

end aux_sym_4729.Z.AuxNs6209
