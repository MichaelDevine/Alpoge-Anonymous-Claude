import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.MvPolynomial.MvpolySubmoduleRingHomEqZero
import Proofs.MvPolynomial.MvpolySubmoduleIdeal3
import Proofs.Measure.MeasureIntegralFinrank2
set_option autoImplicit false

open MvPolynomial
namespace aux_sym_3085.P.AuxNs6341
variable {g n : ℕ} {I I' : Type} [Fintype I] [Fintype I'] {ϑ : (Fin g → ℂ) → I → ℂ} {h_step_43419 : (Fin g → ℂ) → I' → ℂ}
theorem aux_sym_5420 (h : Differentiable ℂ ϑ) : AnalyticOnNhd ℂ ϑ Set.univ := AuxNs2092.K.complex_lem_322 isOpen_univ h.continuous.continuousOn fun u _ t => aux_sym_215 h u t
theorem aux_sym_352 {Λ Λ' : AddSubgroup (Fin g → ℂ)} {f : (Fin g → ℂ) → Fin n → ℂ} (aux_sym_5846 : aux_sym_2950.T.AuxNs420 Λ) (le : Λ ≤ Λ') (aux_sym_4982 : aux_sym_2950.T.aux_sym_5356 (RingHom.id ℂ) Λ' f)
    {H H' : Matrix (Fin g) (Fin g) ℂ} (t : aux_sym_2950.T.aux_sym_3548 Λ H ϑ) (t' : aux_sym_2950.T.aux_sym_3548 Λ H' h_step_43419) (n0 : ∀ z, ϑ z ≠ 0) (h_step_50395 : ∀ z, h_step_43419 z ≠ 0) {p : I → ℂ} {p' : I' → ℂ}
    (p0 : p ≠ 0) (h_step_50053 : p' ≠ 0) (h : ∀ m : MvPolynomial (I ⊕ I') ℂ, (∀ z (s s' : ℂ), eval (Sum.elim (s • ϑ z) (s' • h_step_43419 z)) m = 0) → eval (Sum.elim p p') m = 0) :
    ∃ z, (∃ c : ℂ, p = c • ϑ z) ∧ ∃ c : ℂ, p' = c • h_step_43419 z := by
  obtain ⟨K, aux_sym_1123, hK⟩ := aux_sym_1588 aux_sym_5846.2
  have q : ∀ w, ∀ l ∈ Λ, ∃ c : ℂ, f (w + l) = c • f w := fun w l m => (aux_sym_4982.inj _ _).2 (by rw [add_sub_cancel_left]; exact le m)
  have co : AuxNs2092.K.AuxStruct5 (ι := fun _ : Unit => Fin n) Set.univ fun _ => f := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => aux_sym_5420 aux_sym_4982.diff, fun u _ _ => aux_sym_4982.ne u, ⟨K, aux_sym_1123, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l, aux_sym_2765, rfl⟩ := hK u
      exact ⟨w, m, fun _ => q w l aux_sym_2765⟩
    · obtain ⟨c, r⟩ := r ()
      exact aux_sym_4982.aux_sym_8220 u v c r
  obtain ⟨S, hS⟩ := AuxNs2092.K.AuxStruct5.mvpoly_ring_hom_iff_of_compact_lem_2 (ι := fun _ : Bool => I ⊕ I') (f := fun b z => aux_sym_78 (ϑ z) (h_step_43419 z) b) co (fun b => aux_sym_5420 (complex_deriv_lem_49 t.diff t'.diff b))
    (fun u _ => aux_lem_6948 (n0 u) (h_step_50395 u)) ⟨K, aux_sym_1123, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l, aux_sym_2765, rfl⟩ := hK u
      obtain ⟨χ, -, a⟩ := t.aux_sym_5201 l aux_sym_2765
      obtain ⟨χ', -, a'⟩ := t'.aux_sym_5201 l aux_sym_2765
      exact ⟨w, m, complex_iff_lem_68.2 ⟨⟨_, a w⟩, _, a' w⟩, fun _ => q w l aux_sym_2765⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (aux_sym_78 p p') (aux_lem_6948 p0 h_step_50053)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (aux_sym_78 (ϑ z) (h_step_43419 z)) (aux_lem_6948 (n0 z) (h_step_50395 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, complex_iff_lem_68.1 hz⟩
end aux_sym_3085.P.AuxNs6341

open aux_sym_3085.P.AuxNs6341 in
theorem aux_sym_3085.P.aux_sym_2096 : aux_sym_3085.auxDef_9101 := by
  intro g G _ e Λ u B I I' _ _ H H' ϑ y y' t n0 v all aux_sym_4960 η aux_sym_5940 η' h_step_53204
  obtain ⟨h_step_43419, t', h_step_50395, v'⟩ := aux_sym_4960.ex
  obtain ⟨n, Λ', f, le, aux_sym_4982⟩ := B.aux_sym_3763
  have w : ∀ a (d d' : aux_sym_3085.Q), ∃ z, ∃ s s' : ℂ, (fun i => e (Sum.elim (d • y a) (d' • y' a) i)) = Sum.elim (s • ϑ z) (s' • h_step_43419 z) := fun a d d' => by
    obtain ⟨z, m⟩ := B.aux_sym_1139 a
    obtain ⟨c, p⟩ := v z a m
    obtain ⟨c', p'⟩ := v' z a m
    exact ⟨z, lift e (n0 z) (h_step_50395 z) p p' d d'⟩
  constructor
  · intro h
    obtain ⟨z, ⟨c, p⟩, c', p'⟩ := aux_sym_352 B.aux_sym_5846 le aux_sym_4982 t t' n0 h_step_50395 (nz e aux_sym_5940) (nz e h_step_53204) fun m hm => by
      obtain ⟨S, s1, s2⟩ := AuxNs2092.K.mvpoly_finset_eq_zero_of_ring_hom_lem_2 e m
      refine s1 _ fun P hP => aux_sym_6025 e (h P fun a _ d d' _ _ => s2 _ ?_ P hP)
      obtain ⟨z, s, s', q⟩ := w a d d'
      rw [q]
      exact hm z s s'
    obtain ⟨a, m⟩ := all z _ η (aux_sym_3085.P.AuxNs6341.aux_decl_130 (nz e aux_sym_5940) p)
    obtain ⟨d, q⟩ := v z a m
    obtain ⟨d', q'⟩ := v' z a m
    exact ⟨a, aux_sym_187 e aux_sym_5940 p q, aux_sym_187 e h_step_53204 p' q'⟩
  · rintro ⟨a, ⟨d, -, rfl⟩, d', -, rfl⟩ P hP
    obtain ⟨z, s, s', q⟩ := w a d d'
    refine (ev e _ P).1 ?_
    rw [q]
    refine congrFun (Continuous.ext_on (aux_sym_3085.P.AuxNs6341.aux_lem_168 B.aux_sym_5846.2) (aux_decl_22 e t.diff.continuous t'.diff.continuous s s' P) (continuous_const (y := (0 : ℂ))) ?_) z
    rintro x ⟨r, aux_sym_6612, m⟩
    obtain ⟨b, aux_sym_9404⟩ := B.tor x r aux_sym_6612 m
    have nb : r • b = 0 := B.ker.2 _ (by simpa using u.sub_mem (u.nsmul_mem aux_sym_9404 r) ((B.ker.1 _).2 m))
    obtain ⟨c, p⟩ := v x b aux_sym_9404
    obtain ⟨c', p'⟩ := v' x b aux_sym_9404
    show eval₂ e (Sum.elim (s • ϑ x) (s' • h_step_43419 x)) P = 0
    rw [p, p', smul_smul, smul_smul]
    exact aux_sym_43 e (fun c c' => hP b r c c' aux_sym_6612 nb) _ _
