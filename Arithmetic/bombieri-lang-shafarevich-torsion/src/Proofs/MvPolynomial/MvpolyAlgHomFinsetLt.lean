import Proofs.General.AuxDefs10

set_option autoImplicit false
noncomputable section
open MvPolynomial aux_sym_4033

namespace aux_sym_7646.D
attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192 aux_sym_407

theorem aux_lem_7119 : AuxStruct216 → idealDef_35 → intermediateFieldAlgHomFinsetDef → algHomFinsetDef_12 → ∀ a b, 0 < a → mvpolyAlgHomCoeffDef a b → AuxNs6701.AuxNs403 a b := by
  classical
  intro o up aux_sym_9551 aux_sym_8248 a b a0 aux_sym_1403 N n d K _ _ T fg
  obtain ⟨D, up⟩ := up N d
  choose c hc using fun s => aux_sym_9551 a b a0 aux_sym_1403 s N n D K T fg
  have cl : ∀ s (z : aux_sym_6570 s N (AlgebraicClosure K)), ∃ c' : Finset (aux_sym_6570 s N K), ∀ F, finsetDef_425 n D a b T F → ∀ h : GL (Fin N) (AlgebraicClosure K),
      aux_sym_6299 h.val (map (algebraMap K _) F) = z → ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * aux_sym_6299 γ.val F ∈ c' := fun s z => by
    by_cases ex : ∃ F, finsetDef_425 n D a b T F ∧ ∃ h : GL (Fin N) (AlgebraicClosure K), aux_sym_6299 h.val (map (algebraMap K _) F) = z
    · obtain ⟨F₀, f₀, h₀, e₀⟩ := ex
      refine (aux_sym_8248 s N n D a b K (AlgebraicClosure K) T F₀ a0 (o.fld_736 K fg) f₀).imp fun c' q F f h e => q F f ⟨h₀ * h⁻¹, ?_⟩
      rw [Units.val_mul, ← (o.aux_sym_6299 s N _ _).2.1, e₀, ← e, (o.aux_sym_6299 s N _ _).2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, (o.aux_sym_6299 s N _ _).1]
    · exact ⟨∅, fun F f h e => (ex ⟨F, f, h, e⟩).elim⟩
  choose c' hc' using cl
  refine ⟨insert ⊥ ((Finset.range (finsetDef_141 N D).card).biUnion fun s => (c s).biUnion fun z => (c' s z).image (aux_sym_407 D)), fun I h ln aux_sym_10448 => ?_⟩
  obtain ⟨h', aux_sym_8744⟩ := up n a b K I h
  rcases o.aux_sym_7134 N n D a b K I a0 h' ln with rfl | ⟨s, hs, F, aux_sym_3431, rfl⟩
  · exact ⟨1, Finset.mem_insert.2 (.inl (o.move N K ⊥ 1).1)⟩
  have e : ∀ (u : Kˣ) (g : GL (Fin N) K), aux_sym_407 D (C (u : K) * aux_sym_6299 g.val F) = move g (aux_sym_407 D F) := fun u g =>
    (((o.fld_484 s N n D a b K _).1 (((o.fld_484 s N n D a b K F).1 aux_sym_3431).1 g).1).2.1 u).2.trans (((o.fld_484 s N n D a b K F).1 aux_sym_3431).1 g).2
  have f : finsetDef_425 n D a b T F := ⟨aux_sym_3431, fun O hO => by
    obtain ⟨g, m⟩ := aux_sym_8744 O (aux_sym_10448 O hO)
    have ge := (((o.fld_484 s N n D a b K F).1 aux_sym_3431).1 g).1
    obtain ⟨u, p⟩ := ((o.fld_135 s N n D a b K O _ ge.aux_sym_3079).1 ge.ne).1
    exact ⟨u, g, p, by rwa [e]⟩⟩
  obtain ⟨k, m⟩ := hc s F f
  obtain ⟨u, γ, w⟩ := hc' s _ F f k rfl
  exact ⟨γ, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, Finset.mem_biUnion.2 ⟨_, m, Finset.mem_image.2 ⟨_, w, e u γ⟩⟩⟩)⟩

end aux_sym_7646.D
