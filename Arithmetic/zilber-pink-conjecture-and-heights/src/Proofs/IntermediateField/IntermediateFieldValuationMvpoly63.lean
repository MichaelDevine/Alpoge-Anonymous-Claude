import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField
open aux_sym_9078.aux_sym_10572 (aux_eq_lem_13081)

theorem aux_lem_3282 (aux_sym_6922 : auxDef_5028) (aut : aux_sym_9078.F.auxDef_11238) (fr : auxDef_595) : aevalDef_7 := fun D C ζ z m n _ => ⟨0, by
  intro L _ _ _ I T ξ x S X Z ev N Y J g R 𝒮 Γ m₀ l Y' Λ G dt aux_sym_3836 aux_sym_10151 ok O aux_sym_9003 aux_sym_6212 aux_sym_2337 ι ι' ne
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  obtain ⟨N₁, aux_sym_3759, -, fr⟩ := fr l Y' Λ aux_sym_10151
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := dt.mod.basis.isAlgebraic_field
  have : IsAlgClosure (AuxNs187 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[AuxNs187 T] L, ∃ σ : L ≃ₐ[AuxNs187 T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have aux_sym_3042 : ∀ σ : L ≃ₐ[AuxNs187 T] L, ∀ a ∈ aux_sym_4464 T, σ a ∈ aux_sym_4464 T := fun σ a => mem_of_ring_hom_lem_7 (σ : L →+* L) (eq_of_alg_hom_lem_170 σ)
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[AuxNs187 T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ aux_sym_4464 T, v a ≤ 1 := fun a h => (aux_sym_6589 a).trans_le ((O.valuation_le_one_iff _).2 (aux_iff_lem_386.1 (aux_sym_3042 σ₂ a h) O aux_sym_9003 aux_sym_6212))
  have aux_sym_7789 : v N₁ = 1 := aux_eq_lem_13081 v (le _ (natCast_mem _ _)) (le _ (aux_mem_lem_207 T (N₁ : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 aux_sym_3759.ne'), map_one])
  have h_step_22386 := aux_sym_3836.bas.2
  have w : v (T 0 * aux_sym_1037 T J) = 1 :=
    (aux_sym_6589 _).trans ((congrArg _ (σ₂.commutes ⟨_, mul_mem (aux_sym_2301 T 0) (aux_sym_8037 (AuxNs187 T) (aux_sym_2301 T) J)⟩)).trans aux_sym_2337)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true), a ∈ aux_sym_4464 T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (aux_sym_3042 σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← aux_sym_6589]; exact e)
  have h_step_44968 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, aux_sym_8407, k, aux_sym_6691⟩ := aux_sym_3836.sep σ i e
    have x := lt _ (.inl (.inl ⟨i, rfl⟩)) (h_step_22386 i)
    exact x.ne (aux_eq_lem_13081 v x.le (le b aux_sym_8407) (by rw [aux_sym_6691, map_pow, w, one_pow]))
  have aux_sym_9065 := aux_sym_4293 dt.mod.basis
  obtain ⟨s, hs⟩ := aux_sym_9078.AuxNs2418.ring_hom_complex_eq_lem_23 aut G.j (G.j.comp (σ : L →+* L))
  obtain ⟨W, hW⟩ := aux_sym_9078.aux_sym_6397.comap_eq_of_ring_hom_lem_3 G.j (O.comap (σ₂ : L →+* L))
  have aux_sym_3055 : ∀ a, W.valuation (G.j a) < 1 ↔ v a < 1 := fun a => by rw [← comap_iff_of_ring_hom_lem_22, hW, comap_iff_of_ring_hom_lem_22, aux_sym_6589]; rfl
  have aux_sym_2416 : ∀ a ∈ aux_sym_4464 T, G.j a ∈ W := fun a h => by
    rw [← ValuationSubring.mem_comap, hW]; exact aux_iff_lem_386.1 (aux_sym_3042 σ₂ a h) O aux_sym_9003 aux_sym_6212
  have aux_sym_9490 : ∀ a ∈ aux_sym_4464 T, v a = 1 → W.valuation (G.j a) = 1 := fun a h e =>
    le_antisymm ((W.valuation_le_one_iff _).2 (aux_sym_2416 a h)) (not_lt.1 fun c => ((aux_sym_3055 a).1 c).ne e)
  obtain ⟨P, -, hP⟩ := dt.div
  have aux_sym_6534 : v (ξ I.z) = 1 := aux_eq_lem_13081 v (le _ (h_step_22386 _)) (le _ (aux_sym_8037 (aux_sym_4464 T) h_step_22386 P))
    (hP ▸ aux_eq_lem_13081 v (le _ (aux_sym_1568 T 0)) (le _ (aux_sym_8037 (aux_sym_4464 T) (aux_sym_1568 T) J)) w)
  obtain ⟨Q, q, A, -, -, hQ⟩ := dt.ty.1
  have fU : ∀ j a, σ (G.U j a) = G.U j a := fun j a => by
    obtain ⟨x1, aux_sym_9368, aux_sym_9616⟩ := ok.1.2 j
    obtain ⟨g, hg⟩ := eq_of_ring_hom_complex_lem_20 aux_sym_6922 z ok (s := s) (fun i => (hs _).trans (congrArg G.j (h_step_44968 i))) j
    replace hg : ∀ a, σ (G.U j a) = G.U j (a.1, g.1 a.2) := fun a => G.j.injective ((hs _).symm.trans (hg a))
    have pm : ∏ c ∈ Q, ξ (I.u j c) ∈ aux_sym_4464 T := prod_mem fun c _ => h_step_22386 _
    rw [hg, fr _ x1 _ W aux_sym_9368 (by simpa using aux_sym_9490 _ (natCast_mem _ N₁) aux_sym_7789) (fun c => by rw [← aux_sym_9616 c]; exact aux_sym_2416 _ (h_step_22386 _)) ⟨Q, q, by
      simpa only [map_prod G.j, ← aux_sym_9616] using aux_sym_9490 _ pm (aux_eq_lem_13081 v (le _ pm) (le _ (h_step_22386 (I.χ j))) (by
        rw [mul_comm, hQ, map_pow, aux_sym_6534, one_pow]))⟩ (g.1 a.2) a.2 fun b => by
      rw [← ok.2 j, ← ok.2 j, ← map_sub, aux_sym_3055, ← hg (b, a.2)]
      exact lt _ (by cases j; exacts [.inl (.inr ⟨_, rfl⟩), .inr ⟨_, rfl⟩]) (aux_le_lem_10005 h_step_22386 (aux_mem_lem_628 ok j _))]
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with (⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  exacts [h_step_44968 i, fU _ a, fU _ a]⟩

variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m n m₀ l Y P X Z N : ℕ} {I : AuxStruct7 C m} {Λ : aux_sym_899 C ζ m₀ l Y} {L : Type} [Field L]
  [CharZero L] [IsAlgClosed L] {G : aux_sym_9917 Λ L} {ξ : Fin m → L} {T : Fin (n + 1) → L} {ev : aux_sym_4464 T →+* ℂ} {S : Fin m → ℂ}
theorem aux_lem_31812 (aux_sym_4629 : intermediateFieldRingHomAlgHomDef_4) {x v v'} {w : ValuationSubring ℂ} (aux_sym_1403 : AuxNs400 S X Z T ξ ev N) (ok : G.AuxNs149 I ξ) (hto : G.aux_sym_2406 I (val ev) x)
    [fd : FiniteDimensional (AuxNs187 T) (G.K T ξ)] (aux_sym_8466 : w.valuation (N : ℂ) = 1)
    (rel : ∀ f : MvPolynomial (Fin m) ℤ, aux_sym_4958 f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) (t : Bool) (hM : aux_sym_10006 I Λ v v' P x S w t) :
    ∃ E : IntermediateField (AuxNs187 T) L, FiniteDimensional (AuxNs187 T) E ∧ G.K T ξ ≤ E ∧ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) →
      auxDef_9977 T E ev w O → (t → ∃ g, AuxNs297 Λ G.U O g) → AuxStruct26 Λ v v' ξ G.U O t := by
  have le := aux_le_lem_10005 (aux_sym_9078.aux_sym_6091.I.aux_mem_lem_80 aux_sym_1403)
  have hN := fun i => (aux_sym_1403.hs i).1
  have aux_sym_7575 : ∀ E O (k : ℕ), auxDef_9977 T E ev w O → ∀ a ∈ aux_decl_700 ξ, a ∈ E → N ^ k * a ∈ aux_decl_700 T → O.valuation (N ^ k * a) < 1 →
      w.valuation (val ev a) < 1 := fun E O k aux_sym_5344 a h1 h2 h3 h4 => by
    have := aux_sym_5344 _ h3 (mul_mem (pow_mem (natCast_mem E N) k) h2) h4
    rwa [aux_lem_585 ev (pow_mem (natCast_mem _ N) k) (le h1), aux_lem_531 ev (natCast_mem _ N), aux_eq_lem_4, map_mul, map_pow, aux_sym_8466,
      one_pow, one_mul] at this
  cases t
  swap
  · refine ⟨_, fd, le_rfl, fun O _ aux_sym_5344 h => (h rfl).imp fun g r => ⟨r, hM g fun a => ?_⟩⟩
    have b := aux_mem_lem_628 ok false a
    have b' := aux_mem_lem_628 ok true (a.1, g.1 a.2)
    obtain ⟨k, hk⟩ := aux_mem_lem_2657 hN (sub_mem b b')
    have := aux_sym_7575 _ O k aux_sym_5344 _ (sub_mem b b') (sub_mem (IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨_, rfl⟩)))
      (IntermediateField.subset_adjoin _ _ (.inr ⟨_, rfl⟩))) hk (by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (pow_mem (natCast_mem O N) k))) (r a))
    rwa [aux_lem_432 ev (le b) (le b'), hto, hto] at this
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := aux_sym_1403.basis.isAlgebraic_field
  have v0 : ∀ a ∈ aux_decl_700 ξ, val (ev.comp (Subring.inclusion le)) a = val ev a := fun a h => (aux_lem_9595 _ h).trans (aux_lem_9595 ev (le h)).symm
  obtain ⟨s, hs⟩ := hM L ξ G (ev.comp (Subring.inclusion le)) ok (fun j a => (v0 _ (aux_mem_lem_628 ok j a)).trans (hto j a))
    (fun i => (v0 _ (aux_mem_lem_689 ξ i)).trans (aux_sym_1403.aux_sym_4299 i)) rel
  have aux_sym_10732 := (s.finite_toSet.biUnion fun a _ => (minpoly (AuxNs187 T) (a : L)).rootSet_finite L).to_subtype
  have aux_sym_9634 := IntermediateField.finiteDimensional_adjoin (K := AuxNs187 T)
    (S := ⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (AuxNs187 T) (a : L)).rootSet L) fun a _ => (al.isAlgebraic a).isIntegral
  have aux_sym_6506 : ∀ τ : L ≃ₐ[AuxNs187 T] L, ∀ a ∈ s, τ a ∈ IntermediateField.adjoin (AuxNs187 T)
      (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (AuxNs187 T) (a : L)).rootSet L) := fun τ a h =>
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion h ((Polynomial.mem_rootSet_of_ne
      (minpoly.ne_zero (al.isAlgebraic _).isIntegral)).2 (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])))
  generalize IntermediateField.adjoin (AuxNs187 T) (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (AuxNs187 T) (a : L)).rootSet L) = E at aux_sym_9634 aux_sym_6506
  refine ⟨G.K T ξ ⊔ E, inferInstance, le_sup_left, fun O hO aux_sym_5344 _ g aux_sym_2825 => ?_⟩
  obtain ⟨τ, E₀, h1, h2⟩ := intermediate_field_mvpoly_eq_lem aux_sym_1403.basis (x := Sum.elim ξ (G.U false)) (x' := Sum.elim ξ (Λ.aux_sym_8248 g (G.U false)))
    (fun i => let ⟨P, _, e⟩ := aux_sym_1403.poly i
      ⟨MvPolynomial.rename Sum.inl P, by rw [MvPolynomial.aeval_rename]; exact e, by rw [MvPolynomial.aeval_rename]; exact e⟩)
    fun P => (aux_sym_2825 P 1).1
  let ψ := (IsLocalRing.residue O).comp ((aux_decl_700 T).subtype.codRestrict O fun a => aux_iff_lem_131.1 a.2 O hO)
  have eqv : ∀ a b : aux_decl_700 T, ψ a = ψ b ↔ O.valuation ((a : L) - b) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  obtain ⟨ρ, r1, r2⟩ := aux_sym_4629 _ L _ T E₀ (ψ.comp ((τ : L →+* L).restrict (aux_decl_700 T) (aux_decl_700 T) fun a h => mem_of_ring_hom_lem_37 _ (eq_of_alg_hom_lem_170 τ) h)) ψ aux_sym_1403.basis
    fun a ha => (eqv _ _).2 (by
      obtain ⟨P, Q, e⟩ := h2 a ha
      have := (aux_sym_2825 P Q).2 (e ▸ aux_iff_lem_131.1 a.2 O hO)
      rwa [← (h1 P).1, ← (h1 Q).1, ← map_div₀, ← e] at this)
  have fx : ∀ i, ρ.trans τ (Sum.elim ξ (G.U false) i) = Sum.elim ξ (Λ.aux_sym_8248 g (G.U false)) i := fun i => by
    have := h1 (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X] at this
    rw [AlgEquiv.trans_apply, r1 _ this.2, this.1]
  refine hs (ρ.trans τ).toRingEquiv g (fun i => fx (.inl i)) (fun a ha => ?_) fun a => fx (.inr a)
  obtain ⟨k, hk⟩ := aux_mem_lem_2657 hN a.2
  have b : ρ.trans τ a - a ∈ aux_decl_700 ξ := sub_mem (mem_of_ring_hom_lem_37 (ρ.trans τ : L →+* L) (fun i => fx (.inl i)) a.2) a.2
  have e : (N : L) ^ k * (ρ.trans τ a - a) = ρ.trans τ (N ^ k * a) - N ^ k * a := by rw [map_mul, map_pow, map_natCast, mul_sub]
  refine (congrArg w.valuation (v0 _ b)).trans_lt (aux_sym_7575 _ O k aux_sym_5344 _ b (le_sup_right (a := G.K T ξ) (sub_mem (aux_sym_6506 _ a ha) (aux_sym_6506 1 a ha)))
    (e ▸ sub_mem (mem_of_ring_hom_lem_37 (ρ.trans τ : L →+* L) (eq_of_alg_hom_lem_170 _) hk) hk) ?_)
  rw [e]
  have r := r2 _ hk
  rw [aux_lem_9595 _ (show ρ (N ^ k * a) ∈ aux_decl_700 T from mem_of_ring_hom_lem_37 (ρ : L →+* L) (eq_of_alg_hom_lem_170 ρ) hk), aux_lem_9595 _ hk] at r
  exact (eqv _ _).1 r

end aux_sym_6671.H.U
