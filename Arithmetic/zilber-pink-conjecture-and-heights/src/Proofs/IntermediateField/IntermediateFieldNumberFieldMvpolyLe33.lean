import Proofs.MvPolynomial.MvpolyMatrixFinrank22
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
import Proofs.MvPolynomial.MvpolyPolyMatrix82
import Proofs.NumberField.NumberFieldMvpolyMatrixEq41
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly149
set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718.AuxNs4730
open MvPolynomial aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_5162 AuxNs924 NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem complex_le_of_card_lem_2 (h : Fintype.card σ ≤ R) : aux_decl_368 ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le h
theorem aux_lem_9243 (b : aux_sym_6058 R) (k : ℕ) : aux_sym_6058 (A k R) := b.trans (aux_le_lem_2368 k R)
theorem complex_lem_224 {x : σ → ℂ} {z : τ → ℂ} (h : aux_sym_9152 ℂ R x z) (l : R ≤ R') : aux_sym_9152 ℂ R' x z := fun j => (h j).imp fun _ k => ⟨aux_sym_2248 k.1 l, k.2⟩
theorem aux_lem_29793 {K : Type} [CommRing K] [Algebra K ℂ] {P : MvPolynomial σ K} (d : P.totalDegree ≤ R)
    (h : ∀ m, aux_sym_1701 R (algebraMap K ℂ (P.coeff m))) : AuxNs30 R (map (algebraMap K ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ P)).trans d, fun m => by rw [coeff_map]; exact h m⟩
theorem aux_sym_8635 {a a' : (σ → ℂ) × (τ → ℂ)} {w w'} (e : Eqv auxDef_12410 R w a w' a') {P Q : MvPolynomial (σ ⊕ τ) ℂ} (p : AuxNs30 R P) (q : AuxNs30 R Q)
    (h : eval (Sum.elim a.1 a.2) P = eval (Sum.elim a.1 a.2) Q) : eval (Sum.elim a'.1 a'.2) P = eval (Sum.elim a'.1 a'.2) Q := by
  let f : σ ⊕ τ → AuxNs165.ι ℂ ((σ → ℂ) × (τ → ℂ)) := Sum.map (·, ()) (·, ())
  have i : Function.Injective f := (Prod.mk_left_injective ()).sumMap (Prod.mk_left_injective ())
  have k : ∀ (a : (σ → ℂ) × (τ → ℂ)) P, ev a (rename f P) = eval (Sum.elim a.1 a.2) P := fun a P =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  have := (e _ _ (of_mvpoly_lem_49 i p) (of_mvpoly_lem_49 i q)).1
  rw [k, k, k, k] at this
  exact this h
theorem exists_of_intermediate_field_complex_lem (k : IntermediateField ℚ ℂ) (f : FiniteDimensional ℚ k) {x : σ → ℂ} (h : ∀ i, x i ∈ k) : ∃ η, aux_sym_4240 k η x := by
  classical
  have : Algebra.IsAlgebraic ℤ k := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨s, s0, hs⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image fun i => (⟨x i, h i⟩ : k))
  have a : ∀ i : Option σ, IsIntegral ℤ (s * i.elim 1 x) := by
    rintro (_ | i)
    · simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := s)
    · simpa using map_isIntegral_int (algebraMap k ℂ) (hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨η, hη⟩ := ((Set.finite_iUnion fun i : Option σ => (minpoly ℤ (s * i.elim 1 x : ℂ)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨|η|, f, abs_nonneg _, s, Int.cast_ne_zero.2 s0, fun i => ⟨mul_mem (intCast_mem _ s) (by cases i; exacts [one_mem _, h _]), a i,
    fun t => (hη ⟨_, Set.mem_iUnion.2 ⟨i, (minpoly.monic (a i)).mem_rootSet.2 ?_⟩, rfl⟩).trans (by
      linarith [le_abs_self η, Real.add_one_le_exp |η|])⟩⟩
  exact (Polynomial.aeval_algHom_apply t.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])
theorem mem_of_complex_lem_138 {k η} {z : τ → ℂ} (h : aux_sym_4240 k η z) (j : τ) : z j ∈ k ∧ aux_sym_7169 η (z j) := by
  obtain ⟨-, -, s, a, b⟩ := h
  have c := b none
  rw [Option.elim_none, mul_one] at c
  exact ⟨inv_mul_cancel_left₀ a (z j) ▸ mul_mem (inv_mem c.1) (b (some j)).1, s, a, c.2, (b (some j)).2⟩

theorem aux_sym_3958 (aux_sym_1733 : K.auxDef_5996) (hg : K.finrankDef_7) (aux_sym_816 : aux_sym_3376) : finrankDef_27 := fun κ κ' _ _ R 𝓡 b n n' p x k X f hX h ⟨z, hz⟩ => by
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := (aux_sym_1733 (κ → ℂ) (κ' → ℂ) R b (complex_le_of_card_lem_2 n) (complex_le_of_card_lem_2 n') (fun _ a => ∀ f ∈ 𝓡, aeval (Sum.elim a.1 a.2) f = 0)
    (fun _ a _ a' e h f m => by
      simpa only [eval_map, eval_C, aeval_def] using aux_sym_8635 e (aux_lem_29793 (p f m).1 fun μ => K.P.aux_sym_2284 _ ((p f m).2 μ))
        (mvpoly_lem_295 (aux_sym_738 (aux_sym_4729.K.P.aux_sym_105 b))) (by simpa only [eval_map, eval_C, aeval_def] using h f m)) () x z hz).1
  obtain ⟨η, hη⟩ := exists_of_intermediate_field_complex_lem k f fun i => (h i).1
  obtain ⟨k', aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := hg _ _ _ x z k η (aux_lem_9243 b 2) (n.trans (aux_le_lem_2368 _ _)) (n'.trans (aux_le_lem_2368 _ _)) hη aux_sym_619
  have := aux_sym_816 _ _ _ x z X (aux_lem_9243 b 2) (n.trans (aux_le_lem_2368 _ _)) hX (fun i => (h i).2) aux_sym_619
  rw [aux_eq_lem_6854] at aux_sym_5555 this
  exact ⟨z, k', aux_sym_5336, aux_sym_3657.1, aux_sym_5555, fun i => ⟨(mem_of_complex_lem_138 aux_sym_3657 i).1, this i⟩, aux_sym_7014⟩

theorem aux_sym_347 {D : AuxStruct54} {C : D.AuxNs171} {s K N} (g : AuxNs6498.DerivationMatrixDetStruct C s K N) [FiniteDimensional ℚ K] (p : Fin (C.r 3) → ℂ) :
    {x : g.R →+* ℂ | x ∘ g.f = p}.Finite := by
  have : NumberField K := {}
  have : Finite (𝓞 K →+* ℂ) := .of_injective _ RingHom.toIntAlgHom_injective
  refine (Set.finite_iUnion fun ι : 𝓞 K →+* ℂ => (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)).subset
    fun x m => Set.mem_iUnion.2 ⟨_, rfl, m⟩
  obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
  · exact Set.finite_empty.subset e.le
  obtain ⟨u, u1, aux_sym_8753⟩ := g.eta
  refine (aux_sym_9049.fin _ aux_sym_8753 x₀).subset fun x m => ?_
  have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
    (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
  exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
    ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)

def aux_sym_11009 (P : σ → MvPolynomial τ ℤ) (a : σ → ℂ) (b : τ → ℂ) : Prop := a = fun l => aeval b (P l)
theorem aux_lem_15761 (b : aux_sym_6058 R) {S : (τ → ℂ) → Prop} (d : aux_sym_7604 R S) {P : σ → MvPolynomial τ ℤ} (p : ∀ l, aux_sym_1601 R (P l)) :
    aux_sym_7604 R fun a : (σ → ℂ) × (τ → ℂ) => S a.2 ∧ aux_sym_11009 P a.1 a.2 := fun _ a _ a' e h => ⟨d _ _ _ _ (aux_lem_27983 e) h.1, funext fun l => by
  have k : ∀ a : (σ → ℂ) × (τ → ℂ), eval (Sum.elim a.1 a.2) (rename Sum.inr (map (algebraMap ℤ ℂ) (P l))) = aeval a.2 (P l) := fun a => by
    rw [eval_rename, eval_map]; rfl
  have := aux_sym_8635 e (aux_sym_10128 (K.P.aux_sym_105 b) (.inl l)) (of_mvpoly_lem_49 Sum.inr_injective (aux_lem_29793 (p l).1 fun μ => aux_lem_17504 ((p l).2 μ) (K.P.aux_sym_105 b)))
  rw [eval_X, eval_X, k, k] at this
  exact this (congrFun h.2 l)⟩

theorem complex_lem_368 (x : σ → ℂ) {ζ : ℂ} (h : aux_sym_1701 R ζ) : ∃ P : MvPolynomial (AuxNs165.ι ℂ ((σ → ℂ) × ℂ)) ℂ, AuxNs30 R P ∧ ev (x, ζ) P = 0 ∧ ∃ t : ℂ, ev (x, t) P ≠ 0 := by
  classical
  have o := aux_lem_863 h
  obtain ⟨p, p0, p1, p2, aux_sym_838⟩ := h
  let y : AuxNs165.ι ℂ ((σ → ℂ) × ℂ) := Sum.inr ()
  have k : ∀ t : ℂ, ev (x, t) (∑ i ∈ Finset.range (R + 1), monomial (Finsupp.single y i) (p.coeff i : ℂ)) = Polynomial.aeval t p := fun t => by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le p1), ev, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_monomial, zsmul_eq_mul]; exact congrArg _ (Finsupp.prod_single_index (h := fun n e => AuxNs165.e (x, t) n ^ e) (pow_zero _))
  refine ⟨_, ⟨totalDegree_finsetSum_le fun i m => (totalDegree_monomial_le _ _).trans (by simpa [Nat.lt_succ_iff] using m), fun m => ?_⟩,
    (k ζ).trans aux_sym_838, not_forall.1 fun z => p0 (Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective (Polynomial.funext fun t => ?_))⟩
  · rw [coeff_sum, Finset.sum_eq_ite (m y) fun i _ n => by
      rw [coeff_monomial, if_neg fun e => n (by rw [← e, Finsupp.single_eq_same])], coeff_monomial]
    split_ifs
    exacts [aux_lem_17504 (p2 _) o, aux_sym_738 o, aux_sym_738 o]
  · rw [Polynomial.eval_map_algebraMap, ← k, z]; simp

theorem gen (hg : K.finrankDef_7) (pt : auxDef_2992) : aux_sym_8992 := fun D C s K N g R fd b r aux_sym_10448 ζ ⟨n, υ, _, z, _, _, e, _⟩ a => by
  have nR : n ≤ R := by simpa using z.1
  refine ⟨n, nR, υ, fun S h a => Subring.closure_le.2 (Set.range_subset_iff.2 h) (z.2.1.ge trivial), fun x y E k η o i ⟨aux_sym_5940, t, t0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := hg _ _ (A 4 R) (x ∘ g.f) (fun i : Option _ => i.elim ζ (x ∘ υ)) k η (aux_lem_9243 b 4) (by simpa using r.trans (aux_le_lem_2368 4 R))
    (by simpa using (nR.trans_lt (lt_ack_right 6 R)).trans_le (aux_lem_29977 (by omega : 1 ≤ 4) R)) ⟨i.2.1, aux_sym_5940, t * C.θ 3 y g.i,
    mul_ne_zero t0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl),
    Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show t * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = t * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩⟩ (by
      rintro ⟨_ | j, _⟩
      exacts [complex_lem_368 _ (aux_sym_8505 a (aux_le_lem_2368 4 R)), pt D C s K N g R fd b r aux_sym_10448 n υ z e x (j, ())])
  rw [aux_eq_lem_6854] at aux_sym_5555 aux_sym_3657
  exact ⟨k', aux_sym_5336, aux_sym_3657.1, aux_sym_5555, mem_of_complex_lem_138 aux_sym_3657⟩
end aux_sym_4729.AuxNs5718.AuxNs4730
