module
public import Proofs.WittVector.WittMvpolyPoly13

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A : Type} [CommRing A]

theorem coeff_aeval_eq_of_mvpoly_lem_19 (y : aux_sym_3628 p σ A) (G : MvPolynomial σ ℤ) :
    (aeval y G).coeff 0 = aeval (fun l => (y l).coeff 0) G := by
  have := DFunLike.congr_fun
    (comp_aeval y (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this

theorem coeff_aeval_eq_zero_of_mvpoly_lem_3 {y : aux_sym_3628 p σ A} {G : MvPolynomial σ ℤ} (h : aeval y G = 0) :
    aeval (fun l => (y l).coeff 0) G = 0 := by
  rw [← coeff_aeval_eq_of_mvpoly_lem_19, h, WittVector.zero_coeff]

theorem coeff_eq_of_witt_lem_39 {t : WittVector p A} (ht : t.coeff 0 = 1) (n : ℕ)
    (w : WittVector p A) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

end Witt

theorem aux_lem_9765 {σ τ R M : Type*} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {w' : τ → M} {e : σ → τ} (he : ∀ i, w' (e i) = w i) {G : MvPolynomial σ R}
    {m : M} (hG : G.IsWeightedHomogeneous w m) : (rename e G).IsWeightedHomogeneous w' m := by
  rw [G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [he]

theorem le_of_mvpoly_lem_151 {σ R : Type*} [CommSemiring R] {w : σ → ℕ}
    {E : MvPolynomial σ R} (hE : E.IsWeightedHomogeneous w 0) (T : MvPolynomial σ R) :
    (E * T).weightedTotalDegree w ≤ T.weightedTotalDegree w := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add, hE (mem_support_iff.mp ha), zero_add]
  exact le_weightedTotalDegree w hb

section Cone

variable (𝒞 : Cone)

def aux_decl_236 (l : 𝒞.θ ⊕ 𝒞.η) : aux_sym_384 𝒞.depth :=
  ⟨(l, 0), by cases l <;> simp [Cone.depth]⟩

def auxDef_6998 (m : 𝒞.θ) : aux_sym_384 𝒞.depth :=
  ⟨(.inl m, 1), by simp [Cone.depth]⟩

theorem aux_injective_lem_325 : Function.Injective (aux_decl_236 𝒞) :=
  fun _ _ h => congrArg (fun v : aux_sym_384 𝒞.depth => v.1.1) h

variable {𝒞}

theorem aux_sym_7603 (v : aux_sym_384 𝒞.depth) :
    (∃ l, v = aux_decl_236 𝒞 l) ∨ ∃ m, v = auxDef_6998 𝒞 m := by
  obtain ⟨⟨l, n⟩, h⟩ := v
  rcases l with m | y
  · have hn : n < 2 := h
    interval_cases n
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  · have hn : n < 1 := h
    interval_cases n
    exact .inl ⟨_, rfl⟩

variable {k : Type} [CommRing k]

theorem coeff_aeval_eq_of_mvpoly_lem_11 {p : ℕ} {A : Type} [CommRing A] [Algebra k A]
    (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    ev k 𝒞.depth y (rename (aux_decl_236 𝒞) G) = aeval (fun l => (y l).coeff 0) G := by
  rw [ev, aeval_rename]
  rfl

theorem of_mvpoly_lem_346 (p : ℕ) {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k} {m : ℕ}
    (hG : G.IsWeightedHomogeneous 𝒞.aux_sym_257 m) :
    (rename (aux_decl_236 𝒞) G).IsWeightedHomogeneous (fun v => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) m :=
  aux_lem_9765 (fun l => by simp [aux_decl_236]) hG

theorem of_mvpoly_lem_36 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    (rename (aux_decl_236 𝒞) G).IsWeightedHomogeneous (fun v => v.1.2) 0 :=
  aux_lem_9765 (w := fun _ => 0) (fun l => by simp [aux_decl_236])
    fun d _ => by simp [Finsupp.weight_apply]

end Cone

end aux_sym_5167.aux_sym_6953.AuxNs3439
