import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.NumberField.NumberFieldMod18
import Proofs.General.AuxLemmas460
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq6
import Proofs.Matrix.MatrixLinearMapRingHomNeZero
import Proofs.Scheme.SchemeNumberFieldRingHomEq
import Proofs.Scheme.SchemeMvpolyPolyEq2

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M L : AuxStruct297} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ}
  {ε : ℚ → aux_sym_4014} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem number_field_eq_of_matrix_complex_lem_2 {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ AuxStruct232 A e} (t : aux_sym_1065 A Ω j)
    (hε : ∀ t, e (ε t) = ex t) : ∃ (M : AuxStruct297) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _),
      aux_sym_3305 A X π ∧ X.Ω = Ω ∧ ∀ a, aux_sym_3628.map A e rfl (π a) = j (aux_sym_152 a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AuxNs372.aux_sym_3628.map A (i := algebraMap K aux_sym_4014) e rfl
  have inj : Function.Injective io := AuxNs372.injective_of_ring_hom_lem_3 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : AuxStruct232 A e} (q : n • y = 0) : ∃ P, io P = y :=
    AuxNs372.eq_of_ring_hom_alg_hom_lem_50 (AuxNs372.aux_lem_16877 aux_sym_199) rfl z q
  have tor : ∀ {n} {a : aux_sym_9092 (Fin g)}, n • a ∈ AuxStruct291 _ → (m * n) • j (aux_sym_152 a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (aux_iff_lem_1845.2 ha)
  choose π₀ hπ using fun a : aux_sym_9092 (Fin g) => show ∃ y, io y = j (auxDef_8694 g a) by
    obtain ⟨n, n0, hn⟩ := AuxNs4764.aux_lem_29426 a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A := AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (aux_sym_152 a) := hπ
  have fx (σ : AuxNs1944.aux_sym_34 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ (AuxStruct232 A e) :=
    { toFun σ := (aux_sym_4629 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AuxNs372.aux_sym_3628.ext (by
        change AuxNs372.schemeRingHomDef_27 (RingHom.id ℂ) ≫ P.aux_decl_92 = _
        simp [AuxNs372.schemeRingHomDef_27])
      map_mul' σ τ := LinearMap.ext fun P => AuxNs372.aux_sym_3628.ext (by
        change AuxNs372.schemeRingHomDef_27 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.aux_decl_92 =
          AuxNs372.schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ AuxNs372.schemeRingHomDef_27 (τ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92
        simp [AuxNs372.schemeRingHomDef_27]) }
  have aux_sym_8265 (σ : AuxNs1944.aux_sym_34 (e '' K)) (ν : AuxNs181 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AuxNs372.aux_sym_3628.ext (by
    change AuxNs372.schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ AuxNs372.schemeRingHomDef_27 e ≫ _ =
      AuxNs372.schemeRingHomDef_27 e ≫ AuxNs372.schemeRingHomDef_27 (ν.1 : aux_sym_4014 →+* aux_sym_4014) ≫ _
    rw [← Category.assoc, ← Category.assoc, AuxNs372.AuxNs335.aux_eq_lem_7905, AuxNs372.AuxNs335.aux_eq_lem_7905]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, aux_sym_5355, lc, hΦ⟩ := J.aux_sym_10526.aux_decl_322 (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.aux_sym_1139 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := AuxNs372.aux_lem_8912 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := eq_of_ring_hom_complex_lem_51 e (fx σ)
      rw [aux_sym_8265 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.aux_decl_295 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((aux_sym_5355.ex r).trans (hε r).symm)
  have aux_sym_7594 (γ : AuxNs181 M) (σ : AuxNs181 K) (q : σ.1 = γ.1) (a a' : aux_sym_9092 (Fin g)) (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := complex_eq_of_ring_hom_lem_21 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, aux_sym_8265 _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := aux_lem_22420 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.aux_lem_10240 aux_sym_5355 c0 lc ⟨max m' (max m 2), ?_⟩, aux_sym_5355⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, aux_sym_7594, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, aux_sym_1247⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine aux_sym_7594 γ (aux_sym_81 le γ) rfl a a (AuxNs372.aux_sym_3628.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ aux_sym_1247 (π a).hom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg AuxNs372.aux_sym_3628.hom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact aux_iff_lem_2033.1 (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, aux_sym_3759, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.aux_sym_1139 (io y)
    obtain ⟨a, rfl⟩ := aux_eq_lem_1763 aux_sym_3759.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem complex_eq_of_matrix_lem_102 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    aux_sym_5201 Ω (aux_sym_5846 (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j => (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, AuxNs2092.K.aux_sym_5201]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem aux_lem_8347 {σ : K →+* ℂ} {U} {t : Fin g → _} {u : _ →+ aux_sym_3628 A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : AuxNs372.dim A = g) (x : RingHomComplexDerivStruct (U := U) t u) (s : aux_sym_4990 Ω) (aux_sym_3759 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : AuxStruct297) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), aux_sym_3305 A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K aux_sym_4014) = σ ∧ ∀ a ∈ aux_sym_1701.AuxStruct291 _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : aux_sym_4014 →+* ℂ, e.comp (algebraMap K aux_sym_4014) = σ := by
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K aux_sym_4014 := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => mem_of_complex_lem_153 e (x := ex t)
    (let _ := e.toAlgebra; (aux_sym_6445.aux_lem_23223 t).tower_top aux_sym_4014)
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  let j : V (Fin g) →+ AuxStruct232 A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ aux_sym_5201 Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ aux_sym_5109 g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := aux_iff_lem_303.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← complex_eq_of_matrix_lem_102]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := number_field_eq_of_matrix_complex_lem_2 (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← complex_eq_of_matrix_lem_102, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, aux_sym_3759, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => AuxNs372.injective_of_ring_hom_lem_3 A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (aux_iff_lem_2033.2 z)]

end aux_sym_4240.aux_sym_7528

end
