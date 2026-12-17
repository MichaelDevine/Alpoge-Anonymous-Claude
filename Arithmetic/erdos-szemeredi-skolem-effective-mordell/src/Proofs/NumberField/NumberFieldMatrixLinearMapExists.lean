import Proofs.NumberField.NumberFieldMod18
import Proofs.General.AuxLemmas460
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq6
import Proofs.Matrix.MatrixLinearMapRingHomNeZero
import Proofs.Scheme.SchemeNumberFieldRingHomEq
import Proofs.Scheme.SchemeMvpolyPolyEq2

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K F M M' : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ AuxStruct232 A e}
  {j' : V (Fin g') →+ AuxStruct232 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {π' : aux_sym_9092 (Fin g') →+ AuxNs372.AuxStruct92 B}

theorem number_field_exists_lem [NumberField K] (A : AuxNs4256 K) (hε : ∀ t, e (ε t) = ex t) (h : AuxNs372.dim A = g) :
    ∃ (M : AuxStruct297) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), aux_sym_3305 A X π := by
  obtain ⟨Ω, j, t⟩ := aux_exists_lem_329 A e h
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
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.aux_lem_10240 aux_sym_5355 c0 lc ⟨max m' (max m 2), ?_⟩, aux_sym_5355⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, aux_sym_7594, j, t, hπ⟩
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

end aux_sym_4240.aux_sym_7528

end
